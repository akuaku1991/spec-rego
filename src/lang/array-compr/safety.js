// The safety of bodies that hold comprehensions, after OPA v1.23.0's safety check: a body is safe when its
// literals can be ordered so that every variable is bound before it is read. The modules stage's own check
// (compiler/modules/safety.js) predates comprehensions and reads nothing inside one, so this leaf runs the same
// analysis with comprehensions known: a comprehension term requires its captured variables (vars.js) and binds
// nothing around it; inside it, its body must bind its head's variables, the captured ones counting as bound
// exactly when the enclosing body binds them. The fixed point below is OPA's reordering: a literal joins the
// order once everything it requires is produced, and what it produces then counts for the rest. A variable no
// order binds is unsafe (`rego_unsafe_var_error`), which collect.js reports in OPA's order.
//
// A scope is {outsideVars, scopeNodes, tree}: the occurrences of the enclosing scopes, the nodes of this scope
// (its head terms and body, for a comprehension's captured set), and the rule tree for function arities.
import { walk } from '../../core/ast-walk.js';
import { catalogueEntry } from '../../core/catalogue.js';
import { nodeAt, patternVars } from '../../compiler/modules/safety.js';
import { bindVars, collectPairs, compatible, eqSafety, refSafety } from './eq.js';
import { declarationsOf, declaredInside } from './vars.js';
import { nestedScope, scopeVars, preDeclRef } from './reads.js';
import { comprehensionsIn, headTermsOf, isComprehension, patternSetOf } from './kinds.js';
import { capturedOf, outsideVarsOf } from './occurrences.js';
import { occurrenceSites } from './sites.js';
const ROOTS = new Set(['data', 'input']);
const union = (...sets) => new Set(sets.flatMap((set) => [...set]));
/** The occurrences outside the comprehension `node` within `scope`: the enclosing scopes' and this scope's own. */
export { outsideVarsOf } from './occurrences.js';
const capturedMaps = new WeakMap();
function producedInside(compr, scope, initial) {
  const inner = nestedScope(scope, [...headTermsOf(compr), ...compr.body]);
  const produced = analyzeBody(compr.body, inner, initial).produced;
  // A ref's key variables are bound by the ref's iteration inside the comprehension, whatever its
  // head's safety: a variable occurring outside only as a declaration target is then its own. A
  // captured key variable is read, not bound (`[v | data.m[k] = v] = [k, input.a]` reports k).
  const captured = capturedOf(compr, outsideVarsOf(compr, scope));
  walk([...headTermsOf(compr), ...compr.body], (node) => {
    if (node.kind === 'Ref') {
      for (const seg of node.path) {
        if (seg.kind === 'Var') {
          if (!captured.has(seg.name) || initial.has(seg.name)) produced.add(seg.name);
        } else {
          const vars = [];
          patternVars(seg, vars);
          for (const name of vars) if (!captured.has(name) || initial.has(name)) produced.add(name);
        }
      }
    }
    return true;
  });
  return produced;
}

function siteIsReal(site, name, scope, captured) {
  if (site.kind !== 'compr') return true;
  const inner = site.chain[site.chain.length - 1];
  const outside = outsideVarsOf(inner, scope);
  for (const ancestor of site.chain.slice(0, -1)) for (const n of scopeVars(ancestor)) outside.add(n);
  const initial = captured.get(inner) ?? capturedOf(inner, outside);
  return !producedInside(inner, scope, initial).has(name);
}

function refineCaptured(scope, captured) {
  let changed = true;
  while (changed) {
    changed = false;
    for (const [compr, names] of captured) {
      for (const name of [...names]) {
        if (scope.outsideVars.has(name)) continue;
        const sites = occurrenceSites(scope.scopeNodes, compr, name).filter((site) => siteIsReal(site, name, scope, captured));
        if (!sites.every((site) => site.kind === 'destructure' || site.kind === 'decl')) continue;
        const without = new Set([...names].filter((n) => n !== name));
        if (producedInside(compr, scope, without).has(name)) {
          names.delete(name);
          changed = true;
        }
      }
    }
  }
}

/**
 * The variables the comprehension `compr` captures in `scope`: occurrence-based (vars.js), refined by OPA's
 * destructuring rule — a variable bound only by destructuring the comprehension's own value, and bound inside
 * the comprehension, is its own (see occurrenceSites in vars.js).
 */
function initialCaptured(compr, scope) {
  const captured = capturedOf(compr, outsideVarsOf(compr, scope));
  for (const name of declaredInside(compr)) {
    if (!preDeclRef(compr, name)) captured.delete(name);
  }
  return captured;
}

export function capturedIn(compr, scope) {
  if (!capturedMaps.has(scope)) {
    const captured = new Map(comprehensionsIn(scope.scopeNodes).map((c) => [c, initialCaptured(c, scope)]));
    capturedMaps.set(scope, captured);
    refineCaptured(scope, captured);
  }
  return capturedMaps.get(scope).get(compr) ?? initialCaptured(compr, scope);
}

/** The number of arguments of `call`'s function, its output argument aside, or undefined when unknown. */
export function callArity(call, name, scope) {
  const entry = name !== null ? catalogueEntry(name) : undefined;
  if (entry !== undefined) return entry.arity;
  if (call.target?.kind === 'function') {
    const rules = nodeAt(scope.tree, call.target.path)?.rules;
    return rules?.rules[0]?.args?.length ?? rules?.default?.args?.length;
  }
  return undefined;
}

function callSafety(call, produced, required, scope, strict, inSeg) {
  const name = call.target?.kind === 'builtin' ? call.target.name : null;
  if (name === 'assign') {
    termSafety(call.args[1], produced, required, scope, strict, inSeg);
    // Destructuring binds a pattern variable only where the pattern's shape matches the term's
    // (`[k, v] := [1]` binds neither; `[k, [v]] := [1, 2]` binds k, not v), as a unification's
    // pairs do; a pattern variable it does not bind stands unsafe.
    const bound = new Set();
    for (const [pattern, term] of collectPairs(call.args[0], call.args[1])) {
      if (!compatible(pattern, term)) continue;
      const vars = [];
      bindVars(pattern, vars);
      for (const v of vars) bound.add(v);
    }
    const all = [];
    patternVars(call.args[0], all);
    for (const v of all) {
      if (bound.has(v)) produced.add(v);
      else required.push(v);
    }
    return;
  }
  if (name === 'eq') {
    eqSafety(call, produced, required, scope, strict, termSafety, inSeg);
    return;
  }
  for (const arg of call.args) termSafety(arg, produced, required, scope, strict, inSeg);
  const arity = callArity(call, name, scope);
  if (arity !== undefined && call.args.length === arity + 1) {
    const vars = [];
    patternVars(call.args[arity], vars);
    for (const v of vars) produced.add(v);
  }
}

function comprSafety(term, produced, required, scope, strict, inSeg) {
  const declared = declaredInside(term);
  for (const name of capturedIn(term, scope)) {
    const local = declared.has(name) && !preDeclRef(term, name);
    if (!local) strict?.push({ name, inRefSeg: inSeg === true });
    if (!local && !produced.has(name) && !(scope.captureBound?.has(name) ?? false)) required.push(name);
  }
}

function collectionSafety(term, produced, required, scope, strict, inSeg) {
  if (term.kind === 'ObjectTerm') {
    for (const [key, value] of term.entries) {
      termSafety(key, produced, required, scope, strict, inSeg);
      termSafety(value, produced, required, scope, strict, inSeg);
    }
  } else if (term.kind === 'Template') {
    for (const part of term.parts) if (typeof part !== 'string') termSafety(part, produced, required, scope, strict, inSeg);
  } else {
    for (const item of term.items) termSafety(item, produced, required, scope, strict, inSeg);
  }
}

/** The safety of `term` read under `produced`: its unbound variables pushed to `required`, its bindings added. */
export function termSafety(term, produced, required, scope, strict, inSeg) {
  if (term === null || term === undefined) return;
  switch (term.kind) {
    case 'Var':
      if (!ROOTS.has(term.name) && !produced.has(term.name)) required.push(term.name);
      break;
    case 'Ref':
      refSafety(term, produced, required, scope, strict, termSafety, (seg, sc) => (isComprehension(seg) ? capturedIn(seg, sc) : null));
      break;
    case 'Call':
      callSafety(term, produced, required, scope, strict, inSeg);
      break;
    case 'ArrayTerm':
    case 'SetTerm':
    case 'ObjectTerm':
    case 'Template':
      collectionSafety(term, produced, required, scope, strict, inSeg);
      break;
    default:
      if (isComprehension(term)) comprSafety(term, produced, required, scope, strict, inSeg);
      break;
  }
}

function requiredNotProduced(analysis) {
  const out = [];
  for (const entry of analysis.remaining) {
    for (const name of entry.required) if (!analysis.produced.has(name)) out.push(name);
  }
  return out;
}

function everySafety(literal, produced, required, scope, strict) {
  termSafety(literal.domain, produced, required, scope, strict);
  const pattern = patternSetOf(literal);
  const inner = analyzeBody(literal.body, nestedScope(scope, literal.body, pattern), union(produced, pattern));
  required.push(...requiredNotProduced(inner));
}

function logicSafety(literal, produced, required, scope) {
  let current = produced;
  for (const side of [literal.left, literal.right]) {
    const inner = analyzeBody(side, nestedScope(scope, side), current);
    required.push(...requiredNotProduced(inner));
    current = inner.produced;
  }
  return current;
}

function negatedSafety(term, produced, required, scope, strict) {
  const inner = new Set(produced);
  const innerRequired = [];
  termSafety(term, inner, innerRequired, scope, strict);
  required.push(...innerRequired);
  for (const name of inner) if (!produced.has(name) && !ROOTS.has(name)) required.push(name);
}

/**
 * The safety of one literal under `produced`: the variables it requires and the produced set with its own
 * bindings added. A negated literal binds nothing around it; an `every` binds nothing either.
 */
export function literalSafety(literal, produced, scope) {
  const next = new Set(produced);
  const required = [];
  const strict = [];
  for (const modifier of literal.with ?? []) termSafety(modifier.value, next, required, scope, strict);
  if (literal.negated) {
    if (literal.kind === 'Expr') negatedSafety(literal.term, next, required, scope, strict);
    return { required, produced: next, strict };
  }
  switch (literal.kind) {
    case 'Expr':
      termSafety(literal.term, next, required, scope, strict);
      break;
    case 'SomeIn':
      termSafety(literal.domain, next, required, scope, strict);
      for (const name of patternSetOf(literal)) next.add(name);
      break;
    case 'Every':
      everySafety(literal, next, required, scope, strict);
      break;
    case 'And':
    case 'Or':
      return { required, produced: logicSafety(literal, next, required, scope), strict };
    default:
      break;
  }
  return { required, produced: next, strict };
}

/**
 * Whether a literal joins the safety order: everything it requires is produced once its own bindings count,
 * and every comprehension captured variable it reads (`strict`) is produced before it — a comprehension's
 * captured variables are bound by other literals, never by the literal holding the comprehension
 * (`[x, y] = [1, [z | z = x]]` is unsafe in OPA although the pair binds x).
 */
export function joinsOrder(safety, producedBefore, captureBound = new Set()) {
  return safety.required.every((name) => safety.produced.has(name))
    && safety.strict.every((entry) => producedBefore.has(entry.name) || captureBound.has(entry.name)
      || (entry.inRefSeg && safety.produced.has(entry.name)));
}

/**
 * A body's safety fixed point from `initial` produced variables: the produced set once every literal that can
 * join the order has, and the literals left out with what each still requires.
 */
export function analyzeBody(body, scope, initial) {
  // A variable this body declares binds a comprehension's capture of it, however unsafe the
  // declaration itself stands (`[v | true]; v := w` reports w, not v); the declaration-after
  // paradox (`[v | true]; v := 1` reports v) is collect.js's effective produced set.
  scope.captureBound = new Set(initial);
  for (const literal of body) for (const name of declarationsOf(literal)) scope.captureBound.add(name);
  let produced = new Set(initial);
  let remaining = body.map((literal) => ({ literal, required: [] }));
  for (let progress = true; progress && remaining.length > 0;) {
    progress = false;
    const left = [];
    for (const entry of remaining) {
      const safety = literalSafety(entry.literal, produced, scope);
      entry.required = safety.required;
      if (joinsOrder(safety, produced, scope.captureBound)) {
        produced = safety.produced;
        progress = true;
      } else left.push(entry);
    }
    remaining = left;
  }
  for (const entry of remaining) entry.required = literalSafety(entry.literal, produced, scope).required;
  return { produced, remaining };
}

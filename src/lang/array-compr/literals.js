// Literal shapes shared by comprehension evaluation (evaluate.js) and its match-error diagnosis
// (match-error.js): the builtin calls a body is written with, the variables its literals read,
// bind, and pattern-bind, and the plugged dynamic parts a unification is diagnosed over.

import { walk } from '../../core/ast-walk.js';
import { evaluate } from '../../core/eval.js';
import { bindVars } from './eq.js';
import { headTermsOf, patternSetOf } from './kinds.js';
import { termVars } from './reads.js';

const ROOTS = new Set(['data', 'input']);
const COMPOSITE = new Set(['ArrayTerm', 'ObjectTerm']);

/** The builtin call `literal` is, when it calls `name` with two arguments, else null. */
export function builtinCall(literal, name) {
  if (literal.kind !== 'Expr' || literal.term.kind !== 'Call') return null;
  return literal.term.target?.kind === 'builtin' && literal.term.target.name === name && literal.term.args.length === 2
    ? literal.term : null;
}

function rootedHead(head, refVars) {
  if (head.kind === 'Var') return ROOTS.has(head.name) || refVars.has(head.name);
  if (head.kind === 'Ref') return rootedHead(head.head, refVars);
  return false;
}

/** Whether `term` is a ref rooted at data/input (or at a variable a ref bound): its matching fails plainly. */
export function refRooted(term, refVars) {
  return term.kind === 'Ref' && rootedHead(term.head, refVars);
}

// Whether `literal` binds its variables through a data/input ref (or a ref-bound variable): those
// variables' later mismatches fail plainly, as ref matching does.
export function refForm(literal, refVars) {
  const eq = builtinCall(literal, 'eq');
  if (eq !== null) return refRooted(eq.args[0], refVars) || refRooted(eq.args[1], refVars);
  const assign = builtinCall(literal, 'assign');
  return assign !== null && refRooted(assign.args[1], refVars);
}

// The pattern variables a ref literal binds (a ref's segment variables are not among them:
// `data.m[k] = v` binds v plainly, where k's capture mismatch is a match error).
export function refPatternVars(literal) {
  const vars = new Set();
  const eq = builtinCall(literal, 'eq');
  if (eq !== null) {
    for (const side of eq.args) if (side.kind !== 'Ref') termVars(side, vars);
  }
  const assign = builtinCall(literal, 'assign');
  if (assign !== null) termVars(assign.args[0], vars);
  return vars;
}

/** Adds the pattern variables `term` binds to `out`. */
export function addBindVars(term, out) {
  const vars = [];
  bindVars(term, vars);
  for (const name of vars) out.add(name);
}

/** Adds a ref's segment variables to `out`. */
export function addSegVars(ref, out) {
  for (const seg of ref.path) termVars(seg, out);
}

function addPatternSet(literal, out) {
  if (literal.kind === 'SomeIn') for (const name of patternSetOf(literal)) out.add(name);
}

// The variables a body's composite patterns bind: an eq's array/object sides, the pattern
// variables opposite such a side (with `refOnly`, only when the other side is a ref), and an
// iteration's pattern.
export function patternBoundOf(body, refOnly = false) {
  const out = new Set();
  for (const literal of body) {
    const eq = builtinCall(literal, 'eq');
    if (eq !== null) {
      for (const side of eq.args) if (COMPOSITE.has(side.kind)) addBindVars(side, out);
      const composite = eq.args.some((side) => COMPOSITE.has(side.kind));
      if (composite && (!refOnly || eq.args.some((side) => side.kind === 'Ref'))) {
        for (const name of refPatternVars(literal)) out.add(name);
      }
    }
    addPatternSet(literal, out);
  }
  return out;
}

// The variables a body binds, eq sides, ref segments, assign patterns, and iteration patterns
// alike; with `composite`, an eq binds only through its composite/ref sides and the pattern
// variables opposite them.
export function bodyBoundOf(body, composite = false) {
  const out = new Set();
  for (const literal of body) {
    const eq = builtinCall(literal, 'eq');
    if (eq !== null) {
      for (const side of eq.args) {
        if (!composite || COMPOSITE.has(side.kind) || side.kind === 'Ref') addBindVars(side, out);
        if (side.kind === 'Ref') addSegVars(side, out);
      }
      if (composite) for (const name of refPatternVars(literal)) out.add(name);
    }
    const assign = builtinCall(literal, 'assign');
    if (assign !== null) addBindVars(assign.args[0], out);
    addPatternSet(literal, out);
  }
  return out;
}

// The variables a body binds without a data/input ref binding them: an eq neither of whose
// sides is ref-rooted, an assign from a non-ref term, an iteration over a non-ref domain.
export function groundBoundOf(body) {
  const out = new Set();
  for (const literal of body) {
    const eq = builtinCall(literal, 'eq');
    if (eq !== null && !eq.args.some((side) => refRooted(side, new Set()))) {
      for (const side of eq.args) addBindVars(side, out);
    }
    const assign = builtinCall(literal, 'assign');
    if (assign !== null && !refRooted(assign.args[1], new Set())) addBindVars(assign.args[0], out);
    if (literal.kind === 'SomeIn' && !refRooted(literal.domain, new Set())) addPatternSet(literal, out);
  }
  return out;
}

// The variables `literal` reads (committing fresh ones) and binds (rebinding fresh ones), for the
// literals the core evaluates: a ref's and a call's terms read, an assign's term reads and its
// pattern binds, an iteration's domain reads and its pattern binds.
export function literalReads(literal) {
  const terms = [...(literal.with ?? []).map((modifier) => modifier.value)];
  if (literal.kind === 'Expr') {
    const assign = builtinCall(literal, 'assign');
    terms.push(assign !== null ? assign.args[1] : literal.term);
  } else if (literal.kind === 'SomeIn' || literal.kind === 'Every') terms.push(literal.domain);
  return terms;
}

export function literalBinds(literal, envBefore, envAfter) {
  const binds = new Set();
  for (const name of envAfter.names()) if (!envBefore.isBound(name)) binds.add(name);
  const assign = builtinCall(literal, 'assign');
  if (assign !== null) termVars(assign.args[0], binds);
  addPatternSet(literal, binds);
  return binds;
}

const PARTS = { ArrayTerm: (term) => term.items, ObjectTerm: (term) => term.entries.flat(), SetTerm: (term) => term.items };
const PLAIN = new Set(['Scalar', 'Var']);

/** The dynamic (non-scalar, non-variable) parts nested in `term`, appended to `out`. */
export function dynamicParts(term, out) {
  for (const part of PARTS[term.kind]?.(term) ?? []) {
    if (Object.hasOwn(PARTS, part.kind)) dynamicParts(part, out);
    else if (!PLAIN.has(part.kind)) out.push(part);
  }
  return out;
}

/** `term` with its dynamic parts replaced by their known values (a ref part's mismatch is plain). */
export function plugged(term, known) {
  if (known.has(term)) {
    const { value, plain } = known.get(term);
    return { kind: 'Scalar', text: term.text, value, ...(plain ? { refPlain: true } : {}) };
  }
  if (term.kind === 'ArrayTerm') return { ...term, items: term.items.map((item) => plugged(item, known)) };
  if (term.kind === 'ObjectTerm') return { ...term, entries: term.entries.map(([k, v]) => [plugged(k, known), plugged(v, known)]) };
  if (term.kind === 'SetTerm') return { ...term, items: term.items.map((item) => plugged(item, known)) };
  return term;
}

/** The [keys, env] pairs evaluating `terms` from index `i` yields, keys accumulated. */
export function* evaluatedKeys(terms, i, env, keys) {
  if (i === terms.length) {
    yield [keys, env];
    return;
  }
  for (const [key, e] of evaluate(terms[i], env)) yield* evaluatedKeys(terms, i + 1, e, [...keys, key]);
}

/** Whether `term` contains `node` itself. */
export function containsNode(term, node) {
  let found = false;
  walk([term], (inner) => { if (inner === node) found = true; });
  return found;
}

function childrenOf(term) {
  if (term.kind === 'ArrayTerm' || term.kind === 'SetTerm') return term.items;
  if (term.kind === 'ObjectTerm') return term.entries.flat();
  if (term.kind === 'Call') return term.args;
  if (term.kind === 'Ref') return [term.head, ...term.path];
  return [];
}

/** Visits a comprehension head's terms pre-order; `visit` returning 'skip' prunes a subtree. */
export function visitHeadTerms(node, visit) {
  const descend = (term) => {
    if (term === null || typeof term !== 'object') return;
    if (visit(term) === 'skip') return;
    for (const child of childrenOf(term)) descend(child);
  };
  for (const term of headTermsOf(node)) descend(term);
}

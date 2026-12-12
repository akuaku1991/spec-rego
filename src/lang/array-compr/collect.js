// The unsafe variables of comprehension scopes, as OPA v1.23.0's safety check finds them, each with
// the source-order key of the expression it is reported at: a literal's own unsafe variables (its
// inputs before its outputs) before the scopes nested in it, a comprehension's head variables before
// its body's, a rule's head variables at its head. review.js sets these candidates against the
// locals and function errors by key, as OPA's error list is sorted by location.

import { analyzeBody, capturedIn, outsideVarsOf, termSafety } from './safety.js';
import { headSafety, ruleScope, walkLiteral } from './scopes.js';
import { declarationsOf, declaredInside } from './vars.js';
import { bodyVars, nestedScope, termVars } from './reads.js';
import { comprehensionsIn, containsComprehension, headTermsOf, patternSetOf, assignRefsOf } from './kinds.js';

import { orderedModules } from './locals.js';
import { collectMissing, comprBoundVars } from './missing.js';
import { literalOutputs } from './refs.js';

const display = (name) => (/^_\$\d+$/.test(name) ? '_' : name);

// A head variable occurring nowhere in the body stands first (`{k: v | k = x}` reports v); a head
// variable a body literal binds is reported after that literal's own unsafe inputs
// (`[b | z = 2; [b, z] = v]` reports v); one no literal binds stands first (`[z | y = x]` reports z).
function headStandingBad(node, headMissing) {
  if (headMissing.length === 0) return null;
  const inBody = new Set();
  bodyVars(node.body, inBody);
  // A head variable occurring nowhere in the body stands alone at the comprehension, before the
  // body's variables (`[z | y = w]` reports z); one the body reads is the body's to report
  // (`[[x, y] | y = x * 2]` reports y).
  const outside = headMissing.filter((name) => !inBody.has(name));
  return outside.length > 0 ? outside[0] : null;
}

// A captured variable a sibling comprehension declares in a literal that stands unsafe is bound
// for the capture: that declaration's own variable is reported instead (`[1 | input.m[k] == x]`
// beside `[k | x := [null, k]]` reports k, not x).
function siblingDeclBound(name, node, scope, producedFinal) {
  return comprehensionsIn(scope.scopeNodes).some((sibling) => {
    if (sibling === node || !declaredInside(sibling).has(name)) return false;
    const sibInner = nestedScope(scope, [...headTermsOf(sibling), ...sibling.body]);
    const sibInitial = new Set([...capturedIn(sibling, scope)].filter((n) => producedFinal.has(n)));
    const sibBody = analyzeBody(sibling.body, sibInner, sibInitial);
    return sibBody.remaining.some((entry) => declarationsOf(entry.literal).has(name));
  });
}

export function descendComprehension(node, scope, producedFinal, keyPrefix) {
  const outside = outsideVarsOf(node, scope);
  const captured = capturedIn(node, scope);
  const usageVars = new Set();
  for (const head of headTermsOf(node)) termVars(head, usageVars);
  const inner = { outsideVars: outside, scopeNodes: [...headTermsOf(node), ...node.body], tree: scope.tree, usageVars };
  const initial = new Set([...captured].filter((name) => producedFinal.has(name)));
  const body = analyzeBody(node.body, inner, initial);
  const produced = new Set(body.produced);
  // A captured variable the enclosing scope does not bind, and the comprehension does not bind
  // itself (its head refs' key variables included), is reported at the comprehension before its
  // head and body variables (`[1 | z = x]; x = w` reports x, and no body variable at all).
  const headRequired = [];
  inner.bindRefSegs = true;
  for (const head of headTermsOf(node)) termSafety(head, produced, headRequired, inner);
  inner.bindRefSegs = false;
  const headBound = new Set([...produced].filter((name) => !body.produced.has(name)));
  const declared = declaredInside(node);
  const siblingBound = new Set([...captured].filter((name) => siblingDeclBound(name, node, scope, producedFinal)));
  inner.siblingDeclBound = siblingBound;
  // A captured variable the body itself binds is not missing (`[x | z = [x | x = input.xs[_]];
  // x := input.a]` is undefined, not unsafe).
  const bodyBound = new Set([...body.produced].filter((name) => !initial.has(name)));
  const capturedMissing = [...captured].filter((name) => !producedFinal.has(name) && !declared.has(name) && !headBound.has(name) && !siblingBound.has(name) && !bodyBound.has(name));
  if (capturedMissing.length > 0) return { bad: capturedMissing[0], key: keyPrefix };
  // A captured variable the first body literal binds by pattern stands before a head variable occurring
  // nowhere in the body (`[x | input.xs[_] = a; a := i]` reports a, not x).
  if (node.body.length > 0) {
    const first = collectBodyPos([node.body[0]], inner, initial, keyPrefix);
    const firstBound = new Set([...literalOutputs(node.body[0], scope.tree), ...assignRefsOf(node.body[0])]);
    if (first !== null && captured.has(first.bad) && firstBound.has(first.bad)) return first;
  }
  let ord = 0;
  // A variable this body declares in a literal that stands unsafe binds a nested head
  // comprehension's capture of it (`v := z + data.n` beside `[v | ...]` reports z).
  const declBound = new Set(produced);
  for (const entry of body.remaining) for (const name of declarationsOf(entry.literal)) declBound.add(name);
  for (const nested of comprehensionsIn(headTermsOf(node))) {
    const bad = descendComprehension(nested, inner, declBound, [...keyPrefix, -1, ord]);
    ord += 1;
    if (bad !== null) return bad;
  }
  const headMissing = headRequired.filter((name) => !produced.has(name));
  const headBad = headStandingBad(node, headMissing);
  if (headBad !== null) return { bad: headBad, key: keyPrefix };
  const safety = collectBodyPos(node.body, inner, new Set([...initial, ...headBound]), keyPrefix);
  if (safety !== null) return safety;
  if (headMissing.length > 0) return { bad: headMissing[0], key: keyPrefix };
  return null;
}

function descendTerms(terms, scope, producedFinal, keyPrefix) {
  let ord = 0;
  for (const node of comprehensionsIn(terms)) {
    const bad = descendComprehension(node, scope, producedFinal, [...keyPrefix, ord]);
    ord += 1;
    if (bad !== null) return bad;
  }
  return null;
}

function collectBodyPos(body, scope, initial, keyPrefix) {
  const analysis = analyzeBody(body, scope, initial);
  const leftOut = new Map(analysis.remaining.map((entry) => [entry.literal, entry.required]));
  const joined = new Set(body.filter((literal) => !leftOut.has(literal)));
  // The produced set a comprehension at literal `i` may count on: a variable whose only binding is a
  // declaration after `i` does not bind a capture there (`[v | true]; v := 1` reports v), unless that
  // declaration itself stands unsafe, when its own variable is the one reported (`[v | true]; v := w`
  // reports w).
  const effectiveProduced = (i) => {
    const nonDeclBound = new Set(initial);
    for (const literal of body) {
      const declared = declarationsOf(literal);
      for (const name of literalOutputs(literal, scope.tree)) if (!declared.has(name)) nonDeclBound.add(name);
    }
    const effective = new Set(analysis.produced);
    body.forEach((literal, j) => {
      if (!joined.has(literal)) {
        for (const name of declarationsOf(literal)) effective.add(name);
        return;
      }
      if (j < i) return;
      for (const name of declarationsOf(literal)) if (!nonDeclBound.has(name)) effective.delete(name);
    });
    return effective;
  };
  for (let i = 0; i < body.length; i++) {
    const literal = body[i];
    const required = leftOut.get(literal);
    const descend = () => walkLiteral(literal, scope, effectiveProduced(i), {
      terms: descendTerms,
      body: (inner, innerScope, innerInitial, kp) => ({ body: inner, bad: collectBodyPos(inner, innerScope, innerInitial, kp) }),
    }, [...keyPrefix, i]);
    if (required !== undefined) {
      // A captured variable an unsafe declaration in this body declares is bound for the
      // comprehension: the declaration's own variable is reported at its literal, not this one
      // (`[v | true]; v := w` reports w).
      const missing = required.filter((name) => !analysis.produced.has(name)
        && !(scope.siblingDeclBound?.has(name) ?? false)
        && !(comprehensionsIn([literal.term ?? literal.domain]).some((compr) => capturedIn(compr, scope).has(name))
          && body.some((other) => declarationsOf(other).has(name) && !joined.has(other))));
      if (missing.length > 0) {
        const bad = collectMissing(literal, missing, scope, analysis, descend);
        if (bad !== null) return typeof bad === 'object' ? bad : { bad, key: [...keyPrefix, i] };
      }
    }
    const bad = descend();
    if (bad !== null) {
      // A variable an every body captures is reported at the every expression; one of its own at
      // the body literal (`every v in [1] { x >= 1 }; y = x` reports x before v, `every b in [1]
      // { a >= 1 }` reports b before a).
      if (literal.kind === 'Every' && typeof bad.bad === 'string') {
        const captured = new Set([...(scope.outsideVars ?? []), ...(scope.usageVars ?? [])]);
        bodyVars(body, captured);
        for (const name of patternSetOf(literal)) captured.delete(name);
        if (captured.has(bad.bad)) return { bad: bad.bad, key: [...keyPrefix, i] };
      }
      return bad;
    }
  }
  return null;
}

// The head variables a body declares or assigns stand bound for the head's own report (`p[v] := b`
// with `some v in xs` reports b; `p[x] := y` with `z = x` reports y).
function headBoundSet(rule, bodyProduced) {
  const bound = new Set(bodyProduced);
  for (const literal of rule.body) {
    for (const name of declarationsOf(literal)) bound.add(name);
    for (const name of assignRefsOf(literal)) bound.add(name);
  }
  return bound;
}

function isComplete(rule) {
  return rule.key === null && rule.value !== null && rule.value !== undefined;
}

// A rule's head candidate: a key-side or complete-value variable (the head pass, standing alone
// across rules), or the body's own first unsafe variable when the head variable is the one a
// comprehension literal binds circularly (`p := y` with `y = [false | y = a]` reports y).
function headCandidate(rule, tree, keyPrefix) {
  const { scope, initial, headTerms } = ruleScope(rule, tree);
  const body = analyzeBody(rule.body, scope, initial);
  const { required, keyRequired, produced } = headSafety(rule, scope, headBoundSet(rule, body.produced));
  const bodyBad = () => {
    const { produced: headProduced } = headSafety(rule, scope, body.produced);
    return descendTerms(headTerms, scope, headProduced, [...keyPrefix, -1])
      ?? collectBodyPos(rule.body, scope, initial, keyPrefix);
  };
  const judge = (name, kind) => {
    const capturedByHead = comprehensionsIn(headTerms).some((compr) => capturedIn(compr, scope).has(name));
    if (capturedByHead) return bodyBad() ?? { bad: name, key: [...keyPrefix, -1] };
    for (const literal of rule.body) {
      const bound = comprBoundVars(literal, tree);
      if (bound.size === 0) continue;
      const circular = comprehensionsIn([literal.term ?? literal.domain]).some((compr) => [...capturedIn(compr, scope)]
        .some((capturedName) => bound.has(capturedName) && !body.produced.has(capturedName)));
      if (circular && bound.has(name)) return bodyBad() ?? { bad: name, key: [...keyPrefix, -1] };
    }
    return { bad: name, key: kind === 'value' ? [...keyPrefix, rule.body.length] : [...keyPrefix, -1], headKind: kind };
  };
  for (const name of keyRequired) {
    if (!produced.has(name)) return judge(name, 'key');
  }
  if (isComplete(rule)) {
    for (const name of required) {
      if (!produced.has(name) && !keyRequired.includes(name)) return judge(name, 'value');
    }
  } else {
    for (const name of required) {
      if (!produced.has(name)) return judge(name, 'key');
    }
  }
  return null;
}

function ruleBodyCandidate(rule, tree, keyPrefix) {
  const { scope, initial, headTerms } = ruleScope(rule, tree);
  const body = analyzeBody(rule.body, scope, initial);
  const { produced } = headSafety(rule, scope, body.produced);
  return descendTerms(headTerms, scope, produced, [...keyPrefix, -1])
    ?? collectBodyPos(rule.body, scope, initial, keyPrefix);
}

/**
 * The safety candidates of the program's rules (part 'rules') or query (part 'query'): each rule's
 * head candidate (key-side or complete-value), and each scope's first body candidate, all with
 * source-order keys. OPA's head pass reports its variables alone, over every body variable.
 */
export function safetyCandidates(program, part) {
  if (part === 'query') {
    const scope = { outsideVars: new Set(), scopeNodes: program.query, tree: program.tree };
    const bad = collectBodyPos(program.query, scope, new Set(), []);
    return { heads: [], body: bad === null ? [] : [bad] };
  }
  const heads = [];
  const body = [];
  orderedModules(program.modules).forEach((mod, modIndex) => {
    mod.rules.forEach((rule, ruleIndex) => {
      for (let link = rule; link !== null; link = link.else) {
        const prefix = [modIndex, ruleIndex];
        const head = headCandidate(link, program.tree, prefix);
        if (head !== null && head.headKind !== undefined) heads.push({ ...head, rule: link });
        else if (head !== null) body.push(head);
        const bad = ruleBodyCandidate(link, program.tree, prefix);
        if (bad !== null) body.push({ ...bad, rule: link });
      }
    });
  });
  return { heads, body };
}

export function displayBad(bad) {
  return typeof bad === 'string' ? display(bad) : bad;
}

export { containsComprehension };

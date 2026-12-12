// Reference and unification safety, the term-level half of safety.js: a ref binds its key variables once
// its head is bound (a composite key is a pattern the ref's keys are matched against), and a unification
// binds pattern variables pair by pair once the other side's value is known — pairs wait for one another
// (`[x, y] = [y, 1]` binds both; `[x, y] = [y, x]` binds neither), except that a comprehension's captured
// variables must be produced before the unification, never by it (`[x, y] = [1, [z | z = x]]` is unsafe),
// and a pair whose kinds cannot match binds nothing (`[x] = 1` leaves x unsafe). A ref whose key is a
// comprehension with bound captured variables binds its head variable too (`xs[[1 | x = false]]` with x
// bound is safe in OPA; `xs[[1 | true]]` is not). `termSafety` and `segCaptured` arrive as parameters so
// this module needs nothing from safety.js. Strict requirements arrive as {name, inRefSeg}: a captured
// variable of a comprehension inside a ref key may be bound by the unification's own pattern variables
// (`data.xs[[b | z = 2; [b, z] = v]] = z` binds z), one anywhere else may not.

import { keyOf } from '../../core/value.js';
import { patternVars } from '../../compiler/modules/safety.js';
import { bodyVars, termVars } from './reads.js';
import { comprehensionsIn, headTermsOf } from './kinds.js';

const ROOTS = new Set(['data', 'input']);

function headBoundBySeg(ref, produced, scope, segCaptured) {
  for (const seg of ref.path) {
    const captured = segCaptured(seg, scope);
    if (captured !== null && captured.size > 0 && [...captured].every((name) => produced.has(name))) return true;
  }
  return false;
}

export function refSafety(ref, produced, required, scope, strict, termSafety, segCaptured) {
  let headBound;
  if (ref.head.kind === 'Var') {
    headBound = ROOTS.has(ref.head.name) || produced.has(ref.head.name)
      || headBoundBySeg(ref, produced, scope, segCaptured);
    if (headBound) produced.add(ref.head.name);
    else required.push(ref.head.name);
  } else {
    termSafety(ref.head, produced, required, scope, strict, false);
    headBound = true;
  }
  for (const seg of ref.path) {
    if (seg.kind === 'Var') {
      // A key variable the enclosing scope also names is read from that scope, not bound by the
      // ref's iteration (`[v | data.xs[i] != input.m[k]]; [y] = 2 + i` reports i); a head ref's
      // key variables bind for the head however they are captured.
      const capturedRead = !scope.bindRefSegs && !/^_\$\d+$/.test(seg.name)
        && (scope.outsideVars?.has(seg.name) ?? false) && !produced.has(seg.name);
      if (headBound && !capturedRead) produced.add(seg.name);
      else required.push(seg.name);
      continue;
    }
    // A composite key is a pattern the ref's keys are matched against (`r[[1, x]]` binds x): its pattern
    // variables bind once the ref's head is bound and everything else in the key is.
    const copy = new Set(produced);
    const req = [];
    termSafety(seg, copy, req, scope, strict, true);
    const pat = [];
    patternVars(seg, pat);
    // A key pattern variable a comprehension in the key captures is that comprehension's input, not
    // bound by the key (`ys[[k, 0]]` with k captured reports k, not ys); a key pattern variable the
    // enclosing scope names is read the same way.
    const captured = segCaptured(seg, scope);
    const bindable = pat.filter((name) => (captured === null || !captured.has(name) || produced.has(name))
      && (scope.bindRefSegs || /^_\$\d+$/.test(name) || !(scope.outsideVars?.has(name) ?? false) || produced.has(name)));
    if (headBound && req.every((name) => produced.has(name) || pat.includes(name))) {
      for (const name of copy) produced.add(name);
      for (const name of bindable) produced.add(name);
      for (const name of pat) if (!bindable.includes(name)) required.push(name);
    } else required.push(...req);
  }
}

// The pairs a unification comes down to: array items against array items, object values against the values of
// equal scalar keys, anything else whole. A pair binds its pattern variables once the other side's value is
// known, and pairs wait for one another (`[x, y] = [y, 1]` binds both; `[x, y] = [y, x]` binds neither).
// Arrays or objects of different lengths bind nothing (`[w] = []` reports w), and an object entry whose
// scalar key has no counterpart binds nothing (`{1: w} = {"a": true}` reports w).
export function collectPairs(a, b) {
  if (a.kind === 'ArrayTerm' && b.kind === 'ArrayTerm') {
    if (a.items.length !== b.items.length) return [];
    return a.items.flatMap((item, i) => collectPairs(item, b.items[i]));
  }
  if (a.kind === 'ObjectTerm' && b.kind === 'ObjectTerm') {
    if (a.entries.length !== b.entries.length) return [];
    const allScalar = [...a.entries, ...b.entries].every(([key]) => key.kind === 'Scalar');
    if (!allScalar) return [[a, b]];
    const pairs = [];
    for (const [key, value] of a.entries) {
      const match = b.entries.find(([k]) => keyOf(k.value) === keyOf(key.value));
      if (match !== undefined) pairs.push(...collectPairs(value, match[1]));
    }
    return pairs;
  }
  return [[a, b]];
}

const KINDS = { Scalar: 'scalar', Template: 'scalar', ArrayTerm: 'array', ArrayCompr: 'array', ObjectTerm: 'object', ObjectCompr: 'object', SetTerm: 'set', SetCompr: 'set' };

export function compatible(a, b) {
  const ka = KINDS[a.kind] ?? null;
  const kb = KINDS[b.kind] ?? null;
  return ka === null || kb === null || ka === kb;
}

function walkSegVars(term, pushVar) {
  if (term === null || term === undefined) return;
  if (term.kind === 'Ref') {
    for (const seg of term.path) {
      if (seg.kind === 'Var') pushVar(seg.name);
      else {
        const vars = [];
        patternVars(seg, vars);
        for (const name of vars) pushVar(name);
        walkSegVars(seg, pushVar);
      }
    }
    walkSegVars(term.head, pushVar);
    return;
  }
  for (const child of childrenOf(term)) walkSegVars(child, pushVar);
}

function childrenOf(term) {
  switch (term.kind) {
    case 'ArrayTerm':
    case 'SetTerm':
      return term.items;
    case 'ObjectTerm':
      return term.entries.flat();
    case 'Call':
      return term.args;
    case 'Template':
      return term.parts.filter((part) => typeof part !== 'string');
    default:
      return [];
  }
}

function orderRequired(a, b, allReq) {
  const ordered = [];
  const pushVar = (name) => {
    if (!ordered.includes(name)) ordered.push(name);
  };
  for (const [x, y] of collectPairs(a, b)) {
    for (const side of [x, y]) walkSegVars(side, pushVar);
    // A comprehension inside a side reports its own variables before the eq's pattern variable
    // (`a = [[x + y | x < 3]]` reports x, not a).
    for (const side of [x, y]) {
      for (const compr of comprehensionsIn([side])) {
        const vars = new Set();
        for (const head of headTermsOf(compr)) termVars(head, vars);
        bodyVars(compr.body, vars);
        for (const name of vars) pushVar(name);
      }
    }
    for (const side of [x, y]) if (side.kind === 'Var') pushVar(side.name);
    for (const side of [x, y]) {
      const vars = [];
      patternVars(side, vars);
      for (const name of vars) pushVar(name);
    }
  }
  const out = [];
  for (const name of ordered) if (allReq.includes(name)) out.push(name);
  for (const name of allReq) if (!ordered.includes(name)) out.push(name);
  return out;
}

// The pattern variables a unification binds: a set's elements bind nothing (`{x} = input.xs[_]`
// leaves x unsafe), as OPA's safety treats set patterns.
export function bindVars(term, out) {
  if (term.kind === 'Var') out.push(term.name);
  else if (term.kind === 'Ref' && term.head.kind === 'Var' && term.path.length === 0) out.push(term.head.name);
  else if (term.kind === 'ArrayTerm') for (const item of term.items) bindVars(item, out);
  else if (term.kind === 'ObjectTerm') for (const [, value] of term.entries) bindVars(value, out);
}

function bindPairs(pairs, bound, known) {
  for (let progress = true; progress;) {
    progress = false;
    for (const [x, y] of pairs) {
      for (const [term, pattern] of [[x, y], [y, x]]) {
        if (!compatible(term, pattern) || !known(term)) continue;
        const vars = [];
        bindVars(pattern, vars);
        for (const name of vars) {
          if (!bound.has(name)) {
            bound.add(name);
            progress = true;
          }
        }
      }
    }
  }
}

export function eqSafety(call, produced, required, scope, strict, termSafety, inSeg) {
  const [a, b] = call.args;
  const strictBefore = strict?.length ?? 0;
  const sides = [a, b].map((arg) => {
    const own = new Set(produced);
    const req = [];
    termSafety(arg, own, req, scope, strict, inSeg);
    return { own, req };
  });
  const eqPatterns = new Set();
  for (const arg of [a, b]) {
    const vars = [];
    patternVars(arg, vars);
    for (const name of vars) eqPatterns.add(name);
  }
  let bound = new Set([...produced, ...sides[0].own, ...sides[1].own]);
  const known = (term) => {
    const copy = new Set(bound);
    const req = [];
    const strictReq = [];
    termSafety(term, copy, req, scope, strictReq, inSeg);
    const strictOk = strictReq.every((entry) => produced.has(entry.name) || (scope.captureBound?.has(entry.name) ?? false)
      || (entry.inRefSeg && eqPatterns.has(entry.name)));
    if (!strictOk) return false;
    const segBound = new Set(strictReq.filter((entry) => entry.inRefSeg && eqPatterns.has(entry.name)).map((entry) => entry.name));
    if (!req.every((name) => bound.has(name) || segBound.has(name))) return false;
    for (const name of copy) bound.add(name);
    return true;
  };
  const pairs = collectPairs(a, b);
  bindPairs(pairs, bound, known);
  // The variables this unification still needs: every variable of its sides the pair fixpoint did
  // not bind — a pattern variable bound against a known counterpart (`[z, w] = [1, v]` binds z)
  // is no requirement, however unsafe the rest of the unification stands — and every captured
  // variable of a comprehension in its sides that nothing before this literal binds, however the
  // pairs bind it (`[x, y] = [1, [z | z = x]]` reports x).
  const unbound = [...sides[0].req, ...sides[1].req].filter((name) => !bound.has(name));
  for (const entry of (strict ?? []).slice(strictBefore)) {
    if (!produced.has(entry.name) && !(scope.captureBound?.has(entry.name) ?? false)
      && !(entry.inRefSeg && bound.has(entry.name)) && !unbound.includes(entry.name)) unbound.push(entry.name);
  }
  required.push(...orderRequired(a, b, unbound));
  for (const name of bound) produced.add(name);
}

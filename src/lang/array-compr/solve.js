// Solving a body's eq unification pair by pair (evaluate.js): a pair binds from its known side
// first — a side with a value that reads no fresh variable, then one only a fresh variable
// makes known — and a composite pair with neither side known splits into its inner pairs.

import { evaluate } from '../../core/eval.js';
import { equal } from '../../core/value.js';
import { bindVars } from './eq.js';
import {
  bodyKnown, captureCounted, commitReads, freshKnown, keyedEntries, knownValues, matchFresh, refSegFresh,
} from './fresh.js';
import { dynamicParts, plugged, refRooted } from './literals.js';
import { valueMatchError } from './match-error.js';

function* objectPairs(a, b, env) {
  if (a.entries.length !== b.entries.length) return;
  for (const [left, mid] of keyedEntries(a.entries, env)) {
    for (const [right, e] of keyedEntries(b.entries, mid)) {
      if (left.every((pair, i) => equal(pair[0], right[i][0]))) yield [left.map((pair, i) => [pair[1], right[i][1]]), e];
    }
  }
}

function structural(a, b, env) {
  if (a.kind === 'ArrayTerm' && b.kind === 'ArrayTerm') {
    return a.items.length === b.items.length ? [[a.items.map((item, i) => [item, b.items[i]]), env]] : [];
  }
  if (a.kind === 'ObjectTerm' && b.kind === 'ObjectTerm') return objectPairs(a, b, env);
  return null;
}

// A fresh variable the known side's own ref bound (a segment variable) is rebound there.
function segReboundState(known, env, e, state, iterateSegs) {
  let segState = state;
  const segs = iterateSegs ? [...refSegFresh(known, state, env)].filter((n) => state.fresh.has(n)) : [];
  for (const name of segs) {
    if (!e.isBound(name) || e.lookup(name) === env.lookup(name)) continue;
    const captured = env.lookup(name);
    const bound = e.lookup(name);
    segState = { ...segState, fresh: new Set(segState.fresh), rebound: new Set(segState.rebound), committed: new Set(segState.committed), mismatched: new Set(segState.mismatched), countedVars: new Set(segState.countedVars) };
    segState.fresh.delete(name);
    segState.committed.delete(name);
    segState.rebound.add(name);
    if (!equal(bound, captured)) {
      segState.mismatched.add(name);
      // A segment-bound mismatch a later literal reads fails plainly there.
      if (captureCounted(segState, name) && valueMatchError(bound, captured)) {
        segState.counted = true;
        segState.countedVars.add(name);
        segState.pending = segState.laterReads.has(name);
      }
    }
  }
  return segState;
}

function* bindPair(known, pattern, rest, env, state, refVars, laterEqReads, laterEqEqualReads = new Set()) {
  const read = commitReads(known, state);
  const source = refRooted(known, refVars) ? 'data' : 'ground';
  // A ref's fresh segment variables iterate only when the pattern binds (`data.m[k] = v`);
  // against a ground pattern the segment variable is read (`data.xs[x] = 20` keeps x).
  const patternBinds = [];
  bindVars(pattern, patternBinds);
  const iterateSegs = patternBinds.some((name) => laterEqReads.has(name))
    || [...refSegFresh(known, state, env)].some((name) => laterEqEqualReads.has(name));
  for (const [value, e] of knownValues(known, env, state, iterateSegs)) {
    const segState = segReboundState(known, env, e, read, iterateSegs);
    for (const [bound, s] of matchFresh(pattern, value, e, segState, source)) yield* solveFresh(rest, bound, s, refVars, laterEqReads);
  }
}

// Binds the first pair with a side `known` accepts, from that side; yields whether one bound.
function* tryKnown(pairs, env, state, refVars, laterEqReads, known) {
  for (let i = 0; i < pairs.length; i++) {
    const [a, b] = pairs[i];
    const rest = pairs.filter((_, j) => j !== i);
    if (known(a, env, state)) {
      yield* bindPair(a, b, rest, env, state, refVars, laterEqReads, state.laterEqEqualReads);
      return true;
    }
    if (known(b, env, state)) {
      yield* bindPair(b, a, rest, env, state, refVars, laterEqReads, state.laterEqEqualReads);
      return true;
    }
  }
  return false;
}

function* solveFresh(pairs, env, state, refVars, laterEqReads) {
  if (pairs.length === 0) {
    yield [env, state];
    return;
  }
  if (yield* tryKnown(pairs, env, state, refVars, laterEqReads, bodyKnown)) return;
  if (yield* tryKnown(pairs, env, state, refVars, laterEqReads, freshKnown)) return;
  const [[a, b], ...rest] = pairs;
  const parts = structural(a, b, env);
  if (parts !== null) {
    for (const [inner, e] of parts) yield* solveFresh([...inner, ...rest], e, state, refVars, laterEqReads);
  }
}

function* unifyPluggedFresh(a, b, parts, i, env, state, known, refVars, laterEqReads) {
  if (i === parts.length) {
    yield* solveFresh([[plugged(a, known), plugged(b, known)]], env, state, refVars, laterEqReads);
    return;
  }
  const read = commitReads(parts[i], state);
  for (const [value, e] of evaluate(parts[i], env)) {
    known.set(parts[i], { value });
    yield* unifyPluggedFresh(a, b, parts, i + 1, e, read, known, refVars, laterEqReads);
  }
}

/** The [env, state] pairs an eq call's unification yields under `env`. */
export function eqFresh(call, env, state, refVars, laterEqReads) {
  const [a, b] = call.args;
  const parts = dynamicParts(b, dynamicParts(a, []));
  return parts.length === 0 ? solveFresh([[a, b]], env, state, refVars, laterEqReads) : unifyPluggedFresh(a, b, parts, 0, env, state, new Map(), refVars, laterEqReads);
}

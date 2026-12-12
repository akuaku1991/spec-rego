// Unification with fresh captured variables (evaluate.js): a state is {fresh, rebound,
// committed, ...} — the captured variables not yet read or bound, and those this branch rebound
// (bound afresh) or committed (read as inputs). A fresh variable counts as open for binding;
// binding it checks its captured value and rebinds it to the body's value.

import { Env } from '../../core/env.js';
import { evaluate } from '../../core/eval.js';
import { num } from '../../core/number.js';
import { compare, equal, isArray, isObject, isSet } from '../../core/value.js';
import { bindVars } from './eq.js';
import { evaluatedKeys } from './literals.js';
import { valueMatchError } from './match-error.js';
import { readVars, termVars } from './reads.js';

export function isOpenFresh(term, env, state) {
  if (term.kind === 'Var') return state.fresh.has(term.name) || !env.isBound(term.name);
  if (term.kind === 'ArrayTerm') return term.items.some((item) => isOpenFresh(item, env, state));
  if (term.kind === 'ObjectTerm') return term.entries.some(([, value]) => isOpenFresh(value, env, state));
  return false;
}

/** The state after reading `term`: its fresh variables stand committed. */
export function commitReads(term, state) {
  const vars = new Set();
  termVars(term, vars);
  let next = state;
  for (const name of vars) {
    if (next.fresh.has(name)) {
      if (next === state) next = { ...state, fresh: new Set(state.fresh), committed: new Set(state.committed) };
      next.fresh.delete(name);
      next.committed.add(name);
    }
  }
  return next;
}

// Whether a capture mismatch on `name` is a match error: plain when a data/input ref bound
// the captured value, and for a rule variable a local ref bound, plain unless a later
// unification reads it.
export function captureCounted(state, name) {
  if (state.captureRef.has(name) || state.objectBound.has(name)) return false;
  if (state.segBound.has(name) && !state.captureVars.has(name)) return false;
  if (state.keyVars.has(name)) return (state.inModule && !state.ruleLocal.has(name)) || !state.comprBound.has(name);
  if (state.ruleLocal.has(name)) {
    if (state.isObjectCompr) return false;
    return state.laterEqualReads.has(name) || !state.headVars.has(name);
  }
  return true;
}

function* matchFreshVar(pattern, value, env, state, source, viaComposite) {
  if (state.fresh.has(pattern.name) || (viaComposite && state.committed.has(pattern.name) && state.captureVars.has(pattern.name))) {
    const captured = env.lookup(pattern.name);
    const next = { ...state, fresh: new Set(state.fresh), rebound: new Set(state.rebound), mismatched: new Set(state.mismatched) };
    next.fresh.delete(pattern.name);
    next.rebound.add(pattern.name);
    if (!equal(value, captured)) {
      next.mismatched.add(pattern.name);
      if (source !== 'data' && captureCounted(state, pattern.name) && valueMatchError(value, captured)) {
        next.counted = true;
        next.countedVars.add(pattern.name);
        if (!state.laterReads.has(pattern.name)) next.pending = true;
      }
    }
    yield [env.bind(pattern.name, value), next];
    return;
  }
  if (env.isBound(pattern.name)) {
    if (equal(env.lookup(pattern.name), value)) yield [env, state];
    return;
  }
  yield [env.bind(pattern.name, value), state];
}

// Binding a fresh variable binds it to the body's value even when that value differs from the
// captured one: the capture check runs at the body's end, over the envs that survive it (a
// later literal that discards the env discards the mismatch with it). A mismatch is a pending
// match error unless a data/input ref bound the variable, whose matching fails plainly.
export function* matchFresh(pattern, value, env, state, source, viaComposite = false) {
  if (pattern.kind === 'Var') {
    yield* matchFreshVar(pattern, value, env, state, source, viaComposite);
    return;
  }
  if (pattern.kind === 'ArrayTerm') {
    if (isArray(value) && value.length === pattern.items.length) yield* matchAllFresh(pattern.items, value, 0, env, state, source);
    return;
  }
  if (pattern.kind === 'ObjectTerm') {
    if (isObject(value) && value.size === pattern.entries.length) yield* matchObjectFresh(pattern, value, env, state, source);
    return;
  }
  const read = commitReads(pattern, state);
  for (const [v, e] of evaluate(pattern, env)) if (equal(v, value)) yield [e, read];
}

function* matchAllFresh(items, values, i, env, state, source) {
  if (i === items.length) {
    yield [env, state];
    return;
  }
  for (const [e, s] of matchFresh(items[i], values[i], env, state, source, true)) yield* matchAllFresh(items, values, i + 1, e, s, source);
}

function* keyed(entries, env) {
  for (const [keys, e] of evaluatedKeys(entries.map((entry) => entry[0]), 0, env, [])) {
    yield [keys.map((key, i) => [key, entries[i][1]]).sort((x, y) => compare(x[0], y[0])), e];
  }
}

function* matchKeyedFresh(pairs, value, i, env, state, source) {
  if (i === pairs.length) {
    yield [env, state];
    return;
  }
  const found = value.get(pairs[i][0]);
  if (found !== undefined) {
    for (const [e, s] of matchFresh(pairs[i][1], found, env, state, source, true)) yield* matchKeyedFresh(pairs, value, i + 1, e, s, source);
  }
}

function* matchObjectFresh(term, value, env, state, source) {
  for (const [pairs, e] of keyed(term.entries, env)) yield* matchKeyedFresh(pairs, value, 0, e, state, source);
}

/** The [pairs, env] an object term's entries take once their keys evaluate, sorted by key. */
export function* keyedEntries(entries, env) {
  yield* keyed(entries, env);
}

// Whether `term` has a value under `env` without reading a fresh variable: its variables are all
// bound and none fresh, and it evaluates. A pair binds from such a side before it binds from a
// side only a fresh variable makes known, as OPA's safety order takes the pairs.
export function bodyKnown(term, env, state) {
  const vars = new Set();
  readVars(term, vars);
  for (const name of vars) if (state.fresh.has(name) || !env.isBound(name)) return false;
  for (const value of evaluate(term, env)) { void value; return true; }
  return false;
}

// A ref whose segment variables are fresh iterates over them: they bind afresh, as the
// capture check then judges (`data.m[k] = v` with k captured binds k by iteration).
export function refSegFresh(term, state, env) {
  const out = new Set();
  if (term.kind !== 'Ref') return out;
  for (const seg of term.path) {
    const vars = new Set();
    termVars(seg, vars);
    for (const name of vars) if (state.fresh.has(name) || (env !== undefined && !env.isBound(name))) out.add(name);
  }
  return out;
}

function withoutVars(env, names) {
  let out = Env.of(env.ctx);
  for (const name of env.names()) if (!names.has(name)) out = out.bind(name, env.lookup(name));
  return out;
}

function collectionKeys(collection) {
  if (isObject(collection)) return [...collection.entries()].map(([key]) => key);
  if (isArray(collection)) return collection.map((_, index) => num(index));
  return isSet(collection) ? [...collection.values()] : [];
}

// A ref with fresh segment variables iterates them over the collection its prefix names, as
// OPA's ref matching binds them (`data.m[k] = v` with k captured binds k by iteration).
export function* refValues(term, env, segFresh, i = 0) {
  if (i === term.path.length) {
    yield* evaluate(term, env);
    return;
  }
  const seg = term.path[i];
  if (seg.kind === 'Var' && segFresh.has(seg.name)) {
    const prefix = i === 0 ? term.head : { ...term, path: term.path.slice(0, i) };
    for (const [collection, e] of evaluate(prefix, env)) {
      for (const key of collectionKeys(collection)) yield* refValues(term, e.bind(seg.name, key), segFresh, i + 1);
    }
    return;
  }
  yield* refValues(term, env, segFresh, i + 1);
}

export function* knownValues(term, env, state, iterateSegs = true) {
  if (term.kind !== 'Ref') {
    yield* evaluate(term, env);
    return;
  }
  const segFresh = refSegFresh(term, state, env);
  const iterate = new Set([...segFresh].filter((name) => iterateSegs || !env.isBound(name)));
  if (iterate.size === 0) {
    yield* evaluate(term, env);
    return;
  }
  yield* refValues(term, withoutVars(env, iterate), iterate);
}

export function freshKnown(term, env, state) {
  if (term.kind !== 'Var' && term.kind !== 'Ref') {
    const bindable = [];
    bindVars(term, bindable);
    if (bindable.some((name) => state.fresh.has(name))) return false;
  }
  if (term.kind === 'Ref') {
    for (const value of knownValues(term, env, state)) { void value; return true; }
    return false;
  }
  if (isOpenFresh(term, env, state) && term.kind !== 'Var') {
    const vars = new Set();
    termVars(term, vars);
    for (const name of vars) if (!env.isBound(name)) return false;
  }
  for (const value of evaluate(term, env)) { void value; return true; }
  return false;
}

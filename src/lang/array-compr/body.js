// Running a comprehension's body (evaluate.js): each literal transforms the branches — eq
// literals unify against fresh captures (solve.js), a negated eq's inner match error fails the
// body as OPA's negation does not swallow it, and the literals the core evaluates commit their
// reads and rebind their fresh binds. After each literal, an env whose rebound variable
// differs from its captured value is discarded there, as a match error when the mismatch is
// one (a data/input ref's pattern binding is not); a body that yields no env and saw a match
// error throws it.

import { CODES, regoError } from '../../core/errors.js';
import { evalLiteral } from '../../core/eval.js';
import { equal } from '../../core/value.js';
import { captureCounted, commitReads } from './fresh.js';
import { patternSetOf } from './kinds.js';
import {
  addSegVars, bodyBoundOf, builtinCall, literalBinds, literalReads, patternBoundOf, refForm,
  refPatternVars, refRooted,
} from './literals.js';
import { assignMatchError, eqMatchError, valueMatchError } from './match-error.js';
import { captureRefOf, comprBoundOf, markComprBound, markRefDerived } from './provenance.js';
import { termVars } from './reads.js';
import { eqFresh } from './solve.js';

// What the literals after index `li` read: eq reads, equal reads, and reads at all, which
// decide whether a mismatch is discarded now or judged by the literal that reads it.
function laterReadsOf(body, li) {
  const later = {
    laterEqReads: new Set(), laterReads: new Set(), laterEqEqualReads: new Set(), laterEqualReads: new Set(),
  };
  for (let j = li + 1; j < body.length; j++) {
    const laterEq = builtinCall(body[j], 'eq');
    if (laterEq !== null) {
      for (const side of laterEq.args) { termVars(side, later.laterEqReads); termVars(side, later.laterEqEqualReads); }
    }
    const laterEqual = builtinCall(body[j], 'equal');
    if (laterEqual !== null) {
      for (const side of laterEqual.args) { termVars(side, later.laterEqEqualReads); termVars(side, later.laterEqualReads); }
    }
    for (const term of literalReads(body[j])) termVars(term, later.laterReads);
    if (body[j].kind === 'Expr') termVars(body[j].term, later.laterReads);
  }
  return later;
}

// Whether a failing eq is a match error, given the variables ref matching bound plainly and
// the capture mismatches already counted.
function eqFailed(eq, e, state, ctx) {
  const plain = new Set([...state.eqPlain, ...ctx.wholeRefVars,
    ...[...ctx.segBound].filter((name) => !ctx.captureVars.has(name))]);
  const mismatched = new Set([...state.mismatched].filter((name) => state.countedVars.has(name)
    || state.outerKeyVars.has(name) || state.outerHeadRefVars.has(name)
    || (ctx.inModule && !state.eqPlain.has(name) && (ctx.refVars.has(name) || state.keyVars.has(name)))));
  return eqMatchError(eq, e, ctx.refVars, state.fresh, plain, mismatched);
}

function eqBranch(eq, e, state, ctx, next, laterEqReads) {
  let yielded = false;
  for (const [e2, s2] of eqFresh(eq, e, state, ctx.refVars, laterEqReads)) {
    yielded = true;
    next.push({ env: e2, state: s2 });
  }
  if (!yielded && eqFailed(eq, e, state, ctx)) ctx.matchError = true;
}

function negEqBranch(eq, e, state, ctx, next, laterEqReads) {
  let inner = false;
  let innerPending = false;
  let committed = new Set();
  for (const [, s2] of eqFresh(eq, e, state, ctx.refVars, laterEqReads)) {
    if ([...s2.mismatched].some((name) => !state.mismatched.has(name))) {
      if (s2.counted && !state.counted) innerPending = true;
      continue;
    }
    inner = true;
    committed = s2.committed;
    break;
  }
  if (inner) return;
  if (innerPending) {
    ctx.matchError = true;
    return;
  }
  const vars = new Set();
  termVars(eq.args[0], vars);
  termVars(eq.args[1], vars);
  for (const name of vars) if (state.fresh.has(name)) committed.add(name);
  if (eqFailed(eq, e, state, ctx)) {
    ctx.matchError = true;
    return;
  }
  const nextState = { ...state, fresh: new Set(state.fresh), committed: new Set(state.committed) };
  for (const name of committed) {
    nextState.fresh.delete(name);
    nextState.committed.add(name);
  }
  next.push({ env: e, state: nextState });
}

// Pattern variables a data/input ref binds mismatch plainly; segment variables do not.
function plainBindsOf(literal, assign, refVars) {
  const plainBinds = new Set();
  if (assign !== null && refRooted(assign.args[1], refVars)) termVars(assign.args[0], plainBinds);
  if (literal.kind === 'SomeIn' && refRooted(literal.domain, refVars)) {
    for (const name of patternSetOf(literal)) plainBinds.add(name);
  }
  return plainBinds;
}

function applyBinds(state, binds, plainBinds, e, e2, laterReads) {
  const freshAfter = new Set(state.fresh);
  const rebound = new Set(state.rebound);
  const mismatched = new Set(state.mismatched);
  let pending = state.pending;
  let counted = state.counted;
  for (const name of binds) {
    if (!freshAfter.delete(name)) continue;
    rebound.add(name);
    const captured = e.lookup(name);
    const value = e2.lookup(name);
    if (!equal(value, captured)) {
      mismatched.add(name);
      if (!plainBinds.has(name) && captureCounted(state, name) && valueMatchError(value, captured)) {
        counted = true;
        if (!laterReads.has(name)) pending = true;
      }
    }
  }
  return { ...state, fresh: freshAfter, rebound, mismatched, pending, counted };
}

function literalBranch(literal, assign, e, state, ctx, next, laterReads) {
  let yielded = false;
  for (const e2 of evalLiteral(literal, e)) {
    yielded = true;
    let nextState = state;
    for (const term of literalReads(literal)) nextState = commitReads(term, nextState);
    const binds = literalBinds(literal, e, e2);
    const plainBinds = plainBindsOf(literal, assign, ctx.refVars);
    next.push({ env: e2, state: applyBinds(nextState, binds, plainBinds, e, e2, laterReads) });
  }
  if (!yielded && assign !== null && assignMatchError(assign, e, ctx.refVars)) ctx.matchError = true;
}

// A `==` against a variable a composite pattern or ref bound unifies, as OPA's safety
// rewrite takes it (`[k, v] = xs[_]; k == "b"` match-errors on k = 1).
function asEqOf(literal, eq, ctx) {
  const equalCall = eq === null && !literal.negated ? builtinCall(literal, 'equal') : null;
  return equalCall !== null && equalCall.args.some((arg) => arg.kind === 'Var'
    && ctx.compositeBound.has(arg.name) && (ctx.captureVars.has(arg.name) || ctx.inModule))
    ? equalCall : eq;
}

function runBranch(literal, eq, assign, branch, ctx, next, later) {
  const state = { ...branch.state, laterReads: later.laterReads, laterEqEqualReads: later.laterEqEqualReads, laterEqualReads: later.laterEqualReads };
  const asEq = asEqOf(literal, eq, ctx);
  if (asEq !== null && !literal.negated) eqBranch(asEq, branch.env, state, ctx, next, later.laterEqReads);
  else if (eq !== null && literal.negated) negEqBranch(eq, branch.env, state, ctx, next, later.laterEqReads);
  else literalBranch(literal, assign, branch.env, state, ctx, next, later.laterReads);
}

// What a literal leaves bound for the ones after it: whole-ref variables, ref segment
// variables, and the variables a ref form bound.
function trackLiteral(literal, eq, ctx) {
  if (eq !== null) {
    for (const [side, other] of [[eq.args[0], eq.args[1]], [eq.args[1], eq.args[0]]]) {
      if (side.kind === 'Var' && other.kind === 'Ref') ctx.wholeRefVars.add(side.name);
    }
    for (const side of eq.args) if (side.kind === 'Ref') addSegVars(side, ctx.segBound);
  }
  if (literal.kind === 'Expr' && literal.term.kind === 'Ref') addSegVars(literal.term, ctx.segBound);
  if (refForm(literal, ctx.refVars)) {
    for (const name of refPatternVars(literal)) { ctx.refVars.add(name); ctx.refBoundAll.add(name); }
  }
}

// The capture check as each literal binds: a branch whose mismatched variables no later
// literal reads is discarded, as a match error when the mismatch counted.
function discardBranches(next, later, ctx) {
  return next.filter((branch) => {
    const active = [...branch.state.mismatched].filter((name) => !later.laterReads.has(name));
    if (active.length === 0) return true;
    if (ctx.inModule && [...branch.state.mismatched].some((name) => later.laterEqEqualReads.has(name))) {
      if (active.some((name) => branch.state.countedVars.has(name))) ctx.matchError = true;
      return true;
    }
    if (active.some((name) => branch.state.countedVars.has(name)) || (ctx.inModule && branch.state.counted)) ctx.matchError = true;
    return false;
  });
}

function initialState(env, fresh, captureVars, eqPlain, inModule, ruleLocal, headVars, keyVars, isObjectCompr, outerKeyVars, objectBound, outerHeadRefVars, segBound) {
  return {
    fresh: new Set(fresh), rebound: new Set(), committed: new Set(), mismatched: new Set(),
    countedVars: new Set(), pending: false, counted: false, laterReads: new Set(),
    laterEqEqualReads: new Set(), laterEqualReads: new Set(), captureRef: captureRefOf(env),
    eqPlain, ruleLocal, headVars, keyVars, isObjectCompr, inModule, outerKeyVars, objectBound,
    outerHeadRefVars, captureVars, segBound, comprBound: comprBoundOf(env),
  };
}

/** The envs the comprehension's body yields under `env`, match errors tracked, with the envs
 * the body reached mid-way. */
export function evalComprBody(body, env, fresh, captureVars, eqPlain, inModule, ruleLocal, headVars, keyVars, isObjectCompr, outerKeyVars, objectBound, outerHeadRefVars) {
  const segBound = new Set();
  const midEnvs = [];
  const ctx = {
    captureVars, inModule, compositeBound: bodyBoundOf(body, true), refVars: new Set(),
    wholeRefVars: new Set(), segBound, refBoundAll: new Set(), matchError: false,
  };
  let branches = [{ env, state: initialState(env, fresh, captureVars, eqPlain, inModule, ruleLocal, headVars, keyVars, isObjectCompr, outerKeyVars, objectBound, outerHeadRefVars, segBound) }];
  for (let li = 0; li < body.length; li++) {
    const literal = body[li];
    const later = laterReadsOf(body, li);
    const next = [];
    const eq = builtinCall(literal, 'eq');
    const assign = builtinCall(literal, 'assign');
    for (const branch of branches) runBranch(literal, eq, assign, branch, ctx, next, later);
    trackLiteral(literal, eq, ctx);
    for (const branch of next) midEnvs.push(branch.env);
    branches = discardBranches(next, later, ctx);
    if (branches.length === 0) break;
  }
  markRefDerived(env, ctx.refBoundAll);
  markComprBound(env, patternBoundOf(body));
  const surviving = branches.filter((branch) => branch.state.mismatched.size === 0);
  if (surviving.length === 0 && (ctx.matchError || branches.some((branch) => branch.state.counted && !branch.state.pending))) {
    throw regoError(CODES.type, 'match error');
  }
  return { envs: surviving.map((branch) => branch.env), midEnvs };
}

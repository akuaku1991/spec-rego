// OPA's match error, for comprehension bodies (DESIGN.md "Errors"): a unification that fails
// because the two sides' kinds or shapes cannot match (a string against a number, arrays of
// different lengths, objects of different keys) is a match error, remembered while the body
// backtracks; a body that yields no env and saw one throws it, where a same-kind inequality
// (`1 = 2`) is plain failure. A unification against a data/input ref's values fails plainly, as
// OPA's ref matching does, and so does one against a variable a ref bound. The diagnosis mirrors
// the unification leaf's pairing (its collectPairs shape) over evaluated values.

import { evaluate } from '../../core/eval.js';
import { equal, isArray, isObject, typeName } from '../../core/value.js';
import { dynamicParts, evaluatedKeys, plugged, refRooted } from './literals.js';
import { termVars } from './reads.js';

export { refRooted };

/** Whether unifying the ground values `a` and `b` fails as a match error. */
export function valueMatchError(a, b) {
  if (equal(a, b)) return false;
  const kind = typeName(a);
  if (kind !== typeName(b)) return true;
  if (kind === 'array') {
    if (a.length !== b.length) return true;
    return a.some((item, i) => valueMatchError(item, b[i]));
  }
  if (kind === 'object') {
    if (a.size !== b.size) return true;
    for (const [key, value] of a.entries()) {
      const other = b.get(key);
      if (other === undefined || valueMatchError(value, other)) return true;
    }
    return false;
  }
  if (kind === 'set') {
    if (a.size !== b.size) return false;
    // A set unification is a match error only when no element pair fails plainly: every pair is
    // equal or itself a match error (`{1, "a"} = {1, 2}` fails plainly, `{1} = {"a"}` errors).
    let any = false;
    for (const x of a.values()) {
      for (const y of b.values()) {
        if (equal(x, y)) continue;
        if (!valueMatchError(x, y)) return false;
        any = true;
      }
    }
    return any;
  }
  return false;
}

function isOpen(term, env) {
  if (term.kind === 'Var') return !env.isBound(term.name);
  if (term.kind === 'ArrayTerm') return term.items.some((item) => isOpen(item, env));
  if (term.kind === 'ObjectTerm') return term.entries.some(([, value]) => isOpen(value, env));
  return false;
}

function diagnoseObjectPattern(pattern, value, env, refVars, fresh, captureRef, refMode) {
  for (const [keys, e] of evaluatedKeys(pattern.entries.map((entry) => entry[0]), 0, env, [])) {
    if (keys.length !== value.size) return !refMode;
    let bad = false;
    for (let i = 0; i < keys.length; i++) {
      const found = value.get(keys[i]);
      if (found === undefined) return !refMode;
      if (matchDiagnose(pattern.entries[i][1], found, e, refVars, fresh, captureRef, refMode)) bad = true;
    }
    if (bad) return true;
  }
  return false;
}

function diagnoseVar(pattern, value, env, refVars, fresh, captureRef, refMode) {
  const plain = refMode
    ? fresh.has(pattern.name) || !env.isBound(pattern.name) || refVars.has(pattern.name) || captureRef.has(pattern.name)
    : !env.isBound(pattern.name) || captureRef.has(pattern.name);
  return plain ? false : valueMatchError(env.lookup(pattern.name), value);
}

// Diagnosing `pattern` against `value`. In ref mode the ref is matched structurally, so shape
// mismatches and the variables it binds fail plainly; only a variable already bound (by a
// ground unification, not as a fresh capture the ref binds) mismatches as a match error
// (`x = "a"; xs[_] = x` errors, where a captured `v` a ref binds does not).
function matchDiagnose(pattern, value, env, refVars, fresh = new Set(), captureRef = new Set(), refMode = false) {
  if (pattern.refPlain === true) return false;
  if (pattern.kind === 'Var') return diagnoseVar(pattern, value, env, refVars, fresh, captureRef, refMode);
  if (pattern.kind === 'ArrayTerm') {
    if (!isArray(value) || value.length !== pattern.items.length) return !refMode;
    return pattern.items.some((item, i) => matchDiagnose(item, value[i], env, refVars, fresh, captureRef, refMode));
  }
  if (pattern.kind === 'ObjectTerm') {
    if (!isObject(value)) return !refMode;
    return diagnoseObjectPattern(pattern, value, env, refVars, fresh, captureRef, refMode);
  }
  if (refMode || refRooted(pattern, refVars)) return false;
  for (const [v] of evaluate(pattern, env)) if (valueMatchError(v, value)) return true;
  return false;
}

// Two object terms diagnosed entry by entry once their keys evaluate: `leaf(i, j, keysA,
// keysB, env)` judges a matched pair; a key with no counterpart is a match error.
function diagnoseKeyed(a, b, env, checkLengths, leaf) {
  for (const [keysA, ea] of evaluatedKeys(a.entries.map((entry) => entry[0]), 0, env, [])) {
    for (const [keysB, eb] of evaluatedKeys(b.entries.map((entry) => entry[0]), 0, ea, [])) {
      if (checkLengths && keysA.length !== keysB.length) return true;
      let bad = false;
      for (let i = 0; i < keysA.length; i++) {
        const j = keysB.findIndex((key) => equal(key, keysA[i]));
        if (j === -1) return true;
        if (leaf(i, j, keysA, keysB, eb)) bad = true;
      }
      if (bad) return true;
    }
  }
  return false;
}

// Two closed terms against their values: a plugged ref part's mismatch is plain, as ref
// matching is (`[1] = [input.s]`), where a ground mismatch is a match error.
function comparePlugged(a, va, b, vb, env, refVars, captureRef = new Set()) {
  if (a.refPlain === true || b.refPlain === true) return false;
  if (a.kind === 'ArrayTerm' && b.kind === 'ArrayTerm') {
    if (va.length !== vb.length) return true;
    return a.items.some((item, i) => comparePlugged(item, va[i], b.items[i], vb[i], env, refVars));
  }
  if (a.kind === 'ObjectTerm' && b.kind === 'ObjectTerm') {
    if (va.size !== vb.size) return true;
    return diagnoseKeyed(a, b, env, false, (i, j, keysA, keysB, eb) => comparePlugged(
      a.entries[i][1], va.get(keysA[i]), b.entries[j][1], vb.get(keysB[j]), eb, refVars, captureRef));
  }
  if (a.kind === 'Var' && captureRef.has(a.name)) return false;
  if (b.kind === 'Var' && captureRef.has(b.name)) return false;
  return valueMatchError(va, vb);
}

function diagnoseAgainstRef(pattern, ref, env, refVars, fresh, captureRef) {
  const refMode = refRooted(ref, refVars);
  for (const [value, e] of evaluate(ref, env)) {
    if (matchDiagnose(pattern, value, e, refVars, fresh, captureRef, refMode)) return true;
  }
  return false;
}

function diagnoseClosed(a, b, env, refVars, fresh, captureRef) {
  if (a.kind === 'Ref') return diagnoseAgainstRef(b, a, env, refVars, fresh, captureRef);
  if (b.kind === 'Ref') return diagnoseAgainstRef(a, b, env, refVars, fresh, captureRef);
  const varsOf = (term) => {
    const vars = new Set();
    termVars(term, vars);
    return vars;
  };
  const aRef = [...varsOf(a)].some((name) => refVars.has(name));
  const bRef = [...varsOf(b)].some((name) => refVars.has(name));
  for (const [va, ea] of evaluate(a, env)) {
    for (const [vb] of evaluate(b, ea)) {
      if (aRef) {
        if (matchDiagnose(a, vb, ea, refVars, fresh, captureRef)) return true;
      } else if (bRef) {
        if (matchDiagnose(b, va, ea, refVars, fresh, captureRef)) return true;
      } else if (comparePlugged(a, va, b, vb, ea, refVars, captureRef)) return true;
    }
  }
  return false;
}

function diagnoseOpenPair(a, b, env, refVars, fresh, captureRef) {
  if (a.kind === 'ArrayTerm' && b.kind === 'ArrayTerm') {
    if (a.items.length !== b.items.length) return true;
    return a.items.some((item, i) => diagnosePair(item, b.items[i], env, refVars, fresh, captureRef));
  }
  if (a.kind === 'ObjectTerm' && b.kind === 'ObjectTerm') {
    return diagnoseKeyed(a, b, env, true, (i, j, keysA, keysB, eb) => diagnosePair(
      a.entries[i][1], b.entries[j][1], eb, refVars, fresh, captureRef));
  }
  return (a.kind === 'ArrayTerm' && b.kind === 'ObjectTerm')
    || (a.kind === 'ObjectTerm' && b.kind === 'ArrayTerm');
}

function diagnosePair(a, b, env, refVars, fresh = new Set(), captureRef = new Set()) {
  const openA = isOpen(a, env);
  const openB = isOpen(b, env);
  if (!openA && !openB) return diagnoseClosed(a, b, env, refVars, fresh, captureRef);
  if (openA && openB) return diagnoseOpenPair(a, b, env, refVars, fresh, captureRef);
  const [pattern, known] = openA ? [a, b] : [b, a];
  if (known.kind === 'Ref') return diagnoseAgainstRef(pattern, known, env, refVars, fresh, captureRef);
  for (const [value, e] of evaluate(known, env)) if (matchDiagnose(pattern, value, e, refVars, fresh, captureRef)) return true;
  return false;
}

function diagnosePlugged(a, b, parts, i, env, known, refVars, fresh, captureRef) {
  if (i === parts.length) return diagnosePair(plugged(a, known), plugged(b, known), env, refVars, fresh, captureRef);
  for (const [value, e] of evaluate(parts[i], env)) {
    known.set(parts[i], { value, plain: refRooted(parts[i], refVars) });
    if (diagnosePlugged(a, b, parts, i + 1, e, known, refVars, fresh, captureRef)) return true;
  }
  return false;
}

/** Whether the eq call `call`, failing under `env`, fails as a match error. `fresh` holds the
 * captured variables the body has not read or bound yet. */
export function eqMatchError(call, env, refVars, fresh = new Set(), captureRef = new Set(), mismatched = null) {
  // A `==` the module rewrite turned into a unification still fails plainly against a variable
  // a data/input ref bound, where a written `=` unification is a match error (`x = "a"` after
  // `[x, v] = input.pairs[_]` errors, `k == "b"` after `[k, v] = data.pairs[i]` does not) —
  // unless the variable's capture unification already failed, when the `==` unification's own
  // kind mismatch is the match error.
  if (mismatched !== null) captureRef = new Set([...captureRef, ...refVars].filter((name) => !mismatched.has(name)));
  const [a, b] = call.args;
  const parts = dynamicParts(b, dynamicParts(a, []));
  if (parts.length === 0) return diagnosePair(a, b, env, refVars, fresh, captureRef);
  return diagnosePlugged(a, b, parts, 0, env, new Map(), refVars, fresh, captureRef);
}

/** Whether the assign call `call`, failing under `env`, fails as a match error. */
export function assignMatchError(call, env, refVars) {
  const [pattern, term] = call.args;
  if (refRooted(term, refVars)) return false;
  for (const [value, e] of evaluate(term, env)) if (matchDiagnose(pattern, value, e, refVars)) return true;
  return false;
}

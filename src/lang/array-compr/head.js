// A comprehension's head before and after its body (evaluate.js): the head refs whose segment
// variables iterate before the body runs, and the comprehensions nested in the head that OPA's
// rewrite lifts out of it, evaluated even when the body yields no env.

import { walk } from '../../core/ast-walk.js';
import { evaluate } from '../../core/eval.js';
import { refValues } from './fresh.js';
import { bodyBoundOf, visitHeadTerms } from './literals.js';
import { termVars } from './reads.js';

const COMPREHENSIONS = new Set(['ArrayCompr', 'SetCompr', 'ObjectCompr']);

const variables = new WeakMap();

export function variablesOf(node) {
  if (!variables.has(node)) {
    const out = new Set();
    walk([node], (inner) => {
      if (inner.kind === 'Var') out.add(inner.name);
    });
    variables.set(node, out);
  }
  return variables.get(node);
}

// A head ref's segment variable the body only reads (`{data.m[k] | k != "a"}`) is bound by
// the head ref iterating, before the body runs: the envs to start the body from, or null.
export function headSegEnvs(node, env) {
  const bodyBound = bodyBoundOf(node.body);
  const refs = [];
  visitHeadTerms(node, (term) => {
    if (COMPREHENSIONS.has(term.kind)) return 'skip';
    if (term.kind === 'Ref') {
      const segs = new Set();
      for (const seg of term.path) {
        const vars = new Set();
        termVars(seg, vars);
        for (const name of vars) if (!env.isBound(name) && !bodyBound.has(name)) segs.add(name);
      }
      if (segs.size > 0 && (term.head.kind !== 'Var' || term.head.name === 'data' || term.head.name === 'input' || env.isBound(term.head.name))) refs.push([term, segs]);
    }
    return undefined;
  });
  if (refs.length === 0) return null;
  let envs = [env];
  for (const [ref, segs] of refs) {
    const next = [];
    for (const start of envs) {
      const todo = new Set([...segs].filter((name) => !start.isBound(name)));
      if (todo.size === 0) { next.push(start); continue; }
      for (const [, e] of refValues(ref, start, todo)) next.push(e);
    }
    envs = next;
  }
  return envs;
}

function drain(term, env) {
  for (const value of evaluate(term, env)) void value; // errors surface; values are the head's
}

function bodyTermVars(body) {
  const out = new Set();
  for (const literal of body) if (literal.kind === 'Expr') termVars(literal.term, out);
  return out;
}

// Comprehensions nested in the head whose captures the enclosing env already binds are
// evaluated even when the body yields no env, as OPA's rewrite lifts them out of the head
// (a match error in one surfaces over an undefined body).
export function evalHeadNested(node, env, midEnvs = []) {
  const nested = [];
  visitHeadTerms(node, (term) => {
    if (COMPREHENSIONS.has(term.kind)) {
      nested.push(term);
      return 'skip';
    }
    return undefined;
  });
  const bodyVars = bodyTermVars(node.body);
  for (const inner of nested) {
    const vars = variablesOf(inner);
    // Only when no variable it captures is bound by the body alone (those are unbound here,
    // and its lifted expr would wait on the body).
    const needsBody = [...vars].some((name) => bodyVars.has(name) && !env.isBound(name));
    if (!needsBody) {
      // The lifted expression is placed where its captures are bound: a nested comprehension
      // capturing a bound variable is evaluated even when the body plainly yields nothing,
      // where one capturing nothing waits on the body.
      const capturesBound = [...vars].some((name) => env.isBound(name));
      if (!capturesBound && midEnvs.length === 0) continue;
      drain(inner, env);
      continue;
    }
    // A nested comprehension whose captures the body binds is lifted to an expression placed
    // once those captures are bound, before later body literals can kill the env: its errors
    // surface from the envs the body reached mid-way.
    for (const midEnv of midEnvs) {
      if ([...vars].some((name) => bodyVars.has(name) && !midEnv.isBound(name))) continue;
      drain(inner, midEnv);
    }
  }
}

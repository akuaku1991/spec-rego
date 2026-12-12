// Evaluating a comprehension, for all three kinds (DESIGN.md "Evaluation"). A comprehension runs its body under
// the bindings around it, its own variables unbound: a variable the enclosing env binds is captured, fresh until
// the body reads or binds it. A unification that binds a fresh captured variable from a value the body produces
// binds it afresh — the head reads the body's binding, its spelling included (`x = 1` around
// `[x | xs = [1.0, 1]; xs[_] = x]` collects 1.0 then 1) — while one that reads it first commits the captured
// binding (`[y | y = x; x = 1.0]` keeps y at the captured 1). A captured variable a builtin reads before the
// body literal that binds it is OPA's internal error, as OPA reports it. Nothing the body binds escapes: the
// comprehension yields its one value under the env it was given. For each env the body yields, the head is
// evaluated with its iterating refs run first, as OPA takes a term's refs out to expressions of their own, so a
// variable a head ref iterates over is bound for the whole head (`[x, xs[x]]`, `{i: xs[i]}`). A head that is
// undefined for a body env contributes nothing; a builtin error in the body is the evaluation core's, strict or
// not, exactly as in any body. A body that yields no env and saw a match error throws it (match-error.js).
// The body itself runs in body.js, fresh-capture unification in fresh.js/solve.js, the head's
// lifted refs and nested comprehensions in head.js, and binding provenance in provenance.js.

import { CODES, regoError } from '../../core/errors.js';
import { evaluate } from '../../core/eval.js';
import { ready } from '../../core/iteration.js';
import { evalComprBody } from './body.js';
import { evalHeadNested, headSegEnvs, variablesOf } from './head.js';
import { headTermsOf } from './kinds.js';
import { patternBoundOf } from './literals.js';
import {
  captureRefOf, comprBoundOf, comprCapturedOf, enclosingHeadRefVars, enclosingKeyVars, enclosingObjectBound,
  headCaptures, headRefVars, markComprCaptured, markRefDerived, ruleRefVars,
} from './provenance.js';
import { termVars } from './reads.js';
import { analyzeBody, literalSafety } from './safety.js';

function isCheckedCall(literal) {
  return literal.kind === 'Expr' && !literal.negated && literal.term.kind === 'Call'
    && literal.term.target?.kind === 'builtin' && literal.term.target.name !== 'eq'
    && literal.term.target.name !== 'assign';
}

function operandIndex(literal, name) {
  return literal.term.args.findIndex((arg) => {
    const vars = new Set();
    termVars(arg, vars);
    return vars.has(name);
  });
}

// A builtin call reading a captured variable before the body literal that binds it is OPA's internal
// error: safety bound the variable inside the body, so evaluation reaches the call with it unbound
// (`x = 3; a = [input.a | x == 2; input.xs[_] = x]`; the eq first, `x = 1; x == 2`, unifies the
// captured value instead).
function checkOperands(node, env, inner, ruleBound = new Set()) {
  const captured = new Set(env.names());
  const boundInside = analyzeBody(node.body, inner, new Set()).produced;
  for (const name of headRefVars(node)) boundInside.add(name);
  const comprBound = comprBoundOf(env);
  const patternBound = patternBoundOf(node.body, true);
  const comprCaptured = comprCapturedOf(env);
  let bound = new Set();
  for (const literal of node.body) {
    if (isCheckedCall(literal)) {
      for (const name of literalSafety(literal, bound, inner).required) {
        if (!captured.has(name) || !boundInside.has(name) || comprBound.has(name)
          || ruleBound.has(name) || patternBound.has(name) || comprCaptured.has(name)) continue;
        const operand = operandIndex(literal, name);
        if (operand >= 0) {
          throw regoError(CODES.evalInternal, `built-in function ${literal.term.target.name} called with operand ${operand + 1} that requires evaluation: ${name}`);
        }
      }
    }
    bound = literalSafety(literal, bound, inner).produced;
  }
}

function scopedCompr(node, env) {
  const inner = { outsideVars: new Set(), scopeNodes: [...headTermsOf(node), ...node.body], tree: env.ctx.tree };
  const vars = variablesOf(node);
  const committed = headCaptures(node, env);
  const fresh = env.names().filter((name) => vars.has(name) && !committed.has(name));
  const ruleRefs = ruleRefVars(node, env.ctx.tree ?? env.ctx.program);
  checkOperands(node, env, inner, ruleRefs.pattern);
  markComprCaptured(env, env.names().filter((name) => vars.has(name)));
  const eqPlain = new Set([...captureRefOf(env), ...ruleRefs.data]);
  markRefDerived(env, ruleRefs.data);
  const headVars = new Set();
  for (const term of headTermsOf(node)) termVars(term, headVars);
  const keyVars = new Set();
  if (node.kind === 'ObjectCompr') termVars(node.key, keyVars);
  const tree = env.ctx.tree ?? env.ctx.program;
  const run = (startEnv) => evalComprBody(node.body, startEnv, fresh,
    new Set(env.names().filter((name) => vars.has(name))), eqPlain, ruleRefs.inModule,
    ruleRefs.local, headVars, keyVars, node.kind === 'ObjectCompr', enclosingKeyVars(node, tree),
    enclosingObjectBound(node, tree), enclosingHeadRefVars(node, tree));
  const starts = headSegEnvs(node, env);
  if (starts === null) return run(env);
  const envs = [];
  const midEnvs = [];
  for (const start of starts) {
    const got = run(start);
    envs.push(...got.envs);
    midEnvs.push(...got.midEnvs);
  }
  return { envs, midEnvs };
}

/** The [value, env] pairs of an array or set comprehension's head, one per value it takes. */
export function* comprValues(node, env) {
  const refVars = headRefVars(node);
  const { envs: bodyEnvs, midEnvs } = scopedCompr(node, env);
  if (bodyEnvs.length === 0) evalHeadNested(node, env, midEnvs);
  for (const bodyEnv of bodyEnvs) {
    markRefDerived(bodyEnv, [...refVars].filter((name) => !bodyEnv.isBound(name)));
    for (const readyEnv of ready([node.term], bodyEnv, evaluate)) {
      yield* evaluate(node.term, readyEnv);
    }
  }
}

/** The [key, value] pairs of an object comprehension's head, in the order its body yields them. */
export function* comprPairs(node, env) {
  const refVars = headRefVars(node);
  const { envs: bodyEnvs, midEnvs } = scopedCompr(node, env);
  if (bodyEnvs.length === 0) evalHeadNested(node, env, midEnvs);
  for (const bodyEnv of bodyEnvs) {
    markRefDerived(bodyEnv, [...refVars].filter((name) => !bodyEnv.isBound(name)));
    for (const readyEnv of ready([node.key, node.value], bodyEnv, evaluate)) {
      for (const [key, keyEnv] of evaluate(node.key, readyEnv)) {
        for (const [value] of evaluate(node.value, keyEnv)) yield [key, value];
      }
    }
  }
}

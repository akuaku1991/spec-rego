// Where a captured variable's binding came from (evaluate.js): variables a data/input ref, a
// comprehension pattern, or an enclosing comprehension or rule bound, whose capture mismatches
// fail plainly rather than as match errors, in nested comprehensions too. The per-context sets
// ride WeakMaps keyed by the evaluation context; the enclosing sets are read off the tree.

import { walk } from '../../core/ast-walk.js';
import { headTermsOf } from './kinds.js';
import {
  addSegVars, bodyBoundOf, builtinCall, containsNode, groundBoundOf, patternBoundOf, refForm,
  refPatternVars, visitHeadTerms,
} from './literals.js';
import { termVars } from './reads.js';

const refDerived = new WeakMap();
const comprBoundSets = new WeakMap();
const comprCapturedSets = new WeakMap();

export function captureRefOf(env) {
  return refDerived.get(env.ctx) ?? new Set();
}

export function comprBoundOf(env) {
  return comprBoundSets.get(env.ctx) ?? new Set();
}

export function comprCapturedOf(env) {
  return comprCapturedSets.get(env.ctx) ?? new Set();
}

export function markInto(map, env, names) {
  let set = map.get(env.ctx);
  if (set === undefined) {
    set = new Set();
    map.set(env.ctx, set);
  }
  for (const name of names) set.add(name);
}

export function markComprBound(env, names) {
  markInto(comprBoundSets, env, names);
}

export function markRefDerived(env, names) {
  markInto(refDerived, env, names);
}

export function markComprCaptured(env, names) {
  markInto(comprCapturedSets, env, names);
}

const COMPREHENSIONS = new Set(['ArrayCompr', 'SetCompr', 'ObjectCompr']);

// A captured variable a comprehension nested in the head binds again stands committed: the
// nested body reads it as its own capture, so the body's binding does not respell it
// (`x = 1; {[[x, x], {1 | xs[_] = x}] | xs[_] = x}` collects [1, 1], not [1.0, 1.0]).
export function headCaptures(node, env) {
  const out = new Set();
  const bound = new Set(env.names());
  for (const term of headTermsOf(node)) {
    walk([term], (inner) => {
      if (inner !== node && COMPREHENSIONS.has(inner.kind)) {
        for (const name of groundBoundOf(inner.body)) if (bound.has(name)) out.add(name);
      }
    });
  }
  return out;
}

// The variables the head's own refs bind as they iterate (`data.m[k]` in a head binds k): a
// nested comprehension capturing one captures a ref-bound value.
export function headRefVars(node) {
  const out = new Set();
  visitHeadTerms(node, (term) => {
    if (COMPREHENSIONS.has(term.kind)) return 'skip';
    if (term.kind === 'Ref') addSegVars(term, out);
    return undefined;
  });
  return out;
}

function ruleHeads(rule) {
  return [rule.value, rule.key, ...(rule.ref?.path ?? [])].filter((term) => term !== null && term !== undefined);
}

function literalAnyRef(literal, eq, assign) {
  return (eq !== null && eq.args.some((side) => side.kind === 'Ref'))
    || (assign !== null && assign.args[1].kind === 'Ref')
    || (literal.kind === 'Expr' && literal.term.kind === 'Ref');
}

function collectRuleLiteral(literal, acc) {
  const eq = builtinCall(literal, 'eq');
  const assign = builtinCall(literal, 'assign');
  if (!literalAnyRef(literal, eq, assign)) return;
  const target = refForm(literal, acc.all) ? acc.data : acc.local;
  for (const name of refPatternVars(literal)) { acc.all.add(name); target.add(name); }
  if (eq !== null) {
    for (const side of eq.args) if (side.kind === 'Ref') { addSegVars(side, acc.all); addSegVars(side, target); }
  }
  if (literal.kind === 'Expr' && literal.term.kind === 'Ref') {
    addSegVars(literal.term, acc.all);
    addSegVars(literal.term, target);
  }
}

function collectRule(rule, acc) {
  for (const arg of rule.args ?? []) termVars(arg, acc.data);
  for (const name of patternBoundOf(rule.body ?? [])) acc.pattern.add(name);
  for (const literal of rule.body ?? []) collectRuleLiteral(literal, acc);
}

// The variables a rule body binds through data/input refs, for a comprehension in its head:
// captures of them mismatch plainly, as ref matching does.
export function ruleRefVars(node, tree) {
  const acc = { all: new Set(), data: new Set(), local: new Set(), pattern: new Set(), inModule: false };
  if (tree === undefined || tree === null) return acc;
  for (const mod of tree.modules ?? []) {
    for (const rule of mod.rules ?? []) {
      for (let r = rule; r !== null && r !== undefined; r = r.else) {
        if (!ruleHeads(r).some((term) => containsNode(term, node))) continue;
        acc.inModule = true;
        collectRule(r, acc);
      }
    }
  }
  return acc;
}

// The variables comprehensions enclosing `node` contribute through `collect`, read off the tree.
function enclosingVars(node, tree, kinds, collect) {
  const out = new Set();
  if (tree === undefined || tree === null) return out;
  walk([tree], (n) => {
    if (kinds.has(n.kind) && n !== node && containsNode(n, node)) collect(n, out);
  });
  return out;
}

// The key variables of object comprehensions enclosing `node` (its capture unification for
// one of those is a match error when it fails, as the key's own unification).
export function enclosingKeyVars(node, tree) {
  return enclosingVars(node, tree, new Set(['ObjectCompr']), (n, out) => termVars(n.key, out));
}

// The variables enclosing object comprehensions' bodies bind: a capture of one is bound by
// object-comprehension matching, whose capture unification fails plainly.
export function enclosingObjectBound(node, tree) {
  return enclosingVars(node, tree, new Set(['ObjectCompr']), (n, out) => {
    for (const name of bodyBoundOf(n.body)) out.add(name);
  });
}

// The segment variables of head refs of comprehensions enclosing `node`.
export function enclosingHeadRefVars(node, tree) {
  return enclosingVars(node, tree, COMPREHENSIONS, (n, out) => {
    for (const name of headRefVars(n)) out.add(name);
  });
}


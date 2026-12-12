// The array-compr leaf's compile hooks: after the stages, its own safety analysis speaks for the
// comprehension scopes (the modules stage's check does not know comprehensions), then locals are
// renamed and bodies reordered. A stage refusal is reviewed by collecting every error OPA would
// report — locals, conflicting rules, undefined functions, unsafe variables — and standing the
// first by source location, as OPA's error list is sorted: safety is skipped when a function or
// conflict error stands, and a rule's unsafe head variables stand alone over body safety.

import { afterStages, onStageError } from '../../core/compile.js';
import { CODES, regoError } from '../../core/errors.js';
import { ruleOf } from '../../core/registry.js';
import { displayBad, safetyCandidates } from './collect.js';
import { compareKeys, containsComprehension, renameDeclaration, renameUnusedDeclarations } from './kinds.js';
import { conflictsCandidate, functionsCandidates } from './candidates.js';
import { localsCandidates } from './locals.js';
import { functionRecursion } from './recursion.js';
import { renameComprehensionLocals } from './rename.js';
import { reorderProgram } from './reorder.js';

const unsafeError = (name) => regoError(CODES.unsafeVar, `var ${name} is unsafe`);
const UNUSED = /^declared var .* unused$/;
const UNDEFINED = /^(undefined function |function .* has arity )/;
const CONFLICTING = /^conflicting rules /;

function throwCandidate(candidate) {
  const { bad } = candidate;
  if (candidate.stage === 'safety') throw unsafeError(displayBad(bad));
  if (typeof bad === 'object' && bad.clash !== undefined) throw regoError(CODES.compile, bad.clash);
  if (typeof bad === 'object' && bad.unused !== undefined) throw regoError(CODES.compile, `declared var ${bad.unused} unused`);
  throw regoError(CODES.compile, `var ${bad.above} referenced above`);
}

const STAGE_ORDER = { locals: 0, conflicts: 1, functions: 1, types: 1, safety: 2, unused: 3 };

function minCandidate(candidates) {
  let best = null;
  for (const candidate of candidates) {
    if (best === null) {
      best = candidate;
      continue;
    }
    const byStage = STAGE_ORDER[candidate.stage] - STAGE_ORDER[best.stage];
    if (byStage < 0 || (byStage === 0 && compareKeys(candidate.key, best.key) < 0)) best = candidate;
  }
  return best;
}

// The first error OPA would report for the modules, or null. OPA's stages fail in order — locals
// (referenced/assigned above), then conflicts and function/type errors, then safety, then unused
// names — so a candidate of an earlier stage stands over every later one wherever it sits; within
// a stage the earliest source location stands. A head unsafe variable stands alone over body
// safety, as OPA's head check reports it by itself.
function moduleCandidate(program) {
  const locals = localsCandidates(program, 'rules');
  const above = locals.filter((c) => c.bad.unused === undefined).map((c) => ({ ...c, stage: 'locals' }));
  if (above.length > 0) return minCandidate(above);
  const conflicts = conflictsCandidate(program);
  const functions = functionsCandidates(program, 'rules').filter((c) => c.stage === 'functions');
  if (conflicts !== null || functions.length > 0) {
    return minCandidate([...(conflicts !== null ? [conflicts] : []), ...functions]);
  }
  const safety = safetyCandidates(program, 'rules');
  if (safety.heads.length > 0) return minCandidate(safety.heads.map((head) => ({ ...head, stage: 'safety' })));
  if (safety.body.length > 0) return minCandidate(safety.body.map((bad) => ({ ...bad, stage: 'safety' })));
  const unused = locals.filter((c) => c.bad.unused !== undefined).map((c) => ({ ...c, stage: 'unused' }));
  return unused.length > 0 ? minCandidate(unused) : null;
}

// The first error OPA would report for the query, or null: locals, then function errors, then
// safety, then unused names (the stage order moduleCandidate follows).
function queryCandidate(program) {
  const locals = localsCandidates(program, 'query');
  const above = locals.filter((c) => c.bad.unused === undefined).map((c) => ({ ...c, stage: 'locals' }));
  if (above.length > 0) return minCandidate(above);
  const functions = functionsCandidates(program, 'query').filter((c) => c.stage === 'functions');
  if (functions.length > 0) return minCandidate(functions);
  const safety = safetyCandidates(program, 'query');
  if (safety.body.length > 0) return { ...safety.body[0], stage: 'safety' };
  const unused = locals.filter((c) => c.bad.unused !== undefined).map((c) => ({ ...c, stage: 'unused' }));
  return unused.length > 0 ? minCandidate(unused) : null;
}

function actOn(candidate) {
  if (candidate === null) return false;
  if (candidate.stage === 'conflicts') throw regoError(CODES.type, candidate.bad);
  if (candidate.stage === 'functions' || candidate.stage === 'types') return false;
  throwCandidate(candidate);
  return true;
}

// The one pre-stage walk the compiler makes is the complete leaf's prepare hook; wrap it so unused
// `every` and bare `some` names are read as wildcards before any stage judges them out of order, and
// a declaration whose locals error OPA would report after a function or conflict error is renamed
// past the locals stage's check, which would otherwise report it first.
const completeRule = ruleOf('complete');
if (completeRule !== null && typeof completeRule === 'object' && typeof completeRule.prepare === 'function') {
  const prepareComplete = completeRule.prepare;
  completeRule.prepare = (program) => {
    renameUnusedDeclarations(program);
    const locals = localsCandidates(program, 'rules').map((c) => ({ ...c, stage: 'locals' }));
    const fatal = locals.filter((c) => !c.compr && c.bad.unused === undefined);
    const conflicts = conflictsCandidate(program);
    const functions = functionsCandidates(program, 'rules');
    const pool = conflicts !== null ? [...locals, conflicts] : [...locals, ...functions];
    const min = fatal.length > 0 ? null : minCandidate(pool);
    if (min !== null && min.stage !== 'locals') {
      for (const candidate of locals) {
        if (candidate.rename && compareKeys(candidate.key, min.key) > 0) {
          renameDeclaration(candidate.rename.body, candidate.rename.name, candidate.rename.fromIndex, candidate.rename.headTerms ?? []);
        }
      }
      for (const candidate of localsCandidates(program, 'query')) {
        if (candidate.rename) renameDeclaration(candidate.rename.body, candidate.rename.name, candidate.rename.fromIndex, candidate.rename.headTerms ?? []);
      }
    }
    prepareComplete(program);
  };
}

afterStages((program) => {
  if (!programHasComprehension(program)) return;
  const module = moduleCandidate(program);
  if (module !== null) actOn(module);
  const query = queryCandidate(program);
  if (query !== null && query.stage !== 'functions') throwCandidate(query);
  renameComprehensionLocals(program);
  reorderProgram(program);
});

function programHasComprehension(program) {
  if (containsComprehension(program.query)) return true;
  for (const mod of program.modules) {
    for (const rule of mod.rules) {
      for (let link = rule; link !== null; link = link.else) {
        if (containsComprehension([...(link.args ?? []), ...link.ref.path, link.key, link.value, ...link.body])) return true;
      }
    }
  }
  return false;
}

function preSafety(error) {
  if (error?.code === CODES.compile && !UNUSED.test(error.message ?? '')) return true;
  return error?.code === CODES.type && CONFLICTING.test(error.message ?? '');
}

function reviewable(stage, error, program) {
  if (stage !== 'modules' && stage !== 'locals' && stage !== 'declarations' && stage !== 'types') return false;
  if (stage === 'declarations' && !UNUSED.test(error?.message ?? '')) return false;
  if (stage !== 'locals' && stage !== 'declarations' && preSafety(error) && !CONFLICTING.test(error?.message ?? '')) return false;
  return programHasComprehension(program);
}

function acceptStage(stage, error) {
  if (stage === 'locals') return /referenced above|assigned above|declared above|declared var .* unused/.test(error?.message ?? '');
  if (stage === 'declarations') return true;
  if (error?.code === CODES.type && UNDEFINED.test(error.message)) return false;
  return error?.code === CODES.unsafeVar || UNUSED.test(error?.message ?? '');
}

onStageError((stage, error, program) => {
  if (!reviewable(stage, error, program)) return false;
  const module = moduleCandidate(program);
  if (module !== null) return actOn(module);
  const recursion = functionRecursion(program);
  if (recursion !== null) throw recursion;
  const query = queryCandidate(program);
  if (query !== null) return actOn(query);
  return acceptStage(stage, error);
});

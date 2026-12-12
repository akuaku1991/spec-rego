// L026-array-compr: array comprehensions `[t | body]` (DESIGN.md "Leaves"). Expected outcomes are OPA v1.23.0's.

import assert from 'node:assert/strict';
import { test } from 'node:test';
import { rego } from '../src/index.js';

const input = '{"xs":[3,1,2],"a":5,"users":[{"name":"alice","age":30},{"name":"bob","age":20}]}';
const data = '{"xs":[10,20],"m":{"a":1,"b":2}}';
const run = (query, extra = {}) => rego({ query, input, data, ...extra });
const bindings = (query, extra) => JSON.parse(run(query, extra)).map((row) => JSON.stringify(row.bindings ?? {}));

function unsafe(query, name) {
  assert.throws(() => run(query), (err) => {
    assert.deepEqual([err.name, err.code, err.message], ['RegoError', 'rego_unsafe_var_error', `var ${name} is unsafe`]);
    return true;
  });
}

test('the values in body order', () => {
  assert.deepEqual(bindings('a = [x | x = input.xs[_]]'), ['{"a":[3,1,2]}']);
  assert.deepEqual(bindings('a = [x | input.xs[_] = x; x > 1]'), ['{"a":[3,2]}']);
  assert.deepEqual(bindings('a = [x | x = input.xs[_]; x = 9]'), ['{"a":[]}']);
  assert.deepEqual(bindings('a = [input.a | true]'), ['{"a":[5]}']);
  assert.deepEqual(bindings('a = [x | x = input.zzz]'), ['{"a":[]}']);
  assert.deepEqual(bindings('a = [input.zzz | true]'), ['{"a":[]}']);
});

test('refs in the head iterate for the whole head', () => {
  assert.deepEqual(bindings('a = [data.xs[i] | true]'), ['{"a":[10,20]}']);
  assert.deepEqual(bindings('a = [[i, data.xs[i]] | true]'), ['{"a":[[0,10],[1,20]]}']);
  assert.deepEqual(bindings('a = [[x, xs[x]] | xs = [1, 2]]'), ['{"a":[[0,1],[1,2]]}']);
  assert.deepEqual(bindings('a = [x | data.m[k] = x]'), ['{"a":[1,2]}']);
});

test('captured variables and local ones', () => {
  assert.deepEqual(bindings('x = 5; a = [x | x = 1]'), ['{"a":[],"x":5}']);
  assert.deepEqual(bindings('a = [y | y = x]; x = 3'), ['{"a":[3],"x":3}']);
  assert.deepEqual(bindings('a = [x | x = 1]; x = 2'), ['{"a":[],"x":2}']);
  assert.deepEqual(bindings('a = [y | y := 1]; y = 2'), ['{"a":[1],"y":2}']);
  assert.deepEqual(bindings('x := 5; a = [y | y := x; x := 1]'), ['{"a":[5],"x":5}']);
  assert.deepEqual(bindings('a = [[y | y = x] | x = 1]'), ['{"a":[[1]]}']);
  assert.deepEqual(bindings('a = [x | x = [y | y = 2][0]]'), ['{"a":[2]}']);
});

test('comprehensions as values', () => {
  assert.deepEqual(bindings('[x | x = 1] = [1]'), ['{}']);
  assert.deepEqual(bindings('[x | x = 1] = [2]'), []);
  assert.deepEqual(bindings('a = [x | x = 1][0]'), ['{"a":1}']);
  assert.deepEqual(bindings('a = [[x | x = 1], [y | y = 2]]'), ['{"a":[[1],[2]]}']);
  assert.deepEqual(bindings('a = [u.name | u = input.users[_]; u.age > 25]'), ['{"a":["alice"]}']);
});

test('builtin errors in the body', () => {
  assert.throws(() => run('a = [x | x = 1 / 0]', { strict: true }), (err) => {
    assert.deepEqual([err.name, err.code, err.message], ['RegoError', 'eval_builtin_error', 'div: divide by zero']);
    return true;
  });
});

test('unsafe variables', () => {
  unsafe('[x | true]', 'x');
  unsafe('[y | y = x]', 'y');
  unsafe('[z | y = x]', 'z');
  unsafe('a = [x | x = 1]; x = a[0]', 'x');
  unsafe('[xs[i] | true]', 'xs');
  unsafe('[x | not x = 1]', 'x');
  unsafe('[_ | true]', '_');
});

test('a rule head variable is reported alone', () => {
  assert.throws(() => rego({ modules: ['package test\n\np := z if {\n\t[y | y = x] = [1]\n}\n'], query: 'data.test.p' }), (err) => {
    assert.deepEqual([err.name, err.code, err.message], ['RegoError', 'rego_unsafe_var_error', 'var z is unsafe']);
    return true;
  });
});

test('parse edges', () => {
  assert.throws(() => run('[x + 1 | x = 1]'), (err) => err.code === 'rego_parse_error');
  assert.throws(() => run('[x | ]'), (err) => err.code === 'rego_parse_error');
});

test('match errors', () => {
  const matchError = (query, extra) => assert.throws(() => run(query, extra), (err) => {
    assert.deepEqual([err.name, err.code, err.message], ['RegoError', 'rego_type_error', 'match error']);
    return true;
  });
  // A captured variable the body binds to a value of another kind is a match error, not a plain failure.
  matchError('x = 4; a = [[x, x] | xs := [[1, "a"]]; xs[_] = x]');
  matchError('x = 4; a = [1 | xs := [[1, "a"]]; i := 0; not xs[i] = x]');
  // Matching against a data/input ref fails plainly instead.
  assert.deepEqual(bindings('k = 1; a = [v | data.m[k] = v]'), ['{"a":[],"k":1}']);
  // A rebound captured variable keeps the body's spelling in the head.
  assert.match(run('x = 1; a = [x | xs := [1.0, 1]; xs[_] = x]'), /"a":\[1\.0,1\]/);
  // An assign pattern that cannot match binds nothing, so its variables stand unsafe.
  unsafe('a = [k | [k, v] := [1]]', 'k');
  unsafe('a = [x | {x} = input.xs[_]]', 'x');
});

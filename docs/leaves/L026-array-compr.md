# L026-array-compr: array comprehensions `[t | body]`

An array comprehension evaluates its body once for the bindings around it and collects the head term's values,
in the order the body yields them, into one array. A variable the enclosing scope binds is captured: the
comprehension reads that binding, and a body that would bind it otherwise simply fails to match. A variable
bound nowhere outside is the comprehension's own, bound by its body or not at all; nothing the body binds
escapes into the enclosing scope. A head that is undefined for one of the body's envs contributes no element,
and a ref in the head iterates for the whole head term, so `[data.xs[i] | true]` collects every element.

The safety of comprehension scopes is this leaf's as well, for all three comprehension kinds: a variable no
ordering of a body binds is `rego_unsafe_var_error`, a rule's unsafe head variables are reported alone, and a
comprehension's head variables that occur nowhere in its body stand before the body's. A builtin that reads a
captured variable before the body literal that binds it is OPA's internal error, as OPA reports it. A body
that binds a captured variable to a value of another kind, or a unification whose shapes cannot match, is
OPA's match error (`rego_type_error`) when no env survives it; matching against a data/input ref fails
plainly instead, and a rebound captured variable keeps the body's spelling in the head. The set and object leaves that follow register only their
syntax and evaluators; the analysis in `src/lang/array-compr/` covers their nodes.

---
title: The `cpp.nrvo_move` command and the `nrvo_move` class attribute
key: skylabs.auto.elpi.nrvo_move
---
(*|
## Usage
```coq
#[verbose]
cpp.nrvo_move <matcher> [ prefix "prefix" ] from <translation-unit-name>.

cpp.class <matcher> [ prefix "prefix" ] from <translation-unit-name> <rep>
  { ... ; nrvo_move ; ... }.
```

A class that can be passed by temporary (`[class.temporary]/3`) can be
copied when a function takes or returns it by value: the implementation can
copy the object with the constructor that `temp_copy_ctor` gives (the move
constructor if there is one, else the copy constructor) and destroy the
source. An `NrvoMove` instance for the class lets the automation step over
this copy, and over `return x;`, without a case split (see
`skylabs.auto.cpp.hints.nrvo`). Without it, `go` stops at the copy of each
argument of the class type.

`cpp.nrvo_move` makes this instance for a class with a representation
predicate `R : cQp.t -> T -> Rep` from `cpp.class`:
```coq
NrvoMove tu (Tnamed cls) ctor aty ctor_spec dtor_spec
  (R (cQp.mut 1)) (fun _ => Exists m0, R (cQp.mut 1) m0)
```
- `ctor_spec` and `dtor_spec` are the default specifications of the
  constructor and of the destructor, as `{ default_specs }` makes them. The
  command makes them if they do not exist.
- `tu` is the translation unit with only the constructor, the destructor and
  the types they need. Thus the instance applies in each translation unit
  that holds these two symbols, also the minimized ones of `verify[...]`.
  The command defines it as `<prefix>nrvo_move_tu`.
- The instance is `<prefix>nrvo_move`, a global instance. The command proves
  it with `go`, with the hints in scope: import the proof prelude
  (`skylabs.auto.cpp.prelude.proof`) first.

The instance does not need proofs of `ctor_spec` and `dtor_spec`: the hints
that use the instance ask for these specifications, as for any callee, and
the proofs of these functions are separate obligations, as for any other
function.

`cpp.nrvo_move` fails if the class is not passed by temporary, if the
translation unit does not hold the constructor or the destructor, or if the
constructor does not take a `const` or an rvalue reference.

The `nrvo_move` attribute of `cpp.class` does the same for the class of the
command. It does nothing for a class that is not passed by temporary, and it
gives the warning `elpi.synth.nrvo-move-skipped` in the other cases where the
command fails. Thus a generator can give it to all classes.

## Example
```coq
Require Import skylabs.auto.cpp.prelude.proof.

NES.Begin S.
  cpp.class "S" prefix "" from source dataclass { default_specs ; nrvo_move }.
NES.End S.
```
gives `S.nrvo_move_tu` and the instance `S.nrvo_move`. Or, after a
`cpp.class` command for `S`,
```coq
cpp.nrvo_move "S" prefix "S_" from source.
```
gives `S_nrvo_move_tu` and `S_nrvo_move`.
|*)

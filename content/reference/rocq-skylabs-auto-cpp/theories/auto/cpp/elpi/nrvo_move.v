---
title: The `cpp.nrvo_move` command and the `nrvo_move` class attribute
key: skylabs.auto.elpi.nrvo_move
---
(*|
## Usage
```coq
#[verbose, local]
cpp.nrvo_move <matcher> [ prefix "prefix" ] from <translation-unit-name>
  [ with (<rep>) [ moved (<rep>) ] [ ctor_spec (<spec>) ] [ dtor_spec (<spec>) ] ].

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

There are two forms:
- Without `with`, for a class with the default specifications of `cpp.class`.
- With `with`, for a class with handwritten specifications.

In both forms:
- `tu` is the translation unit with only the constructor, the destructor and
  the types they need. Thus the instance applies in each translation unit
  that holds these two symbols, also the minimized ones of `verify[...]`.
  The command defines it as `<prefix>nrvo_move_tu`.
- The instance is `<prefix>nrvo_move`. It is global, unless the command has
  the attribute `local`.
- The instance does not need proofs of `ctor_spec` and `dtor_spec`: the hints
  that use the instance ask for these specifications, as for any callee, and
  the proofs of these functions are separate obligations, as for any other
  function.

### Default specifications

Without `with`, `cpp.nrvo_move` makes this instance for a class with a
representation predicate `R : cQp.t -> T -> Rep` from `cpp.class`:
```coq
NrvoMove tu (Tnamed cls) ctor aty ctor_spec dtor_spec
  (R (cQp.mut 1)) (fun _ => Exists m0, R (cQp.mut 1) m0)
```
- `ctor_spec` and `dtor_spec` are the default specifications of the
  constructor and of the destructor, as `{ default_specs }` makes them. The
  command makes them if they do not exist.

This form fails if the class is not passed by temporary, if the
translation unit does not hold the constructor or the destructor, or if the
constructor does not take a `const` or an rvalue reference.

The `nrvo_move` attribute of `cpp.class` does the same for the class of the
command. It does nothing for a class that is not passed by temporary, and it
gives the warning `elpi.synth.nrvo-move-skipped` in the other cases where the
command fails. Thus a generator can give it to all classes.

### Handwritten specifications

`with (R)` makes this instance in the current section:
```coq
NrvoMove tu (Tnamed cls) ctor aty ctor_spec dtor_spec R Rm
```
- `R : T -> Rep` is the representation of the source and of the copy. `T` is
  the type of what the copy keeps, for example the model of the object. A term
  `R : Rep` is also possible.
- `Rm`, from `moved (Rm)`, is the representation of the source after the
  copy. The default is `R`: the source keeps its value.
- `ctor_spec` and `dtor_spec` are the specifications that `cpp.spec`
  registered for the constructor and the destructor, or `emp` for an `inline`
  function. If the command does not find them, or to use other ones, give them
  with `ctor_spec (...)` and `dtor_spec (...)`.

The command must be in a section with `cpp_logic` and `genv` in the context.
The other section variables that the statement uses become parameters of the
instance.

This form also accepts a class that is not passed by temporary. Then the
instance is only for `return x;`.

### Proof

The command proves the instance with `go`, with the hints in scope. Import
the proof prelude (`skylabs.auto.cpp.prelude.proof`) first. If the command
reports that the proof fails, add the hints that the proof needs, for example
with `#[local] Hint Resolve`.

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

For a class with handwritten specifications:
```coq
Section nrvo.
  Context `{Σ : cpp_logic, σ : genv}.

  (* The move constructor of [Id] keeps the source. *)
  cpp.nrvo_move "Id" prefix "Id_" from source with (IdR 1$m).

  (* The move constructor of [Guard] sets the source to null. *)
  cpp.nrvo_move "Guard" prefix "Guard_" from source
    with (GuardR 1$m) moved (GuardR 1$m nullptr).
End nrvo.
```
|*)

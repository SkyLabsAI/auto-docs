---
title: The `cpp.transparent_copies` command and the `transparent_copies` class attribute
key: skylabs.auto.elpi.transparent_copies
---
(*|
## Usage
```coq
#[verbose, local]
cpp.transparent_copies <matcher> [ prefix "prefix" ] from <translation-unit-name>
  [ with (<rep>) [ moved (<rep>) ]
    [ copy_spec (<spec>) ] [ move_spec (<spec>) ] [ dtor_spec (<spec>) ] ]
  { skip <what> <reason> }.

cpp.class <matcher> [ prefix "prefix" ] from <translation-unit-name> <rep>
  { ... ; transparent_copies ; ... }.
```

Use it for each class whose copies nobody observes: a copy or a move gives an
object with the same model, at another address, and has no other effect. For
such a class the command makes instances that say so. Then the automation
proves one goal where an implementation can choose between objects:
- the copy of an argument or of a result of the class type through a temporary
  (`[class.temporary]/3`);
- `return x;`, which can construct `x` in the returned object.

Without the instances, `go` stops at the copy of each argument of a class that
can be passed by temporary, and splits each `return x;` into two cases. See
`skylabs.auto.cpp.hints.nrvo`.

There are two forms:
- Without `with`, for a class with the default specifications of `cpp.class`.
- With `with`, for a class with handwritten specifications.

### Instances

The command makes instances for each copy and move constructor of the class
that is in the translation unit. A deleted constructor is not there.

| Constructor | Instances |
|---|---|
| `T(T&&)` | `<prefix>transparent_move` |
| `T(const T&)` | `<prefix>transparent_copy` (from an rvalue), `<prefix>transparent_copy_lval` (from an lvalue) |
| `T(const T&&)` | `<prefix>transparent_const_move` |
| `T(T&)` | `<prefix>transparent_mut_copy` |

- Each one is an instance of `TransparentCtor`. Only `T(T&&)` can change its
  source. The other constructors keep it, at any fraction if the
  representation has one.
- `<prefix>transparent_dtor` is an instance of `TransparentDtor`: the
  destruction of a copied source has no effect. If a move changes the source,
  `<prefix>transparent_dtor_moved` says the same for the source after a move.
- Each constructor, and the destructor, has its own translation unit `tu`, the
  one that `vm_computed_minimized` gives for it. Thus the instance applies in
  each translation unit that contains `tu`, also in the minimized ones of
  `verify[...]` for functions that do not use the other constructors. The
  command defines it with the suffix `_tu`, for example
  `<prefix>transparent_move_tu`.
- The instances are global, unless the command has the attribute `local`.
- The instances do not need proofs of the specifications: the hints that use
  an instance ask for its specification, as for any callee, and the proofs of
  these functions are separate obligations, as for any other function.

### Missing instances

It is an error if the command cannot make one of these instances. If the
instance cannot exist, record that and the reason with `skip <what> <reason>`.
The command checks the reason, and fails if it is not (or no longer) true.

- `<what>` is `move`, `const_move`, `copy` (both instances), `mut_copy`, `dtor`
  or `dtor_moved`.
- `<reason>` is one of:
  - `no_constructor`: the class does not have this constructor. The command
    asks for this only for `move` and `copy`;
  - `no_spec`: the function has no specification and is not `inline`;
  - `proof_fails`: `go` does not prove the instance, for example because the
    constructor is not transparent.

For example, a class that only has a move constructor needs
`skip copy no_constructor`.

### Default specifications

Without `with`, the command uses the representation predicate
`R : cQp.t -> T -> Rep` from `cpp.class`, and the default specifications of
the constructors and of the destructor, as `{ default_specs }` makes them. It
makes them if they do not exist. A move leaves the source in the state
`Exists m0, R 1$m m0`.

The `transparent_copies` attribute of `cpp.class` does the same for the class
of the command. It does not need `skip`: it makes the instances for the
constructors that exist. It gives the warning
`elpi.synth.transparent-copies-skipped` if the translation unit has no such
constructor or no destructor, or if it does not have the constructor that
copies the class through a temporary. Thus a generator can give it to all
classes.

### Handwritten specifications

`with (R)` makes the instances in the current section:
- `R : cQp.t -> T -> Rep` is the representation of the object. `T` is the type
  of what a copy keeps, for example the model of the object. `R : cQp.t -> Rep`
  is also possible.
- If the representation has no fraction, use `R : T -> Rep` or `R : Rep` for
  the whole object. Then the instances of a copy need the whole source.
- `Rm`, from `moved (Rm)`, is the representation `T -> Rep` or `Rep` of the
  source after `T(T&&)`. The default is `R 1$m`: the source keeps its value.
- The specifications are the ones that `cpp.spec` registered, or `emp` for an
  `inline` function. If the command does not find them, or to use other ones,
  give them with `copy_spec (...)`, `move_spec (...)` and `dtor_spec (...)`.

The command must be in a section with `cpp_logic` and `genv` in the context.
The other section variables that a statement uses become parameters of the
instance.

### Proof

The command proves the instances with `go`, with the hints in scope. Import
the proof prelude (`skylabs.auto.cpp.proof`) first. If the command
reports that a proof fails, add the hints that the proof needs, for example
with `#[local] Hint Resolve`.

## Example
```coq
Require Import skylabs.auto.cpp.proof.

NES.Begin S.
  cpp.class "S" prefix "" from source dataclass { default_specs ; transparent_copies }.
NES.End S.
```
gives `S.transparent_move`, `S.transparent_copy`, `S.transparent_dtor` and the
others. Or, after a `cpp.class` command for `S`,
```coq
cpp.transparent_copies "S" prefix "S_" from source.
```
gives `S_transparent_move` and the others.

For a class with handwritten specifications:
```coq
Section transparent.
  Context `{Σ : cpp_logic, σ : genv}.

  (* The constructors of [Id] keep the source. *)
  cpp.transparent_copies "Id" prefix "Id_" from source with (IdR).

  (* The move constructor of [Guard] sets the source to null. *)
  cpp.transparent_copies "Guard" prefix "Guard_" from source
    with (GuardR) moved (GuardR 1$m nullptr) skip copy no_constructor.
End transparent.
```
|*)

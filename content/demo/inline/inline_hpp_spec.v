(*
 * Copyright (C) 2022-2025 SkyLabs AI.
 *
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.auto.cpp.proof.
Require Import skylabs.cpp.demo.inline.inline_hpp.

Import auto_frac.

#[local] Open Scope Z_scope.

#[local] Set Warnings "-sl-transparent-constants".

(*| In in some instances, the most natural reasoning principle for a
function is simply to unfold it. In this case, we can use the `inline`
specification to the `cpp.spec` command to generate an specification
for the function automatically.

```coq
cpp.spec "foo()" as foo_inline inline.
```

:::warn
Marking a function for inlining in the logic effectively requires
re-verifying the fuction body every time that the function is called.
This can be expensive, so large functions, and functions that are called
may times should probably use explicitly written function specifications.
:::
:::info
On the other hand, marking a function for inlining in the C++ program using
the `inline` keyword **does not** affect the verification.
:::
|*)

Section with_Σ.
  Context `{Σ:cpp_logic} `{MOD : inline_hpp.source ⊧ σ}.

  Definition CR : Rep :=
    structR "C" 1$m.

  cpp.spec "C::inline_O()" inline.
  cpp.spec "C::inline_L(int&)" as inline_L inline.
End with_Σ.

Section with_Σ.
  Context `{Σ:cpp_logic, σ : genv} `{MOD : inline_hpp.source ⊧ σ}.

  cpp.spec "C::inline_I()" inline.

  cpp.spec "C::inline_X(int&)" as inline_X from (inline_hpp.source) inline.
  cpp.spec "inline_O()" inline.
  cpp.spec "inline_X(int&)" inline.
  cpp.spec "inline_L(int&)" inline.
  cpp.spec "inline_I()" inline.
  cpp.spec "into_L(int&)" inline.
  cpp.spec "into_X(int&&)" inline.

  cpp.spec "C::C()" inline.
  cpp.spec "C::~C()" inline.

  (*| The C++ ABI passes `C` in registers. Thus a function that returns
  a `C`, such as `inline_I()`, can copy the result through a temporary
  with the move constructor of `C` ([class.temporary]/3). We do not
  inline the move constructor: we give it a specification and verify
  it against its body. |*)
  cpp.spec "C::C(C&&)" as C_move_spec with
    (\this this
     \arg{psrc} "" (Vptr psrc)
     \prepost psrc |-> CR
     \post this |-> CR).

  Lemma C_move_ok : verify[inline_hpp.source] C_move_spec.
  Proof using MOD. verify_spec; go. Qed.

  (*| The `NrvoMove` instance tells the automation that this copy gives
  `CR` to the new object, keeps `CR` at the old object, and that the
  destruction of the old object does nothing. With it, a copy through a
  temporary does not split the proof in two cases. |*)
  (*| We state the instance on a translation unit that has only the move
  constructor and the destructor of `C`. Thus it applies in each
  translation unit that contains them, also in the minimized units that
  `verify[...]` uses. |*)
  Definition C_nrvo_tu : translation_unit :=
    vm_computed_minimized inline_hpp.source ["C::C(C&&)"; "C::~C()"]%cpp_name.

  #[global] Instance C_nrvo_move :
    NrvoMove C_nrvo_tu (Tnamed "C") "C::C(C&&)" (Tnamed "C")
      C_move_spec emp (fun _ : unit => CR) (fun _ : unit => CR).
  Proof using MOD.
    #[local] Hint Opaque _local : sl_opacity.
    split.
    - intros ρ x p []. go.
    - intros [] p Q. rewrite -(interp_elim_delete _ None). go.
  Qed.

  (* Tip: When function names include a <<* )>>, it can be useful to
     put a space between then to distinguish them from end-of-comments markers.
   *)
  cpp.spec "test(C* )" as test_spec with
    (\arg{p} "" (Vptr p)
     \prepost p |-> CR
     \post emp).

  Lemma test_ok : denoteModule inline_hpp.source |-- test_spec.
  Proof using MOD.
    (* The proof uses [C_move_spec], which [C_move_ok] proves. *)
    iIntros "#M".
    iDestruct (C_move_ok inline_hpp.source with "M") as "#?".
    { (* [C_move_ok] holds in each translation unit that contains its
         minimized unit. *)
      by apply (bool_decide_unpack _); vm_compute. }
    iStopProof. verify_spec. go with pick_frac.
  Qed.

End with_Σ.

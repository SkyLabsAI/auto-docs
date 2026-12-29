(*|
This tutorial specifies and verifies a C++ class hierarchy with a _virtual
base_. The hierarchy has the shape of the iostreams of the C++ standard
library:

- `ios_base` is the root. It has a virtual destructor.
- `basic_ios` derives from `ios_base`.
- `istream` and `ostream` derive _virtually_ from `basic_ios`.
- `iostream` derives from `istream` and `ostream`. A complete `iostream`
  has one `basic_ios` subobject, which `istream` and `ostream` share.

We show how to write the representation predicates of such classes, the
specifications of their constructors and destructors, and the
specifications of functions that use, create and delete complete objects.
The proofs are `verify_spec'` and `go`. One proof, `vptr_io_ok`, is
manual, and the text explains it.
|*)

(*@HIDE@*)
Require Import skylabs.auto.cpp.prelude.proof.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.
(*@END-HIDE@*)

(*|
## The program
|*)
cpp.prog source prog cpp:{{
  void* operator new(unsigned long sz);
  void operator delete(void* p) noexcept;
  void operator delete(void* p, unsigned long sz) noexcept;

  struct ios_base {
    int flags_;
    ios_base() : flags_(0) {}
    virtual ~ios_base() {}
  };
  struct basic_ios : ios_base {
    int state_;
    basic_ios() : state_(0) {}
    void setstate(int s) { state_ = s; }
    int rdstate() const { return state_; }
    virtual int sync() { return 0; }
  };
  struct istream : virtual basic_ios {
    int gcount_;
    istream() : gcount_(0) {}
    int gcount() const { return gcount_; }
  };
  struct ostream : virtual basic_ios {
    int written_;
    ostream() : written_(0) {}
    ostream& put(char c) { written_ = written_ + 1; return *this; }
  };
  struct iostream : istream, ostream {
    iostream() {}
    int sync() override { return 1; }
  };

  // uses a complete iostream
  int use(iostream& s) {
    s.setstate(4);
    ostream& o = s;
    o.put('x');
    return s.sync() + o.sync() + s.rdstate();
  }
  // works on the ostream subobject of any most-derived object
  int put_and_state(ostream& o) { o.put('y'); return o.rdstate(); }

  int test() {
    iostream s;
    return use(s) + put_and_state(s);
  }

  // uses a complete istream: basic_ios::sync is the final overrider
  int use_istream(istream& i) {
    i.setstate(2);
    return i.gcount() + i.rdstate() + i.sync();
  }
  int test_istream() {
    istream i;
    return use_istream(i);
  }

  iostream* make() { return new iostream(); }
  void destroy(iostream* p) { delete p; }
  // delete through a base: the virtual destructor finds the complete object
  void destroy_ostream(ostream* p) { delete p; }
  int test_heap() {
    iostream* p = make();
    iostream& s = *p;
    int r = use(s);
    destroy(p);
    return r;
  }
}}.

(*|
BRiCk accepts the layout that the compiler chose for these classes. The check
`vstruct_layout_ok` rejects layouts where the parts of an object overlap in a
way that the rules do not support.
|*)
Definition layout_ok (tu : translation_unit) (cls : globname) : bool :=
  if tu.(types) !! cls is Some (Gvstruct vs)
  then vstruct_layout.vstruct_layout_ok tu cls vs else false.
Example iostream_layout_ok : layout_ok source "iostream" = true.
Proof. by vm_compute. Qed.

(*|
## Models

The model of a class has the fields of the class and of its non-virtual
bases. The model of the virtual base `basic_ios` is separate, because
`istream`, `ostream` and `iostream` share it.
|*)
Module ios_base.
  Record t := { flags_ : Z }.
  #[global] Instance : SplitRecord t := {}.
End ios_base.
Module basic_ios.
  Record t := { flags_ : Z; state_ : Z }.
  #[global] Instance : SplitRecord t := {}.
End basic_ios.
Module istream.
  Record t := { gcount_ : Z }.
  #[global] Instance : SplitRecord t := {}.
End istream.
Module ostream.
  Record t := { written_ : Z }.
  #[global] Instance : SplitRecord t := {}.
End ostream.
Module iostream.
  Record t := { gcount_ : Z; written_ : Z }.
  #[global] Instance : SplitRecord t := {}.
End iostream.

(*|
The specifications of `new` and `delete` below use an abstract allocator:
`allocatedR sz` is the right to free a block of `sz` bytes.
|*)
Parameter allocatedR : forall `{Σ : cpp_logic} {σ : genv}, N -> Rep.

(*|
## Representation predicates

A class with virtual bases has two kinds of representation predicates (see
`heap_pred/vbase.v` in BRiCk).

The _pre-Rep_ `C_preR mdc` describes the non-virtual part of `C`: its
`structR`, its identity token `derivationR`, its fields and its non-virtual
bases. A base subobject of type `C` owns only this part.

The argument `mdc` is the path from the most-derived class to `C`, without
`C`. Thus the identity path of the `C` object is `mdc ++ ["C"]`. For a
complete `iostream` object at `s`:

- the `iostream` object has `mdc = []` and the path `["iostream"]`;
- its `ostream` base subobject, at `s ,, _base "iostream" "ostream"`, has
  `mdc = ["iostream"]` and the path `["iostream"; "ostream"]`;
- its virtual base `basic_ios` has `mdc = ["iostream"]` and the path
  `["iostream"; "basic_ios"]`. The path of a virtual base starts at the
  most-derived class, also when we get to the virtual base through `ostream`.
|*)

(*|
Each pre-Rep is _locked_, so the automation does not see its body. The
`derive` command after each pre-Rep makes the hints that unfold it _lazily_:
the automation keeps a pre-Rep folded until the proof needs a part of it. A
part can be a field, a base subobject or the identity token. A virtual call,
a conversion to a virtual base and `delete` need the identity token. With
`type_ptr`, the automation gets the type of an object from its folded
pre-Rep.
|*)
sl.lock
Definition ios_base_preR `{Σ : cpp_logic} {σ : genv}
  (mdc : list globname) (q : cQp.t) (m : ios_base.t) : Rep :=
  structR "ios_base" q ** derivationR "ios_base" (mdc ++ ["ios_base"]%cpp_name) q **
  _field "ios_base::flags_" |-> intR q m.(ios_base.flags_).
#[only(type_ptr,cfracsplittable,lazy_unfold)] derive ios_base_preR.

sl.lock
Definition basic_ios_preR `{Σ : cpp_logic} {σ : genv}
  (mdc : list globname) (q : cQp.t) (m : basic_ios.t) : Rep :=
  structR "basic_ios" q ** derivationR "basic_ios" (mdc ++ ["basic_ios"]%cpp_name) q **
  _base "basic_ios" "ios_base" |->
    ios_base_preR (mdc ++ ["basic_ios"]%cpp_name) q {| ios_base.flags_ := m.(basic_ios.flags_) |} **
  _field "basic_ios::state_" |-> intR q m.(basic_ios.state_).
#[only(type_ptr,cfracsplittable,lazy_unfold)] derive basic_ios_preR.

sl.lock
Definition istream_preR `{Σ : cpp_logic} {σ : genv}
  (mdc : list globname) (q : cQp.t) (m : istream.t) : Rep :=
  structR "istream" q ** derivationR "istream" (mdc ++ ["istream"]%cpp_name) q **
  _field "istream::gcount_" |-> intR q m.(istream.gcount_).
#[only(type_ptr,cfracsplittable,lazy_unfold)] derive istream_preR.

sl.lock
Definition ostream_preR `{Σ : cpp_logic} {σ : genv}
  (mdc : list globname) (q : cQp.t) (m : ostream.t) : Rep :=
  structR "ostream" q ** derivationR "ostream" (mdc ++ ["ostream"]%cpp_name) q **
  _field "ostream::written_" |-> intR q m.(ostream.written_).
#[only(type_ptr,cfracsplittable,lazy_unfold)] derive ostream_preR.

sl.lock
Definition iostream_preR `{Σ : cpp_logic} {σ : genv}
  (mdc : list globname) (q : cQp.t) (m : iostream.t) : Rep :=
  structR "iostream" q ** derivationR "iostream" (mdc ++ ["iostream"]%cpp_name) q **
  _base "iostream" "istream" |->
    istream_preR (mdc ++ ["iostream"]%cpp_name) q {| istream.gcount_ := m.(iostream.gcount_) |} **
  _base "iostream" "ostream" |->
    ostream_preR (mdc ++ ["iostream"]%cpp_name) q {| ostream.written_ := m.(iostream.written_) |}.
#[only(type_ptr,cfracsplittable,lazy_unfold)] derive iostream_preR.

(*|
A function that takes a reference to `C` works on a `C` object, and also on
the `C` subobject of an object of a class derived from `C`. Thus its
specification needs a Rep for `C` _and its descendants_: `CR mdc` has the
same `mdc` as the pre-Rep.

For a class without virtual bases, `CR mdc` is the pre-Rep.

For a class with virtual bases, `CR mdc` adds each virtual base, with
`vbaseR`. The most-derived class is the first class of `mdc`, or `C` if
`mdc = []`. This is `hd "C" mdc`, so the Rep of the virtual base has the
`mdc` argument `[hd "C" mdc]`. In the example above, the `ostream`
subobject has the Rep `ostreamR ["iostream"]`, and its virtual base has the
`mdc` argument `[hd "ostream" ["iostream"]] = ["iostream"]`.

`ios_baseR` and `basic_iosR` are abbreviations for the pre-Reps. The Reps of
the classes with virtual bases are locked definitions, and `derive` makes
their hints, as for the pre-Reps. Thus the automation keeps `ostreamR` folded
until the proof needs a part of it: the pre-Rep, a part of the pre-Rep, or the
location of the virtual base. When it unfolds `ostreamR`, it unfolds the
`vbaseR` at once.
|*)
Abbreviation ios_baseR mdc q m := (ios_base_preR mdc q m) (only parsing).
Abbreviation basic_iosR mdc q m := (basic_ios_preR mdc q m) (only parsing).

sl.lock
Definition istreamR `{Σ : cpp_logic} {σ : genv}
  (mdc : list globname) (q : cQp.t) (m : istream.t) (b : basic_ios.t) : Rep :=
  istream_preR mdc q m **
  vbaseR "istream" "basic_ios" (basic_ios_preR [hd "istream"%cpp_name mdc] q b).
#[only(type_ptr,cfracsplittable,lazy_unfold)] derive istreamR.

sl.lock
Definition ostreamR `{Σ : cpp_logic} {σ : genv}
  (mdc : list globname) (q : cQp.t) (m : ostream.t) (b : basic_ios.t) : Rep :=
  ostream_preR mdc q m **
  vbaseR "ostream" "basic_ios" (basic_ios_preR [hd "ostream"%cpp_name mdc] q b).
#[only(type_ptr,cfracsplittable,lazy_unfold)] derive ostreamR.

sl.lock
Definition iostreamR `{Σ : cpp_logic} {σ : genv}
  (mdc : list globname) (q : cQp.t) (m : iostream.t) (b : basic_ios.t) : Rep :=
  iostream_preR mdc q m **
  vbaseR "iostream" "basic_ios" (basic_ios_preR [hd "iostream"%cpp_name mdc] q b).
#[only(type_ptr,cfracsplittable,lazy_unfold)] derive iostreamR.

(*|
These Reps do not tell that the object is complete. `completeR "C" q` tells
that the object is a complete `C`, not a base subobject of a larger object.
The construction of a complete object gives `completeR`, and its destruction
takes it. The destruction happens at the end of the scope of a variable, at
`delete`, or at an explicit destructor call. Thus only a function that
destroys an object that it gets needs `completeR`.
|*)

(*|
`heap_objectR "C" sz` is the right to `delete` a complete `C` that a `new`
expression made. It contains `completeR`, the token of the `new` expression,
and the right to free the storage, of size `sz` (see "Objects on the heap"
below). It does not contain the Rep of the object, for example `iostreamR`,
because most functions take only that Rep. An object that is a local variable
has `completeR`, but not `heap_objectR`.

The definition states the token and the storage directly, not as a separate
locked Rep: the automation does not search for them in a folded Rep that is in
another folded Rep.
|*)
sl.lock
Definition heap_objectR `{Σ : cpp_logic} {σ : genv} (cls : globname) (sz : N) : Rep :=
  completeR cls 1$m **
  Exists storage : ptr,
    new_token.R 1 (new_token.mk (Tnamed cls) storage 0) ** pureR (storage |-> allocatedR sz).
#[only(lazy_unfold)] derive heap_objectR.

Section with_cpp.
  Context `{Σ : cpp_logic} `{MOD : source ⊧ σ}.

(*|
When the proof must give a predicate with an unknown model, for example to a
function call, it takes the model from the predicate in the context.
|*)
  #[global] Instance ios_base_preR_learn :
    Cbn (Learn (learn_eq ==> any ==> learn_eq ==> learn_hints.fin) ios_base_preR) := ltac:(solve_learnable).
  #[global] Instance basic_ios_preR_learn :
    Cbn (Learn (learn_eq ==> any ==> learn_eq ==> learn_hints.fin) basic_ios_preR) := ltac:(solve_learnable).
  #[global] Instance istream_preR_learn :
    Cbn (Learn (learn_eq ==> any ==> learn_eq ==> learn_hints.fin) istream_preR) := ltac:(solve_learnable).
  #[global] Instance ostream_preR_learn :
    Cbn (Learn (learn_eq ==> any ==> learn_eq ==> learn_hints.fin) ostream_preR) := ltac:(solve_learnable).
  #[global] Instance iostream_preR_learn :
    Cbn (Learn (learn_eq ==> any ==> learn_eq ==> learn_hints.fin) iostream_preR) := ltac:(solve_learnable).
  #[global] Instance istreamR_learn :
    Cbn (Learn (learn_eq ==> any ==> learn_eq ==> learn_eq ==> learn_hints.fin) istreamR) := ltac:(solve_learnable).
  #[global] Instance ostreamR_learn :
    Cbn (Learn (learn_eq ==> any ==> learn_eq ==> learn_eq ==> learn_hints.fin) ostreamR) := ltac:(solve_learnable).
  #[global] Instance iostreamR_learn :
    Cbn (Learn (learn_eq ==> any ==> learn_eq ==> learn_eq ==> learn_hints.fin) iostreamR) := ltac:(solve_learnable).

(*|
## Constructors and destructors

The classes without virtual bases have the usual specifications.
|*)
  cpp.spec "ios_base::ios_base()" as ios_base_ctor with
    (\this this \post this |-> ios_baseR [] 1$m {| ios_base.flags_ := 0 |}).
  cpp.spec "ios_base::~ios_base()" as ios_base_dtor with
    (\this this \pre{m} this |-> ios_baseR [] 1$m m \post emp).
  cpp.spec "basic_ios::basic_ios()" as basic_ios_ctor with
    (\this this
     \post this |-> basic_iosR [] 1$m
       {| basic_ios.flags_ := 0; basic_ios.state_ := 0 |}).
  cpp.spec "basic_ios::~basic_ios()" as basic_ios_dtor with
    (\this this \pre{m} this |-> basic_iosR [] 1$m m \post emp).

  Lemma ios_base_ctor_ok : denoteModule source |-- ios_base_ctor.
  Proof using MOD. verify_spec'. go. Qed.
  Lemma ios_base_dtor_ok : denoteModule source |-- ios_base_dtor.
  Proof using MOD. verify_spec'. go. Qed.
  Lemma basic_ios_ctor_ok : denoteModule source |-- |> ios_base_ctor -* basic_ios_ctor.
  Proof using MOD. verify_spec'. go. Qed.
  Lemma basic_ios_dtor_ok : denoteModule source |-- |> ios_base_dtor -* basic_ios_dtor.
  Proof using MOD. verify_spec'. go. Qed.

(*|
A constructor of a class with virtual bases constructs only the non-virtual
part. The most-derived class constructs the virtual bases first. Thus
`cpp.spec` gives these constructors and destructors the forms
`SVConstructor` and `SVDestructor`: the caller gives only the storage of the
non-virtual part, and the specification gives the location `pvb` of the
virtual base with `vbase_ptr`.

When a constructor or a destructor starts and when it returns, the virtual
base has its own identity, with the path `["basic_ios"]`. Thus its Rep is
`basic_iosR []`, which its own constructor gives (see "Virtual bases at
constructor and destructor boundaries" in `identity.v` in BRiCk). Right
after the constructor of a complete `iostream` returns, the path changes to
`["iostream"; "basic_ios"]`, as in `iostreamR []`. Right before the destructor
of a complete `iostream` starts, the path changes back.

These constructors and destructors do not change the virtual base, so their
specifications state it with `\prepost`. They do not mention `completeR`:
a constructor or destructor of `iostream` also runs for an `iostream` base
subobject of a larger object.
|*)
  cpp.spec "istream::istream()" as istream_ctor with
    (\this this
     \prepost{pvb} vbase_ptr "istream" "basic_ios" this pvb
     \prepost{m} pvb |-> basic_iosR [] 1$m m
     \post this |-> istream_preR [] 1$m {| istream.gcount_ := 0 |}).
  cpp.spec "ostream::ostream()" as ostream_ctor with
    (\this this
     \prepost{pvb} vbase_ptr "ostream" "basic_ios" this pvb
     \prepost{m} pvb |-> basic_iosR [] 1$m m
     \post this |-> ostream_preR [] 1$m {| ostream.written_ := 0 |}).
  cpp.spec "iostream::iostream()" as iostream_ctor with
    (\this this
     \prepost{pvb} vbase_ptr "iostream" "basic_ios" this pvb
     \prepost{m} pvb |-> basic_iosR [] 1$m m
     \post this |-> iostream_preR [] 1$m
       {| iostream.gcount_ := 0; iostream.written_ := 0 |}).
  cpp.spec "istream::~istream()" as istream_dtor with
    (\this this
     \prepost{pvb} vbase_ptr "istream" "basic_ios" this pvb
     \prepost{m} pvb |-> basic_iosR [] 1$m m
     \pre{mi} this |-> istream_preR [] 1$m mi
     \post emp).
  cpp.spec "ostream::~ostream()" as ostream_dtor with
    (\this this
     \prepost{pvb} vbase_ptr "ostream" "basic_ios" this pvb
     \prepost{m} pvb |-> basic_iosR [] 1$m m
     \pre{mo} this |-> ostream_preR [] 1$m mo
     \post emp).
  cpp.spec "iostream::~iostream()" as iostream_dtor with
    (\this this
     \prepost{pvb} vbase_ptr "iostream" "basic_ios" this pvb
     \prepost{m} pvb |-> basic_iosR [] 1$m m
     \pre{mio} this |-> iostream_preR [] 1$m mio
     \post emp).

  Lemma istream_ctor_ok : denoteModule source |-- istream_ctor.
  Proof using MOD. verify_spec'. go. Qed.
  Lemma ostream_ctor_ok : denoteModule source |-- ostream_ctor.
  Proof using MOD. verify_spec'. go. Qed.
  Lemma istream_dtor_ok : denoteModule source |-- istream_dtor.
  Proof using MOD. verify_spec'. go. Qed.
  Lemma ostream_dtor_ok : denoteModule source |-- ostream_dtor.
  Proof using MOD. verify_spec'. go. Qed.
  Lemma iostream_ctor_ok : denoteModule source ** istream_ctor ** ostream_ctor |-- iostream_ctor.
  Proof using MOD. verify_spec'. go. Qed.
  Lemma iostream_dtor_ok : denoteModule source ** istream_dtor ** ostream_dtor |-- iostream_dtor.
  Proof using MOD. verify_spec'. go. Qed.

(*|
## Member functions

The specification of a member function states the pre-Rep of its class,
with any `mdc`. Thus it applies to a complete object and to a base subobject
of any most-derived object. The proofs get the fields from the pre-Rep by
lazy unfolding. At a call on a complete object, the automation unfolds the
full Rep, for example `iostreamR`, to get the pre-Rep. The pre-Rep of the
virtual base comes from `vbaseR` in the full Rep.
|*)
  cpp.spec "basic_ios::setstate(int)" as setstate_spec with
    (\this this \arg{st} "s" (Vint st)
     \pre{mdc m} this |-> basic_ios_preR mdc 1$m m
     \post this |-> basic_ios_preR mdc 1$m
       {| basic_ios.flags_ := m.(basic_ios.flags_); basic_ios.state_ := st |}).
  cpp.spec "basic_ios::rdstate() const" as rdstate_spec with
    (\this this
     \prepost{mdc q m} this |-> basic_ios_preR mdc q m
     \post[Vint m.(basic_ios.state_)] emp).
  cpp.spec "ostream::put(char)" as put_spec with
    (\this this \arg{c} "c" (Vchar c)
     \pre{mdc m} this |-> ostream_preR mdc 1$m m
     \require (m.(ostream.written_) < 2147483647)%Z
     \post[Vref this] this |-> ostream_preR mdc 1$m
       {| ostream.written_ := m.(ostream.written_) + 1 |}).

  Lemma setstate_ok : denoteModule source |-- setstate_spec.
  Proof using MOD. verify_spec'. go. Qed.
  Lemma rdstate_ok : denoteModule source |-- rdstate_spec.
  Proof using MOD. verify_spec'. go. Qed.
  Lemma put_ok : denoteModule source |-- put_spec.
  Proof using MOD. verify_spec'. go. Qed.

(*|
## Virtual functions

`sync_wp R n this` is the specification of `sync`: on an object whose
identity `R` fixes the dispatch, `sync` returns `n`. For a complete
`iostream`, the final overrider is `iostream::sync`.
|*)
  Definition sync_wp (R : cQp.t -> Rep) (n : Z) (this : ptr) : WpSpec_cpp_val :=
    \prepost{q} this |-> R q
    \post[Vint n] emp.
  #[local] Abbreviation R_io := (derivationR "iostream" ["iostream"%cpp_name]) (only parsing).

  cpp.spec "iostream::sync()" as iostream_sync with
    (\this this \exact Reduce (sync_wp R_io 1 this)).
  Lemma iostream_sync_ok : denoteModule source |-- iostream_sync.
  Proof using MOD. verify_spec'. go. Qed.

(*|
A virtual call must find the final overrider. For a call through the virtual
base `basic_ios`, as `o.sync()` in `use` and `i.sync()` in `use_istream`
below, the hints for virtual bases find it from the identity path and the
specification of the final overrider. For the call `s.sync()` on an
`iostream`, the proof uses a `vptrI` fact: `vptr_io` tells that the vtable of
a complete `iostream` sends `sync` to `iostream::sync`.

The proof of `vptr_io` is manual. `vptrI_intro` reduces it to the vtable
entry, which `vm_compute` checks, to the specification of `iostream::sync`,
and to the identity `R_io`, which the specification takes and gives back.
|*)
  #[local] Abbreviation vptr_io :=
    (vptrI {| info_name := "iostream::sync()"; info_type := tMethod "iostream" QM Tint [] |}
      (TT:=[tele (_ : cQp.t)]) R_io (sync_wp R_io 1)) (only parsing).
  Lemma vptr_io_ok : denoteModule source |-- vptr_io.
  Proof using MOD.
    work.
    wapply (virtual.vptrI_intro (TT := [tele (_ : cQp.t)]) source [] o_id R_io
              "iostream::sync()"%cpp_name "iostream::sync()"%cpp_name "iostream" "iostream").
    { by vm_compute. }
    iSplit; last first.
    { iSplit; first by iApply iostream_sync_ok. by iIntros "?". }
    iSplit.
    { iIntros "!>"; iIntros (this [q []]); iExists q. work. }
    work. iExists q. rewrite offset_ptr_id. work.
  Qed.

(*|
## Functions that take a reference

`put_and_state` takes an `ostream&`. It works on an `ostream` object, and on
the `ostream` subobject of an object of any class derived from `ostream`.
Thus its specification states `ostreamR mdc` for any `mdc`. The
conversion to `basic_ios` reads the identity token in the pre-Rep at `o`,
and `vbaseR` gives the location of the virtual base.
|*)
  cpp.spec "put_and_state(ostream&)" as put_and_state_spec with
    (\arg{o} "o" (Vref o)
     \pre{mdc m b} o |-> ostreamR mdc 1$m m b
     \require (m.(ostream.written_) < 2147483647)%Z
     \post[Vint b.(basic_ios.state_)] o |-> ostreamR mdc 1$m
       {| ostream.written_ := m.(ostream.written_) + 1 |} b).

  Lemma put_and_state_ok : denoteModule source ** put_spec ** rdstate_spec |-- put_and_state_spec.
  Proof using MOD. verify_spec'. go. Qed.

(*|
`use` makes virtual calls, and its specification tells their result: both
calls go to `iostream::sync`. This is true only if the most-derived class is
`iostream`, because a class derived from `iostream` can override `sync`.
Thus the specification states `iostreamR []`: `mdc = []` tells that
`iostream` is the most-derived class. It does not state `completeR`,
because `use` does not destroy `s`.

`use` also calls a member of the virtual base (`s.setstate(4)`), and converts
`s` to a base that has a virtual base (`ostream& o = s`).
|*)
  cpp.spec "use(iostream&)" as use_spec with
    (\arg{s} "s" (Vref s)
     \pre{m b} s |-> iostreamR [] 1$m m b
     \require (m.(iostream.written_) < 2147483647)%Z
     \post[Vint 6] s |-> iostreamR [] 1$m
       {| iostream.gcount_ := m.(iostream.gcount_); iostream.written_ := m.(iostream.written_) + 1 |}
       {| basic_ios.flags_ := b.(basic_ios.flags_); basic_ios.state_ := 4 |}).

  Lemma use_ok : denoteModule source ** setstate_spec ** rdstate_spec ** put_spec **
    iostream_sync ** vptr_io |-- use_spec.
  Proof using MOD. verify_spec'. go. Qed.

(*|
`test` constructs a complete `iostream` in a local variable. The
construction gives `iostreamR []` and `completeR`. The calls to
`use` and `put_and_state` take and give back parts of `iostreamR`. The
destruction at the end of the block takes `iostreamR` and `completeR`.
|*)
  cpp.spec "test()" as test_spec with (\post[Vint 10] emp).

  Lemma test_ok : denoteModule source ** iostream_ctor ** iostream_dtor **
    basic_ios_ctor ** basic_ios_dtor ** use_spec ** put_and_state_spec |-- test_spec.
  Proof using MOD. verify_spec'. go. Qed.

(*|
`use_istream` states `istreamR []` for the same reason as `use`.
Here `i.sync()` dispatches through the virtual base, with the identity path
`["istream"; "basic_ios"]`, to `basic_ios::sync`.
|*)
  cpp.spec "istream::gcount() const" as gcount_spec with
    (\this this
     \prepost{mdc q m} this |-> istream_preR mdc q m
     \post[Vint m.(istream.gcount_)] emp).
  cpp.spec "basic_ios::sync()" as basic_ios_sync with
    (\this this \post[Vint 0] emp).
  cpp.spec "use_istream(istream&)" as use_istream_spec with
    (\arg{i} "i" (Vref i)
     \pre{m b} i |-> istreamR [] 1$m m b
     \require (m.(istream.gcount_) < 2147483645)%Z
     \post[Vint (m.(istream.gcount_) + 2)] i |-> istreamR [] 1$m m
       {| basic_ios.flags_ := b.(basic_ios.flags_); basic_ios.state_ := 2 |}).
  cpp.spec "test_istream()" as test_istream_spec with (\post[Vint 2] emp).

  Lemma gcount_ok : denoteModule source |-- gcount_spec.
  Proof using MOD. verify_spec'. go. Qed.
  Lemma basic_ios_sync_ok : denoteModule source |-- basic_ios_sync.
  Proof using MOD. verify_spec'. go. Qed.
  Lemma use_istream_ok : denoteModule source ** setstate_spec ** rdstate_spec ** gcount_spec **
    basic_ios_sync |-- use_istream_spec.
  Proof using MOD. verify_spec'. go. Qed.
  Lemma test_istream_ok : denoteModule source ** istream_ctor ** istream_dtor **
    basic_ios_ctor ** basic_ios_dtor ** use_istream_spec |-- test_istream_spec.
  Proof using MOD. verify_spec'. go. Qed.

(*|
## Objects on the heap

The allocation functions use the abstract allocator `allocatedR`.
|*)
  cpp.spec "operator new(unsigned long)" as new_spec with
    (\arg{sz} "sz" (Vn sz)
     \post{p}[Vptr p] p |-> (blockR sz 1$m ** nonnullR **
                             alignedR (STDCPP_DEFAULT_NEW_ALIGNMENT source.(abi)) ** allocatedR sz)).
  cpp.spec "operator delete(void*)" as delete_spec with
    (\arg{p} "p" (Vptr p)
     \pre{sz} p |-> allocatedR sz
     \pre p |-> blockR sz 1$m
     \post emp).
  cpp.spec "operator delete(void*, unsigned long)" as delete_size_spec with
    (\arg{p} "p" (Vptr p) \arg{sz} "sz" (Vn sz)
     \pre p |-> allocatedR sz
     \pre p |-> blockR sz 1$m
     \post emp).

(*|
`iostream_size` is the size of `iostream` in the ABI of `source`, here
x86-64. The example checks it by computation.
|*)
  #[local] Abbreviation iostream_size := 48%N.
  Example iostream_size_ok : sizeof._size_of source source.(abi) "iostream" = Some iostream_size.
  Proof. by vm_compute. Qed.

(*|
`make` returns a new complete `iostream`, and `destroy` deletes one. The
specification of `destroy` needs `heap_objectR`: `delete` destroys the complete
object and its virtual base, and frees the storage.
|*)
  cpp.spec "make()" as make_spec with
    (\post{p}[Vptr p] p |-> iostreamR [] 1$m
       {| iostream.gcount_ := 0; iostream.written_ := 0 |}
       {| basic_ios.flags_ := 0; basic_ios.state_ := 0 |} **
     p |-> heap_objectR "iostream" iostream_size).
  cpp.spec "destroy(iostream*)" as destroy_spec with
    (\arg{p} "p" (Vptr p)
     \pre{m b} p |-> iostreamR [] 1$m m b
     \pre p |-> heap_objectR "iostream" iostream_size
     \post emp).

  Lemma make_ok : denoteModule source ** new_spec ** iostream_ctor ** basic_ios_ctor |-- make_spec.
  Proof using MOD. verify_spec'. go. Qed.
  Lemma destroy_ok : denoteModule source ** delete_spec ** delete_size_spec **
    iostream_dtor ** basic_ios_dtor |-- destroy_spec.
  Proof using MOD. verify_spec'. go. Qed.

  cpp.spec "test_heap()" as test_heap_spec with (\post[Vint 6] emp).

(*|
`destroy_ostream` deletes through a pointer to the `ostream` base of a
complete `iostream`. The destructor of `ostream` is virtual, so `delete`
finds the complete object from the identity token at `p`, whose path is
`["iostream"; "ostream"]`, and destroys it. The pointer to the complete
object is `p ,, _base "iostream" "ostream" ,, _derived "ostream" "iostream"`,
which the automation normalizes to `p`.
|*)
  cpp.spec "destroy_ostream(ostream*)" as destroy_ostream_spec with
    (\arg{po} "p" (Vptr po)
     \pre{p} [| po = p ,, _base "iostream" "ostream" |]
     \pre{m b} p |-> iostreamR [] 1$m m b
     \pre p |-> heap_objectR "iostream" iostream_size
     \post emp).

  Lemma destroy_ostream_ok : denoteModule source ** delete_spec ** delete_size_spec **
    iostream_dtor ** basic_ios_dtor |-- destroy_ostream_spec.
  Proof using MOD. verify_spec'. go. Qed.

  Lemma test_heap_ok : denoteModule source ** make_spec ** use_spec ** destroy_spec |-- test_heap_spec.
  Proof using MOD. verify_spec'. go. Qed.
End with_cpp.

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Egidy, Christian Glaßer, and Fynn
   Godau, "The Complexity of Computing Second Solutions", lipics-mfcs-2025-43, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2025.43. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Reduction.Isomorphism.Paddable
public import Papers.lipics_mfcs_2025_43.Defs

import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# 1-Paddability and Paddability

This module formalizes Section 3 of Fabian Egidy, Christian Glaßer, and Fynn Godau,
*"The Complexity of Computing Second Solutions"* (MFCS 2025, DOI `10.4230/LIPIcs.MFCS.2025.43`),
grounded directly in `Cslib.Complexity.Paddable` and
`Cslib.Complexity.PolyTimeInvertibleOneOneReducible`:

* **Definition 3.1**: 1-paddable sets via polynomial-time invertible functions (`IsOnePaddableVia`,
  `IsOnePaddable`) and polynomial-time decidability of `Set.range p`.
* **Proposition 3.2**: `IsOnePaddable A ↔ Σ* ≤_{1,i}^p A`, along with equivalence between partial
  and total polynomial-time left inverses (`PolyTimePartialInvertibleOneOneReducible` and
  `Cslib.Complexity.PolyTimeInvertibleOneOneReducible`).
* **Definition 3.3 & Proposition 3.4**: Paddable sets and `A ≠ ∅ ∧ Paddable A → IsOnePaddable A`.
* **Proposition 3.5**: `Σ* \ {[]}` is 1-paddable via `x ↦ 0x` cleanly, yet not paddable.
* **Proposition 3.6**: Every nonempty `f ∈ FNP` admits `f' ∈ FNP` in the same `1-T` search degree
  with 1-paddable domain and `dom(f) ≡ₘ dom(f')`.
-/

public section

namespace Papers.lipics_mfcs_2025_43

open Cslib Cslib.Complexity Turing.MultiTapeTM

section BitHelpers

theorem computableInPolyTime_bitsHead? :
    ComputableInPolyTime (fun w : List Bool => w.head?) encBits (encOption encBool) := by
  have h := ComputableInPolyTime.bitsGetElem? ComputableInPolyTime.id'
    (ComputableInPolyTime.const (encIn := encBits) 0)
  refine h.of_enc_eq fun w => ?_
  cases w <;> simp

end BitHelpers

/-! ### Definition 3.1 and Proposition 3.2 -/

/-- `A` is 1-paddable via `p` if `p : Σ* → Σ*` is total, injective, polynomial-time computable and
polynomial-time invertible, with `ran(p) ⊆ A` (Definition 3.1). -/
@[expose] def IsOnePaddableVia (A : Set (List Bool)) (p : List Bool → List Bool) : Prop :=
  PolyTimeInvertible p ∧ Set.range p ⊆ A

/-- `A` is 1-paddable if it is 1-paddable via some witness function `p` (Definition 3.1). -/
@[expose] def IsOnePaddable (A : Set (List Bool)) : Prop :=
  ∃ p : List Bool → List Bool, IsOnePaddableVia A p

/-- Inline remark after Definition 3.1: if `A` is 1-paddable via `p`, then `ran(p) ∈ P`. -/
theorem IsOnePaddableVia.range_mem_P {A : Set (List Bool)} {p : List Bool → List Bool}
    (h : IsOnePaddableVia A p) : Set.range p ∈ P encBits := by
  obtain ⟨_, _, inv, hinv_pt, hinv⟩ := h.1
  exact range_mem_P_of_totalPartialInverse hinv_pt hinv

/-- Any 1-paddable set is infinite (`p` injects `Set.univ : Set (List Bool)` into `A`). -/
theorem IsOnePaddable.infinite {A : Set (List Bool)} (h : IsOnePaddable A) : A.Infinite := by
  obtain ⟨p, ⟨hinj, _⟩, hsub⟩ := h
  exact Set.infinite_of_injective_forall_mem hinj fun x => hsub ⟨x, rfl⟩

/-- Every 1-paddable set is nonempty. -/
theorem IsOnePaddable.nonempty {A : Set (List Bool)} (h : IsOnePaddable A) : A.Nonempty := by
  obtain ⟨p, _, hsub⟩ := h
  exact ⟨p [], hsub ⟨[], rfl⟩⟩

/-- Reduction `A ≤_{1,i}^p B` from Section 3.1 using total polynomial-time invertible maps. -/
@[expose] def PolyTimePartialInvertibleOneOneReducible (A B : Set (List Bool)) : Prop :=
  ∃ f : List Bool → List Bool, PolyTimeInvertible f ∧ ∀ x, x ∈ A ↔ f x ∈ B

/-- `PolyTimePartialInvertibleOneOneReducible` coincides with upstream
`Cslib.Complexity.PolyTimeInvertibleOneOneReducible encBits encBits`. -/
theorem polyTimePartialInvertibleOneOneReducible_iff_upstream (A B : Set (List Bool)) :
    PolyTimePartialInvertibleOneOneReducible A B ↔
      PolyTimeInvertibleOneOneReducible encBits encBits A B := by
  constructor
  · rintro ⟨f, ⟨_, hf_pt, inv, hinv_pt, hinv⟩, hfAB⟩
    refine ⟨f, ⟨fun y => (inv y).getD [], hf_pt,
      (ComputableInPolyTime.optionGetD encBits).comp
        (hinv_pt.prod (ComputableInPolyTime.const [])),
      fun x => ?_⟩, hfAB⟩
    simp [hinv.apply_self x]
  · rintro ⟨f, ⟨g, hf_pt, hg_pt, hgf⟩, hfAB⟩
    have hinj : Function.Injective f := hgf.injective
    let inv (y : List Bool) : Option (List Bool) :=
      if f (g y) = y then some (g y) else none
    have hinv_pt : ComputableInPolyTime inv encBits (encOption encBits) := by
      have hfg : ComputableInPolyTime (fun y => f (g y)) encBits encBits := hf_pt.comp hg_pt
      have htest := hfg.decide_eq' ComputableInPolyTime.id'
      exact ComputableInPolyTime.ite_decide htest
        ((ComputableInPolyTime.optionSome encBits).comp hg_pt)
        (ComputableInPolyTime.const none)
    refine ⟨f, ⟨hinj, hf_pt, inv, hinv_pt, fun y x => ?_⟩, hfAB⟩
    dsimp only [inv]
    split_ifs with heq
    · simp only [Option.some.injEq]
      constructor
      · rintro rfl; exact heq
      · intro hfx; rw [← hfx, hgf x]
    · simp only [false_iff]
      intro hfx
      apply heq
      rw [← hfx, hgf x]

/-- **Proposition 3.2**: `A` is 1-paddable if and only if `Σ* ≤_{1,i}^p A`. -/
theorem isOnePaddable_iff_polyTimePartialInvertibleOneOneReducible (A : Set (List Bool)) :
    IsOnePaddable A ↔ PolyTimePartialInvertibleOneOneReducible Set.univ A := by
  constructor
  · rintro ⟨p, hp, hsub⟩
    exact ⟨p, hp, fun x => by simp [hsub ⟨x, rfl⟩]⟩
  · rintro ⟨f, hf, hmem⟩
    exact ⟨f, hf, by rintro y ⟨x, rfl⟩; exact (hmem x).mp (Set.mem_univ x)⟩

/-- **Proposition 3.2** (in terms of upstream `PolyTimeInvertibleOneOneReducible`). -/
theorem isOnePaddable_iff_polyTimeInvertibleOneOneReducible (A : Set (List Bool)) :
    IsOnePaddable A ↔ PolyTimeInvertibleOneOneReducible encBits encBits Set.univ A :=
  (isOnePaddable_iff_polyTimePartialInvertibleOneOneReducible A).trans
    (polyTimePartialInvertibleOneOneReducible_iff_upstream Set.univ A)

/-! ### Definition 3.3, Proposition 3.4, and Proposition 3.5 -/

/-- Paddability as stated in Definition 3.3 via a total, injective, polynomial-time invertible
pairing-style padding function `pad : Σ* × Σ* → Σ*`. -/
@[expose] def IsPaddable (A : Set (List Bool)) : Prop :=
  ∃ pad : List Bool × List Bool → List Bool,
    Function.Injective pad ∧
    ComputableInPolyTime pad (encPair encBits encBits) encBits ∧
    (∃ inv : List Bool → Option (List Bool × List Bool),
      ComputableInPolyTime inv encBits (encOption (encPair encBits encBits)) ∧
      IsTotalPartialInverse pad inv) ∧
    ∀ x y, x ∈ A ↔ pad (x, y) ∈ A

/-- Every set satisfying `IsPaddable` (Definition 3.3) satisfies upstream
`Cslib.Complexity.Paddable encBits`. -/
theorem IsPaddable.paddable {A : Set (List Bool)} (h : IsPaddable A) : Paddable encBits A := by
  obtain ⟨pad, _, hpad, ⟨inv, hinv_pt, hinv⟩, hmem⟩ := h
  refine ⟨fun a y => pad (a, y), fun z => ((inv z).getD ([], [])).2, hpad,
    (ComputableInPolyTime.snd encBits encBits).comp
      ((ComputableInPolyTime.optionGetD (encPair encBits encBits)).comp
        (hinv_pt.prod (ComputableInPolyTime.const ([], [])))),
    fun a y => ?_, fun a y => (hmem a y).symm⟩
  simp [hinv.apply_self (a, y)]

/-- **Proposition 3.4** (for upstream `Paddable encBits`): every nonempty paddable set is
1-paddable. -/
theorem isOnePaddable_of_paddable {A : Set (List Bool)} (hne : A.Nonempty)
    (hpad : Paddable encBits A) : IsOnePaddable A := by
  obtain ⟨pad, unpad, hpad_pt, hunpad_pt, hdec, hmem⟩ := hpad
  obtain ⟨a, ha⟩ := hne
  let p (y : List Bool) : List Bool := pad a y
  have hp_pt : ComputableInPolyTime p encBits encBits :=
    hpad_pt.comp ((ComputableInPolyTime.const a).prod ComputableInPolyTime.id')
  have hinj : Function.Injective p := by
    intro y₁ y₂ hy
    dsimp only [p] at hy
    have h1 := hdec a y₁
    have h2 := hdec a y₂
    rw [hy] at h1
    exact h1.symm.trans h2
  let inv (z : List Bool) : Option (List Bool) :=
    if p (unpad z) = z then some (unpad z) else none
  have hinv_pt : ComputableInPolyTime inv encBits (encOption encBits) := by
    have htest := (hp_pt.comp hunpad_pt).decide_eq' ComputableInPolyTime.id'
    exact ComputableInPolyTime.ite_decide htest
      ((ComputableInPolyTime.optionSome encBits).comp hunpad_pt)
      (ComputableInPolyTime.const none)
  refine ⟨p, ⟨hinj, hp_pt, inv, hinv_pt, fun z y => ?_⟩, ?_⟩
  · dsimp only [inv]
    split_ifs with heq
    · simp only [Option.some.injEq]
      constructor
      · rintro rfl; exact heq
      · intro hpy; rw [← hpy]; exact hdec a y
    · simp only [false_iff]
      intro hpy
      apply heq
      rw [← hpy, hdec a y]
  · rintro _ ⟨y, rfl⟩
    exact (hmem a y).mpr ha

/-- **Proposition 3.4** (for `IsPaddable`): every nonempty paddable set is 1-paddable. -/
theorem isOnePaddable_of_isPaddable {A : Set (List Bool)} (hne : A.Nonempty)
    (hpad : IsPaddable A) : IsOnePaddable A :=
  isOnePaddable_of_paddable hne hpad.paddable

/-- Helper showing `x ↦ b :: x` is polynomial-time invertible with partial inverse extracting the
tail when the first bit is `b`. -/
theorem polyTimeInvertible_cons (b : Bool) :
    PolyTimeInvertible (fun x : List Bool => b :: x) := by
  let inv (w : List Bool) : Option (List Bool) :=
    if w.head? = some b then some w.tail else none
  have hinv_pt : ComputableInPolyTime inv encBits (encOption encBits) := by
    have hhead := computableInPolyTime_bitsHead?
    have htest := hhead.decide_eq' (ComputableInPolyTime.const (some b))
    exact ComputableInPolyTime.ite_decide htest
      ((ComputableInPolyTime.optionSome encBits).comp ComputableInPolyTime.bitsTail)
      (ComputableInPolyTime.const none)
  refine ⟨List.cons_injective,
    ComputableInPolyTime.bitsCons (ComputableInPolyTime.const b) ComputableInPolyTime.id',
    inv, hinv_pt, fun y x => ?_⟩
  dsimp only [inv]
  cases y with
  | nil => simp
  | cons a t =>
    simp only [List.head?_cons, Option.some.injEq]
    split_ifs with hab
    · subst hab
      simp [List.cons.injEq, eq_comm]
    · simp only [false_iff, List.cons.injEq]
      intro h
      exact hab h.1.symm

/-- **Proposition 3.5** (part 1): `Σ* \ {[]}` is 1-paddable via `x ↦ false :: x`. -/
theorem isOnePaddable_univ_sdiff_singleton_nil :
    IsOnePaddable (Set.univ \ {([] : List Bool)}) := by
  refine ⟨fun x => false :: x, polyTimeInvertible_cons false, ?_⟩
  rintro _ ⟨x, rfl⟩
  simp

/-- **Proposition 3.5** (part 2): `Σ* \ {[]}` is not paddable under `Paddable encBits`. -/
theorem not_paddable_univ_sdiff_singleton_nil :
    ¬ Paddable encBits (Set.univ \ {([] : List Bool)}) := by
  intro hpad
  have hcompl : Paddable encBits ({([] : List Bool)}) := by
    have hEq : (Set.univ \ {([] : List Bool)})ᶜ = {([] : List Bool)} := by
      ext x; simp
    rw [← hEq]
    exact hpad.compl
  have hinf := hcompl.infinite (Set.singleton_nonempty [])
  exact hinf (Set.finite_singleton [])

/-- **Proposition 3.5** (part 2'): `Σ* \ {[]}` is not paddable under `IsPaddable`. -/
theorem not_isPaddable_univ_sdiff_singleton_nil :
    ¬ IsPaddable (Set.univ \ {([] : List Bool)}) :=
  fun h => not_paddable_univ_sdiff_singleton_nil h.paddable

/-- **Proposition 3.5**: Some sets are 1-paddable, yet not paddable. -/
theorem exists_onePaddable_not_paddable :
    ∃ A : Set (List Bool), IsOnePaddable A ∧ ¬ IsPaddable A ∧ ¬ Paddable encBits A :=
  ⟨Set.univ \ {[]}, isOnePaddable_univ_sdiff_singleton_nil,
    not_isPaddable_univ_sdiff_singleton_nil, not_paddable_univ_sdiff_singleton_nil⟩

/-! ### Proposition 3.6: 1-paddability in every nonempty `FNP` equivalence class -/

/-- Domain-padded variant `f'` used in Proposition 3.6: `f'(0x) = f(x)`, `f'(1x) = {[]}`, and
`f'([]) = {[]}`. -/
@[expose] def padDomainRel (f : SearchRel) : SearchRel
  | false :: x, y => f x y
  | true :: _, y => y = []
  | [], y => y = []

/-- `padDomainRel f ∈ FNP` whenever `f ∈ FNP` (Proposition 3.6). -/
theorem padDomainRel_mem_FNP {f : SearchRel} (hf : f ∈ FNPClass) : padDomainRel f ∈ FNPClass := by
  obtain ⟨⟨p, hp⟩, V, hV, hRV⟩ := mem_FNP.mp hf
  let check (u y : List Bool) : Bool :=
    if u.head? = some false then V (u.tail, y) else decide (y = [])
  have hcheck : ComputableInPolyTime (fun q : List Bool × List Bool => check q.1 q.2)
      (encPair encBits encBits) encBool := by
    have hhead := computableInPolyTime_bitsHead?.comp (ComputableInPolyTime.fst encBits encBits)
    have hcond := hhead.decide_eq' (ComputableInPolyTime.const (some false))
    have hfalse := hV.comp
      ((ComputableInPolyTime.bitsTail.comp (ComputableInPolyTime.fst encBits encBits)).prod
        (ComputableInPolyTime.snd encBits encBits))
    have hother :=
      (ComputableInPolyTime.snd encBits encBits).decide_eq' (ComputableInPolyTime.const [])
    exact ComputableInPolyTime.ite_decide hcond hfalse hother
  refine mem_FNP.mpr ⟨⟨p, fun u y h => ?_⟩, fun q => check q.1 q.2, hcheck, fun u y => ?_⟩
  · cases u with
    | nil =>
      change y = [] at h
      subst h
      simp
    | cons b t =>
      cases b with
      | false =>
        simp only [padDomainRel] at h
        have hlt : t.length ≤ (false :: t).length := by simp
        exact (hp t y h).trans (Polynomial.eval_mono p hlt)
      | true =>
        change y = [] at h
        subst h
        simp
  · dsimp only [check]
    cases u with
    | nil => simp [padDomainRel]
    | cons b t =>
      cases b with
      | false =>
        simpa [padDomainRel] using hRV t y
      | true =>
        simp [padDomainRel]

/-- `padDomainRel f` always has a 1-paddable domain (via `x ↦ true :: x`, Proposition 3.6). -/
theorem isOnePaddable_dom_padDomainRel (f : SearchRel) :
    IsOnePaddable (dom (padDomainRel f)) := by
  refine ⟨fun x => true :: x, polyTimeInvertible_cons true, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨[], rfl⟩

/-- `f ≡_{1-T}^p padDomainRel f` for every `f ∈ FNP` (Proposition 3.6). -/
theorem oneTuringSearchEquiv_padDomainRel {f : SearchRel} (hf : f ∈ FNPClass) :
    OneTuringSearchEquiv f (padDomainRel f) := by
  constructor
  · refine OneTuringSearchReducible.of_query_in_FNP (padDomainRel_mem_FNP hf)
      (fun x => some (false :: x)) (fun _ => none) Prod.snd
      ((ComputableInPolyTime.optionSome encBits).comp
        (ComputableInPolyTime.bitsCons (ComputableInPolyTime.const false) ComputableInPolyTime.id'))
      (ComputableInPolyTime.const none) (ComputableInPolyTime.snd encBits (encOption encBits))
      fun g' hg' x => ?_
    refine ⟨fun y hy => hg'.rel hy, fun hnone ⟨y, hy⟩ => hg'.notMem hnone ⟨y, hy⟩⟩
  · refine OneTuringSearchReducible.of_query_in_FNP hf
      (fun u => if u.head? = some false then some u.tail else none)
      (fun _ => some []) Prod.snd ?_ (ComputableInPolyTime.const (some []))
      (ComputableInPolyTime.snd encBits (encOption encBits)) fun g' hg' u => ?_
    · have hcond := computableInPolyTime_bitsHead?.decide_eq'
        (ComputableInPolyTime.const (some false))
      exact ComputableInPolyTime.ite_decide hcond
        ((ComputableInPolyTime.optionSome encBits).comp ComputableInPolyTime.bitsTail)
        (ComputableInPolyTime.const none)
    · cases u with
      | nil =>
        simp only [List.head?_nil, reduceCtorEq, ite_false]
        exact ⟨fun y hy => (Option.some.inj hy).symm, fun hnone _ => by cases hnone⟩
      | cons b t =>
        cases b with
        | false =>
          simpa [mem_searchDomain, padDomainRel] using hg' t
        | true =>
          simp only [List.head?_cons, Option.some.injEq, Bool.true_eq_false, ite_false]
          exact ⟨fun y hy => hy.symm, fun hnone _ => by cases hnone⟩

/-- `dom f ≡ₘ dom (padDomainRel f)` whenever `f` is nonempty (Proposition 3.6). -/
theorem manyOneEquiv_dom_padDomainRel {f : SearchRel} (hne : (dom f).Nonempty) :
    ManyOneEquiv (dom f) (dom (padDomainRel f)) := by
  obtain ⟨x₀, hx₀⟩ := hne
  constructor
  · refine ⟨fun x => false :: x,
      ComputableInPolyTime.bitsCons (ComputableInPolyTime.const false) ComputableInPolyTime.id',
      fun x => ?_⟩
    simp only [mem_dom, padDomainRel]
  · let r (u : List Bool) : List Bool := if u.head? = some false then u.tail else x₀
    have hr_pt : ComputableInPolyTime r encBits encBits := by
      have hcond := computableInPolyTime_bitsHead?.decide_eq'
        (ComputableInPolyTime.const (some false))
      exact ComputableInPolyTime.ite_decide hcond
        ComputableInPolyTime.bitsTail (ComputableInPolyTime.const x₀)
    refine ⟨r, hr_pt, fun u => ?_⟩
    cases u with
    | nil =>
      simp only [r, List.head?_nil, reduceCtorEq, ite_false]
      exact iff_of_true ⟨[], rfl⟩ hx₀
    | cons b t =>
      cases b with
      | false =>
        simp only [r, List.head?_cons, ↓reduceIte, List.tail_cons, mem_dom, padDomainRel]
      | true =>
        simp only [r, List.head?_cons, Option.some.injEq, Bool.true_eq_false, ite_false]
        exact iff_of_true ⟨[], rfl⟩ hx₀

/-- **Proposition 3.6**: Every nonempty `f ∈ FNP` admits `f' ∈ FNP` in the same `1-T` search degree
with 1-paddable domain and `dom(f) ≡ₘ dom(f')`. -/
theorem exists_onePaddable_in_degree {f : SearchRel} (hf : f ∈ FNPClass) (hne : (dom f).Nonempty) :
    ∃ f' ∈ FNPClass, OneTuringSearchEquiv f f' ∧ IsOnePaddable (dom f') ∧
      ManyOneEquiv (dom f) (dom f') :=
  ⟨padDomainRel f, padDomainRel_mem_FNP hf, oneTuringSearchEquiv_padDomainRel hf,
    isOnePaddable_dom_padDomainRel f, manyOneEquiv_dom_padDomainRel hne⟩

end Papers.lipics_mfcs_2025_43

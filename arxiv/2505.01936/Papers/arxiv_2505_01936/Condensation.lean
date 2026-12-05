module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Brown, Ricardo Suárez, "Algebraic
   structures arising from the finite condensation on linear orders", arXiv:2505.01936,
   https://arxiv.org/abs/2505.01936, DOI: https://doi.org/10.1007/s11083-026-09738-z. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Hom.SumLex
public import PaperLib.Order.LinearOrder.LocallyFiniteBlock.Classification

import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat

/-!
# Condensations and the Finite Condensation of Linear Orders

This module develops general condensations of linear orders and the finite condensation
`\sim_F`, anchored to `linearOrders_arxiv_Sept25.tex`.

Given a linear order `L`, a condensation (`IsCondensation`) is an equivalence relation `r` on
`L` whose equivalence classes are order-convex (`Set.OrdConnected`). The quotient
`CondensationQuot L r` inherits a linear order in which `c(x) < c(y)` iff every element of the
class of `x` precedes every element of the class of `y`. We construct the surjective map
`condensationMap L r`, the self-embedding `CondensationQuot L r ↪o L` via `Quotient.out`, and
isomorphism invariance (`condensationQuotOrderIso`).

Specializing to `Order.FiniteIntervalRel Set.univ` defines `finiteCondensationSetoid L`,
`FiniteCondensationQuot L`, and `finiteCondensationMap L`. Using
`Order.IsDBlock.classification_int`, we classify individual classes as finite, `ℕ`, `ℕᵒᵈ`, or
`ℤ`, characterize `FiniteCondensationQuot L ≃o PUnit`, prove `WellFoundedLT` inheritance, and
establish embedding and distribution criteria for `FiniteCondensationQuot (A ⊕ₗ B)` alongside
the non-distribution witness `ℕᵒᵈ ⊕ₗ ℕ`.

## Main declarations

- `IsCondensation`, `isCondensation_iff`, `IsCondensation.mem_of_le`, `IsCondensation.lt_of_not_rel`
- `CondensationQuot`, `CondensationQuot.mk`, `CondensationQuot.ind`, `CondensationQuot.out`,
  `CondensationQuot.mk_out`, `CondensationQuot.lift`, `CondensationQuot.lift_mk`,
  `CondensationQuot.sound`, `CondensationQuot.eq`, `instLinearOrderCondensationQuot`
- `condensationMap`, `condensationMap_def`, `condensationMap_apply`, `condensationMap_surjective`,
  `condensationMap_eq_iff`, `condensationMap_lt_iff`, `condensationMap_le_iff`,
  `nonempty_orderEmbedding_condensationQuot_self`, `condensationQuotOrderIso`
- `finiteCondensationSetoid`, `finiteCondensationSetoid_def`, `finiteCondensationSetoid_iff`,
  `instIsCondensationFiniteCondensationSetoid`, `FiniteCondensationQuot`, `finiteCondensationMap`,
  `finiteCondensationMap_def`, `finiteCondensationMap_apply`, `finiteCondensationMap_surjective`,
  `finiteCondensationMap_eq_iff`, `finiteCondensationMap_lt_iff`, `finiteCondensationQuotCongr`
- `finiteCondensationClass_eq_dBlockOf`, `finiteCondensationClass_classification`,
  `nonempty_orderIso_punit_finiteCondensationQuot_of_finite`,
  `nonempty_orderIso_punit_finiteCondensationQuot_nat`,
  `nonempty_orderIso_punit_finiteCondensationQuot_natDual`,
  `nonempty_orderIso_punit_finiteCondensationQuot_int`,
  `nonempty_orderIso_punit_finiteCondensationQuot_iff`
- `wellFoundedLT_condensationQuot`, `instWellFoundedLTFiniteCondensationQuot`,
  `wellFoundedLT_finiteCondensationQuot`
- `finiteCondensationSetoid_sumLex_inl`, `finiteCondensationSetoid_sumLex_inr`,
  `finiteCondensationSetoid_sumLex_inl_inr`, `finiteCondensationQuot_sumLex_orderEmbedding`,
  `finiteCondensationQuot_sumLex_orderIso_of_not_isTop`,
  `finiteCondensationQuot_sumLex_orderIso_of_not_isBot`,
  `exists_isTop_and_exists_isBot_of_not_orderIso_sumLex`,
  `not_nonempty_orderIso_finiteCondensationQuot_natDual_sumLex_nat`

## Source correspondence

- `linearOrders_arxiv_Sept25.tex` (`arXiv:2505.01936v4`):
  - Section 2 -> `IsCondensation`, `CondensationQuot`,
    `instLinearOrderCondensationQuot`, `condensationMap`, `condensationMap_surjective`,
    `condensationMap_lt_iff`, `nonempty_orderEmbedding_condensationQuot_self`,
    `condensationQuotOrderIso`.
  - Section 2 -> `finiteCondensationSetoid`,
    `finiteCondensationSetoid_iff`, `instIsCondensationFiniteCondensationSetoid`,
    `FiniteCondensationQuot`, `finiteCondensationMap`, `finiteCondensationQuotCongr`.
  - Sections 1 and 3 (`L / \sim_F \cong 1`) -> `finiteCondensationClass_eq_dBlockOf`,
    `finiteCondensationClass_classification`,
    `nonempty_orderIso_punit_finiteCondensationQuot_of_finite`,
    `nonempty_orderIso_punit_finiteCondensationQuot_nat`,
    `nonempty_orderIso_punit_finiteCondensationQuot_natDual`,
    `nonempty_orderIso_punit_finiteCondensationQuot_int`,
    `nonempty_orderIso_punit_finiteCondensationQuot_iff`.
  - Section 4 ->
    `instWellFoundedLTFiniteCondensationQuot`, `wellFoundedLT_finiteCondensationQuot`.
  - Section 5 ->
    `finiteCondensationQuot_sumLex_orderEmbedding`,
    `finiteCondensationQuot_sumLex_orderIso_of_not_isTop`,
    `finiteCondensationQuot_sumLex_orderIso_of_not_isBot`,
    `exists_isTop_and_exists_isBot_of_not_orderIso_sumLex`,
    `not_nonempty_orderIso_finiteCondensationQuot_natDual_sumLex_nat`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_01936

open PaperLib

section GeneralCondensation

/-- A condensation of a linear order `L` is an equivalence relation `r` on `L` whose equivalence
classes are order-convex (`Set.OrdConnected`). -/
class IsCondensation {L : Type*} [LinearOrder L] (r : Setoid L) : Prop where
  /-- Every equivalence class `{y : L | r.r x y}` is order-convex in `L`. -/
  ordConnected : ∀ x : L, Set.OrdConnected {y : L | r.r x y}

/-- Characterization of `IsCondensation` in terms of `Set.OrdConnected` equivalence classes. -/
theorem isCondensation_iff {L : Type*} [LinearOrder L] {r : Setoid L} :
    IsCondensation r ↔ ∀ x : L, Set.OrdConnected {y : L | r.r x y} :=
  ⟨fun h ↦ h.ordConnected, fun h ↦ ⟨h⟩⟩

/-- Any `y` lying between `r`-equivalent elements `x` and `z` is `r`-equivalent to `x`. -/
theorem IsCondensation.mem_of_le {L : Type*} [LinearOrder L] {r : Setoid L} [IsCondensation r]
    {x y z : L} (hxz : r.r x z) (hxy : x ≤ y) (hyz : y ≤ z) : r.r x y :=
  (IsCondensation.ordConnected x).out (r.refl x) hxz ⟨hxy, hyz⟩

/-- If `x ≤ y` and `¬ r.r x y` for a condensation `r`, then every element of the class of `x`
is strictly less than every element of the class of `y`. -/
theorem IsCondensation.lt_of_not_rel {L : Type*} [LinearOrder L] {r : Setoid L}
    [IsCondensation r] {x y a b : L} (hxy : x ≤ y) (hnot : ¬ r.r x y)
    (ha : r.r a x) (hb : r.r b y) : a < b := by
  by_contra hba
  rw [not_lt] at hba
  rcases le_or_gt y a with hya | hay
  · exact hnot (IsCondensation.mem_of_le (r.symm ha) hxy hya)
  · exact hnot (r.trans (r.symm ha) (r.trans (r.symm (IsCondensation.mem_of_le hb hba hay.le)) hb))

/-- The quotient type of a linear order `L` by an equivalence relation `r`. -/
def CondensationQuot (L : Type*) (r : Setoid L) : Type _ := Quotient r

namespace CondensationQuot

/-- Canonical quotient map `L → CondensationQuot L r`. -/
def mk {L : Type*} (r : Setoid L) (x : L) : CondensationQuot L r := Quotient.mk r x

/-- Induction principle on `CondensationQuot L r`. -/
theorem ind {L : Type*} {r : Setoid L} {motive : CondensationQuot L r → Prop}
    (h : ∀ x : L, motive (mk r x)) (q : CondensationQuot L r) : motive q := Quotient.ind h q

/-- Representative element in `L` for an equivalence class in `CondensationQuot L r`. -/
noncomputable def out {L : Type*} {r : Setoid L} (q : CondensationQuot L r) : L := Quotient.out q

/-- Applying `CondensationQuot.mk r` to `q.out` recovers `q`. -/
@[simp]
theorem mk_out {L : Type*} {r : Setoid L} (q : CondensationQuot L r) : mk r q.out = q :=
  Quotient.out_eq q

/-- Lift a function invariant under `r` to `CondensationQuot L r`. -/
def lift {L : Type*} {r : Setoid L} {β : Sort*} (f : L → β)
    (h : ∀ a b : L, r.r a b → f a = f b) : CondensationQuot L r → β := Quotient.lift f h

/-- Evaluation of `CondensationQuot.lift` on `CondensationQuot.mk`. -/
@[simp]
theorem lift_mk {L : Type*} {r : Setoid L} {β : Sort*} (f : L → β)
    (h : ∀ a b : L, r.r a b → f a = f b) (x : L) : lift f h (mk r x) = f x := by rfl

/-- Related elements of `L` have the same image in `CondensationQuot L r`. -/
theorem sound {L : Type*} {r : Setoid L} {x y : L} (h : r.r x y) : mk r x = mk r y :=
  Quotient.sound h

/-- Equality of classes in `CondensationQuot L r` is equivalence under `r`. -/
@[simp]
theorem eq {L : Type*} {r : Setoid L} {x y : L} : mk r x = mk r y ↔ r.r x y := Quotient.eq

end CondensationQuot

private lemma relLt_not_relLe {L : Type*} [LinearOrder L] {r : Setoid L} {x y : L}
    (h : ∀ a, r.r a x → ∀ b, r.r b y → a < b) :
    ¬ (r.r y x ∨ ∀ a, r.r a y → ∀ b, r.r b x → a < b) := by
  rintro (hyx | hyx)
  · exact lt_irrefl x (h x (r.refl x) x (r.symm hyx))
  · exact lt_irrefl x ((h x (r.refl x) y (r.refl y)).trans (hyx y (r.refl y) x (r.refl x)))

/-- A condensation quotient `CondensationQuot L r` carries the canonical linear order inherited
from `L`, where `c(x) < c(y)` iff every element of `c(x)` precedes every element of `c(y)`. -/
noncomputable instance instLinearOrderCondensationQuot {L : Type*} [LinearOrder L] (r : Setoid L)
    [IsCondensation r] : LinearOrder (CondensationQuot L r) where
  le p q := CondensationQuot.lift
    (fun x ↦ CondensationQuot.lift (fun y ↦ r.r x y ∨ ∀ a, r.r a x → ∀ b, r.r b y → a < b)
      (fun y₁ y₂ hy ↦ propext ⟨
        fun h ↦ h.elim (fun hxy ↦ Or.inl (r.trans hxy hy))
          (fun hlt ↦ Or.inr (fun a ha b hb ↦ hlt a ha b (r.trans hb (r.symm hy)))),
        fun h ↦ h.elim (fun hxy ↦ Or.inl (r.trans hxy (r.symm hy)))
          (fun hlt ↦ Or.inr (fun a ha b hb ↦ hlt a ha b (r.trans hb hy)))⟩) q)
    (fun x₁ x₂ hx ↦ by
      induction q using CondensationQuot.ind with | h y =>
      simp only [CondensationQuot.lift_mk]
      exact propext ⟨
        fun h ↦ h.elim (fun hxy ↦ Or.inl (r.trans (r.symm hx) hxy))
          (fun hlt ↦ Or.inr (fun a ha b hb ↦ hlt a (r.trans ha (r.symm hx)) b hb)),
        fun h ↦ h.elim (fun hxy ↦ Or.inl (r.trans hx hxy))
          (fun hlt ↦ Or.inr (fun a ha b hb ↦ hlt a (r.trans ha hx) b hb))⟩) p
  lt p q := CondensationQuot.lift
    (fun x ↦ CondensationQuot.lift (fun y ↦ ∀ a, r.r a x → ∀ b, r.r b y → a < b)
      (fun y₁ y₂ hy ↦ propext ⟨
        fun h a ha b hb ↦ h a ha b (r.trans hb (r.symm hy)),
        fun h a ha b hb ↦ h a ha b (r.trans hb hy)⟩) q)
    (fun x₁ x₂ hx ↦ by
      induction q using CondensationQuot.ind with | h y =>
      simp only [CondensationQuot.lift_mk]
      exact propext ⟨
        fun h a ha b hb ↦ h a (r.trans ha (r.symm hx)) b hb,
        fun h a ha b hb ↦ h a (r.trans ha hx) b hb⟩) p
  le_refl p := by
    induction p using CondensationQuot.ind with | h x =>
    exact Or.inl (r.refl x)
  le_trans p q s hpq hqs := by
    induction p using CondensationQuot.ind with | h x =>
    induction q using CondensationQuot.ind with | h y =>
    induction s using CondensationQuot.ind with | h z =>
    rcases hpq with hxy | hxy <;> rcases hqs with hyz | hyz
    · exact Or.inl (r.trans hxy hyz)
    · exact Or.inr (fun a ha b hb ↦ hyz a (r.trans ha hxy) b hb)
    · exact Or.inr (fun a ha b hb ↦ hxy a ha b (r.trans hb (r.symm hyz)))
    · exact Or.inr (fun a ha b hb ↦ (hxy a ha y (r.refl y)).trans (hyz y (r.refl y) b hb))
  lt_iff_le_not_ge p q := by
    induction p using CondensationQuot.ind with | h x =>
    induction q using CondensationQuot.ind with | h y =>
    refine ⟨fun h ↦ ⟨Or.inr h, relLt_not_relLe h⟩, ?_⟩
    rintro ⟨(hxy | hxy), hnot⟩
    · exact False.elim (hnot (Or.inl (r.symm hxy)))
    · exact hxy
  le_antisymm p q hpq hqp := by
    induction p using CondensationQuot.ind with | h x =>
    induction q using CondensationQuot.ind with | h y =>
    rcases hpq with hxy | hxy
    · exact CondensationQuot.sound hxy
    · exact False.elim (relLt_not_relLe hxy hqp)
  le_total p q := by
    induction p using CondensationQuot.ind with | h x =>
    induction q using CondensationQuot.ind with | h y =>
    by_cases h : r.r x y
    · exact Or.inl (Or.inl h)
    · rcases le_total x y with hxy | hyx
      · exact Or.inl (Or.inr (fun a ha b hb ↦ IsCondensation.lt_of_not_rel hxy h ha hb))
      · exact Or.inr (Or.inr (fun a ha b hb ↦
          IsCondensation.lt_of_not_rel hyx (fun h' ↦ h (r.symm h')) ha hb))
  toDecidableLE := Classical.decRel _
  toDecidableEq := Classical.decEq _
  toDecidableLT := Classical.decRel _

/-- The canonical order homomorphism `c : L →o CondensationQuot L r` sending each element of `L`
to its condensation equivalence class. -/
def condensationMap (L : Type*) [LinearOrder L] (r : Setoid L) [IsCondensation r] :
    L →o CondensationQuot L r where
  toFun := CondensationQuot.mk r
  monotone' x y hxy := by
    by_cases h : r.r x y
    · exact Or.inl h
    · exact Or.inr (fun a ha b hb ↦ IsCondensation.lt_of_not_rel hxy h ha hb)

/-- Evaluation of `condensationMap` at a point of `L`. -/
@[simp, grind =]
theorem condensationMap_apply {L : Type*} [LinearOrder L] {r : Setoid L} [IsCondensation r]
    (x : L) : condensationMap L r x = CondensationQuot.mk r x := by rfl

/-- Definitional characterization of `condensationMap`. -/
theorem condensationMap_def (L : Type*) [LinearOrder L] (r : Setoid L) [IsCondensation r] :
    condensationMap L r =
      ⟨CondensationQuot.mk r, fun x y hxy ↦
        condensationMap_apply (r := r) x ▸ condensationMap_apply (r := r) y ▸
          (condensationMap L r).monotone hxy⟩ := by rfl

/-- The condensation map `L →o CondensationQuot L r` is surjective. -/
theorem condensationMap_surjective (L : Type*) [LinearOrder L] (r : Setoid L)
    [IsCondensation r] : Function.Surjective (condensationMap L r) := fun q ↦ ⟨q.out, q.mk_out⟩

/-- Equality under `condensationMap` holds if and only if the inputs are `r`-equivalent. -/
theorem condensationMap_eq_iff {L : Type*} [LinearOrder L] {r : Setoid L} [IsCondensation r]
    {x y : L} : condensationMap L r x = condensationMap L r y ↔ r.r x y := CondensationQuot.eq

/-- Strict inequality `c(x) < c(y)` holds iff every member of the class of `x` precedes every
member of the class of `y`. -/
theorem condensationMap_lt_iff {L : Type*} [LinearOrder L] {r : Setoid L} [IsCondensation r]
    {x y : L} : condensationMap L r x < condensationMap L r y ↔
      ∀ a, r.r a x → ∀ b, r.r b y → a < b := Iff.rfl

/-- Non-strict inequality `c(x) ≤ c(y)` holds iff the classes coincide or every member of the
class of `x` precedes every member of the class of `y`. -/
theorem condensationMap_le_iff {L : Type*} [LinearOrder L] {r : Setoid L} [IsCondensation r]
    {x y : L} : condensationMap L r x ≤ condensationMap L r y ↔
      r.r x y ∨ ∀ a, r.r a x → ∀ b, r.r b y → a < b := Iff.rfl

/-- Every condensation quotient `CondensationQuot L r` order-embeds into `L` via
`CondensationQuot.out`. -/
theorem nonempty_orderEmbedding_condensationQuot_self (L : Type*) [LinearOrder L]
    (r : Setoid L) [IsCondensation r] : Nonempty (CondensationQuot L r ↪o L) := by
  refine ⟨OrderEmbedding.ofStrictMono (CondensationQuot.out (L := L) (r := r)) fun p q hpq ↦ ?_⟩
  have hpq' : condensationMap L r p.out < condensationMap L r q.out := by
    simpa [condensationMap_apply] using hpq
  exact (condensationMap_lt_iff.mp hpq') p.out (r.refl p.out) q.out (r.refl q.out)

/-- An order isomorphism `e : L₁ ≃o L₂` preserving and reflecting `r₁` and `r₂` induces an order
isomorphism `CondensationQuot L₁ r₁ ≃o CondensationQuot L₂ r₂`. -/
def condensationQuotOrderIso {L₁ L₂ : Type*} [LinearOrder L₁] [LinearOrder L₂]
    {r₁ : Setoid L₁} {r₂ : Setoid L₂} [IsCondensation r₁] [IsCondensation r₂]
    (e : L₁ ≃o L₂) (he : ∀ x y : L₁, r₂.r (e x) (e y) ↔ r₁.r x y) :
    CondensationQuot L₁ r₁ ≃o CondensationQuot L₂ r₂ where
  toFun := CondensationQuot.lift (fun x ↦ CondensationQuot.mk r₂ (e x))
    (fun x y hxy ↦ CondensationQuot.sound ((he x y).mpr hxy))
  invFun := CondensationQuot.lift (fun y ↦ CondensationQuot.mk r₁ (e.symm y))
    (fun y₁ y₂ hy ↦ CondensationQuot.sound ((he (e.symm y₁) (e.symm y₂)).mp (by simpa using hy)))
  left_inv p := by induction p using CondensationQuot.ind with | h x => simp
  right_inv q := by induction q using CondensationQuot.ind with | h y => simp
  map_rel_iff' {p q} := by
    induction p using CondensationQuot.ind with | h x =>
    induction q using CondensationQuot.ind with | h y =>
    change CondensationQuot.mk r₂ (e x) ≤ CondensationQuot.mk r₂ (e y) ↔
      CondensationQuot.mk r₁ x ≤ CondensationQuot.mk r₁ y
    rw [← condensationMap_apply, ← condensationMap_apply, ← condensationMap_apply,
      ← condensationMap_apply, condensationMap_le_iff, condensationMap_le_iff, he x y]
    refine or_congr_right ⟨fun h a ha b hb ↦ ?_, fun h a' ha' b' hb' ↦ ?_⟩
    · exact e.lt_iff_lt.mp (h (e a) ((he a x).mpr ha) (e b) ((he b y).mpr hb))
    · have hlt : e.symm a' < e.symm b' :=
        h (e.symm a') ((he (e.symm a') x).mp (by simpa using ha'))
          (e.symm b') ((he (e.symm b') y).mp (by simpa using hb'))
      simpa using e.lt_iff_lt.mpr hlt

/-- Evaluation of `condensationQuotOrderIso` on `CondensationQuot.mk`. -/
@[simp, grind =]
theorem condensationQuotOrderIso_apply_mk {L₁ L₂ : Type*} [LinearOrder L₁] [LinearOrder L₂]
    {r₁ : Setoid L₁} {r₂ : Setoid L₂} [IsCondensation r₁] [IsCondensation r₂]
    (e : L₁ ≃o L₂) (he : ∀ x y : L₁, r₂.r (e x) (e y) ↔ r₁.r x y) (x : L₁) :
    condensationQuotOrderIso e he (CondensationQuot.mk r₁ x) = CondensationQuot.mk r₂ (e x) :=
  by rfl

/-- Evaluation of `(condensationQuotOrderIso e he).symm` on `CondensationQuot.mk`. -/
@[simp, grind =]
theorem condensationQuotOrderIso_symm_apply_mk {L₁ L₂ : Type*} [LinearOrder L₁] [LinearOrder L₂]
    {r₁ : Setoid L₁} {r₂ : Setoid L₂} [IsCondensation r₁] [IsCondensation r₂]
    (e : L₁ ≃o L₂) (he : ∀ x y : L₁, r₂.r (e x) (e y) ↔ r₁.r x y) (y : L₂) :
    (condensationQuotOrderIso e he).symm (CondensationQuot.mk r₂ y) =
      CondensationQuot.mk r₁ (e.symm y) := by rfl

end GeneralCondensation

section FiniteCondensationDef

/-- The finite condensation equivalence relation `~_F` on a linear order `L`, relating `x` and
`y` iff `Set.uIcc x y` is finite. -/
def finiteCondensationSetoid (L : Type*) [LinearOrder L] : Setoid L where
  r x y := Order.FiniteIntervalRel Set.univ x y
  iseqv :=
    ⟨Order.finiteIntervalRel_refl Set.univ,
     fun h ↦ Order.finiteIntervalRel_symm h,
     fun h₁ h₂ ↦ Order.finiteIntervalRel_trans h₁ h₂⟩

/-- Definitional expansion of `(finiteCondensationSetoid L).r`. -/
theorem finiteCondensationSetoid_def (L : Type*) [LinearOrder L] (x y : L) :
    (finiteCondensationSetoid L).r x y ↔ Order.FiniteIntervalRel Set.univ x y := Iff.rfl

/-- Two elements `x, y : L` satisfy `finiteCondensationSetoid L` iff `Set.uIcc x y` is finite. -/
@[simp, grind =]
theorem finiteCondensationSetoid_iff {L : Type*} [LinearOrder L] {x y : L} :
    (finiteCondensationSetoid L).r x y ↔ (Set.uIcc x y).Finite := by
  rw [finiteCondensationSetoid_def, Order.finiteIntervalRel_iff, Set.inter_univ]

/-- The finite condensation `finiteCondensationSetoid L` is a condensation on `L`. -/
instance instIsCondensationFiniteCondensationSetoid (L : Type*) [LinearOrder L] :
    IsCondensation (finiteCondensationSetoid L) where
  ordConnected x := by
    refine ⟨fun a ha b hb z hz ↦ ?_⟩
    have hB : Order.IsDBlock (Set.univ : Set L) (Order.dBlockOf Set.univ x) :=
      Order.isDBlock_dBlockOf (Set.mem_univ x)
    have ha' := Order.mem_dBlockOf_iff.mpr ⟨Set.mem_univ a, ha⟩
    have hb' := Order.mem_dBlockOf_iff.mpr ⟨Set.mem_univ b, hb⟩
    exact (Order.mem_dBlockOf_iff.mp (hB.ordConnected_rel ha' hb' (Set.mem_univ z) hz.1 hz.2)).2

/-- The quotient linear order `L / ~_F` under the finite condensation. -/
abbrev FiniteCondensationQuot (L : Type*) [LinearOrder L] : Type _ :=
  CondensationQuot L (finiteCondensationSetoid L)

/-- The canonical finite condensation map `c_F : L →o FiniteCondensationQuot L`. -/
def finiteCondensationMap (L : Type*) [LinearOrder L] : L →o FiniteCondensationQuot L :=
  condensationMap L (finiteCondensationSetoid L)

/-- Definitional characterization of `finiteCondensationMap`. -/
theorem finiteCondensationMap_def (L : Type*) [LinearOrder L] :
    finiteCondensationMap L = condensationMap L (finiteCondensationSetoid L) := by rfl

/-- Evaluation of `finiteCondensationMap` at a point of `L`. -/
@[simp, grind =]
theorem finiteCondensationMap_apply {L : Type*} [LinearOrder L] (x : L) :
    finiteCondensationMap L x = CondensationQuot.mk (finiteCondensationSetoid L) x := by rfl

/-- The finite condensation map `L →o FiniteCondensationQuot L` is surjective. -/
theorem finiteCondensationMap_surjective (L : Type*) [LinearOrder L] :
    Function.Surjective (finiteCondensationMap L) :=
  condensationMap_surjective L (finiteCondensationSetoid L)

/-- Equality under `finiteCondensationMap` holds iff `Set.uIcc x y` is finite. -/
theorem finiteCondensationMap_eq_iff {L : Type*} [LinearOrder L] {x y : L} :
    finiteCondensationMap L x = finiteCondensationMap L y ↔ (Set.uIcc x y).Finite := by
  rw [finiteCondensationMap_def, condensationMap_eq_iff, finiteCondensationSetoid_iff]

/-- Strict inequality `c_F(x) < c_F(y)` holds iff every member of the class of `x` precedes
every member of the class of `y`. -/
theorem finiteCondensationMap_lt_iff {L : Type*} [LinearOrder L] {x y : L} :
    finiteCondensationMap L x < finiteCondensationMap L y ↔
      ∀ a, (finiteCondensationSetoid L).r a x → ∀ b, (finiteCondensationSetoid L).r b y → a < b :=
  condensationMap_lt_iff

/-- An order isomorphism `e : L₁ ≃o L₂` induces an order isomorphism
`FiniteCondensationQuot L₁ ≃o FiniteCondensationQuot L₂`. -/
def finiteCondensationQuotCongr {L₁ L₂ : Type*} [LinearOrder L₁] [LinearOrder L₂]
    (e : L₁ ≃o L₂) : FiniteCondensationQuot L₁ ≃o FiniteCondensationQuot L₂ :=
  condensationQuotOrderIso e (fun x y ↦ by
    simpa [finiteCondensationSetoid_def, Set.image_univ, e.surjective.range_eq] using
      Order.finiteIntervalRel_orderIso_iff e Set.univ x y)

/-- Definitional formula for `finiteCondensationQuotCongr`. -/
theorem finiteCondensationQuotCongr_def {L₁ L₂ : Type*} [LinearOrder L₁] [LinearOrder L₂]
    (e : L₁ ≃o L₂) :
    finiteCondensationQuotCongr e = condensationQuotOrderIso e (fun x y ↦ by
      simpa [finiteCondensationSetoid_def, Set.image_univ, e.surjective.range_eq] using
        Order.finiteIntervalRel_orderIso_iff e Set.univ x y) := by rfl

/-- Evaluation of `finiteCondensationQuotCongr` on `CondensationQuot.mk`. -/
@[simp, grind =]
theorem finiteCondensationQuotCongr_apply_mk {L₁ L₂ : Type*} [LinearOrder L₁] [LinearOrder L₂]
    (e : L₁ ≃o L₂) (x : L₁) :
    finiteCondensationQuotCongr e (CondensationQuot.mk (finiteCondensationSetoid L₁) x) =
      CondensationQuot.mk (finiteCondensationSetoid L₂) (e x) := by rfl

/-- Evaluation of `(finiteCondensationQuotCongr e).symm` on `CondensationQuot.mk`. -/
@[simp, grind =]
theorem finiteCondensationQuotCongr_symm_apply_mk {L₁ L₂ : Type*} [LinearOrder L₁]
    [LinearOrder L₂] (e : L₁ ≃o L₂) (y : L₂) :
    (finiteCondensationQuotCongr e).symm (CondensationQuot.mk (finiteCondensationSetoid L₂) y) =
      CondensationQuot.mk (finiteCondensationSetoid L₁) (e.symm y) := by rfl

end FiniteCondensationDef

section TrivialCharacterization

/-- Each finite-condensation class equals `Order.dBlockOf Set.univ x`. -/
theorem finiteCondensationClass_eq_dBlockOf (L : Type*) [LinearOrder L] (x : L) :
    {y : L | (finiteCondensationSetoid L).r x y} = Order.dBlockOf Set.univ x := by
  ext y
  rw [Set.mem_ofPred_eq, finiteCondensationSetoid_def, Order.mem_dBlockOf_iff]
  exact ⟨fun h ↦ ⟨Set.mem_univ y, h⟩, fun h ↦ h.2⟩

/-- Every finite-condensation class in `L` is finite or order-isomorphic to `ℕ`, `ℕᵒᵈ`, or `ℤ`. -/
theorem finiteCondensationClass_classification (L : Type*) [LinearOrder L] (x : L) :
    {y : L | (finiteCondensationSetoid L).r x y}.Finite ∨
      Nonempty (↥{y : L | (finiteCondensationSetoid L).r x y} ≃o ℕ) ∨
      Nonempty (↥{y : L | (finiteCondensationSetoid L).r x y} ≃o ℕᵒᵈ) ∨
      Nonempty (↥{y : L | (finiteCondensationSetoid L).r x y} ≃o ℤ) := by
  rw [finiteCondensationClass_eq_dBlockOf]
  rcases (Order.isDBlock_dBlockOf (Set.mem_univ x)).classification_int with
    hfin | hNat | hDual | hInt
  · exact Or.inl hfin
  · rcases hNat with ⟨e⟩; exact Or.inr (Or.inl ⟨e.trans Order.orderIsoNatIciOne.symm⟩)
  · rcases hDual with ⟨e⟩
    exact Or.inr (Or.inr (Or.inl ⟨e.trans Order.orderIsoNatDualIicNegOne.symm⟩))
  · exact Or.inr (Or.inr (Or.inr hInt))

private lemma nonempty_orderIso_punit_finiteCondensationQuot_of_all_rel {L : Type*} [LinearOrder L]
    (hne : Nonempty L) (hall : ∀ x y : L, (finiteCondensationSetoid L).r x y) :
    Nonempty (FiniteCondensationQuot L ≃o PUnit) := by
  rcases hne with ⟨x₀⟩
  have hsub : Subsingleton (FiniteCondensationQuot L) := ⟨fun p q ↦ by
    induction p using CondensationQuot.ind with | h x =>
    induction q using CondensationQuot.ind with | h y =>
    exact CondensationQuot.sound (hall x y)⟩
  refine ⟨⟨⟨fun _ ↦ PUnit.unit, fun _ ↦ finiteCondensationMap L x₀,
    fun _ ↦ Subsingleton.elim _ _, fun _ ↦ rfl⟩, fun {a b} ↦ ?_⟩⟩
  have ha : a = finiteCondensationMap L x₀ := Subsingleton.elim _ _
  have hb : b = finiteCondensationMap L x₀ := Subsingleton.elim _ _
  subst ha hb; simp

/-- Any nonempty finite linear order has finite condensation isomorphic to `PUnit`. -/
theorem nonempty_orderIso_punit_finiteCondensationQuot_of_finite {L : Type*} [LinearOrder L]
    (hne : Nonempty L) (hfin : Finite L) : Nonempty (FiniteCondensationQuot L ≃o PUnit) :=
  let _ : Finite L := hfin
  nonempty_orderIso_punit_finiteCondensationQuot_of_all_rel hne
    (fun _ _ ↦ finiteCondensationSetoid_iff.mpr (Set.toFinite _))

/-- The finite condensation of `ℕ` is order-isomorphic to `PUnit`. -/
theorem nonempty_orderIso_punit_finiteCondensationQuot_nat :
    Nonempty (FiniteCondensationQuot ℕ ≃o PUnit) :=
  nonempty_orderIso_punit_finiteCondensationQuot_of_all_rel ⟨0⟩ (fun m n ↦ by
    rw [finiteCondensationSetoid_iff]; exact Set.finite_Icc (min m n) (max m n))

/-- The finite condensation of `ℕᵒᵈ` is order-isomorphic to `PUnit`. -/
theorem nonempty_orderIso_punit_finiteCondensationQuot_natDual :
    Nonempty (FiniteCondensationQuot ℕᵒᵈ ≃o PUnit) :=
  nonempty_orderIso_punit_finiteCondensationQuot_of_all_rel ⟨OrderDual.toDual 0⟩ (fun m n ↦ by
    rw [finiteCondensationSetoid_iff]
    rcases le_total m n with h | h <;> [rw [Set.uIcc_of_le h]; rw [Set.uIcc_of_ge h]] <;>
      exact ((Set.finite_Icc _ _).preimage OrderDual.ofDual.injective.injOn).subset
        fun _ hk ↦ ⟨hk.2, hk.1⟩)

/-- The finite condensation of `ℤ` is order-isomorphic to `PUnit`. -/
theorem nonempty_orderIso_punit_finiteCondensationQuot_int :
    Nonempty (FiniteCondensationQuot ℤ ≃o PUnit) :=
  nonempty_orderIso_punit_finiteCondensationQuot_of_all_rel ⟨0⟩ (fun x y ↦ by
    rw [finiteCondensationSetoid_iff]; exact Set.finite_Icc (min x y) (max x y))

/-- A linear order `L` satisfies `FiniteCondensationQuot L ≃o PUnit` iff `L` is nonempty and is
either finite or order-isomorphic to `ℕ`, `ℕᵒᵈ`, or `ℤ`. -/
theorem nonempty_orderIso_punit_finiteCondensationQuot_iff {L : Type*} [LinearOrder L] :
    Nonempty (FiniteCondensationQuot L ≃o PUnit) ↔
      Nonempty L ∧ (Finite L ∨ Nonempty (L ≃o ℕ) ∨ Nonempty (L ≃o ℕᵒᵈ) ∨ Nonempty (L ≃o ℤ)) := by
  constructor
  · rintro ⟨e⟩
    let x₀ : L := (e.symm PUnit.unit).out
    refine ⟨⟨x₀⟩, ?_⟩
    have huniv : {y : L | (finiteCondensationSetoid L).r x₀ y} = Set.univ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [← condensationMap_eq_iff (L := L) (r := finiteCondensationSetoid L)]
      exact e.injective (Subsingleton.elim _ _)
    let eUniv : L ≃o ↥{y : L | (finiteCondensationSetoid L).r x₀ y} :=
      ⟨⟨fun y ↦ ⟨y, huniv ▸ Set.mem_univ y⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
    rcases finiteCondensationClass_classification L x₀ with hfin | hNat | hDual | hInt
    · exact Or.inl (Set.finite_univ_iff.mp (huniv ▸ hfin))
    · rcases hNat with ⟨eNat⟩; exact Or.inr (Or.inl ⟨eUniv.trans eNat⟩)
    · rcases hDual with ⟨eDual⟩; exact Or.inr (Or.inr (Or.inl ⟨eUniv.trans eDual⟩))
    · rcases hInt with ⟨eInt⟩; exact Or.inr (Or.inr (Or.inr ⟨eUniv.trans eInt⟩))
  · rintro ⟨hne, hfin | hNat | hDual | hInt⟩
    · exact nonempty_orderIso_punit_finiteCondensationQuot_of_finite hne hfin
    · rcases hNat with ⟨e⟩; rcases nonempty_orderIso_punit_finiteCondensationQuot_nat with ⟨e'⟩
      exact ⟨(finiteCondensationQuotCongr e).trans e'⟩
    · rcases hDual with ⟨e⟩
      rcases nonempty_orderIso_punit_finiteCondensationQuot_natDual with ⟨e'⟩
      exact ⟨(finiteCondensationQuotCongr e).trans e'⟩
    · rcases hInt with ⟨e⟩; rcases nonempty_orderIso_punit_finiteCondensationQuot_int with ⟨e'⟩
      exact ⟨(finiteCondensationQuotCongr e).trans e'⟩

end TrivialCharacterization

section WellOrdered

/-- Any condensation quotient `CondensationQuot L r` of a well-ordered linear order `L` is
well-ordered (`WellFoundedLT`). -/
theorem wellFoundedLT_condensationQuot {L : Type*} [LinearOrder L] (r : Setoid L)
    [IsCondensation r] [WellFoundedLT L] : WellFoundedLT (CondensationQuot L r) := by
  rcases nonempty_orderEmbedding_condensationQuot_self L r with ⟨e⟩
  exact Subrelation.wf (fun h ↦ e.lt_iff_lt.mpr h) (InvImage.wf e wellFounded_lt)

/-- If `L` is well-ordered (`WellFoundedLT L`), then `FiniteCondensationQuot L` is well-ordered. -/
instance instWellFoundedLTFiniteCondensationQuot {L : Type*} [LinearOrder L] [WellFoundedLT L] :
    WellFoundedLT (FiniteCondensationQuot L) :=
  wellFoundedLT_condensationQuot (finiteCondensationSetoid L)

/-- Explicit theorem form of `instWellFoundedLTFiniteCondensationQuot`. -/
theorem wellFoundedLT_finiteCondensationQuot {L : Type*} [LinearOrder L] [WellFoundedLT L] :
    WellFoundedLT (FiniteCondensationQuot L) := inferInstance

end WellOrdered

section SumDistribution

/-- Two left-summand elements of `A ⊕ₗ B` are equivalent under `finiteCondensationSetoid` iff
they are equivalent in `A`. -/
theorem finiteCondensationSetoid_sumLex_inl {A B : Type*} [LinearOrder A] [LinearOrder B]
    {a₁ a₂ : A} :
    (finiteCondensationSetoid (A ⊕ₗ B)).r (toLex (Sum.inl a₁)) (toLex (Sum.inl a₂)) ↔
      (finiteCondensationSetoid A).r a₁ a₂ := by
  rw [finiteCondensationSetoid_iff, finiteCondensationSetoid_iff]
  have heq : (OrderEmbedding.sumLexInl A B) '' Set.uIcc a₁ a₂ =
      Set.uIcc (toLex (Sum.inl a₁) : A ⊕ₗ B) (toLex (Sum.inl a₂)) := by
    ext z; constructor
    · rintro ⟨a, ha, rfl⟩; simpa [Set.mem_uIcc] using ha
    · intro hz; rcases hz' : ofLex z with a | b
      · rw [← toLex_ofLex z, hz'] at hz ⊢; exact ⟨a, by simpa [Set.mem_uIcc] using hz, rfl⟩
      · rw [← toLex_ofLex z, hz', Set.mem_uIcc] at hz
        rcases hz with ⟨_, hle⟩ | ⟨_, hle⟩ <;> exact False.elim (Sum.Lex.not_inr_le_inl hle)
  rw [← heq]
  exact Set.finite_image_iff (OrderEmbedding.sumLexInl A B).injective.injOn

/-- Two right-summand elements of `A ⊕ₗ B` are equivalent under `finiteCondensationSetoid` iff
they are equivalent in `B`. -/
theorem finiteCondensationSetoid_sumLex_inr {A B : Type*} [LinearOrder A] [LinearOrder B]
    {b₁ b₂ : B} :
    (finiteCondensationSetoid (A ⊕ₗ B)).r (toLex (Sum.inr b₁)) (toLex (Sum.inr b₂)) ↔
      (finiteCondensationSetoid B).r b₁ b₂ := by
  rw [finiteCondensationSetoid_iff, finiteCondensationSetoid_iff]
  have heq : (OrderEmbedding.sumLexInr A B) '' Set.uIcc b₁ b₂ =
      Set.uIcc (toLex (Sum.inr b₁) : A ⊕ₗ B) (toLex (Sum.inr b₂)) := by
    ext z; constructor
    · rintro ⟨b, hb, rfl⟩; simpa [Set.mem_uIcc] using hb
    · intro hz; rcases hz' : ofLex z with a | b
      · rw [← toLex_ofLex z, hz', Set.mem_uIcc] at hz
        rcases hz with ⟨hle, _⟩ | ⟨hle, _⟩ <;> exact False.elim (Sum.Lex.not_inr_le_inl hle)
      · rw [← toLex_ofLex z, hz'] at hz ⊢; exact ⟨b, by simpa [Set.mem_uIcc] using hz, rfl⟩
  rw [← heq]
  exact Set.finite_image_iff (OrderEmbedding.sumLexInr A B).injective.injOn

/-- A left-summand element `a : A` and a right-summand element `b : B` are equivalent under
`finiteCondensationSetoid (A ⊕ₗ B)` iff `Set.Ici a` in `A` and `Set.Iic b` in `B` are finite. -/
theorem finiteCondensationSetoid_sumLex_inl_inr {A B : Type*} [LinearOrder A] [LinearOrder B]
    {a : A} {b : B} :
    (finiteCondensationSetoid (A ⊕ₗ B)).r (toLex (Sum.inl a)) (toLex (Sum.inr b)) ↔
      (Set.Ici a).Finite ∧ (Set.Iic b).Finite := by
  rw [finiteCondensationSetoid_iff, Set.uIcc_of_le (Sum.Lex.inl_le_inr a b)]
  have heq : Set.Icc (toLex (Sum.inl a) : A ⊕ₗ B) (toLex (Sum.inr b)) =
      (OrderEmbedding.sumLexInl A B '' Set.Ici a) ∪
        (OrderEmbedding.sumLexInr A B '' Set.Iic b) := by
    ext z; constructor
    · rintro ⟨hlo, hhi⟩; rcases hz : ofLex z with a' | b'
      · rw [← toLex_ofLex z, hz] at hlo ⊢
        exact Or.inl ⟨a', Sum.Lex.inl_le_inl_iff.mp hlo, rfl⟩
      · rw [← toLex_ofLex z, hz] at hhi ⊢
        exact Or.inr ⟨b', Sum.Lex.inr_le_inr_iff.mp hhi, rfl⟩
    · rintro (⟨a', ha', rfl⟩ | ⟨b', hb', rfl⟩)
      · exact ⟨Sum.Lex.inl_le_inl_iff.mpr ha', Sum.Lex.inl_le_inr a' b⟩
      · exact ⟨Sum.Lex.inl_le_inr a b', Sum.Lex.inr_le_inr_iff.mpr hb'⟩
  rw [heq, Set.finite_union, Set.finite_image_iff (OrderEmbedding.sumLexInl A B).injective.injOn,
    Set.finite_image_iff (OrderEmbedding.sumLexInr A B).injective.injOn]

private lemma exists_inr_of_not_exists_inl {A B : Type*} [LinearOrder A] [LinearOrder B]
    {q : FiniteCondensationQuot (A ⊕ₗ B)}
    (hq : ¬ ∃ a : A, finiteCondensationMap (A ⊕ₗ B) (toLex (Sum.inl a)) = q) :
    ∃ b : B, finiteCondensationMap (A ⊕ₗ B) (toLex (Sum.inr b)) = q := by
  rcases hx : ofLex q.out with a | b
  · exact False.elim (hq ⟨a, by
      rw [← hx, toLex_ofLex, finiteCondensationMap_apply, CondensationQuot.mk_out]⟩)
  · exact ⟨b, by rw [← hx, toLex_ofLex, finiteCondensationMap_apply, CondensationQuot.mk_out]⟩

private lemma finiteCondensationMap_lt_of_mono_lt {X Y : Type*} [LinearOrder X] [LinearOrder Y]
    {g : X ↪o Y} {x₁ x₂ : X}
    (hrel : ∀ u v : X, (finiteCondensationSetoid Y).r (g u) (g v) ↔
      (finiteCondensationSetoid X).r u v)
    (hlt : finiteCondensationMap Y (g x₁) < finiteCondensationMap Y (g x₂)) :
    finiteCondensationMap X x₁ < finiteCondensationMap X x₂ := by
  have hnot : ¬ (finiteCondensationSetoid X).r x₁ x₂ := fun h ↦
    hlt.ne (finiteCondensationMap_eq_iff.mpr (finiteCondensationSetoid_iff.mp ((hrel x₁ x₂).mpr h)))
  have hx : x₁ ≤ x₂ := by
    by_contra hle
    exact not_lt_of_ge ((finiteCondensationMap Y).monotone
      (g.monotone (not_le.mp hle).le)) hlt
  exact finiteCondensationMap_lt_iff.mpr
    (fun u hu v hv ↦ IsCondensation.lt_of_not_rel hx hnot hu hv)

/-- For any linear orders `A` and `B`, `FiniteCondensationQuot (A ⊕ₗ B)` order-embeds into
`FiniteCondensationQuot A ⊕ₗ FiniteCondensationQuot B`. -/
theorem finiteCondensationQuot_sumLex_orderEmbedding (A B : Type*) [LinearOrder A] [LinearOrder B] :
    Nonempty (FiniteCondensationQuot (A ⊕ₗ B) ↪o
      (FiniteCondensationQuot A ⊕ₗ FiniteCondensationQuot B)) := by
  classical
  let P (q : FiniteCondensationQuot (A ⊕ₗ B)) : Prop :=
    ∃ a : A, finiteCondensationMap (A ⊕ₗ B) (toLex (Sum.inl a)) = q
  let f (q : FiniteCondensationQuot (A ⊕ₗ B)) :
      FiniteCondensationQuot A ⊕ₗ FiniteCondensationQuot B :=
    if h : P q then toLex (Sum.inl (finiteCondensationMap A h.choose))
    else toLex (Sum.inr (finiteCondensationMap B (exists_inr_of_not_exists_inl h).choose))
  refine ⟨OrderEmbedding.ofStrictMono f fun q₁ q₂ hq ↦ ?_⟩
  dsimp only [f]
  split_ifs with h₁ h₂ h₂
  · rw [Sum.Lex.inl_lt_inl_iff]
    exact finiteCondensationMap_lt_of_mono_lt (g := OrderEmbedding.sumLexInl A B)
      (fun _ _ ↦ finiteCondensationSetoid_sumLex_inl)
      (by simp only [OrderEmbedding.sumLexInl_apply]; rwa [h₁.choose_spec, h₂.choose_spec])
  · exact Sum.Lex.inl_lt_inr _ _
  · exfalso
    have hge : q₂ ≤ q₁ := by
      rw [← h₂.choose_spec, ← (exists_inr_of_not_exists_inl h₁).choose_spec]
      exact (finiteCondensationMap (A ⊕ₗ B)).monotone (Sum.Lex.inl_le_inr _ _)
    exact not_lt_of_ge hge hq
  · rw [Sum.Lex.inr_lt_inr_iff]
    exact finiteCondensationMap_lt_of_mono_lt (g := OrderEmbedding.sumLexInr A B)
      (fun _ _ ↦ finiteCondensationSetoid_sumLex_inr)
      (by simp only [OrderEmbedding.sumLexInr_apply]
          rwa [(exists_inr_of_not_exists_inl h₁).choose_spec,
            (exists_inr_of_not_exists_inl h₂).choose_spec])

private def liftSumLexHom {X Y : Type*} [LinearOrder X] [LinearOrder Y] (g : X ↪o Y)
    (hrel : ∀ u v : X, (finiteCondensationSetoid Y).r (g u) (g v) ↔
      (finiteCondensationSetoid X).r u v) :
    FiniteCondensationQuot X →o FiniteCondensationQuot Y where
  toFun := CondensationQuot.lift (fun x ↦ finiteCondensationMap Y (g x))
    (fun u v h ↦ CondensationQuot.sound ((hrel u v).mpr h))
  monotone' p q hpq := by
    induction p using CondensationQuot.ind with | h x₁ =>
    induction q using CondensationQuot.ind with | h x₂ =>
    rcases hpq with h | h
    · exact le_of_eq (CondensationQuot.sound ((hrel x₁ x₂).mpr h))
    · have hx := h x₁ ((finiteCondensationSetoid X).refl x₁) x₂
        ((finiteCondensationSetoid X).refl x₂)
      exact (finiteCondensationMap Y).monotone (g.monotone hx.le)

private lemma strictMono_liftSumLexHom {X Y : Type*} [LinearOrder X] [LinearOrder Y] (g : X ↪o Y)
    (hrel : ∀ u v : X, (finiteCondensationSetoid Y).r (g u) (g v) ↔
      (finiteCondensationSetoid X).r u v) :
    StrictMono (liftSumLexHom g hrel) := fun p q hpq ↦ by
  induction p using CondensationQuot.ind with | h x₁ =>
  induction q using CondensationQuot.ind with | h x₂ =>
  have hx : x₁ < x₂ :=
    hpq x₁ ((finiteCondensationSetoid X).refl x₁) x₂ ((finiteCondensationSetoid X).refl x₂)
  have hnot : ¬ (finiteCondensationSetoid X).r x₁ x₂ := fun h' ↦
    lt_irrefl x₁ (hpq x₁ ((finiteCondensationSetoid X).refl x₁) x₁ h')
  exact finiteCondensationMap_lt_iff.mpr (fun u hu v hv ↦
    IsCondensation.lt_of_not_rel (g.monotone hx.le) (fun h' ↦ hnot ((hrel x₁ x₂).mp h')) hu hv)

private lemma finiteCondensationQuot_sumLex_orderIso_of_disjoint_cross
    {A B : Type*} [LinearOrder A] [LinearOrder B]
    (hcross : ∀ (a : A) (b : B),
      ¬ (finiteCondensationSetoid (A ⊕ₗ B)).r (toLex (Sum.inl a)) (toLex (Sum.inr b))) :
    Nonempty (FiniteCondensationQuot (A ⊕ₗ B) ≃o
      (FiniteCondensationQuot A ⊕ₗ FiniteCondensationQuot B)) := by
  classical
  let f₁ := liftSumLexHom (OrderEmbedding.sumLexInl A B)
    (fun _ _ ↦ finiteCondensationSetoid_sumLex_inl)
  let f₂ := liftSumLexHom (OrderEmbedding.sumLexInr A B)
    (fun _ _ ↦ finiteCondensationSetoid_sumLex_inr)
  have hsep : ∀ p q, f₁ p ≤ f₂ q := fun p q ↦ by
    induction p using CondensationQuot.ind with | h a =>
    induction q using CondensationQuot.ind with | h b =>
    exact (finiteCondensationMap (A ⊕ₗ B)).monotone (Sum.Lex.inl_le_inr a b)
  let F := OrderHom.sumLexDesc f₁ f₂ hsep
  have hInlStrict : StrictMono f₁ := strictMono_liftSumLexHom _ _
  have hInrStrict : StrictMono f₂ := strictMono_liftSumLexHom _ _
  have hF_strict : StrictMono F := fun x y hxy ↦ by
    rcases hx : ofLex x with p₁ | q₁ <;> rcases hy : ofLex y with p₂ | q₂
    · rw [← toLex_ofLex x, hx, ← toLex_ofLex y, hy] at hxy ⊢
      exact hInlStrict (Sum.Lex.inl_lt_inl_iff.mp hxy)
    · rw [← toLex_ofLex x, hx, ← toLex_ofLex y, hy]
      induction p₁ using CondensationQuot.ind with | h a =>
      induction q₂ using CondensationQuot.ind with | h b =>
      change finiteCondensationMap (A ⊕ₗ B) (toLex (Sum.inl a)) <
        finiteCondensationMap (A ⊕ₗ B) (toLex (Sum.inr b))
      exact finiteCondensationMap_lt_iff.mpr (fun u hu v hv ↦
        IsCondensation.lt_of_not_rel (Sum.Lex.inl_le_inr a b) (hcross a b) hu hv)
    · rw [← toLex_ofLex x, hx, ← toLex_ofLex y, hy] at hxy
      exact False.elim (Sum.Lex.not_inr_le_inl hxy.le)
    · rw [← toLex_ofLex x, hx, ← toLex_ofLex y, hy] at hxy ⊢
      exact hInrStrict (Sum.Lex.inr_lt_inr_iff.mp hxy)
  have hF_surj : Function.Surjective F := fun z ↦ by
    rcases hz : ofLex z.out with a | b
    · refine ⟨toLex (Sum.inl (finiteCondensationMap A a)), ?_⟩
      change finiteCondensationMap (A ⊕ₗ B) (toLex (Sum.inl a)) = z
      rw [← hz, toLex_ofLex, finiteCondensationMap_apply, CondensationQuot.mk_out]
    · refine ⟨toLex (Sum.inr (finiteCondensationMap B b)), ?_⟩
      change finiteCondensationMap (A ⊕ₗ B) (toLex (Sum.inr b)) = z
      rw [← hz, toLex_ofLex, finiteCondensationMap_apply, CondensationQuot.mk_out]
  exact ⟨(StrictMono.orderIsoOfRightInverse F hF_strict _
    (Function.rightInverse_surjInv hF_surj)).symm⟩

/-- If `A` has no greatest element, then finite condensation distributes over `A ⊕ₗ B`. -/
theorem finiteCondensationQuot_sumLex_orderIso_of_not_isTop {A B : Type*} [LinearOrder A]
    [LinearOrder B] (hnot : ¬ ∃ a : A, IsTop a) :
    Nonempty (FiniteCondensationQuot (A ⊕ₗ B) ≃o
      (FiniteCondensationQuot A ⊕ₗ FiniteCondensationQuot B)) := by
  refine finiteCondensationQuot_sumLex_orderIso_of_disjoint_cross (fun a _ hrel ↦ ?_)
  have hfin : (Set.Ici a).Finite := (finiteCondensationSetoid_sumLex_inl_inr.mp hrel).1
  have hne : hfin.toFinset.Nonempty := ⟨a, hfin.mem_toFinset.mpr le_rfl⟩
  refine hnot ⟨hfin.toFinset.max' hne, fun x ↦ ?_⟩
  rcases le_or_gt x a with hxa | hax
  · exact hxa.trans (Finset.le_max' _ _ (hfin.mem_toFinset.mpr le_rfl))
  · exact Finset.le_max' _ _ (hfin.mem_toFinset.mpr hax.le)

/-- If `B` has no least element, then finite condensation distributes over `A ⊕ₗ B`. -/
theorem finiteCondensationQuot_sumLex_orderIso_of_not_isBot {A B : Type*} [LinearOrder A]
    [LinearOrder B] (hnot : ¬ ∃ b : B, IsBot b) :
    Nonempty (FiniteCondensationQuot (A ⊕ₗ B) ≃o
      (FiniteCondensationQuot A ⊕ₗ FiniteCondensationQuot B)) := by
  refine finiteCondensationQuot_sumLex_orderIso_of_disjoint_cross (fun _ b hrel ↦ ?_)
  have hfin : (Set.Iic b).Finite := (finiteCondensationSetoid_sumLex_inl_inr.mp hrel).2
  have hne : hfin.toFinset.Nonempty := ⟨b, hfin.mem_toFinset.mpr le_rfl⟩
  refine hnot ⟨hfin.toFinset.min' hne, fun y ↦ ?_⟩
  rcases le_or_gt b y with hby | hyb
  · exact (Finset.min'_le _ _ (hfin.mem_toFinset.mpr le_rfl)).trans hby
  · exact Finset.min'_le _ _ (hfin.mem_toFinset.mpr hyb.le)

/-- If finite condensation fails to distribute over `A ⊕ₗ B`, then `A` has a greatest element
and `B` has a least element. -/
theorem exists_isTop_and_exists_isBot_of_not_orderIso_sumLex {A B : Type*} [LinearOrder A]
    [LinearOrder B]
    (hnot : ¬ Nonempty (FiniteCondensationQuot (A ⊕ₗ B) ≃o
      (FiniteCondensationQuot A ⊕ₗ FiniteCondensationQuot B))) :
    (∃ a : A, IsTop a) ∧ (∃ b : B, IsBot b) :=
  ⟨by by_contra htop; exact hnot (finiteCondensationQuot_sumLex_orderIso_of_not_isTop htop),
   by by_contra hbot; exact hnot (finiteCondensationQuot_sumLex_orderIso_of_not_isBot hbot)⟩

/-- Concrete non-distribution witness: `(ℕᵒᵈ ⊕ₗ ℕ) / ~_F ≅ 1` whereas
`(ℕᵒᵈ / ~_F) ⊕ₗ (ℕ / ~_F) ≅ 2`. -/
theorem not_nonempty_orderIso_finiteCondensationQuot_natDual_sumLex_nat :
    ¬ Nonempty (FiniteCondensationQuot (ℕᵒᵈ ⊕ₗ ℕ) ≃o
      (FiniteCondensationQuot ℕᵒᵈ ⊕ₗ FiniteCondensationQuot ℕ)) := by
  have hIci : ∀ a : ℕᵒᵈ, (Set.Ici a).Finite := fun a ↦
    ((Set.finite_Icc 0 a.ofDual).preimage OrderDual.ofDual.injective.injOn).subset
      fun _ hk ↦ ⟨Nat.zero_le _, hk⟩
  have hIic : ∀ b : ℕ, (Set.Iic b).Finite := fun b ↦
    (Set.finite_Icc 0 b).subset fun _ hk ↦ ⟨Nat.zero_le _, hk⟩
  have htoZero : ∀ x : ℕᵒᵈ ⊕ₗ ℕ,
      (finiteCondensationSetoid (ℕᵒᵈ ⊕ₗ ℕ)).r x (toLex (Sum.inr (0 : ℕ))) := fun x ↦ by
    rcases hx : ofLex x with a | b <;> rw [← toLex_ofLex x, hx]
    · exact finiteCondensationSetoid_sumLex_inl_inr.mpr ⟨hIci a, hIic 0⟩
    · exact (finiteCondensationSetoid (ℕᵒᵈ ⊕ₗ ℕ)).trans
        ((finiteCondensationSetoid (ℕᵒᵈ ⊕ₗ ℕ)).symm
          (finiteCondensationSetoid_sumLex_inl_inr.mpr ⟨hIci (OrderDual.toDual 0), hIic b⟩))
        (finiteCondensationSetoid_sumLex_inl_inr.mpr ⟨hIci (OrderDual.toDual 0), hIic 0⟩)
  have hsub : Subsingleton (FiniteCondensationQuot (ℕᵒᵈ ⊕ₗ ℕ)) := ⟨fun p q ↦ by
    induction p using CondensationQuot.ind with | h x =>
    induction q using CondensationQuot.ind with | h y =>
    exact CondensationQuot.sound ((finiteCondensationSetoid (ℕᵒᵈ ⊕ₗ ℕ)).trans (htoZero x)
      ((finiteCondensationSetoid (ℕᵒᵈ ⊕ₗ ℕ)).symm (htoZero y)))⟩
  rintro ⟨e⟩
  let x₁ : FiniteCondensationQuot ℕᵒᵈ ⊕ₗ FiniteCondensationQuot ℕ :=
    toLex (Sum.inl (finiteCondensationMap ℕᵒᵈ (OrderDual.toDual 0)))
  let x₂ : FiniteCondensationQuot ℕᵒᵈ ⊕ₗ FiniteCondensationQuot ℕ :=
    toLex (Sum.inr (finiteCondensationMap ℕ 0))
  exact Sum.inl_ne_inr (congrArg ofLex (e.symm.injective (Subsingleton.elim (e.symm x₁)
    (e.symm x₂))))

end SumDistribution

end Papers.arxiv_2505_01936

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: László Lovász, "Choquet extension of
   non-monotone submodular setfunctions", arXiv:2504.18873, https://arxiv.org/abs/2504.18873.
   Original paper copyright (c) 2025 László Lovász, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Constructions.BinaryExpansion
public import PaperLib.SetTheory.Descriptive.VitaliSet
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Papers.arxiv_2504_18873.BoundedVariation

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Counterexamples for Lopsided Fubini Failure and Bounded-Variation Hypotheses

This module formalizes two families of counterexamples for the Choquet extension theory of
Lovász's preprint (`arXiv:2504.18873`, submitted 2025-04-26):

1. **Failure of Lopsided Fubini without continuity** (Example 4.2, `EXA:NOT-FUBINI0`, `main.tex`
   lines 858–885): On `(I, λ) = ((0, 1), Lebesgue)` and `J = {(i, j) ∈ ℕ × ℕ | i < j}` equipped
   with the power set `2^J`, the binary-digit indicator `F(x, (i, j)) = 1` iff `x_i = 1` and
   `x_j = 0` is jointly measurable and satisfies `g(i, j) = ∫ F(x, (i, j)) dλ(x) = 1 / 4`
   everywhere. Every finite union of the slices `A_x = {(i, j) | F(x, (i, j)) = 1}` omits some
   pair `(i, j)` by the pigeonhole principle, even though `⋃ x, A_x = J`. Extending the resulting
   proper ideal to a maximal ideal produces a nonprincipal `{0, 1}`-valued modular charge `α` on
   `(J, 2^J)` that vanishes on every slice `A_x`, so `∫ wh α (1_{A_x}) dλ(x) = 0 < 1 / 4 = wh α
   (g)`.
2. **Counterexamples to bounded-only linearity of the Choquet extension** (supporting the note on
   Lemma 2.4, `LEM:HAT-LIN`, documented in `README.md#formalization-notes`):
   - On `(ℕ, 2^ℕ)`, the parity indicator `evenCountParity` of finite sets with odd cardinality is
     normalized (`φ ∅ = 0`) and bounded (`|φ S| ≤ 1`), yet fails to have bounded variation.
   - On `(ℝ, Borel)`, the indicator `vitaliIntervalSetFn` of upper closed rays `[t, ∞)` with `t` in
     a bounded Vitali set `Descriptive.vitaliSetIco ⊆ [0, 1)` is normalized and bounded, yet for
     the bounded Borel map `vitaliTestFun x = max (-1) (min x 1)`, the superlevel integrand
     `t ↦ φ({x | t ≤ vitaliTestFun x})` equals `vitaliSetIco.indicator 1` and is not Lebesgue
     interval integrable on `[-1, 1]`.

## Main declarations

- `Papers.arxiv_2504_18873.isSetAlgebra_univ`: the full power set `Set.univ : Set (Set α)` as
  a set-algebra.
- `Papers.arxiv_2504_18873.UnitOpenIvl`, `Papers.arxiv_2504_18873.unitIvlMeasure`,
  `Papers.arxiv_2504_18873.OrderedNatPair`, `Papers.arxiv_2504_18873.lopsidedCounterFn`,
  `Papers.arxiv_2504_18873.lopsidedSlice`: probability space on `(0, 1)`, index set `{i < j}`,
  and binary-digit kernel.
- `Papers.arxiv_2504_18873.lopsidedNonprincipalUltrafilter`,
  `Papers.arxiv_2504_18873.lopsidedMaximalIdeal`,
  `Papers.arxiv_2504_18873.nonprincipalCharge`, `Papers.arxiv_2504_18873.lopsidedAvg`,
  `Papers.arxiv_2504_18873.lopsidedAvgBd`,
  `Papers.arxiv_2504_18873.not_lopsided_fubini_without_continuity`: maximal ideal, nonprincipal
  charge, average function `1 / 4`, and failure of the lopsided Fubini inequality.
- `Papers.arxiv_2504_18873.evenCountParity`,
  `Papers.arxiv_2504_18873.not_hasBoundedVariationOn_evenCountParity`: bounded normalized
  setfunction on `(ℕ, 2^ℕ)` lacking bounded variation.
- `Papers.arxiv_2504_18873.vitaliIntervalSetFn`, `Papers.arxiv_2504_18873.vitaliTestFun`,
  `Papers.arxiv_2504_18873.vitaliTestBd`,
  `Papers.arxiv_2504_18873.not_intervalIntegrable_vitaliIntervalSetFn`: bounded normalized
  Borel setfunction with non-integrable Choquet superlevel integrand.

## Source correspondence

Corresponds to `arXiv:2504.18873` (submitted 2025-04-26), `main.tex`:
- Example 4.2 (`EXA:NOT-FUBINI0`, `main.tex` lines 858–885): `UnitOpenIvl`, `unitIvlMeasure`,
  `instIsProbabilityMeasureUnitIvlMeasure`, `OrderedNatPair`, `lopsidedCounterFn`,
  `lopsidedSlice`, `measurable_lopsidedCounterFn`, `abs_lopsidedCounterFn_le_one`,
  `iUnion_lopsidedSlice_eq_univ`, `iUnion_finset_lopsidedSlice_ne_univ`,
  `lopsidedNonprincipalUltrafilter`, `lopsidedMaximalIdeal`, `empty_mem_lopsidedMaximalIdeal`,
  `univ_notMem_lopsidedMaximalIdeal`, `union_mem_lopsidedMaximalIdeal`,
  `mem_or_compl_mem_lopsidedMaximalIdeal`, `sUnion_lopsidedMaximalIdeal`,
  `lopsidedSlice_mem_lopsidedMaximalIdeal`, `nonprincipalCharge`, `nonprincipalCharge_empty`,
  `nonprincipalCharge_univ`, `nonprincipalCharge_nonneg`, `nonprincipalCharge_modular`,
  `isSubmodularOn_nonprincipalCharge`, `hasBoundedVariationOn_nonprincipalCharge`,
  `nonprincipalCharge_lopsidedSlice`, `lopsidedAvg`, `lopsidedAvg_eq_quarter`, `lopsidedAvgBd`,
  `not_lopsided_fubini_without_continuity`.
- Lemma 2.4 (`LEM:HAT-LIN`) counterexamples (`README.md#formalization-notes`): `evenCountParity`,
  `evenCountParity_empty`, `abs_evenCountParity_le_one`,
  `not_hasBoundedVariationOn_evenCountParity`, `vitaliIntervalSetFn`, `vitaliTestFun`,
  `vitaliIntervalSetFn_empty`, `abs_vitaliIntervalSetFn_le_one`, `measurable_vitaliTestFun`,
  `abs_vitaliTestFun_le_one`, `vitaliTestBd`, `not_intervalIntegrable_vitaliIntervalSetFn`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Interval

namespace Papers.arxiv_2504_18873

/-- The full power set `Set.univ : Set (Set α)` is a set-algebra on `α`. -/
theorem isSetAlgebra_univ {α : Type*} : IsSetAlgebra (Set.univ : Set (Set α)) where
  empty_mem := Set.mem_univ _
  compl_mem _ _ := Set.mem_univ _
  union_mem _ _ _ _ := Set.mem_univ _

section LopsidedFubiniCounterexample

/-- The open unit interval `(0, 1)` as a subtype of `ℝ`. -/
abbrev UnitOpenIvl : Type := Set.Ioo (0 : ℝ) 1

/-- Uniform Lebesgue probability measure on the open unit interval `(0, 1)`. -/
noncomputable def unitIvlMeasure : Measure UnitOpenIvl :=
  Measure.comap Subtype.val (volume.restrict (Set.Ioo (0 : ℝ) 1))

/-- Definitional formula for `unitIvlMeasure`. -/
theorem unitIvlMeasure_def :
    unitIvlMeasure = Measure.comap Subtype.val (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  rfl

/-- `unitIvlMeasure` is a probability measure on `(0, 1)`. -/
instance instIsProbabilityMeasureUnitIvlMeasure : IsProbabilityMeasure unitIvlMeasure where
  measure_univ := by
    rw [unitIvlMeasure_def, comap_subtype_coe_apply measurableSet_Ioo]
    have hsub : Subtype.val '' (Set.univ : Set UnitOpenIvl) = Set.Ioo (0 : ℝ) 1 := by
      ext x
      simp
    rw [hsub, Measure.restrict_apply measurableSet_Ioo, Set.inter_self, Real.volume_Ioo]
    norm_num

private theorem map_val_unitIvlMeasure :
    unitIvlMeasure.map Subtype.val = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
  rw [unitIvlMeasure_def, map_comap_subtype_coe measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, Set.inter_self]

/-- Ordered pairs `(i, j)` of natural numbers with `i < j`. -/
abbrev OrderedNatPair : Type := {p : ℕ × ℕ // p.1 < p.2}

/-- Jointly measurable binary-digit indicator `F(x, (i, j)) = 1` iff the `i`-th bit of `x` is
`true` and the `j`-th bit of `x` is `false`. -/
noncomputable def lopsidedCounterFn (x : UnitOpenIvl) (p : OrderedNatPair) : ℝ :=
  if MeasureTheory.realToCantor x.1 p.1.1 = true ∧
      MeasureTheory.realToCantor x.1 p.1.2 = false
  then 1 else 0

/-- Definitional formula for `lopsidedCounterFn`. -/
theorem lopsidedCounterFn_def (x : UnitOpenIvl) (p : OrderedNatPair) :
    lopsidedCounterFn x p =
      if MeasureTheory.realToCantor x.1 p.1.1 = true ∧
          MeasureTheory.realToCantor x.1 p.1.2 = false
      then 1 else 0 :=
  rfl

/-- The slice `A_x = {p : OrderedNatPair | lopsidedCounterFn x p = 1}` for `x ∈ (0, 1)`. -/
noncomputable def lopsidedSlice (x : UnitOpenIvl) : Set OrderedNatPair :=
  {p | lopsidedCounterFn x p = 1}

/-- Definitional formula for `lopsidedSlice`. -/
theorem lopsidedSlice_def (x : UnitOpenIvl) :
    lopsidedSlice x = {p | lopsidedCounterFn x p = 1} :=
  rfl

/-- Membership characterization for `lopsidedSlice`. -/
@[simp, grind =]
theorem mem_lopsidedSlice_iff (x : UnitOpenIvl) (p : OrderedNatPair) :
    p ∈ lopsidedSlice x ↔
      MeasureTheory.realToCantor x.1 p.1.1 = true ∧
        MeasureTheory.realToCantor x.1 p.1.2 = false := by
  dsimp [lopsidedSlice, lopsidedCounterFn]
  split_ifs with h <;> simp [h]

/-- `Function.uncurry lopsidedCounterFn` is jointly measurable on `(0, 1) × OrderedNatPair`. -/
theorem measurable_lopsidedCounterFn : Measurable (Function.uncurry lopsidedCounterFn) := by
  refine measurable_from_prod_countable_left fun p ↦ ?_
  let S : Set UnitOpenIvl :=
    {x | MeasureTheory.realToCantor x.1 p.1.1 = true ∧
      MeasureTheory.realToCantor x.1 p.1.2 = false}
  have hS : MeasurableSet S := by
    have hm1 : Measurable fun x : UnitOpenIvl ↦ MeasureTheory.realToCantor x.1 p.1.1 :=
      (measurable_pi_apply p.1.1).comp
        (MeasureTheory.measurable_realToCantor.comp measurable_subtype_coe)
    have hm2 : Measurable fun x : UnitOpenIvl ↦ MeasureTheory.realToCantor x.1 p.1.2 :=
      (measurable_pi_apply p.1.2).comp
        (MeasureTheory.measurable_realToCantor.comp measurable_subtype_coe)
    exact (hm1 (MeasurableSet.singleton true)).inter (hm2 (MeasurableSet.singleton false))
  change Measurable fun x : UnitOpenIvl ↦ lopsidedCounterFn x p
  have hfun : (fun x : UnitOpenIvl ↦ lopsidedCounterFn x p) =
      fun x ↦ if x ∈ S then (1 : ℝ) else 0 := by
    ext x
    dsimp [lopsidedCounterFn]
    by_cases hx : x ∈ S
    · have hx' : MeasureTheory.realToCantor x.1 p.1.1 = true ∧
          MeasureTheory.realToCantor x.1 p.1.2 = false := hx
      simp [hx, hx']
    · have hx' : ¬ (MeasureTheory.realToCantor x.1 p.1.1 = true ∧
          MeasureTheory.realToCantor x.1 p.1.2 = false) := hx
      simp [hx, hx']
  rw [hfun]
  exact measurable_const.ite hS measurable_const

/-- `lopsidedCounterFn` takes values bounded in absolute value by `1`. -/
theorem abs_lopsidedCounterFn_le_one (x : UnitOpenIvl) (p : OrderedNatPair) :
    |lopsidedCounterFn x p| ≤ 1 := by
  dsimp [lopsidedCounterFn]
  split_ifs <;> norm_num

private lemma realToCantor_inv_two_pow_self (i : ℕ) :
    MeasureTheory.realToCantor ((2 : ℝ)⁻¹ ^ (i + 1)) i = true := by
  have hx0 : 0 ≤ (2 : ℝ)⁻¹ ^ (i + 1) := by positivity
  have hx1 : (2 : ℝ)⁻¹ ^ (i + 1) < 1 := by
    calc (2 : ℝ)⁻¹ ^ (i + 1) ≤ (2 : ℝ)⁻¹ ^ 1 :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_pos i)
      _ < 1 := by norm_num
  rw [MeasureTheory.realToCantor_of_mem_Ico hx0 hx1 i]
  have hmul : (2 : ℝ) ^ (i + 1) * (2 : ℝ)⁻¹ ^ (i + 1) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
  rw [hmul]
  simp

private lemma realToCantor_inv_two_pow_of_lt {i j : ℕ} (hij : i < j) :
    MeasureTheory.realToCantor ((2 : ℝ)⁻¹ ^ (i + 1)) j = false := by
  have hx0 : 0 ≤ (2 : ℝ)⁻¹ ^ (i + 1) := by positivity
  have hx1 : (2 : ℝ)⁻¹ ^ (i + 1) < 1 := by
    calc (2 : ℝ)⁻¹ ^ (i + 1) ≤ (2 : ℝ)⁻¹ ^ 1 :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_pos i)
      _ < 1 := by norm_num
  rw [MeasureTheory.realToCantor_of_mem_Ico hx0 hx1 j]
  let k : ℕ := j - i - 1
  have hj : j + 1 = (i + 1) + (k + 1) := by omega
  have hmul : (2 : ℝ) ^ (j + 1) * (2 : ℝ)⁻¹ ^ (i + 1) = ((2 ^ (k + 1) : ℕ) : ℝ) := by
    rw [hj, pow_add, mul_right_comm, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, one_mul]
    push_cast
    rfl
  rw [hmul, Nat.floor_natCast, pow_succ']
  simp

/-- The slices `lopsidedSlice x` cover all of `OrderedNatPair`. -/
theorem iUnion_lopsidedSlice_eq_univ :
    (⋃ x : UnitOpenIvl, lopsidedSlice x) = Set.univ := by
  refine Set.eq_univ_iff_forall.2 fun p ↦ Set.mem_iUnion.2 ?_
  have hx0 : 0 < (2 : ℝ)⁻¹ ^ (p.1.1 + 1) := by positivity
  have hx1 : (2 : ℝ)⁻¹ ^ (p.1.1 + 1) < 1 := by
    calc (2 : ℝ)⁻¹ ^ (p.1.1 + 1) ≤ (2 : ℝ)⁻¹ ^ 1 :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_pos _)
      _ < 1 := by norm_num
  refine ⟨⟨(2 : ℝ)⁻¹ ^ (p.1.1 + 1), hx0, hx1⟩, ?_⟩
  rw [mem_lopsidedSlice_iff]
  exact ⟨realToCantor_inv_two_pow_self p.1.1, realToCantor_inv_two_pow_of_lt p.2⟩

/-- Every finite union of slices `lopsidedSlice x` is a proper subset of `OrderedNatPair`. -/
theorem iUnion_finset_lopsidedSlice_ne_univ (S : Finset UnitOpenIvl) :
    (⋃ x ∈ S, lopsidedSlice x) ≠ Set.univ := by
  let f : Fin (2 ^ S.card + 1) → (S → Bool) :=
    fun k x ↦ MeasureTheory.realToCantor x.1.1 k.1
  have hcard : Fintype.card (S → Bool) < Fintype.card (Fin (2 ^ S.card + 1)) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Fintype.card_fin]
    omega
  obtain ⟨k₁, k₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hval_ne : k₁.1 ≠ k₂.1 := Fin.val_ne_of_ne hne
  have hex : ∃ p : OrderedNatPair, ∀ x ∈ S,
      MeasureTheory.realToCantor x.1 p.1.1 = MeasureTheory.realToCantor x.1 p.1.2 := by
    rcases lt_or_gt_of_ne hval_ne with hlt | hlt
    · refine ⟨⟨(k₁.1, k₂.1), hlt⟩, fun x hx ↦ ?_⟩
      exact congr_fun heq ⟨x, hx⟩
    · refine ⟨⟨(k₂.1, k₁.1), hlt⟩, fun x hx ↦ ?_⟩
      exact (congr_fun heq ⟨x, hx⟩).symm
  obtain ⟨p, hp⟩ := hex
  intro huniv
  have hmem : p ∈ ⋃ x ∈ S, lopsidedSlice x := huniv.symm ▸ Set.mem_univ p
  simp only [Set.mem_iUnion, exists_prop] at hmem
  obtain ⟨x, hxS, hxp⟩ := hmem
  rw [mem_lopsidedSlice_iff] at hxp
  have hbit := hp x hxS
  rw [hxp.1, hxp.2] at hbit
  exact Bool.false_ne_true hbit.symm

/-- Filter generated by complements of finite unions of slices `lopsidedSlice x`. -/
noncomputable def lopsidedCoIdealFilter : Filter OrderedNatPair :=
  Filter.generate
    {A : Set OrderedNatPair | ∃ S : Finset UnitOpenIvl, A = (⋃ x ∈ S, lopsidedSlice x)ᶜ}

/-- `lopsidedCoIdealFilter` is a proper (non-bot) filter on `OrderedNatPair`. -/
theorem neBot_lopsidedCoIdealFilter : Filter.NeBot lopsidedCoIdealFilter := by
  classical
  rw [lopsidedCoIdealFilter, Filter.generate_neBot_iff]
  intro t ht_sub ht_fin
  choose S_fn hS_fn using fun A (hA : A ∈ t) ↦ ht_sub hA
  let T : Finset (Set OrderedNatPair) := ht_fin.toFinset
  let S : Finset UnitOpenIvl :=
    T.attach.biUnion fun A ↦ S_fn A.1 (ht_fin.mem_toFinset.1 A.2)
  have hne : (⋃ x ∈ S, lopsidedSlice x) ≠ Set.univ := iUnion_finset_lopsidedSlice_ne_univ S
  have hnonempty : (⋃ x ∈ S, lopsidedSlice x)ᶜ.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hemp
    exact hne hemp
  obtain ⟨p, hp⟩ := hnonempty
  refine ⟨p, ?_⟩
  intro A hAt
  have hA_eq := hS_fn A hAt
  rw [hA_eq, Set.mem_compl_iff]
  intro hpA
  apply hp
  simp only [Set.mem_iUnion, exists_prop] at hpA ⊢
  obtain ⟨x, hxS, hxp⟩ := hpA
  refine ⟨x, ?_, hxp⟩
  exact Finset.mem_biUnion.2
    ⟨⟨A, ht_fin.mem_toFinset.2 hAt⟩, Finset.mem_attach T _, hxS⟩

/-- Nonprincipal ultrafilter on `OrderedNatPair` containing the complement of every finite union of
slices `lopsidedSlice x`. -/
noncomputable def lopsidedNonprincipalUltrafilter : Ultrafilter OrderedNatPair :=
  let _ : Filter.NeBot lopsidedCoIdealFilter := neBot_lopsidedCoIdealFilter
  Ultrafilter.of lopsidedCoIdealFilter

/-- Maximal ideal dual to `lopsidedNonprincipalUltrafilter` on `OrderedNatPair`. -/
noncomputable def lopsidedMaximalIdeal : Set (Set OrderedNatPair) :=
  {X | Xᶜ ∈ (lopsidedNonprincipalUltrafilter : Filter OrderedNatPair)}

/-- Definitional formula for `lopsidedMaximalIdeal`. -/
theorem lopsidedMaximalIdeal_def :
    lopsidedMaximalIdeal =
      {X | Xᶜ ∈ (lopsidedNonprincipalUltrafilter : Filter OrderedNatPair)} :=
  rfl

/-- The empty set belongs to `lopsidedMaximalIdeal`. -/
theorem empty_mem_lopsidedMaximalIdeal : ∅ ∈ lopsidedMaximalIdeal := by
  change (∅ : Set OrderedNatPair)ᶜ ∈ (lopsidedNonprincipalUltrafilter : Filter OrderedNatPair)
  rw [Set.compl_empty]
  exact Filter.univ_mem

/-- `Set.univ` does not belong to `lopsidedMaximalIdeal`. -/
theorem univ_notMem_lopsidedMaximalIdeal : Set.univ ∉ lopsidedMaximalIdeal := by
  simp [lopsidedMaximalIdeal]

/-- `lopsidedMaximalIdeal` is closed under binary union. -/
theorem union_mem_lopsidedMaximalIdeal {X Y : Set OrderedNatPair}
    (hX : X ∈ lopsidedMaximalIdeal) (hY : Y ∈ lopsidedMaximalIdeal) :
    X ∪ Y ∈ lopsidedMaximalIdeal := by
  change (X ∪ Y)ᶜ ∈ (lopsidedNonprincipalUltrafilter : Filter OrderedNatPair)
  rw [Set.compl_union]
  exact Filter.inter_mem hX hY

/-- `lopsidedMaximalIdeal` is closed downward under subsets. -/
theorem subset_mem_lopsidedMaximalIdeal {X Y : Set OrderedNatPair} (hXY : X ⊆ Y)
    (hY : Y ∈ lopsidedMaximalIdeal) : X ∈ lopsidedMaximalIdeal :=
  Filter.mem_of_superset hY (Set.compl_subset_compl.2 hXY)

/-- Every subset of `OrderedNatPair` or its complement belongs to `lopsidedMaximalIdeal`. -/
theorem mem_or_compl_mem_lopsidedMaximalIdeal (X : Set OrderedNatPair) :
    X ∈ lopsidedMaximalIdeal ∨ Xᶜ ∈ lopsidedMaximalIdeal := by
  rcases lopsidedNonprincipalUltrafilter.mem_or_compl_mem Xᶜ with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- Every slice `lopsidedSlice x` belongs to `lopsidedMaximalIdeal`. -/
theorem lopsidedSlice_mem_lopsidedMaximalIdeal (x : UnitOpenIvl) :
    lopsidedSlice x ∈ lopsidedMaximalIdeal := by
  let _ : Filter.NeBot lopsidedCoIdealFilter := neBot_lopsidedCoIdealFilter
  change (lopsidedSlice x)ᶜ ∈ (lopsidedNonprincipalUltrafilter : Filter OrderedNatPair)
  refine Ultrafilter.of_le lopsidedCoIdealFilter ?_
  refine Filter.GenerateSets.basic ⟨{x}, ?_⟩
  simp

/-- `lopsidedMaximalIdeal` covers `OrderedNatPair` (witnessing nonprincipality). -/
theorem sUnion_lopsidedMaximalIdeal : ⋃₀ lopsidedMaximalIdeal = Set.univ := by
  refine Set.eq_univ_iff_forall.2 fun p ↦ ?_
  have hp : p ∈ ⋃ x : UnitOpenIvl, lopsidedSlice x :=
    iUnion_lopsidedSlice_eq_univ.symm ▸ Set.mem_univ p
  obtain ⟨x, hx⟩ := Set.mem_iUnion.1 hp
  exact Set.mem_sUnion.2 ⟨lopsidedSlice x, lopsidedSlice_mem_lopsidedMaximalIdeal x, hx⟩

/-- Nonprincipal `{0, 1}`-valued modular charge on `OrderedNatPair` given by `0` on
`lopsidedMaximalIdeal` and `1` on its complement. -/
noncomputable def nonprincipalCharge (X : Set OrderedNatPair) : ℝ := by
  classical
  exact if X ∈ lopsidedMaximalIdeal then 0 else 1

/-- Definitional formula for `nonprincipalCharge`. -/
theorem nonprincipalCharge_def (X : Set OrderedNatPair) :
    nonprincipalCharge X = by
      classical
      exact if X ∈ lopsidedMaximalIdeal then 0 else 1 :=
  rfl

/-- `nonprincipalCharge` vanishes on `∅`. -/
@[simp]
theorem nonprincipalCharge_empty : nonprincipalCharge ∅ = 0 := by
  classical
  simp [nonprincipalCharge, empty_mem_lopsidedMaximalIdeal]

/-- `nonprincipalCharge` equals `1` on `Set.univ`. -/
@[simp]
theorem nonprincipalCharge_univ : nonprincipalCharge Set.univ = 1 := by
  classical
  simp [nonprincipalCharge, univ_notMem_lopsidedMaximalIdeal]

/-- `nonprincipalCharge` is nonnegative everywhere. -/
theorem nonprincipalCharge_nonneg (X : Set OrderedNatPair) : 0 ≤ nonprincipalCharge X := by
  classical
  dsimp [nonprincipalCharge]
  split_ifs <;> norm_num

/-- `nonprincipalCharge` is finitely additive on disjoint subsets of `OrderedNatPair`. -/
theorem nonprincipalCharge_modular {X Y : Set OrderedNatPair} (hdisj : Disjoint X Y) :
    nonprincipalCharge (X ∪ Y) = nonprincipalCharge X + nonprincipalCharge Y := by
  classical
  by_cases hX : X ∈ lopsidedMaximalIdeal <;> by_cases hY : Y ∈ lopsidedMaximalIdeal
  · have hXY : X ∪ Y ∈ lopsidedMaximalIdeal := union_mem_lopsidedMaximalIdeal hX hY
    simp [nonprincipalCharge, hX, hY, hXY]
  · have hXY : X ∪ Y ∉ lopsidedMaximalIdeal := fun h ↦
      hY (subset_mem_lopsidedMaximalIdeal Set.subset_union_right h)
    simp [nonprincipalCharge, hX, hY, hXY]
  · have hXY : X ∪ Y ∉ lopsidedMaximalIdeal := fun h ↦
      hX (subset_mem_lopsidedMaximalIdeal Set.subset_union_left h)
    simp [nonprincipalCharge, hX, hY, hXY]
  · exfalso
    have hXc : Xᶜ ∈ lopsidedMaximalIdeal :=
      (mem_or_compl_mem_lopsidedMaximalIdeal X).resolve_left hX
    have hYc : Yᶜ ∈ lopsidedMaximalIdeal :=
      (mem_or_compl_mem_lopsidedMaximalIdeal Y).resolve_left hY
    have huniv : Xᶜ ∪ Yᶜ = Set.univ := by
      rw [← Set.compl_inter, hdisj.inter_eq, Set.compl_empty]
    exact univ_notMem_lopsidedMaximalIdeal (huniv ▸ union_mem_lopsidedMaximalIdeal hXc hYc)

/-- `nonprincipalCharge` satisfies the modular identity `α(X ∪ Y) + α(X ∩ Y) = α(X) + α(Y)`. -/
theorem nonprincipalCharge_union_add_inter (X Y : Set OrderedNatPair) :
    nonprincipalCharge (X ∪ Y) + nonprincipalCharge (X ∩ Y) =
      nonprincipalCharge X + nonprincipalCharge Y := by
  have h1 : X ∪ Y = X ∪ (Y \ X) := by ext a; simp
  have h2 : Y = (X ∩ Y) ∪ (Y \ X) := by ext a; simp; tauto
  have hd1 : Disjoint X (Y \ X) := disjoint_sdiff_self_right
  have hd2 : Disjoint (X ∩ Y) (Y \ X) := hd1.mono_left Set.inter_subset_left
  have hm1 := nonprincipalCharge_modular hd1
  have hm2 := nonprincipalCharge_modular hd2
  rw [← h1] at hm1
  rw [← h2] at hm2
  linarith

/-- `nonprincipalCharge` is submodular on `Set.univ`. -/
theorem isSubmodularOn_nonprincipalCharge : IsSubmodularOn Set.univ nonprincipalCharge :=
  fun X Y _ _ ↦ (nonprincipalCharge_union_add_inter X Y).le

/-- `nonprincipalCharge` has bounded variation on `Set.univ`. -/
theorem hasBoundedVariationOn_nonprincipalCharge :
    HasBoundedVariationOn Set.univ nonprincipalCharge :=
  HasBoundedVariationOn.of_nonneg_modular isSetAlgebra_univ
    (fun _ _ ↦ nonprincipalCharge_nonneg _)
    (fun _ _ _ _ hdisj ↦ nonprincipalCharge_modular hdisj)

/-- `nonprincipalCharge` vanishes on every slice `lopsidedSlice x`. -/
@[simp]
theorem nonprincipalCharge_lopsidedSlice (x : UnitOpenIvl) :
    nonprincipalCharge (lopsidedSlice x) = 0 := by
  classical
  simp [nonprincipalCharge, lopsidedSlice_mem_lopsidedMaximalIdeal]

/-- Average function `g(p) = ∫ x, lopsidedCounterFn x p ∂unitIvlMeasure`. -/
noncomputable def lopsidedAvg (p : OrderedNatPair) : ℝ :=
  ∫ x : UnitOpenIvl, lopsidedCounterFn x p ∂unitIvlMeasure

/-- Definitional formula for `lopsidedAvg`. -/
theorem lopsidedAvg_def (p : OrderedNatPair) :
    lopsidedAvg p = ∫ x : UnitOpenIvl, lopsidedCounterFn x p ∂unitIvlMeasure :=
  rfl

/-- Every pair `p = (i, j)` with `i < j` has average `lopsidedAvg p = 1 / 4`. -/
theorem lopsidedAvg_eq_quarter (p : OrderedNatPair) : lopsidedAvg p = 1 / 4 := by
  let E : Set (ℕ → Bool) :=
    Set.pi ({p.1.1, p.1.2} : Finset ℕ) (fun k ↦ if k = p.1.1 then ({true} : Set Bool) else {false})
  have hE_meas : MeasurableSet E :=
    MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ by
      split_ifs <;> exact MeasurableSet.singleton _
  let h : (ℕ → Bool) → ℝ := E.indicator 1
  have hh_meas : Measurable h := measurable_const.indicator hE_meas
  have hEq : ∀ x : UnitOpenIvl, lopsidedCounterFn x p = h (MeasureTheory.realToCantor x.1) := by
    intro x
    have hxE : MeasureTheory.realToCantor x.1 ∈ E ↔
        MeasureTheory.realToCantor x.1 p.1.1 = true ∧
          MeasureTheory.realToCantor x.1 p.1.2 = false := by
      simp only [E, Set.mem_pi, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        refine ⟨?_, ?_⟩
        · simpa using hx p.1.1 (Or.inl rfl)
        · have hne : p.1.2 ≠ p.1.1 := (Nat.ne_of_lt p.2).symm
          simpa [hne] using hx p.1.2 (Or.inr rfl)
      · rintro ⟨h1, h2⟩ k (rfl | rfl)
        · simpa using h1
        · have hne : p.1.2 ≠ p.1.1 := (Nat.ne_of_lt p.2).symm
          simpa [hne] using h2
    dsimp [lopsidedCounterFn, h]
    by_cases hcond : MeasureTheory.realToCantor x.1 p.1.1 = true ∧
        MeasureTheory.realToCantor x.1 p.1.2 = false
    · simp [hcond, Set.indicator_of_mem (hxE.2 hcond)]
    · simp [hcond, Set.indicator_of_notMem (fun hm ↦ hcond (hxE.1 hm))]
  rw [lopsidedAvg_def]
  simp_rw [hEq]
  have hcomp_meas : AEStronglyMeasurable (fun r : ℝ ↦ h (MeasureTheory.realToCantor r))
      (unitIvlMeasure.map Subtype.val) :=
    (hh_meas.comp MeasureTheory.measurable_realToCantor).aestronglyMeasurable
  rw [← integral_map measurable_subtype_coe.aemeasurable hcomp_meas, map_val_unitIvlMeasure,
    MeasureTheory.restrict_Ioo_eq_restrict_Icc,
    ← integral_map MeasureTheory.measurable_realToCantor.aemeasurable
      hh_meas.aestronglyMeasurable,
    MeasureTheory.map_realToCantor_volume_restrict_Icc]
  dsimp only [h]
  rw [integral_indicator_one hE_meas, Measure.real, MeasureTheory.cantorUniformMeasure_def]
  dsimp only [E]
  rw [Measure.infinitePi_pi _ fun _ _ ↦ by split_ifs <;> exact MeasurableSet.singleton _,
    Finset.prod_pair (Nat.ne_of_lt p.2)]
  simp only [↓reduceIte, (Nat.ne_of_lt p.2).symm,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    MeasureTheory.uniformBoolPMF_apply]
  norm_num

/-- `lopsidedAvg` packaged as an element of `Bd (isSetAlgebra_univ (α := OrderedNatPair))`. -/
noncomputable def lopsidedAvgBd : Bd (isSetAlgebra_univ (α := OrderedNatPair)) :=
  Bd.ofFunction isSetAlgebra_univ lopsidedAvg
    (IsSetAlgebraMeasurable.of_forall_mem fun _ ↦ Set.mem_univ _)
    ⟨1 / 4, fun p ↦ by rw [lopsidedAvg_eq_quarter p]; norm_num⟩

/-- `lopsidedAvgBd` equals the constant function `1 / 4` in `Bd`. -/
theorem lopsidedAvgBd_eq_const :
    lopsidedAvgBd = Bd.const (isSetAlgebra_univ (α := OrderedNatPair)) (1 / 4) := by
  ext p
  simp [lopsidedAvgBd, lopsidedAvg_eq_quarter]

/-- **Failure of lopsided Fubini without uniform continuity**: for `nonprincipalCharge`, every
slice Choquet integral vanishes (`0`), its `unitIvlMeasure`-integral is `0`, while the Choquet
integral of the average function `lopsidedAvgBd` is `1 / 4 > 0`. -/
theorem not_lopsided_fubini_without_continuity :
    let hℬ := isSetAlgebra_univ (α := OrderedNatPair)
    (∀ x : UnitOpenIvl,
      choquetExt hℬ nonprincipalCharge
        (Bd.indicator hℬ (lopsidedSlice x) (Set.mem_univ _)) = 0) ∧
    (∫ x : UnitOpenIvl,
      choquetExt hℬ nonprincipalCharge
        (Bd.indicator hℬ (lopsidedSlice x) (Set.mem_univ _)) ∂unitIvlMeasure = 0) ∧
    choquetExt hℬ nonprincipalCharge lopsidedAvgBd = 1 / 4 ∧
    (∫ x : UnitOpenIvl,
      choquetExt hℬ nonprincipalCharge
        (Bd.indicator hℬ (lopsidedSlice x) (Set.mem_univ _)) ∂unitIvlMeasure) <
      choquetExt hℬ nonprincipalCharge lopsidedAvgBd := by
  intro hℬ
  have hslice : ∀ x : UnitOpenIvl,
      choquetExt hℬ nonprincipalCharge
        (Bd.indicator hℬ (lopsidedSlice x) (Set.mem_univ _)) = 0 := fun x ↦ by
    rw [choquetExt_indicator hℬ hasBoundedVariationOn_nonprincipalCharge
      nonprincipalCharge_empty (Set.mem_univ _), nonprincipalCharge_lopsidedSlice]
  have hint :
      (∫ x : UnitOpenIvl,
        choquetExt hℬ nonprincipalCharge
          (Bd.indicator hℬ (lopsidedSlice x) (Set.mem_univ _)) ∂unitIvlMeasure) = 0 := by
    simp_rw [hslice]
    simp
  have havg : choquetExt hℬ nonprincipalCharge lopsidedAvgBd = 1 / 4 := by
    rw [lopsidedAvgBd_eq_const,
      choquetExt_const hℬ hasBoundedVariationOn_nonprincipalCharge nonprincipalCharge_empty,
      nonprincipalCharge_univ, mul_one]
  refine ⟨hslice, hint, havg, ?_⟩
  rw [hint, havg]
  norm_num

end LopsidedFubiniCounterexample

section BoundedWithoutBVAndVitaliCounterexamples

/-- Indicator of finite subsets of `ℕ` of odd cardinality. -/
noncomputable def evenCountParity (S : Set ℕ) : ℝ := by
  classical
  exact if S.Finite ∧ S.ncard % 2 = 1 then 1 else 0

/-- Definitional formula for `evenCountParity`. -/
theorem evenCountParity_def (S : Set ℕ) :
    evenCountParity S = by
      classical
      exact if S.Finite ∧ S.ncard % 2 = 1 then 1 else 0 :=
  rfl

/-- `evenCountParity` vanishes on `∅`. -/
@[simp]
theorem evenCountParity_empty : evenCountParity ∅ = 0 := by
  classical
  simp [evenCountParity]

/-- `evenCountParity` is bounded in absolute value by `1`. -/
theorem abs_evenCountParity_le_one (S : Set ℕ) : |evenCountParity S| ≤ 1 := by
  classical
  dsimp [evenCountParity]
  split_ifs <;> norm_num

private lemma evenCountParity_range (k : ℕ) :
    evenCountParity (Finset.range k : Set ℕ) = if k % 2 = 1 then 1 else 0 := by
  classical
  dsimp [evenCountParity]
  rw [Set.ncard_coe_finset, Finset.card_range]
  simp

/-- `evenCountParity` fails to have bounded variation on `(ℕ, Set.univ)`. -/
theorem not_hasBoundedVariationOn_evenCountParity :
    ¬ HasBoundedVariationOn Set.univ evenCountParity := by
  rintro ⟨K, hK⟩
  obtain ⟨m, hm⟩ := exists_nat_gt K
  let X : Fin (m + 2) → Set ℕ := fun i ↦
    if i = Fin.last (m + 1) then Set.univ else (Finset.range i.1 : Set ℕ)
  have hX : IsChainOn Set.univ Set.univ X := by
    refine ⟨fun _ ↦ Set.mem_univ _, ?_, ?_, ?_⟩
    · have h0 : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by
        intro h
        have hval := congrArg Fin.val h
        simp only [Fin.val_zero, Fin.val_last] at hval
        omega
      simp [X, h0]
    · simp [X]
    · intro i j hij
      by_cases hj : j = Fin.last (m + 1)
      · subst hj
        simp [X]
      · have hij_val : i.1 ≤ j.1 := hij
        have hj_lt : j.1 < m + 1 := by
          have := Fin.isLt j
          have hne : j.1 ≠ m + 1 := fun h ↦ hj (Fin.ext h)
          omega
        have hi : i ≠ Fin.last (m + 1) := fun h ↦ by
          have hval : i.1 = m + 1 := congrArg Fin.val h
          omega
        simp only [X, hi, ↓reduceIte, hj]
        exact Finset.coe_subset.2 (Finset.range_mono hij_val)
  have hle : chainVariation evenCountParity X ≤ K := hK (m + 1) X hX
  have hstep : ∀ i : Fin m,
      |evenCountParity (X i.castSucc.succ) - evenCountParity (X i.castSucc.castSucc)| = 1 := by
    intro i
    have hcs : i.castSucc.castSucc ≠ Fin.last (m + 1) := by
      intro h
      have hval := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_last] at hval
      omega
    have hs : i.castSucc.succ ≠ Fin.last (m + 1) := by
      intro h
      have hval := congrArg Fin.val h
      simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last] at hval
      omega
    simp only [X, hcs, hs, ↓reduceIte, Fin.val_succ, Fin.val_castSucc,
      evenCountParity_range]
    rcases Nat.mod_two_eq_zero_or_one i.1 with hpar | hpar
    · have hs_par : (i.1 + 1) % 2 = 1 := by omega
      simp [hpar, hs_par]
    · have hs_par : (i.1 + 1) % 2 = 0 := by omega
      simp [hpar, hs_par]
  have hcv_ge : (m : ℝ) ≤ chainVariation evenCountParity X := by
    have hcv_eq : chainVariation evenCountParity X =
        ∑ i : Fin (m + 1), |evenCountParity (X i.succ) - evenCountParity (X i.castSucc)| := rfl
    rw [hcv_eq, Fin.sum_univ_castSucc]
    have hsum : (∑ i : Fin m,
        |evenCountParity (X i.castSucc.succ) - evenCountParity (X i.castSucc.castSucc)|) =
        (m : ℝ) := by
      simp_rw [hstep]
      simp
    linarith [abs_nonneg (evenCountParity (X (Fin.last m).succ) -
      evenCountParity (X (Fin.last m).castSucc))]
  linarith

/-- Consequently, `evenCountParity` cannot be expressed as a difference of two monotone
setfunctions on `(ℕ, Set.univ)`. -/
theorem not_exists_monotone_sub_evenCountParity :
    ¬ ∃ μ ν : Set ℕ → ℝ, IsMonotoneOn Set.univ μ ∧ IsMonotoneOn Set.univ ν ∧
      ∀ S ∈ (Set.univ : Set (Set ℕ)), evenCountParity S = μ S - ν S := by
  rw [← hasBoundedVariationOn_iff_exists_monotone_sub isSetAlgebra_univ evenCountParity]
  exact not_hasBoundedVariationOn_evenCountParity

/-- Normalized bounded Borel setfunction on `ℝ` equal to `1` on closed upper rays `[t, ∞)` with
`t ∈ Descriptive.vitaliSetIco`, and `0` otherwise. -/
noncomputable def vitaliIntervalSetFn (S : Set ℝ) : ℝ := by
  classical
  exact if ∃ t ∈ Descriptive.vitaliSetIco, S = Set.Ici t then 1 else 0

/-- Definitional formula for `vitaliIntervalSetFn`. -/
theorem vitaliIntervalSetFn_def (S : Set ℝ) :
    vitaliIntervalSetFn S = by
      classical
      exact if ∃ t ∈ Descriptive.vitaliSetIco, S = Set.Ici t then 1 else 0 :=
  rfl

/-- Clamped identity test function `x ↦ max (-1) (min x 1)` on `ℝ`. -/
def vitaliTestFun (x : ℝ) : ℝ :=
  Max.max (-1 : ℝ) (Min.min x 1)

/-- Definitional formula for `vitaliTestFun`. -/
theorem vitaliTestFun_def (x : ℝ) :
    vitaliTestFun x = Max.max (-1 : ℝ) (Min.min x 1) :=
  rfl

/-- `vitaliIntervalSetFn` vanishes on `∅`. -/
@[simp]
theorem vitaliIntervalSetFn_empty : vitaliIntervalSetFn ∅ = 0 := by
  classical
  dsimp [vitaliIntervalSetFn]
  split_ifs with h
  · exfalso
    obtain ⟨t, _, ht⟩ := h
    have hmem : t ∈ (∅ : Set ℝ) := ht ▸ (Set.mem_Ici.2 le_rfl)
    exact Set.notMem_empty t hmem
  · rfl

/-- `vitaliIntervalSetFn` is bounded in absolute value by `1`. -/
theorem abs_vitaliIntervalSetFn_le_one (S : Set ℝ) : |vitaliIntervalSetFn S| ≤ 1 := by
  classical
  dsimp [vitaliIntervalSetFn]
  split_ifs <;> norm_num

/-- `vitaliTestFun` is Borel measurable. -/
theorem measurable_vitaliTestFun : Measurable vitaliTestFun :=
  (continuous_const.max (continuous_id.min continuous_const)).measurable

/-- `vitaliTestFun` is bounded in absolute value by `1`. -/
theorem abs_vitaliTestFun_le_one (x : ℝ) : |vitaliTestFun x| ≤ 1 := by
  refine abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

/-- `vitaliTestFun` packaged as an element of `Bd` for the Borel σ-algebra on `ℝ`. -/
noncomputable def vitaliTestBd :
    Bd (MeasureTheory.isSetAlgebra_measurableSet (α := ℝ)) :=
  Bd.ofFunction MeasureTheory.isSetAlgebra_measurableSet vitaliTestFun
    ((isSetAlgebraMeasurable_measurableSet_iff vitaliTestFun).2 measurable_vitaliTestFun)
    ⟨1, abs_vitaliTestFun_le_one⟩

private lemma superlevel_vitaliTestFun_eq_Ici {t : ℝ} (ht0 : -1 < t) (ht1 : t ≤ 1) :
    {x : ℝ | t ≤ vitaliTestFun x} = Set.Ici t := by
  ext x
  simp only [Set.mem_ofPred_eq, vitaliTestFun, Set.mem_Ici, le_max_iff, le_min_iff]
  constructor
  · rintro (h | ⟨hx, _⟩)
    · linarith
    · exact hx
  · intro htx
    exact Or.inr ⟨htx, ht1⟩

private lemma vitaliIntervalSetFn_superlevel_eq_indicator (t : ℝ) :
    vitaliIntervalSetFn {x : ℝ | t ≤ vitaliTestFun x} =
      Descriptive.vitaliSetIco.indicator (1 : ℝ → ℝ) t := by
  classical
  by_cases ht : t ∈ Descriptive.vitaliSetIco
  · have htIco : t ∈ Set.Ico (0 : ℝ) 1 := Descriptive.vitaliSetIco_subset_Ico ht
    have hsup : {x : ℝ | t ≤ vitaliTestFun x} = Set.Ici t :=
      superlevel_vitaliTestFun_eq_Ici (by linarith [htIco.1]) htIco.2.le
    rw [hsup, Set.indicator_of_mem ht, Pi.one_apply]
    dsimp [vitaliIntervalSetFn]
    split_ifs with h
    · rfl
    · exact (h ⟨t, ht, rfl⟩).elim
  · rw [Set.indicator_of_notMem ht]
    dsimp [vitaliIntervalSetFn]
    split_ifs with h
    · exfalso
      obtain ⟨s, hs, hsup⟩ := h
      have hsIco : s ∈ Set.Ico (0 : ℝ) 1 := Descriptive.vitaliSetIco_subset_Ico hs
      rcases le_or_gt t (-1) with hle1 | hgt1
      · have hmem : (-1 : ℝ) ∈ {x : ℝ | t ≤ vitaliTestFun x} := by
          simp [vitaliTestFun, hle1]
        rw [hsup, Set.mem_Ici] at hmem
        linarith [hsIco.1]
      · rcases le_or_gt t 1 with hle2 | hgt2
        · rw [superlevel_vitaliTestFun_eq_Ici hgt1 hle2] at hsup
          have h1 : t ≤ s := Set.mem_Ici.1 (hsup ▸ Set.mem_Ici.2 le_rfl)
          have h2 : s ≤ t := Set.mem_Ici.1 (hsup.symm ▸ Set.mem_Ici.2 le_rfl)
          exact ht ((le_antisymm h1 h2) ▸ hs)
        · have hmem : t ≤ vitaliTestFun s := by
            have hs_mem : s ∈ Set.Ici s := Set.mem_Ici.2 le_rfl
            rw [← hsup] at hs_mem
            exact hs_mem
          have hle : vitaliTestFun s ≤ 1 := (abs_le.1 (abs_vitaliTestFun_le_one s)).2
          linarith
    · rfl

/-- On `(ℝ, Borel)`, `vitaliIntervalSetFn` is bounded and normalized at `∅`, yet the Choquet
superlevel integrand `t ↦ vitaliIntervalSetFn {x | t ≤ vitaliTestFun x}` is not Lebesgue
interval integrable on `[-1, 1]`. -/
theorem not_intervalIntegrable_vitaliIntervalSetFn :
    ¬ IntervalIntegrable
      (fun t : ℝ ↦ vitaliIntervalSetFn {x | t ≤ vitaliTestFun x}) volume (-1) 1 := by
  intro hint
  have haesm_raw :
      AEStronglyMeasurable (fun t : ℝ ↦ vitaliIntervalSetFn {x | t ≤ vitaliTestFun x})
        (volume.restrict (Set.Ioc (-1) 1)) :=
    hint.1.aestronglyMeasurable
  have haesm_rest :
      AEStronglyMeasurable (Descriptive.vitaliSetIco.indicator (1 : ℝ → ℝ))
        (volume.restrict (Set.Ioc (-1) 1)) := by
    have hfun : (fun t : ℝ ↦ vitaliIntervalSetFn {x | t ≤ vitaliTestFun x}) =
        Descriptive.vitaliSetIco.indicator (1 : ℝ → ℝ) :=
      funext vitaliIntervalSetFn_superlevel_eq_indicator
    rwa [hfun] at haesm_raw
  have hind_eq :
      (Set.Ioc (-1 : ℝ) 1).indicator (Descriptive.vitaliSetIco.indicator (1 : ℝ → ℝ)) =
        Descriptive.vitaliSetIco.indicator (1 : ℝ → ℝ) := by
    ext t
    by_cases htV : t ∈ Descriptive.vitaliSetIco
    · have htIco := Descriptive.vitaliSetIco_subset_Ico htV
      have htIoc : t ∈ Set.Ioc (-1 : ℝ) 1 := ⟨by linarith [htIco.1], htIco.2.le⟩
      simp [htV, htIoc]
    · simp [htV]
  have haesm :
      AEStronglyMeasurable (Descriptive.vitaliSetIco.indicator (1 : ℝ → ℝ)) volume := by
    rw [← hind_eq]
    exact (aestronglyMeasurable_indicator_iff measurableSet_Ioc).2 haesm_rest
  have hnull : NullMeasurableSet Descriptive.vitaliSetIco volume := by
    have heq : Descriptive.vitaliSetIco =
        {t : ℝ | Descriptive.vitaliSetIco.indicator (1 : ℝ → ℝ) t = 1} := by
      ext t
      by_cases ht : t ∈ Descriptive.vitaliSetIco <;> simp [ht]
    rw [heq]
    exact haesm.nullMeasurableSet_eq_fun stronglyMeasurable_const.aestronglyMeasurable
  exact Descriptive.isVitaliSet_vitaliSetIco.not_nullMeasurableSet hnull

/-- The same non-integrability failure expressed directly on `vitaliTestBd : Bd`. -/
theorem not_intervalIntegrable_vitaliIntervalSetFn_vitaliTestBd :
    ¬ IntervalIntegrable
      (fun t : ℝ ↦ vitaliIntervalSetFn {x | t ≤ vitaliTestBd x}) volume (-1) 1 := by
  simpa [vitaliTestBd] using not_intervalIntegrable_vitaliIntervalSetFn

end BoundedWithoutBVAndVitaliCounterexamples

end Papers.arxiv_2504_18873

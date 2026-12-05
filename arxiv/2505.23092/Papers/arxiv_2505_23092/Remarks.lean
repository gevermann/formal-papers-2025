module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Grant, Kyle Hambrook, Alex
   Rusterholtz, "L'Hôpital's Rule is Equivalent to the Least Upper Bound Property",
   arXiv:2505.23092 (v1), https://arxiv.org/abs/2505.23092v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.HahnSeries.Lex
public import Mathlib.RingTheory.LaurentSeries
public import Papers.arxiv_2505_23092.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.TFAE
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Classical Completeness Equivalences, Remarks, and Forward Implications

This module formalizes the introductory completeness characterizations, the three remarks following
the ordered-field calculus definitions, and the forward implications of the main equivalence theorem
from `arXiv:2505.23092v1`, under standard Lean axioms.

## Main declarations

* Archimedean vs. countable cofinality and formal Laurent series:
  `archimedeanProperty_imp_countableCofinality`, `laurentSeries_countableCofinality`,
  `laurentSeries_not_archimedeanProperty`,
  `laurentSeries_countableCofinality_and_not_archimedeanProperty`,
  `laurentSeries_cauchyCompleteProperty_and_not_leastUpperBoundProperty`,
  `exists_cauchyCompleteProperty_and_not_leastUpperBoundProperty`.
* Equivalence of `LeastUpperBoundProperty`, `MeanValueProperty`, and `TaylorLagrangeProperty`:
  `leastUpperBoundProperty_imp_meanValueProperty`,
  `meanValueProperty_imp_taylorLagrangeProperty`,
  `taylorLagrangeProperty_imp_meanValueProperty`,
  `meanValueProperty_imp_leastUpperBoundProperty`,
  `leastUpperBoundProperty_tfae_meanValue_taylorLagrange`,
  `leastUpperBoundProperty_iff_meanValueProperty`,
  `leastUpperBoundProperty_iff_taylorLagrangeProperty`,
  `meanValueProperty_iff_taylorLagrangeProperty`, together with the rational counterexample set
  `remark2CounterexampleSet` and `rat_remark2_union_not_isOpen`.
* First-order (`n = 1`) specializations of Taylor's theorems:
  `taylorLagrange_one_iff_meanValueProperty`, `taylorPeano_one`.
* Forward implications of the main equivalence and single-point L'Hôpital analysis:
  `cauchy_mean_value_of_meanValueProperty`, `meanValueProperty_imp_lHopitalRule`,
  `leastUpperBoundProperty_imp_lHopitalRule`, `lHopitalRule_imp_taylorPeanoProperty`,
  `lHopitalRule_imp_limitOfDerivativesProperty`,
  `tendsto_div_of_orderedDifferentiableAt_of_eq_zero`, `lHopitalRuleVerbatim_holds`.
* Classical completeness characterizations for ordered fields:
  `monotoneConvergenceProperty_iff_leastUpperBoundProperty`,
  `intermediateValueProperty_iff_leastUpperBoundProperty`,
  `extremeValueProperty_iff_leastUpperBoundProperty`,
  `archimedeanProperty_and_cauchyCompleteProperty_iff_leastUpperBoundProperty`,
  `rat_archimedeanProperty_and_not_leastUpperBoundProperty`.

## Source correspondence

* `L_Hopital_2025_05_27.tex`, Section 1 (lines 67–76 of `arXiv:2505.23092v1`):
  `monotoneConvergenceProperty_iff_leastUpperBoundProperty`,
  `intermediateValueProperty_iff_leastUpperBoundProperty`,
  `extremeValueProperty_iff_leastUpperBoundProperty`,
  `archimedeanProperty_and_cauchyCompleteProperty_iff_leastUpperBoundProperty`,
  `rat_archimedeanProperty_and_not_leastUpperBoundProperty`,
  `laurentSeries_cauchyCompleteProperty_and_not_leastUpperBoundProperty`,
  `exists_cauchyCompleteProperty_and_not_leastUpperBoundProperty`.
* `L_Hopital_2025_05_27.tex`, Section 2, Remark (1) (line 153 of `arXiv:2505.23092v1`):
  `archimedeanProperty_imp_countableCofinality`, `laurentSeries_countableCofinality`,
  `laurentSeries_not_archimedeanProperty`,
  `laurentSeries_countableCofinality_and_not_archimedeanProperty`.
* `L_Hopital_2025_05_27.tex`, Section 2, Remark (2) (lines 157–170 of `arXiv:2505.23092v1`):
  `leastUpperBoundProperty_imp_meanValueProperty`,
  `meanValueProperty_imp_taylorLagrangeProperty`,
  `taylorLagrangeProperty_imp_meanValueProperty`,
  `meanValueProperty_imp_leastUpperBoundProperty`,
  `leastUpperBoundProperty_tfae_meanValue_taylorLagrange`.
* `L_Hopital_2025_05_27.tex`, Section 2, Remark (3) (lines 174–179 of `arXiv:2505.23092v1`):
  `taylorLagrange_one_iff_meanValueProperty`, `taylorPeano_one`.
* `L_Hopital_2025_05_27.tex`, Section 3 (lines 199–217 of `arXiv:2505.23092v1`):
  `leastUpperBoundProperty_imp_lHopitalRule`, `lHopitalRule_imp_taylorPeanoProperty`,
  `lHopitalRule_imp_limitOfDerivativesProperty`.

## Formalization Notes

* Single-point L'Hôpital statement (`L_Hopital_2025_05_27.tex`, lines 138–140 of
  `arXiv:2505.23092v1`): under single-point differentiability at `a` with `g'(a) ≠ 0` and
  `f(a) = g(a) = 0`, the quotient `f(x) / g(x)` converges to `f'(a) / g'(a)` in every ordered field
  (`tendsto_div_of_orderedDifferentiableAt_of_eq_zero`, `lHopitalRuleVerbatim_holds`). The main
  equivalence uses the standard punctured-neighborhood form `LHopitalRule`.
* Downward-closure openness in Remark (2) (`L_Hopital_2025_05_27.tex`, lines 166–167 of
  `arXiv:2505.23092v1`): for an arbitrary nonempty bounded-above subset `A` without a least upper
  bound and `a ∈ A`, the union `A ∪ (-∞, a)` and its complement need not be open when `A` has a gap
  above `a`, as witnessed in `ℚ` by `remark2CounterexampleSet = {0} ∪ {q ∈ ℚ | 1 < q ∧ q² < 2}`
  with `a = 0` (`rat_remark2_union_not_isOpen`). Replacing `A ∪ (-∞, a)` by the open downward
  closure `{x | ∃ y ∈ A, x < y}` yields a clopen cut and completes the proof
  (`meanValueProperty_imp_leastUpperBoundProperty`).
-/

public section

namespace Papers.arxiv_2505_23092

/-! ### 1. Archimedean vs. countable cofinality and formal Laurent series -/

/-- Every ordered field satisfying `ArchimedeanProperty` satisfies `CountableCofinality`. -/
theorem archimedeanProperty_imp_countableCofinality {F : Type*} [Field F] [LinearOrder F]
    (h : ArchimedeanProperty F) : CountableCofinality F := by
  rw [archimedeanProperty_def] at h
  rw [countableCofinality_def]
  exact ⟨fun n ↦ (n : F), h⟩

/-- The lexicographically ordered field `Lex (LaurentSeries ℝ)` of formal Laurent series over `ℝ`
satisfies `CountableCofinality`, witnessed by the sequence `X^{-n}`. -/
theorem laurentSeries_countableCofinality : CountableCofinality (Lex (LaurentSeries ℝ)) := by
  rw [countableCofinality_def]
  refine ⟨fun n ↦ toLex (HahnSeries.single (-(n : ℤ)) (1 : ℝ)), fun x ↦ ?_⟩
  let m : ℤ := (ofLex x).order
  let n : ℕ := max 1 (Int.natAbs m + 1)
  have hn1 : 1 ≤ n := le_max_left 1 _
  have hnm : -(n : ℤ) < m := by
    dsimp only [n]
    omega
  refine ⟨n, hn1, (HahnSeries.lt_iff _ _).mpr ⟨-(n : ℤ), fun j hj ↦ ?_, ?_⟩⟩
  · rw [HahnSeries.coeff_eq_zero_of_lt_order (hj.trans hnm), ofLex_toLex,
      HahnSeries.coeff_single_of_ne hj.ne]
  · rw [HahnSeries.coeff_eq_zero_of_lt_order hnm, ofLex_toLex, HahnSeries.coeff_single_same]
    exact zero_lt_one

private theorem coeff_natCast_laurentSeries_neg {R : Type*} [Semiring R] (n : ℕ) {j : ℤ}
    (hj : j < 0) : ((n : LaurentSeries R)).coeff j = 0 := by
  induction n with
  | zero => simp
  | succ k ih => simp [Nat.cast_add, ih, HahnSeries.coeff_one, hj.ne]

private theorem not_archimedeanProperty_laurentSeries
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    ¬ ArchimedeanProperty (Lex (LaurentSeries R)) := by
  rw [archimedeanProperty_def]
  push Not
  refine ⟨toLex (HahnSeries.single (-1 : ℤ) (1 : R)), fun n _ ↦ le_of_lt ?_⟩
  refine (HahnSeries.lt_iff _ _).mpr ⟨-1, fun j hj ↦ ?_, ?_⟩
  · change ((n : LaurentSeries R)).coeff j = _
    rw [coeff_natCast_laurentSeries_neg n (by omega), ofLex_toLex,
      HahnSeries.coeff_single_of_ne hj.ne]
  · change ((n : LaurentSeries R)).coeff (-1) < _
    rw [coeff_natCast_laurentSeries_neg n (by omega), ofLex_toLex, HahnSeries.coeff_single_same]
    exact zero_lt_one

/-- The lexicographically ordered field `Lex (LaurentSeries ℝ)` does not satisfy
`ArchimedeanProperty`, since `X⁻¹` exceeds every natural number. -/
theorem laurentSeries_not_archimedeanProperty :
    ¬ ArchimedeanProperty (Lex (LaurentSeries ℝ)) :=
  not_archimedeanProperty_laurentSeries

/-- Formal Laurent series `Lex (LaurentSeries ℝ)` are countably cofinal but not Archimedean. -/
theorem laurentSeries_countableCofinality_and_not_archimedeanProperty :
    CountableCofinality (Lex (LaurentSeries ℝ)) ∧
      ¬ ArchimedeanProperty (Lex (LaurentSeries ℝ)) :=
  ⟨laurentSeries_countableCofinality, laurentSeries_not_archimedeanProperty⟩

/-! ### 2. Equivalence of LUBP, MVT, and Taylor–Lagrange, and rational counterexample -/

/-- Any ordered field satisfying `LeastUpperBoundProperty` satisfies `MeanValueProperty`. -/
theorem leastUpperBoundProperty_imp_meanValueProperty
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [TopologicalSpace F] [OrderTopology F]
    (h : LeastUpperBoundProperty F) : MeanValueProperty F := by
  obtain ⟨φ⟩ := leastUpperBoundProperty_nonempty_orderRingIso_real h
  rw [meanValueProperty_def]
  intro f a b hab hdiff hcont
  let g : ℝ → ℝ := fun y ↦ φ (f (φ.symm y))
  have hab' : φ a < φ b := (map_lt_map_iff φ).mpr hab
  have hcont' : ContinuousOn g (Set.Icc (φ a) (φ b)) :=
    (continuousOn_Icc_orderRingIso_iff φ).mpr hcont
  have hdiff' : DifferentiableOn ℝ g (Set.Ioo (φ a) (φ b)) := by
    intro y hy
    have hsymm : φ.symm y ∈ Set.Ioo a b :=
      ⟨φ.toOrderIso.lt_symm_apply.mpr hy.1, φ.toOrderIso.symm_apply_lt.mpr hy.2⟩
    have hod : OrderedDifferentiableAt g y :=
      (orderedDifferentiableAt_orderRingIso_iff φ).mpr (hdiff (φ.symm y) hsymm)
    exact (orderedDifferentiableAt_real_iff.mp hod).differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hab' hcont' hdiff'
  have hcF : φ.symm c ∈ Set.Ioo a b :=
    ⟨φ.toOrderIso.lt_symm_apply.mpr hc.1, φ.toOrderIso.symm_apply_lt.mpr hc.2⟩
  refine ⟨φ.symm c, hcF, ?_⟩
  have hsub_ne : φ b - φ a ≠ 0 := sub_ne_zero.mpr hab'.ne'
  have hmul : deriv g c * (φ b - φ a) = g (φ b) - g (φ a) := by
    rw [hslope, div_mul_cancel₀ _ hsub_ne]
  have hd : deriv g c = φ (orderedDeriv f (φ.symm c)) := by
    rw [← orderedDeriv_real_eq, ← orderedDeriv_orderRingIso]
  have hga : g (φ a) = φ (f a) := by simp [g]
  have hgb : g (φ b) = φ (f b) := by simp [g]
  rw [hd, hga, hgb, ← map_sub, ← map_mul, ← map_sub] at hmul
  exact φ.injective hmul.symm

private theorem hasOrderedDerivAt_const_sub_pow
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [TopologicalSpace F] [OrderTopology F]
    (b : F) (k : ℕ) (t : F) :
    HasOrderedDerivAt (fun x ↦ (b - x) ^ k) (-((k : F) * (b - t) ^ (k - 1))) t := by
  have hsub : HasOrderedDerivAt (fun x ↦ b - x) (-1) t := by
    simpa using (hasOrderedDerivAt_const b t).sub (hasOrderedDerivAt_id t)
  convert hsub.pow k using 1
  ring

private theorem continuousOn_finset_sum_aux
    {F : Type*} [AddCommMonoid F] [TopologicalSpace F] [ContinuousAdd F]
    {ι : Type*} (s : Finset ι) {u : ι → F → F} {t : Set F}
    (h : ∀ i ∈ s, ContinuousOn (u i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, u i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert j r hj ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert j r, u i x) = fun x ↦ u j x + ∑ i ∈ r, u i x :=
      funext fun _ ↦ Finset.sum_insert hj
    rw [hfun]
    exact (h j (Finset.mem_insert_self j r)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private theorem continuousAt_finset_sum_aux
    {F : Type*} [AddCommMonoid F] [TopologicalSpace F] [ContinuousAdd F]
    {ι : Type*} (s : Finset ι) {u : ι → F → F} {a : F}
    (h : ∀ i ∈ s, ContinuousAt (u i) a) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, u i x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert j r hj ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert j r, u i x) = fun x ↦ u j x + ∑ i ∈ r, u i x :=
      funext fun _ ↦ Finset.sum_insert hj
    rw [hfun]
    exact (h j (Finset.mem_insert_self j r)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Any ordered field satisfying `MeanValueProperty` satisfies `TaylorLagrangeProperty`. -/
theorem meanValueProperty_imp_taylorLagrangeProperty
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [TopologicalSpace F] [OrderTopology F]
    (h : MeanValueProperty F) : TaylorLagrangeProperty F := by
  rw [meanValueProperty_def] at h
  rw [taylorLagrangeProperty_def]
  intro n hn f a b hab hdiff_n hdiff_pred hcont_pred
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel] at hdiff_pred hcont_pred
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  let P : F → F := fun t ↦
    ∑ k ∈ Finset.range (m + 1), (iteratedOrderedDeriv k f t / (k.factorial : F)) * (b - t) ^ k
  let M : F := (f b - P a) / (b - a) ^ (m + 1)
  let g : F → F := fun t ↦ f b - P t - M * (b - t) ^ (m + 1)
  have hga : g a = 0 := by
    dsimp only [g, M]
    rw [div_mul_cancel₀ _ (pow_ne_zero (m + 1) hba), sub_self]
  have hgb : g b = 0 := by
    have hPb : P b = f b := by
      dsimp only [P]
      rw [Finset.sum_range_succ']
      simp
    simp [g, hPb]
  have hcont_iter : ∀ k ≤ m, ContinuousOn (iteratedOrderedDeriv k f) (Set.Icc a b) := by
    intro k hkm
    rcases hkm.eq_or_lt with rfl | hlt
    · exact hcont_pred
    · intro x hx
      exact ((hdiff_pred x hx).orderedDifferentiableAt_iterated hlt).continuousAt.continuousWithinAt
  have hcont_bsub : ContinuousOn (fun t : F ↦ b - t) (Set.Icc a b) :=
    continuousOn_const.sub continuousOn_id
  have hcont_P : ContinuousOn P (Set.Icc a b) := by
    refine continuousOn_finset_sum_aux _ fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact ((hcont_iter k hkm).div_const _).mul (hcont_bsub.pow k)
  have hcont_g : ContinuousOn g (Set.Icc a b) :=
    (continuousOn_const.sub hcont_P).sub (continuousOn_const.mul (hcont_bsub.pow (m + 1)))
  have hderiv_g : ∀ t ∈ Set.Ioo a b, HasOrderedDerivAt g
      ((((m + 1 : ℕ) : F) * M - iteratedOrderedDeriv (m + 1) f t / (m.factorial : F)) *
        (b - t) ^ m) t := by
    intro t ht
    let v : ℕ → F := fun k ↦ (iteratedOrderedDeriv (k + 1) f t / (k.factorial : F)) * (b - t) ^ k
    let u : ℕ → F → F := fun k x ↦
      (iteratedOrderedDeriv k f x / (k.factorial : F)) * (b - x) ^ k
    have hu0 : HasOrderedDerivAt (u 0) (v 0) t := by
      have hf0 :=
        ((hdiff_n t ht).orderedDifferentiableAt_iterated (Nat.succ_pos m)).hasOrderedDerivAt
      rw [iteratedOrderedDeriv_zero] at hf0
      simpa [u, v, iteratedOrderedDeriv_one] using hf0
    have husucc : ∀ j ∈ Finset.range m, HasOrderedDerivAt (u (j + 1)) (v (j + 1) - v j) t := by
      intro j hj
      have hjm : j + 1 < m + 1 := Nat.succ_lt_succ (Finset.mem_range.mp hj)
      have hfj : HasOrderedDerivAt (iteratedOrderedDeriv (j + 1) f)
          (iteratedOrderedDeriv (j + 2) f t) t := by
        simpa only [iteratedOrderedDeriv_succ] using
          ((hdiff_n t ht).orderedDifferentiableAt_iterated hjm).hasOrderedDerivAt
      have hprod := (hfj.div_const ((j + 1).factorial : F)).mul
        (hasOrderedDerivAt_const_sub_pow b (j + 1) t)
      convert hprod using 1
      dsimp only [v]
      have hj1 : ((j + 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
      have hjf : (j.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
      field_simp [hj1, hjf]
      ring
    have hP_eq : P = fun x ↦ (∑ j ∈ Finset.range m, u (j + 1) x) + u 0 x := by
      ext x; dsimp only [P, u]; exact Finset.sum_range_succ' _ m
    have hP_deriv : HasOrderedDerivAt P (v m) t := by
      rw [hP_eq]
      have hsum := (HasOrderedDerivAt.sum husucc).add hu0
      rwa [Finset.sum_range_sub, sub_add_cancel] at hsum
    have hM_deriv : HasOrderedDerivAt (fun x ↦ M * (b - x) ^ (m + 1))
        (-(M * (((m + 1 : ℕ) : F) * (b - t) ^ m))) t := by
      simpa [Nat.add_sub_cancel, mul_neg] using
        (hasOrderedDerivAt_const_sub_pow b (m + 1) t).const_mul M
    have hg_raw := ((hasOrderedDerivAt_const (f b) t).sub hP_deriv).sub hM_deriv
    convert hg_raw using 1
    dsimp only [v]
    ring
  obtain ⟨c, hc, hmvc⟩ := h g a b hab (fun t ht ↦ (hderiv_g t ht).orderedDifferentiableAt) hcont_g
  rw [hgb, hga, sub_self, (hderiv_g c hc).orderedDeriv] at hmvc
  have hbc : b - c ≠ 0 := sub_ne_zero.mpr hc.2.ne'
  have hmul0 : (((m + 1 : ℕ) : F) * M - iteratedOrderedDeriv (m + 1) f c / (m.factorial : F)) *
      (b - c) ^ m = 0 :=
    (mul_eq_zero.mp hmvc.symm).resolve_right hba
  have hlin : ((m + 1 : ℕ) : F) * M = iteratedOrderedDeriv (m + 1) f c / (m.factorial : F) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_right (pow_ne_zero m hbc))
  have hm1 : ((m + 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hM_val : M = iteratedOrderedDeriv (m + 1) f c / ((m + 1).factorial : F) := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_comm, ← div_div, ← hlin, mul_div_cancel_left₀ M hm1]
  refine ⟨c, hc, ?_⟩
  have hgoal : f b - P a = M * (b - a) ^ (m + 1) :=
    (div_mul_cancel₀ (f b - P a) (pow_ne_zero (m + 1) hba)).symm
  rwa [hM_val] at hgoal

/-- The `n = 1` specialization of `TaylorLagrangeProperty` is equivalent to `MeanValueProperty`. -/
theorem taylorLagrange_one_iff_meanValueProperty
    {F : Type*} [Field F] [LinearOrder F] [TopologicalSpace F] :
    (∀ (f : F → F) (a b : F), a < b →
      (∀ x ∈ Set.Ioo a b, OrderedDifferentiableAtN 1 f x) →
      (∀ x ∈ Set.Icc a b, OrderedDifferentiableAtN (1 - 1) f x) →
      ContinuousOn (iteratedOrderedDeriv (1 - 1) f) (Set.Icc a b) →
      ∃ c ∈ Set.Ioo a b,
        f b - ∑ k ∈ Finset.range 1,
            (iteratedOrderedDeriv k f a / (k.factorial : F)) * (b - a) ^ k =
          (iteratedOrderedDeriv 1 f c / ((1 : ℕ).factorial : F)) * (b - a) ^ 1) ↔
      MeanValueProperty F := by
  rw [meanValueProperty_def]
  constructor
  · intro h1 f a b hab hdiff hcont
    obtain ⟨c, hc, heq⟩ := h1 f a b hab
      (fun x hx ↦ (orderedDifferentiableAtN_one f x).mpr (hdiff x hx))
      (fun x _ ↦ orderedDifferentiableAtN_zero f x)
      (by simpa only [Nat.sub_self, iteratedOrderedDeriv_zero] using hcont)
    refine ⟨c, hc, ?_⟩
    simpa [iteratedOrderedDeriv_one] using heq
  · intro hmv f a b hab hdiff _ hcont
    obtain ⟨c, hc, heq⟩ := hmv f a b hab
      (fun x hx ↦ (orderedDifferentiableAtN_one f x).mp (hdiff x hx))
      (by simpa only [Nat.sub_self, iteratedOrderedDeriv_zero] using hcont)
    refine ⟨c, hc, ?_⟩
    simpa [iteratedOrderedDeriv_one] using heq

/-- Any field satisfying `TaylorLagrangeProperty` satisfies `MeanValueProperty`. -/
theorem taylorLagrangeProperty_imp_meanValueProperty
    {F : Type*} [Field F] [LinearOrder F] [TopologicalSpace F]
    (h : TaylorLagrangeProperty F) : MeanValueProperty F := by
  rw [taylorLagrangeProperty_def] at h
  exact taylorLagrange_one_iff_meanValueProperty.mp (h 1 le_rfl)

private theorem exists_clopen_cut_of_not_leastUpperBoundProperty
    {F : Type*} [LinearOrder F] [TopologicalSpace F] [OrderTopology F]
    (h : ¬ LeastUpperBoundProperty F) :
    ∃ (U : Set F) (a b : F), IsOpen U ∧ IsOpen Uᶜ ∧ a < b ∧ a ∈ U ∧ b ∉ U := by
  rw [leastUpperBoundProperty_iff] at h
  push Not at h
  obtain ⟨A, ⟨a, haA⟩, ⟨b, hbA⟩, hno⟩ := h
  let U : Set F := {x : F | ∃ y ∈ A, x < y}
  have hUo : IsOpen U := by
    have hU_eq : U = ⋃ y ∈ A, Set.Iio y := by
      ext x; simp [U]
    rw [hU_eq]
    exact isOpen_biUnion fun _ _ ↦ isOpen_Iio
  have hUc_eq : Uᶜ = upperBounds A := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and, not_lt,
      mem_upperBounds, U]
  have hUco : IsOpen Uᶜ := by
    rw [isOpen_iff_forall_mem_open]
    intro m hm
    have hm_ub : m ∈ upperBounds A := hUc_eq ▸ hm
    have hm_not_lub : ¬ IsLUB A m := hno m
    have hm_not_lb : m ∉ lowerBounds (upperBounds A) := fun hlb ↦ hm_not_lub ⟨hm_ub, hlb⟩
    rw [mem_lowerBounds] at hm_not_lb
    push Not at hm_not_lb
    obtain ⟨m', hm'_ub, hm'_lt⟩ := hm_not_lb
    refine ⟨Set.Ioi m', ?_, isOpen_Ioi, hm'_lt⟩
    intro z hz
    rw [hUc_eq, mem_upperBounds]
    intro y hy
    exact (hm'_ub hy).trans hz.le
  have haU : a ∈ U := by
    by_contra ha_not
    have ha_ub : a ∈ upperBounds A := hUc_eq ▸ ha_not
    have ha_lub : IsLUB A a := ⟨ha_ub, fun u hu ↦ hu haA⟩
    exact hno a ha_lub
  have hbU : b ∉ U := by
    have hb_compl : b ∈ Uᶜ := hUc_eq.symm ▸ hbA
    exact hb_compl
  have hab : a < b := by
    obtain ⟨y, hyA, hay⟩ := haU
    exact hay.trans_le (hbA hyA)
  exact ⟨U, a, b, hUo, hUco, hab, haU, hbU⟩

/-- Any ordered field satisfying `MeanValueProperty` satisfies `LeastUpperBoundProperty`. -/
theorem meanValueProperty_imp_leastUpperBoundProperty
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [TopologicalSpace F] [OrderTopology F]
    (h : MeanValueProperty F) : LeastUpperBoundProperty F := by
  by_contra hnot
  obtain ⟨U, a, b, hUo, hUco, hab, haU, hbU⟩ :=
    exists_clopen_cut_of_not_leastUpperBoundProperty hnot
  classical
  let f : F → F := fun x ↦ if x ∈ U then 1 else 0
  have hf_deriv : ∀ x : F, HasOrderedDerivAt f 0 x := by
    intro x
    by_cases hx : x ∈ U
    · exact hasOrderedDerivAt_of_isOpen_const hUo hx fun y hy ↦ by simp [f, hx, hy]
    · exact hasOrderedDerivAt_of_isOpen_const hUco hx fun y (hy : y ∈ Uᶜ) ↦ by
        have hy' : y ∉ U := hy
        simp [f, hx, hy']
  have hf_cont : ContinuousOn f (Set.Icc a b) :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hf_deriv x).continuousAt).continuousOn
  rw [meanValueProperty_def] at h
  obtain ⟨c, _, hmvc⟩ :=
    h f a b hab (fun x _ ↦ (hf_deriv x).orderedDifferentiableAt) hf_cont
  rw [(hf_deriv c).orderedDeriv, zero_mul] at hmvc
  have hfa : f a = 1 := by simp [f, haU]
  have hfb : f b = 0 := by simp [f, hbU]
  rw [hfb, hfa, zero_sub, neg_eq_zero] at hmvc
  exact one_ne_zero hmvc

/-- Equivalence of `LeastUpperBoundProperty`, `MeanValueProperty`, and `TaylorLagrangeProperty`
for an ordered field `F`. -/
theorem leastUpperBoundProperty_tfae_meanValue_taylorLagrange
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [TopologicalSpace F] [OrderTopology F] :
    List.TFAE [LeastUpperBoundProperty F, MeanValueProperty F, TaylorLagrangeProperty F] := by
  tfae_have 1 → 2 := leastUpperBoundProperty_imp_meanValueProperty
  tfae_have 2 → 3 := meanValueProperty_imp_taylorLagrangeProperty
  tfae_have 3 → 2 := taylorLagrangeProperty_imp_meanValueProperty
  tfae_have 2 → 1 := meanValueProperty_imp_leastUpperBoundProperty
  tfae_finish

/-- `LeastUpperBoundProperty F` holds if and only if `MeanValueProperty F` holds. -/
theorem leastUpperBoundProperty_iff_meanValueProperty
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [TopologicalSpace F] [OrderTopology F] :
    LeastUpperBoundProperty F ↔ MeanValueProperty F :=
  ⟨leastUpperBoundProperty_imp_meanValueProperty, meanValueProperty_imp_leastUpperBoundProperty⟩

/-- `LeastUpperBoundProperty F` holds if and only if `TaylorLagrangeProperty F` holds. -/
theorem leastUpperBoundProperty_iff_taylorLagrangeProperty
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [TopologicalSpace F] [OrderTopology F] :
    LeastUpperBoundProperty F ↔ TaylorLagrangeProperty F :=
  leastUpperBoundProperty_iff_meanValueProperty.trans
    ⟨meanValueProperty_imp_taylorLagrangeProperty, taylorLagrangeProperty_imp_meanValueProperty⟩

/-- `MeanValueProperty F` holds if and only if `TaylorLagrangeProperty F` holds. -/
theorem meanValueProperty_iff_taylorLagrangeProperty
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [TopologicalSpace F] [OrderTopology F] :
    MeanValueProperty F ↔ TaylorLagrangeProperty F :=
  ⟨meanValueProperty_imp_taylorLagrangeProperty, taylorLagrangeProperty_imp_meanValueProperty⟩

/-- Rational subset `{0} ∪ {q ∈ ℚ | 1 < q ∧ q^2 < 2}`, which is nonempty, bounded above, and lacks
a least upper bound in `ℚ`, while `A ∪ (-∞, 0)` and its complement both fail to be open. -/
def remark2CounterexampleSet : Set ℚ :=
  {0} ∪ {q : ℚ | 1 < q ∧ q ^ 2 < 2}

/-- Definitional unfolding of `remark2CounterexampleSet`. -/
theorem remark2CounterexampleSet_def :
    remark2CounterexampleSet = {0} ∪ {q : ℚ | 1 < q ∧ q ^ 2 < 2} := by rfl

/-- Membership characterization for `remark2CounterexampleSet`. -/
@[simp, grind =]
theorem mem_remark2CounterexampleSet_iff {q : ℚ} :
    q ∈ remark2CounterexampleSet ↔ q = 0 ∨ 1 < q ∧ q ^ 2 < 2 := by
  simp [remark2CounterexampleSet]

private theorem rat_sq_ne_two (s : ℚ) : s ^ 2 ≠ 2 := by
  intro hs
  have hdiv : (s.num : ℚ) ^ 2 / (s.den : ℚ) ^ 2 = 2 := by
    rw [← div_pow, Rat.num_div_den]
    exact hs
  have hden_ne : (s.den : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr s.den_nz)
  have hmul : (s.num : ℚ) ^ 2 = 2 * (s.den : ℚ) ^ 2 := (div_eq_iff hden_ne).mp hdiv
  have hint : s.num ^ 2 = 2 * (s.den : ℤ) ^ 2 := by exact_mod_cast hmul
  have hnat : s.num.natAbs ^ 2 = 2 * s.den ^ 2 := by
    have h1 : ((s.num.natAbs ^ 2 : ℕ) : ℤ) = ((2 * s.den ^ 2 : ℕ) : ℤ) := by
      push_cast
      rw [sq_abs]
      exact hint
    exact Int.ofNat.inj h1
  have hdvd_num : 2 ∣ s.num.natAbs :=
    Nat.prime_two.dvd_of_dvd_pow ⟨s.den ^ 2, hnat⟩
  obtain ⟨k, hk⟩ := hdvd_num
  have hdvd_den : 2 ∣ s.den := by
    refine Nat.prime_two.dvd_of_dvd_pow (n := 2) ⟨k ^ 2, ?_⟩
    have h4 : 2 * s.den ^ 2 = 2 * (2 * k ^ 2) := by rw [← hnat, hk]; ring
    omega
  have hcop : Nat.Coprime s.num.natAbs s.den := s.reduced
  have hdvd_one : 2 ∣ 1 := hcop ▸ Nat.dvd_gcd ⟨k, hk⟩ hdvd_den
  omega

/-- In `ℚ`, `remark2CounterexampleSet` is nonempty, bounded above by `2`, contains `0`, and has no
least upper bound, yet neither `remark2CounterexampleSet ∪ (-∞, 0)` nor its complement is open. -/
theorem rat_remark2_union_not_isOpen :
    remark2CounterexampleSet.Nonempty ∧
      BddAbove remark2CounterexampleSet ∧
      (¬ ∃ s : ℚ, IsLUB remark2CounterexampleSet s) ∧
      (0 : ℚ) ∈ remark2CounterexampleSet ∧
      (2 : ℚ) ∈ upperBounds remark2CounterexampleSet ∧
      ¬ IsOpen (remark2CounterexampleSet ∪ Set.Iio (0 : ℚ)) ∧
      ¬ IsOpen (remark2CounterexampleSet ∪ Set.Iio (0 : ℚ))ᶜ := by
  have h0 : (0 : ℚ) ∈ remark2CounterexampleSet := by simp
  have h2_ub : (2 : ℚ) ∈ upperBounds remark2CounterexampleSet := by
    intro q hq
    rw [mem_remark2CounterexampleSet_iff] at hq
    rcases hq with rfl | ⟨hq1, hq2⟩
    · norm_num
    · nlinarith
  have hno_lub : ¬ ∃ s : ℚ, IsLUB remark2CounterexampleSet s := by
    rintro ⟨s, hslub⟩
    have h65 : (6 / 5 : ℚ) ∈ remark2CounterexampleSet := by
      rw [mem_remark2CounterexampleSet_iff]
      right
      norm_num
    have hs_ge : (6 / 5 : ℚ) ≤ s := hslub.1 h65
    have hs1 : (1 : ℚ) < s := by linarith
    rcases lt_trichotomy (s ^ 2) 2 with hlt | heq | hgt
    · let δ : ℚ := min 1 ((2 - s ^ 2) / (2 * s + 2))
      have hdenom : 0 < 2 * s + 2 := by linarith
      have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos (by linarith) hdenom)
      have hδ_le1 : δ ≤ 1 := min_le_left _ _
      have hδ_bound : δ * (2 * s + 2) ≤ 2 - s ^ 2 := by
        have hle : δ ≤ (2 - s ^ 2) / (2 * s + 2) := min_le_right _ _
        exact (le_div_iff₀ hdenom).mp hle
      have hsq : (s + δ) ^ 2 < 2 := by nlinarith
      have hmem : s + δ ∈ remark2CounterexampleSet := by
        rw [mem_remark2CounterexampleSet_iff]
        exact Or.inr ⟨by linarith, hsq⟩
      linarith [hslub.1 hmem]
    · exact rat_sq_ne_two s heq
    · let δ : ℚ := (s ^ 2 - 2) / (2 * s)
      have hs_pos : 0 < s := by linarith
      have hδ_pos : 0 < δ := div_pos (by linarith) (by linarith)
      have hsub_pos : 0 < s - δ := by
        have heq : s - δ = (s ^ 2 + 2) / (2 * s) := by
          dsimp only [δ]
          field_simp [hs_pos.ne']
          ring
        rw [heq]
        exact div_pos (by nlinarith) (by linarith)
      have hsub_sq : 2 < (s - δ) ^ 2 := by
        have heq : (s - δ) ^ 2 = 2 + δ ^ 2 := by
          dsimp only [δ]
          field_simp [hs_pos.ne']
          ring
        rw [heq]
        nlinarith
      have hsub_ub : s - δ ∈ upperBounds remark2CounterexampleSet := by
        intro q hq
        rw [mem_remark2CounterexampleSet_iff] at hq
        rcases hq with rfl | ⟨hq1, hq2⟩
        · exact hsub_pos.le
        · nlinarith
      linarith [hslub.2 hsub_ub]
  have hnot_open : ¬ IsOpen (remark2CounterexampleSet ∪ Set.Iio (0 : ℚ)) := by
    intro hopen
    have hnhds := eventually_nhds_iff_eps_delta.mp (hopen.mem_nhds (Or.inl h0))
    obtain ⟨δ, hδ, hball⟩ := hnhds
    let q : ℚ := min (δ / 2) (1 / 2)
    have hq_pos : 0 < q := lt_min (by linarith) (by norm_num)
    have hq_lt_δ : |q - 0| < δ := by
      rw [sub_zero, abs_of_pos hq_pos]
      exact (min_le_left _ _).trans_lt (by linarith)
    have hq_le : q ≤ 1 / 2 := min_le_right _ _
    have hq_mem := hball q hq_lt_δ
    simp only [mem_remark2CounterexampleSet_iff, Set.mem_Iio] at hq_mem
    rcases hq_mem with (hq0 | ⟨hq1, _⟩) | hq_neg <;> linarith
  have hnot_open_compl : ¬ IsOpen (remark2CounterexampleSet ∪ Set.Iio (0 : ℚ))ᶜ := by
    intro hopen
    have h1_mem : (1 : ℚ) ∈ (remark2CounterexampleSet ∪ Set.Iio (0 : ℚ))ᶜ := by
      simp
    obtain ⟨δ, hδ, hball⟩ := eventually_nhds_iff_eps_delta.mp (hopen.mem_nhds h1_mem)
    let q : ℚ := 1 + min (δ / 2) (1 / 4)
    have hstep_pos : 0 < min (δ / 2) (1 / 4) := lt_min (by linarith) (by norm_num)
    have hstep_le : min (δ / 2) (1 / 4) ≤ 1 / 4 := min_le_right _ _
    have hq_dist : |q - 1| < δ := by
      have hq_sub : q - 1 = min (δ / 2) (1 / 4) := add_sub_cancel_left 1 _
      rw [hq_sub, abs_of_pos hstep_pos]
      exact (min_le_left _ _).trans_lt (by linarith)
    have hq_compl := hball q hq_dist
    have hq_in : q ∈ remark2CounterexampleSet ∪ Set.Iio (0 : ℚ) := by
      left
      rw [mem_remark2CounterexampleSet_iff]
      exact Or.inr ⟨by dsimp [q]; linarith, by dsimp [q]; nlinarith⟩
    exact hq_compl hq_in
  exact ⟨⟨0, h0⟩, ⟨2, h2_ub⟩, hno_lub, h0, h2_ub, hnot_open, hnot_open_compl⟩

/-! ### 3. First-order (`n = 1`) Taylor–Peano specialization -/

/-- First-order (`n = 1`) Taylor theorem with Peano remainder holds in every ordered field `F`. -/
theorem taylorPeano_one
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [TopologicalSpace F] [OrderTopology F]
    (f : F → F) (a : F) (hf : OrderedDifferentiableAtN 1 f a) :
    Filter.Tendsto
      (fun x ↦ (1 / (x - a) ^ 1) *
        (f x - ∑ k ∈ Finset.range 2,
          (iteratedOrderedDeriv k f a / (k.factorial : F)) * (x - a) ^ k))
      (nhdsWithin a {a}ᶜ) (nhds 0) := by
  have hderiv : HasOrderedDerivAt f (orderedDeriv f a) a :=
    ((orderedDifferentiableAtN_one f a).mp hf).hasOrderedDerivAt
  refine (hasOrderedDerivAt_iff_tendsto_linear_rem.mp hderiv).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x _
  simp only [pow_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, pow_zero, mul_one,
    iteratedOrderedDeriv_zero, iteratedOrderedDeriv_one]
  ring

/-! ### 4. Forward implications of the main equivalence and single-point L'Hôpital analysis -/

/-- Cauchy Mean Value Theorem over any ordered field satisfying `MeanValueProperty`. -/
theorem cauchy_mean_value_of_meanValueProperty
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [TopologicalSpace F] [OrderTopology F]
    (h : MeanValueProperty F) {f g : F → F} {a b : F} (hab : a < b)
    (hf_cont : ContinuousOn f (Set.Icc a b)) (hg_cont : ContinuousOn g (Set.Icc a b))
    (hf_diff : ∀ x ∈ Set.Ioo a b, OrderedDifferentiableAt f x)
    (hg_diff : ∀ x ∈ Set.Ioo a b, OrderedDifferentiableAt g x) :
    ∃ c ∈ Set.Ioo a b,
      (f b - f a) * orderedDeriv g c = (g b - g a) * orderedDeriv f c := by
  rw [meanValueProperty_def] at h
  let ψ : F → F := fun x ↦ (f b - f a) * g x - (g b - g a) * f x
  have hψ_cont : ContinuousOn ψ (Set.Icc a b) :=
    (continuousOn_const.mul hg_cont).sub (continuousOn_const.mul hf_cont)
  have hψ_deriv : ∀ x ∈ Set.Ioo a b,
      HasOrderedDerivAt ψ ((f b - f a) * orderedDeriv g x - (g b - g a) * orderedDeriv f x) x :=
    fun x hx ↦ ((hg_diff x hx).hasOrderedDerivAt.const_mul (f b - f a)).sub
      ((hf_diff x hx).hasOrderedDerivAt.const_mul (g b - g a))
  obtain ⟨c, hc, hmvc⟩ :=
    h ψ a b hab (fun x hx ↦ (hψ_deriv x hx).orderedDifferentiableAt) hψ_cont
  have hψ_endpoints : ψ b - ψ a = 0 := by dsimp only [ψ]; ring
  rw [hψ_endpoints, (hψ_deriv c hc).orderedDeriv] at hmvc
  have hsub_zero : (f b - f a) * orderedDeriv g c - (g b - g a) * orderedDeriv f c = 0 :=
    (mul_eq_zero.mp hmvc.symm).resolve_right (sub_ne_zero.mpr hab.ne')
  exact ⟨c, hc, sub_eq_zero.mp hsub_zero⟩

/-- Any ordered field satisfying `MeanValueProperty` satisfies `LHopitalRule`. -/
theorem meanValueProperty_imp_lHopitalRule
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [TopologicalSpace F] [OrderTopology F]
    (h : MeanValueProperty F) : LHopitalRule F := by
  rw [lHopitalRule_iff_continuousAt]
  intro f g a L hcf hcg hfa hga hdiff hlim
  rw [tendsto_nhdsWithin_neq_iff_eps_delta]
  obtain ⟨δ₁, hδ₁, hd₁⟩ := eventually_nhdsWithin_neq_iff_eps_delta.mp hdiff
  intro ε hε
  obtain ⟨δ₂, hδ₂, hd₂⟩ := tendsto_nhdsWithin_neq_iff_eps_delta.mp hlim ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx0 hxd ↦ ?_⟩
  have hxd₁ : |x - a| < δ₁ := hxd.trans_le (min_le_left _ _)
  have hxd₂ : |x - a| < δ₂ := hxd.trans_le (min_le_right _ _)
  have hxa : x ≠ a := sub_ne_zero.mp (abs_pos.mp hx0)
  have hminmax : min a x < max a x := min_lt_max.mpr hxa.symm
  have hIcc_bound : ∀ z ∈ Set.Icc (min a x) (max a x), |z - a| ≤ |x - a| := by
    intro z hz
    rcases lt_or_gt_of_ne hxa with hlt | hgt
    · rw [min_eq_right hlt.le, max_eq_left hlt.le] at hz
      rw [abs_of_nonpos (sub_nonpos.mpr hz.2), abs_of_neg (sub_neg.mpr hlt)]
      linarith [hz.1]
    · rw [min_eq_left hgt.le, max_eq_right hgt.le] at hz
      rw [abs_of_nonneg (sub_nonneg.mpr hz.1), abs_of_pos (sub_pos.mpr hgt)]
      linarith [hz.2]
  have hIoo_ne : ∀ z ∈ Set.Ioo (min a x) (max a x), z ≠ a := by
    intro z hz hza
    subst hza
    rcases lt_or_gt_of_ne hxa with hlt | hgt
    · rw [max_eq_left hlt.le] at hz; exact lt_irrefl z hz.2
    · rw [min_eq_left hgt.le] at hz; exact lt_irrefl z hz.1
  have hIoo_info : ∀ z ∈ Set.Ioo (min a x) (max a x),
      OrderedDifferentiableAt f z ∧ OrderedDifferentiableAt g z ∧ orderedDeriv g z ≠ 0 := by
    intro z hz
    have hza : 0 < |z - a| := abs_pos.mpr (sub_ne_zero.mpr (hIoo_ne z hz))
    have hzd : |z - a| < δ₁ :=
      (hIcc_bound z (Set.Ioo_subset_Icc_self hz)).trans_lt hxd₁
    exact hd₁ z hza hzd
  have hcont_f : ContinuousOn f (Set.Icc (min a x) (max a x)) := by
    intro z hz
    rcases eq_or_ne z a with rfl | hza
    · exact hcf.continuousWithinAt
    · have hz_pos : 0 < |z - a| := abs_pos.mpr (sub_ne_zero.mpr hza)
      exact (hd₁ z hz_pos ((hIcc_bound z hz).trans_lt hxd₁)).1.continuousAt.continuousWithinAt
  have hcont_g : ContinuousOn g (Set.Icc (min a x) (max a x)) := by
    intro z hz
    rcases eq_or_ne z a with rfl | hza
    · exact hcg.continuousWithinAt
    · have hz_pos : 0 < |z - a| := abs_pos.mpr (sub_ne_zero.mpr hza)
      exact (hd₁ z hz_pos ((hIcc_bound z hz).trans_lt hxd₁)).2.1.continuousAt.continuousWithinAt
  have hgx_ne : g x ≠ 0 := by
    intro hgx0
    have hmv_def := meanValueProperty_def F ▸ h
    obtain ⟨c₁, hc₁, hmvc₁⟩ := hmv_def g (min a x) (max a x) hminmax
      (fun z hz ↦ (hIoo_info z hz).2.1) hcont_g
    have hdiff0 : g (max a x) - g (min a x) = 0 := by
      rcases le_total a x with hle | hle
      · rw [max_eq_right hle, min_eq_left hle, hgx0, hga, sub_self]
      · rw [max_eq_left hle, min_eq_right hle, hga, hgx0, sub_self]
    rw [hdiff0] at hmvc₁
    have hgc₁ : orderedDeriv g c₁ = 0 :=
      (mul_eq_zero.mp hmvc₁.symm).resolve_right (sub_ne_zero.mpr hminmax.ne')
    exact (hIoo_info c₁ hc₁).2.2 hgc₁
  obtain ⟨c, hc, hcmv⟩ := cauchy_mean_value_of_meanValueProperty h hminmax hcont_f hcont_g
    (fun z hz ↦ (hIoo_info z hz).1) (fun z hz ↦ (hIoo_info z hz).2.1)
  have hfg_eq : f x * orderedDeriv g c = orderedDeriv f c * g x := by
    rcases le_total a x with hle | hle
    · have hpos : f x * orderedDeriv g c = g x * orderedDeriv f c := by
        simpa [min_eq_left hle, max_eq_right hle, hfa, hga] using hcmv
      linarith
    · have hneg : -f x * orderedDeriv g c = -g x * orderedDeriv f c := by
        simpa [min_eq_right hle, max_eq_left hle, hfa, hga] using hcmv
      linarith
  have hgc_ne : orderedDeriv g c ≠ 0 := (hIoo_info c hc).2.2
  have hquot : f x / g x = orderedDeriv f c / orderedDeriv g c :=
    (div_eq_div_iff hgx_ne hgc_ne).mpr hfg_eq
  have hca_pos : 0 < |c - a| := abs_pos.mpr (sub_ne_zero.mpr (hIoo_ne c hc))
  have hca_lt : |c - a| < δ₂ :=
    (hIcc_bound c (Set.Ioo_subset_Icc_self hc)).trans_lt hxd₂
  rw [hquot]
  exact hd₂ c hca_pos hca_lt

/-- Any ordered field satisfying `LeastUpperBoundProperty` satisfies `LHopitalRule`. -/
theorem leastUpperBoundProperty_imp_lHopitalRule
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [TopologicalSpace F] [OrderTopology F]
    (h : LeastUpperBoundProperty F) : LHopitalRule F :=
  meanValueProperty_imp_lHopitalRule (leastUpperBoundProperty_imp_meanValueProperty h)

/-- Any ordered field satisfying `LHopitalRule` satisfies `TaylorPeanoProperty`. -/
theorem lHopitalRule_imp_taylorPeanoProperty
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [TopologicalSpace F] [OrderTopology F]
    (h : LHopitalRule F) : TaylorPeanoProperty F := by
  have hLH := lHopitalRule_iff_continuousAt.mp h
  rw [taylorPeanoProperty_def]
  refine Nat.le_induction (fun f a hf ↦ taylorPeano_one f a hf) (fun n hn ih f a hf ↦ ?_)
  obtain ⟨hf_ev, hdf_n⟩ := (orderedDifferentiableAtN_succ_iff_orderedDeriv hn).mp hf
  have h_ih := ih (orderedDeriv f) a hdf_n
  let F₀ : F → F := fun x ↦
    f x - ∑ k ∈ Finset.range (n + 2), (iteratedOrderedDeriv k f a / (k.factorial : F)) * (x - a) ^ k
  let G₀ : F → F := fun x ↦ (x - a) ^ (n + 1)
  have hF₀_split : ∀ x : F, F₀ x = f x - f a -
      ∑ j ∈ Finset.range (n + 1),
        (iteratedOrderedDeriv (j + 1) f a / ((j + 1).factorial : F)) * (x - a) ^ (j + 1) := by
    intro x
    dsimp only [F₀]
    rw [Finset.sum_range_succ']
    simp [sub_sub, add_comm]
  have hF₀a : F₀ a = 0 := by
    rw [hF₀_split a, sub_self, zero_sub, neg_eq_zero]
    exact Finset.sum_eq_zero fun j _ ↦ by simp
  have hG₀a : G₀ a = 0 := by simp [G₀]
  have hf_diff_a : OrderedDifferentiableAt f a :=
    (orderedDifferentiableAtN_one f a).mp (hf.mono (Nat.le_succ_of_le hn))
  have hsub_cont : Continuous (fun x : F ↦ x - a) := continuous_id.sub continuous_const
  have hF₀_cont : ContinuousAt F₀ a := by
    refine hf_diff_a.continuousAt.sub ?_
    exact continuousAt_finset_sum_aux _ fun k _ ↦
      (continuous_const.mul (hsub_cont.pow k)).continuousAt
  have hG₀_cont : ContinuousAt G₀ a := (hsub_cont.pow (n + 1)).continuousAt
  let Q : F → F := fun x ↦
    orderedDeriv f x - ∑ j ∈ Finset.range (n + 1),
      (iteratedOrderedDeriv j (orderedDeriv f) a / (j.factorial : F)) * (x - a) ^ j
  have hF₀_deriv : ∀ x : F, OrderedDifferentiableAt f x → HasOrderedDerivAt F₀ (Q x) x := by
    intro x hfx
    have hpoly_deriv : ∀ j ∈ Finset.range (n + 1),
        HasOrderedDerivAt
          (fun t ↦ (iteratedOrderedDeriv (j + 1) f a / ((j + 1).factorial : F)) * (t - a) ^ (j + 1))
          ((iteratedOrderedDeriv j (orderedDeriv f) a / (j.factorial : F)) * (x - a) ^ j) x := by
      intro j _
      have hm := (hasOrderedDerivAt_sub_const_pow a (j + 1) x).const_mul
        (iteratedOrderedDeriv (j + 1) f a / ((j + 1).factorial : F))
      convert hm using 1
      rw [iteratedOrderedDeriv_succ' j f, Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
      have hj1 : ((j + 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
      have hjf : (j.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      field_simp [hj1, hjf]
    have hdiff_rhs :=
      ((hfx.hasOrderedDerivAt.sub (hasOrderedDerivAt_const (f a) x)).sub
        (HasOrderedDerivAt.sum hpoly_deriv))
    have hF₀_fun : F₀ = fun t ↦ f t - f a -
        ∑ j ∈ Finset.range (n + 1),
          (iteratedOrderedDeriv (j + 1) f a / ((j + 1).factorial : F)) * (t - a) ^ (j + 1) :=
      funext hF₀_split
    rw [hF₀_fun]
    simpa only [sub_zero] using hdiff_rhs
  have hn1_ne : ((n + 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hG₀_deriv : ∀ x : F, HasOrderedDerivAt G₀ (((n + 1 : ℕ) : F) * (x - a) ^ n) x :=
    fun x ↦ by simpa only [Nat.add_sub_cancel] using hasOrderedDerivAt_sub_const_pow a (n + 1) x
  have hev_diff : ∀ᶠ x in nhdsWithin a {a}ᶜ,
      OrderedDifferentiableAt F₀ x ∧ OrderedDifferentiableAt G₀ x ∧ orderedDeriv G₀ x ≠ 0 := by
    filter_upwards [hf_ev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hfx hxa
    refine ⟨(hF₀_deriv x hfx).orderedDifferentiableAt, (hG₀_deriv x).orderedDifferentiableAt, ?_⟩
    rw [(hG₀_deriv x).orderedDeriv]
    exact mul_ne_zero hn1_ne (pow_ne_zero n (sub_ne_zero.mpr hxa))
  have hquot_lim : Filter.Tendsto (fun x ↦ orderedDeriv F₀ x / orderedDeriv G₀ x)
      (nhdsWithin a {a}ᶜ) (nhds 0) := by
    have hmul_lim : Filter.Tendsto
        (fun x ↦ (1 / ((n + 1 : ℕ) : F)) * ((1 / (x - a) ^ n) * Q x))
        (nhdsWithin a {a}ᶜ) (nhds ((1 / ((n + 1 : ℕ) : F)) * 0)) :=
      tendsto_const_nhds.mul h_ih
    rw [mul_zero] at hmul_lim
    refine hmul_lim.congr' ?_
    filter_upwards [hf_ev.filter_mono nhdsWithin_le_nhds] with x hfx
    rw [(hF₀_deriv x hfx).orderedDeriv, (hG₀_deriv x).orderedDeriv]
    ring
  have hmain := hLH F₀ G₀ a 0 hF₀_cont hG₀_cont hF₀a hG₀a hev_diff hquot_lim
  refine hmain.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x _
  dsimp only [F₀, G₀]
  ring

/-- Any ordered field satisfying `LHopitalRule` satisfies `LimitOfDerivativesProperty`. -/
theorem lHopitalRule_imp_limitOfDerivativesProperty
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [TopologicalSpace F] [OrderTopology F]
    (h : LHopitalRule F) : LimitOfDerivativesProperty F := by
  have hLH := lHopitalRule_iff_continuousAt.mp h
  rw [limitOfDerivativesProperty_def]
  intro f a L hcf hdiff hlim
  let F₀ : F → F := fun x ↦ f x - f a
  let G₀ : F → F := fun x ↦ x - a
  have hF₀_cont : ContinuousAt F₀ a := hcf.sub continuousAt_const
  have hG₀_cont : ContinuousAt G₀ a := continuousAt_id.sub continuousAt_const
  have hF₀a : F₀ a = 0 := sub_self (f a)
  have hG₀a : G₀ a = 0 := sub_self a
  have hF₀_deriv : ∀ x : F, OrderedDifferentiableAt f x →
      HasOrderedDerivAt F₀ (orderedDeriv f x) x := by
    intro x hfx
    simpa only [sub_zero] using hfx.hasOrderedDerivAt.sub (hasOrderedDerivAt_const (f a) x)
  have hev_diff : ∀ᶠ x in nhdsWithin a {a}ᶜ,
      OrderedDifferentiableAt F₀ x ∧ OrderedDifferentiableAt G₀ x ∧ orderedDeriv G₀ x ≠ 0 := by
    filter_upwards [hdiff] with x hfx
    refine ⟨(hF₀_deriv x hfx).orderedDifferentiableAt, orderedDifferentiableAt_sub_const a x, ?_⟩
    rw [orderedDeriv_sub_const]
    exact one_ne_zero
  have hquot_lim : Filter.Tendsto (fun x ↦ orderedDeriv F₀ x / orderedDeriv G₀ x)
      (nhdsWithin a {a}ᶜ) (nhds L) := by
    refine hlim.congr' ?_
    filter_upwards [hdiff] with x hfx
    rw [(hF₀_deriv x hfx).orderedDeriv, orderedDeriv_sub_const, div_one]
  have hslope := hLH F₀ G₀ a L hF₀_cont hG₀_cont hF₀a hG₀a hev_diff hquot_lim
  exact hasOrderedDerivAt_iff_orderedDeriv.mp (hasOrderedDerivAt_iff.mpr hslope)

/-- In every ordered field `F`, if `f` and `g` are differentiable at `a` with `orderedDeriv g a ≠ 0`
and `f a = g a = 0`, then `f x / g x → orderedDeriv f a / orderedDeriv g a` as `x → a` (`x ≠ a`). -/
theorem tendsto_div_of_orderedDifferentiableAt_of_eq_zero
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [TopologicalSpace F] [OrderTopology F]
    {f g : F → F} {a : F}
    (hf : OrderedDifferentiableAt f a) (hg : OrderedDifferentiableAt g a)
    (hga' : orderedDeriv g a ≠ 0) (hfa : f a = 0) (hga : g a = 0) :
    Filter.Tendsto (fun x ↦ f x / g x) (nhdsWithin a {a}ᶜ)
      (nhds (orderedDeriv f a / orderedDeriv g a)) := by
  have hdiv := Filter.Tendsto.div
    (hasOrderedDerivAt_iff.mp hf.hasOrderedDerivAt)
    (hasOrderedDerivAt_iff.mp hg.hasOrderedDerivAt) hga'
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxa : x - a ≠ 0 := sub_ne_zero.mpr hx
  change ((f x - f a) / (x - a)) / ((g x - g a) / (x - a)) = f x / g x
  rw [hfa, hga, sub_zero, sub_zero, div_div_div_cancel_right₀ hxa]

/-- The single-point formulation `LHopitalRuleVerbatim F` holds unconditionally in every ordered
field `F`. -/
theorem lHopitalRuleVerbatim_holds
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [TopologicalSpace F] [OrderTopology F] :
    LHopitalRuleVerbatim F := by
  rw [lHopitalRuleVerbatim_def]
  intro f g a hf hg hga' hfa _ hga
  exact tendsto_div_of_orderedDifferentiableAt_of_eq_zero hf hg hga' hfa hga

/-! ### 5. Classical completeness characterizations for ordered fields -/

private theorem nat_cast_lt_two_pow {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (n : ℕ) : (n : F) < (2 : F) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : (1 : F) ≤ (2 : F) ^ k := one_le_pow₀ (by norm_num : (1 : F) ≤ 2)
    calc
      ((k + 1 : ℕ) : F) = (k : F) + 1 := by push_cast; rfl
      _ < (2 : F) ^ k + (2 : F) ^ k := add_lt_add_of_lt_of_le ih h1
      _ = (2 : F) ^ (k + 1) := by ring

private theorem tendsto_div_two_pow_atTop_nhds_zero
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [TopologicalSpace F] [OrderTopology F] [Archimedean F] (c : F) :
    Filter.Tendsto (fun n : ℕ ↦ c / (2 : F) ^ n) Filter.atTop (nhds 0) := by
  rw [(nhds_basis_abs_sub_lt (0 : F)).tendsto_right_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (|c| / ε)
  refine Filter.eventually_atTop.mpr ⟨max N 1, fun n hn ↦ ?_⟩
  have hnN : N ≤ n := (le_max_left N 1).trans hn
  have hpow_pos : (0 : F) < (2 : F) ^ n := pow_pos (by norm_num : (0 : F) < 2) n
  have hN_lt_pow : (N : F) < (2 : F) ^ n :=
    (Nat.cast_le.mpr hnN).trans_lt (nat_cast_lt_two_pow n)
  change |c / (2 : F) ^ n - 0| < ε
  rw [sub_zero, abs_div, abs_of_pos hpow_pos]
  rcases eq_or_lt_of_le (abs_nonneg c) with hc0 | hc_pos
  · rw [← hc0, zero_div]
    exact hε
  · have hstep : |c| / ε < (2 : F) ^ n := hN.trans hN_lt_pow
    exact (div_lt_iff₀ hpow_pos).mpr ((div_lt_iff₀ hε).mp hstep |>.trans_eq (mul_comm _ _))

private theorem exists_bisection_seq_of_archimedean
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [TopologicalSpace F] [OrderTopology F] [Archimedean F]
    {A : Set F} (hne : A.Nonempty) (hbdd : BddAbove A) :
    ∃ a b : ℕ → F,
      Monotone a ∧
      BddAbove (Set.range a) ∧
      (∀ m n : ℕ, |a m - a n| ≤ (b 0 - a 0) / (2 : F) ^ min m n) ∧
      Filter.Tendsto (fun n ↦ b n - a n) Filter.atTop (nhds 0) ∧
      (∀ L : F, Filter.Tendsto a Filter.atTop (nhds L) → IsLUB A L) := by
  classical
  obtain ⟨a₀, ha₀⟩ := hne
  obtain ⟨b₀, hb₀⟩ := hbdd
  let step : F × F → F × F := fun p ↦
    let mid := (p.1 + p.2) / 2
    if mid ∈ upperBounds A then (p.1, mid) else (mid, p.2)
  let p : ℕ → F × F := fun n ↦ step^[n] (a₀, b₀)
  let a : ℕ → F := fun n ↦ (p n).1
  let b : ℕ → F := fun n ↦ (p n).2
  have hp_succ : ∀ n : ℕ, p (n + 1) = step (p n) := fun n ↦ Function.iterate_succ_apply' step n _
  have hinv : ∀ n : ℕ,
      (∃ y ∈ A, a n ≤ y) ∧ b n ∈ upperBounds A ∧ b n - a n = (b₀ - a₀) / (2 : F) ^ n := by
    intro n
    induction n with
    | zero => exact ⟨⟨a₀, ha₀, le_rfl⟩, hb₀, by simp [a, b, p]⟩
    | succ k ih =>
      obtain ⟨⟨y, hyA, hay⟩, hbk, hlen⟩ := ih
      have hab_step : a (k + 1) = (step (p k)).1 := congrArg Prod.fst (hp_succ k)
      have hbb_step : b (k + 1) = (step (p k)).2 := congrArg Prod.snd (hp_succ k)
      rw [hab_step, hbb_step]
      dsimp only [step]
      split_ifs with hmid
      · refine ⟨⟨y, hyA, hay⟩, hmid, ?_⟩
        change (a k + b k) / 2 - a k = (b₀ - a₀) / (2 : F) ^ (k + 1)
        have h1 : (a k + b k) / 2 - a k = (b k - a k) / 2 := by ring
        rw [h1, hlen, div_div, pow_succ]
      · rw [mem_upperBounds] at hmid
        push Not at hmid
        obtain ⟨y', hy'A, hmid_lt⟩ := hmid
        refine ⟨⟨y', hy'A, hmid_lt.le⟩, hbk, ?_⟩
        change b k - (a k + b k) / 2 = (b₀ - a₀) / (2 : F) ^ (k + 1)
        have h1 : b k - (a k + b k) / 2 = (b k - a k) / 2 := by ring
        rw [h1, hlen, div_div, pow_succ]
  have hab_le : ∀ n : ℕ, a n ≤ b n := by
    intro n
    obtain ⟨⟨y, hyA, hay⟩, hbn, _⟩ := hinv n
    exact hay.trans (hbn hyA)
  have ha_step : ∀ n : ℕ, a n ≤ a (n + 1) := by
    intro n
    have hab_s : a (n + 1) = (step (p n)).1 := congrArg Prod.fst (hp_succ n)
    rw [hab_s]
    dsimp only [step]
    split_ifs
    · exact le_rfl
    · change a n ≤ (a n + b n) / 2
      linarith [hab_le n]
  have hb_step : ∀ n : ℕ, b (n + 1) ≤ b n := by
    intro n
    have hbb_s : b (n + 1) = (step (p n)).2 := congrArg Prod.snd (hp_succ n)
    rw [hbb_s]
    dsimp only [step]
    split_ifs
    · change (a n + b n) / 2 ≤ b n
      linarith [hab_le n]
    · exact le_rfl
  have ha_mono : Monotone a := monotone_nat_of_le_succ ha_step
  have hb_anti : Antitone b := antitone_nat_of_succ_le hb_step
  have ha_bdd : BddAbove (Set.range a) := by
    refine ⟨b 0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hab_le n).trans (hb_anti (Nat.zero_le n))
  have ha_diff : ∀ m n : ℕ, |a m - a n| ≤ (b 0 - a 0) / (2 : F) ^ min m n := by
    intro m n
    have hle_case : ∀ i j : ℕ, i ≤ j → |a j - a i| ≤ (b 0 - a 0) / (2 : F) ^ i := by
      intro i j hij
      rw [abs_of_nonneg (sub_nonneg.mpr (ha_mono hij))]
      have h1 : a j ≤ b i := (hab_le j).trans (hb_anti hij)
      have h2 : a j - a i ≤ b i - a i := sub_le_sub_right h1 (a i)
      have h3 : b i - a i = (b 0 - a 0) / (2 : F) ^ i := (hinv i).2.2
      exact h2.trans_eq h3
    rcases le_total m n with hmn | hnm
    · rw [min_eq_left hmn, abs_sub_comm]
      exact hle_case m n hmn
    · rw [min_eq_right hnm]
      exact hle_case n m hnm
  have hlen_tendsto : Filter.Tendsto (fun n ↦ b n - a n) Filter.atTop (nhds 0) := by
    have hlen_eq : (fun n ↦ b n - a n) = fun n ↦ (b₀ - a₀) / (2 : F) ^ n :=
      funext fun n ↦ (hinv n).2.2
    rw [hlen_eq]
    exact tendsto_div_two_pow_atTop_nhds_zero (b₀ - a₀)
  refine ⟨a, b, ha_mono, ha_bdd, ha_diff, hlen_tendsto, fun L haL ↦ ?_⟩
  have hbL : Filter.Tendsto b Filter.atTop (nhds L) := by
    have hb_eq : b = fun n ↦ a n + (b n - a n) := funext fun n ↦ (add_sub_cancel (a n) (b n)).symm
    rw [hb_eq]
    simpa only [add_zero] using haL.add hlen_tendsto
  refine ⟨fun x hxA ↦ ?_, fun u huA ↦ ?_⟩
  · exact ge_of_tendsto hbL (Filter.Eventually.of_forall fun n ↦ (hinv n).2.1 hxA)
  · refine le_of_tendsto haL (Filter.Eventually.of_forall fun n ↦ ?_)
    obtain ⟨y, hyA, hay⟩ := (hinv n).1
    exact hay.trans (huA hyA)

private theorem archimedean_of_monotoneConvergenceProperty
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [TopologicalSpace F] [OrderTopology F]
    (h : MonotoneConvergenceProperty F) : Archimedean F := by
  rw [monotoneConvergenceProperty_def] at h
  let u : ℕ → F := fun n ↦ -(1 / ((n : F) + 1))
  have hpos : ∀ n : ℕ, (0 : F) < (n : F) + 1 := fun n ↦ by positivity
  have hu_mono : Monotone u := by
    intro m n hmn
    dsimp only [u]
    refine neg_le_neg (one_div_le_one_div_of_le (hpos m) ?_)
    have hcast : (m : F) ≤ (n : F) := Nat.cast_le.mpr hmn
    linarith
  have hu_bdd : BddAbove (Set.range u) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only [u]
    exact neg_nonpos.mpr (one_div_nonneg.mpr (hpos n).le)
  obtain ⟨L, hL⟩ := h u hu_mono hu_bdd
  have hu_le_L : ∀ m : ℕ, u m ≤ L := fun m ↦
    ge_of_tendsto hL (Filter.eventually_atTop.mpr ⟨m, fun n hmn ↦ hu_mono hmn⟩)
  have hL_nonpos : L ≤ 0 :=
    le_of_tendsto hL (Filter.Eventually.of_forall fun n ↦
      neg_nonpos.mpr (one_div_nonneg.mpr (hpos n).le))
  have hL_zero : L = 0 := by
    rcases hL_nonpos.lt_or_eq with hL_neg | hL0
    · exfalso
      have hε : 0 < -L := neg_pos.mpr hL_neg
      have hev := (nhds_basis_abs_sub_lt L).tendsto_right_iff.mp hL (-L) hε
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
      have hdist : |u N - L| < -L := hN N le_rfl
      rw [abs_of_nonpos (sub_nonpos.mpr (hu_le_L N)), neg_sub] at hdist
      have h1 : 1 / ((N : F) + 1) < -2 * L := by
        dsimp only [u] at hdist
        linarith
      let m : ℕ := 2 * N + 2
      have hm_le : -L ≤ 1 / ((m : F) + 1) := by
        have hum := hu_le_L m
        dsimp only [u] at hum
        linarith
      have h2 : -2 * L ≤ 2 / ((m : F) + 1) := by
        have hmul := mul_le_mul_of_nonneg_left hm_le (by norm_num : (0 : F) ≤ 2)
        linarith [show (2 : F) * (1 / ((m : F) + 1)) = 2 / ((m : F) + 1) by ring]
      have h3 : 2 / ((m : F) + 1) ≤ 1 / ((N : F) + 1) := by
        rw [div_le_div_iff₀ (hpos m) (hpos N)]
        dsimp only [m]
        push_cast
        linarith
      linarith
    · exact hL0
  rw [hL_zero] at hL
  rw [archimedean_iff_nat_lt]
  intro x
  rcases le_or_gt x 0 with hx0 | hx_pos
  · exact ⟨1, hx0.trans_lt (by simp)⟩
  · have hev := (nhds_basis_abs_sub_lt (0 : F)).tendsto_right_iff.mp hL
      (1 / x) (one_div_pos.mpr hx_pos)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    have hdist : |u N - 0| < 1 / x := hN N le_rfl
    have habs : |u N - 0| = 1 / ((N : F) + 1) := by
      dsimp only [u]
      rw [sub_zero, abs_neg, abs_of_pos (one_div_pos.mpr (hpos N))]
    rw [habs] at hdist
    have hlt : x < (N : F) + 1 := (one_div_lt_one_div (hpos N) hx_pos).mp hdist
    exact ⟨N + 1, by simpa [Nat.cast_add] using hlt⟩

/-- `MonotoneConvergenceProperty F` holds if and only if `LeastUpperBoundProperty F` holds. -/
theorem monotoneConvergenceProperty_iff_leastUpperBoundProperty
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [TopologicalSpace F] [OrderTopology F] :
    MonotoneConvergenceProperty F ↔ LeastUpperBoundProperty F := by
  constructor
  · intro hMC
    let _ : Archimedean F := archimedean_of_monotoneConvergenceProperty hMC
    rw [leastUpperBoundProperty_iff]
    intro A hne hbdd
    obtain ⟨a, _, ha_mono, ha_bdd, _, _, hLUB⟩ := exists_bisection_seq_of_archimedean hne hbdd
    rw [monotoneConvergenceProperty_def] at hMC
    obtain ⟨L, haL⟩ := hMC a ha_mono ha_bdd
    exact ⟨L, hLUB L haL⟩
  · intro hLUB
    rw [monotoneConvergenceProperty_def]
    intro u hu_mono hu_bdd
    obtain ⟨L, hL⟩ := (leastUpperBoundProperty_iff F).mp hLUB (Set.range u) ⟨u 0, 0, rfl⟩ hu_bdd
    exact ⟨L, tendsto_atTop_isLUB hu_mono hL⟩

/-- `IntermediateValueProperty F` holds if and only if `LeastUpperBoundProperty F` holds. -/
theorem intermediateValueProperty_iff_leastUpperBoundProperty
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [TopologicalSpace F] [OrderTopology F] :
    IntermediateValueProperty F ↔ LeastUpperBoundProperty F := by
  constructor
  · intro hIVP
    by_contra hnot
    obtain ⟨U, a, b, hUo, hUco, hab, haU, hbU⟩ :=
      exists_clopen_cut_of_not_leastUpperBoundProperty hnot
    classical
    let f : F → F := fun x ↦ if x ∈ U then 1 else 0
    have hf_cont : ContinuousOn f (Set.Icc a b) := by
      refine (continuous_iff_continuousAt.mpr fun x ↦ ?_).continuousOn
      by_cases hx : x ∈ U
      · exact (hasOrderedDerivAt_of_isOpen_const hUo hx fun y hy ↦ by simp [f, hx, hy]).continuousAt
      · exact (hasOrderedDerivAt_of_isOpen_const hUco hx fun y (hy : y ∈ Uᶜ) ↦ by
          have hy' : y ∉ U := hy
          simp [f, hx, hy']).continuousAt
    have hfa : f a = 1 := by simp [f, haU]
    have hfb : f b = 0 := by simp [f, hbU]
    have hy : (1 / 2 : F) ∈ Set.uIcc (f a) (f b) := by
      rw [hfa, hfb, Set.uIcc_of_ge zero_le_one]
      exact ⟨by norm_num, by norm_num⟩
    rw [intermediateValueProperty_def] at hIVP
    obtain ⟨c, _, hfc⟩ := hIVP f a b (1 / 2) hab.le hf_cont hy
    by_cases hcU : c ∈ U
    · simp only [f, ite_eq_left hcU] at hfc
      norm_num at hfc
    · simp only [f, ite_eq_right hcU] at hfc
      norm_num at hfc
  · intro hLUB
    obtain ⟨φ⟩ := leastUpperBoundProperty_nonempty_orderRingIso_real hLUB
    rw [intermediateValueProperty_def]
    intro f a b y hab hf hy
    let g : ℝ → ℝ := fun t ↦ φ (f (φ.symm t))
    have hab' : φ a ≤ φ b := (map_le_map_iff φ).mpr hab
    have hg : ContinuousOn g (Set.Icc (φ a) (φ b)) :=
      (continuousOn_Icc_orderRingIso_iff φ).mpr hf
    have hg_uIcc : ContinuousOn g (Set.uIcc (φ a) (φ b)) := by
      rwa [Set.uIcc_of_le hab']
    have hy' : φ y ∈ Set.uIcc (g (φ a)) (g (φ b)) := by
      have hga : g (φ a) = φ (f a) := by simp [g]
      have hgb : g (φ b) = φ (f b) := by simp [g]
      rw [hga, hgb]
      rcases le_total (f a) (f b) with hle | hle
      · rw [Set.uIcc_of_le hle] at hy
        rw [Set.uIcc_of_le ((map_le_map_iff φ).mpr hle)]
        exact ⟨(map_le_map_iff φ).mpr hy.1, (map_le_map_iff φ).mpr hy.2⟩
      · rw [Set.uIcc_of_ge hle] at hy
        rw [Set.uIcc_of_ge ((map_le_map_iff φ).mpr hle)]
        exact ⟨(map_le_map_iff φ).mpr hy.1, (map_le_map_iff φ).mpr hy.2⟩
    obtain ⟨t, ht_uIcc, hgt⟩ := intermediate_value_uIcc hg_uIcc hy'
    rw [Set.uIcc_of_le hab'] at ht_uIcc
    refine ⟨φ.symm t, ⟨φ.toOrderIso.le_symm_apply.mpr ht_uIcc.1,
      φ.toOrderIso.symm_apply_le.mpr ht_uIcc.2⟩, ?_⟩
    exact φ.injective hgt

/-- `ExtremeValueProperty F` holds if and only if `LeastUpperBoundProperty F` holds. -/
theorem extremeValueProperty_iff_leastUpperBoundProperty
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [TopologicalSpace F] [OrderTopology F] :
    ExtremeValueProperty F ↔ LeastUpperBoundProperty F := by
  constructor
  · intro hEVP
    by_contra hnot
    obtain ⟨U, a, b, hUo, hUco, hab, haU, hbU⟩ :=
      exists_clopen_cut_of_not_leastUpperBoundProperty hnot
    classical
    let g : F → F := fun x ↦ if x ∈ U then x else a
    have hg_cont : ContinuousOn g (Set.Icc a b) := by
      refine (continuous_iff_continuousAt.mpr fun x ↦ ?_).continuousOn
      by_cases hx : x ∈ U
      · have heq : g =ᶠ[nhds x] id :=
          Filter.eventually_of_mem (hUo.mem_nhds hx) fun y hy ↦ by simp [g, hy]
        exact continuousAt_id.congr heq.symm
      · have heq : g =ᶠ[nhds x] fun _ ↦ a :=
          Filter.eventually_of_mem (hUco.mem_nhds hx) fun y (hy : y ∈ Uᶜ) ↦ by
            have hy' : y ∉ U := hy
            simp [g, hy']
        exact continuousAt_const.congr heq.symm
    rw [extremeValueProperty_def] at hEVP
    obtain ⟨⟨c, hcIcc, hcmax⟩, _⟩ := hEVP g a b hab.le hg_cont
    have hex_step : ∀ x ∈ U, x < b → ∃ z ∈ U, x < z ∧ z < b := by
      intro x hxU hxb
      obtain ⟨δ, hδ, hball⟩ := eventually_nhds_iff_eps_delta.mp (hUo.mem_nhds hxU)
      let s : F := min (δ / 2) ((b - x) / 2)
      have hs_pos : 0 < s := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hxb))
      have hs_lt_δ : s < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
      have hs_lt_bx : s < b - x := (min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr hxb))
      refine ⟨x + s, hball (x + s) ?_, by linarith, by linarith⟩
      rw [add_sub_cancel_left, abs_of_pos hs_pos]
      exact hs_lt_δ
    obtain ⟨x₁, hx₁U, hax₁, hx₁b⟩ := hex_step a haU hab
    have hx₁_Icc : x₁ ∈ Set.Icc a b := ⟨hax₁.le, hx₁b.le⟩
    have hgx₁ : g x₁ = x₁ := by simp [g, hx₁U]
    have ha_lt_gc : a < g c := hax₁.trans_le (hgx₁ ▸ hcmax x₁ hx₁_Icc)
    have hcU : c ∈ U := by
      by_contra hc_not
      simp only [g, ite_eq_right hc_not] at ha_lt_gc
      exact lt_irrefl a ha_lt_gc
    have hcb : c < b := hcIcc.2.lt_of_ne fun hcb_eq ↦ hbU (hcb_eq ▸ hcU)
    obtain ⟨x₂, hx₂U, hcx₂, hx₂b⟩ := hex_step c hcU hcb
    have hx₂_Icc : x₂ ∈ Set.Icc a b := ⟨hcIcc.1.trans hcx₂.le, hx₂b.le⟩
    have hle := hcmax x₂ hx₂_Icc
    simp only [g, ite_eq_left hx₂U, ite_eq_left hcU] at hle
    exact not_lt_of_ge hle hcx₂
  · intro hLUB
    obtain ⟨φ⟩ := leastUpperBoundProperty_nonempty_orderRingIso_real hLUB
    rw [extremeValueProperty_def]
    intro f a b hab hf
    let g : ℝ → ℝ := fun t ↦ φ (f (φ.symm t))
    have hab' : φ a ≤ φ b := (map_le_map_iff φ).mpr hab
    have hg : ContinuousOn g (Set.Icc (φ a) (φ b)) :=
      (continuousOn_Icc_orderRingIso_iff φ).mpr hf
    have hne : (Set.Icc (φ a) (φ b)).Nonempty := ⟨φ a, Set.left_mem_Icc.mpr hab'⟩
    obtain ⟨cR, hcR, hcmax⟩ := isCompact_Icc.exists_isMaxOn hne hg
    obtain ⟨dR, hdR, hdmin⟩ := isCompact_Icc.exists_isMinOn hne hg
    refine ⟨⟨φ.symm cR, ⟨φ.toOrderIso.le_symm_apply.mpr hcR.1,
        φ.toOrderIso.symm_apply_le.mpr hcR.2⟩, fun x hx ↦ ?_⟩,
      ⟨φ.symm dR, ⟨φ.toOrderIso.le_symm_apply.mpr hdR.1,
        φ.toOrderIso.symm_apply_le.mpr hdR.2⟩, fun x hx ↦ ?_⟩⟩
    · have hxR : φ x ∈ Set.Icc (φ a) (φ b) :=
        ⟨(map_le_map_iff φ).mpr hx.1, (map_le_map_iff φ).mpr hx.2⟩
      have hle : g (φ x) ≤ g cR := hcmax hxR
      simpa [g] using hle
    · have hxR : φ x ∈ Set.Icc (φ a) (φ b) :=
        ⟨(map_le_map_iff φ).mpr hx.1, (map_le_map_iff φ).mpr hx.2⟩
      have hle : g dR ≤ g (φ x) := hdmin hxR
      simpa [g] using hle

/-- The conjunction `ArchimedeanProperty F ∧ CauchyCompleteProperty F` is equivalent to
`LeastUpperBoundProperty F`. -/
theorem archimedeanProperty_and_cauchyCompleteProperty_iff_leastUpperBoundProperty
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [TopologicalSpace F] [OrderTopology F] :
    ArchimedeanProperty F ∧ CauchyCompleteProperty F ↔ LeastUpperBoundProperty F := by
  constructor
  · rintro ⟨hArch, hCauchy⟩
    let _ : Archimedean F := archimedeanProperty_iff_archimedean.mp hArch
    rw [leastUpperBoundProperty_iff]
    intro A hne hbdd
    obtain ⟨a, b, _, _, ha_diff, _, hLUB⟩ := exists_bisection_seq_of_archimedean hne hbdd
    rw [cauchyCompleteProperty_def] at hCauchy
    have ha_cauchy : ∀ ε : F, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → |a m - a n| < ε := by
      intro ε hε
      have hev := (nhds_basis_abs_sub_lt (0 : F)).tendsto_right_iff.mp
        (tendsto_div_two_pow_atTop_nhds_zero (b 0 - a 0)) ε hε
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
      refine ⟨N, fun m n hm hn ↦ ?_⟩
      have hmin : N ≤ min m n := le_min hm hn
      have h1 := ha_diff m n
      have h2 : |(b 0 - a 0) / (2 : F) ^ min m n - 0| < ε := hN (min m n) hmin
      rw [sub_zero] at h2
      exact h1.trans_lt ((le_abs_self _).trans_lt h2)
    obtain ⟨L, haL⟩ := hCauchy a ha_cauchy
    exact ⟨L, hLUB L haL⟩
  · intro hLUB
    obtain ⟨φ⟩ := leastUpperBoundProperty_nonempty_orderRingIso_real hLUB
    refine ⟨?_, ?_⟩
    · rw [archimedeanProperty_iff_archimedean, archimedean_iff_nat_lt]
      intro x
      obtain ⟨n, hn⟩ := exists_nat_gt (φ x)
      refine ⟨n, (map_lt_map_iff φ).mp ?_⟩
      simpa using hn
    · rw [cauchyCompleteProperty_def]
      intro u hu
      let v : ℕ → ℝ := fun n ↦ φ (u n)
      have hφ_abs : ∀ z : F, φ |z| = |φ z| := by
        intro z
        rcases le_total 0 z with hz | hz
        · rw [abs_of_nonneg hz, abs_of_nonneg (by simpa using (map_le_map_iff φ).mpr hz)]
        · rw [abs_of_nonpos hz, abs_of_nonpos (by simpa using (map_le_map_iff φ).mpr hz), map_neg]
      have hv_cauchy : CauchySeq v := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := hu (φ.symm ε) (by simpa using (map_lt_map_iff φ.symm).mpr hε)
        refine ⟨N, fun m hm n hn ↦ ?_⟩
        rw [Real.dist_eq]
        have hlt := hN m n hm hn
        have hmap : |v m - v n| = φ |u m - u n| := by
          dsimp only [v]
          rw [hφ_abs, map_sub]
        rw [hmap]
        exact φ.lt_symm_apply.mp hlt
      obtain ⟨L, hvL⟩ := cauchySeq_tendsto_of_complete hv_cauchy
      let hhomeo : F ≃ₜ ℝ := φ.toOrderIso.toHomeomorph
      have hu_eq : u = fun n ↦ hhomeo.symm (v n) := by
        ext n; change u n = φ.symm (φ (u n)); simp
      rw [hu_eq]
      exact ⟨hhomeo.symm L, hhomeo.symm.continuous.continuousAt.tendsto.comp hvL⟩

/-- The rational field `ℚ` satisfies `ArchimedeanProperty` but not `LeastUpperBoundProperty`. -/
theorem rat_archimedeanProperty_and_not_leastUpperBoundProperty :
    ArchimedeanProperty ℚ ∧ ¬ LeastUpperBoundProperty ℚ := by
  refine ⟨archimedeanProperty_iff_archimedean.mpr inferInstance, fun hLUB ↦ ?_⟩
  obtain ⟨hne, hbdd, hno, _⟩ := rat_remark2_union_not_isOpen
  exact hno ((leastUpperBoundProperty_iff ℚ).mp hLUB remark2CounterexampleSet hne hbdd)

/-- Equipped with its order topology, the formal Laurent series field `Lex (LaurentSeries R)` over
any ordered field `R` satisfies `CauchyCompleteProperty` but not `LeastUpperBoundProperty`. -/
theorem laurentSeries_cauchyCompleteProperty_and_not_leastUpperBoundProperty
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [TopologicalSpace (Lex (LaurentSeries R))] [OrderTopology (Lex (LaurentSeries R))] :
    CauchyCompleteProperty (Lex (LaurentSeries R)) ∧
      ¬ LeastUpperBoundProperty (Lex (LaurentSeries R)) := by
  refine ⟨?_, fun hLUB ↦ not_archimedeanProperty_laurentSeries
    (archimedeanProperty_and_cauchyCompleteProperty_iff_leastUpperBoundProperty.mpr hLUB).1⟩
  rw [cauchyCompleteProperty_def]
  intro u hu
  have hsingle_pos :
      ∀ k : ℤ, (0 : Lex (LaurentSeries R)) < toLex (HahnSeries.single k (1 : R)) := by
    intro k
    refine (HahnSeries.lt_iff _ _).mpr ⟨k, fun j hj ↦ ?_, ?_⟩
    · simp [HahnSeries.coeff_single_of_ne hj.ne]
    · simp
  have hcoeff_zero_of_lt_single :
      ∀ (x : Lex (LaurentSeries R)) (k j : ℤ),
        |x| < toLex (HahnSeries.single (k + 1) (1 : R)) → j ≤ k → (ofLex x).coeff j = 0 := by
    intro x k j hlt hjk
    by_contra hne
    have hord_x : (ofLex x).orderTop ≤ WithTop.some j :=
      HahnSeries.orderTop_le_of_coeff_ne_zero hne
    have hord_s : (ofLex (toLex (HahnSeries.single (k + 1) (1 : R)))).orderTop =
        WithTop.some (k + 1) := by
      simp [HahnSeries.orderTop_single one_ne_zero]
    have hord_lt : (ofLex x).orderTop <
        (ofLex (toLex (HahnSeries.single (k + 1) (1 : R)))).orderTop := by
      rw [hord_s]
      exact hord_x.trans_lt (WithTop.coe_lt_coe.mpr (by omega))
    have habs_lt := HahnSeries.abs_lt_abs_of_orderTop_ofLex hord_lt
    rw [abs_of_pos (hsingle_pos (k + 1))] at habs_lt
    exact lt_asymm hlt habs_lt
  classical
  choose N hN using fun k : ℤ ↦
    hu (toLex (HahnSeries.single (k + 1) (1 : R))) (hsingle_pos (k + 1))
  have hstab : ∀ (k j : ℤ) (m n : ℕ), N k ≤ m → N k ≤ n → j ≤ k →
      (ofLex (u m)).coeff j = (ofLex (u n)).coeff j := by
    intro k j m n hm hn hjk
    have h0 := hcoeff_zero_of_lt_single (u m - u n) k j (hN k m n hm hn) hjk
    simpa [sub_eq_zero] using h0
  let f : ℤ → R := fun k ↦ (ofLex (u (N k))).coeff k
  have hf_bdd : BddBelow (Function.support f) := by
    refine ⟨min 0 (ofLex (u (N 0))).order, fun j hj ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hj0 : j ≤ 0 := (hlt.trans_le (min_le_left _ _)).le
    have hj_ord : j < (ofLex (u (N 0))).order := hlt.trans_le (min_le_right _ _)
    let M : ℕ := max (N j) (N 0)
    have h1 : f j = (ofLex (u M)).coeff j := hstab j j (N j) M le_rfl (le_max_left _ _) le_rfl
    have h2 : (ofLex (u M)).coeff j = (ofLex (u (N 0))).coeff j :=
      hstab 0 j M (N 0) (le_max_right _ _) le_rfl hj0
    have h3 : (ofLex (u (N 0))).coeff j = 0 := HahnSeries.coeff_eq_zero_of_lt_order hj_ord
    exact hj (h1.trans (h2.trans h3))
  let L : Lex (LaurentSeries R) := toLex (HahnSeries.ofSuppBddBelow f hf_bdd)
  refine ⟨L, (nhds_basis_abs_sub_lt L).tendsto_right_iff.mpr fun ε hε ↦ ?_⟩
  have hε_ne : ofLex ε ≠ 0 := by
    intro h0
    exact hε.ne' (ofLex.injective h0)
  let d : ℤ := (ofLex ε).order
  refine Filter.eventually_atTop.mpr ⟨N d, fun m hm ↦ ?_⟩
  change |u m - L| < ε
  rcases eq_or_ne (u m - L) 0 with hzero | hdiff_ne
  · rw [hzero, abs_zero]
    exact hε
  · have hcoeff_vanish : ∀ j ≤ d, (ofLex (u m - L)).coeff j = 0 := by
      intro j hjd
      let M : ℕ := max m (N j)
      have hmM : N d ≤ M := hm.trans (le_max_left _ _)
      have h1 : (ofLex (u m)).coeff j = (ofLex (u M)).coeff j :=
        hstab d j m M hm hmM hjd
      have h2 : (ofLex (u M)).coeff j = f j :=
        hstab j j M (N j) (le_max_right _ _) le_rfl le_rfl
      change (ofLex (u m)).coeff j - f j = 0
      rw [h1, h2, sub_self]
    have hord_eps : (ofLex ε).orderTop = WithTop.some d :=
      (HahnSeries.order_eq_orderTop_of_ne_zero hε_ne).symm
    have hdiff_ne' : ofLex (u m - L) ≠ 0 := fun h0 ↦ hdiff_ne (ofLex.injective h0)
    let r : ℤ := (ofLex (u m - L)).order
    have hr_coeff : (ofLex (u m - L)).coeff r ≠ 0 :=
      HahnSeries.coeff_order_eq_zero.not.mpr hdiff_ne'
    have hd_lt_r : d < r := by
      by_contra hle
      push Not at hle
      exact hr_coeff (hcoeff_vanish r hle)
    have hord_diff : (ofLex (u m - L)).orderTop = WithTop.some r :=
      (HahnSeries.order_eq_orderTop_of_ne_zero hdiff_ne').symm
    have hord_lt : (ofLex ε).orderTop < (ofLex (u m - L)).orderTop := by
      rw [hord_eps, hord_diff]
      exact WithTop.coe_lt_coe.mpr hd_lt_r
    have habs_lt := HahnSeries.abs_lt_abs_of_orderTop_ofLex hord_lt
    rwa [abs_of_pos hε] at habs_lt

/-- Concrete witness (`Lex (LaurentSeries ℝ)` equipped with its order topology) showing that
`CauchyCompleteProperty` alone does not imply `LeastUpperBoundProperty`. -/
theorem exists_cauchyCompleteProperty_and_not_leastUpperBoundProperty :
    ∃ (F : Type) (_ : Field F) (_ : LinearOrder F) (_ : IsStrictOrderedRing F)
      (t : TopologicalSpace F) (_ : @OrderTopology F t _),
      @CauchyCompleteProperty F _ _ t ∧ ¬ LeastUpperBoundProperty F := by
  let t : TopologicalSpace (Lex (LaurentSeries ℝ)) := Preorder.topology (Lex (LaurentSeries ℝ))
  have ht : @OrderTopology (Lex (LaurentSeries ℝ)) t _ := @OrderTopology.mk _ t _ rfl
  exact ⟨Lex (LaurentSeries ℝ), inferInstance, inferInstance, inferInstance, t, ht,
    @laurentSeries_cauchyCompleteProperty_and_not_leastUpperBoundProperty ℝ _ _ _ t ht⟩

end Papers.arxiv_2505_23092

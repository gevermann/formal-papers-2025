module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanglei Song, Berkan Dulek, Sinan Gezici,
   "Optimal Decision Rules for Composite Binary Hypothesis Testing under Neyman-Pearson
   Framework", arXiv:2505.17851, https://arxiv.org/abs/2505.17851. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17851.Defs
public import Papers.arxiv_2505_17851.ExponentialFamily

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.Interval.Set.Infinite
import Papers.arxiv_2505_17851.ProspectConcavity
import Papers.arxiv_2505_17851.SimpleNull
import Papers.arxiv_2505_17851.SimpleNullModels
import Papers.arxiv_2505_17851.StructuralResults

/-!
# Binomial Two-Sided Example and `β = 1` Symmetry (Section IV-C)

This module formalizes Section IV-C of the paper (`arXiv:2505.17851v1`), complementing the
Section IV-B normal example in `SimpleNullNormalExample.lean`, under standard Lean axioms:

1. **Discrete Binomial two-sided rule family**: `binomialTwoSidedRule n ℓ u pₗ pᵤ`, equivalence
   with `twoSidedStatRule (binomialSuffStat n)` (`binomialTwoSidedRule_eq_twoSidedStatRule`),
   closed-form power formula (`powerFun_binomialTwoSidedRule_of_lt`), and general reduction
   (`binomialSimple_exists_binomialTwoSidedRule`,
   `binomialSimple_exists_strict_binomialTwoSidedRule`).
2. **Weighted Lebesgue prospect optimization on `[2/5, 3/5]`**: `binomialSimpleAltPrior` and
   `binomialSimple_lebesgue_exists_binomialTwoSidedRule` reducing the `β`-weighted Lebesgue problem
   over `Θ = [0.4, 0.6]` with `θ₀ = 0.5` to parameters `(ℓ, u, pₗ, pᵤ)`.
3. **Power bound and `β = 1` symmetry (`n = 10, α = 9/100, v = 69/100`)**:
   `binomial_powerFun_le_two_fifths_of_size_nine_hundredths` proves `p(θ; δ) ≤ 2 / 5` on
   `[2/5, 3/5]` for all size-`9/100` rules via weighted AM–GM and Binomial symmetry; combined with
   `strict_symm_improvement_integral_Icc_on` from `ProspectConcavity.lean` and polynomial root
   finiteness (`Polynomial.eq_zero_of_infinite_isRoot`), `binomialSimple_beta_one_symm_optimal`
   establishes reflection symmetry `δ* y = δ* y.rev` for every optimal rule and
   uniqueness/optimality of `(ℓ*, u*, pₗ*, pᵤ*) = (2, 8, 3508 / 4500, 3508 / 4500)`
   (`ℓ* + u* = 10`, `pₗ* = pᵤ* = 877 / 1125`).

## Source correspondence

Corresponds to `arXiv_SongDulekGezici.tex` (`arXiv:2505.17851v1`):
- Section IV-C (`lines 554–605`) — `binomialTwoSidedRule`,
  `binomialTwoSidedRule_eq_twoSidedStatRule`, `powerFun_binomialTwoSidedRule_of_lt`,
  `binomialSimple_exists_binomialTwoSidedRule`, `binomialSimpleAltPrior`,
  `binomialSimple_lebesgue_exists_binomialTwoSidedRule`,
  `binomial_powerFun_le_two_fifths_of_size_nine_hundredths`,
  `binomialSimple_beta_one_symm_optimal`

## Formalization Notes

In Table 2 (`arXiv_SongDulekGezici.tex`, lines 592–593), the `β = 1` column reports slightly
asymmetric numerical boundary weights `p_ℓ* = 0.7799` and `p_u* = 0.7792`, whereas exact symmetry
at `n = 10, α = 0.09` forces `p_ℓ* = p_u* = 877 / 1125 ≈ 0.7796`
(`binomialSimple_beta_one_symm_optimal`).
-/

public section

namespace Papers.arxiv_2505_17851

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Polynomial

/-! ### 1. Binomial Two-Sided Threshold Rules and Section IV-C Reduction -/

section BinomialTwoSided

/-- Discrete two-sided Binomial decision rule `δ̃_{ℓ, u, pₗ, pᵤ}` from Section IV-C
(`lines 567–572`), rejecting with probability `1` outside `[ℓ, u]`, `pᵤ` at `u`, `pₗ` at `ℓ`,
and `0` strictly inside `(ℓ, u)`. -/
def binomialTwoSidedRule (n : ℕ) (ℓ u : Fin (n + 1)) (pₗ pᵤ : ℝ)
    (y : Fin (n + 1)) : ℝ :=
  if u < y ∨ y < ℓ then 1
  else if y = u then pᵤ
  else if y = ℓ then pₗ
  else 0

/-- Unapplied definitional equality for `binomialTwoSidedRule`. -/
theorem binomialTwoSidedRule_def (n : ℕ) (ℓ u : Fin (n + 1)) (pₗ pᵤ : ℝ) :
    binomialTwoSidedRule n ℓ u pₗ pᵤ = fun y : Fin (n + 1) ↦
      if u < y ∨ y < ℓ then 1
      else if y = u then pᵤ
      else if y = ℓ then pₗ
      else 0 := (rfl)

/-- Pointwise evaluation of `binomialTwoSidedRule`. -/
@[simp, grind =] theorem binomialTwoSidedRule_apply (n : ℕ) (ℓ u : Fin (n + 1))
    (pₗ pᵤ : ℝ) (y : Fin (n + 1)) :
    binomialTwoSidedRule n ℓ u pₗ pᵤ y =
      if u < y ∨ y < ℓ then 1
      else if y = u then pᵤ
      else if y = ℓ then pₗ
      else 0 := (rfl)

/-- Any `binomialTwoSidedRule` with boundary weights `pₗ, pᵤ ∈ [0, 1]` is a valid randomized
test. -/
theorem isRandomizedTest_binomialTwoSidedRule (n : ℕ) (ℓ u : Fin (n + 1)) {pₗ pᵤ : ℝ}
    (hpₗ : pₗ ∈ Icc (0 : ℝ) 1) (hpᵤ : pᵤ ∈ Icc (0 : ℝ) 1) :
    IsRandomizedTest (binomialTwoSidedRule n ℓ u pₗ pᵤ) := by
  rw [isRandomizedTest_iff]
  refine ⟨.of_discrete, fun y ↦ ?_⟩
  rw [binomialTwoSidedRule_apply]
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact hpᵤ
  · exact hpₗ
  · exact ⟨le_rfl, zero_le_one⟩

/-- Any two-sided sufficient-statistic rule `twoSidedStatRule (binomialSuffStat n) ℓ' u' γ` of
size `α < 1` under `binomialProbDensity n p₀` reduces pointwise to
`binomialTwoSidedRule n ℓ u pₗ pᵤ` with `ℓ ≤ u` and `pₗ, pᵤ ∈ [0, 1]`. -/
theorem binomialTwoSidedRule_eq_twoSidedStatRule (n : ℕ) {p₀ α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) {ℓ' u' : EReal} {γ : Fin (n + 1) → ℝ}
    (hγ : IsRandomizedTest γ)
    (hsize : powerFun Measure.count (binomialProbDensity n)
      (twoSidedStatRule (binomialSuffStat n) ℓ' u' γ) p₀ = α) :
    ∃ (ℓ u : Fin (n + 1)) (pₗ pᵤ : ℝ),
      ℓ ≤ u ∧ pₗ ∈ Icc (0 : ℝ) 1 ∧ pᵤ ∈ Icc (0 : ℝ) 1 ∧
      twoSidedStatRule (binomialSuffStat n) ℓ' u' γ = binomialTwoSidedRule n ℓ u pₗ pᵤ ∧
      powerFun Measure.count (binomialProbDensity n)
        (binomialTwoSidedRule n ℓ u pₗ pᵤ) p₀ = α := by
  let S : Finset (Fin (n + 1)) := Finset.univ.filter fun y : Fin (n + 1) ↦
    ℓ' ≤ ((y.1 : ℝ) : EReal) ∧ ((y.1 : ℝ) : EReal) ≤ u'
  have hS_ne : S.Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    have hall : ∀ y : Fin (n + 1),
        twoSidedStatRule (binomialSuffStat n) ℓ' u' γ y = 1 := fun y ↦ by
      have hnot : y ∉ S := by rw [h_empty]; simp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_le] at hnot
      rw [twoSidedStatRule_apply, binomialSuffStat_apply]
      by_cases h1 : ((y.1 : ℝ) : EReal) < ℓ'
      · exact ite_eq_left (Or.inr h1)
      · exact ite_eq_left (Or.inl (hnot (not_lt.mp h1)))
    have hpow1 : powerFun Measure.count (binomialProbDensity n)
        (twoSidedStatRule (binomialSuffStat n) ℓ' u' γ) p₀ = 1 := by
      simp_rw [powerFun_apply, hall, one_mul]
      exact integral_binomialProbDensity n p₀
    linarith [hα.2]
  let ℓ : Fin (n + 1) := S.min' hS_ne
  let u : Fin (n + 1) := S.max' hS_ne
  have hℓ_mem : ℓ ∈ S := Finset.min'_mem S hS_ne
  have hu_mem : u ∈ S := Finset.max'_mem S hS_ne
  have hℓu : ℓ ≤ u := Finset.min'_le S u hu_mem
  have hℓ_bounds : ℓ' ≤ ((ℓ.1 : ℝ) : EReal) ∧ ((ℓ.1 : ℝ) : EReal) ≤ u' :=
    (Finset.mem_filter.mp hℓ_mem).2
  have hu_bounds : ℓ' ≤ ((u.1 : ℝ) : EReal) ∧ ((u.1 : ℝ) : EReal) ≤ u' :=
    (Finset.mem_filter.mp hu_mem).2
  let pₗ : ℝ := if ((ℓ.1 : ℝ) : EReal) = ℓ' ∨ ((ℓ.1 : ℝ) : EReal) = u' then γ ℓ else 0
  let pᵤ : ℝ := if ((u.1 : ℝ) : EReal) = ℓ' ∨ ((u.1 : ℝ) : EReal) = u' then γ u else 0
  have hpₗ : pₗ ∈ Icc (0 : ℝ) 1 := by
    dsimp only [pₗ]; split_ifs
    · exact hγ.mem_Icc ℓ
    · exact ⟨le_rfl, zero_le_one⟩
  have hpᵤ : pᵤ ∈ Icc (0 : ℝ) 1 := by
    dsimp only [pᵤ]; split_ifs
    · exact hγ.mem_Icc u
    · exact ⟨le_rfl, zero_le_one⟩
  have heq : twoSidedStatRule (binomialSuffStat n) ℓ' u' γ =
      binomialTwoSidedRule n ℓ u pₗ pᵤ := by
    ext y
    rw [twoSidedStatRule_apply, binomialTwoSidedRule_apply, binomialSuffStat_apply]
    by_cases hy_gt : u < y
    · have hy_out : u' < ((y.1 : ℝ) : EReal) := by
        by_contra hle
        have hle' : ((y.1 : ℝ) : EReal) ≤ u' := not_lt.mp hle
        have hyS : y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hℓ_bounds.1.trans
            (EReal.coe_le_coe_iff.mpr (Nat.cast_le.mpr (hℓu.trans hy_gt.le))), hle'⟩
        exact not_le_of_gt hy_gt (Finset.le_max' S y hyS)
      rw [ite_eq_left (Or.inl hy_out), ite_eq_left (Or.inl hy_gt)]
    · by_cases hy_lt : y < ℓ
      · have hy_out : ((y.1 : ℝ) : EReal) < ℓ' := by
          by_contra hle
          have hle' : ℓ' ≤ ((y.1 : ℝ) : EReal) := not_lt.mp hle
          have hyS : y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle',
            (EReal.coe_le_coe_iff.mpr (Nat.cast_le.mpr (hy_lt.le.trans hℓu))).trans hu_bounds.2⟩
          exact not_le_of_gt hy_lt (Finset.min'_le S y hyS)
        rw [ite_eq_left (Or.inr hy_out), ite_eq_left (Or.inr hy_lt)]
      · have hy_le_u : y ≤ u := not_lt.mp hy_gt
        have hℓ_le_y : ℓ ≤ y := not_lt.mp hy_lt
        have hy_in : ℓ' ≤ ((y.1 : ℝ) : EReal) ∧ ((y.1 : ℝ) : EReal) ≤ u' :=
          ⟨hℓ_bounds.1.trans (EReal.coe_le_coe_iff.mpr (Nat.cast_le.mpr hℓ_le_y)),
            (EReal.coe_le_coe_iff.mpr (Nat.cast_le.mpr hy_le_u)).trans hu_bounds.2⟩
        have hnot_out1 : ¬ (u' < ((y.1 : ℝ) : EReal) ∨ ((y.1 : ℝ) : EReal) < ℓ') :=
          not_or.mpr ⟨not_lt.mpr hy_in.2, not_lt.mpr hy_in.1⟩
        have hnot_out2 : ¬ (u < y ∨ y < ℓ) := not_or.mpr ⟨hy_gt, hy_lt⟩
        rw [ite_eq_right hnot_out1, ite_eq_right hnot_out2]
        by_cases hyu : y = u
        · subst hyu
          rw [ite_eq_left rfl]
        · rw [ite_eq_right hyu]
          by_cases hyℓ : y = ℓ
          · subst hyℓ
            rw [ite_eq_left rfl]
          · rw [ite_eq_right hyℓ]
            have hlt_ℓy : ((ℓ.1 : ℝ) : EReal) < ((y.1 : ℝ) : EReal) :=
              EReal.coe_lt_coe_iff.mpr
                (Nat.cast_lt.mpr (Fin.lt_def.mp (lt_of_le_of_ne hℓ_le_y (Ne.symm hyℓ))))
            have hlt_yu : ((y.1 : ℝ) : EReal) < ((u.1 : ℝ) : EReal) :=
              EReal.coe_lt_coe_iff.mpr
                (Nat.cast_lt.mpr (Fin.lt_def.mp (lt_of_le_of_ne hy_le_u hyu)))
            have hne1 : ((y.1 : ℝ) : EReal) ≠ ℓ' := (hℓ_bounds.1.trans_lt hlt_ℓy).ne'
            have hne2 : ((y.1 : ℝ) : EReal) ≠ u' := (hlt_yu.trans_le hu_bounds.2).ne
            rw [ite_eq_right (not_or.mpr ⟨hne1, hne2⟩)]
  exact ⟨ℓ, u, pₗ, pᵤ, hℓu, hpₗ, hpᵤ, heq, by rwa [← heq]⟩

/-- Closed-form power of `binomialTwoSidedRule n ℓ u pₗ pᵤ` when `ℓ < u`, matching the Section IV-C
sum formula (`lines 575–577`). -/
theorem powerFun_binomialTwoSidedRule_of_lt {n : ℕ} {ℓ u : Fin (n + 1)} (hℓu : ℓ < u)
    (pₗ pᵤ p : ℝ) :
    powerFun Measure.count (binomialProbDensity n) (binomialTwoSidedRule n ℓ u pₗ pᵤ) p =
      (∑ y ∈ Finset.univ.filter (· < ℓ), binomialProbDensity n p y) +
        (∑ y ∈ Finset.univ.filter (u < ·), binomialProbDensity n p y) +
        pₗ * binomialProbDensity n p ℓ + pᵤ * binomialProbDensity n p u := by
  rw [powerFun_apply, MeasureTheory.integral_count]
  let f : Fin (n + 1) → ℝ := fun y ↦ binomialProbDensity n p y
  have hsum_part : ∀ y : Fin (n + 1),
      binomialTwoSidedRule n ℓ u pₗ pᵤ y * f y =
        (if y < ℓ then f y else 0) + (if u < y then f y else 0) +
          (if y = ℓ then pₗ * f ℓ else 0) + (if y = u then pᵤ * f u else 0) := fun y ↦ by
    rw [binomialTwoSidedRule_apply]
    rcases lt_trichotomy y ℓ with hyℓ | rfl | hyℓ
    · have hyu : y < u := hyℓ.trans hℓu
      simp [hyℓ, hyu.not_gt, hyℓ.ne, hyu.ne]
    · simp [hℓu.not_gt, hℓu.ne]
    · rcases lt_trichotomy y u with hyu | rfl | hyu
      · simp [hyℓ.not_gt, hyu.not_gt, hyℓ.ne', hyu.ne]
      · simp [hℓu.not_gt, hℓu.ne']
      · simp [hyℓ.not_gt, hyu, hyu.ne', (hℓu.trans hyu).ne']
  rw [show ∑ y : Fin (n + 1),
      binomialTwoSidedRule n ℓ u pₗ pᵤ y * binomialProbDensity n p y =
      ∑ y : Fin (n + 1), binomialTwoSidedRule n ℓ u pₗ pᵤ y * f y from rfl]
  simp_rw [hsum_part, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, ← Finset.sum_filter]
  dsimp only [f]

/-- When no single outcome carries probability mass `≥ 1 - α`, any size-`α`
`binomialTwoSidedRule` with `ℓ ≤ u` necessarily satisfies strict separation `ℓ < u`. -/
theorem lt_of_powerFun_binomialTwoSidedRule_eq {n : ℕ} {ℓ u : Fin (n + 1)} (hℓu : ℓ ≤ u)
    {pₗ pᵤ p₀ α : ℝ} (hpᵤ : 0 ≤ pᵤ)
    (hmax : ∀ y : Fin (n + 1), binomialProbDensity n p₀ y < 1 - α)
    (hp₀ : p₀ ∈ Icc (0 : ℝ) 1)
    (hsize : powerFun Measure.count (binomialProbDensity n)
      (binomialTwoSidedRule n ℓ u pₗ pᵤ) p₀ = α) :
    ℓ < u := by
  refine lt_of_le_of_ne hℓu fun h_eq ↦ ?_
  subst h_eq
  have h1 : powerFun Measure.count (binomialProbDensity n)
      (binomialTwoSidedRule n ℓ ℓ pₗ pᵤ) p₀ =
      (1 - binomialProbDensity n p₀ ℓ) + pᵤ * binomialProbDensity n p₀ ℓ := by
    have htot := integral_binomialProbDensity n p₀
    rw [MeasureTheory.integral_count] at htot
    rw [powerFun_apply, MeasureTheory.integral_count]
    have hsplit : ∀ y : Fin (n + 1),
        binomialTwoSidedRule n ℓ ℓ pₗ pᵤ y * binomialProbDensity n p₀ y =
          binomialProbDensity n p₀ y +
            (if y = ℓ then (pᵤ - 1) * binomialProbDensity n p₀ ℓ else 0) := fun y ↦ by
      rw [binomialTwoSidedRule_apply]
      rcases eq_or_ne y ℓ with rfl | hy
      · simp; ring
      · have hord : ℓ < y ∨ y < ℓ := lt_or_gt_of_ne hy.symm
        simp [hord, hy]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [htot]; ring
  have hbd : 1 - binomialProbDensity n p₀ ℓ ≤ α := by
    have hm : 0 ≤ pᵤ * binomialProbDensity n p₀ ℓ :=
      mul_nonneg hpᵤ (binomialProbDensity_nonneg hp₀ ℓ)
    linarith
  linarith [hmax ℓ]

private lemma binomialProb_tvCont (n : ℕ) {Θ : Set ℝ} (hΘ_compact : IsCompact Θ)
    (hΘ_sub : Θ ⊆ Ioo (0 : ℝ) 1) :
    IsDensityFamily Measure.count (fun p : Θ ↦ binomialProbDensity n (p : ℝ)) ∧
      HasTVContinuousMutuallyAbsCont Measure.count
        (fun p : Θ ↦ binomialProbDensity n (p : ℝ)) := by
  have : CompactSpace Θ := isCompact_iff_compactSpace.mp hΘ_compact
  let f : Θ → Fin (n + 1) → ℝ := fun p ↦ binomialProbDensity n (p : ℝ)
  have hf : IsDensityFamily Measure.count f := by
    rw [isDensityFamily_iff]
    refine ⟨?_, fun p y ↦ binomialProbDensity_nonneg (Ioo_subset_Icc_self (hΘ_sub p.2)) y,
      fun p ↦ integral_binomialProbDensity n p.1⟩
    have hsum : Function.uncurry f = fun q : Θ × Fin (n + 1) ↦ ∑ k : Fin (n + 1), if q.2 = k then
        (Nat.choose n k.1 : ℝ) * (q.1 : ℝ) ^ k.1 * (1 - (q.1 : ℝ)) ^ (n - k.1) else 0 := by
      ext q; rw [Function.uncurry_apply_pair, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
      exact binomialProbDensity_apply n q.1 q.2
    have hm : Measurable (fun q : Θ × Fin (n + 1) ↦ (q.1 : ℝ)) :=
      measurable_subtype_coe.comp measurable_fst
    rw [hsum]
    exact Finset.measurable_sum Finset.univ fun k _ ↦ Measurable.ite
      (measurable_snd (measurableSet_singleton k))
      ((measurable_const.mul (hm.pow_const k.1)).mul ((measurable_const.sub hm).pow_const _))
      measurable_const
  have hcont := hasTVContinuousMutuallyAbsCont_of_dominated hf
    (Filter.Eventually.of_forall fun y ↦ by simp only [f, binomialProbDensity_apply]; fun_prop)
    (MeasureTheory.Integrable.of_finite :
      Integrable (fun y : Fin (n + 1) ↦ (Nat.choose n y.1 : ℝ)) Measure.count)
    (Filter.Eventually.of_forall fun y p ↦ by
      have hp_mem := Ioo_subset_Icc_self (hΘ_sub p.2)
      rw [abs_of_nonneg (binomialProbDensity_nonneg hp_mem y), binomialProbDensity_apply, mul_assoc]
      have hmul : (p : ℝ) ^ y.1 * (1 - (p : ℝ)) ^ (n - y.1) ≤ 1 := (mul_le_mul
        (pow_le_one₀ hp_mem.1 hp_mem.2) (pow_le_one₀ (sub_nonneg.mpr hp_mem.2)
          (sub_le_self 1 hp_mem.1))
        (pow_nonneg (sub_nonneg.mpr hp_mem.2) _) zero_le_one).trans_eq (mul_one 1)
      exact (mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _)).trans_eq (mul_one _))
    (fun p p' ↦ Filter.Eventually.of_forall fun y ↦ by
      have hpos : ∀ q : Θ, 0 < f q y := fun q ↦ by
        have hq0 := (hΘ_sub q.2).1; have h1q := sub_pos.mpr (hΘ_sub q.2).2
        have hc : (0 : ℝ) < Nat.choose n y.1 :=
          Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp y.2))
        dsimp only [f]; rw [binomialProbDensity_apply]; positivity
      exact ⟨fun h ↦ absurd h (hpos p).ne', fun h ↦ absurd h (hpos p').ne'⟩)
  exact ⟨hf, hcont⟩

/-- General Section IV-C Binomial optimality reduction: on any compact `Θ ⊆ (0, 1)`, an optimal
rule exists of the discrete two-sided form `binomialTwoSidedRule n ℓ u pₗ pᵤ` (`ℓ ≤ u`) of exact
size `α`. -/
theorem binomialSimple_exists_binomialTwoSidedRule (n : ℕ) {Θ : Set ℝ} (hΘ_compact : IsCompact Θ)
    (hΘ_sub : Θ ⊆ Ioo (0 : ℝ) 1) (p₀ : Θ) (Θ₁ : Set Θ) (Λ₁ : Measure Θ₁)
    [IsProbabilityMeasure Λ₁] (hΘ₁_ne : ∀ p ∈ Θ₁, p ≠ p₀) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    {g : ℝ → ℝ} (hg : IsRegularUtility g) (hg_pos : HasPosDerivOnOpenUnit g) :
    ∃ (ℓ u : Fin (n + 1)) (pₗ pᵤ : ℝ),
      ℓ ≤ u ∧ pₗ ∈ Icc (0 : ℝ) 1 ∧ pᵤ ∈ Icc (0 : ℝ) 1 ∧
      IsOptimalSimpleNull Measure.count (fun p : Θ ↦ binomialProbDensity n (p : ℝ))
        p₀ Θ₁ g Λ₁ α (binomialTwoSidedRule n ℓ u pₗ pᵤ) ∧
      powerFun Measure.count (fun p : Θ ↦ binomialProbDensity n (p : ℝ))
        (binomialTwoSidedRule n ℓ u pₗ pᵤ) p₀ = α := by
  obtain ⟨ℓ', u', γ, hγ, _, hopt, hsize⟩ :=
    simpleNull_binomialProb n hΘ_compact hΘ_sub p₀ Θ₁ Λ₁ hΘ₁_ne hα hg hg_pos
  have hsize' : powerFun Measure.count (binomialProbDensity n)
      (twoSidedStatRule (binomialSuffStat n) ℓ' u' γ) (p₀ : ℝ) = α := by
    simpa only [powerFun_apply] using hsize
  obtain ⟨ℓ, u, pₗ, pᵤ, hℓu, hpₗ, hpᵤ, heq, _⟩ :=
    binomialTwoSidedRule_eq_twoSidedStatRule n hα hγ hsize'
  rw [heq] at hopt hsize
  exact ⟨ℓ, u, pₗ, pᵤ, hℓu, hpₗ, hpᵤ, hopt, hsize⟩

/-- Strict-interval Section IV-C Binomial optimality reduction (`ℓ < u` and explicit 4-term size
equation `lines 575–577`) when every Binomial atom mass under `p₀` is strictly less than
`1 - α`. -/
theorem binomialSimple_exists_strict_binomialTwoSidedRule (n : ℕ) {Θ : Set ℝ}
    (hΘ_compact : IsCompact Θ) (hΘ_sub : Θ ⊆ Ioo (0 : ℝ) 1) (p₀ : Θ) (Θ₁ : Set Θ)
    (Λ₁ : Measure Θ₁) [IsProbabilityMeasure Λ₁] (hΘ₁_ne : ∀ p ∈ Θ₁, p ≠ p₀)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hmax : ∀ y : Fin (n + 1), binomialProbDensity n (p₀ : ℝ) y < 1 - α)
    {g : ℝ → ℝ} (hg : IsRegularUtility g) (hg_pos : HasPosDerivOnOpenUnit g) :
    ∃ (ℓ u : Fin (n + 1)) (pₗ pᵤ : ℝ),
      ℓ < u ∧ pₗ ∈ Icc (0 : ℝ) 1 ∧ pᵤ ∈ Icc (0 : ℝ) 1 ∧
      IsOptimalSimpleNull Measure.count (fun p : Θ ↦ binomialProbDensity n (p : ℝ))
        p₀ Θ₁ g Λ₁ α (binomialTwoSidedRule n ℓ u pₗ pᵤ) ∧
      (∑ y ∈ Finset.univ.filter (· < ℓ), binomialProbDensity n (p₀ : ℝ) y) +
        (∑ y ∈ Finset.univ.filter (u < ·), binomialProbDensity n (p₀ : ℝ) y) +
        pₗ * binomialProbDensity n (p₀ : ℝ) ℓ + pᵤ * binomialProbDensity n (p₀ : ℝ) u = α := by
  obtain ⟨ℓ, u, pₗ, pᵤ, hℓu, hpₗ, hpᵤ, hopt, hsize⟩ :=
    binomialSimple_exists_binomialTwoSidedRule n hΘ_compact hΘ_sub p₀ Θ₁ Λ₁ hΘ₁_ne hα hg hg_pos
  have hsize' : powerFun Measure.count (binomialProbDensity n)
      (binomialTwoSidedRule n ℓ u pₗ pᵤ) (p₀ : ℝ) = α := by
    simpa only [powerFun_apply] using hsize
  have hlt := lt_of_powerFun_binomialTwoSidedRule_eq hℓu hpᵤ.1 hmax
    (Ioo_subset_Icc_self (hΘ_sub p₀.2)) hsize'
  refine ⟨ℓ, u, pₗ, pᵤ, hlt, hpₗ, hpᵤ, hopt, ?_⟩
  rwa [← powerFun_binomialTwoSidedRule_of_lt hlt pₗ pᵤ (p₀ : ℝ)]

end BinomialTwoSided

/-! ### 2. Weighted Lebesgue Binomial Optimization on `[2/5, 3/5]` -/

section BinomialLebesgue

/-- Measurable embedding into `Θ₁ = [2/5, 3/5] \ {1/2}` for the Section IV-C weighted Lebesgue
prior. -/
noncomputable def binomialSimpleAltEmbed (x : ℝ) :
    ({θ : Icc (2 / 5 : ℝ) (3 / 5) | θ ≠ ⟨1 / 2, by norm_num, by norm_num⟩} :
      Set (Icc (2 / 5 : ℝ) (3 / 5))) :=
  if hx : x ∈ Ico (2 / 5 : ℝ) (1 / 2) ∪ Ioc (1 / 2 : ℝ) (3 / 5) then
    ⟨⟨x, hx.elim (fun h ↦ ⟨h.1, by linarith [h.2]⟩) (fun h ↦ ⟨by linarith [h.1], h.2⟩)⟩,
      fun hc ↦ hx.elim (fun h ↦ h.2.ne (congrArg Subtype.val hc))
        (fun h ↦ h.1.ne' (congrArg Subtype.val hc))⟩
  else
    ⟨⟨3 / 5, by norm_num, le_rfl⟩, fun hc ↦ by
      have := congrArg Subtype.val hc; norm_num at this⟩

/-- On `[2/5, 1/2) ∪ (1/2, 3/5]`, `binomialSimpleAltEmbed` preserves real coordinates. -/
@[simp] theorem binomialSimpleAltEmbed_coe_of_mem {x : ℝ}
    (hx : x ∈ Ico (2 / 5 : ℝ) (1 / 2) ∪ Ioc (1 / 2 : ℝ) (3 / 5)) :
    ((binomialSimpleAltEmbed x : Icc (2 / 5 : ℝ) (3 / 5)) : ℝ) = x := by
  dsimp only [binomialSimpleAltEmbed]
  split_ifs with h
  · rfl
  · exact absurd hx h

private lemma measurable_binomialSimpleAltEmbed : Measurable binomialSimpleAltEmbed := by
  have hmem : MeasurableSet (Ico (2 / 5 : ℝ) (1 / 2) ∪ Ioc (1 / 2 : ℝ) (3 / 5)) :=
    measurableSet_Ico.union measurableSet_Ioc
  have heq : (fun x : ℝ ↦ ((binomialSimpleAltEmbed x : Icc (2 / 5 : ℝ) (3 / 5)) : ℝ)) =
      fun x ↦ if x ∈ Ico (2 / 5 : ℝ) (1 / 2) ∪ Ioc (1 / 2 : ℝ) (3 / 5) then x else 3 / 5 := by
    ext x; dsimp [binomialSimpleAltEmbed]; split_ifs <;> rfl
  have hcoe : Measurable
      (fun x : ℝ ↦ ((binomialSimpleAltEmbed x : Icc (2 / 5 : ℝ) (3 / 5)) : ℝ)) := by
    rw [heq]; exact Measurable.ite hmem measurable_id measurable_const
  exact (hcoe.subtype_mk).subtype_mk

/-- Normalized `β`-weighted Lebesgue prior on `Θ₁ = [2/5, 1/2) ∪ (1/2, 3/5]` appearing in
Section IV-C (`lines 559–560`). -/
noncomputable def binomialSimpleAltPrior (β : ℝ) :
    Measure ({θ : Icc (2 / 5 : ℝ) (3 / 5) | θ ≠ ⟨1 / 2, by norm_num, by norm_num⟩} :
      Set (Icc (2 / 5 : ℝ) (3 / 5))) :=
  (ENNReal.ofReal (10 / (β + 1)) •
    (ENNReal.ofReal β • volume.restrict (Ico (2 / 5 : ℝ) (1 / 2)) +
      volume.restrict (Ioc (1 / 2 : ℝ) (3 / 5)))).map binomialSimpleAltEmbed

/-- For every `β > 0`, `binomialSimpleAltPrior β` is a probability measure on
`[2/5, 3/5] \ {1/2}`. -/
theorem isProbabilityMeasure_binomialSimpleAltPrior {β : ℝ} (hβ : 0 < β) :
    IsProbabilityMeasure (binomialSimpleAltPrior β) := by
  rw [binomialSimpleAltPrior]
  have hprob : IsProbabilityMeasure
      (ENNReal.ofReal (10 / (β + 1)) •
        (ENNReal.ofReal β • volume.restrict (Ico (2 / 5 : ℝ) (1 / 2)) +
          volume.restrict (Ioc (1 / 2 : ℝ) (3 / 5)))) := by
    rw [isProbabilityMeasure_iff, smul_apply, smul_eq_mul, add_apply, smul_apply, smul_eq_mul,
      Measure.restrict_apply MeasurableSet.univ, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, univ_inter, Real.volume_Ico, Real.volume_Ioc]
    have h1 : (1 / 2 : ℝ) - 2 / 5 = 1 / 10 := by norm_num
    have h2 : (3 / 5 : ℝ) - 1 / 2 = 1 / 10 := by norm_num
    rw [h1, h2, ← ENNReal.ofReal_mul hβ.le,
      ← ENNReal.ofReal_add (by positivity) (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    have hval : 10 / (β + 1) * (β * (1 / 10) + 1 / 10) = 1 := by
      field_simp [show β + 1 ≠ 0 by linarith]
    rw [hval, ENNReal.ofReal_one]
  exact (Measure.isProbabilityMeasure_map_iff
    measurable_binomialSimpleAltEmbed.aemeasurable).mpr hprob

/-- Integration formula for `binomialSimpleAltPrior β`. -/
theorem integral_binomialSimpleAltPrior {β : ℝ} (hβ : 0 < β)
    {ψ : ({θ : Icc (2 / 5 : ℝ) (3 / 5) | θ ≠ ⟨1 / 2, by norm_num, by norm_num⟩} :
      Set (Icc (2 / 5 : ℝ) (3 / 5))) → ℝ}
    (hψ_cont : Continuous ψ) (hψ_bdd : ∃ M : ℝ, ∀ θ, |ψ θ| ≤ M) :
    ∫ θ, ψ θ ∂binomialSimpleAltPrior β =
      (10 / (β + 1)) *
        (β * (∫ x in Ico (2 / 5 : ℝ) (1 / 2), ψ (binomialSimpleAltEmbed x) ∂volume) +
          ∫ x in Ioc (1 / 2 : ℝ) (3 / 5), ψ (binomialSimpleAltEmbed x) ∂volume) := by
  rw [binomialSimpleAltPrior]
  obtain ⟨M, hM⟩ := hψ_bdd
  let μL : Measure ℝ := volume.restrict (Ico (2 / 5 : ℝ) (1 / 2))
  let μR : Measure ℝ := volume.restrict (Ioc (1 / 2 : ℝ) (3 / 5))
  have hμL_fin : IsFiniteMeasure μL :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ico]
        exact ENNReal.ofReal_lt_top⟩
  have hμR_fin : IsFiniteMeasure μR :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc]
        exact ENNReal.ofReal_lt_top⟩
  have hμLβ_fin : IsFiniteMeasure (ENNReal.ofReal β • μL) :=
    ⟨by rw [smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμL_fin.measure_univ_lt_top⟩
  have hint_fn : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν],
      Integrable (fun x ↦ ψ (binomialSimpleAltEmbed x)) ν := fun ν _ ↦
    Integrable.of_bound
      (hψ_cont.measurable.comp measurable_binomialSimpleAltEmbed).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hM _)
  rw [integral_map measurable_binomialSimpleAltEmbed.aemeasurable hψ_cont.aestronglyMeasurable,
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    integral_add_measure (hint_fn (ENNReal.ofReal β • μL)) (hint_fn μR),
    integral_smul_measure, ENNReal.toReal_ofReal hβ.le, smul_eq_mul]

private lemma powerFun_binomial_coe (n : ℕ) (δ : Fin (n + 1) → ℝ)
    (p : Icc (2 / 5 : ℝ) (3 / 5)) :
    powerFun Measure.count (fun η : Icc (2 / 5 : ℝ) (3 / 5) ↦ binomialProbDensity n (η : ℝ))
        δ p =
      powerFun Measure.count (binomialProbDensity n) δ (p : ℝ) := by
  rw [powerFun_apply, powerFun_apply]

private lemma continuous_powerFun_binomial_Icc (n : ℕ) {δ : Fin (n + 1) → ℝ}
    (hδ : IsRandomizedTest δ) :
    Continuous (fun p : Icc (2 / 5 : ℝ) (3 / 5) ↦
      powerFun Measure.count (binomialProbDensity n) δ (p : ℝ)) := by
  obtain ⟨hf, hcont⟩ := binomialProb_tvCont n isCompact_Icc
    (Icc_subset_Ioo (by norm_num : (0 : ℝ) < 2 / 5) (by norm_num : (3 / 5 : ℝ) < 1))
  have heq : (fun p : Icc (2 / 5 : ℝ) (3 / 5) ↦
      powerFun Measure.count (binomialProbDensity n) δ (p : ℝ)) =
      powerFun Measure.count (fun η : Icc (2 / 5 : ℝ) (3 / 5) ↦ binomialProbDensity n (η : ℝ))
        δ :=
    funext fun p ↦ (powerFun_binomial_coe n δ p).symm
  rw [heq]
  exact hf.continuous_powerFun hcont hδ

/-- Reduction of the Section IV-C `β`-weighted Lebesgue Binomial optimization problem
(`lines 557–580`) to `binomialTwoSidedRule n ℓ u pₗ pᵤ` (`ℓ ≤ u`, `pₗ, pᵤ ∈ [0, 1]`). -/
theorem binomialSimple_lebesgue_exists_binomialTwoSidedRule (n : ℕ) {β v α : ℝ} (hβ : 0 < β)
    (hv : 0 < v) (hv' : 1 ≤ v ∨ (1 - v) ^ (2 - v) < v ^ (1 - 2 * v))
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    let θ₀ : Icc (2 / 5 : ℝ) (3 / 5) := ⟨1 / 2, by norm_num, by norm_num⟩
    let Θ₁ : Set (Icc (2 / 5 : ℝ) (3 / 5)) := {θ : Icc (2 / 5 : ℝ) (3 / 5) | θ ≠ θ₀}
    let f : Icc (2 / 5 : ℝ) (3 / 5) → Fin (n + 1) → ℝ := fun p ↦ binomialProbDensity n (p : ℝ)
    let obj : (Fin (n + 1) → ℝ) → ℝ := fun δ ↦
      β * (∫ θ in Ico (2 / 5 : ℝ) (1 / 2),
        prospectWeight v (powerFun Measure.count (binomialProbDensity n) δ θ) ∂volume) +
      ∫ θ in Ioc (1 / 2 : ℝ) (3 / 5),
        prospectWeight v (powerFun Measure.count (binomialProbDensity n) δ θ) ∂volume
    ∃ (ℓ u : Fin (n + 1)) (pₗ pᵤ : ℝ),
      ℓ ≤ u ∧ pₗ ∈ Icc (0 : ℝ) 1 ∧ pᵤ ∈ Icc (0 : ℝ) 1 ∧
      IsOptimalSimpleNull Measure.count f θ₀ Θ₁ (prospectWeight v)
        (binomialSimpleAltPrior β) α (binomialTwoSidedRule n ℓ u pₗ pᵤ) ∧
      powerFun Measure.count (binomialProbDensity n)
        (binomialTwoSidedRule n ℓ u pₗ pᵤ) (1 / 2) = α ∧
      (∀ δ : Fin (n + 1) → ℝ, IsRandomizedTest δ →
        powerFun Measure.count (binomialProbDensity n) δ (1 / 2) ≤ α →
        obj δ ≤ obj (binomialTwoSidedRule n ℓ u pₗ pᵤ)) := by
  intro θ₀ Θ₁ f obj
  have : IsProbabilityMeasure (binomialSimpleAltPrior β) :=
    isProbabilityMeasure_binomialSimpleAltPrior hβ
  have hg_reg := isRegularUtility_prospectWeight hv
  have hg_pos := hasPosDerivOnOpenUnit_prospectWeight hv hv'
  obtain ⟨ℓ, u, pₗ, pᵤ, hℓu, hpₗ, hpᵤ, hopt, hsize⟩ :=
    binomialSimple_exists_binomialTwoSidedRule n isCompact_Icc
      (Icc_subset_Ioo (by norm_num : (0 : ℝ) < 2 / 5) (by norm_num : (3 / 5 : ℝ) < 1))
      θ₀ Θ₁ (binomialSimpleAltPrior β) (fun p hp ↦ hp) hα hg_reg hg_pos
  obtain ⟨hf, _⟩ := binomialProb_tvCont n isCompact_Icc
    (Icc_subset_Ioo (by norm_num : (0 : ℝ) < 2 / 5) (by norm_num : (3 / 5 : ℝ) < 1))
  have hobj_eq : ∀ ψ_δ : Fin (n + 1) → ℝ, IsRandomizedTest ψ_δ →
      ∫ θ : Θ₁, prospectWeight v (powerFun Measure.count (binomialProbDensity n) ψ_δ θ.1)
        ∂binomialSimpleAltPrior β = (10 / (β + 1)) * obj ψ_δ := fun ψ_δ hψ_δ ↦ by
    have hp_cont := continuous_powerFun_binomial_Icc n hψ_δ
    have hω_cont : Continuous (fun θ : Θ₁ ↦
        prospectWeight v (powerFun Measure.count (binomialProbDensity n) ψ_δ θ.1)) :=
      hg_reg.continuousOn.comp_continuous (hp_cont.comp continuous_subtype_val) fun θ ↦ by
        rw [← powerFun_binomial_coe]; exact hf.powerFun_mem_Icc hψ_δ θ.1
    have hω_bdd : ∃ M : ℝ, ∀ θ : Θ₁,
        |prospectWeight v (powerFun Measure.count (binomialProbDensity n) ψ_δ θ.1)| ≤ M := by
      obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
        hg_reg.continuousOn.abs
      exact ⟨|prospectWeight v t₀|, fun θ ↦
        ht₀ (by rw [← powerFun_binomial_coe]; exact hf.powerFun_mem_Icc hψ_δ θ.1)⟩
    rw [integral_binomialSimpleAltPrior hβ hω_cont hω_bdd]
    congr 1
    have hL : (∫ x in Ico (2 / 5 : ℝ) (1 / 2),
        prospectWeight v (powerFun Measure.count (binomialProbDensity n) ψ_δ
          ((binomialSimpleAltEmbed x : Icc (2 / 5 : ℝ) (3 / 5)) : ℝ)) ∂volume) =
        ∫ θ in Ico (2 / 5 : ℝ) (1 / 2),
          prospectWeight v (powerFun Measure.count (binomialProbDensity n) ψ_δ θ) ∂volume := by
      refine setIntegral_congr_fun measurableSet_Ico fun x hx ↦ ?_
      rw [binomialSimpleAltEmbed_coe_of_mem (Or.inl hx)]
    have hR : (∫ x in Ioc (1 / 2 : ℝ) (3 / 5),
        prospectWeight v (powerFun Measure.count (binomialProbDensity n) ψ_δ
          ((binomialSimpleAltEmbed x : Icc (2 / 5 : ℝ) (3 / 5)) : ℝ)) ∂volume) =
        ∫ θ in Ioc (1 / 2 : ℝ) (3 / 5),
          prospectWeight v (powerFun Measure.count (binomialProbDensity n) ψ_δ θ) ∂volume := by
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      rw [binomialSimpleAltEmbed_coe_of_mem (Or.inr hx)]
    rw [hL, hR]
  have hsize' : powerFun Measure.count (binomialProbDensity n)
      (binomialTwoSidedRule n ℓ u pₗ pᵤ) (1 / 2) = α := by
    simpa only [powerFun_binomial_coe] using hsize
  refine ⟨ℓ, u, pₗ, pᵤ, hℓu, hpₗ, hpᵤ, hopt, hsize', fun δ hδ hfeas ↦ ?_⟩
  have hfeas' : powerFun Measure.count f δ θ₀ ≤ α := by
    rwa [powerFun_binomial_coe]
  have hle := (isOptimalSimpleNull_iff.mp hopt).2.2 δ hδ hfeas'
  simp_rw [powerFun_binomial_coe] at hle
  rw [hobj_eq δ hδ,
    hobj_eq (binomialTwoSidedRule n ℓ u pₗ pᵤ)
      (isRandomizedTest_binomialTwoSidedRule n ℓ u hpₗ hpᵤ)] at hle
  exact le_of_mul_le_mul_left hle (by positivity)

end BinomialLebesgue

/-! ### 3. Binomial `n = 10, α = 9/100` Power Bound and `β = 1` Symmetry -/

section BinomialBetaOne

private lemma binomial_pow_le_three_fifths_of_ge_six {k : ℕ} (hk6 : 6 ≤ k) (hk10 : k ≤ 10)
    {p : ℝ} (hp0 : 0 ≤ p) (hp35 : p ≤ 3 / 5) :
    p ^ k * (1 - p) ^ (10 - k) ≤ (3 / 5 : ℝ) ^ k * (2 / 5 : ℝ) ^ (10 - k) := by
  rcases eq_or_lt_of_le hk10 with rfl | hk_lt
  · simp only [Nat.sub_self, pow_zero, mul_one]
    exact pow_le_pow_left₀ hp0 hp35 10
  · have h1p : 0 ≤ 1 - p := by linarith
    have hw1 : (0 : ℝ) ≤ (k : ℝ) / 10 := by positivity
    have hw2 : (0 : ℝ) ≤ ((10 - k : ℕ) : ℝ) / 10 := by positivity
    have hw_sum : (k : ℝ) / 10 + ((10 - k : ℕ) : ℝ) / 10 = 1 := by
      have hcast : ((10 - k : ℕ) : ℝ) = 10 - (k : ℝ) := by rw [Nat.cast_sub hk10]; norm_num
      rw [hcast]; ring
    have ha1 : 0 ≤ (5 / 3 : ℝ) * p := by positivity
    have ha2 : 0 ≤ (5 / 2 : ℝ) * (1 - p) := by positivity
    have hgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 ha1 ha2 hw_sum
    have h_lin : (k : ℝ) / 10 * ((5 / 3 : ℝ) * p) +
        ((10 - k : ℕ) : ℝ) / 10 * ((5 / 2 : ℝ) * (1 - p)) ≤ 1 := by
      have hcast : ((10 - k : ℕ) : ℝ) = 10 - (k : ℝ) := by rw [Nat.cast_sub hk10]; norm_num
      have hk_r : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk6
      rw [hcast]
      have h_id : (k : ℝ) / 10 * ((5 / 3 : ℝ) * p) +
          (10 - (k : ℝ)) / 10 * ((5 / 2 : ℝ) * (1 - p)) =
          1 - (5 * (k : ℝ) - 30) / 12 * (3 / 5 - p) := by ring
      rw [h_id]
      have hrem : 0 ≤ (5 * (k : ℝ) - 30) / 12 * (3 / 5 - p) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    have hrhs_le : ((5 / 3 : ℝ) * p) ^ ((k : ℝ) / 10) *
        ((5 / 2 : ℝ) * (1 - p)) ^ (((10 - k : ℕ) : ℝ) / 10) ≤ 1 := hgm.trans h_lin
    have hpow10 := pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg ha1 _) (Real.rpow_nonneg ha2 _))
      hrhs_le 10
    rw [one_pow, mul_pow, ← Real.rpow_natCast (((5 / 3 : ℝ) * p) ^ ((k : ℝ) / 10)),
      ← Real.rpow_natCast (((5 / 2 : ℝ) * (1 - p)) ^ (((10 - k : ℕ) : ℝ) / 10)),
      ← Real.rpow_mul ha1, ← Real.rpow_mul ha2,
      show (k : ℝ) / 10 * (10 : ℕ) = (k : ℝ) by norm_num,
      show ((10 - k : ℕ) : ℝ) / 10 * (10 : ℕ) = ((10 - k : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast, mul_pow, mul_pow] at hpow10
    have hc_pos : 0 < (3 / 5 : ℝ) ^ k * (2 / 5 : ℝ) ^ (10 - k) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hpow10 hc_pos.le
    rw [mul_one] at h1
    have h_eq1 : (3 / 5 : ℝ) ^ k * (5 / 3 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    have h_eq2 : (2 / 5 : ℝ) ^ (10 - k) * ((5 / 2 : ℝ) ^ (10 - k) * (1 - p) ^ (10 - k)) =
        (1 - p) ^ (10 - k) := by
      rw [← mul_assoc, ← mul_pow, show (2 / 5 : ℝ) * (5 / 2) = 1 by norm_num, one_pow, one_mul]
    have hcancel : (3 / 5 : ℝ) ^ k * (2 / 5 : ℝ) ^ (10 - k) *
        ((5 / 3 : ℝ) ^ k * p ^ k * ((5 / 2 : ℝ) ^ (10 - k) * (1 - p) ^ (10 - k))) =
        p ^ k * (1 - p) ^ (10 - k) := by
      calc (3 / 5 : ℝ) ^ k * (2 / 5 : ℝ) ^ (10 - k) *
          ((5 / 3 : ℝ) ^ k * p ^ k * ((5 / 2 : ℝ) ^ (10 - k) * (1 - p) ^ (10 - k)))
        _ = ((3 / 5 : ℝ) ^ k * (5 / 3) ^ k) * p ^ k *
              ((2 / 5 : ℝ) ^ (10 - k) * ((5 / 2 : ℝ) ^ (10 - k) * (1 - p) ^ (10 - k))) := by
            ring
        _ = p ^ k * (1 - p) ^ (10 - k) := by rw [h_eq1, h_eq2, one_mul]
    rwa [hcancel] at h1

private lemma binomial_pow_le_half_of_le_five {k : ℕ} (hk5 : k ≤ 5) {p : ℝ}
    (hp12 : 1 / 2 ≤ p) (hp1 : p ≤ 1) :
    p ^ k * (1 - p) ^ (10 - k) ≤ (1 / 2 : ℝ) ^ 10 := by
  have hp0 : 0 ≤ p := by linarith
  have h1p : 0 ≤ 1 - p := by linarith
  have h_split : 10 - k = k + (10 - 2 * k) := by omega
  have h_mid : p ^ k * (1 - p) ^ (10 - k) =
      (p * (1 - p)) ^ k * (1 - p) ^ (10 - 2 * k) := by
    rw [h_split, pow_add, mul_pow]; ring
  have hprod : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hpow_a : (p * (1 - p)) ^ k ≤ (1 / 4 : ℝ) ^ k :=
    pow_le_pow_left₀ (mul_nonneg hp0 h1p) hprod k
  have hpow_b : (1 - p) ^ (10 - 2 * k) ≤ (1 / 2 : ℝ) ^ (10 - 2 * k) :=
    pow_le_pow_left₀ h1p (by linarith) (10 - 2 * k)
  have hmul := mul_le_mul hpow_a hpow_b (pow_nonneg h1p _) (pow_nonneg (by norm_num) _)
  rw [← h_mid] at hmul
  have heq : (1 / 4 : ℝ) ^ k * (1 / 2 : ℝ) ^ (10 - 2 * k) = (1 / 2 : ℝ) ^ 10 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_add,
      show 2 * k + (10 - 2 * k) = 10 by omega]
  rwa [heq] at hmul

private lemma binomialProbDensity_ratio_bound_10 {p : ℝ} (hp : p ∈ Icc (1 / 2 : ℝ) (3 / 5))
    (y : Fin 11) :
    let c₇ : ℝ := (2 : ℝ) ^ 10 * (3 / 5 : ℝ) ^ 7 * (2 / 5 : ℝ) ^ 3
    binomialProbDensity 10 p y ≤
      c₇ * binomialProbDensity 10 (1 / 2) y +
        if 8 ≤ y.1 then binomialProbDensity 10 (3 / 5) y -
          c₇ * binomialProbDensity 10 (1 / 2) y else 0 := by
  intro c₇
  have hc7_ge1 : (1 : ℝ) ≤ c₇ := by dsimp [c₇]; norm_num
  have hhalf : ∀ z : Fin 11, binomialProbDensity 10 (1 / 2) z =
      (Nat.choose 10 z.1 : ℝ) * (1 / 2 : ℝ) ^ 10 := fun z ↦ by
    have hz : z.1 ≤ 10 := Nat.lt_succ_iff.mp z.2
    rw [binomialProbDensity_apply, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, mul_assoc,
      ← pow_add, Nat.add_sub_of_le hz]
  have hc7_half : c₇ * binomialProbDensity 10 (1 / 2) y =
      (Nat.choose 10 y.1 : ℝ) * ((3 / 5 : ℝ) ^ 7 * (2 / 5 : ℝ) ^ 3) := by
    rw [hhalf]; dsimp [c₇]; ring
  have hc_nn : (0 : ℝ) ≤ Nat.choose 10 y.1 := Nat.cast_nonneg _
  by_cases hy8 : 8 ≤ y.1
  · rw [ite_eq_left hy8, add_sub_cancel, binomialProbDensity_apply, binomialProbDensity_apply,
      show (1 - (3 / 5 : ℝ)) = 2 / 5 by norm_num, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (binomial_pow_le_three_fifths_of_ge_six (by omega) (Nat.lt_succ_iff.mp y.2)
        (by linarith [hp.1]) hp.2) hc_nn
  · rw [ite_eq_right hy8, add_zero]
    by_cases hy5 : y.1 ≤ 5
    · have h1 : binomialProbDensity 10 p y ≤ binomialProbDensity 10 (1 / 2) y := by
        rw [binomialProbDensity_apply, hhalf, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (binomial_pow_le_half_of_le_five hy5 hp.1 (hp.2.trans (by norm_num))) hc_nn
      have h2 : binomialProbDensity 10 (1 / 2) y ≤ c₇ * binomialProbDensity 10 (1 / 2) y :=
        le_mul_of_one_le_left (binomialProbDensity_nonneg (by norm_num) y) hc7_ge1
      exact h1.trans h2
    · have hy67 : y.1 = 6 ∨ y.1 = 7 := by omega
      rw [binomialProbDensity_apply, hc7_half, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hc_nn
      have h_top : p ^ y.1 * (1 - p) ^ (10 - y.1) ≤
          (3 / 5 : ℝ) ^ y.1 * (2 / 5 : ℝ) ^ (10 - y.1) :=
        binomial_pow_le_three_fifths_of_ge_six (by omega) (Nat.lt_succ_iff.mp y.2)
          (by linarith [hp.1]) hp.2
      rcases hy67 with h6 | h7
      · rw [h6] at h_top ⊢
        exact h_top.trans (by norm_num)
      · rw [h7] at h_top ⊢
        exact h_top

private lemma binomial_upper_np_num_bound :
    let c₇ : ℝ := (2 : ℝ) ^ 10 * (3 / 5 : ℝ) ^ 7 * (2 / 5 : ℝ) ^ 3
    c₇ * (9 / 100 : ℝ) + ∑ y : Fin 11,
      (if 8 ≤ y.1 then binomialProbDensity 10 (3 / 5) y -
        c₇ * binomialProbDensity 10 (1 / 2) y else 0) ≤ 2 / 5 := by
  intro c₇
  dsimp only [c₇]
  norm_num [Fin.sum_univ_succ, binomialProbDensity_apply, Nat.choose]

private lemma powerFun_binomial_symm_arg (n : ℕ) (δ : Fin (n + 1) → ℝ) (p : ℝ) :
    powerFun Measure.count (binomialProbDensity n) (fun y ↦ δ y.rev) p =
      powerFun Measure.count (binomialProbDensity n) δ (1 - p) := by
  rw [powerFun_apply, powerFun_apply, MeasureTheory.integral_count, MeasureTheory.integral_count]
  refine Finset.sum_bij (fun y _ ↦ y.rev) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.rev_injective h)
    (fun b _ ↦ ⟨b.rev, Finset.mem_univ _, Fin.rev_rev b⟩)
    (fun y _ ↦ ?_)
  rw [binomialProbDensity_symm]

/-- Every randomized rule `δ : Fin 11 → ℝ` with `p(1/2; δ) ≤ 9/100` satisfies `p(p; δ) ≤ 2/5`
for all `p ∈ [2/5, 3/5]` under `binomialProbDensity 10`. -/
theorem binomial_powerFun_le_two_fifths_of_size_nine_hundredths {δ : Fin 11 → ℝ}
    (hδ : IsRandomizedTest δ)
    (hsize : powerFun Measure.count (binomialProbDensity 10) δ (1 / 2) ≤ 9 / 100)
    {p : ℝ} (hp : p ∈ Icc (2 / 5 : ℝ) (3 / 5)) :
    powerFun Measure.count (binomialProbDensity 10) δ p ≤ 2 / 5 := by
  let c₇ : ℝ := (2 : ℝ) ^ 10 * (3 / 5 : ℝ) ^ 7 * (2 / 5 : ℝ) ^ 3
  have hpos_half : ∀ {φ : Fin 11 → ℝ}, IsRandomizedTest φ →
      powerFun Measure.count (binomialProbDensity 10) φ (1 / 2) ≤ 9 / 100 →
      ∀ {q : ℝ}, q ∈ Icc (1 / 2 : ℝ) (3 / 5) →
      powerFun Measure.count (binomialProbDensity 10) φ q ≤ 2 / 5 := fun {φ} hφ hφ0 {q} hq ↦ by
    have hpt : ∀ y : Fin 11, φ y * binomialProbDensity 10 q y ≤
        c₇ * (φ y * binomialProbDensity 10 (1 / 2) y) +
          if 8 ≤ y.1 then binomialProbDensity 10 (3 / 5) y -
            c₇ * binomialProbDensity 10 (1 / 2) y else 0 := fun y ↦ by
      have h1 := mul_le_mul_of_nonneg_left (binomialProbDensity_ratio_bound_10 hq y)
        (hφ.nonneg y)
      by_cases hy8 : 8 ≤ y.1
      · rw [ite_eq_left hy8] at h1 ⊢
        have hrem_nn : 0 ≤ binomialProbDensity 10 (3 / 5) y -
            c₇ * binomialProbDensity 10 (1 / 2) y := by
          have hhalf : binomialProbDensity 10 (1 / 2) y =
              (Nat.choose 10 y.1 : ℝ) * (1 / 2 : ℝ) ^ 10 := by
            rw [binomialProbDensity_apply, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, mul_assoc,
              ← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp y.2)]
          rw [binomialProbDensity_apply, hhalf]
          have hy_cases : y.1 = 8 ∨ y.1 = 9 ∨ y.1 = 10 := by omega
          rcases hy_cases with h8 | h9 | h10
          · rw [h8]; dsimp [c₇]; norm_num [Nat.choose]
          · rw [h9]; dsimp [c₇]; norm_num [Nat.choose]
          · rw [h10]; dsimp [c₇]; norm_num [Nat.choose]
        have h2 := mul_le_of_le_one_left hrem_nn (hφ.le_one y)
        linarith
      · rw [ite_eq_right hy8, add_zero] at h1 ⊢; linarith
    rw [powerFun_apply, MeasureTheory.integral_count]
    have hsum := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) ↦ hpt y
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have h0_sum : ∑ y : Fin 11, φ y * binomialProbDensity 10 (1 / 2) y ≤ 9 / 100 := by
      rwa [powerFun_apply, MeasureTheory.integral_count] at hφ0
    have hc7_nn : 0 ≤ c₇ := by dsimp [c₇]; positivity
    have hmul0 := mul_le_mul_of_nonneg_left h0_sum hc7_nn
    linarith [binomial_upper_np_num_bound]
  rcases le_or_gt (1 / 2) p with h12 | h12
  · exact hpos_half hδ hsize ⟨h12, hp.2⟩
  · have hδ_sym : IsRandomizedTest (fun y : Fin 11 ↦ δ y.rev) := by
      rw [isRandomizedTest_iff]
      exact ⟨.of_discrete, fun y ↦ hδ.mem_Icc y.rev⟩
    have h0_sym : powerFun Measure.count (binomialProbDensity 10)
        (fun y : Fin 11 ↦ δ y.rev) (1 / 2) ≤ 9 / 100 := by
      rwa [powerFun_binomial_symm_arg 10 δ (1 / 2), show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    have hq : 1 - p ∈ Icc (1 / 2 : ℝ) (3 / 5) := ⟨by linarith, by linarith [hp.1]⟩
    have hres := hpos_half hδ_sym h0_sym hq
    rwa [powerFun_binomial_symm_arg 10 δ (1 - p), sub_sub_cancel] at hres

private lemma binomial_symm_rule_of_power_eq {n : ℕ} {δ : Fin (n + 1) → ℝ}
    (hsymm : ∀ p ∈ Icc (2 / 5 : ℝ) (3 / 5),
      powerFun Measure.count (binomialProbDensity n) δ p =
        powerFun Measure.count (binomialProbDensity n) δ (1 - p)) :
    ∀ y : Fin (n + 1), δ y = δ y.rev := by
  let d : Fin (n + 1) → ℝ := fun y ↦ δ y - δ y.rev
  let P : ℝ[X] := ∑ y : Fin (n + 1),
    Polynomial.C (d y * (Nat.choose n y.1 : ℝ)) * Polynomial.X ^ y.1
  have hroot : Set.Infinite {t : ℝ | P.IsRoot t} := by
    refine (Set.Icc_infinite (show (2 / 3 : ℝ) < 3 / 2 by norm_num)).mono fun t ht ↦ ?_
    rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def]
    have h1t : 0 < 1 + t := by linarith [ht.1]
    let p : ℝ := t / (1 + t)
    have hp_mem : p ∈ Icc (2 / 5 : ℝ) (3 / 5) := by
      refine ⟨?_, ?_⟩
      · rw [le_div_iff₀ h1t]; linarith [ht.1]
      · rw [div_le_iff₀ h1t]; linarith [ht.2]
    have hp_symm := hsymm p hp_mem
    rw [← powerFun_binomial_symm_arg n δ p, powerFun_apply, powerFun_apply,
      MeasureTheory.integral_count, MeasureTheory.integral_count] at hp_symm
    have hsum0 : ∑ y : Fin (n + 1), d y * binomialProbDensity n p y = 0 := by
      have hsub : ∀ y : Fin (n + 1),
          d y * binomialProbDensity n p y =
            δ y * binomialProbDensity n p y - δ y.rev * binomialProbDensity n p y :=
        fun y ↦ by dsimp [d]; ring
      simp_rw [hsub, Finset.sum_sub_distrib, hp_symm, sub_self]
    have h1p : 1 - p = 1 / (1 + t) := by dsimp [p]; field_simp [h1t.ne']; ring
    have hpt : p = t * (1 - p) := by rw [h1p]; dsimp [p]; ring
    have heval : P.eval t = (1 + t) ^ n * ∑ y : Fin (n + 1), d y * binomialProbDensity n p y := by
      have heval_sum : P.eval t =
          ∑ y : Fin (n + 1), d y * ((Nat.choose n y.1 : ℝ) * t ^ y.1) := by
        dsimp only [P]
        rw [show ∀ Q : ℝ[X], Q.eval t = Polynomial.evalRingHom t Q from fun _ ↦ rfl, map_sum]
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, mul_assoc]
      rw [heval_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hy_le : y.1 ≤ n := Nat.lt_succ_iff.mp y.2
      rw [binomialProbDensity_apply, h1p, show p = t * (1 / (1 + t)) by rw [← h1p]; exact hpt,
        mul_pow]
      have hpow_tot : ((1 : ℝ) / (1 + t)) ^ y.1 * ((1 : ℝ) / (1 + t)) ^ (n - y.1) =
          (1 / (1 + t)) ^ n := by
        rw [← pow_add, Nat.add_sub_of_le hy_le]
      calc d y * ((Nat.choose n y.1 : ℝ) * t ^ y.1)
        _ = (1 + t) ^ n * (d y * ((Nat.choose n y.1 : ℝ) *
              (t ^ y.1 * (1 / (1 + t)) ^ n))) := by
            rw [one_div, inv_pow]
            have hpow0 : (1 + t) ^ n ≠ 0 := pow_ne_zero n h1t.ne'
            field_simp [hpow0]
        _ = (1 + t) ^ n * (d y * ((Nat.choose n y.1 : ℝ) *
              (t ^ y.1 * ((1 / (1 + t)) ^ y.1 * (1 / (1 + t)) ^ (n - y.1))))) := by
            rw [hpow_tot]
        _ = (1 + t) ^ n * (d y * ((Nat.choose n y.1 : ℝ) *
              (t ^ y.1 * (1 / (1 + t)) ^ y.1) * (1 / (1 + t)) ^ (n - y.1))) := by
            ring
    rw [heval, hsum0, mul_zero]
  have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P hroot
  intro y
  have hcoeff := congrArg (fun Q : ℝ[X] ↦ Q.coeff y.1) hP0
  dsimp only [P] at hcoeff
  rw [show ∀ Q : ℝ[X], Q.coeff y.1 = Polynomial.lcoeff ℝ y.1 Q from fun _ ↦ rfl,
    map_sum] at hcoeff
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero]
    at hcoeff
  have h_only : ∑ x : Fin (n + 1),
      (if y.1 = x.1 then d x * (Nat.choose n x.1 : ℝ) else 0) =
      d y * (Nat.choose n y.1 : ℝ) := by
    rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hne; exact ite_eq_right (Fin.val_ne_of_ne hne).symm
    · intro hmem; exact absurd (Finset.mem_univ y) hmem
  rw [h_only] at hcoeff
  have hc_pos : (Nat.choose n y.1 : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp y.2))).ne'
  exact sub_eq_zero.mp (mul_eq_zero.mp hcoeff |>.resolve_right hc_pos)

private lemma binomial_ten_unique_params {ℓ u : Fin 11} (hℓu : ℓ ≤ u) {pₗ pᵤ : ℝ}
    (hpₗ : pₗ ∈ Icc (0 : ℝ) 1) (hpᵤ : pᵤ ∈ Icc (0 : ℝ) 1)
    (hsymm : ∀ y : Fin 11,
      binomialTwoSidedRule 10 ℓ u pₗ pᵤ y = binomialTwoSidedRule 10 ℓ u pₗ pᵤ y.rev)
    (hsize : powerFun Measure.count (binomialProbDensity 10)
      (binomialTwoSidedRule 10 ℓ u pₗ pᵤ) (1 / 2) = 9 / 100) :
    ℓ = 2 ∧ u = 8 ∧ pₗ = 3508 / 4500 ∧ pᵤ = 3508 / 4500 := by
  let δ : Fin 11 → ℝ := binomialTwoSidedRule 10 ℓ u pₗ pᵤ
  have hδ := isRandomizedTest_binomialTwoSidedRule 10 ℓ u hpₗ hpᵤ
  have h0_rev : δ 10 = δ 0 := by
    rw [show (10 : Fin 11) = (0 : Fin 11).rev by decide]; exact (hsymm 0).symm
  have h1_rev : δ 9 = δ 1 := by
    rw [show (9 : Fin 11) = (1 : Fin 11).rev by decide]; exact (hsymm 1).symm
  have h2_rev : δ 8 = δ 2 := by
    rw [show (8 : Fin 11) = (2 : Fin 11).rev by decide]; exact (hsymm 2).symm
  have hsum_eq : (2 * δ 0 + 20 * δ 1 + 90 * δ 2 + 240 * δ 3 + 420 * δ 4 + 252 * δ 5) / 1024 =
      9 / 100 := by
    rw [powerFun_apply, MeasureTheory.integral_count] at hsize
    have h11 : ∑ y : Fin 11, δ y * binomialProbDensity 10 (1 / 2) y =
        (δ 0 + 10 * δ 1 + 45 * δ 2 + 120 * δ 3 + 210 * δ 4 + 252 * δ 5 +
          210 * δ 6 + 120 * δ 7 + 45 * δ 8 + 10 * δ 9 + δ 10) / 1024 := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, binomialProbDensity_apply]
      norm_num [Nat.choose]
      ring
    have h6_rev : δ 6 = δ 4 := by
      rw [show (6 : Fin 11) = (4 : Fin 11).rev by decide]; exact (hsymm 4).symm
    have h7_rev : δ 7 = δ 3 := by
      rw [show (7 : Fin 11) = (3 : Fin 11).rev by decide]; exact (hsymm 3).symm
    rw [h11, h0_rev, h1_rev, h2_rev, h6_rev, h7_rev] at hsize
    linarith
  have hℓ_le2 : ℓ ≤ 2 := by
    by_contra hgt
    have hlt2 : (2 : Fin 11) < ℓ := not_le.mp hgt
    have h0 : δ 0 = 1 := by simp [δ, binomialTwoSidedRule_apply, (by omega : (0 : Fin 11) < ℓ)]
    have h1 : δ 1 = 1 := by simp [δ, binomialTwoSidedRule_apply, (by omega : (1 : Fin 11) < ℓ)]
    have h2 : δ 2 = 1 := by simp [δ, binomialTwoSidedRule_apply, hlt2]
    linarith [hδ.nonneg 3, hδ.nonneg 4, hδ.nonneg 5]
  have h8_le_u : 8 ≤ u := by
    by_contra hlt
    have hgt8 : u < 8 := not_le.mp hlt
    have h8 : δ 8 = 1 := by simp [δ, binomialTwoSidedRule_apply, hgt8]
    have h9 : δ 9 = 1 := by simp [δ, binomialTwoSidedRule_apply, (by omega : u < 9)]
    have h10 : δ 10 = 1 := by simp [δ, binomialTwoSidedRule_apply, (by omega : u < 10)]
    linarith [hδ.nonneg 3, hδ.nonneg 4, hδ.nonneg 5]
  have h_mid : δ 3 = 0 ∧ δ 4 = 0 ∧ δ 5 = 0 := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [δ]
      rw [binomialTwoSidedRule_apply, ite_eq_right (by omega : ¬ (u < 3 ∨ 3 < ℓ)),
        ite_eq_right (by omega : (3 : Fin 11) ≠ u), ite_eq_right (by omega : (3 : Fin 11) ≠ ℓ)]
    · dsimp only [δ]
      rw [binomialTwoSidedRule_apply, ite_eq_right (by omega : ¬ (u < 4 ∨ 4 < ℓ)),
        ite_eq_right (by omega : (4 : Fin 11) ≠ u), ite_eq_right (by omega : (4 : Fin 11) ≠ ℓ)]
    · dsimp only [δ]
      rw [binomialTwoSidedRule_apply, ite_eq_right (by omega : ¬ (u < 5 ∨ 5 < ℓ)),
        ite_eq_right (by omega : (5 : Fin 11) ≠ u), ite_eq_right (by omega : (5 : Fin 11) ≠ ℓ)]
  have hℓ_eq2 : ℓ = 2 := by
    refine le_antisymm hℓ_le2 (not_lt.mp fun hlt2 ↦ ?_)
    have h2_0 : δ 2 = 0 := by
      dsimp only [δ]
      rw [binomialTwoSidedRule_apply, ite_eq_right (by omega : ¬ (u < 2 ∨ 2 < ℓ)),
        ite_eq_right (by omega : (2 : Fin 11) ≠ u), ite_eq_right hlt2.ne']
    rw [h2_0, h_mid.1, h_mid.2.1, h_mid.2.2] at hsum_eq
    linarith [hδ.le_one 0, hδ.le_one 1]
  have hu_eq8 : u = 8 := by
    refine le_antisymm (not_lt.mp fun hgt8 ↦ ?_) h8_le_u
    have h8_0 : δ 8 = 0 := by
      dsimp only [δ]
      rw [binomialTwoSidedRule_apply, ite_eq_right (by omega : ¬ (u < 8 ∨ 8 < ℓ)),
        ite_eq_right hgt8.ne, ite_eq_right (by omega : (8 : Fin 11) ≠ ℓ)]
    have h2_0 : δ 2 = 0 := by linarith
    rw [h2_0, h_mid.1, h_mid.2.1, h_mid.2.2] at hsum_eq
    linarith [hδ.le_one 0, hδ.le_one 1]
  subst hℓ_eq2 hu_eq8
  have h0_1 : δ 0 = 1 := by simp [δ, binomialTwoSidedRule_apply]
  have h1_1 : δ 1 = 1 := by simp [δ, binomialTwoSidedRule_apply]
  have h2_val : δ 2 = pₗ := by simp [δ, binomialTwoSidedRule_apply]
  have h8_val : δ 8 = pᵤ := by simp [δ, binomialTwoSidedRule_apply]
  have hp_eq : pₗ = pᵤ := by linarith [h2_rev, h2_val, h8_val]
  rw [h0_1, h1_1, h2_val, h_mid.1, h_mid.2.1, h_mid.2.2] at hsum_eq
  have hp_val : pₗ = 3508 / 4500 := by linarith
  exact ⟨rfl, rfl, hp_val, hp_eq.symm.trans hp_val⟩

/-- **Section IV-C `β = 1` Symmetry and Uniqueness (`arXiv_SongDulekGezici.tex`, lines 581–596)**:
for `n = 10`, `α = 9 / 100`, `v = 69 / 100`, and `β = 1`, with `ℓStar = 2`, `uStar = 8`, and
`pStar = 3508 / 4500 = 877 / 1125`:
1. `binomialTwoSidedRule 10 2 8 (3508 / 4500) (3508 / 4500)` is optimal of exact size `9 / 100`.
2. Every optimal rule `δStar` has symmetric power `p(p; δStar) = p(1 - p; δStar)` on
   `[2/5, 3/5]` and reflection symmetry `δStar y = δStar y.rev` for all `y : Fin 11`.
3. `(2, 8, 3508 / 4500, 3508 / 4500)` (`ℓ* + u* = 10`, `p_ℓ* = p_u* = 877 / 1125`) is the unique
   optimal rule in the `binomialTwoSidedRule 10 ℓ u pₗ pᵤ` (`ℓ ≤ u`, `pₗ, pᵤ ∈ [0, 1]`) family. -/
theorem binomialSimple_beta_one_symm_optimal :
    let θ₀ : Icc (2 / 5 : ℝ) (3 / 5) := ⟨1 / 2, by norm_num, by norm_num⟩
    let Θ₁ : Set (Icc (2 / 5 : ℝ) (3 / 5)) := {θ : Icc (2 / 5 : ℝ) (3 / 5) | θ ≠ θ₀}
    let f : Icc (2 / 5 : ℝ) (3 / 5) → Fin 11 → ℝ := fun p ↦ binomialProbDensity 10 (p : ℝ)
    let obj : (Fin 11 → ℝ) → ℝ := fun δ ↦
      (∫ θ in Ico (2 / 5 : ℝ) (1 / 2),
        prospectWeight (69 / 100) (powerFun Measure.count (binomialProbDensity 10) δ θ) ∂volume) +
      ∫ θ in Ioc (1 / 2 : ℝ) (3 / 5),
        prospectWeight (69 / 100) (powerFun Measure.count (binomialProbDensity 10) δ θ) ∂volume
    let ℓStar : Fin 11 := 2
    let uStar : Fin 11 := 8
    let pStar : ℝ := 3508 / 4500
    pStar ∈ Icc (0 : ℝ) 1 ∧ ℓStar < uStar ∧
      IsOptimalSimpleNull Measure.count f θ₀ Θ₁ (prospectWeight (69 / 100))
        (binomialSimpleAltPrior 1) (9 / 100)
        (binomialTwoSidedRule 10 ℓStar uStar pStar pStar) ∧
      powerFun Measure.count (binomialProbDensity 10)
        (binomialTwoSidedRule 10 ℓStar uStar pStar pStar) (1 / 2) = 9 / 100 ∧
      (∀ δ : Fin 11 → ℝ, IsRandomizedTest δ →
        powerFun Measure.count (binomialProbDensity 10) δ (1 / 2) ≤ 9 / 100 →
        obj δ ≤ obj (binomialTwoSidedRule 10 ℓStar uStar pStar pStar)) ∧
      (∀ δStar : Fin 11 → ℝ, IsOptimalSimpleNull Measure.count f θ₀ Θ₁
          (prospectWeight (69 / 100)) (binomialSimpleAltPrior 1) (9 / 100) δStar →
        (∀ p ∈ Icc (2 / 5 : ℝ) (3 / 5),
          powerFun Measure.count (binomialProbDensity 10) δStar p =
            powerFun Measure.count (binomialProbDensity 10) δStar (1 - p)) ∧
        ∀ y : Fin 11, δStar y = δStar y.rev) ∧
      (∀ (ℓ u : Fin 11) (pₗ pᵤ : ℝ), ℓ ≤ u → pₗ ∈ Icc (0 : ℝ) 1 → pᵤ ∈ Icc (0 : ℝ) 1 →
        IsOptimalSimpleNull Measure.count f θ₀ Θ₁ (prospectWeight (69 / 100))
          (binomialSimpleAltPrior 1) (9 / 100) (binomialTwoSidedRule 10 ℓ u pₗ pᵤ) →
        ℓ = ℓStar ∧ u = uStar ∧ pₗ = pStar ∧ pᵤ = pStar) := by
  intro θ₀ Θ₁ f obj ℓStar uStar pStar
  have hpStar : pStar ∈ Icc (0 : ℝ) 1 := by dsimp [pStar]; constructor <;> norm_num
  have hℓuStar : ℓStar < uStar := by dsimp [ℓStar, uStar]; decide
  have : IsProbabilityMeasure (binomialSimpleAltPrior 1) :=
    isProbabilityMeasure_binomialSimpleAltPrior one_pos
  have hv_pos : (0 : ℝ) < 69 / 100 := by norm_num
  have hg_reg := isRegularUtility_prospectWeight hv_pos
  have hg_pos := hasPosDerivOnOpenUnit_prospectWeight_of_half_le
    (by norm_num : (1 / 2 : ℝ) ≤ 69 / 100)
  obtain ⟨hf, hcont⟩ := binomialProb_tvCont 10 isCompact_Icc
    (Icc_subset_Ioo (by norm_num : (0 : ℝ) < 2 / 5) (by norm_num : (3 / 5 : ℝ) < 1))
  have hobj_eq : ∀ ψ_δ : Fin 11 → ℝ, IsRandomizedTest ψ_δ →
      ∫ θ : Θ₁, prospectWeight (69 / 100) (powerFun Measure.count f ψ_δ θ.1)
        ∂binomialSimpleAltPrior 1 = 5 * obj ψ_δ := fun ψ_δ hψ_δ ↦ by
    have hp_cont := continuous_powerFun_binomial_Icc 10 hψ_δ
    have hω_cont : Continuous (fun θ : Θ₁ ↦
        prospectWeight (69 / 100) (powerFun Measure.count f ψ_δ θ.1)) :=
      hg_reg.continuousOn.comp_continuous
        (by
          dsimp only [f]; simp_rw [powerFun_binomial_coe]
          exact hp_cont.comp continuous_subtype_val)
        fun θ ↦ hf.powerFun_mem_Icc hψ_δ θ.1
    have hω_bdd : ∃ M : ℝ, ∀ θ : Θ₁,
        |prospectWeight (69 / 100) (powerFun Measure.count f ψ_δ θ.1)| ≤ M := by
      obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
        hg_reg.continuousOn.abs
      exact ⟨|prospectWeight (69 / 100) t₀|, fun θ ↦ ht₀ (hf.powerFun_mem_Icc hψ_δ θ.1)⟩
    rw [integral_binomialSimpleAltPrior one_pos hω_cont hω_bdd]
    rw [show (10 : ℝ) / (1 + 1) = 5 by norm_num, one_mul]
    congr 1
    have hL : (∫ x in Ico (2 / 5 : ℝ) (1 / 2),
        prospectWeight (69 / 100) (powerFun Measure.count f ψ_δ
          (binomialSimpleAltEmbed x)) ∂volume) =
        ∫ θ in Ico (2 / 5 : ℝ) (1 / 2),
          prospectWeight (69 / 100) (powerFun Measure.count (binomialProbDensity 10) ψ_δ θ)
          ∂volume := by
      refine setIntegral_congr_fun measurableSet_Ico fun x hx ↦ ?_
      rw [powerFun_binomial_coe, binomialSimpleAltEmbed_coe_of_mem (Or.inl hx)]
    have hR : (∫ x in Ioc (1 / 2 : ℝ) (3 / 5),
        prospectWeight (69 / 100) (powerFun Measure.count f ψ_δ
          (binomialSimpleAltEmbed x)) ∂volume) =
        ∫ θ in Ioc (1 / 2 : ℝ) (3 / 5),
          prospectWeight (69 / 100) (powerFun Measure.count (binomialProbDensity 10) ψ_δ θ)
          ∂volume := by
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      rw [powerFun_binomial_coe, binomialSimpleAltEmbed_coe_of_mem (Or.inr hx)]
    rw [hL, hR]
  have hsymm_all : ∀ δStar : Fin 11 → ℝ, IsOptimalSimpleNull Measure.count f θ₀ Θ₁
      (prospectWeight (69 / 100)) (binomialSimpleAltPrior 1) (9 / 100) δStar →
      (∀ p ∈ Icc (2 / 5 : ℝ) (3 / 5),
        powerFun Measure.count (binomialProbDensity 10) δStar p =
          powerFun Measure.count (binomialProbDensity 10) δStar (1 - p)) ∧
      ∀ y : Fin 11, δStar y = δStar y.rev := by
    intro δStar hopt
    obtain ⟨hδ, hfeas0, hmax⟩ := isOptimalSimpleNull_iff.mp hopt
    have hfeas0' : powerFun Measure.count (binomialProbDensity 10) δStar (1 / 2) ≤ 9 / 100 := by
      dsimp only [f, θ₀] at hfeas0
      rwa [powerFun_binomial_coe] at hfeas0
    let δSym : Fin 11 → ℝ := fun y ↦ (δStar y + δStar y.rev) / 2
    have hδSym : IsRandomizedTest δSym := by
      rw [isRandomizedTest_iff]
      refine ⟨.of_discrete, fun y ↦ ?_⟩
      have h1 := hδ.mem_Icc y; have h2 := hδ.mem_Icc y.rev
      dsimp only [δSym]
      exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
    have hpSym : ∀ p : ℝ, powerFun Measure.count (binomialProbDensity 10) δSym p =
        (powerFun Measure.count (binomialProbDensity 10) δStar p +
          powerFun Measure.count (binomialProbDensity 10) δStar (1 - p)) / 2 := fun p ↦ by
      rw [← powerFun_binomial_symm_arg 10 δStar p, powerFun_apply, powerFun_apply, powerFun_apply,
        MeasureTheory.integral_count, MeasureTheory.integral_count, MeasureTheory.integral_count]
      simp_rw [show ∀ y : Fin 11,
          δSym y * binomialProbDensity 10 p y =
            (δStar y * binomialProbDensity 10 p y +
              δStar y.rev * binomialProbDensity 10 p y) / 2 from fun y ↦ by dsimp [δSym]; ring,
        ← Finset.sum_div, Finset.sum_add_distrib]
    have hfeas_sym : powerFun Measure.count f δSym θ₀ ≤ 9 / 100 := by
      rw [powerFun_binomial_coe, show (θ₀ : ℝ) = 1 / 2 from rfl, hpSym (1 / 2),
        show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      linarith
    have hle_opt := hmax δSym hδSym hfeas_sym
    rw [hobj_eq δSym hδSym, hobj_eq δStar hδ] at hle_opt
    have hle_obj : obj δSym ≤ obj δStar := le_of_mul_le_mul_left hle_opt (by norm_num)
    let pPos : ℝ → ℝ := fun p ↦ powerFun Measure.count (binomialProbDensity 10) δStar p
    let pNeg : ℝ → ℝ := fun p ↦ powerFun Measure.count (binomialProbDensity 10) δStar (1 - p)
    have hc_base : Continuous (fun p : Icc (2 / 5 : ℝ) (3 / 5) ↦
        powerFun Measure.count (binomialProbDensity 10) δStar (p : ℝ)) :=
      continuous_powerFun_binomial_Icc 10 hδ
    have hpPos_cont : ContinuousOn pPos (Icc (1 / 2) (3 / 5)) := by
      refine continuousOn_iff_continuous_domRestrict.mpr ?_
      exact hc_base.comp (Continuous.subtype_mk continuous_subtype_val
        fun p ↦ ⟨by linarith [p.2.1], p.2.2⟩)
    have hpNeg_cont : ContinuousOn pNeg (Icc (1 / 2) (3 / 5)) := by
      refine continuousOn_iff_continuous_domRestrict.mpr ?_
      exact hc_base.comp (Continuous.subtype_mk (continuous_const.sub continuous_subtype_val)
        fun p ↦ by dsimp; exact ⟨by linarith [p.2.2], by linarith [p.2.1]⟩)
    have hpPos_mem : ∀ p ∈ Icc (1 / 2 : ℝ) (3 / 5), pPos p ∈ Icc (0 : ℝ) (2 / 5) := fun p hp ↦ by
      have hp' : p ∈ Icc (2 / 5 : ℝ) (3 / 5) := ⟨by linarith [hp.1], hp.2⟩
      have h0 : 0 ≤ pPos p := by
        dsimp only [pPos]
        rw [← powerFun_binomial_coe 10 δStar ⟨p, hp'⟩]
        exact (hf.powerFun_mem_Icc hδ ⟨p, hp'⟩).1
      exact ⟨h0, binomial_powerFun_le_two_fifths_of_size_nine_hundredths hδ hfeas0' hp'⟩
    have hpNeg_mem : ∀ p ∈ Icc (1 / 2 : ℝ) (3 / 5), pNeg p ∈ Icc (0 : ℝ) (2 / 5) := fun p hp ↦ by
      have hp' : 1 - p ∈ Icc (2 / 5 : ℝ) (3 / 5) := ⟨by linarith [hp.2], by linarith [hp.1]⟩
      have h0 : 0 ≤ pNeg p := by
        dsimp only [pNeg]
        rw [← powerFun_binomial_coe 10 δStar ⟨1 - p, hp'⟩]
        exact (hf.powerFun_mem_Icc hδ ⟨1 - p, hp'⟩).1
      exact ⟨h0, binomial_powerFun_le_two_fifths_of_size_nine_hundredths hδ hfeas0' hp'⟩
    have hcomp_neg : ∀ (ψ_δ : Fin 11 → ℝ),
        (∫ p in Ico (2 / 5 : ℝ) (1 / 2),
          prospectWeight (69 / 100) (powerFun Measure.count (binomialProbDensity 10) ψ_δ p)
            ∂volume) =
        ∫ p in Ioc (1 / 2 : ℝ) (3 / 5),
          prospectWeight (69 / 100) (powerFun Measure.count (binomialProbDensity 10) ψ_δ (1 - p))
            ∂volume := fun ψ_δ ↦ by
      rw [integral_Ico_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (2 / 5 : ℝ) ≤ 1 / 2),
        ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 3 / 5)]
      have hsub := (intervalIntegral.integral_comp_sub_left (a := (1 / 2 : ℝ)) (b := 3 / 5)
        (fun p ↦ prospectWeight (69 / 100)
          (powerFun Measure.count (binomialProbDensity 10) ψ_δ p)) 1).symm
      simpa only [show (1 : ℝ) - 3 / 5 = 2 / 5 by norm_num,
        show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using hsub
    have hω_cont : ContinuousOn (prospectWeight (69 / 100)) (Icc 0 (2 / 5)) :=
      (isRegularUtility_prospectWeight hv_pos).continuousOn.mono
        (Icc_subset_Icc_right (by norm_num))
    have hint_neg : IntegrableOn (fun p ↦ prospectWeight (69 / 100) (pNeg p))
        (Ioc (1 / 2) (3 / 5)) volume :=
      (hω_cont.comp hpNeg_cont hpNeg_mem).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hint_pos : IntegrableOn (fun p ↦ prospectWeight (69 / 100) (pPos p))
        (Ioc (1 / 2) (3 / 5)) volume :=
      (hω_cont.comp hpPos_cont hpPos_mem).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hobj_star : obj δStar = ∫ p in Ioc (1 / 2 : ℝ) (3 / 5),
        (prospectWeight (69 / 100) (pNeg p) + prospectWeight (69 / 100) (pPos p)) ∂volume := by
      dsimp only [obj]
      rw [hcomp_neg δStar, integral_add hint_neg hint_pos]
    have hobj_sym : obj δSym = ∫ p in Ioc (1 / 2 : ℝ) (3 / 5),
        (2 * prospectWeight (69 / 100) ((pNeg p + pPos p) / 2)) ∂volume := by
      dsimp only [obj]
      rw [hcomp_neg δSym]
      have heq1 : (fun p ↦ prospectWeight (69 / 100)
          (powerFun Measure.count (binomialProbDensity 10) δSym (1 - p))) =
          fun p ↦ prospectWeight (69 / 100) ((pNeg p + pPos p) / 2) := by
        ext p; rw [hpSym (1 - p), sub_sub_cancel]
      have heq2 : (fun p ↦ prospectWeight (69 / 100)
          (powerFun Measure.count (binomialProbDensity 10) δSym p)) =
          fun p ↦ prospectWeight (69 / 100) ((pNeg p + pPos p) / 2) := by
        ext p; rw [hpSym p]; congr 2; dsimp only [pNeg, pPos]; ring
      rw [heq1, heq2, ← two_mul]
      exact (integral_const_mul (2 : ℝ) _).symm
    have hstrict := (strict_symm_improvement_integral_Ioc_on (by norm_num : (1 / 2 : ℝ) < 3 / 5)
      hpNeg_cont hpPos_cont hpNeg_mem hpPos_mem).2
    have h_half_eq : ∀ p ∈ Icc (1 / 2 : ℝ) (3 / 5), pNeg p = pPos p := fun p hp ↦ by
      by_contra hne
      have hlt := hstrict ⟨p, hp, hne⟩
      rw [← hobj_star, ← hobj_sym] at hlt
      linarith
    have hpow_symm : ∀ p ∈ Icc (2 / 5 : ℝ) (3 / 5),
        powerFun Measure.count (binomialProbDensity 10) δStar p =
          powerFun Measure.count (binomialProbDensity 10) δStar (1 - p) := fun p hp ↦ by
      rcases le_or_gt (1 / 2) p with h12 | h12
      · exact (h_half_eq p ⟨h12, hp.2⟩).symm
      · have heq := h_half_eq (1 - p) ⟨by linarith, by linarith [hp.1]⟩
        dsimp only [pNeg, pPos] at heq
        rwa [sub_sub_cancel] at heq
    exact ⟨hpow_symm, binomial_symm_rule_of_power_eq hpow_symm⟩
  have huniq : ∀ (ℓ u : Fin 11) (pₗ pᵤ : ℝ),
      ℓ ≤ u → pₗ ∈ Icc (0 : ℝ) 1 → pᵤ ∈ Icc (0 : ℝ) 1 →
      IsOptimalSimpleNull Measure.count f θ₀ Θ₁ (prospectWeight (69 / 100))
        (binomialSimpleAltPrior 1) (9 / 100) (binomialTwoSidedRule 10 ℓ u pₗ pᵤ) →
      ℓ = ℓStar ∧ u = uStar ∧ pₗ = pStar ∧ pᵤ = pStar := by
    intro ℓ u pₗ pᵤ hℓu hpₗ hpᵤ hopt
    have hsize_full := (simpleNull_not_optimal_alwaysAccept_and_size_eq hf hcont θ₀ Θ₁
      (binomialSimpleAltPrior 1) (by norm_num : (9 / 100 : ℝ) ∈ Ioo 0 1) hg_reg hg_pos).2
      (binomialTwoSidedRule 10 ℓ u pₗ pᵤ) hopt
    have hsize' : powerFun Measure.count (binomialProbDensity 10)
        (binomialTwoSidedRule 10 ℓ u pₗ pᵤ) (1 / 2) = 9 / 100 := by
      simpa only [powerFun_binomial_coe] using hsize_full
    have hsym_rule := (hsymm_all (binomialTwoSidedRule 10 ℓ u pₗ pᵤ) hopt).2
    exact binomial_ten_unique_params hℓu hpₗ hpᵤ hsym_rule hsize'
  obtain ⟨ℓ₀, u₀, pₗ₀, pᵤ₀, hℓu₀, hpₗ₀, hpᵤ₀, hopt₀, _, hmax₀⟩ :=
    binomialSimple_lebesgue_exists_binomialTwoSidedRule 10 (β := 1) (v := 69 / 100) (α := 9 / 100)
      one_pos (by norm_num)
      ((hasPosDerivOnOpenUnit_prospectWeight_iff (by norm_num)).mp
        (hasPosDerivOnOpenUnit_prospectWeight_of_half_le (by norm_num)))
      (by norm_num)
  obtain ⟨rfl, rfl, rfl, rfl⟩ := huniq ℓ₀ u₀ pₗ₀ pᵤ₀ hℓu₀ hpₗ₀ hpᵤ₀ hopt₀
  have hsizeStar : powerFun Measure.count (binomialProbDensity 10)
      (binomialTwoSidedRule 10 ℓStar uStar pStar pStar) (1 / 2) = 9 / 100 := by
    rw [powerFun_binomialTwoSidedRule_of_lt hℓuStar]
    dsimp [ℓStar, uStar, pStar]
    simp only [binomialProbDensity_apply, Nat.choose]
    norm_num [Finset.sum_filter, Fin.sum_univ_succ]
  refine ⟨hpStar, hℓuStar, hopt₀, hsizeStar, fun δ hδ hfeas ↦ ?_, hsymm_all, huniq⟩
  simpa only [one_mul] using hmax₀ δ hδ hfeas

end BinomialBetaOne

end Papers.arxiv_2505_17851

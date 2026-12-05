module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Friedrich Götze,
   "A Quantitative Cramér-Wold Theorem for Zolotarev Distances", arXiv:2506.17745,
   https://arxiv.org/abs/2506.17745. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_17745.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Papers.arxiv_2506_17745.FourierBounds
import Papers.arxiv_2506_17745.ZolotarevSeminorm

/-!
# Counterexample to Literal Theorem 1.2 Scaling and Non-Vacuity Witness

Provides:
1. A disproof of the literal `b^{1 - β}` scaling printed in eq. `(1.4)` of Theorem 1.2
   (`Cramer-Wold.for.Zolotarev.distance.4.tex:228-237`), establishing that the sharp homogeneous
   exponent `b^{p(1 - β)}` proved in `Papers.arxiv_2506_17745.theorem_1_2_zolotarev_cramer_wold`
   is necessary for `p ≥ 2`.
2. A joint non-vacuity witness on `ℝ^2` (`d = 2, p = 2, q = 3, b = 1`) satisfying all hypotheses
   of Theorem 1.2 and Corollary 1.3 with strictly positive Zolotarev distance `ζ_2(μ, ν) ≥ 1 / 2`.

## Main declarations

- `Papers.arxiv_2506_17745.theorem_1_2_literal_exponent_counterexample`:
  Disproof of the literal `b^{1 - β}` scaling in eq. `(1.4)` using `d = 1, p = 2, q = 3`.
- `Papers.arxiv_2506_17745.theorem_1_2_hypotheses_nonvacuous`:
  Joint non-vacuity witness on `ℝ^2` (`p = 2, q = 3, b = 1`) with `0 < zolotarevDist 2 μ ν`.

## Source correspondence

- `Cramer-Wold.for.Zolotarev.distance.4.tex`, Section 1
  (Theorem 1.2, eq. `(1.4)`, lines 228–237; Corollary 1.3, lines 246–252).
-/

namespace Papers.arxiv_2506_17745

open MeasureTheory
open scoped ENNReal NNReal BigOperators

public section

private theorem eq_zero_of_len_zero {d : ℕ} {α : Fin d → ℕ} (h : multiIndexLen α = 0) :
    α = 0 := by
  rw [multiIndexLen_def, Finset.sum_eq_zero_iff] at h
  exact funext fun j ↦ h j (Finset.mem_univ j)

private theorem exists_split_of_len_succ {d n : ℕ} {α : Fin d → ℕ}
    (h : multiIndexLen α = n + 1) :
    ∃ (k : Fin d) (β : Fin d → ℕ),
      multiIndexLen β = n ∧ α = β + Function.update (0 : Fin d → ℕ) k 1 := by
  have hne : ∃ k : Fin d, α k ≠ 0 := by
    by_contra hall
    push Not at hall
    have : multiIndexLen α = 0 := by
      rw [multiIndexLen_def]; exact Finset.sum_eq_zero fun j _ ↦ hall j
    omega
  obtain ⟨k, hk⟩ := hne
  let β : Fin d → ℕ := Function.update α k (α k - 1)
  have hα : α = β + Function.update (0 : Fin d → ℕ) k 1 := funext fun j ↦ by
    by_cases hj : j = k
    · subst hj; simp only [β, Pi.add_apply, Function.update_self]; omega
    · simp [β, hj]
  have hlen : multiIndexLen β = n := by
    have h1 := congrArg multiIndexLen hα
    rw [h, multiIndexLen_add, multiIndexLen_single] at h1
    omega
  exact ⟨k, β, hlen, hα⟩

private noncomputable def twoPointSymm {d : ℕ} (hd : 1 ≤ d) (b : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (b • EuclideanSpace.single ⟨0, hd⟩ 1) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac ((-b) • EuclideanSpace.single ⟨0, hd⟩ 1)

private theorem isProbabilityMeasure_twoPointSymm {d : ℕ} (hd : 1 ≤ d) (b : ℝ) :
    IsProbabilityMeasure (twoPointSymm hd b) := by
  refine ⟨?_⟩
  simp only [twoPointSymm, add_apply, smul_apply, smul_eq_mul, measure_univ,
    mul_one, ENNReal.add_halves]

private theorem twoPointSymm_support_closedBall {d : ℕ} (hd : 1 ≤ d) {b : ℝ} (hb : 0 ≤ b) :
    twoPointSymm hd b (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) b)ᶜ = 0 := by
  set e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have h1 : b • e0 ∉ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) b)ᶜ := by
    simp [Metric.mem_closedBall, dist_zero_right, norm_smul, he0, abs_of_nonneg hb]
  have h2 : (-b) • e0 ∉ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) b)ᶜ := by
    simp [Metric.mem_closedBall, dist_zero_right, norm_smul, he0, abs_of_nonneg hb]
  simp only [e0] at h1 h2
  rw [twoPointSymm, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ measurableSet_closedBall.compl,
    Measure.dirac_apply' _ measurableSet_closedBall.compl,
    Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, smul_zero, add_zero]

private theorem integral_twoPointSymm {d : ℕ} (hd : 1 ≤ d) (b : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) :
    ∫ x, f x ∂(twoPointSymm hd b) =
      (1 / 2 : ℝ) * f (b • EuclideanSpace.single ⟨0, hd⟩ 1) +
        (1 / 2 : ℝ) * f ((-b) • EuclideanSpace.single ⟨0, hd⟩ 1) := by
  set e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have hint1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (b • e0)) :=
    (integrable_dirac (a := b • e0) (by simp)).smul_measure (by norm_num)
  have hint2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac ((-b) • e0)) :=
    (integrable_dirac (a := (-b) • e0) (by simp)).smul_measure (by norm_num)
  rw [twoPointSymm, integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
    integral_dirac' _ _ hf.stronglyMeasurable, integral_dirac' _ _ hf.stronglyMeasurable]
  simp

private theorem hasMomentBound_dirac_zero {d : ℕ} {q b : ℝ} (hq : 0 < q) (hb : 0 ≤ b) :
    HasMomentBound q b (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) := by
  rw [hasMomentBound_iff]
  refine ⟨inferInstance, integrable_dirac (by simp), ?_⟩
  rw [integral_dirac' _ _ (continuous_norm.rpow_const fun _ ↦ Or.inr hq.le).stronglyMeasurable]
  simp [Real.zero_rpow hq.ne', Real.rpow_nonneg hb q]

private theorem hasMomentBound_twoPointSymm {d : ℕ} (hd : 1 ≤ d) {q b : ℝ}
    (hq : 0 < q) (hb : 0 ≤ b) :
    HasMomentBound q b (twoPointSymm hd b) := by
  have : IsProbabilityMeasure (twoPointSymm hd b) := isProbabilityMeasure_twoPointSymm hd b
  rw [hasMomentBound_iff]
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ q) :=
    (continuous_norm.rpow_const fun _ ↦ Or.inr hq.le).measurable
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ q) (twoPointSymm hd b) := by
    have h1 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ q)
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (b • EuclideanSpace.single ⟨0, hd⟩ 1)) :=
      (integrable_dirac (by simp)).smul_measure (by norm_num)
    have h2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ q)
        ((1 / 2 : ℝ≥0∞) • Measure.dirac ((-b) • EuclideanSpace.single ⟨0, hd⟩ 1)) :=
      (integrable_dirac (by simp)).smul_measure (by norm_num)
    exact h1.add_measure h2
  refine ⟨this, hint, ?_⟩
  rw [integral_twoPointSymm hd b hmeas]
  have he0 : ‖(EuclideanSpace.single ⟨0, hd⟩ 1 : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
  simp only [norm_smul, he0, mul_one, Real.norm_eq_abs, abs_neg, abs_of_nonneg hb]
  linarith

private theorem continuous_multiIndexPow {d : ℕ} (α : Fin d → ℕ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ multiIndexPow x α) := by
  simp_rw [multiIndexPow_def]
  fun_prop

private theorem hasEqualMomentsUpTo_two_dirac_twoPointSymm {d : ℕ} (hd : 1 ≤ d) (b : ℝ) :
    HasEqualMomentsUpTo 2 (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) (twoPointSymm hd b) := by
  rw [hasEqualMomentsUpTo_iff]
  intro α hα
  have hcont := continuous_multiIndexPow α
  rw [integral_dirac' _ _ hcont.stronglyMeasurable, integral_twoPointSymm hd b hcont.measurable]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hα with h0 | h1
  · have hα0 : α = 0 := eq_zero_of_len_zero h0
    subst hα0; simp [multiIndexPow_zero_index]; ring
  · obtain ⟨k, β, hβ, rfl⟩ := exists_split_of_len_succ h1
    have hβ0 : β = 0 := eq_zero_of_len_zero hβ
    subst hβ0
    have hpow : ∀ x : EuclideanSpace ℝ (Fin d),
        multiIndexPow x (0 + Function.update (0 : Fin d → ℕ) k 1) = x k := fun x ↦ by
      rw [zero_add, multiIndexPow_def, Finset.prod_eq_single k]
      · simp
      · intro j _ hjk; simp [hjk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    simp_rw [hpow]
    simp [PiLp.smul_apply, smul_eq_mul]

private theorem partialDeriv_single_eq_fderiv {d : ℕ} (i : Fin d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ (1 : ℕ) u)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv (Function.update (0 : Fin d → ℕ) i 1) u x =
      fderiv ℝ u x (EuclideanSpace.single i 1) := by
  classical
  simpa [iteratedFDeriv_one_apply] using (iteratedFDeriv_eq_partialDeriv_of_count
    (Function.update (0 : Fin d → ℕ) i 1) (multiIndexLen_single i 1) hu x (fun _ : Fin 1 ↦ i)
    fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji, Ne.symm hji]).symm

private theorem hasBoundedPartialDeriv_half_sq_coord {d : ℕ} (i₀ : Fin d) :
    HasBoundedPartialDeriv 2 (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * (x i₀) ^ 2) := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i₀
  let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (1 / 2 : ℝ) * (L x) ^ 2
  have hu_smooth : ContDiff ℝ (⊤ : ℕ∞) u := contDiff_const.mul (L.contDiff.pow 2)
  rw [hasBoundedPartialDeriv_iff]
  refine ⟨hu_smooth.of_le (by simp), fun α hα x ↦ ?_⟩
  obtain ⟨k₁, β, hβ, rfl⟩ := exists_split_of_len_succ hα
  obtain ⟨k₂, γ, hγ, rfl⟩ := exists_split_of_len_succ hβ
  have hγ0 : γ = 0 := eq_zero_of_len_zero hγ
  subst hγ0; rw [zero_add]
  have hu1 : partialDeriv (Function.update (0 : Fin d → ℕ) k₂ 1) u =
      fun y : EuclideanSpace ℝ (Fin d) ↦ if k₂ = i₀ then L y else 0 := by
    funext y
    rw [partialDeriv_single_eq_fderiv k₂ (hu_smooth.of_le (by simp)) y]
    have hfd : HasFDerivAt u ((L y) • L) y := by
      have h1 := (L.hasFDerivAt (x := y)).pow 2
      have h2 := h1.const_mul (1 / 2 : ℝ)
      convert h2 using 1
      ext v; simp; ring
    rw [hfd.fderiv]
    by_cases hk : k₂ = i₀
    · subst hk; simp [L]
    · simp [L, hk, Ne.symm hk]
  have hu_add := partialDeriv_add_index (Function.update (0 : Fin d → ℕ) k₁ 1)
    (Function.update (0 : Fin d → ℕ) k₂ 1) (hu_smooth.of_le (by simp)) x
  change |partialDeriv (Function.update (0 : Fin d → ℕ) k₂ 1 +
      Function.update (0 : Fin d → ℕ) k₁ 1) u x| ≤ 1
  rw [add_comm (Function.update (0 : Fin d → ℕ) k₂ 1) (Function.update (0 : Fin d → ℕ) k₁ 1),
    hu_add, hu1]
  by_cases hk₂ : k₂ = i₀
  · simp only [hk₂, ↓reduceIte]
    have hcd1 : ContDiff ℝ (1 : ℕ) (fun y : EuclideanSpace ℝ (Fin d) ↦ L y) :=
      L.contDiff
    rw [partialDeriv_single_eq_fderiv k₁ hcd1 x, L.hasFDerivAt.fderiv]
    by_cases hk₁ : k₁ = i₀
    · subst hk₁; simp [L]
    · simp [L, Ne.symm hk₁]
  · simp only [hk₂, ↓reduceIte]
    rw [partialDeriv_single_eq_fderiv k₁ contDiff_const x, fderiv_const_apply]
    simp

private theorem half_sq_le_zolotarevDist_twoPointSymm {d : ℕ} (hd : 1 ≤ d) {b : ℝ}
    [IsProbabilityMeasure (twoPointSymm hd b)] :
    (1 / 2 : ℝ) * b ^ 2 ≤
      zolotarevDist 2 (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) (twoPointSymm hd b) := by
  set μ := Measure.dirac (0 : EuclideanSpace ℝ (Fin d))
  set ν := twoPointSymm hd b
  set i₀ : Fin d := ⟨0, hd⟩
  let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (1 / 2 : ℝ) * (x i₀) ^ 2
  have hu_bpd := hasBoundedPartialDeriv_half_sq_coord i₀
  have hu_cont : Continuous u :=
    continuous_const.mul ((EuclideanSpace.proj i₀).continuous.pow 2)
  have hu_int_μ : Integrable u μ := integrable_dirac (by simp)
  have hu_int_ν : Integrable u ν :=
    ((integrable_dirac (by simp)).smul_measure (by norm_num)).add_measure
      ((integrable_dirac (by simp)).smul_measure (by norm_num))
  have hμ2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ ((2 : ℕ) : ℝ)) μ :=
    integrable_dirac (by simp)
  have hν2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ ((2 : ℕ) : ℝ)) ν :=
    ((integrable_dirac (by simp)).smul_measure (by norm_num)).add_measure
      ((integrable_dirac (by simp)).smul_measure (by norm_num))
  have hs_p : HasFiniteMomentSM ((2 : ℕ) : ℝ) (μ.toSignedMeasure - ν.toSignedMeasure) :=
    (hasFiniteMomentSM_iff _ _).mpr
      ((hμ2.add_measure hν2).mono_measure (totalVariation_toSignedMeasure_sub_le μ ν))
  have hs_zm : HasZeroMomentsUpTo 2 (μ.toSignedMeasure - ν.toSignedMeasure) :=
    (hasZeroMomentsUpTo_iff 2 _).mpr fun α hα ↦ by
      rw [signedIntegral_toSignedMeasure_sub μ ν
        (integrable_multiIndexPow_of_measure hμ2 α (by omega))
        (integrable_multiIndexPow_of_measure hν2 α (by omega)),
        (hasEqualMomentsUpTo_iff 2 μ ν).mp (hasEqualMomentsUpTo_two_dirac_twoPointSymm hd b) α hα,
        sub_self]
  have hfin : zolotarevEDist 2 μ ν ≠ ⊤ := by
    rw [zolotarevEDist_def]; exact zolotarevESeminorm_ne_top (by norm_num) hs_p hs_zm
  have hint_eq : |signedIntegral (μ.toSignedMeasure - ν.toSignedMeasure) u| =
      (1 / 2 : ℝ) * b ^ 2 := by
    rw [signedIntegral_toSignedMeasure_sub μ ν hu_int_μ hu_int_ν,
      integral_dirac' _ _ hu_cont.stronglyMeasurable,
      integral_twoPointSymm hd b hu_cont.measurable]
    have hsingle : (EuclideanSpace.single i₀ (1 : ℝ)) i₀ = 1 := by simp [i₀]
    simp only [u, PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul, i₀] at hsingle ⊢
    rw [hsingle, mul_one, mul_one]
    rw [show (1 / 2 : ℝ) * 0 ^ 2 -
        ((1 / 2 : ℝ) * ((1 / 2 : ℝ) * b ^ 2) + (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (-b) ^ 2)) =
        -((1 / 2 : ℝ) * b ^ 2) by ring, abs_neg, abs_of_nonneg (by positivity)]
  rw [zolotarevDist_def]
  have hle : ENNReal.ofReal ((1 / 2 : ℝ) * b ^ 2) ≤ zolotarevEDist 2 μ ν := by
    rw [zolotarevEDist_def, zolotarevESeminorm_def, ← hint_eq]
    exact le_iSup₂_of_le u hu_bpd le_rfl
  have htr := ENNReal.toReal_mono hfin hle
  rwa [ENNReal.toReal_ofReal (by positivity)] at htr

/-- **Counterexample to the literal `b^{1 - β}` exponent in Theorem 1.2**
(`Cramer-Wold.for.Zolotarev.distance.4.tex:228-237`, eq. `(1.4)`):
taking `d = 1`, `p = 2`, `q = 3`, `μ = δ_0`, and `ν = (1/2)(δ_{b e_0} + δ_{-b e_0})`,
both measures lie in `𝔓_3(b)` with equal moments up to order `1`, while `ζ_2(μ, ν) = b^2 / 2`
grows faster than `b^{1 - β} (b^2 / 2)^β = O(b^{1 + β})` with `β = 4/7` as `b → ∞`.
This establishes why the sharp homogeneous exponent `b^{p(1 - β)}` in
`theorem_1_2_zolotarev_cramer_wold` is necessary. -/
theorem theorem_1_2_literal_exponent_counterexample :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ {d p : ℕ}, 1 ≤ d → 1 ≤ p → ∀ {q b : ℝ}, (p : ℝ) < q → 0 ≤ b →
      ∀ {μ ν : Measure (EuclideanSpace ℝ (Fin d))},
        [IsProbabilityMeasure μ] → [IsProbabilityMeasure ν] →
        HasMomentBound q b μ → HasMomentBound q b ν → HasEqualMomentsUpTo p μ ν →
        zolotarevDist p μ ν ≤
          (c * (d : ℝ)) ^ p * b ^ (1 - zolotarevBeta d p q) *
            (maxSlicedZolotarevDist p μ ν) ^ (zolotarevBeta d p q) := by
  rintro ⟨c, hc, hbound⟩
  let A : ℝ := 2 * c ^ 2 + 1
  have hA_gt1 : 1 < A := by dsimp only [A]; nlinarith [sq_nonneg c]
  let b : ℝ := A ^ (3 : ℕ)
  have hb_pos : 0 < b := by dsimp only [b]; positivity
  have hd : 1 ≤ (1 : ℕ) := le_rfl
  set μ : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0
  set ν : Measure (EuclideanSpace ℝ (Fin 1)) := twoPointSymm hd b
  have : IsProbabilityMeasure ν := isProbabilityMeasure_twoPointSymm hd b
  have hμ3 : HasMomentBound 3 b μ := hasMomentBound_dirac_zero (by norm_num) hb_pos.le
  have hν3 : HasMomentBound 3 b ν := hasMomentBound_twoPointSymm hd (by norm_num) hb_pos.le
  have heq : HasEqualMomentsUpTo 2 μ ν := hasEqualMomentsUpTo_two_dirac_twoPointSymm hd b
  have hlit := hbound (d := 1) (p := 2) le_rfl (by norm_num) (q := 3) (b := b)
    (by norm_num) hb_pos.le hμ3 hν3 heq
  have hβ : zolotarevBeta 1 2 3 = 4 / 7 := by
    rw [zolotarevBeta_def]; norm_num
  have hlow : (1 / 2 : ℝ) * b ^ 2 ≤ zolotarevDist 2 μ ν :=
    half_sq_le_zolotarevDist_twoPointSymm hd
  have hμ2 : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ ((2 : ℕ) : ℝ)) μ :=
    integrable_dirac (by simp)
  have hν2 : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ ((2 : ℕ) : ℝ)) ν :=
    ((integrable_dirac (by simp)).smul_measure (by norm_num)).add_measure
      ((integrable_dirac (by simp)).smul_measure (by norm_num))
  have hup_dist : zolotarevDist 2 μ ν ≤ (1 / 2 : ℝ) * b ^ 2 := by
    set lam := μ.toSignedMeasure - ν.toSignedMeasure
    have hlam_p : HasFiniteMomentSM ((2 : ℕ) : ℝ) lam := (hasFiniteMomentSM_iff _ _).mpr
      ((hμ2.add_measure hν2).mono_measure (totalVariation_toSignedMeasure_sub_le μ ν))
    have hlam_zm : HasZeroMomentsUpTo 2 lam := (hasZeroMomentsUpTo_iff 2 lam).mpr fun α hα ↦ by
      rw [signedIntegral_toSignedMeasure_sub μ ν
        (integrable_multiIndexPow_of_measure hμ2 α (by omega))
        (integrable_multiIndexPow_of_measure hν2 α (by omega)),
        (hasEqualMomentsUpTo_iff 2 μ ν).mp heq α hα, sub_self]
    have h24 := corollary_2_4_zolotarevSeminorm_le (by norm_num) hlam_p hlam_zm
    have hμ_nat : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2) μ := by
      simpa only [Real.rpow_natCast] using hμ2
    have hν_nat : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2) ν := by
      simpa only [Real.rpow_natCast] using hν2
    have hmono := integral_mono_measure (totalVariation_toSignedMeasure_sub_le μ ν)
      (ae_of_all _ fun x ↦ pow_nonneg (norm_nonneg x) 2) (hμ_nat.add_measure hν_nat)
    rw [integral_add_measure hμ_nat hν_nat] at hmono
    have hcont2 : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2) :=
      continuous_norm.pow 2
    have hint_μ : ∫ x, ‖x‖ ^ 2 ∂μ = 0 := by
      dsimp only [μ]
      rw [integral_dirac' _ _ hcont2.stronglyMeasurable]; simp
    have hint_ν : ∫ x, ‖x‖ ^ 2 ∂ν = b ^ 2 := by
      dsimp only [ν]
      rw [integral_twoPointSymm hd b hcont2.measurable]
      have he0 : ‖(EuclideanSpace.single ⟨0, hd⟩ 1 : EuclideanSpace ℝ (Fin 1))‖ = 1 := by simp
      simp only [norm_smul, he0, mul_one, Real.norm_eq_abs, abs_neg, abs_of_nonneg hb_pos.le]
      ring
    rw [zolotarevDist_def, zolotarevEDist_def, ← zolotarevSeminorm_def]
    refine h24.trans ?_
    have hfac : ((Nat.factorial 2 : ℝ)⁻¹) * ((1 : ℕ) : ℝ) ^ (((2 : ℕ) : ℝ) / 2) = (1 / 2 : ℝ) := by
      norm_num
    rw [hfac]
    linarith
  have hM_le : maxSlicedZolotarevDist 2 μ ν ≤ (1 / 2 : ℝ) * b ^ 2 :=
    (maxSlicedZolotarevDist_le_zolotarevDist (by norm_num) hμ2 hν2 heq).trans hup_dist
  have hM_rpow : (maxSlicedZolotarevDist 2 μ ν) ^ (4 / 7 : ℝ) ≤ b ^ (8 / 7 : ℝ) := by
    have h1 : (maxSlicedZolotarevDist 2 μ ν) ^ (4 / 7 : ℝ) ≤ ((1 / 2 : ℝ) * b ^ 2) ^ (4 / 7 : ℝ) :=
      Real.rpow_le_rpow (maxSlicedZolotarevDist_nonneg 2 μ ν) hM_le (by norm_num)
    have h2 : ((1 / 2 : ℝ) * b ^ 2) ^ (4 / 7 : ℝ) ≤ (b ^ 2) ^ (4 / 7 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by nlinarith) (by norm_num)
    have h3 : (b ^ 2) ^ (4 / 7 : ℝ) = b ^ (8 / 7 : ℝ) := by
      rw [← Real.rpow_natCast b 2, ← Real.rpow_mul hb_pos.le]; norm_num
    exact (h1.trans h2).trans_eq h3
  rw [hβ] at hlit
  have hcomb : (1 / 2 : ℝ) * b ^ 2 ≤ c ^ 2 * b ^ (11 / 7 : ℝ) := by
    have h1 : (c * ((1 : ℕ) : ℝ)) ^ 2 * b ^ (1 - (4 / 7 : ℝ)) *
        maxSlicedZolotarevDist 2 μ ν ^ (4 / 7 : ℝ) ≤
        c ^ 2 * b ^ (3 / 7 : ℝ) * b ^ (8 / 7 : ℝ) := by
      have hcast : (c * ((1 : ℕ) : ℝ)) ^ 2 = c ^ 2 := by simp
      have hsub : (1 : ℝ) - 4 / 7 = 3 / 7 := by norm_num
      rw [hcast, hsub]
      gcongr
    have h2 : b ^ (3 / 7 : ℝ) * b ^ (8 / 7 : ℝ) = b ^ (11 / 7 : ℝ) := by
      rw [← Real.rpow_add hb_pos]; norm_num
    linarith [hlow.trans (hlit.trans (h1.trans_eq (by rw [mul_assoc, h2])))]
  have hb_split : b ^ (2 : ℕ) = b ^ (3 / 7 : ℝ) * b ^ (11 / 7 : ℝ) := by
    rw [← Real.rpow_add hb_pos, ← Real.rpow_natCast b 2]; norm_num
  have hb37_gt : 2 * c ^ 2 < b ^ (3 / 7 : ℝ) := by
    have h1 : b ^ (3 / 7 : ℝ) = A ^ (9 / 7 : ℝ) := by
      dsimp only [b]
      rw [← Real.rpow_natCast A 3, ← Real.rpow_mul (by positivity)]; norm_num
    have h2 : A < A ^ (9 / 7 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one A]
      exact Real.rpow_lt_rpow_of_exponent_lt hA_gt1 (by norm_num)
    rw [h1]; dsimp only [A] at h2 ⊢; linarith
  have hb11_pos : 0 < b ^ (11 / 7 : ℝ) := Real.rpow_pos_of_pos hb_pos _
  rw [hb_split] at hcomb
  nlinarith

/-- Joint non-vacuity witness for `theorem_1_2_zolotarev_cramer_wold` and
`corollary_1_3_zolotarev_unit_ball` on `ℝ^2` (`d = 2, p = 2, q = 3, b = 1`) with strictly
positive Zolotarev distance `ζ_2(μ, ν) ≥ 1 / 2 > 0`. -/
theorem theorem_1_2_hypotheses_nonvacuous :
    ∃ (μ ν : Measure (EuclideanSpace ℝ (Fin 2)))
      (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν),
      μ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ = 0 ∧
      ν (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ = 0 ∧
      HasMomentBound 3 1 μ ∧ HasMomentBound 3 1 ν ∧
      HasEqualMomentsUpTo 2 μ ν ∧
      0 < zolotarevDist 2 μ ν := by
  have hd : 1 ≤ (2 : ℕ) := by norm_num
  have : IsProbabilityMeasure (twoPointSymm hd 1) := isProbabilityMeasure_twoPointSymm hd 1
  refine ⟨Measure.dirac 0, twoPointSymm hd 1, inferInstance, this,
    ?_, twoPointSymm_support_closedBall hd zero_le_one,
    hasMomentBound_dirac_zero (by norm_num) zero_le_one,
    hasMomentBound_twoPointSymm hd (by norm_num) zero_le_one,
    hasEqualMomentsUpTo_two_dirac_twoPointSymm hd 1, ?_⟩
  · have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∉
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ := by
      simp [Metric.mem_closedBall]
    rw [Measure.dirac_apply' _ measurableSet_closedBall.compl, Set.indicator_of_notMem h0]
  · have hlow := half_sq_le_zolotarevDist_twoPointSymm hd (b := 1)
    linarith

end

end Papers.arxiv_2506_17745

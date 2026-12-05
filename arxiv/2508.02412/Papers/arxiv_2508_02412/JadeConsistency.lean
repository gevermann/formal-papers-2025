module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Una Radojicic, Klaus Nordhausen, Joni
   Virta, "Unsupervised linear discrimination using skewness", arXiv:2508.02412,
   https://arxiv.org/abs/2508.02412, DOI: https://doi.org/10.1016/j.jmva.2025.105524. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02412.JadeCore
public import Papers.arxiv_2508_02412.ThirdMomentSliceLinearization

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Sample 3-JADE Estimator and Consistency Under Standardized Mixtures

This module defines the Borel-measurable sample 3-JADE estimator `jadeSampleEstimator` and proves
up-to-sign consistency of arbitrary sample 3-JADE unit-sphere maximizers under the standardized
two-component Gaussian location mixture.

## Main declarations

* `jadeSampleEstimator`, `jadeSampleEstimator_def`, `measurable_jadeSampleEstimator`,
  `isSampleJadeEstimator_jadeSampleEstimator`: Borel-measurable sample 3-JADE estimator.
* `jade_sample_consistency`: hemisphere-aligned convergence in probability
  $s_n \mathbf{u}_n - \mathbf{m}/\|\mathbf{m}\| = o_P(1)$ for any sequence of whitened sample
  3-JADE maximizers $\mathbf{u}_n$.

## Source correspondence

Supports Section 6 and Appendix A (`lines 411–476`, `1808–1816`) of
`main.tex` (`arXiv:2508.02412v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_02412

open Finset Filter Matrix MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped BigOperators ENNReal Matrix.Norms.Frobenius NNReal RealInnerProductSpace

/-! ### 1. Measurable Sample 3-JADE Estimator -/

section JadeSampleEstimator

/-- Borel-measurable sample 3-JADE estimator
$\hat{\boldsymbol{\theta}}_{\mathrm{J}}(\mathbf{x}) =
\hat{\mathbf{C}}_2(\mathbf{x})^{-1/2} \hat{\mathbf{u}}(\mathbf{x})$,
selecting a unit-sphere maximizer of the empirical 3-JADE objective on the whitened sample
$\hat{\mathbf{x}}_w$. -/
@[expose] noncomputable def jadeSampleEstimator {p n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  (posDefInvSqrt (sampleCovMatrix x)).toEuclideanLin
    (measurableUnitSphereMaximizer
      (fun (y : Fin n → EuclideanSpace ℝ (Fin p)) v ↦
        jadeObjective (sampleThirdMomentSliceMatrix y) v)
      (whitenSample x))

theorem jadeSampleEstimator_def {p n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    jadeSampleEstimator x =
      (posDefInvSqrt (sampleCovMatrix x)).toEuclideanLin
        (measurableUnitSphereMaximizer
          (fun (y : Fin n → EuclideanSpace ℝ (Fin p)) v ↦
            jadeObjective (sampleThirdMomentSliceMatrix y) v)
          (whitenSample x)) :=
  rfl

private lemma measurable_sampleThirdMomentSliceMatrix {p n : ℕ} :
    Measurable (sampleThirdMomentSliceMatrix :
      (Fin n → EuclideanSpace ℝ (Fin p)) → Fin p → Matrix (Fin p) (Fin p) ℝ) := by
  refine Measurable.of_eval fun k ↦ Measurable.of_eval fun r ↦ Measurable.of_eval fun s ↦ ?_
  have hfun : (fun y : Fin n → EuclideanSpace ℝ (Fin p) ↦ sampleThirdMomentSliceMatrix y k r s) =
      fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (y i).ofLp r * (y i).ofLp k * (y i).ofLp s := by
    ext y; rw [sampleThirdMomentSliceMatrix_apply]
  rw [hfun]
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
  exact (((EuclideanSpace.proj (𝕜 := ℝ) r).measurable.comp (measurable_pi_apply i)).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) k).measurable.comp (measurable_pi_apply i))).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) s).measurable.comp (measurable_pi_apply i))

private lemma measurable_jadeUnitMaximizer {p n : ℕ} [NeZero p] :
    Measurable (measurableUnitSphereMaximizer
      (fun (y : Fin n → EuclideanSpace ℝ (Fin p)) v ↦
        jadeObjective (sampleThirdMomentSliceMatrix y) v)) := by
  refine measurable_measurableUnitSphereMaximizer
    (fun y ↦ continuous_jadeObjective (sampleThirdMomentSliceMatrix y)) fun v ↦ ?_
  have hfun : (fun y : Fin n → EuclideanSpace ℝ (Fin p) ↦
        jadeObjective (sampleThirdMomentSliceMatrix y) v) =
      fun y ↦ ∑ k : Fin p,
        (∑ r : Fin p, v.ofLp r *
          ∑ s : Fin p, sampleThirdMomentSliceMatrix y k r s * v.ofLp s) ^ 2 := by
    ext y; simp only [jadeObjective_apply, dotProduct, Matrix.mulVec]
  rw [hfun]
  refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  refine (Finset.measurable_sum Finset.univ fun r _ ↦ ?_).pow_const 2
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun s _ ↦ ?_)
  have hentry : Measurable (fun y : Fin n → EuclideanSpace ℝ (Fin p) ↦
      sampleThirdMomentSliceMatrix y k r s) :=
    (measurable_pi_apply s).comp ((measurable_pi_apply r).comp
      ((measurable_pi_apply k).comp measurable_sampleThirdMomentSliceMatrix))
  exact hentry.mul measurable_const

/-- Borel measurability of `jadeSampleEstimator`. -/
theorem measurable_jadeSampleEstimator {p n : ℕ} [NeZero p] :
    Measurable (jadeSampleEstimator :
      (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p)) := by
  have hrew : (jadeSampleEstimator :
      (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p)) =
      fun x ↦ (posDefInvSqrt (sampleCovMatrix x)).toEuclideanLin
        (measurableUnitSphereMaximizer
          (fun (y : Fin n → EuclideanSpace ℝ (Fin p)) v ↦
            jadeObjective (sampleThirdMomentSliceMatrix y) v)
          (whitenSample x)) := by
    ext x i; rw [jadeSampleEstimator_def]
  rw [hrew]
  exact measurable_matrix_apply_euclidean measurable_posDefInvSqrt_sampleCovMatrix
    (measurable_jadeUnitMaximizer.comp measurable_whitenSample)

/-- `jadeSampleEstimator x` satisfies `IsSampleJadeEstimator x` for every `p ≥ 1`. -/
theorem isSampleJadeEstimator_jadeSampleEstimator {p n : ℕ} [NeZero p]
    (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    IsSampleJadeEstimator x (jadeSampleEstimator x) := by
  let u := measurableUnitSphereMaximizer
    (fun (y : Fin n → EuclideanSpace ℝ (Fin p)) v ↦
      jadeObjective (sampleThirdMomentSliceMatrix y) v)
    (whitenSample x)
  have hu : IsJadeUnitMaximizer (sampleThirdMomentSliceMatrix (whitenSample x)) u := by
    rw [isJadeUnitMaximizer_def]
    exact isUnitSphereMaximizer_measurableUnitSphereMaximizer
      (fun y ↦ continuous_jadeObjective (sampleThirdMomentSliceMatrix y)) (whitenSample x)
  exact (isSampleJadeEstimator_iff _ _).mpr ⟨u, hu, jadeSampleEstimator_def x⟩

end JadeSampleEstimator

/-! ### 2. Standardized Objective & Sample Consistency -/

section JadeConsistency

private lemma inner_eq_dotProduct_jc {p : ℕ} (u v : EuclideanSpace ℝ (Fin p)) :
    ⟪u, v⟫ = u.ofLp ⬝ᵥ v.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private lemma dotProduct_ofLp_self_jc {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
  rw [← inner_eq_dotProduct_jc, real_inner_self_eq_norm_sq]

private lemma jadeObjective_whitenMeasure_std_eq {p : ℕ} {α₁ α₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hsum : α₁ + α₂ = 1) {m : EuclideanSpace ℝ (Fin p)}
    (hm : m ≠ 0) (v : EuclideanSpace ℝ (Fin p)) :
    let μ_z := gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
    let T₀ := thirdMomentSliceMatrix (whitenMeasure μ_z)
    let β := mixtureBeta α₁ α₂
    let γ := mixtureGamma α₁ α₂
    let τ := ‖m‖ ^ 2
    let Δ := (1 + β * τ) ^ (-(1 : ℝ) / 2)
    let u := ‖m‖⁻¹ • m
    jadeObjective T₀ v = (β ^ 2 * γ ^ 2 * Δ ^ 6 * τ ^ 3) * ⟪v, u⟫ ^ 4 := by
  intro μ_z T₀ β γ τ Δ u
  have hm_norm : ‖m‖ ≠ 0 := norm_ne_zero_iff.mpr hm
  have hT₀ := thirdMomentSliceMatrix_whitened_eq hα₁ hα₂ hsum m
  have hsum_m : ∑ k : Fin p, m k ^ 2 = τ := by
    dsimp only [τ]; rw [← dotProduct_ofLp_self_jc, dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ sq (m k)
  have hvm : v.ofLp ⬝ᵥ m.ofLp = ‖m‖ * ⟪v, u⟫ := by
    dsimp only [u]; rw [inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hm_norm, one_mul,
      inner_eq_dotProduct_jc]
  rw [jadeObjective_def]
  have hterm (k : Fin p) :
      (v.ofLp ⬝ᵥ (T₀ k).mulVec v.ofLp) ^ 2 =
        (β ^ 2 * γ ^ 2 * Δ ^ 6 * (v.ofLp ⬝ᵥ m.ofLp) ^ 4) * m k ^ 2 := by
    dsimp only [T₀]; rw [hT₀ k, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, dotProduct_smul,
      dotProduct_smul, op_smul_eq_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm m.ofLp v.ofLp]
    dsimp only [β, γ, τ, Δ]; ring
  simp_rw [hterm, ← Finset.mul_sum, hsum_m, hvm, mul_pow]
  have hnorm4 : ‖m‖ ^ 4 * τ = τ ^ 3 := by dsimp only [τ]; ring
  calc β ^ 2 * γ ^ 2 * Δ ^ 6 * (‖m‖ ^ 4 * ⟪v, u⟫ ^ 4) * τ
      = β ^ 2 * γ ^ 2 * Δ ^ 6 * (‖m‖ ^ 4 * τ) * ⟪v, u⟫ ^ 4 := by ring
    _ = β ^ 2 * γ ^ 2 * Δ ^ 6 * τ ^ 3 * ⟪v, u⟫ ^ 4 := by rw [hnorm4]

private lemma jadeObjective_sub_le_of_norm_eq_one {p : ℕ}
    (T T₀ : Fin p → Matrix (Fin p) (Fin p) ℝ) {v : EuclideanSpace ℝ (Fin p)} (hv : ‖v‖ = 1) :
    |jadeObjective T v - jadeObjective T₀ v| ≤
      ∑ k : Fin p, (‖T k - T₀ k‖ + 2 * ‖T₀ k‖) * ‖T k - T₀ k‖ := by
  rw [jadeObjective_def, jadeObjective_def, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  set a := v.ofLp ⬝ᵥ (T k).mulVec v.ofLp
  set b := v.ofLp ⬝ᵥ (T₀ k).mulVec v.ofLp
  have hdiff : |a - b| ≤ ‖T k - T₀ k‖ := by
    rw [show a - b = v.ofLp ⬝ᵥ ((T k - T₀ k) *ᵥ v.ofLp) by
      dsimp only [a, b]; rw [Matrix.sub_mulVec, dotProduct_sub]]
    simpa only [hv, mul_one] using abs_dotProduct_mulVec_le v v (T k - T₀ k)
  have hb : |b| ≤ ‖T₀ k‖ := by simpa only [hv, mul_one] using abs_dotProduct_mulVec_le v v (T₀ k)
  have hsum : |a + b| ≤ ‖T k - T₀ k‖ + 2 * ‖T₀ k‖ := by
    calc |a + b| = |(a - b) + 2 * b| := by ring_nf
      _ ≤ |a - b| + |2 * b| := abs_add_le _ _
      _ = |a - b| + 2 * |b| := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ ‖T k - T₀ k‖ + 2 * ‖T₀ k‖ := add_le_add hdiff (by linarith)
  calc |a ^ 2 - b ^ 2| = |(a + b) * (a - b)| := by ring_nf
    _ = |a + b| * |a - b| := abs_mul _ _
    _ ≤ (‖T k - T₀ k‖ + 2 * ‖T₀ k‖) * ‖T k - T₀ k‖ :=
        mul_le_mul hsum hdiff (abs_nonneg _) (by positivity)

private lemma norm_hemisphere_sub_sq_le {p : ℕ} {v u : EuclideanSpace ℝ (Fin p)}
    (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) :
    let s : ℝ := if 0 ≤ ⟪v, u⟫ then 1 else -1
    ‖s • v - u‖ ^ 2 ≤ 2 * (1 - ⟪v, u⟫ ^ 4) := by
  intro s
  have hcs : |⟪v, u⟫| ≤ 1 := by simpa only [hv, hu, mul_one] using abs_real_inner_le_norm v u
  have hs_sq : s ^ 2 = 1 := by dsimp only [s]; split_ifs <;> norm_num
  have hs_dot : s * ⟪v, u⟫ = |⟪v, u⟫| := by
    dsimp only [s]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  have hsq : ‖s • v - u‖ ^ 2 = 2 * (1 - |⟪v, u⟫|) := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hs_sq, hv, hu,
      inner_smul_left, starRingEnd_apply, star_trivial, hs_dot]; ring
  have hle : ⟪v, u⟫ ^ 4 ≤ |⟪v, u⟫| := by
    have h0 : 0 ≤ |⟪v, u⟫| := abs_nonneg _
    have h1 : |⟪v, u⟫| ^ 2 ≤ |⟪v, u⟫| := by nlinarith
    have h2 : |⟪v, u⟫| ^ 4 ≤ |⟪v, u⟫| ^ 2 := by nlinarith [sq_nonneg |⟪v, u⟫|]
    have heq : |⟪v, u⟫| ^ 4 = ⟪v, u⟫ ^ 4 := by
      calc |⟪v, u⟫| ^ 4 = (|⟪v, u⟫| ^ 2) ^ 2 := by ring
        _ = (⟪v, u⟫ ^ 2) ^ 2 := by rw [sq_abs]
        _ = ⟪v, u⟫ ^ 4 := by ring
    linarith
  linarith

/-- **Consistency of sample 3-JADE unit-sphere maximizers**: for any unit maximizer sequence
$\mathbf{u}_n$ of the whitened sample 3-JADE objective, $s_n \mathbf{u}_n - \mathbf{u} = o_P(1)$
for $\mathbf{u} = \mathbf{m} / \|\mathbf{m}\|$ and hemisphere sign
$s_n = \mathrm{sgn}(\langle \mathbf{u}_n, \mathbf{u} \rangle) \in \{-1, 1\}$. -/
theorem jade_sample_consistency {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₁ α₂ : ℝ}
    (hα₂ : 0 < α₂) (hα : α₂ < α₁) (hsum : α₁ + α₂ = 1)
    {m : EuclideanSpace ℝ (Fin p)} (hm : m ≠ 0)
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hz : IsIIDGaussianLocationMixture P α₁ α₂ (-α₂ • m) (α₁ • m) 1 z)
    {u_n : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hu_n : ∀ n ω, IsJadeUnitMaximizer
      (sampleThirdMomentSliceMatrix (whitenSample (fun i : Fin n ↦ z i.1 ω))) (u_n n ω)) :
    let u := ‖m‖⁻¹ • m
    let s_z : ℕ → Ω → ℝ := fun n ω ↦ if 0 ≤ ⟪u_n n ω, u⟫ then 1 else -1
    IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ s_z n ω • u_n n ω - u) := by
  dsimp only
  have hα₁ : 0 ≤ α₁ := (alpha_one_pos hα₂ hα).le
  set u : EuclideanSpace ℝ (Fin p) := ‖m‖⁻¹ • m
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg m)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hm)]
  let μ_z := gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
  let T₀ := thirdMomentSliceMatrix (whitenMeasure μ_z)
  let β := mixtureBeta α₁ α₂; let γ := mixtureGamma α₁ α₂
  let τ := ‖m‖ ^ 2; let Δ := (1 + β * τ) ^ (-(1 : ℝ) / 2)
  have hβ := mixtureBeta_pos hα₂ hα; have hγ := mixtureGamma_pos hα
  have hτ : 0 < τ := sq_pos_of_pos (norm_pos_iff.mpr hm)
  have hΔ : 0 < Δ := Real.rpow_pos_of_pos (by positivity) _
  set c₀ : ℝ := β ^ 2 * γ ^ 2 * Δ ^ 6 * τ ^ 3
  have hc₀_pos : 0 < c₀ := by positivity
  let T_hat : ℕ → Ω → Fin p → Matrix (Fin p) (Fin p) ℝ :=
    fun n ω ↦ sampleThirdMomentSliceMatrix (whitenSample (fun i : Fin n ↦ z i.1 ω))
  have hT_o (k : Fin p) : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ T_hat n ω k - T₀ k) :=
    (std_sampleThirdMomentSlice_isBigOInProb hα₁ hα₂.le hsum m hz k).2
  let D : ℕ → Ω → ℝ := fun n ω ↦
    ∑ k : Fin p, (‖T_hat n ω k - T₀ k‖ + 2 * ‖T₀ k‖) * ‖T_hat n ω k - T₀ k‖
  have hD_o : IsLittleOInProb (fun _ : ℕ ↦ P) D := isLittleOInProb_sum fun k ↦
    ((IsBigOInProb.of_isLittleOInProb (isLittleOInProb_norm_iff.mpr (hT_o k))).add
      (IsBigOInProb.const _)).mul_isLittleOInProb (isLittleOInProb_norm_iff.mpr (hT_o k))
  rw [isLittleOInProb_def]; intro ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    ((isLittleOInProb_def _ _).mp hD_o (c₀ / 4 * ε ^ 2) (by positivity))
  refine measureReal_mono
    (s₁ := {ω | ε ≤ ‖(if 0 ≤ ⟪u_n n ω, u⟫ then (1 : ℝ) else -1) • u_n n ω - u‖})
    (s₂ := {ω | c₀ / 4 * ε ^ 2 ≤ ‖D n ω‖}) (fun ω hω ↦ ?_) (measure_ne_top P _)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  obtain ⟨hun_norm, hun_max⟩ := (isJadeUnitMaximizer_iff _ _).mp (hu_n n ω)
  have hobj_u : jadeObjective T₀ u = c₀ := by
    rw [jadeObjective_whitenMeasure_std_eq hα₁ hα₂.le hsum hm u, real_inner_self_eq_norm_sq, hu]
    dsimp only [c₀, β, γ, Δ, τ]
    rw [neg_div]
    ring
  have hobj_un : jadeObjective T₀ (u_n n ω) = c₀ * ⟪u_n n ω, u⟫ ^ 4 :=
    jadeObjective_whitenMeasure_std_eq hα₁ hα₂.le hsum hm (u_n n ω)
  have hd1 := jadeObjective_sub_le_of_norm_eq_one (T_hat n ω) T₀ hu
  have hd2 := jadeObjective_sub_le_of_norm_eq_one (T_hat n ω) T₀ hun_norm
  have hle_max := hun_max u hu
  have hobj_gap : c₀ * (1 - ⟪u_n n ω, u⟫ ^ 4) ≤ 2 * D n ω := by
    have h1 : jadeObjective T₀ u - jadeObjective (T_hat n ω) u ≤ D n ω := by
      have := (neg_le_abs (jadeObjective (T_hat n ω) u - jadeObjective T₀ u)).trans hd1; linarith
    have h2 : jadeObjective (T_hat n ω) (u_n n ω) - jadeObjective T₀ (u_n n ω) ≤ D n ω :=
      (le_abs_self _).trans hd2
    have hcalc : c₀ * (1 - ⟪u_n n ω, u⟫ ^ 4) =
        (jadeObjective T₀ u - jadeObjective (T_hat n ω) u) +
        (jadeObjective (T_hat n ω) u - jadeObjective (T_hat n ω) (u_n n ω)) +
        (jadeObjective (T_hat n ω) (u_n n ω) - jadeObjective T₀ (u_n n ω)) := by
      rw [hobj_u, hobj_un]; ring
    linarith
  have hnorm_sq_le := norm_hemisphere_sub_sq_le hun_norm hu
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ by positivity)]
  have hε2 : ε ^ 2 ≤ ‖(if 0 ≤ ⟪u_n n ω, u⟫ then (1 : ℝ) else -1) • u_n n ω - u‖ ^ 2 :=
    pow_le_pow_left₀ hε.le hω 2
  nlinarith

end JadeConsistency

end Papers.arxiv_2508_02412

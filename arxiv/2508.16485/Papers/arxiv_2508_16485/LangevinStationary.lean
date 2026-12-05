module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilian Scott, Dáire O'Kane, Andraž
   Jelinčič, James Foster, "Underdamped Langevin MCMC with third order convergence",
   arXiv:2508.16485 (v1), https://arxiv.org/abs/2508.16485. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2508_16485.LangevinKolmogorov
import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.PathwiseFlowRegularity
import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.KolmogorovClassical
import TauCeti.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Stationarity and Gibbs Measure Invariance for Underdamped Langevin Diffusion

This module proves invariance of `gibbsMeasure f u` under the underdamped Langevin flow `uldFlow`
and arbitrary strong solutions satisfying `SolvesULD` (`eq:ULD`), extending the compact-support
Kolmogorov IBP identity from `LangevinKolmogorov.lean` via radial cutoffs, time integration,
smooth-potential approximation, bounded-continuous extension, and piecewise linear Brownian
disintegration, all under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2508.16485».hasLaw_uldFlow_gibbsMeasure`: invariance of `gibbsMeasure f u` under
  `uldFlow f γ u W x₀ v₀ t`.
* `Papers.«arxiv-2508.16485».hasLaw_uldPos_targetGibbsMeasure`,
  `Papers.«arxiv-2508.16485».hasLaw_uldVel_gaussianVec`,
  `Papers.«arxiv-2508.16485».hasLaw_uldVel_coord_gaussianReal`: position, velocity, and
  coordinate stationary laws.
* `Papers.«arxiv-2508.16485».HasLaw.uldFlow_gibbsMeasure_of_filtered`,
  `Papers.«arxiv-2508.16485».SolvesULD.hasLaw_gibbsMeasure`: filtered-Brownian and `SolvesULD`
  stationarity corollaries.

## Source correspondence

* Section 1 (`eq:target_distribution`, `eq:ULD`) and Section 2.3–Appendix A in
  `arXiv:2508.16485v1`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_16485

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace MatrixOrder

section KolmogorovInvariance

private lemma contDiff_two_bounds_of_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ₀ : E → ℝ} (hφ₀ : ContDiff ℝ 2 φ₀)
    (hsupp : HasCompactSupport φ₀) :
    ∃ M₀ M₁ M₂ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      (∀ y, |φ₀ y| ≤ M₀) ∧ (∀ y, ‖fderiv ℝ φ₀ y‖ ≤ M₁) ∧
        (∀ y, ‖iteratedFDeriv ℝ 2 φ₀ y‖ ≤ M₂) := by
  obtain ⟨M₀, hM₀⟩ := hφ₀.continuous.bounded_above_of_compact_support hsupp
  obtain ⟨M₁, hM₁⟩ := ((hφ₀.of_le one_le_two).continuous_fderiv
    one_ne_zero).bounded_above_of_compact_support (hsupp.fderiv ℝ)
  obtain ⟨M₂, hM₂⟩ := (hφ₀.continuous_iteratedFDeriv
    le_rfl).bounded_above_of_compact_support (hsupp.iteratedFDeriv (𝕜 := ℝ) 2)
  exact ⟨max M₀ 0, max M₁ 0, max M₂ 0, le_max_right _ _, le_max_right _ _, le_max_right _ _,
    fun y ↦ (Real.norm_eq_abs _ ▸ hM₀ y).trans (le_max_left _ _),
    fun y ↦ (hM₁ y).trans (le_max_left _ _), fun y ↦ (hM₂ y).trans (le_max_left _ _)⟩

private lemma fderiv_mul_and_fderiv_two_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {χ u : E → ℝ} (hχ : ContDiff ℝ 2 χ) (hu : ContDiff ℝ 2 u) (z : E) :
    fderiv ℝ (fun y ↦ χ y * u y) z = χ z • fderiv ℝ u z + u z • fderiv ℝ χ z ∧
      fderiv ℝ (fderiv ℝ (fun y ↦ χ y * u y)) z =
        χ z • fderiv ℝ (fderiv ℝ u) z + (fderiv ℝ χ z).smulRight (fderiv ℝ u z) +
          (u z • fderiv ℝ (fderiv ℝ χ) z + (fderiv ℝ u z).smulRight (fderiv ℝ χ z)) := by
  have hχ1 := hχ.of_le one_le_two; have hu1 := hu.of_le one_le_two
  have hd : ∀ y, fderiv ℝ (fun w ↦ χ w * u w) y = χ y • fderiv ℝ u y + u y • fderiv ℝ χ y :=
    fun y ↦ by
      change fderiv ℝ (χ * u) y = _
      exact ((hχ1.differentiable one_ne_zero y).hasFDerivAt.mul
        (hu1.differentiable one_ne_zero y).hasFDerivAt).fderiv
  refine ⟨hd z, ?_⟩
  have hχ2 := (hχ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z
  have hu2 := (hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z
  have h1 := ((hχ1.differentiable one_ne_zero z).hasFDerivAt.smul hu2.hasFDerivAt).add
    ((hu1.differentiable one_ne_zero z).hasFDerivAt.smul hχ2.hasFDerivAt)
  exact (h1.congr_of_eventuallyEq (.of_forall hd)).fderiv

private lemma spatialHessianMatrix_const_time {d : ℕ}
    (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    TauCeti.PDE.spatialHessianMatrix (fun _ ↦ v s) s z =
      TauCeti.PDE.spatialHessianMatrix v s z := by
  ext i j; simp [TauCeti.PDE.spatialHessianMatrix_apply]

private lemma abs_kolmogorovOperator_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (φ₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (s : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    |kolmogorovOperator A φ₁ s z r (gradient (v s) z)
        (TauCeti.PDE.spatialHessianMatrix v s z)| ≤
      ‖fderiv ℝ (v s) z‖ * ‖φ₁ z‖ +
        (∑ i : Fin d, ∑ j : Fin d, |A i j|) * ‖fderiv ℝ (fderiv ℝ (v s)) z‖ := by
  rw [kolmogorovOperator_apply, inner_gradient_left]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (fderiv ℝ (v s) z) (φ₁ z)
  · rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [TauCeti.PDE.spatialHessianMatrix_apply, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h1 := ContinuousLinearMap.le_opNorm
      (fderiv ℝ (fderiv ℝ (v s)) z (EuclideanSpace.single i 1))
      (EuclideanSpace.single j (1 : ℝ))
    have h2 := ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ (v s)) z)
      (EuclideanSpace.single i (1 : ℝ))
    simp only [Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one] at h1 h2
    exact h1.trans h2

private lemma kolmogorovExpectationSolution_regularity {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {M₁ γ u L₂ : ℝ} (ha2 : HasPotentialA2 M₁ f) (hL₂ : 0 ≤ L₂)
    (hbd : ∀ z, ‖iteratedFDeriv ℝ 2 (uldDrift f γ u) z‖ ≤ L₂)
    (hf_c2 : ContDiff ℝ 2 (uldDrift f γ u))
    {φ₀ : EuclideanSpace ℝ (Fin (d + d)) → ℝ} (hφ₀_c2 : ContDiff ℝ 2 φ₀)
    {M₀ M₁' M₂' : ℝ} (_hM₀ : 0 ≤ M₀) (hM₁' : 0 ≤ M₁') (hM₂' : 0 ≤ M₂')
    (hφ₀_bd : ∀ y, |φ₀ y| ≤ M₀) (hφ₀_d1 : ∀ y, ‖fderiv ℝ φ₀ y‖ ≤ M₁')
    (hφ₀_d2 : ∀ y, ‖iteratedFDeriv ℝ 2 φ₀ y‖ ≤ M₂') {t : ℝ} (ht : 0 ≤ t) :
    let v := kolmogorovExpectationSolution (uldDiffMatrix d γ u) φ₀ (uldDrift f γ u)
    let K : ℝ≥0 := (1 + |γ| + |u| * M₁).toNNReal
    let D₁ : ℝ := M₁' * Real.exp (K * t)
    let D₂ : ℝ := M₂' * Real.exp (2 * K * t) + M₁' * (L₂ * t * Real.exp (3 * K * t))
    ∀ s ∈ Icc 0 t,
      ContDiff ℝ 2 (v s) ∧ (∀ z, |v s z| ≤ M₀) ∧ (∀ z, ‖fderiv ℝ (v s) z‖ ≤ D₁) ∧
        (∀ z, ‖fderiv ℝ (fderiv ℝ (v s)) z‖ ≤ D₂) := by
  intro v K D₁ D₂ s hs
  have hW := isStandardBrownianVec_canonical (d + d)
  have : IsProbabilityMeasure (canonicalBrownianMeasure (d + d)) := hW.isProbabilityMeasure
  have hlip := lipschitzWith_uldDrift ha2 γ u
  have hv_eq : v s = fun y ↦ ∫ a, φ₀ (pathwiseFlow (uldDrift f γ u)
      (fun r ↦ Matrix.toEuclideanLin (diffSqrt (uldDiffMatrix d γ u))
        (canonicalBrownianProcess (d + d) r a)) y s) ∂(canonicalBrownianMeasure (d + d)) :=
    funext fun y ↦ kolmogorovExpectationSolution_def _ _ _ s y
  have hreg := hW.hasFDerivAt_fderiv_and_contDiff_two_integral_pathwiseFlow hφ₀_c2 hφ₀_bd hM₁'
    hM₂' hφ₀_d1 hφ₀_d2 hlip hf_c2 hL₂ hbd (diffSqrt (uldDiffMatrix d γ u)) hs.1
  rw [← hv_eq] at hreg
  refine ⟨hreg.2.1, fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [hv_eq, ← Real.norm_eq_abs]
    calc ‖∫ a, φ₀ (pathwiseFlow _ _ z s) ∂(canonicalBrownianMeasure (d + d))‖
        ≤ ∫ _a, M₀ ∂(canonicalBrownianMeasure (d + d)) :=
          norm_integral_le_of_norm_le (integrable_const _) (.of_forall fun _ ↦ by
            rw [Real.norm_eq_abs]; exact hφ₀_bd _)
      _ = M₀ := by simp
  · have hg := hW.norm_gradient_integral_pathwiseFlow_le (hφ₀_c2.of_le one_le_two) hφ₀_bd hM₁'
      hφ₀_d1 hlip (hf_c2.of_le one_le_two) (diffSqrt (uldDiffMatrix d γ u)) hs.1 z
    rw [← hv_eq] at hg
    have hnorm : ‖fderiv ℝ (v s) z‖ = ‖gradient (v s) z‖ := by simp [gradient]
    rw [hnorm]
    exact hg.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 K.coe_nonneg)) hM₁')
  · have h2 := hreg.2.2 z
    rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at h2
    have hKs : (K : ℝ) * s ≤ (K : ℝ) * t := mul_le_mul_of_nonneg_left hs.2 K.coe_nonneg
    refine h2.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by dsimp only [K]; linarith)) hM₂'
    · refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hs.2 hL₂)
        (Real.exp_le_exp.mpr (by dsimp only [K]; linarith))
        (Real.exp_pos _).le (mul_nonneg hL₂ ht)) hM₁'

private def radialCutoff (d n : ℕ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (((n : ℝ) + 1)⁻¹ • z)

private lemma radialCutoff_props (d : ℕ) :
    let Z := EuclideanSpace ℝ (Fin d)
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      (∀ n, ContDiff ℝ 2 (radialCutoff d n)) ∧
      (∀ n, HasCompactSupport (radialCutoff d n)) ∧
      (∀ n (z : Z), |radialCutoff d n z| ≤ 1) ∧
      (∀ n (z : Z), ‖fderiv ℝ (radialCutoff d n) z‖ ≤ C₁) ∧
      (∀ n (z : Z), ‖fderiv ℝ (fderiv ℝ (radialCutoff d n)) z‖ ≤ C₂) ∧
      (∀ z : Z, Tendsto (fun n ↦ radialCutoff d n z) atTop (𝓝 1)) ∧
      (∀ z : Z, Tendsto (fun n ↦ fderiv ℝ (radialCutoff d n) z) atTop (𝓝 0)) ∧
      (∀ z : Z, Tendsto (fun n ↦ fderiv ℝ (fderiv ℝ (radialCutoff d n)) z) atTop (𝓝 0)) := by
  intro Z
  let β : ContDiffBump (0 : Z) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨_, C₁, C₂, _, hC₁, hC₂, _, hβ_d1, hβ_d2⟩ :=
    contDiff_two_bounds_of_hasCompactSupport (β.contDiff (n := 2)) β.hasCompactSupport
  let α : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let S : ℕ → Z →L[ℝ] Z := fun n ↦ α n • ContinuousLinearMap.id ℝ Z
  have hα_pos : ∀ n, 0 < α n := fun n ↦ inv_pos.mpr (by positivity)
  have hα_le1 : ∀ n, α n ≤ 1 := fun n ↦
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hS_norm : ∀ n, ‖S n‖ ≤ α n := fun n ↦
    (norm_smul_le (α n) _).trans (by
      rw [Real.norm_of_nonneg (hα_pos n).le]
      exact mul_le_of_le_one_right (hα_pos n).le ContinuousLinearMap.norm_id_le)
  have hα_tend : Tendsto α atTop (𝓝 0) := by
    simpa [α] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have heq : ∀ n, radialCutoff d n = fun z ↦ β (S n z) := fun n ↦ rfl
  have hd1_eq : ∀ n z, fderiv ℝ (radialCutoff d n) z = (fderiv ℝ β (S n z)).comp (S n) :=
    fun n z ↦ by
      rw [heq n]
      exact (((β.contDiff (n := 1)).differentiable one_ne_zero (S n z)).hasFDerivAt.comp z
        (S n).hasFDerivAt).fderiv
  have hd2_le : ∀ n z, ‖fderiv ℝ (fderiv ℝ (radialCutoff d n)) z‖ ≤ C₂ * (α n) ^ 2 := fun n z ↦ by
    rw [heq n]
    change ‖fderiv ℝ (fderiv ℝ (β ∘ ⇑(S n))) z‖ ≤ _
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv,
      (S n).iteratedFDeriv_comp_right (β.contDiff (n := 2)) z le_rfl]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_fin]
    exact mul_le_mul (hβ_d2 _) (pow_le_pow_left₀ (norm_nonneg _) (hS_norm n) 2)
      (by positivity) hC₂
  refine ⟨C₁, C₂, hC₁, hC₂, fun n ↦ (β.contDiff (n := 2)).comp (S n).contDiff,
    fun n ↦ β.hasCompactSupport.comp_smul (hα_pos n).ne',
    fun n z ↦ by rw [heq n, abs_of_nonneg β.nonneg]; exact β.le_one,
    fun n z ↦ by
      rw [hd1_eq]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hβ_d1 _) ((hS_norm n).trans (hα_le1 n)) (norm_nonneg _) hC₁) |>.trans_eq
        (mul_one _),
    fun n z ↦ (hd2_le n z).trans (mul_le_of_le_one_right hC₂
      (pow_le_one₀ (hα_pos n).le (hα_le1 n))),
    fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩
  · have hb0 : β 0 = 1 := β.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
    have h0 : Tendsto (fun n ↦ S n z) atTop (𝓝 0) := by
      simpa [S] using hα_tend.smul_const z
    exact hb0 ▸ (β.continuous.tendsto 0).comp h0
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using hα_tend.const_mul C₁)
    rw [hd1_eq]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hβ_d1 _) (hS_norm n)
      (norm_nonneg _) hC₁)
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ hd2_le n z)
      (by simpa using (hα_tend.pow 2).const_mul C₂)

private lemma kolmogorovOperator_cutoff_tendsto {d : ℕ}
    {v : EuclideanSpace ℝ (Fin (d + d)) → ℝ} (hv_c2 : ContDiff ℝ 2 v)
    (A : Matrix (Fin (d + d)) (Fin (d + d)) ℝ)
    (φ₁ : EuclideanSpace ℝ (Fin (d + d)) → EuclideanSpace ℝ (Fin (d + d)))
    (s : ℝ) (z : EuclideanSpace ℝ (Fin (d + d))) :
    Tendsto (fun n ↦ kolmogorovOperator A φ₁ s z (radialCutoff (d + d) n z * v z)
        (gradient (fun y ↦ radialCutoff (d + d) n y * v y) z)
        (TauCeti.PDE.spatialHessianMatrix (fun _ y ↦ radialCutoff (d + d) n y * v y) s z))
      atTop (𝓝 (kolmogorovOperator A φ₁ s z (v z) (gradient v z)
        (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ v) s z))) := by
  let Z := EuclideanSpace ℝ (Fin (d + d))
  obtain ⟨_, _, _, _, hχ_c2, _, _, _, _, hχ_tend, hχ_d1_tend, hχ_d2_tend⟩ :=
    radialCutoff_props (d + d)
  have hgrad_tend : Tendsto (fun n ↦ gradient (fun y ↦ radialCutoff (d + d) n y * v y) z) atTop
      (𝓝 (gradient v z)) := by
    have hfd : ∀ n, fderiv ℝ (fun y ↦ radialCutoff (d + d) n y * v y) z =
        radialCutoff (d + d) n z • fderiv ℝ v z + v z • fderiv ℝ (radialCutoff (d + d) n) z :=
      fun n ↦ (fderiv_mul_and_fderiv_two_mul (hχ_c2 n) hv_c2 z).1
    have hfd_tend : Tendsto (fun n ↦ fderiv ℝ (fun y ↦ radialCutoff (d + d) n y * v y) z) atTop
        (𝓝 (fderiv ℝ v z)) := by
      simp_rw [hfd]
      have h1 := (hχ_tend z).smul_const (fderiv ℝ v z)
      have h2 := (hχ_d1_tend z).const_smul (v z)
      rw [one_smul] at h1; rw [smul_zero] at h2
      simpa using h1.add h2
    exact ((InnerProductSpace.toDual ℝ Z).symm.continuous.tendsto _).comp hfd_tend
  have hhess_tend : ∀ i j, Tendsto
      (fun n ↦ TauCeti.PDE.spatialHessianMatrix
        (fun _ y ↦ radialCutoff (d + d) n y * v y) s z i j) atTop
      (𝓝 (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ v) s z i j)) := fun i j ↦ by
    simp only [TauCeti.PDE.spatialHessianMatrix_apply]
    have hfd2 : ∀ n, fderiv ℝ (fderiv ℝ (fun y ↦ radialCutoff (d + d) n y * v y)) z =
        radialCutoff (d + d) n z • fderiv ℝ (fderiv ℝ v) z +
          (fderiv ℝ (radialCutoff (d + d) n) z).smulRight (fderiv ℝ v z) +
          (v z • fderiv ℝ (fderiv ℝ (radialCutoff (d + d) n)) z +
            (fderiv ℝ v z).smulRight (fderiv ℝ (radialCutoff (d + d) n) z)) :=
      fun n ↦ (fderiv_mul_and_fderiv_two_mul (hχ_c2 n) hv_c2 z).2
    have hsm1 : Continuous (fun L : Z →L[ℝ] ℝ ↦ L.smulRight (fderiv ℝ v z)) :=
      ((ContinuousLinearMap.smulRightL ℝ Z (Z →L[ℝ] ℝ)).flip (fderiv ℝ v z)).continuous
    have hsm2 : Continuous (fun L : Z →L[ℝ] ℝ ↦ (fderiv ℝ v z).smulRight L) :=
      (ContinuousLinearMap.smulRightL ℝ Z (Z →L[ℝ] ℝ) (fderiv ℝ v z)).continuous
    have hfd2_tend : Tendsto
        (fun n ↦ fderiv ℝ (fderiv ℝ (fun y ↦ radialCutoff (d + d) n y * v y)) z) atTop
        (𝓝 (fderiv ℝ (fderiv ℝ v) z)) := by
      simp_rw [hfd2]
      have t1 := (hχ_tend z).smul_const (fderiv ℝ (fderiv ℝ v) z)
      have t2 := (hsm1.tendsto 0).comp (hχ_d1_tend z)
      have t3 := (hχ_d2_tend z).const_smul (v z)
      have t4 := (hsm2.tendsto 0).comp (hχ_d1_tend z)
      rw [one_smul] at t1; rw [ContinuousLinearMap.zero_smulRight] at t2
      rw [smul_zero] at t3; rw [ContinuousLinearMap.smulRight_zero] at t4
      simpa using (t1.add t2).add (t3.add t4)
    have hev : Continuous (fun M : Z →L[ℝ] Z →L[ℝ] ℝ ↦
        M (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).continuous.comp
        (ContinuousLinearMap.apply ℝ (Z →L[ℝ] ℝ) (EuclideanSpace.single i 1)).continuous
    exact (hev.tendsto _).comp hfd2_tend
  simp only [kolmogorovOperator_apply]
  exact (hgrad_tend.inner tendsto_const_nhds).add (tendsto_finsetSum _ fun i _ ↦
    tendsto_finsetSum _ fun j _ ↦ tendsto_const_nhds.mul (hhess_tend i j))

private lemma integral_kolmogorovOperator_cutoff_eq_zero {d : ℕ} {m M₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cd : ContDiff ℝ (⊤ : ℕ∞) f)
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f) {γ u : ℝ} (hu : 0 < u) (s : ℝ)
    (vs : EuclideanSpace ℝ (Fin (d + d)) → ℝ) (hvs_c2 : ContDiff ℝ 2 vs)
    {D₀ D₁ D₂ : ℝ} (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁) (_hD₂ : 0 ≤ D₂)
    (hvs_bd : ∀ z, |vs z| ≤ D₀) (hvs_d1 : ∀ z, ‖fderiv ℝ vs z‖ ≤ D₁)
    (hvs_d2 : ∀ z, ‖fderiv ℝ (fderiv ℝ vs) z‖ ≤ D₂) :
    ∫ z : EuclideanSpace ℝ (Fin (d + d)),
      kolmogorovOperator (uldDiffMatrix d γ u) (uldDrift f γ u) s z
        (vs z) (gradient vs z) (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ vs) s z) *
        gibbsWeight f u z = 0 := by
  let Z := EuclideanSpace ℝ (Fin (d + d))
  obtain ⟨C₁, C₂, hC₁, _, hχ_c2, hχ_supp, hχ_bd, hχ_d1, hχ_d2, _, _, _⟩ :=
    radialCutoff_props (d + d)
  let K : ℝ≥0 := (1 + |γ| + |u| * M₁).toNNReal
  let E₁ : ℝ := D₁ + D₀ * C₁; let E₂ : ℝ := D₂ + 2 * C₁ * D₁ + D₀ * C₂
  let A_sum : ℝ := ∑ i : Fin (d + d), ∑ j : Fin (d + d), |uldDiffMatrix d γ u i j|
  let dom : Z → ℝ := fun z ↦
    (E₁ * (‖uldDrift f γ u 0‖ + (K : ℝ) * ‖z‖) + A_sum * E₂) * gibbsWeight f u z
  have hdom_int : Integrable dom volume := by
    have h0 := integrable_pow_mul_gibbsWeight ha1 hu 0
    have h1 := integrable_pow_mul_gibbsWeight ha1 hu 1
    simp only [pow_zero, one_mul, pow_one] at h0 h1
    refine Integrable.congr (((h0.const_mul (E₁ * ‖uldDrift f γ u 0‖ + A_sum * E₂))).add
      (h1.const_mul (E₁ * (K : ℝ)))) (.of_forall fun z ↦ by dsimp only [Pi.add_apply, dom]; ring)
  let g : ℕ → Z → ℝ := fun n z ↦ radialCutoff (d + d) n z * vs z
  have hzero : ∀ n, ∫ z : Z,
      kolmogorovOperator (uldDiffMatrix d γ u) (uldDrift f γ u) s z
        (g n z) (gradient (g n) z) (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ g n) s z) *
        gibbsWeight f u z = 0 := fun n ↦
    integral_kolmogorovOperator_mul_gibbsWeight_eq_zero_of_hasCompactSupport hf_cd hu s
      ((hχ_c2 n).mul hvs_c2) ((hχ_supp n).mul_right)
  have hw_cont : Continuous (gibbsWeight f u) := by
    have heq : gibbsWeight f u = fun z ↦ Real.exp
        (-(f (phaseFst d z) + (1 / (2 * u)) * ‖phaseSnd d z‖ ^ 2)) :=
      funext fun z ↦ by rw [gibbsWeight_def, gibbsPotential_apply]
    rw [heq]
    exact Real.continuous_exp.comp (((ha1.differentiable.continuous.comp
      (phaseFst d).continuous).add (continuous_const.mul
        ((phaseSnd d).continuous.norm.pow 2))).neg)
  have hw_nn : ∀ z, 0 ≤ gibbsWeight f u z := fun z ↦ by
    rw [gibbsWeight_def]; exact (Real.exp_pos _).le
  have hdrift_cont : Continuous (uldDrift f γ u) := (lipschitzWith_uldDrift ha2 γ u).continuous
  have h_tend_int : Tendsto (fun n ↦ ∫ z : Z,
      kolmogorovOperator (uldDiffMatrix d γ u) (uldDrift f γ u) s z
        (g n z) (gradient (g n) z) (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ g n) s z) *
        gibbsWeight f u z) atTop
      (𝓝 (∫ z : Z, kolmogorovOperator (uldDiffMatrix d γ u) (uldDrift f γ u) s z
        (vs z) (gradient vs z) (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ vs) s z) *
        gibbsWeight f u z)) := by
    refine tendsto_integral_of_dominated_convergence dom (fun n ↦ ?_) hdom_int
      (fun n ↦ .of_forall fun z ↦ ?_) (.of_forall fun z ↦
        (kolmogorovOperator_cutoff_tendsto hvs_c2 (uldDiffMatrix d γ u)
          (uldDrift f γ u) s z).mul_const (gibbsWeight f u z))
    · have hg_c2 := (hχ_c2 n).mul hvs_c2
      have hgrad_c : Continuous (gradient (g n)) :=
        (InnerProductSpace.toDual ℝ Z).symm.continuous.comp
          ((hg_c2.of_le one_le_two).continuous_fderiv one_ne_zero)
      have hhess_c : ∀ i j, Continuous
          (fun z ↦ TauCeti.PDE.spatialHessianMatrix (fun _ ↦ g n) s z i j) := fun i j ↦ by
        simp only [TauCeti.PDE.spatialHessianMatrix_apply]
        exact ((((hg_c2.fderiv_right (m := 1) (by norm_num)).continuous_fderiv
          one_ne_zero).clm_apply continuous_const).clm_apply continuous_const)
      have hL_c : Continuous (fun z ↦ kolmogorovOperator (uldDiffMatrix d γ u) (uldDrift f γ u) s z
          (g n z) (gradient (g n) z) (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ g n) s z)) := by
        simp only [kolmogorovOperator_apply]
        exact (hgrad_c.inner hdrift_cont).add (continuous_finsetSum _ fun i _ ↦
          continuous_finsetSum _ fun j _ ↦ continuous_const.mul (hhess_c i j))
      exact (hL_c.mul hw_cont).measurable.aestronglyMeasurable
    · obtain ⟨hd1, hd2⟩ := fderiv_mul_and_fderiv_two_mul (hχ_c2 n) hvs_c2 z
      have hfd1_le : ‖fderiv ℝ (g n) z‖ ≤ E₁ := by
        rw [show g n = fun y ↦ radialCutoff (d + d) n y * vs y from rfl, hd1]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        have h1 := mul_le_mul (hχ_bd n z) (hvs_d1 z) (norm_nonneg _) zero_le_one
        have h2 := mul_le_mul (hvs_bd z) (hχ_d1 n z) (norm_nonneg _) hD₀
        dsimp only [E₁]; linarith
      have hfd2_le : ‖fderiv ℝ (fderiv ℝ (g n)) z‖ ≤ E₂ := by
        have hsr : ∀ (L₁ L₂ : Z →L[ℝ] ℝ), ‖L₁.smulRight L₂‖ ≤ ‖L₁‖ * ‖L₂‖ := fun L₁ L₂ ↦
          ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ by
            rw [ContinuousLinearMap.smulRight_apply, norm_smul]
            exact (mul_le_mul_of_nonneg_right (L₁.le_opNorm x) (norm_nonneg _)).trans_eq
              (by ring)
        rw [show g n = fun y ↦ radialCutoff (d + d) n y * vs y from rfl, hd2]
        have t1 : ‖radialCutoff (d + d) n z • fderiv ℝ (fderiv ℝ vs) z‖ ≤ D₂ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact (mul_le_mul (hχ_bd n z) (hvs_d2 z) (norm_nonneg _) zero_le_one).trans_eq
            (one_mul D₂)
        have t2 : ‖(fderiv ℝ (radialCutoff (d + d) n) z).smulRight (fderiv ℝ vs z)‖ ≤ C₁ * D₁ :=
          (hsr _ _).trans (mul_le_mul (hχ_d1 n z) (hvs_d1 z) (norm_nonneg _) hC₁)
        have t3 : ‖vs z • fderiv ℝ (fderiv ℝ (radialCutoff (d + d) n)) z‖ ≤ D₀ * C₂ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (hvs_bd z) (hχ_d2 n z) (norm_nonneg _) hD₀
        have t4 : ‖(fderiv ℝ vs z).smulRight (fderiv ℝ (radialCutoff (d + d) n) z)‖ ≤ C₁ * D₁ :=
          (hsr _ _).trans
            ((mul_le_mul (hvs_d1 z) (hχ_d1 n z) (norm_nonneg _) hD₁).trans_eq (mul_comm D₁ C₁))
        have hn1 := norm_add_le
          (radialCutoff (d + d) n z • fderiv ℝ (fderiv ℝ vs) z +
            (fderiv ℝ (radialCutoff (d + d) n) z).smulRight (fderiv ℝ vs z))
          (vs z • fderiv ℝ (fderiv ℝ (radialCutoff (d + d) n)) z +
            (fderiv ℝ vs z).smulRight (fderiv ℝ (radialCutoff (d + d) n) z))
        have hn2 := norm_add_le (radialCutoff (d + d) n z • fderiv ℝ (fderiv ℝ vs) z)
          ((fderiv ℝ (radialCutoff (d + d) n) z).smulRight (fderiv ℝ vs z))
        have hn3 := norm_add_le (vs z • fderiv ℝ (fderiv ℝ (radialCutoff (d + d) n)) z)
          ((fderiv ℝ vs z).smulRight (fderiv ℝ (radialCutoff (d + d) n) z))
        dsimp only [E₂]; linarith
      have hdrift_bd : ‖uldDrift f γ u z‖ ≤ ‖uldDrift f γ u 0‖ + (K : ℝ) * ‖z‖ := by
        have h1 := (lipschitzWith_uldDrift ha2 γ u).norm_sub_le z 0
        have h2 := norm_sub_norm_le (uldDrift f γ u z) (uldDrift f γ u 0)
        simp only [sub_zero] at h1; linarith
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hw_nn z)]
      refine mul_le_mul_of_nonneg_right
        ((abs_kolmogorovOperator_le _ _ s z (g n z) (fun _ ↦ g n)).trans ?_) (hw_nn z)
      exact add_le_add (mul_le_mul hfd1_le hdrift_bd (norm_nonneg _) (by positivity [hD₀, hD₁]))
        (mul_le_mul_of_nonneg_left hfd2_le (Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  exact tendsto_nhds_unique h_tend_int (by simp only [hzero, tendsto_const_nhds_iff])

private lemma integral_kolmogorovOperator_kolmogorovExpectationSolution_eq_zero {d : ℕ} {m M₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cd : ContDiff ℝ (⊤ : ℕ∞) f)
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f) {γ u L₂ : ℝ}
    (hu : 0 < u) (hL₂ : 0 ≤ L₂) (hbd : ∀ z, ‖iteratedFDeriv ℝ 2 (uldDrift f γ u) z‖ ≤ L₂)
    (hf_c2 : ContDiff ℝ 2 (uldDrift f γ u))
    {φ₀ : EuclideanSpace ℝ (Fin (d + d)) → ℝ} (hφ₀_c2 : ContDiff ℝ 2 φ₀)
    (hφ₀_supp : HasCompactSupport φ₀) {s : ℝ} (hs : 0 ≤ s) :
    let v := kolmogorovExpectationSolution (uldDiffMatrix d γ u) φ₀ (uldDrift f γ u)
    ∫ z : EuclideanSpace ℝ (Fin (d + d)),
      kolmogorovOperator (uldDiffMatrix d γ u) (uldDrift f γ u) s z
        (v s z) (gradient (v s) z) (TauCeti.PDE.spatialHessianMatrix v s z) *
        gibbsWeight f u z = 0 := by
  intro v
  obtain ⟨M₀, M₁', M₂', hM₀, hM₁', hM₂', hφ₀_bd, hφ₀_d1, hφ₀_d2⟩ :=
    contDiff_two_bounds_of_hasCompactSupport hφ₀_c2 hφ₀_supp
  obtain ⟨hv_c2, hv_bd, hv_d1, hv_d2⟩ := kolmogorovExpectationSolution_regularity ha2 hL₂ hbd
    hf_c2 hφ₀_c2 hM₀ hM₁' hM₂' hφ₀_bd hφ₀_d1 hφ₀_d2 hs s ⟨hs, le_rfl⟩
  have h_eq : (∫ z : EuclideanSpace ℝ (Fin (d + d)),
      kolmogorovOperator (uldDiffMatrix d γ u) (uldDrift f γ u) s z
        (v s z) (gradient (v s) z) (TauCeti.PDE.spatialHessianMatrix v s z) *
        gibbsWeight f u z) =
      ∫ z : EuclideanSpace ℝ (Fin (d + d)),
        kolmogorovOperator (uldDiffMatrix d γ u) (uldDrift f γ u) s z
          (v s z) (gradient (v s) z)
          (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ v s) s z) * gibbsWeight f u z :=
    integral_congr_ae (.of_forall fun z ↦ by
      dsimp only; rw [← spatialHessianMatrix_const_time v s z])
  rw [h_eq]
  exact integral_kolmogorovOperator_cutoff_eq_zero hf_cd ha1 ha2 hu s (v s) hv_c2
    hM₀ (by positivity [hM₁']) (by positivity [hM₂', hL₂, hs]) hv_bd hv_d1 hv_d2

private lemma integral_kolmogorovExpectationSolution_eq_of_smooth {d : ℕ} {m M₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cd : ContDiff ℝ (⊤ : ℕ∞) f)
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f) {γ u L₂ : ℝ}
    (hγ : 0 ≤ γ) (hu : 0 < u) (hL₂ : 0 ≤ L₂)
    (hbd : ∀ z, ‖iteratedFDeriv ℝ 2 (uldDrift f γ u) z‖ ≤ L₂)
    (hf_c2 : ContDiff ℝ 2 (uldDrift f γ u))
    {φ₀ : EuclideanSpace ℝ (Fin (d + d)) → ℝ} (hφ₀_c2 : ContDiff ℝ 2 φ₀)
    (hφ₀_supp : HasCompactSupport φ₀) {t : ℝ} (ht : 0 ≤ t) :
    ∫ z : EuclideanSpace ℝ (Fin (d + d)),
      kolmogorovExpectationSolution (uldDiffMatrix d γ u) φ₀ (uldDrift f γ u) t z
        ∂(gibbsMeasure f u) =
      ∫ z : EuclideanSpace ℝ (Fin (d + d)), φ₀ z ∂(gibbsMeasure f u) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [kolmogorovExpectationSolution_zero]
  let Z := EuclideanSpace ℝ (Fin (d + d))
  let A := uldDiffMatrix d γ u; let φ₁ := uldDrift f γ u
  let v := kolmogorovExpectationSolution A φ₀ φ₁; let w := gibbsWeight f u
  obtain ⟨M₀, M₁', M₂', hM₀, hM₁', hM₂', hφ₀_bd, hφ₀_d1, hφ₀_d2⟩ :=
    contDiff_two_bounds_of_hasCompactSupport hφ₀_c2 hφ₀_supp
  have hW := isStandardBrownianVec_canonical (d + d)
  have : IsProbabilityMeasure (canonicalBrownianMeasure (d + d)) := hW.isProbabilityMeasure
  have hA := uldDiffMatrix_posSemidef d hγ hu.le
  have hlip := lipschitzWith_uldDrift ha2 γ u
  have hv_eq : v = fun s y ↦ ∫ a, φ₀ (pathwiseFlow φ₁
      (fun r ↦ Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess (d + d) r a)) y s)
      ∂(canonicalBrownianMeasure (d + d)) := funext fun s ↦ funext fun y ↦
    kolmogorovExpectationSolution_def A φ₀ φ₁ s y
  have hreg := kolmogorovExpectationSolution_regularity ha2 hL₂ hbd hf_c2 hφ₀_c2
    hM₀ hM₁' hM₂' hφ₀_bd hφ₀_d1 hφ₀_d2 ht_pos.le
  let K : ℝ≥0 := (1 + |γ| + |u| * M₁).toNNReal
  let D₁ : ℝ := M₁' * Real.exp (K * t)
  let D₂ : ℝ := M₂' * Real.exp (2 * K * t) + M₁' * (L₂ * t * Real.exp (3 * K * t))
  let A_sum : ℝ := ∑ i : Fin (d + d), ∑ j : Fin (d + d), |A i j|
  let dom : Z → ℝ := fun z ↦ (D₁ * (‖φ₁ 0‖ + (K : ℝ) * ‖z‖) + A_sum * D₂) * w z
  have hdom_int : Integrable dom volume := by
    have h0 := integrable_pow_mul_gibbsWeight ha1 hu 0
    have h1 := integrable_pow_mul_gibbsWeight ha1 hu 1
    simp only [pow_zero, one_mul, pow_one] at h0 h1
    exact Integrable.congr (((h0.const_mul (D₁ * ‖φ₁ 0‖ + A_sum * D₂))).add
      (h1.const_mul (D₁ * (K : ℝ)))) (.of_forall fun z ↦ by dsimp only [Pi.add_apply, dom]; ring)
  have hv_cont : ∀ s : ℝ, 0 ≤ s → Continuous (v s) := fun s hs ↦ by
    have hc := (hW.continuous_uncurry_integral_pathwiseFlow hφ₀_c2.continuous hφ₀_bd hlip
      (diffSqrt A)).comp ((continuous_const.prodMk continuous_id).continuousOn (s := univ))
      (fun z _ ↦ ⟨hs, mem_univ z⟩)
    exact continuousOn_univ.mp (hc.congr fun z _ ↦ by
      dsimp only [Function.comp_def]; simp [hv_eq, φ₁])
  have hcont_L : ContinuousOn (fun p : ℝ × Z ↦
      kolmogorovOperator A φ₁ p.1 p.2 (v p.1 p.2) (gradient (v p.1) p.2)
        (TauCeti.PDE.spatialHessianMatrix v p.1 p.2)) (Ici 0 ×ˢ univ) := by
    have hc_fh := fun (a b : Z) ↦
      hW.continuousOn_fderiv_and_hessian_apply_integral_pathwiseFlow hφ₀_c2 hφ₀_bd hM₁' hM₂'
        hφ₀_d1 hφ₀_d2 hlip hf_c2 hL₂ hbd (diffSqrt A) a b
    have h_drift_c : ContinuousOn (fun p : ℝ × Z ↦ fderiv ℝ (v p.1) p.2 (φ₁ p.2))
        (Ici 0 ×ˢ univ) := by
      have heq : (fun p : ℝ × Z ↦ fderiv ℝ (v p.1) p.2 (φ₁ p.2)) = fun p ↦
          ∑ i : Fin (d + d), φ₁ p.2 i *
            fderiv ℝ (v p.1) p.2 (EuclideanSpace.single i 1) := funext fun p ↦ by
        conv_lhs => rw [euclideanSpace_eq_sum_single (φ₁ p.2)]
        simp [map_sum, map_smul, smul_eq_mul]
      rw [heq]
      refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
      have hcoord : ContinuousOn (fun p : ℝ × Z ↦ φ₁ p.2 i) (Ici 0 ×ˢ univ) :=
        ((PiLp.continuous_apply 2 _ i).comp (hlip.continuous.comp continuous_snd)).continuousOn
      exact hcoord.mul (by simpa [hv_eq] using (hc_fh (EuclideanSpace.single i 1) 0).1)
    have h_hess_c : ContinuousOn (fun p : ℝ × Z ↦ ∑ i : Fin (d + d), ∑ j : Fin (d + d),
        A i j * TauCeti.PDE.spatialHessianMatrix v p.1 p.2 i j) (Ici 0 ×ˢ univ) :=
      continuousOn_finsetSum Finset.univ fun i _ ↦ continuousOn_finsetSum Finset.univ fun j _ ↦
        continuousOn_const.mul (by
          simp_rw [TauCeti.PDE.spatialHessianMatrix_apply]
          simpa [hv_eq] using (hc_fh (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).2)
    simp_rw [kolmogorovOperator_apply, inner_gradient_left]
    exact h_drift_c.add h_hess_c
  have hw_cont : Continuous w := by
    have heq : w = fun z ↦ Real.exp
        (-(f (phaseFst d z) + (1 / (2 * u)) * ‖phaseSnd d z‖ ^ 2)) :=
      funext fun z ↦ by dsimp only [w]; rw [gibbsWeight_def, gibbsPotential_apply]
    rw [heq]
    exact Real.continuous_exp.comp (((ha1.differentiable.continuous.comp
      (phaseFst d).continuous).add (continuous_const.mul
        ((phaseSnd d).continuous.norm.pow 2))).neg)
  have hw_nn : ∀ z, 0 ≤ w z := fun z ↦ by
    dsimp only [w]; rw [gibbsWeight_def]; exact (Real.exp_pos _).le
  have h0_int := integrable_pow_mul_gibbsWeight ha1 hu 0
  simp only [pow_zero, one_mul] at h0_int
  have hint_vw : ∀ s ∈ Icc 0 t, Integrable (fun z : Z ↦ v s z * w z) volume := fun s hs ↦
    (h0_int.const_mul M₀).mono' ((hv_cont s hs.1).mul hw_cont).measurable.aestronglyMeasurable
      (.of_forall fun z ↦ by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hw_nn z)]
        exact mul_le_mul_of_nonneg_right ((hreg s hs).2.1 z) (hw_nn z))
  have heq_eps : ∀ ε : ℝ, 0 < ε → ε ≤ t →
      ∫ z : Z, v t z * w z = ∫ z : Z, v ε z * w z := fun ε hε hεt ↦ by
    let F : ℝ → Z → ℝ := fun s z ↦ kolmogorovOperator A φ₁ s z (v s z) (gradient (v s) z)
      (TauCeti.PDE.spatialHessianMatrix v s z) * w z
    have hftc : ∀ z : Z, v t z * w z - v ε z * w z = ∫ s in ε..t, F s z := fun z ↦ by
      have h_int : IntervalIntegrable (fun s ↦ kolmogorovOperator A φ₁ s z (v s z)
          (gradient (v s) z) (TauCeti.PDE.spatialHessianMatrix v s z)) volume ε t :=
        ((hcont_L.comp (continuousOn_id.prodMk continuousOn_const)
          (fun s hs ↦ ⟨hs, mem_univ _⟩)).mono (by
            rw [uIcc_of_le hεt]; exact fun s hs ↦ hε.le.trans hs.1)).intervalIntegrable
      have hderiv : ∀ s ∈ uIcc ε t, HasDerivAt (fun r ↦ v r z)
          (kolmogorovOperator A φ₁ s z (v s z) (gradient (v s) z)
            (TauCeti.PDE.spatialHessianMatrix v s z)) s := fun s hs ↦ by
        rw [uIcc_of_le hεt] at hs
        dsimp only [φ₁, A]
        simpa [hv_eq] using hW.hasDerivAt_integral_pathwiseFlow hA hφ₀_c2 hφ₀_bd hM₁' hM₂'
          hφ₀_d1 hφ₀_d2 hlip hf_c2 hL₂ hbd (hε.trans_le hs.1) z
      rw [← sub_mul, ← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv h_int,
        ← intervalIntegral.integral_mul_const]
    have hF_cont : ContinuousOn (Function.uncurry F) (uIoc ε t ×ˢ univ) :=
      (hcont_L.mul (hw_cont.comp continuous_snd).continuousOn).mono (by
        rw [uIoc_of_le hεt]; exact Set.prod_mono (fun _ hs ↦ (hε.trans hs.1).le) Subset.rfl)
    have hprod_eq : (volume.restrict (uIoc ε t)).prod (volume : Measure Z) =
        (volume.prod volume).restrict (uIoc ε t ×ˢ univ) := by
      rw [← Measure.restrict_univ (μ := (volume : Measure Z)), Measure.prod_restrict,
        Measure.restrict_univ]
    have : IsFiniteMeasure (volume.restrict (uIoc ε t)) := ⟨by simp [Real.volume_uIoc]⟩
    have hF_meas : AEStronglyMeasurable (Function.uncurry F)
        ((volume.restrict (uIoc ε t)).prod volume) := by
      rw [hprod_eq]; exact hF_cont.aestronglyMeasurable (measurableSet_uIoc.prod MeasurableSet.univ)
    have hF_int : Integrable (Function.uncurry F)
        ((volume.restrict (uIoc ε t)).prod volume) := by
      refine ((integrable_const (1 : ℝ)).mul_prod hdom_int).mono' hF_meas ?_
      rw [hprod_eq, ae_restrict_iff' (measurableSet_uIoc.prod MeasurableSet.univ)]
      refine .of_forall fun ⟨s, z⟩ ⟨hs, _⟩ ↦ ?_
      rw [uIoc_of_le hεt] at hs
      obtain ⟨_, _, hv_d1, hv_d2⟩ := hreg s ⟨(hε.trans hs.1).le, hs.2⟩
      have hdrift_bd : ‖φ₁ z‖ ≤ ‖φ₁ 0‖ + (K : ℝ) * ‖z‖ := by
        have h1 := hlip.norm_sub_le z 0; have h2 := norm_sub_norm_le (φ₁ z) (φ₁ 0)
        simp only [sub_zero] at h1; linarith
      dsimp only [Function.uncurry, F]
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hw_nn z), one_mul]
      refine mul_le_mul_of_nonneg_right ((abs_kolmogorovOperator_le A φ₁ s z (v s z) v).trans
        ?_) (hw_nn z)
      exact add_le_add (mul_le_mul (hv_d1 z) hdrift_bd (norm_nonneg _) (by positivity [hM₁']))
        (mul_le_mul_of_nonneg_left (hv_d2 z) (Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    have hswap := MeasureTheory.intervalIntegral_integral_swap hF_int
    have hzero_s : ∀ s ∈ uIcc ε t, ∫ z : Z, F s z = 0 := fun s hs ↦ by
      rw [uIcc_of_le hεt] at hs
      exact integral_kolmogorovOperator_kolmogorovExpectationSolution_eq_zero hf_cd ha1 ha2 hu hL₂
        hbd hf_c2 hφ₀_c2 hφ₀_supp (hε.le.trans hs.1)
    have hdiff0 : ∫ z : Z, (v t z * w z - v ε z * w z) = 0 := by
      rw [integral_congr_ae (.of_forall hftc), ← hswap,
        intervalIntegral.integral_congr fun s hs ↦ hzero_s s hs, intervalIntegral.integral_zero]
    rw [integral_sub (hint_vw t ⟨ht_pos.le, le_rfl⟩) (hint_vw ε ⟨hε.le, hεt⟩),
      sub_eq_zero] at hdiff0
    exact hdiff0
  let ε : ℕ → ℝ := fun k ↦ t / ((k : ℝ) + 2)
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ div_pos ht_pos (by positivity)
  have hε_le : ∀ k, ε k ≤ t := fun k ↦
    div_le_self ht_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hε_tend : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h_tend_eps : Tendsto (fun k ↦ ∫ z : Z, v (ε k) z * w z) atTop
      (𝓝 (∫ z : Z, φ₀ z * w z)) := by
    refine tendsto_integral_of_dominated_convergence (fun z ↦ M₀ * w z)
      (fun k ↦ ((hv_cont (ε k) (hε_pos k).le).mul hw_cont).measurable.aestronglyMeasurable)
      (h0_int.const_mul M₀) (fun k ↦ .of_forall fun z ↦ ?_) (.of_forall fun z ↦ ?_)
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hw_nn z)]
      exact mul_le_mul_of_nonneg_right ((hreg (ε k) ⟨(hε_pos k).le, hε_le k⟩).2.1 z) (hw_nn z)
    · have hct := (hW.continuous_uncurry_integral_pathwiseFlow hφ₀_c2.continuous hφ₀_bd hlip
        (diffSqrt A)).continuousWithinAt (x := (0, z)) ⟨le_rfl, mem_univ z⟩
      have ht_pair : Tendsto (fun k ↦ (ε k, z)) atTop (𝓝[Ici 0 ×ˢ univ] (0, z)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (hε_tend.prodMk_nhds tendsto_const_nhds) (.of_forall fun k ↦ ⟨(hε_pos k).le, mem_univ z⟩)
      have hct' : Tendsto (fun k ↦ v (ε k) z) atTop (𝓝 (v 0 z)) := by
        have ht_comp := hct.tendsto.comp ht_pair
        dsimp only [Function.comp_def] at ht_comp
        simpa only [hv_eq, φ₁] using ht_comp
      have hv0 : v 0 z = φ₀ z := kolmogorovExpectationSolution_zero A φ₀ φ₁ z
      exact (hv0 ▸ hct').mul_const (w z)
  have hconst : (fun _ : ℕ ↦ ∫ z : Z, v t z * w z) = fun k ↦ ∫ z : Z, v (ε k) z * w z :=
    funext fun k ↦ heq_eps (ε k) (hε_pos k) (hε_le k)
  have hwt_eq : ∫ z : Z, v t z * w z = ∫ z : Z, φ₀ z * w z :=
    tendsto_nhds_unique (hconst ▸ tendsto_const_nhds) h_tend_eps
  let Z_tot : ℝ := (targetGibbsZ f)⁻¹ * (2 * π * u) ^ (-(d : ℝ) / 2)
  have hZ_tot_nn : 0 ≤ Z_tot := mul_nonneg (inv_nonneg.mpr ha1.targetGibbsZ_pos.le) (by positivity)
  have h_dens : ∀ {h : Z → ℝ}, Continuous h →
      ∫ z : Z, h z ∂(gibbsMeasure f u) = Z_tot * ∫ z : Z, h z * w z := fun {h} hh_c ↦ by
    rw [ha1.gibbsMeasure_eq_withDensity hu]
    have hρ_eq : (fun z : Z ↦ ENNReal.ofReal ((targetGibbsZ f)⁻¹ * (2 * π * u) ^ (-(d : ℝ) / 2) *
        Real.exp (-gibbsPotential f u (phaseFst d z) (phaseSnd d z)))) =
        fun z ↦ ENNReal.ofReal (Z_tot * w z) := by
      ext z; simp only [w, gibbsWeight_def, Z_tot]
    have hρ_m : AEMeasurable (fun z : Z ↦ Z_tot * w z) volume :=
      (measurable_const.mul hw_cont.measurable).aemeasurable
    have hρ_nn : 0 ≤ᵐ[volume] fun z : Z ↦ Z_tot * w z :=
      .of_forall fun z ↦ mul_nonneg hZ_tot_nn (hw_nn z)
    rw [hρ_eq, TauCeti.Probability.integral_withDensity_ofReal hρ_m hρ_nn,
      ← integral_const_mul Z_tot]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only [smul_eq_mul]; ring
  rw [h_dens (hv_cont t ht_pos.le), h_dens hφ₀_c2.continuous, hwt_eq]

private lemma integral_kolmogorovExpectationSolution_eq_of_compSupp {d : ℕ} {m M₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {γ u : ℝ} (hγ : 0 ≤ γ) (hu : 0 < u)
    {φ₀ : EuclideanSpace ℝ (Fin (d + d)) → ℝ} (hφ₀_c2 : ContDiff ℝ 2 φ₀)
    (hφ₀_supp : HasCompactSupport φ₀) {t : ℝ} (ht : 0 ≤ t) :
    ∫ z : EuclideanSpace ℝ (Fin (d + d)),
      kolmogorovExpectationSolution (uldDiffMatrix d γ u) φ₀ (uldDrift f γ u) t z
        ∂(gibbsMeasure f u) =
      ∫ z : EuclideanSpace ℝ (Fin (d + d)), φ₀ z ∂(gibbsMeasure f u) := by
  let Z := EuclideanSpace ℝ (Fin (d + d))
  let A := uldDiffMatrix d γ u
  let δ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let fₙ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n ↦ mollifyPotential (δ n) f
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ inv_pos.mpr (by positivity)
  have hδ_tend : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨M₀, M₁', _, hM₀, hM₁', _, hφ₀_bd, hφ₀_d1, _⟩ :=
    contDiff_two_bounds_of_hasCompactSupport hφ₀_c2 hφ₀_supp
  have hW := isStandardBrownianVec_canonical (d + d)
  have : IsProbabilityMeasure (canonicalBrownianMeasure (d + d)) := hW.isProbabilityMeasure
  let v : ℕ → Z → ℝ := fun n ↦ kolmogorovExpectationSolution A φ₀ (uldDrift (fₙ n) γ u) t
  let v₀ : Z → ℝ := kolmogorovExpectationSolution A φ₀ (uldDrift f γ u) t
  have ha1_n : ∀ n, HasPotentialA1 m (fₙ n) := fun n ↦
    hasPotentialA1_mollifyPotential ha1 ha2 (hδ_pos n)
  have ha2_n : ∀ n, HasPotentialA2 M₁ (fₙ n) := fun n ↦
    hasPotentialA2_mollifyPotential ha1.differentiable ha2 (hδ_pos n)
  have heq_n : ∀ n, ∫ z : Z, v n z ∂(gibbsMeasure (fₙ n) u) =
      ∫ z : Z, φ₀ z ∂(gibbsMeasure (fₙ n) u) := fun n ↦ by
    have hf_cd := contDiff_mollifyPotential ha1.differentiable.continuous (hδ_pos n)
    obtain ⟨L, hL, hL_bd⟩ := exists_bound_iteratedFDeriv_two_gradient_mollifyPotential
      ha1.differentiable ha2 (hδ_pos n)
    obtain ⟨hf_c2, L₂, hL₂, hbd⟩ :=
      contDiff_and_bound_iteratedFDeriv_two_uldDrift hf_cd hL hL_bd γ u
    exact integral_kolmogorovExpectationSolution_eq_of_smooth hf_cd (ha1_n n) (ha2_n n) hγ hu hL₂
      hbd hf_c2 hφ₀_c2 hφ₀_supp ht
  have hv_cont : ∀ n, Continuous (v n) := fun n ↦ by
    have hc := (hW.continuous_uncurry_integral_pathwiseFlow hφ₀_c2.continuous hφ₀_bd
      (lipschitzWith_uldDrift (ha2_n n) γ u) (diffSqrt A)).comp
      ((continuous_const.prodMk continuous_id).continuousOn (s := univ))
      (fun z _ ↦ ⟨ht, mem_univ z⟩)
    exact continuousOn_univ.mp (hc.congr fun z _ ↦ by
      dsimp only [Function.comp_def, id_eq, v]; rw [kolmogorovExpectationSolution_def])
  have hv₀_cont : Continuous v₀ := by
    have hc := (hW.continuous_uncurry_integral_pathwiseFlow hφ₀_c2.continuous hφ₀_bd
      (lipschitzWith_uldDrift ha2 γ u) (diffSqrt A)).comp
      ((continuous_const.prodMk continuous_id).continuousOn (s := univ))
      (fun z _ ↦ ⟨ht, mem_univ z⟩)
    exact continuousOn_univ.mp (hc.congr fun z _ ↦ by
      dsimp only [Function.comp_def, id_eq, v₀]; rw [kolmogorovExpectationSolution_def])
  have hv_bd : ∀ n z, |v n z| ≤ M₀ := fun n z ↦ by
    dsimp only [v]; rw [kolmogorovExpectationSolution_def, ← Real.norm_eq_abs]
    calc ‖∫ a, φ₀ (pathwiseFlow _ _ z t) ∂(canonicalBrownianMeasure (d + d))‖
        ≤ ∫ _a, M₀ ∂(canonicalBrownianMeasure (d + d)) :=
          norm_integral_le_of_norm_le (integrable_const _) (.of_forall fun _ ↦ by
            rw [Real.norm_eq_abs]; exact hφ₀_bd _)
      _ = M₀ := by simp
  have hφ₀_lip : ∀ x y : Z, |φ₀ x - φ₀ y| ≤ M₁' * ‖x - y‖ := fun x y ↦ by
    simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ (hφ₀_c2.of_le one_le_two).differentiable one_ne_zero w)
      (fun w _ ↦ hφ₀_d1 w) (mem_univ y) (mem_univ x)
  have hv_tend : ∀ z : Z, Tendsto (fun n ↦ v n z) atTop (𝓝 (v₀ z)) := fun z ↦ by
    let K : ℝ≥0 := (1 + |γ| + |u| * M₁).toNNReal
    let C_err : ℝ := M₁' * (|u| * M₁ * t * Real.exp (K * t))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa [C_err] using hδ_tend.const_mul C_err)
    dsimp only [v, v₀]
    rw [kolmogorovExpectationSolution_def, kolmogorovExpectationSolution_def]
    have hi1 : Integrable (fun a ↦ φ₀ (pathwiseFlow (uldDrift (fₙ n) γ u) (fun s ↦
        Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess (d + d) s a)) z t))
        (canonicalBrownianMeasure (d + d)) :=
      Integrable.of_bound (hφ₀_c2.continuous.measurable.comp (hW.measurable_pathwiseFlow
        (lipschitzWith_uldDrift (ha2_n n) γ u) (diffSqrt A) z ht)).aestronglyMeasurable M₀
        (.of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using hφ₀_bd _)
    have hi2 : Integrable (fun a ↦ φ₀ (pathwiseFlow (uldDrift f γ u) (fun s ↦
        Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess (d + d) s a)) z t))
        (canonicalBrownianMeasure (d + d)) :=
      Integrable.of_bound (hφ₀_c2.continuous.measurable.comp (hW.measurable_pathwiseFlow
        (lipschitzWith_uldDrift ha2 γ u) (diffSqrt A) z ht)).aestronglyMeasurable M₀
        (.of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using hφ₀_bd _)
    have hpert : ∀ y : Z, ‖uldDrift (fₙ n) γ u y - uldDrift f γ u y‖ ≤ |u| * M₁ * δ n := fun y ↦ by
      rw [uldDrift_apply, uldDrift_apply, ← map_sub]
      have hsub : (phaseSnd d y, -γ • phaseSnd d y - u • gradient (fₙ n) (phaseFst d y)) -
          (phaseSnd d y, -γ • phaseSnd d y - u • gradient f (phaseFst d y)) =
          (0, (-u) • (gradient (fₙ n) (phaseFst d y) - gradient f (phaseFst d y))) := by
        ext1 <;> simp [smul_sub]; abel
      rw [hsub]
      refine (norm_phasePack_le _ _).trans ?_
      rw [norm_zero, zero_add, norm_smul, Real.norm_eq_abs, abs_neg]
      exact (mul_le_mul_of_nonneg_left (norm_gradient_mollifyPotential_sub_le ha1.differentiable
        ha2 (hδ_pos n) _) (abs_nonneg u)).trans_eq (by ring)
    rw [← integral_sub hi1 hi2]
    calc ‖∫ a, _ ∂(canonicalBrownianMeasure (d + d))‖
        ≤ ∫ _a, C_err * δ n ∂(canonicalBrownianMeasure (d + d)) :=
          norm_integral_le_of_norm_le (integrable_const _) (.of_forall fun a ↦ by
            have hw_c : Continuous (fun s ↦
                Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess (d + d) s a)) :=
              (Matrix.toEuclideanLin (diffSqrt A)).continuous_of_finiteDimensional.comp
                (hW.continuous_path a)
            have hflow := norm_pathwiseFlow_sub_le (T := t) (δ_φ := |u| * M₁ * δ n) (δ_w := 0)
              (by positivity [ha2.nonneg, (hδ_pos n).le])
              (lipschitzWith_uldDrift (ha2_n n) γ u) (lipschitzWith_uldDrift ha2 γ u)
              hpert hw_c hw_c (fun _ _ ↦ by simp) z z ⟨ht, le_rfl⟩
            simp only [sub_self, norm_zero, zero_add, add_zero] at hflow
            rw [Real.norm_eq_abs]
            exact (hφ₀_lip _ _).trans ((mul_le_mul_of_nonneg_left hflow hM₁').trans_eq
              (by dsimp only [C_err, K]; ring)))
      _ = C_err * δ n := by simp
  have hL_tend := tendsto_integral_gibbsMeasure_mollifyPotential ha1 ha2 u
    (fun n ↦ (hv_cont n).measurable) hv₀_cont.measurable hv_bd hv_tend
  have hR_tend := tendsto_integral_gibbsMeasure_mollifyPotential ha1 ha2 u
    (fun _ ↦ hφ₀_c2.continuous.measurable) hφ₀_c2.continuous.measurable (fun _ z ↦ hφ₀_bd z)
    (fun _ ↦ tendsto_const_nhds)
  have heq_n' : (fun n : ℕ ↦
      ∫ z : Z, v n z ∂(gibbsMeasure (mollifyPotential ((n : ℝ) + 1)⁻¹ f) u)) =
      fun n : ℕ ↦
        ∫ z : Z, φ₀ z ∂(gibbsMeasure (mollifyPotential ((n : ℝ) + 1)⁻¹ f) u) :=
    funext heq_n
  rw [heq_n'] at hL_tend
  exact tendsto_nhds_unique hL_tend hR_tend

private lemma integral_kolmogorovExpectationSolution_eq {d : ℕ} {m M₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {γ u : ℝ} (hγ : 0 ≤ γ) (hu : 0 < u)
    (φ : BoundedContinuousFunction (EuclideanSpace ℝ (Fin (d + d))) ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ z : EuclideanSpace ℝ (Fin (d + d)),
      kolmogorovExpectationSolution (uldDiffMatrix d γ u) φ (uldDrift f γ u) t z
        ∂(gibbsMeasure f u) =
      ∫ z : EuclideanSpace ℝ (Fin (d + d)), φ z ∂(gibbsMeasure f u) := by
  let Z := EuclideanSpace ℝ (Fin (d + d))
  let A := uldDiffMatrix d γ u; let φ₁ := uldDrift f γ u
  have : IsProbabilityMeasure (gibbsMeasure f u) := ha1.isProbabilityMeasure_gibbsMeasure u
  have hW := isStandardBrownianVec_canonical (d + d)
  have : IsProbabilityMeasure (canonicalBrownianMeasure (d + d)) := hW.isProbabilityMeasure
  have hex : ∀ n : ℕ, ∃ g : Z → ℝ, ContDiff ℝ 2 g ∧ HasCompactSupport g ∧
      (∀ x ∈ Metric.closedBall (0 : Z) (n : ℝ), |g x - φ x| ≤ ((n : ℝ) + 1)⁻¹) ∧
      (∀ x : Z, |g x| ≤ ‖φ‖) := fun n ↦ by
    obtain ⟨g, hg1, hg2, hg3, hg4⟩ := exists_contDiff_hasCompactSupport_approx_on_closedBall
      φ.continuous (Nat.cast_nonneg n) (inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1))
    refine ⟨g, hg1.of_le (WithTop.coe_le_coe.mpr le_top), hg2, hg3, fun x ↦ ?_⟩
    obtain ⟨y, _, hy⟩ := hg4 x
    exact hy.trans (by simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm y)
  choose g hg_c2 hg_supp hg_close hg_bd using hex
  have hg_tend : ∀ x : Z, Tendsto (fun n ↦ g n x) atTop (𝓝 (φ x)) := fun x ↦ by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (max ‖x‖ ε⁻¹)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hnR : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    have hx_mem : x ∈ Metric.closedBall (0 : Z) (n : ℝ) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (le_max_left _ _).trans (hN.le.trans hnR)
    have hε' : ((n : ℝ) + 1)⁻¹ < ε := by
      rw [inv_lt_comm₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1) hε]
      exact ((le_max_right ‖x‖ ε⁻¹).trans_lt hN).trans (by linarith)
    exact (Real.dist_eq _ _ ▸ hg_close n x hx_mem).trans_lt hε'
  let v : ℕ → Z → ℝ := fun n ↦ kolmogorovExpectationSolution A (g n) φ₁ t
  let v₀ : Z → ℝ := kolmogorovExpectationSolution A φ φ₁ t
  have hv_cont : ∀ n, Continuous (v n) := fun n ↦ by
    have hc := (hW.continuous_uncurry_integral_pathwiseFlow (hg_c2 n).continuous (hg_bd n)
      (lipschitzWith_uldDrift ha2 γ u) (diffSqrt A)).comp
      ((continuous_const.prodMk continuous_id).continuousOn (s := univ))
      (fun z _ ↦ ⟨ht, mem_univ z⟩)
    exact continuousOn_univ.mp (hc.congr fun z _ ↦ by
      dsimp only [Function.comp_def, id_eq, v, φ₁]; rw [kolmogorovExpectationSolution_def])
  have hv₀_cont : Continuous v₀ := by
    have hc := (hW.continuous_uncurry_integral_pathwiseFlow φ.continuous
      (fun y ↦ by simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm y)
      (lipschitzWith_uldDrift ha2 γ u) (diffSqrt A)).comp
      ((continuous_const.prodMk continuous_id).continuousOn (s := univ))
      (fun z _ ↦ ⟨ht, mem_univ z⟩)
    exact continuousOn_univ.mp (hc.congr fun z _ ↦ by
      dsimp only [Function.comp_def, id_eq, v₀, φ₁]; rw [kolmogorovExpectationSolution_def])
  have hv_bd : ∀ n z, ‖v n z‖ ≤ ‖φ‖ := fun n z ↦ by
    dsimp only [v]; rw [kolmogorovExpectationSolution_def]
    calc ‖∫ a, g n (pathwiseFlow φ₁ _ z t) ∂(canonicalBrownianMeasure (d + d))‖
        ≤ ∫ _a, ‖φ‖ ∂(canonicalBrownianMeasure (d + d)) :=
          norm_integral_le_of_norm_le (integrable_const _) (.of_forall fun _ ↦ by
            rw [Real.norm_eq_abs]; exact hg_bd n _)
      _ = ‖φ‖ := by simp
  have hv_tend : ∀ z : Z, Tendsto (fun n ↦ v n z) atTop (𝓝 (v₀ z)) := fun z ↦ by
    simp only [v, v₀, kolmogorovExpectationSolution_def]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖φ‖) (fun n ↦
      ((hg_c2 n).continuous.measurable.comp (hW.measurable_pathwiseFlow
        (lipschitzWith_uldDrift ha2 γ u) (diffSqrt A) z ht)).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ .of_forall fun _ ↦ by
        rw [Real.norm_eq_abs]; exact hg_bd n _)
      (.of_forall fun a ↦ hg_tend _)
  have heq_n : ∀ n, ∫ z : Z, v n z ∂(gibbsMeasure f u) =
      ∫ z : Z, g n z ∂(gibbsMeasure f u) := fun n ↦
    integral_kolmogorovExpectationSolution_eq_of_compSupp ha1 ha2 hγ hu (hg_c2 n) (hg_supp n) ht
  have hL : Tendsto (fun n ↦ ∫ z : Z, v n z ∂(gibbsMeasure f u)) atTop
      (𝓝 (∫ z : Z, v₀ z ∂(gibbsMeasure f u))) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ ‖φ‖)
      (fun n ↦ (hv_cont n).measurable.aestronglyMeasurable) (integrable_const _)
      (fun n ↦ .of_forall (hv_bd n)) (.of_forall hv_tend)
  have hR : Tendsto (fun n ↦ ∫ z : Z, g n z ∂(gibbsMeasure f u)) atTop
      (𝓝 (∫ z : Z, φ z ∂(gibbsMeasure f u))) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ ‖φ‖)
      (fun n ↦ (hg_c2 n).continuous.measurable.aestronglyMeasurable) (integrable_const _)
      (fun n ↦ .of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact hg_bd n z) (.of_forall hg_tend)
  simp_rw [heq_n] at hL
  exact tendsto_nhds_unique hL hR

private def interpPath {d : ℕ} (t : ℝ) (N : ℕ) (ζ : ℝ≥0 → EuclideanSpace ℝ (Fin d))
    (s : ℝ) : EuclideanSpace ℝ (Fin d) :=
  let h : ℝ := t / ((N : ℝ) + 1)
  let τ : ℝ := max 0 (min s t)
  ∑ k ∈ Finset.range (N + 2),
    max 0 (1 - |τ / h - (k : ℝ)|) • ζ (min t ((k : ℝ) * h)).toNNReal

private lemma sum_hat_eq_one {M : ℕ} (hM : 1 ≤ M) {u : ℝ} (hu0 : 0 ≤ u) (huM : u ≤ M) :
    ∑ k ∈ Finset.range (M + 1), max 0 (1 - |u - (k : ℝ)|) = 1 := by
  let j : ℕ := if u = (M : ℝ) then M - 1 else ⌊u⌋₊
  have hj_lt : j < M := by
    by_cases h : u = M
    · simp only [j, h, ↓reduceIte]; omega
    · simp only [j, h, ↓reduceIte, Nat.floor_lt hu0]
      exact lt_of_le_of_ne huM h
  have hj_le : (j : ℝ) ≤ u := by
    by_cases h : u = M
    · simp only [j, h, ↓reduceIte]; rw [Nat.cast_sub hM, Nat.cast_one]; linarith
    · simp only [j, h, ↓reduceIte]; exact Nat.floor_le hu0
  have hu_le : u ≤ (j : ℝ) + 1 := by
    by_cases h : u = M
    · simp only [j, h, ↓reduceIte]; rw [Nat.cast_sub hM, Nat.cast_one]; linarith
    · simp only [j, h, ↓reduceIte]; exact (Nat.lt_floor_add_one u).le
  have hj_mem : j ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
  have hj1_mem : j + 1 ∈ (Finset.range (M + 1)).erase j :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  rw [← Finset.add_sum_erase _ _ hj_mem, ← Finset.add_sum_erase _ _ hj1_mem]
  have hrest : ∑ k ∈ ((Finset.range (M + 1)).erase j).erase (j + 1),
      max 0 (1 - |u - (k : ℝ)|) = 0 := Finset.sum_eq_zero fun k hk ↦ by
    simp only [Finset.mem_erase, Finset.mem_range] at hk
    have hcases : k + 1 ≤ j ∨ j + 2 ≤ k := by omega
    rcases hcases with h1 | h2
    · have hk_le : (k : ℝ) + 1 ≤ u := by
        have hk' : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast h1
        linarith
      have h_abs : 1 ≤ |u - (k : ℝ)| := le_trans (by linarith) (le_abs_self _)
      exact max_eq_left (by linarith)
    · have hu_le_k : u + 1 ≤ (k : ℝ) := by
        have hj' : (j : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast h2
        linarith
      have h_abs : 1 ≤ |u - (k : ℝ)| := le_trans (by linarith) (neg_le_abs _)
      exact max_eq_left (by linarith)
  have h1 : max 0 (1 - |u - (j : ℝ)|) = 1 - (u - (j : ℝ)) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hj_le)]; exact max_eq_right (by linarith)
  have h2 : max 0 (1 - |u - ((j + 1 : ℕ) : ℝ)|) = u - (j : ℝ) := by
    push_cast
    rw [abs_of_nonpos (by linarith)]
    exact (max_eq_right (by linarith)).trans (by ring)
  rw [hrest, h1, h2]; ring

private lemma continuous_interpPath {d : ℕ} (t : ℝ) (N : ℕ)
    (ζ : ℝ≥0 → EuclideanSpace ℝ (Fin d)) : Continuous (interpPath t N ζ) := by
  unfold interpPath
  refine continuous_finsetSum (Finset.range (N + 2)) fun k _ ↦ ?_
  have hτ : Continuous (fun s : ℝ ↦ max 0 (min s t)) :=
    continuous_const.max (continuous_id.min continuous_const)
  exact ((continuous_const.max (continuous_const.sub
    (((hτ.div_const _).sub continuous_const).abs))).smul continuous_const)

private lemma interpPath_zero {d : ℕ} {t : ℝ} (ht : 0 < t) (N : ℕ)
    (ζ : ℝ≥0 → EuclideanSpace ℝ (Fin d)) : interpPath t N ζ 0 = ζ 0 := by
  unfold interpPath; dsimp only
  have hmax : max 0 (min 0 t) = 0 := by rw [min_eq_left ht.le, max_self]
  rw [hmax, zero_div, Finset.sum_eq_single 0]
  · simp [min_eq_right ht.le]
  · intro k _ hk0
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
    have h0 : max 0 (1 - |(0 : ℝ) - (k : ℝ)|) = 0 := by
      rw [zero_sub, abs_neg, abs_of_nonneg (by linarith)]; exact max_eq_left (by linarith)
    rw [h0, zero_smul]
  · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0

private lemma measurable_interpPath {d : ℕ} (t : ℝ) (N : ℕ) (s : ℝ) :
    Measurable (fun ζ : ℝ≥0 → EuclideanSpace ℝ (Fin d) ↦ interpPath t N ζ s) := by
  unfold interpPath
  exact Finset.measurable_sum (Finset.range (N + 2)) fun k _ ↦
    (measurable_pi_apply (min t ((k : ℝ) * (t / ((N : ℝ) + 1)))).toNNReal).const_smul
      (max 0 (1 - |max 0 (min s t) / (t / ((N : ℝ) + 1)) - (k : ℝ)|))

private lemma norm_interpPath_sub_le {d : ℕ} {t : ℝ} (ht : 0 < t) (N : ℕ)
    (ζ : ℝ≥0 → EuclideanSpace ℝ (Fin d)) {ε : ℝ} (_hε : 0 ≤ ε)
    (hosc : ∀ s₁ ∈ Icc 0 t, ∀ s₂ ∈ Icc 0 t,
      |s₁ - s₂| ≤ t / ((N : ℝ) + 1) → ‖ζ s₁.toNNReal - ζ s₂.toNNReal‖ ≤ ε)
    {s : ℝ} (hs : s ∈ Icc 0 t) :
    ‖interpPath t N ζ s - ζ s.toNNReal‖ ≤ ε := by
  let h : ℝ := t / ((N : ℝ) + 1)
  have hh_pos : 0 < h := div_pos ht (by positivity)
  have hτ : max 0 (min s t) = s := by rw [min_eq_left hs.2, max_eq_right hs.1]
  have hu0 : 0 ≤ s / h := div_nonneg hs.1 hh_pos.le
  have huN : s / h ≤ ((N + 1 : ℕ) : ℝ) := by
    push_cast
    rw [div_le_iff₀ hh_pos]
    calc s ≤ t := hs.2
      _ = ((N : ℝ) + 1) * (t / ((N : ℝ) + 1)) := by field_simp
  have hpart : ∑ k ∈ Finset.range (N + 2), max 0 (1 - |s / h - (k : ℝ)|) = 1 :=
    sum_hat_eq_one (M := N + 1) (by omega) hu0 huN
  have hζ_sum : ζ s.toNNReal = ∑ k ∈ Finset.range (N + 2),
      max 0 (1 - |s / h - (k : ℝ)|) • ζ s.toNNReal := by
    rw [← Finset.sum_smul, hpart, one_smul]
  have hsub : interpPath t N ζ s - ζ s.toNNReal = ∑ k ∈ Finset.range (N + 2),
      max 0 (1 - |s / h - (k : ℝ)|) • (ζ (min t ((k : ℝ) * h)).toNNReal - ζ s.toNNReal) := by
    dsimp only [interpPath]
    change (∑ k ∈ Finset.range (N + 2), max 0 (1 - |max 0 (min s t) / h - (k : ℝ)|) •
        ζ (min t ((k : ℝ) * h)).toNNReal) - ζ s.toNNReal = _
    rw [hτ]
    conv_lhs => rw [hζ_sum]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ (smul_sub _ _ _).symm
  rw [hsub]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k ∈ Finset.range (N + 2),
        ‖max 0 (1 - |s / h - (k : ℝ)|) •
          (ζ (min t ((k : ℝ) * h)).toNNReal - ζ s.toNNReal)‖
      ≤ ∑ k ∈ Finset.range (N + 2), max 0 (1 - |s / h - (k : ℝ)|) * ε := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hmax_nn : 0 ≤ max 0 (1 - |s / h - (k : ℝ)|) := le_max_left _ _
        rw [norm_smul, Real.norm_of_nonneg hmax_nn]
        by_cases hk : 1 ≤ |s / h - (k : ℝ)|
        · rw [max_eq_left (by linarith), zero_mul, zero_mul]
        · push Not at hk
          refine mul_le_mul_of_nonneg_left (hosc (min t ((k : ℝ) * h)) ?_ s hs ?_) hmax_nn
          · exact ⟨le_min ht.le (mul_nonneg (Nat.cast_nonneg k) hh_pos.le), min_le_left _ _⟩
          · have hsk : |s - (k : ℝ) * h| ≤ h := by
              have hid : s - (k : ℝ) * h = (s / h - (k : ℝ)) * h := by field_simp [hh_pos.ne']
              rw [hid, abs_mul, abs_of_pos hh_pos]
              exact mul_le_of_le_one_left hh_pos.le hk.le
            cases le_total ((k : ℝ) * h) t with
            | inl hle => rw [min_eq_right hle, abs_sub_comm]; exact hsk
            | inr hge =>
                rw [min_eq_left hge, abs_of_nonneg (sub_nonneg.mpr hs.2)]
                have hsk' : t - s ≤ (k : ℝ) * h - s := by linarith
                exact (hsk'.trans (le_abs_self _)).trans (by rw [abs_sub_comm]; exact hsk)
    _ = ε := by rw [← Finset.sum_mul, hpart, one_mul]

private lemma hasLaw_uldFlow_gibbsMeasure_aux {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {γ u : ℝ} (hγ : 0 ≤ γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} (hx₀ : Measurable x₀) (hv₀ : Measurable v₀)
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t : ℝ} (ht_pos : 0 < t) :
    HasLaw (uldFlow f γ u W x₀ v₀ t) (gibbsMeasure f u) P := by
  let E := EuclideanSpace ℝ (Fin d); let Z := EuclideanSpace ℝ (Fin (d + d))
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have : IsProbabilityMeasure (gibbsMeasure f u) := ha1.isProbabilityMeasure_gibbsMeasure u
  let Y : Ω → Z := fun ω ↦ phasePack d (x₀ ω, v₀ ω)
  let Z_bm : Ω → (ℝ≥0 → E) := fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω
  have hY_meas : Measurable Y := (phasePack d).continuous.measurable.comp (hx₀.prodMk hv₀)
  have hZ_meas : Measurable Z_bm := measurable_pi_iff.mpr fun s ↦ hW.measurable_eval s
  have : IsProbabilityMeasure (P.map Z_bm) :=
    (Measure.isProbabilityMeasure_map_iff hZ_meas.aemeasurable).mpr inferInstance
  have hind' : IndepFun Y Z_bm P := hind.comp (phasePack d).continuous.measurable measurable_id
  have hprod_eq : P.map (fun ω ↦ (Y ω, Z_bm ω)) = (gibbsMeasure f u).prod (P.map Z_bm) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hY_meas.aemeasurable hZ_meas.aemeasurable).mp hind',
      hz₀.map_eq]
  let Φ : ℕ → Z × (ℝ≥0 → E) → Z := fun N q ↦ pathwiseFlow (uldDrift f γ u)
    (fun s ↦ phasePack d (0, langevinSigma γ u • interpPath t N q.2 s)) q.1 t
  have hΦ_meas : ∀ N, Measurable (Φ N) := fun N ↦ by
    let mconst : ℝ → MeasurableSpace (Z × (ℝ≥0 → E)) := fun _ ↦ inferInstance
    exact measurable_pathwiseFlow_filtration (m := mconst) (fun _ _ _ ↦ le_rfl)
      (lipschitzWith_uldDrift ha2 γ u)
      (fun q ↦ (phasePack d).continuous.comp
        (continuous_const.prodMk ((continuous_interpPath t N q.2).const_smul (langevinSigma γ u))))
      (fun s _ ↦ ((phasePack d).continuous.measurable.comp (measurable_const.prodMk
        (((measurable_interpPath t N s).comp measurable_snd).const_smul
          (langevinSigma γ u)))).sub ((phasePack d).continuous.measurable.comp
        (measurable_const.prodMk (((measurable_interpPath t N 0).comp measurable_snd).const_smul
          (langevinSigma γ u)))))
      measurable_fst ht_pos.le
  have hΦ_tend : ∀ z : Z, ∀ ω : Ω, Tendsto (fun N ↦ Φ N (z, Z_bm ω)) atTop
      (𝓝 (pathwiseFlow (uldDrift f γ u)
        (fun s ↦ phasePack d (0, langevinSigma γ u • W s ω)) z t)) := fun z ω ↦ by
    let K : ℝ≥0 := (1 + |γ| + |u| * M₁).toNNReal
    rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
    intro ε hε
    have huc := (isCompact_Icc (a := (0 : ℝ)) (b := t)).uniformContinuousOn_of_continuous
      (hW.continuous_path ω).continuousOn
    let C : ℝ := langevinSigma γ u * Real.exp (K * t)
    have hC_nn : 0 ≤ C := mul_nonneg (langevinSigma_nonneg γ u) (Real.exp_pos _).le
    have hC_pos : 0 < C + 1 := by linarith
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (2 * (C + 1)))
      (div_pos hε (by positivity))
    obtain ⟨N, hN⟩ := exists_nat_gt (t / δ)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hh_lt : t / ((n : ℝ) + 1) < δ := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      have hN' : t < (N : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN
      have hn' : (N : ℝ) < (n : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hn
      nlinarith
    have hosc : ∀ s₁ ∈ Icc 0 t, ∀ s₂ ∈ Icc 0 t, |s₁ - s₂| ≤ t / ((n : ℝ) + 1) →
        ‖Z_bm ω s₁.toNNReal - Z_bm ω s₂.toNNReal‖ ≤ ε / (2 * (C + 1)) := fun s₁ hs₁ s₂ hs₂ h12 ↦ by
      have hs1' : ((s₁.toNNReal : ℝ≥0) : ℝ) = s₁ := Real.coe_toNNReal s₁ hs₁.1
      have hs2' : ((s₂.toNNReal : ℝ≥0) : ℝ) = s₂ := Real.coe_toNNReal s₂ hs₂.1
      dsimp only [Z_bm]; rw [hs1', hs2', ← dist_eq_norm]
      exact (hδ s₁ hs₁ s₂ hs₂ ((Real.dist_eq s₁ s₂).symm ▸ h12.trans_lt hh_lt)).le
    have hw_bd : ∀ s ∈ Icc 0 t, ‖(phasePack d (0, langevinSigma γ u • interpPath t n (Z_bm ω) s) -
          phasePack d (0, langevinSigma γ u • interpPath t n (Z_bm ω) 0)) -
          (phasePack d (0, langevinSigma γ u • W s ω) -
            phasePack d (0, langevinSigma γ u • W 0 ω))‖ ≤
        langevinSigma γ u * (ε / (2 * (C + 1))) := fun s hs ↦ by
      dsimp only [Z_bm]
      rw [interpPath_zero ht_pos, NNReal.coe_zero, hW.init_zero ω, smul_zero,
        Prod.mk_zero_zero, map_zero, sub_zero, sub_zero, ← (phasePack d).map_sub,
        Prod.mk_sub_mk, sub_self, ← smul_sub]
      refine (norm_phasePack_le _ _).trans ?_
      rw [norm_zero, zero_add, norm_smul, Real.norm_of_nonneg (langevinSigma_nonneg γ u)]
      refine mul_le_mul_of_nonneg_left ?_ (langevinSigma_nonneg γ u)
      have hni := norm_interpPath_sub_le ht_pos n (Z_bm ω)
        (div_nonneg hε.le (by positivity)) hosc hs
      dsimp only [Z_bm] at hni
      rwa [Real.coe_toNNReal s hs.1] at hni
    have hflow := norm_pathwiseFlow_sub_le (T := t) (δ_φ := 0)
      (δ_w := langevinSigma γ u * (ε / (2 * (C + 1)))) le_rfl
      (lipschitzWith_uldDrift ha2 γ u) (lipschitzWith_uldDrift ha2 γ u)
      (fun _ ↦ by simp)
      ((phasePack d).continuous.comp (continuous_const.prodMk
        ((continuous_interpPath t n (Z_bm ω)).const_smul (langevinSigma γ u))))
      ((phasePack d).continuous.comp (continuous_const.prodMk
        ((hW.continuous_path ω).const_smul (langevinSigma γ u))))
      hw_bd z z ⟨ht_pos.le, le_rfl⟩
    simp only [sub_self, norm_zero, zero_mul, zero_add] at hflow
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    calc ‖Φ n (z, Z_bm ω) - pathwiseFlow (uldDrift f γ u)
          (fun s ↦ phasePack d (0, langevinSigma γ u • W s ω)) z t‖
        ≤ C * (ε / (2 * (C + 1))) := hflow.trans_eq (by dsimp only [C, K]; ring)
      _ ≤ (C + 1) * (ε / (2 * (C + 1))) := by gcongr; linarith
      _ = ε / 2 := by field_simp [hC_pos.ne']
      _ < ε := half_lt_self hε
  have hflow_meas : Measurable (uldFlow f γ u W x₀ v₀ t) :=
    measurable_uldFlow ha2 γ u hW.continuous_path (fun r ↦ hW.measurable_eval r) hx₀ hv₀ ht_pos.le
  refine ⟨hflow_meas.aemeasurable, MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
    fun φ ↦ ?_⟩
  rw [integral_map hflow_meas.aemeasurable φ.continuous.measurable.aestronglyMeasurable]
  have hL_tend : Tendsto (fun N ↦ ∫ ω, φ (Φ N (Y ω, Z_bm ω)) ∂P) atTop
      (𝓝 (∫ ω, φ (uldFlow f γ u W x₀ v₀ t ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖φ‖)
      (fun N ↦ (φ.continuous.measurable.comp ((hΦ_meas N).comp
        (hY_meas.prodMk hZ_meas))).aestronglyMeasurable)
      (integrable_const _) (fun _ ↦ .of_forall fun _ ↦ φ.norm_coe_le_norm _)
      (.of_forall fun ω ↦ by
        rw [uldFlow_def]
        exact (φ.continuous.tendsto _).comp (hΦ_tend (Y ω) ω))
  have hN_eq : ∀ N, ∫ ω, φ (Φ N (Y ω, Z_bm ω)) ∂P =
      ∫ z : Z, (∫ ω, φ (Φ N (z, Z_bm ω)) ∂P) ∂(gibbsMeasure f u) := fun N ↦ by
    have hφΦ_m : Measurable (fun q : Z × (ℝ≥0 → E) ↦ φ (Φ N q)) :=
      φ.continuous.measurable.comp (hΦ_meas N)
    rw [← integral_map (hY_meas.prodMk hZ_meas).aemeasurable hφΦ_m.aestronglyMeasurable, hprod_eq,
      MeasureTheory.integral_prod _ (Integrable.of_bound hφΦ_m.aestronglyMeasurable ‖φ‖
        (.of_forall fun _ ↦ φ.norm_coe_le_norm _))]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    exact integral_map hZ_meas.aemeasurable
      ((hφΦ_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
  have hR_tend : Tendsto (fun N ↦ ∫ z : Z, (∫ ω, φ (Φ N (z, Z_bm ω)) ∂P) ∂(gibbsMeasure f u))
      atTop (𝓝 (∫ z : Z, (∫ ω, φ (pathwiseFlow (uldDrift f γ u) (fun s ↦ phasePack d (0,
        langevinSigma γ u • W s ω)) z t) ∂P) ∂(gibbsMeasure f u))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖φ‖) (fun N ↦ ?_)
      (integrable_const _) (fun N ↦ .of_forall fun z ↦ ?_) (.of_forall fun z ↦ ?_)
    · have hm : StronglyMeasurable (fun p : Z × Ω ↦ φ (Φ N (p.1, Z_bm p.2))) :=
        (φ.continuous.measurable.comp ((hΦ_meas N).comp
          (measurable_fst.prodMk (hZ_meas.comp measurable_snd)))).stronglyMeasurable
      exact hm.integral_prod_right.aestronglyMeasurable
    · calc ‖∫ ω, φ (Φ N (z, Z_bm ω)) ∂P‖
          ≤ ∫ _ω, ‖φ‖ ∂P := norm_integral_le_of_norm_le (integrable_const _)
            (.of_forall fun _ ↦ φ.norm_coe_le_norm _)
        _ = ‖φ‖ := by simp
    · refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖φ‖)
        (fun N ↦ (φ.continuous.measurable.comp ((hΦ_meas N).comp
          (measurable_const.prodMk hZ_meas))).aestronglyMeasurable)
        (integrable_const _) (fun _ ↦ .of_forall fun _ ↦ φ.norm_coe_le_norm _)
        (.of_forall fun ω ↦ (φ.continuous.tendsto _).comp (hΦ_tend z ω))
  simp_rw [hN_eq] at hL_tend
  have h_eq1 := tendsto_nhds_unique hL_tend hR_tend
  have h_eq2 : ∫ z : Z, (∫ ω, φ (pathwiseFlow (uldDrift f γ u) (fun s ↦ phasePack d (0,
        langevinSigma γ u • W s ω)) z t) ∂P) ∂(gibbsMeasure f u) =
      ∫ z : Z, kolmogorovExpectationSolution (uldDiffMatrix d γ u) φ (uldDrift f γ u) t z
        ∂(gibbsMeasure f u) := by
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    have hkol := integral_uldFlow_eq_kolmogorovExpectationSolution ha2 hγ hu.le hW
      φ.continuous.measurable ht_pos.le (phaseFst d z) (phaseSnd d z)
    simpa [uldFlow_def] using hkol
  rw [h_eq1, h_eq2]
  exact integral_kolmogorovExpectationSolution_eq ha1 ha2 hγ hu φ ht_pos.le

end KolmogorovInvariance

/-! ### Public Stationarity / Invariance Theorems for `uldFlow` and `SolvesULD` -/

section Invariance

/-- **Stationarity / invariance of the Gibbs measure under `uldFlow`**: if `(x₀, v₀)` is
distributed according to `gibbsMeasure f u` and independent of `W`, then `(x_t, v_t) = uldFlow`
has law `gibbsMeasure f u` for every `t ≥ 0` (including `d = 0`). -/
theorem hasLaw_uldFlow_gibbsMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {γ u : ℝ} (hγ : 0 ≤ γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (uldFlow f γ u W x₀ v₀ t) (gibbsMeasure f u) P := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact hz₀.congr (.of_forall fun ω ↦ uldFlow_zero f γ u W x₀ v₀ ω)
  · by_cases hd : d = 0
    · subst hd
      have hsub : ∀ a b : EuclideanSpace ℝ (Fin (0 + 0)), a = b := fun a b ↦ by
        ext i; exact Fin.elim0 i
      exact hz₀.congr (.of_forall fun ω ↦ hsub _ _)
    · let z₀' := hz₀.aemeasurable.mk (fun ω ↦ phasePack d (x₀ ω, v₀ ω))
      let x₀' : Ω → EuclideanSpace ℝ (Fin d) := phaseFst d ∘ z₀'
      let v₀' : Ω → EuclideanSpace ℝ (Fin d) := phaseSnd d ∘ z₀'
      have hx₀' : Measurable x₀' :=
        (phaseFst d).continuous.measurable.comp hz₀.aemeasurable.measurable_mk
      have hv₀' : Measurable v₀' :=
        (phaseSnd d).continuous.measurable.comp hz₀.aemeasurable.measurable_mk
      have hae_z : (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) =ᵐ[P] z₀' := hz₀.aemeasurable.ae_eq_mk
      have hz₀' : HasLaw (fun ω ↦ phasePack d (x₀' ω, v₀' ω)) (gibbsMeasure f u) P := by
        have hpack : (fun ω ↦ phasePack d (x₀' ω, v₀' ω)) = z₀' :=
          funext fun ω ↦ phasePack_phaseFst_phaseSnd (z₀' ω)
        rw [hpack]
        exact hz₀.congr hae_z.symm
      have hae_pair : (fun ω ↦ (x₀ ω, v₀ ω)) =ᵐ[P] (fun ω ↦ (x₀' ω, v₀' ω)) :=
        hae_z.mono fun ω hω ↦ by
          have h1 := congrArg (phaseFst d) hω
          have h2 := congrArg (phaseSnd d) hω
          simp only [phaseFst_phasePack, phaseSnd_phasePack] at h1 h2
          exact Prod.ext h1 h2
      have hind' : IndepFun (fun ω ↦ (x₀' ω, v₀' ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P :=
        hind.congr hae_pair .rfl
      have haux := hasLaw_uldFlow_gibbsMeasure_aux ha1 ha2 hγ hu hW hx₀' hv₀' hz₀' hind' ht_pos
      have hae_flow : uldFlow f γ u W x₀ v₀ t =ᵐ[P] uldFlow f γ u W x₀' v₀' t :=
        hae_z.mono fun ω hω ↦ by
          simp only [uldFlow_def, hω, x₀', v₀', Function.comp_apply, phasePack_phaseFst_phaseSnd]
      exact haux.congr hae_flow

/-- Stationarity of the position component `uldPos`: `x_t` has law `targetGibbsMeasure f`. -/
theorem hasLaw_uldPos_targetGibbsMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {γ u : ℝ} (hγ : 0 ≤ γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (uldPos f γ u W x₀ v₀ t) (targetGibbsMeasure f) P := by
  have hflow := hasLaw_uldFlow_gibbsMeasure ha1 ha2 hγ hu hW hz₀ hind ht
  have hfst : HasLaw (phaseFst d) (targetGibbsMeasure f) (gibbsMeasure f u) :=
    ⟨(phaseFst d).continuous.measurable.aemeasurable, map_phaseFst_gibbsMeasure f u⟩
  exact (hfst.comp hflow).congr (.of_forall fun ω ↦ uldPos_def f γ u W x₀ v₀ t ω)

/-- Stationarity of the velocity component `uldVel`: `v_t` has law `gaussianVec u`. -/
theorem hasLaw_uldVel_gaussianVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {γ u : ℝ} (hγ : 0 ≤ γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (uldVel f γ u W x₀ v₀ t) (gaussianVec u) P := by
  have hflow := hasLaw_uldFlow_gibbsMeasure ha1 ha2 hγ hu hW hz₀ hind ht
  have hsnd : HasLaw (phaseSnd d) (gaussianVec u) (gibbsMeasure f u) :=
    ⟨(phaseSnd d).continuous.measurable.aemeasurable, ha1.map_phaseSnd_gibbsMeasure u⟩
  exact (hsnd.comp hflow).congr (.of_forall fun ω ↦ uldVel_def f γ u W x₀ v₀ t ω)

/-- Stationarity of each coordinate `uldVel · i`: `v_t i` has law `gaussianReal 0 u.toNNReal`. -/
theorem hasLaw_uldVel_coord_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {γ u : ℝ} (hγ : 0 ≤ γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin d) :
    HasLaw (fun ω ↦ uldVel f γ u W x₀ v₀ t ω i) (gaussianReal 0 u.toNNReal) P :=
  (hasLaw_coord_gaussianVec hu.le i).comp
    (hasLaw_uldVel_gaussianVec ha1 ha2 hγ hu hW hz₀ hind ht)

/-- Filtered-Brownian stationarity of `uldFlow`: `ℱ 0`-measurability of `(x₀, v₀)` and
`IsFilteredStandardBrownianVec ℱ W P` imply invariance of `gibbsMeasure f u`. -/
theorem HasLaw.uldFlow_gibbsMeasure_of_filtered {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {d : ℕ} {ℱ : Filtration ℝ≥0 mΩ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {γ u : ℝ} (hγ : 0 ≤ γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsFilteredStandardBrownianVec ℱ W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hx₀ : Measurable[ℱ 0] x₀) (hv₀ : Measurable[ℱ 0] v₀)
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (uldFlow f γ u W x₀ v₀ t) (gibbsMeasure f u) P := by
  have hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P := by
    have h0 := hW.indep_shift 0
    have h0' : Indep (.comap (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) inferInstance) (ℱ 0) P := by
      simpa only [NNReal.coe_zero, zero_add, hW.init_zero, sub_zero] using h0
    exact (IndepFun_iff_Indep _ _ _).mpr
      (indep_of_indep_of_le_right h0' (hx₀.prodMk hv₀).comap_le).symm
  exact hasLaw_uldFlow_gibbsMeasure ha1 ha2 hγ hu hW.toIsStandardBrownianVec hz₀ hind ht

/-- Stationarity for any strong solution `(x, v)` satisfying `SolvesULD T f γ u W x₀ v₀ x v`. -/
theorem SolvesULD.hasLaw_gibbsMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {T : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {γ u : ℝ} (hγ : 0 ≤ γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} {x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hsol : SolvesULD T f γ u W x₀ v₀ x v)
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasLaw (fun ω ↦ phasePack d (x t ω, v t ω)) (gibbsMeasure f u) P := by
  have hflow := hasLaw_uldFlow_gibbsMeasure ha1 ha2 hγ hu hW hz₀ hind ht.1
  have hsol_flow := solvesULD_uldPos_uldVel T ha2 γ u hW.continuous_path x₀ v₀
  exact hflow.congr (.of_forall fun ω ↦ by
    have heq := eqOn_of_solvesULD ha2 γ u hsol hsol_flow ω
    dsimp only
    have h1 : x t ω = uldPos f γ u W x₀ v₀ t ω := heq.1 ht
    have h2 : v t ω = uldVel f γ u W x₀ v₀ t ω := heq.2 ht
    rw [h1, h2, phasePack_uldPos_uldVel])

end Invariance

end Papers.arxiv_2508_16485

end

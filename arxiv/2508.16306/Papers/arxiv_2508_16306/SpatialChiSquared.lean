module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nishant Jain, Tong Zhang, "A Sharp
   KL-Convergence Analysis for Diffusion Models under Minimal Assumptions", arXiv:2508.16306
   (v1), https://arxiv.org/abs/2508.16306v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16306.ScoreIdentities

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Spatial Chi-Squared Laplacian–Jacobian Bound (`arXiv:2508.16306v1`)

This module establishes the pointwise posterior norm bound on `‖∇ s_r(t, z)‖_F^2`, the Lebesgue
integrability of `Δ q_t(z) * ‖∇ s_r(t, z)‖_F^2`, the combined chi-squared moment bound for
`E[‖η‖^{2l + 4} + d ‖η‖^{2l}]`, and the Young–Jensen spatial Laplacian–Jacobian bound for `d ≥ 2`,
its `d = 1` companion, and the unified `d ≥ 1` estimate, all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_16306.frob_rescaledScoreJacobian_sq_le_posterior_norm_sq`: pointwise bound
  `‖∇ s_r(t, z)‖_F^2 ≤ (E_{y|z}[‖y - z‖^2 / v^2])^2 + d / v^2`.
* `Papers.arxiv_2508_16306.integrable_scalarLaplacian_rescaledDensity_mul_jacobian_sq`:
  Lebesgue integrability of `z ↦ Δ q_t(z) * ‖∇ s_r(t, z)‖_F^2`.
* `Papers.arxiv_2508_16306.integral_norm_rpow_two_mul_add_four_add_mul_stdGaussian_le`:
  Gaussian moment inequality `E[‖η‖^{2l + 4}] + d E[‖η‖^{2l}] ≤ (d + 2l + 4)^{l + 2}`.
* `Papers.arxiv_2508_16306.integral_scalarLaplacian_rescaledDensity_mul_jacobian_sq_le`:
  `Lemma A.15` for `2 ≤ d`.
* `Papers.arxiv_2508_16306.integral_scalarLaplacian_rescaledDensity_mul_jacobian_sq_le_one`,
  `Papers.arxiv_2508_16306.integral_scalarLaplacian_rescaledDensity_mul_jacobian_sq_le_unified`:
  the `d = 1` companion and unified `1 ≤ d` estimate.

## Source correspondence

* `main.tex`, Lemma A.15 (, lines
  841–872).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Topology ContDiff Filter
open scoped ENNReal Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2508_16306

/-! ### Private Algebraic, Measure-Theoretic, and Gaussian Moment Helpers -/

private theorem frob_norm_sq_eq_sum_sq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
    show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private theorem norm_sq_eq_sum_sq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ^ 2 = ∑ i : Fin d, (v i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

private theorem cov_sq_le_var_mul_var {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    (cov[X, Y; μ]) ^ 2 ≤ Var[X; μ] * Var[Y; μ] := by
  have hX1 : Integrable X μ := hX.integrable one_le_two
  have hY1 : Integrable Y μ := hY.integrable one_le_two
  have hXX : Integrable (fun x ↦ X x * X x) μ :=
    (hX.integrable_mul hX).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hXY : Integrable (fun x ↦ X x * Y x) μ :=
    (hX.integrable_mul hY).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hYY : Integrable (fun x ↦ Y x * Y x) μ :=
    (hY.integrable_mul hY).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hVX : Var[X; μ] = (∫ x, X x * X x ∂μ) - (∫ x, X x ∂μ) * (∫ x, X x ∂μ) := by
    rw [← ProbabilityTheory.covariance_self hX.aestronglyMeasurable.aemeasurable,
      ProbabilityTheory.covariance_eq_sub hX hX]; rfl
  have hVY : Var[Y; μ] = (∫ x, Y x * Y x ∂μ) - (∫ x, Y x ∂μ) * (∫ x, Y x ∂μ) := by
    rw [← ProbabilityTheory.covariance_self hY.aestronglyMeasurable.aemeasurable,
      ProbabilityTheory.covariance_eq_sub hY hY]; rfl
  have hCXY : cov[X, Y; μ] = (∫ x, X x * Y x ∂μ) - (∫ x, X x ∂μ) * (∫ x, Y x ∂μ) := by
    rw [ProbabilityTheory.covariance_eq_sub hX hY]; rfl
  have hquad : ∀ c : ℝ, 0 ≤ Var[X; μ] + 2 * c * cov[X, Y; μ] + c ^ 2 * Var[Y; μ] := fun c ↦ by
    let Z : Ω → ℝ := fun x ↦ X x + c * Y x
    have hZ : MemLp Z 2 μ := hX.add (hY.const_mul c)
    have hnn : 0 ≤ Var[Z; μ] := ProbabilityTheory.variance_nonneg _ _
    rw [← ProbabilityTheory.covariance_self hZ.aestronglyMeasurable.aemeasurable,
      ProbabilityTheory.covariance_eq_sub hZ hZ] at hnn
    have hZ1 : (∫ x, Z x ∂μ) = (∫ x, X x ∂μ) + c * (∫ x, Y x ∂μ) := by
      simpa [Z] using (integral_add hX1 (hY1.const_mul c)).trans (by rw [integral_const_mul])
    have hZZ : (∫ x, (Z * Z) x ∂μ) = (∫ x, X x * X x ∂μ) + 2 * c * (∫ x, X x * Y x ∂μ) +
        c ^ 2 * (∫ x, Y x * Y x ∂μ) := by
      have hexp : ∀ x, (Z * Z) x = X x * X x + (2 * c) * (X x * Y x) + c ^ 2 * (Y x * Y x) := by
        intro x; simp only [Pi.mul_apply, Z]; ring
      have h12 : Integrable (fun x ↦ X x * X x + (2 * c) * (X x * Y x)) μ :=
        hXX.add (hXY.const_mul (2 * c))
      rw [integral_congr_ae (Filter.Eventually.of_forall hexp),
        integral_add h12 (hYY.const_mul (c ^ 2)), integral_add hXX (hXY.const_mul (2 * c)),
        integral_const_mul, integral_const_mul]
    rw [hZZ, hZ1] at hnn
    rw [hVX, hVY, hCXY]; nlinarith
  have hVY_nn : 0 ≤ Var[Y; μ] := ProbabilityTheory.variance_nonneg _ _
  rcases eq_or_lt_of_le hVY_nn with hVY0 | hVY_pos
  · rw [← hVY0, mul_zero]
    by_contra hlt
    have hcov_ne : cov[X, Y; μ] ≠ 0 := fun h0 ↦ hlt (by simp [h0])
    have h := hquad (-(Var[X; μ] + 1) / (2 * cov[X, Y; μ]))
    rw [← hVY0, mul_zero, add_zero] at h
    have hmul : 2 * (-(Var[X; μ] + 1) / (2 * cov[X, Y; μ])) * cov[X, Y; μ] =
        -(Var[X; μ] + 1) := by field_simp
    linarith
  · have h := hquad (-cov[X, Y; μ] / Var[Y; μ])
    have hmul : Var[X; μ] + 2 * (-cov[X, Y; μ] / Var[Y; μ]) * cov[X, Y; μ] +
        (-cov[X, Y; μ] / Var[Y; μ]) ^ 2 * Var[Y; μ] =
        (Var[X; μ] * Var[Y; μ] - (cov[X, Y; μ]) ^ 2) / Var[Y; μ] := by field_simp; ring
    rw [hmul, div_nonneg_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

private theorem integral_norm_rpow_two_mul_stdGaussian_eq {d : ℕ} (hd : 1 ≤ d) {p : ℝ}
    (hp : 0 ≤ p) :
    ∫ η : EuclideanSpace ℝ (Fin d), ‖η‖ ^ (2 * p) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      2 ^ p * Real.Gamma ((d : ℝ) / 2 + p) / Real.Gamma ((d : ℝ) / 2) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hmap := TauCeti.Probability.stdGaussian_map_norm_sq (EuclideanSpace ℝ (Fin d))
  rw [finrank_euclideanSpace_fin] at hmap
  have hchi := TauCeti.Probability.integral_rpow_chiSquaredMeasure (k := (d : ℝ)) (q := p)
    hd_pos (by linarith)
  have hchi_int : Integrable (fun x : ℝ ↦ x ^ p)
      (TauCeti.Probability.chiSquaredMeasure (d : ℝ)) :=
    (TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff hd_pos p).mpr (by linarith)
  rw [← hmap] at hchi_int
  rw [← hmap, integral_map (by fun_prop) hchi_int.aestronglyMeasurable] at hchi
  rw [← hchi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
  dsimp only
  rw [← Real.rpow_natCast ‖η‖ 2, ← Real.rpow_mul (norm_nonneg η), Nat.cast_ofNat]

private theorem integral_norm_rpow_two_mul_add_four_stdGaussian_eq {d : ℕ} (hd : 1 ≤ d)
    {l : ℝ} (hl : 0 ≤ l) :
    ∫ η : EuclideanSpace ℝ (Fin d), ‖η‖ ^ (2 * l + 4) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      ((d : ℝ) + 2 * l + 2) * ((d : ℝ) + 2 * l) *
        ∫ η : EuclideanSpace ℝ (Fin d), ‖η‖ ^ (2 * l) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have h1 := integral_norm_rpow_two_mul_stdGaussian_eq hd (p := l + 2) (by linarith)
  have h2 := integral_norm_rpow_two_mul_stdGaussian_eq hd hl
  rw [show 2 * (l + 2) = 2 * l + 4 by ring] at h1
  rw [h1, h2]
  have h2pow : (2 : ℝ) ^ (l + 2) = 4 * (2 : ℝ) ^ l := by
    rw [Real.rpow_add two_pos, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]; ring
  have hgam : Real.Gamma ((d : ℝ) / 2 + (l + 2)) =
      ((d : ℝ) / 2 + l + 1) * ((d : ℝ) / 2 + l) * Real.Gamma ((d : ℝ) / 2 + l) := by
    rw [show (d : ℝ) / 2 + (l + 2) = ((d : ℝ) / 2 + l + 1) + 1 by ring,
      Real.Gamma_add_one (by positivity),
      show (d : ℝ) / 2 + l + 1 = ((d : ℝ) / 2 + l) + 1 by ring,
      Real.Gamma_add_one (by positivity)]
    ring
  rw [h2pow, hgam]
  ring

private theorem integrable_posterior_standardized_sub_norm_rpow {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun z ↦
      ∫ y, ‖(Real.sqrt (rescaledVariance t))⁻¹ • (y - z)‖ ^ p ∂posteriorMeasure pData t z)
      (rescaledMarginal pData t) := by
  let ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun q ↦ (Real.sqrt (rescaledVariance t))⁻¹ • (q.1 - q.2)
  have hmap_ker : Measurable (fun z ↦
      (posteriorMeasure pData t z).map
        (fun y ↦ (Real.sqrt (rescaledVariance t))⁻¹ • (y - z))) := by
    have hfn : (fun z ↦ (posteriorMeasure pData t z).map
        (fun y ↦ (Real.sqrt (rescaledVariance t))⁻¹ • (y - z))) =
        fun z ↦ ((posteriorMeasure pData t z).map (fun y ↦ (y, z))).map ψ := by
      ext z s _; rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
    rw [hfn]
    exact (Measure.measurable_map ψ (by fun_prop)).comp (measurable_posteriorMeasure_pair pData ht)
  have hstd := integrable_norm_rpow_stdGaussian (d := d) hp
  rw [← bind_posteriorMeasure_map_sub_eq_stdGaussian pData ht] at hstd
  have hbind := (Measure.integrable_bind_iff hmap_ker hstd.aestronglyMeasurable).mp hstd
  refine hbind.2.congr ?_
  filter_upwards [hbind.1] with z hz
  simp only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
  exact integral_map (by fun_prop) hz.aestronglyMeasurable

private theorem continuous_scalarLaplacian_rescaledDensity {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) :
    Continuous (scalarLaplacian (rescaledDensity pData t)) := by
  have hdef : scalarLaplacian (rescaledDensity pData t) =
      fun z ↦ ∑ i : Fin d, coordDeriv i (coordDeriv i (rescaledDensity pData t)) z :=
    funext (scalarLaplacian_def (rescaledDensity pData t))
  rw [hdef]
  have hterm : ∀ i : Fin d, Continuous (coordDeriv i (coordDeriv i (rescaledDensity pData t))) := by
    intro i
    have hq := contDiff_rescaledDensity pData ht
    have hcd1 : ContDiff ℝ ∞ (coordDeriv i (rescaledDensity pData t)) := by
      have hfn : coordDeriv i (rescaledDensity pData t) =
          fun w ↦ fderiv ℝ (rescaledDensity pData t) w (EuclideanSpace.single i 1) :=
        funext (coordDeriv_def i (rescaledDensity pData t))
      rw [hfn]
      exact (hq.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hcd2 : ContDiff ℝ ∞ (coordDeriv i (coordDeriv i (rescaledDensity pData t))) := by
      have hfn : coordDeriv i (coordDeriv i (rescaledDensity pData t)) =
          fun w ↦ fderiv ℝ (coordDeriv i (rescaledDensity pData t)) w (EuclideanSpace.single i 1) :=
        funext (coordDeriv_def i (coordDeriv i (rescaledDensity pData t)))
      rw [hfn]
      exact (hcd1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    exact hcd2.continuous
  classical
  have hsum : ∀ s : Finset (Fin d),
      Continuous (fun z ↦ ∑ i ∈ s, coordDeriv i (coordDeriv i (rescaledDensity pData t)) z) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hterm i).add ih
  exact hsum Finset.univ

private theorem continuous_rescaledScoreJacobian_local {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) :
    Continuous (rescaledScoreJacobian pData t) := by
  have hdef : rescaledScoreJacobian pData t = fun z ↦
      Matrix.of fun i j ↦ coordDeriv j (fun w ↦ rescaledScore pData t w i) z :=
    funext (rescaledScoreJacobian_def pData t)
  rw [hdef]
  refine continuous_matrix fun i j ↦ ?_
  have hsmooth_proj : ContDiff ℝ ∞
      (fun z ↦ (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ (Fin d)))
        (rescaledScore pData t z)) :=
    (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ (Fin d))).contDiff.comp
      (contDiff_rescaledScore pData ht)
  have hsmooth : ContDiff ℝ ∞ (fun z ↦ rescaledScore pData t z i) := by
    simpa [EuclideanSpace.proj] using hsmooth_proj
  have hcd : ContDiff ℝ ∞ (fun z ↦ coordDeriv j (fun w ↦ rescaledScore pData t w i) z) := by
    simp_rw [coordDeriv_def]
    exact (hsmooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  exact hcd.continuous

/-! ### Pointwise Posterior Norm Bound on the Rescaled Score Jacobian -/

/-- Pointwise upper bound on the squared Frobenius norm of the rescaled score Jacobian in terms of
the posterior second moment of `(y - z) / (e^{2t} - 1)` and the dimension. -/
theorem frob_rescaledScoreJacobian_sq_le_posterior_norm_sq {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin d)) :
    ‖rescaledScoreJacobian pData t z‖ ^ 2 ≤
      (∫ y, ‖y - z‖ ^ 2 / (rescaledVariance t) ^ 2 ∂posteriorMeasure pData t z) ^ 2 +
        (d : ℝ) / (rescaledVariance t) ^ 2 := by
  have : IsProbabilityMeasure (posteriorMeasure pData t z) :=
    isProbabilityMeasure_posteriorMeasure pData ht z
  let v := rescaledVariance t
  have hv : 0 < v := rescaledVariance_pos ht
  let U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ v⁻¹ • (y - z)
  let V : Matrix (Fin d) (Fin d) ℝ := TauCeti.covMatrix ((posteriorMeasure pData t z).map U)
  have hU_memLp : ∀ k : Fin d, MemLp (fun y ↦ U y k) 2 (posteriorMeasure pData t z) := fun k ↦ by
    refine (memLp_two_iff_integrable_sq
      (by fun_prop : Continuous fun y ↦ U y k).aestronglyMeasurable).mpr ?_
    refine integrable_posteriorMeasure_of_poly_growth pData ht z (by fun_prop)
      (C := v⁻¹ ^ 2) (N := 2) (sq_nonneg _) fun y ↦ ?_
    simp only [U, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Real.norm_eq_abs, abs_pow]
    have hk : |y k - z k| ≤ 1 + ‖y - z‖ := by
      have hpi := PiLp.norm_apply_le (y - z) k
      simp only [PiLp.sub_apply, Real.norm_eq_abs] at hpi
      linarith
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hv.le), mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hk 2) (sq_nonneg _)
  have hV_cov : ∀ i j : Fin d,
      V i j = cov[fun y ↦ U y i, fun y ↦ U y j; posteriorMeasure pData t z] := fun i j ↦ by
    rw [show V i j = cov[fun u : EuclideanSpace ℝ (Fin d) ↦ u i, fun u ↦ u j;
        (posteriorMeasure pData t z).map U] from TauCeti.covMatrix_apply _ i j,
      ProbabilityTheory.covariance_map
        (by fun_prop : Continuous fun u : EuclideanSpace ℝ (Fin d) ↦ u i).aestronglyMeasurable
        (by fun_prop : Continuous fun u : EuclideanSpace ℝ (Fin d) ↦ u j).aestronglyMeasurable
        (by fun_prop : Measurable U).aemeasurable]
    rfl
  have hV_var : ∀ i : Fin d,
      V i i = Var[fun y ↦ U y i; posteriorMeasure pData t z] := fun i ↦ by
    rw [hV_cov i i,
      ProbabilityTheory.covariance_self (hU_memLp i).aestronglyMeasurable.aemeasurable]
  have hV_diag_nn : ∀ i : Fin d, 0 ≤ V i i := fun i ↦ by
    rw [hV_var i]; exact ProbabilityTheory.variance_nonneg _ _
  -- Step 1: `‖V - v⁻¹ • 1‖_F^2 ≤ ‖V‖_F^2 + d / v^2`.
  have hJ_le : ‖rescaledScoreJacobian pData t z‖ ^ 2 ≤ ‖V‖ ^ 2 + (d : ℝ) / v ^ 2 := by
    rw [rescaledScoreJacobian_eq_posterior_covMatrix_sub pData ht z,
      frob_norm_sq_eq_sum_sq, frob_norm_sq_eq_sum_sq]
    have hexp_sum : (∑ i : Fin d, ∑ j : Fin d,
        ((V - v⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) ^ 2) =
        (∑ i : Fin d, ∑ j : Fin d, (V i j) ^ 2) - 2 * v⁻¹ * (∑ i : Fin d, V i i) +
          (d : ℝ) / v ^ 2 := by
      have hterm : ∀ i : Fin d, (∑ j : Fin d,
          (V i j - v⁻¹ * (1 : Matrix (Fin d) (Fin d) ℝ) i j) ^ 2) =
          (∑ j : Fin d, (V i j) ^ 2) - 2 * v⁻¹ * V i i + v⁻¹ ^ 2 := fun i ↦ by
        have hsub : ∀ j : Fin d, (V i j - v⁻¹ * (1 : Matrix (Fin d) (Fin d) ℝ) i j) ^ 2 =
            (V i j) ^ 2 + (if i = j then -2 * v⁻¹ * V i i + v⁻¹ ^ 2 else 0) := fun j ↦ by
          by_cases hij : i = j
          · subst hij; simp; ring
          · simp [hij]
        simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        ring
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hterm, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      ring
    rw [hexp_sum]
    have htr_nn : 0 ≤ ∑ i : Fin d, V i i := Finset.sum_nonneg fun i _ ↦ hV_diag_nn i
    have : 0 ≤ 2 * v⁻¹ * ∑ i : Fin d, V i i := by positivity
    linarith
  -- Step 2: By Cauchy–Schwarz on covariance, `‖V‖_F^2 ≤ (∑ i, V i i)^2`.
  have hV_frob_le : ‖V‖ ^ 2 ≤ (∑ i : Fin d, V i i) ^ 2 := by
    rw [frob_norm_sq_eq_sum_sq, sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [hV_cov i j, hV_var i, hV_var j]
    exact cov_sq_le_var_mul_var (hU_memLp i) (hU_memLp j)
  -- Step 3: `∑ i, V i i ≤ E_{y|z}[‖y - z‖^2 / v^2]`.
  have htr_le : (∑ i : Fin d, V i i) ≤
      ∫ y, ‖y - z‖ ^ 2 / v ^ 2 ∂posteriorMeasure pData t z := by
    have hdiag_le : ∀ i : Fin d,
        V i i ≤ ∫ y, (U y i) ^ 2 ∂posteriorMeasure pData t z := fun i ↦ by
      rw [hV_cov i i, ProbabilityTheory.covariance_eq_sub (hU_memLp i) (hU_memLp i)]
      simp only [Pi.mul_apply, ← sq]
      nlinarith [sq_nonneg (∫ y, U y i ∂posteriorMeasure pData t z)]
    have hint_sq : ∀ i : Fin d,
        Integrable (fun y ↦ (U y i) ^ 2) (posteriorMeasure pData t z) := fun i ↦
      ((hU_memLp i).integrable_mul (hU_memLp i)).congr
        (Filter.Eventually.of_forall fun _ ↦ (sq _).symm)
    calc
      ∑ i : Fin d, V i i
        ≤ ∑ i : Fin d, ∫ y, (U y i) ^ 2 ∂posteriorMeasure pData t z :=
          Finset.sum_le_sum fun i _ ↦ hdiag_le i
      _ = ∫ y, (∑ i : Fin d, (U y i) ^ 2) ∂posteriorMeasure pData t z :=
          (integral_finsetSum Finset.univ fun i _ ↦ hint_sq i).symm
      _ = ∫ y, ‖y - z‖ ^ 2 / v ^ 2 ∂posteriorMeasure pData t z := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
          dsimp only
          rw [← norm_sq_eq_sum_sq (U y), norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hv.le), mul_pow, inv_pow, div_eq_inv_mul]
  have htr_nn : 0 ≤ ∑ i : Fin d, V i i := Finset.sum_nonneg fun i _ ↦ hV_diag_nn i
  have htr_sq_le : (∑ i : Fin d, V i i) ^ 2 ≤
      (∫ y, ‖y - z‖ ^ 2 / v ^ 2 ∂posteriorMeasure pData t z) ^ 2 :=
    pow_le_pow_left₀ htr_nn htr_le 2
  linarith

/-! ### Integrability of `Δ q_t(z) * ‖∇ s_r(t, z)‖_F^2` -/

/-- The product `z ↦ Δ q_t(z) * ‖∇ s_r(t, z)‖_F^2` is Lebesgue integrable on `ℝ^d` for `0 < t`. -/
theorem integrable_scalarLaplacian_rescaledDensity_mul_jacobian_sq {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun z ↦
      scalarLaplacian (rescaledDensity pData t) z * ‖rescaledScoreJacobian pData t z‖ ^ 2)
      volume := by
  obtain ⟨C, hC0, hC⟩ := pointwise_bounds_posteriorCubeMoment pData ht le_rfl
  have hmeas_div : AEStronglyMeasurable (fun z ↦
      (scalarLaplacian (rescaledDensity pData t) z / rescaledDensity pData t z) *
        ‖rescaledScoreJacobian pData t z‖ ^ 2) volume := by
    have hcont : Continuous fun z ↦
        (scalarLaplacian (rescaledDensity pData t) z / rescaledDensity pData t z) *
          ‖rescaledScoreJacobian pData t z‖ ^ 2 :=
      ((continuous_scalarLaplacian_rescaledDensity pData ht).div
        (contDiff_rescaledDensity pData ht).continuous
        fun z ↦ (rescaledDensity_pos pData ht z).ne').mul
        ((continuous_rescaledScoreJacobian_local pData ht).norm.pow 2)
    exact hcont.aestronglyMeasurable
  have hint_marg : Integrable (fun z ↦
      (scalarLaplacian (rescaledDensity pData t) z / rescaledDensity pData t z) *
        ‖rescaledScoreJacobian pData t z‖ ^ 2) (rescaledMarginal pData t) := by
    refine integrable_rescaledMarginal_of_posteriorCube_bound pData ht hmeas_div
      (C := Real.exp (-2 * t) * C ^ 3) (k := 5) (by positivity) fun z ↦ ?_
    have hcube_nn : 0 ≤ posteriorCubeMoment pData t z :=
      le_trans zero_le_one (one_le_posteriorCubeMoment pData ht z)
    have hJ : ‖rescaledScoreJacobian pData t z‖ ^ 2 ≤
        C ^ 2 * (posteriorCubeMoment pData t z) ^ 4 := by
      have h1 := (hC t ⟨le_rfl, le_rfl⟩ z).2.1
      calc
        ‖rescaledScoreJacobian pData t z‖ ^ 2
          ≤ (C * (posteriorCubeMoment pData t z) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = C ^ 2 * (posteriorCubeMoment pData t z) ^ 4 := by ring
    have hlap_le : |scalarLaplacian (rescaledDensity pData t) z / rescaledDensity pData t z| ≤
        Real.exp (-2 * t) * C * posteriorCubeMoment pData t z := by
      have hdt := (hC t ⟨le_rfl, le_rfl⟩ z).2.2.2.2.2
      rw [deriv_rescaledDensity_eq_exp_mul_scalarLaplacian pData ht z, mul_div_assoc, abs_mul,
        abs_of_pos (Real.exp_pos (2 * t))] at hdt
      have hmul := mul_le_mul_of_nonneg_left hdt (Real.exp_pos (-2 * t)).le
      have hexp : Real.exp (-2 * t) * Real.exp (2 * t) = 1 := by
        rw [← Real.exp_add]; simp
      calc
        |scalarLaplacian (rescaledDensity pData t) z / rescaledDensity pData t z|
          = (Real.exp (-2 * t) * Real.exp (2 * t)) *
              |scalarLaplacian (rescaledDensity pData t) z / rescaledDensity pData t z| := by
            rw [hexp, one_mul]
        _ = Real.exp (-2 * t) * (Real.exp (2 * t) *
              |scalarLaplacian (rescaledDensity pData t) z / rescaledDensity pData t z|) := by ring
        _ ≤ Real.exp (-2 * t) * (C * posteriorCubeMoment pData t z) := hmul
        _ = Real.exp (-2 * t) * C * posteriorCubeMoment pData t z := by ring
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
    calc
      |scalarLaplacian (rescaledDensity pData t) z / rescaledDensity pData t z| *
          ‖rescaledScoreJacobian pData t z‖ ^ 2
        ≤ (Real.exp (-2 * t) * C * posteriorCubeMoment pData t z) *
            (C ^ 2 * (posteriorCubeMoment pData t z) ^ 4) :=
          mul_le_mul hlap_le hJ (sq_nonneg _) (mul_nonneg (by positivity) hcube_nn)
      _ = Real.exp (-2 * t) * C ^ 3 * (posteriorCubeMoment pData t z) ^ 5 := by ring
  have hq_meas : Measurable (fun z ↦ ENNReal.ofReal (rescaledDensity pData t z)) :=
    ENNReal.measurable_ofReal.comp (contDiff_rescaledDensity pData ht).continuous.measurable
  rw [rescaledMarginal_eq_withDensity pData ht,
    integrable_withDensity_iff_integrable_smul₀' hq_meas.aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hint_marg
  refine hint_marg.congr (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (rescaledDensity_nonneg pData t z), smul_eq_mul, ← mul_assoc,
    mul_div_cancel₀ _ (rescaledDensity_pos pData ht z).ne']

/-! ### Combined Chi-Squared Moment Bound -/

/-- Combined standard Gaussian moment bound
`E[‖η‖^{2l + 4}] + d E[‖η‖^{2l}] ≤ (d + 2l + 4)^{l + 2}` for `1 ≤ d` and `0 < l`. -/
theorem integral_norm_rpow_two_mul_add_four_add_mul_stdGaussian_le {d : ℕ} (hd : 1 ≤ d)
    {l : ℝ} (hl : 0 < l) :
    (∫ η : EuclideanSpace ℝ (Fin d), ‖η‖ ^ (2 * l + 4) ∂stdGaussian (EuclideanSpace ℝ (Fin d))) +
        (d : ℝ) *
          ∫ η : EuclideanSpace ℝ (Fin d), ‖η‖ ^ (2 * l) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤
      ((d : ℝ) + 2 * l + 4) ^ (l + 2) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  rw [integral_norm_rpow_two_mul_add_four_stdGaussian_eq hd hl.le]
  have hcomb : ((d : ℝ) + 2 * l + 2) * ((d : ℝ) + 2 * l) *
        (∫ η : EuclideanSpace ℝ (Fin d), ‖η‖ ^ (2 * l) ∂stdGaussian (EuclideanSpace ℝ (Fin d))) +
      (d : ℝ) *
        (∫ η : EuclideanSpace ℝ (Fin d), ‖η‖ ^ (2 * l) ∂stdGaussian (EuclideanSpace ℝ (Fin d))) =
      (((d : ℝ) + 2 * l + 2) * ((d : ℝ) + 2 * l) + (d : ℝ)) *
        ∫ η : EuclideanSpace ℝ (Fin d), ‖η‖ ^ (2 * l) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    ring
  rw [hcomb]
  have hpoly : ((d : ℝ) + 2 * l + 2) * ((d : ℝ) + 2 * l) + (d : ℝ) ≤
      ((d : ℝ) + 2 * l + 4) ^ 2 := by
    nlinarith
  have hint_nn : 0 ≤ ∫ η : EuclideanSpace ℝ (Fin d),
      ‖η‖ ^ (2 * l) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hmom_le : ∫ η : EuclideanSpace ℝ (Fin d),
      ‖η‖ ^ (2 * l) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤
      ((d : ℝ) + 2 * l + 4) ^ l :=
    (integral_norm_rpow_two_mul_stdGaussian_le hd hl.le).trans
      (Real.rpow_le_rpow (by positivity) (by linarith) hl.le)
  calc
    (((d : ℝ) + 2 * l + 2) * ((d : ℝ) + 2 * l) + (d : ℝ)) *
        ∫ η : EuclideanSpace ℝ (Fin d), ‖η‖ ^ (2 * l) ∂stdGaussian (EuclideanSpace ℝ (Fin d))
      ≤ ((d : ℝ) + 2 * l + 4) ^ 2 * ((d : ℝ) + 2 * l + 4) ^ l :=
        mul_le_mul hpoly hmom_le hint_nn (sq_nonneg _)
    _ = ((d : ℝ) + 2 * l + 4) ^ (l + 2) := by
        rw [← Real.rpow_natCast ((d : ℝ) + 2 * l + 4) 2, Nat.cast_ofNat,
          ← Real.rpow_add (by positivity), show (2 : ℝ) + l = l + 2 by ring]

/-! ### Young–Jensen Master Inequality and Dimension Specializations -/

private theorem integral_scalarLaplacian_mul_jacobian_sq_le_young {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t l m c : ℝ} (ht : 0 < t) (hlm : l.HolderConjugate m) (hc : 0 < c) :
    ∫ z, scalarLaplacian (rescaledDensity pData t) z * ‖rescaledScoreJacobian pData t z‖ ^ 2 ≤
      (c⁻¹ ^ l / l) * (rescaledVariance t) ^ (-(l + 2)) *
        ((∫ η : EuclideanSpace ℝ (Fin d),
            ‖η‖ ^ (2 * l + 4) ∂stdGaussian (EuclideanSpace ℝ (Fin d))) +
          (d : ℝ) *
            ∫ η : EuclideanSpace ℝ (Fin d),
              ‖η‖ ^ (2 * l) ∂stdGaussian (EuclideanSpace ℝ (Fin d))) -
        Real.exp (-2 * t) * (c ^ m / (2 * m)) *
          deriv (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 2 ∂rescaledMarginal pData τ) t := by
  let v := rescaledVariance t
  have hv : 0 < v := rescaledVariance_pos ht
  have hl1 : 1 < l := hlm.lt
  have hl0 : 0 < l := by linarith
  have hm0 : 0 < m := by linarith [hlm.symm.lt]
  let W : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z ↦ ∫ y, ‖y - z‖ ^ 2 / v ^ 2 ∂posteriorMeasure pData t z
  let η : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z y ↦ (Real.sqrt v)⁻¹ • (y - z)
  -- Step 1: Rewrite the Lebesgue integral as a `rescaledMarginal` integral.
  have hlhs_eq : (∫ z, scalarLaplacian (rescaledDensity pData t) z *
        ‖rescaledScoreJacobian pData t z‖ ^ 2) =
      ∫ z, (scalarLaplacian (rescaledDensity pData t) z / rescaledDensity pData t z) *
        ‖rescaledScoreJacobian pData t z‖ ^ 2 ∂rescaledMarginal pData t := by
    have hq_meas : Measurable (fun z ↦ ENNReal.ofReal (rescaledDensity pData t z)) :=
      ENNReal.measurable_ofReal.comp (contDiff_rescaledDensity pData ht).continuous.measurable
    rw [rescaledMarginal_eq_withDensity pData ht,
      integral_withDensity_eq_integral_toReal_smul hq_meas
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (rescaledDensity_nonneg pData t z), smul_eq_mul, ← mul_assoc,
      mul_div_cancel₀ _ (rescaledDensity_pos pData ht z).ne']
  have hlhs_int : Integrable (fun z ↦
      (scalarLaplacian (rescaledDensity pData t) z / rescaledDensity pData t z) *
        ‖rescaledScoreJacobian pData t z‖ ^ 2) (rescaledMarginal pData t) := by
    have hq_meas : Measurable (fun z ↦ ENNReal.ofReal (rescaledDensity pData t z)) :=
      ENNReal.measurable_ofReal.comp (contDiff_rescaledDensity pData ht).continuous.measurable
    rw [rescaledMarginal_eq_withDensity pData ht,
      integrable_withDensity_iff_integrable_smul₀' hq_meas.aemeasurable
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine (integrable_scalarLaplacian_rescaledDensity_mul_jacobian_sq pData ht).congr
      (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (rescaledDensity_nonneg pData t z), smul_eq_mul, ← mul_assoc,
      mul_div_cancel₀ _ (rescaledDensity_pos pData ht z).ne']
  -- Step 2: Pointwise Young + Jacobian + Jensen bound for each `z`.
  have hW_rpow_le : ∀ (z : EuclideanSpace ℝ (Fin d)) {r : ℝ}, 1 ≤ r →
      (W z) ^ r ≤ v ^ (-r) * ∫ y, ‖η z y‖ ^ (2 * r) ∂posteriorMeasure pData t z := by
    intro z r hr1
    have : IsProbabilityMeasure (posteriorMeasure pData t z) :=
      isProbabilityMeasure_posteriorMeasure pData ht z
    have hr0 : 0 ≤ r := by linarith
    have hint_base : Integrable (fun y ↦ ‖y - z‖ ^ 2 / v ^ 2) (posteriorMeasure pData t z) :=
      integrable_posteriorMeasure_of_poly_growth pData ht z (by fun_prop)
        (C := v⁻¹ ^ 2) (N := 2) (by positivity) fun y ↦ by
          rw [Real.norm_of_nonneg (by positivity), div_eq_inv_mul, inv_pow]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (by linarith : ‖y - z‖ ≤ 1 + ‖y - z‖) 2)
            (by positivity)
    have hint_rpow : Integrable (fun y ↦ (‖y - z‖ ^ 2 / v ^ 2) ^ r)
        (posteriorMeasure pData t z) := by
      have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ (‖y - z‖ ^ 2 / v ^ 2) ^ r) :=
        ((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2 |>.div_const
          (v ^ 2)).rpow_const fun _ ↦ Or.inr hr0
      refine integrable_posteriorMeasure_of_poly_growth pData ht z hcont
        (C := v ^ (-2 * r)) (N := ⌈2 * r⌉₊) (by positivity) fun y ↦ ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) r)]
      have hbase_eq : (‖y - z‖ ^ 2 / v ^ 2) ^ r = v ^ (-2 * r) * ‖y - z‖ ^ (2 * r) := by
        rw [div_eq_mul_inv, Real.mul_rpow (sq_nonneg _) (inv_nonneg.mpr (sq_nonneg _)),
          ← Real.rpow_natCast ‖y - z‖ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat,
          Real.inv_rpow (sq_nonneg _), ← Real.rpow_natCast v 2, ← Real.rpow_mul hv.le,
          Nat.cast_ofNat, ← Real.rpow_neg hv.le, mul_comm]
        congr 1; ring
      rw [hbase_eq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 : 1 ≤ 1 + ‖y - z‖ := by linarith [norm_nonneg (y - z)]
      calc
        ‖y - z‖ ^ (2 * r)
          ≤ (1 + ‖y - z‖) ^ (2 * r) :=
            Real.rpow_le_rpow (norm_nonneg _) (by linarith) (by linarith)
        _ ≤ (1 + ‖y - z‖) ^ ((⌈2 * r⌉₊ : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil (2 * r))
        _ = (1 + ‖y - z‖) ^ ⌈2 * r⌉₊ := Real.rpow_natCast _ _
    have hjensen : (W z) ^ r ≤ ∫ y, (‖y - z‖ ^ 2 / v ^ 2) ^ r ∂posteriorMeasure pData t z :=
      (convexOn_rpow hr1).map_integral_le
        (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hr0)
        isClosed_Ici (Filter.Eventually.of_forall fun _ ↦ Set.mem_Ici.mpr (by positivity))
        hint_base hint_rpow
    refine hjensen.trans_eq ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    have hη_sq : ‖η z y‖ ^ 2 = v⁻¹ * ‖y - z‖ ^ 2 := by
      simp only [η, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg v)),
        mul_pow, inv_pow, Real.sq_sqrt hv.le]
    have hpt : ‖y - z‖ ^ 2 / v ^ 2 = v⁻¹ * ‖η z y‖ ^ 2 := by
      rw [hη_sq]; field_simp
    rw [hpt, Real.mul_rpow (inv_nonneg.mpr hv.le) (sq_nonneg _), Real.inv_rpow hv.le,
      ← Real.rpow_neg hv.le, ← Real.rpow_natCast ‖η z y‖ 2,
      ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]
  have hpt_bound : ∀ z : EuclideanSpace ℝ (Fin d),
      (scalarLaplacian (rescaledDensity pData t) z / rescaledDensity pData t z) *
          ‖rescaledScoreJacobian pData t z‖ ^ 2 ≤
        (c⁻¹ ^ l / l) * v ^ (-(l + 2)) *
            ((∫ y, ‖η z y‖ ^ (2 * l + 4) ∂posteriorMeasure pData t z) +
              (d : ℝ) * ∫ y, ‖η z y‖ ^ (2 * l) ∂posteriorMeasure pData t z) +
          (c ^ m / m) * ‖rescaledScoreJacobian pData t z‖ ^ 2 := fun z ↦ by
    have hW_nn : 0 ≤ W z := integral_nonneg fun _ ↦ by positivity
    have hlap_le_W : scalarLaplacian (rescaledDensity pData t) z / rescaledDensity pData t z ≤
        W z := by
      rw [scalarLaplacian_rescaledDensity_div_eq pData ht z, neg_div]
      have hdv : 0 ≤ (d : ℝ) / rescaledVariance t := by positivity
      dsimp [W, v]
      linarith
    have h1 : (scalarLaplacian (rescaledDensity pData t) z / rescaledDensity pData t z) *
        ‖rescaledScoreJacobian pData t z‖ ^ 2 ≤
        W z * ‖rescaledScoreJacobian pData t z‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hlap_le_W (sq_nonneg _)
    have hyoung : W z ≤ (c⁻¹ ^ l / l) * (W z) ^ l + c ^ m / m := by
      have hy := Real.young_inequality_of_nonneg (div_nonneg hW_nn hc.le) hc.le hlm
      rw [div_mul_cancel₀ _ hc.ne', Real.div_rpow hW_nn hc.le] at hy
      have hrew : (W z) ^ l / c ^ l / l = (c⁻¹ ^ l / l) * (W z) ^ l := by
        rw [Real.inv_rpow hc.le]; ring
      linarith
    have h2 : W z * ‖rescaledScoreJacobian pData t z‖ ^ 2 ≤
        (c⁻¹ ^ l / l) * ((W z) ^ l * ‖rescaledScoreJacobian pData t z‖ ^ 2) +
          (c ^ m / m) * ‖rescaledScoreJacobian pData t z‖ ^ 2 := by
      calc
        W z * ‖rescaledScoreJacobian pData t z‖ ^ 2
          ≤ ((c⁻¹ ^ l / l) * (W z) ^ l + c ^ m / m) * ‖rescaledScoreJacobian pData t z‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hyoung (sq_nonneg _)
        _ = (c⁻¹ ^ l / l) * ((W z) ^ l * ‖rescaledScoreJacobian pData t z‖ ^ 2) +
              (c ^ m / m) * ‖rescaledScoreJacobian pData t z‖ ^ 2 := by ring
    have h3 : (W z) ^ l * ‖rescaledScoreJacobian pData t z‖ ^ 2 ≤
        (W z) ^ (l + 2) + ((d : ℝ) / v ^ 2) * (W z) ^ l := by
      have hfrob := frob_rescaledScoreJacobian_sq_le_posterior_norm_sq pData ht z
      have hpow_add : (W z) ^ l * (W z) ^ 2 = (W z) ^ (l + 2) := by
        rcases eq_or_lt_of_le hW_nn with hW0 | hW_pos
        · rw [← hW0, Real.zero_rpow hl0.ne', Real.zero_rpow (by linarith : l + 2 ≠ 0), zero_mul]
        · rw [← Real.rpow_natCast (W z) 2, Nat.cast_ofNat, ← Real.rpow_add hW_pos]
      calc
        (W z) ^ l * ‖rescaledScoreJacobian pData t z‖ ^ 2
          ≤ (W z) ^ l * ((W z) ^ 2 + (d : ℝ) / v ^ 2) :=
            mul_le_mul_of_nonneg_left hfrob (Real.rpow_nonneg hW_nn l)
        _ = (W z) ^ l * (W z) ^ 2 + ((d : ℝ) / v ^ 2) * (W z) ^ l := by ring
        _ = (W z) ^ (l + 2) + ((d : ℝ) / v ^ 2) * (W z) ^ l := by rw [hpow_add]
    have h4 : (W z) ^ (l + 2) + ((d : ℝ) / v ^ 2) * (W z) ^ l ≤
        v ^ (-(l + 2)) *
          ((∫ y, ‖η z y‖ ^ (2 * l + 4) ∂posteriorMeasure pData t z) +
            (d : ℝ) * ∫ y, ‖η z y‖ ^ (2 * l) ∂posteriorMeasure pData t z) := by
      have hj1 := hW_rpow_le z (r := l + 2) (by linarith)
      rw [show 2 * (l + 2) = 2 * l + 4 by ring] at hj1
      have hj2 := hW_rpow_le z (r := l) hl1.le
      have hv_split : ((d : ℝ) / v ^ 2) * v ^ (-l) = v ^ (-(l + 2)) * (d : ℝ) := by
        rw [div_eq_mul_inv, ← Real.rpow_natCast v 2, Nat.cast_ofNat, ← Real.rpow_neg hv.le,
          mul_assoc, ← Real.rpow_add hv, show (-2 : ℝ) + -l = -(l + 2) by ring, mul_comm]
      have hmul2 : ((d : ℝ) / v ^ 2) * (W z) ^ l ≤
          v ^ (-(l + 2)) * ((d : ℝ) * ∫ y, ‖η z y‖ ^ (2 * l) ∂posteriorMeasure pData t z) := by
        calc
          ((d : ℝ) / v ^ 2) * (W z) ^ l
            ≤ ((d : ℝ) / v ^ 2) *
                (v ^ (-l) * ∫ y, ‖η z y‖ ^ (2 * l) ∂posteriorMeasure pData t z) :=
              mul_le_mul_of_nonneg_left hj2 (by positivity)
          _ = (((d : ℝ) / v ^ 2) * v ^ (-l)) *
                ∫ y, ‖η z y‖ ^ (2 * l) ∂posteriorMeasure pData t z := by ring
          _ = v ^ (-(l + 2)) *
                ((d : ℝ) * ∫ y, ‖η z y‖ ^ (2 * l) ∂posteriorMeasure pData t z) := by
              rw [hv_split]; ring
      linarith
    have hcoeff_nn : 0 ≤ c⁻¹ ^ l / l := by positivity
    calc
      (scalarLaplacian (rescaledDensity pData t) z / rescaledDensity pData t z) *
          ‖rescaledScoreJacobian pData t z‖ ^ 2
        ≤ (c⁻¹ ^ l / l) * ((W z) ^ l * ‖rescaledScoreJacobian pData t z‖ ^ 2) +
            (c ^ m / m) * ‖rescaledScoreJacobian pData t z‖ ^ 2 := h1.trans h2
      _ ≤ (c⁻¹ ^ l / l) *
            (v ^ (-(l + 2)) *
              ((∫ y, ‖η z y‖ ^ (2 * l + 4) ∂posteriorMeasure pData t z) +
                (d : ℝ) * ∫ y, ‖η z y‖ ^ (2 * l) ∂posteriorMeasure pData t z)) +
            (c ^ m / m) * ‖rescaledScoreJacobian pData t z‖ ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left (h3.trans h4) hcoeff_nn) le_rfl
      _ = _ := by ring
  -- Step 3: Integrate the pointwise bound over `rescaledMarginal pData t`.
  have hint_η1 : Integrable (fun z ↦
      ∫ y, ‖η z y‖ ^ (2 * l + 4) ∂posteriorMeasure pData t z) (rescaledMarginal pData t) :=
    integrable_posterior_standardized_sub_norm_rpow pData ht (p := 2 * l + 4) (by linarith)
  have hint_η2 : Integrable (fun z ↦
      ∫ y, ‖η z y‖ ^ (2 * l) ∂posteriorMeasure pData t z) (rescaledMarginal pData t) :=
    integrable_posterior_standardized_sub_norm_rpow pData ht (p := 2 * l) (by linarith)
  have hint_jac : Integrable (fun z ↦ ‖rescaledScoreJacobian pData t z‖ ^ 2)
      (rescaledMarginal pData t) :=
    integrable_frob_rescaledScoreJacobian_sq pData ht
  have hint_sum : Integrable (fun z ↦
      (∫ y, ‖η z y‖ ^ (2 * l + 4) ∂posteriorMeasure pData t z) +
        (d : ℝ) * ∫ y, ‖η z y‖ ^ (2 * l) ∂posteriorMeasure pData t z)
      (rescaledMarginal pData t) :=
    hint_η1.add (hint_η2.const_mul (d : ℝ))
  have hint_rhs1 : Integrable (fun z ↦
      (c⁻¹ ^ l / l) * v ^ (-(l + 2)) *
        ((∫ y, ‖η z y‖ ^ (2 * l + 4) ∂posteriorMeasure pData t z) +
          (d : ℝ) * ∫ y, ‖η z y‖ ^ (2 * l) ∂posteriorMeasure pData t z))
      (rescaledMarginal pData t) :=
    hint_sum.const_mul _
  have hint_rhs2 : Integrable (fun z ↦ (c ^ m / m) * ‖rescaledScoreJacobian pData t z‖ ^ 2)
      (rescaledMarginal pData t) :=
    hint_jac.const_mul _
  have hint_rhs : Integrable (fun z ↦
      (c⁻¹ ^ l / l) * v ^ (-(l + 2)) *
          ((∫ y, ‖η z y‖ ^ (2 * l + 4) ∂posteriorMeasure pData t z) +
            (d : ℝ) * ∫ y, ‖η z y‖ ^ (2 * l) ∂posteriorMeasure pData t z) +
        (c ^ m / m) * ‖rescaledScoreJacobian pData t z‖ ^ 2) (rescaledMarginal pData t) :=
    hint_rhs1.add hint_rhs2
  have hint_le := integral_mono hlhs_int hint_rhs hpt_bound
  rw [integral_add hint_rhs1 hint_rhs2, integral_const_mul,
    integral_add hint_η1 (hint_η2.const_mul (d : ℝ)),
    integral_const_mul, integral_const_mul] at hint_le
  -- Step 4: Identify the two posterior expectations with `stdGaussian` and apply Lemma A.11.
  have hstd1 : (∫ z, (∫ y, ‖η z y‖ ^ (2 * l + 4) ∂posteriorMeasure pData t z)
        ∂rescaledMarginal pData t) =
      ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ ^ (2 * l + 4)
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) :=
    integral_posteriorMeasure_standardized_sub pData ht
      (g := fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ (2 * l + 4))
      (integrable_norm_rpow_stdGaussian (by linarith))
  have hstd2 : (∫ z, (∫ y, ‖η z y‖ ^ (2 * l) ∂posteriorMeasure pData t z)
        ∂rescaledMarginal pData t) =
      ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ ^ (2 * l)
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) :=
    integral_posteriorMeasure_standardized_sub pData ht
      (g := fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ (2 * l))
      (integrable_norm_rpow_stdGaussian (by linarith))
  have hderiv : deriv (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 2 ∂rescaledMarginal pData τ) t =
      -2 * Real.exp (2 * t) *
        ∫ z, ‖rescaledScoreJacobian pData t z‖ ^ 2 ∂rescaledMarginal pData t :=
    (hasDerivAt_integral_norm_rescaledScore_sq pData ht).deriv
  have hjac_eq : (∫ z, ‖rescaledScoreJacobian pData t z‖ ^ 2 ∂rescaledMarginal pData t) =
      -(Real.exp (-2 * t) / 2) *
        deriv (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 2 ∂rescaledMarginal pData τ) t := by
    rw [hderiv]
    have hexp : Real.exp (-2 * t) * Real.exp (2 * t) = 1 := by
      rw [← Real.exp_add]; simp
    calc
      ∫ z, ‖rescaledScoreJacobian pData t z‖ ^ 2 ∂rescaledMarginal pData t
        = 1 * ∫ z, ‖rescaledScoreJacobian pData t z‖ ^ 2 ∂rescaledMarginal pData t :=
          (one_mul _).symm
      _ = (Real.exp (-2 * t) * Real.exp (2 * t)) *
            ∫ z, ‖rescaledScoreJacobian pData t z‖ ^ 2 ∂rescaledMarginal pData t := by rw [hexp]
      _ = -(Real.exp (-2 * t) / 2) *
            (-2 * Real.exp (2 * t) *
              ∫ z, ‖rescaledScoreJacobian pData t z‖ ^ 2 ∂rescaledMarginal pData t) := by ring
  rw [hlhs_eq]
  refine hint_le.trans_eq ?_
  rw [hstd1, hstd2, hjac_eq]
  ring

/-- Spatial Laplacian–Jacobian inequality bounding `∫ Δ q_t(z) ‖∇ s_r(t, z)‖_F^2 dz` in terms of
`laplacianConstant d` and the time derivative of the score second moment for `2 ≤ d`. -/
theorem integral_scalarLaplacian_rescaledDensity_mul_jacobian_sq_le {d : ℕ} (hd : 2 ≤ d)
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) :
    ∫ z, scalarLaplacian (rescaledDensity pData t) z * ‖rescaledScoreJacobian pData t z‖ ^ 2 ≤
      laplacianConstant d * (d : ℝ) ^ 2 / (rescaledVariance t) ^ 3 -
        Real.exp (-2 * t) * (d : ℝ) * Real.exp 1 /
          (2 * (1 + 1 / Real.log d) * rescaledVariance t) *
          deriv (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 2 ∂rescaledMarginal pData τ) t := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hlog_pos : 0 < Real.log d := Real.log_pos hd_gt1
  let v := rescaledVariance t
  have hv : 0 < v := rescaledVariance_pos ht
  let l : ℝ := 1 + Real.log d
  let m : ℝ := 1 + 1 / Real.log d
  have hl1 : 1 < l := by dsimp [l]; linarith
  have hm1 : 1 < m := by dsimp [m]; linarith [div_pos one_pos hlog_pos]
  have hlm : l.HolderConjugate m := by
    rw [Real.holderConjugate_iff]
    refine ⟨hl1, ?_⟩
    dsimp [l, m]
    have hlog_ne : Real.log d ≠ 0 := hlog_pos.ne'
    have h1l_ne : 1 + Real.log d ≠ 0 := by linarith
    field_simp
    ring
  let c : ℝ := (d : ℝ) / v ^ (1 / m)
  have hc : 0 < c := div_pos hd_pos (Real.rpow_pos_of_pos hv _)
  have hmaster := integral_scalarLaplacian_mul_jacobian_sq_le_young pData ht hlm hc
  have hmom := integral_norm_rpow_two_mul_add_four_add_mul_stdGaussian_le
    (d := d) (by omega) (l := l) (by linarith)
  have hterm1 : (c⁻¹ ^ l / l) * v ^ (-(l + 2)) * ((d : ℝ) + 2 * l + 4) ^ (l + 2) =
      laplacianConstant d * (d : ℝ) ^ 2 / v ^ 3 := by
    have hc_inv : c⁻¹ ^ l = v ^ (l / m) / (d : ℝ) ^ l := by
      dsimp [c]
      rw [inv_div, Real.div_rpow (Real.rpow_pos_of_pos hv _).le hd_pos.le,
        ← Real.rpow_mul hv.le, one_div_mul_eq_div]
    have hv_pow : v ^ (l / m) * v ^ (-(l + 2)) = (v ^ 3)⁻¹ := by
      rw [← Real.rpow_add hv]
      have hexp : l / m + -(l + 2) = -3 := by
        have hconj : 1 / l + 1 / m = 1 := by
          simpa [one_div] using hlm.inv_add_inv_eq_one
        have hlm_eq : l / m = l - 1 := by
          have hl_ne : l ≠ 0 := by linarith
          have hm_ne : m ≠ 0 := by linarith
          have h1 : l * (1 / l + 1 / m) = l * 1 := congrArg (l * ·) hconj
          field_simp at h1 ⊢
          linarith
        linarith
      rw [hexp, Real.rpow_neg hv.le, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    have hd_ratio : ((d : ℝ) + 2 * l + 4) ^ (l + 2) / (d : ℝ) ^ l =
        (1 + 2 * Real.log d / (d : ℝ) + 6 / (d : ℝ)) ^ (Real.log d + 3) * (d : ℝ) ^ 2 := by
      have hbase : ((d : ℝ) + 2 * l + 4) =
          (1 + 2 * Real.log d / (d : ℝ) + 6 / (d : ℝ)) * (d : ℝ) := by
        dsimp [l]; field_simp; ring
      have hexp : l + 2 = Real.log d + 3 := by dsimp [l]; ring
      rw [hbase, Real.mul_rpow (by positivity) hd_pos.le, mul_div_assoc,
        ← Real.rpow_sub hd_pos, show l + 2 - l = (2 : ℕ) by ring, Real.rpow_natCast, hexp]
    rw [hc_inv, laplacianConstant_def]
    calc
      (v ^ (l / m) / (d : ℝ) ^ l / l) * v ^ (-(l + 2)) * ((d : ℝ) + 2 * l + 4) ^ (l + 2)
        = (v ^ (l / m) * v ^ (-(l + 2))) * (((d : ℝ) + 2 * l + 4) ^ (l + 2) / (d : ℝ) ^ l) /
            l := by ring
      _ = (v ^ 3)⁻¹ *
            ((1 + 2 * Real.log d / (d : ℝ) + 6 / (d : ℝ)) ^ (Real.log d + 3) * (d : ℝ) ^ 2) /
            (1 + Real.log d) := by rw [hv_pow, hd_ratio]
      _ = (1 + 2 * Real.log d / (d : ℝ) + 6 / (d : ℝ)) ^ (Real.log d + 3) / (1 + Real.log d) *
            (d : ℝ) ^ 2 / v ^ 3 := by ring
  have hterm2 : c ^ m / (2 * m) = (d : ℝ) * Real.exp 1 / (2 * (1 + 1 / Real.log d) * v) := by
    have hcm : c ^ m = (d : ℝ) * Real.exp 1 / v := by
      dsimp [c]
      rw [Real.div_rpow hd_pos.le (Real.rpow_pos_of_pos hv _).le,
        ← Real.rpow_mul hv.le, one_div_mul_cancel (by linarith : m ≠ 0), Real.rpow_one]
      have hdm : (d : ℝ) ^ m = (d : ℝ) * Real.exp 1 := by
        dsimp [m]
        rw [Real.rpow_add hd_pos, Real.rpow_one, Real.rpow_def_of_pos hd_pos,
          mul_one_div_cancel hlog_pos.ne']
      rw [hdm]
    rw [hcm]
    dsimp [m]
    have hv_ne : v ≠ 0 := hv.ne'
    have hlog_ne : Real.log d ≠ 0 := hlog_pos.ne'
    have hm_ne : 1 + 1 / Real.log d ≠ 0 := by linarith
    field_simp
  have hpref_nn : 0 ≤ (c⁻¹ ^ l / l) * v ^ (-(l + 2)) := by positivity
  calc
    ∫ z, scalarLaplacian (rescaledDensity pData t) z * ‖rescaledScoreJacobian pData t z‖ ^ 2
      ≤ (c⁻¹ ^ l / l) * v ^ (-(l + 2)) * ((d : ℝ) + 2 * l + 4) ^ (l + 2) -
          Real.exp (-2 * t) * (c ^ m / (2 * m)) *
            deriv (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 2 ∂rescaledMarginal pData τ) t :=
        hmaster.trans (sub_le_sub_right (mul_le_mul_of_nonneg_left hmom hpref_nn) _)
    _ = laplacianConstant d * (d : ℝ) ^ 2 / v ^ 3 -
          Real.exp (-2 * t) * (d : ℝ) * Real.exp 1 /
            (2 * (1 + 1 / Real.log d) * v) *
            deriv (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 2 ∂rescaledMarginal pData τ) t := by
        rw [hterm1, hterm2]; ring

/-- One-dimensional companion to the spatial Laplacian–Jacobian inequality (`d = 1`), using
Young exponents `l = m = 2` and `c = √(2 e / (e^{2t} - 1))`. -/
theorem integral_scalarLaplacian_rescaledDensity_mul_jacobian_sq_le_one
    (pData : Measure (EuclideanSpace ℝ (Fin 1))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) :
    ∫ z, scalarLaplacian (rescaledDensity pData t) z * ‖rescaledScoreJacobian pData t z‖ ^ 2 ≤
      laplacianConstant 1 / (rescaledVariance t) ^ 3 -
        Real.exp (-2 * t) * Real.exp 1 / (2 * rescaledVariance t) *
          deriv (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 2 ∂rescaledMarginal pData τ) t := by
  let v := rescaledVariance t
  have hv : 0 < v := rescaledVariance_pos ht
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  let c : ℝ := Real.sqrt (2 * Real.exp 1 / v)
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have h22 : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]; norm_num
  have hmaster := integral_scalarLaplacian_mul_jacobian_sq_le_young pData ht h22 hc
  have hmom4 : ∫ η : EuclideanSpace ℝ (Fin 1),
      ‖η‖ ^ (2 * (2 : ℝ)) ∂stdGaussian (EuclideanSpace ℝ (Fin 1)) = 3 := by
    have h4 := integral_norm_pow_four_stdGaussian 1
    have heq : (∫ η : EuclideanSpace ℝ (Fin 1),
        ‖η‖ ^ (2 * (2 : ℝ)) ∂stdGaussian (EuclideanSpace ℝ (Fin 1))) =
        ∫ η : EuclideanSpace ℝ (Fin 1),
          ‖η‖ ^ 4 ∂stdGaussian (EuclideanSpace ℝ (Fin 1)) :=
      integral_congr_ae (Filter.Eventually.of_forall fun η ↦ by
        dsimp only
        rw [show (2 : ℝ) * 2 = (4 : ℕ) by norm_num, Real.rpow_natCast])
    rw [heq, h4]; norm_num
  have hmom8 : ∫ η : EuclideanSpace ℝ (Fin 1),
      ‖η‖ ^ (2 * (2 : ℝ) + 4) ∂stdGaussian (EuclideanSpace ℝ (Fin 1)) = 105 := by
    rw [integral_norm_rpow_two_mul_add_four_stdGaussian_eq (d := 1) le_rfl (by norm_num), hmom4]
    norm_num
  have hcsq : c ^ (2 : ℝ) = 2 * Real.exp 1 / v := by
    rw [Real.rpow_two]; exact Real.sq_sqrt (by positivity)
  have hc_inv_sq : c⁻¹ ^ (2 : ℝ) = v / (2 * Real.exp 1) := by
    rw [Real.inv_rpow hc.le, hcsq, inv_div]
  have hterm1 : (c⁻¹ ^ (2 : ℝ) / 2) * v ^ (-((2 : ℝ) + 2)) * (105 + (1 : ℕ) * 3) ≤
      laplacianConstant 1 / v ^ 3 := by
    have hlap1 : laplacianConstant 1 = 343 := by
      rw [laplacianConstant_def]
      norm_num [Real.log_one]
    have hv4 : v ^ (-((2 : ℝ) + 2)) = (v ^ 4)⁻¹ := by
      rw [show -((2 : ℝ) + 2) = -(4 : ℕ) by norm_num, Real.rpow_neg hv.le, Real.rpow_natCast]
    rw [hc_inv_sq, hv4, hlap1]
    have hrew : v / (2 * Real.exp 1) / 2 * (v ^ 4)⁻¹ * (105 + (1 : ℕ) * 3) =
        (27 / Real.exp 1) / v ^ 3 := by
      have hv_ne : v ≠ 0 := hv.ne'
      have he_ne : Real.exp 1 ≠ 0 := he_pos.ne'
      field_simp; ring
    rw [hrew]
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg hv.le 3)
    have h1le : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have hdiv : 27 / Real.exp 1 ≤ 27 := div_le_self (by norm_num) h1le
    linarith
  have hterm2 : c ^ (2 : ℝ) / (2 * 2) = Real.exp 1 / (2 * v) := by
    rw [hcsq]; ring
  rw [hmom8, hmom4, hterm2] at hmaster
  refine hmaster.trans ?_
  have hrhs : Real.exp (-2 * t) * (Real.exp 1 / (2 * v)) *
        deriv (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 2 ∂rescaledMarginal pData τ) t =
      Real.exp (-2 * t) * Real.exp 1 / (2 * v) *
        deriv (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 2 ∂rescaledMarginal pData τ) t := by
    ring
  linarith

/-- Unified spatial Laplacian–Jacobian inequality holding for every positive dimension `1 ≤ d`. -/
theorem integral_scalarLaplacian_rescaledDensity_mul_jacobian_sq_le_unified {d : ℕ} (hd : 1 ≤ d)
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) :
    ∫ z, scalarLaplacian (rescaledDensity pData t) z * ‖rescaledScoreJacobian pData t z‖ ^ 2 ≤
      laplacianConstant d * (d : ℝ) ^ 2 / (rescaledVariance t) ^ 3 -
        Real.exp (-2 * t) * (d : ℝ) * Real.exp 1 / (2 * rescaledVariance t) *
          deriv (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 2 ∂rescaledMarginal pData τ) t := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · simpa using integral_scalarLaplacian_rescaledDensity_mul_jacobian_sq_le_one pData ht
  · have h2 : 2 ≤ d := by omega
    have hmain := integral_scalarLaplacian_rescaledDensity_mul_jacobian_sq_le h2 pData ht
    have hv : 0 < rescaledVariance t := rescaledVariance_pos ht
    have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast hd2
    have hlog_pos : 0 < Real.log d := Real.log_pos hd_gt1
    have h1_le : (1 : ℝ) ≤ 1 + 1 / Real.log d := by linarith [div_pos one_pos hlog_pos]
    have hderiv_nonpos :
        deriv (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 2 ∂rescaledMarginal pData τ) t ≤ 0 := by
      rw [(hasDerivAt_integral_norm_rescaledScore_sq pData ht).deriv]
      have hint_nn : 0 ≤ ∫ z, ‖rescaledScoreJacobian pData t z‖ ^ 2 ∂rescaledMarginal pData t :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hexp_pos : 0 < Real.exp (2 * t) := Real.exp_pos _
      nlinarith
    have hcoeff_le :
        Real.exp (-2 * t) * (d : ℝ) * Real.exp 1 /
          (2 * (1 + 1 / Real.log d) * rescaledVariance t) ≤
        Real.exp (-2 * t) * (d : ℝ) * Real.exp 1 / (2 * rescaledVariance t) := by
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      nlinarith
    have hneg_le :
        -(Real.exp (-2 * t) * (d : ℝ) * Real.exp 1 /
            (2 * (1 + 1 / Real.log d) * rescaledVariance t) *
            deriv (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 2 ∂rescaledMarginal pData τ) t) ≤
        -(Real.exp (-2 * t) * (d : ℝ) * Real.exp 1 / (2 * rescaledVariance t) *
            deriv (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 2 ∂rescaledMarginal pData τ) t) := by
      have hmul := mul_le_mul_of_nonneg_right hcoeff_le (neg_nonneg.mpr hderiv_nonpos)
      linarith
    linarith

end Papers.arxiv_2508_16306

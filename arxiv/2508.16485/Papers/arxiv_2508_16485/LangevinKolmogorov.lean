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


public import Papers.arxiv_2508_16485.GibbsMeasure
public import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.KolmogorovGenerator
import PaperLib.Analysis.Convolution.HolderMollifier
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Smooth Potential Mollification and Kolmogorov Backward IBP against the Gibbs Weight

This module constructs smooth radial mollifications `mollifyPotential δ f` preserving `(A.1)` and
`(A.2)` with uniform quadratic lower bounds and bounded second gradient derivatives, establishes
weak convergence of the mollified Gibbs measures, and proves the compact-support integration by
parts identity `∫ (L_{f} g) exp(-H) = 0` for the ULD Kolmogorov operator, all under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2508.16485».mollifyPotential`: radial bump mollification of a scalar potential.
* `Papers.«arxiv-2508.16485».hasPotentialA1_mollifyPotential`,
  `Papers.«arxiv-2508.16485».hasPotentialA2_mollifyPotential`,
  `Papers.«arxiv-2508.16485».norm_gradient_mollifyPotential_sub_le`,
  `Papers.«arxiv-2508.16485».contDiff_and_bound_iteratedFDeriv_two_uldDrift`: uniform regularity
  and approximation bounds for mollified potentials.
* `Papers.«arxiv-2508.16485».tendsto_integral_gibbsMeasure_mollifyPotential`: convergence of
  expectations against `gibbsMeasure (mollifyPotential δ f) u`.
* `Papers.«arxiv-2508.16485».gibbsWeight`, `integrable_pow_mul_gibbsWeight`,
  `integral_kolmogorovOperator_mul_gibbsWeight_eq_zero_of_hasCompactSupport`: compact-support IBP
  for the ULD Kolmogorov backward operator against the unnormalized Gibbs weight.

## Source correspondence

* Smooth approximation and stationary Fokker–Planck / Kolmogorov backward invariance step for
  `eq:ULD` in Section 1 and Section 2.3 of `arXiv:2508.16485v1`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_16485

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace MatrixOrder

private lemma integrable_pow_mul_exp_neg_of_quadratic_lower {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : Continuous f) {c C₀ : ℝ} (hc : 0 < c)
    (hbd : ∀ x : EuclideanSpace ℝ (Fin d), c * ‖x‖ ^ 2 - C₀ ≤ f x) (k : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ k * Real.exp (-f x)) volume := by
  have hmeas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ k * Real.exp (-f x)) volume :=
    ((continuous_norm.pow k).mul
      (Real.continuous_exp.comp hf_cont.neg)).measurable.aestronglyMeasurable
  have hbase : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(1 * ‖x‖))) volume :=
    TauCeti.integrable_exp_neg_mul_norm volume one_pos
  let K : ℝ := (k.factorial : ℝ) * Real.exp (C₀ + 1 / c)
  refine (hbase.const_mul K).mono' hmeas (.of_forall fun x ↦ ?_)
  have hnn : 0 ≤ ‖x‖ ^ k * Real.exp (-f x) :=
    mul_nonneg (pow_nonneg (norm_nonneg x) k) (Real.exp_pos _).le
  rw [Real.norm_of_nonneg hnn]
  have hpow : ‖x‖ ^ k ≤ (k.factorial : ℝ) * Real.exp ‖x‖ := by
    have h1 := Real.pow_div_factorial_le_exp ‖x‖ (norm_nonneg x) k
    have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
    rwa [div_le_iff₀ hfac, mul_comm] at h1
  have hquad : -(c * ‖x‖ ^ 2) ≤ -(2 * ‖x‖) + 1 / c := by
    have hsq : 0 ≤ c * (‖x‖ - 1 / c) ^ 2 := mul_nonneg hc.le (sq_nonneg _)
    have hid : c * (‖x‖ - 1 / c) ^ 2 = c * ‖x‖ ^ 2 - 2 * ‖x‖ + 1 / c := by
      field_simp [hc.ne']
      ring
    linarith
  have hexp : Real.exp (-f x) ≤ Real.exp (C₀ + 1 / c) * Real.exp (-(2 * ‖x‖)) := by
    have h1 : -f x ≤ (C₀ + 1 / c) + -(2 * ‖x‖) := by linarith [hbd x, hquad]
    calc Real.exp (-f x) ≤ Real.exp ((C₀ + 1 / c) + -(2 * ‖x‖)) := Real.exp_le_exp.mpr h1
      _ = Real.exp (C₀ + 1 / c) * Real.exp (-(2 * ‖x‖)) := Real.exp_add _ _
  calc ‖x‖ ^ k * Real.exp (-f x)
      ≤ ((k.factorial : ℝ) * Real.exp ‖x‖) *
          (Real.exp (C₀ + 1 / c) * Real.exp (-(2 * ‖x‖))) :=
        mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)
    _ = K * (Real.exp ‖x‖ * Real.exp (-(2 * ‖x‖))) := by dsimp only [K]; ring
    _ = K * Real.exp (-(1 * ‖x‖)) := by
        rw [← Real.exp_add]
        congr 2
        ring


/-! ### Smooth Potential Mollification and Approximation of the Gibbs Measure -/

section SmoothMollification

private lemma norm_iteratedFDeriv_two_le_fderiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → F) (x : E) :
    ‖iteratedFDeriv ℝ 2 g x‖ ≤ ‖fderiv ℝ (fderiv ℝ g) x‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m ↦ ?_
  rw [iteratedFDeriv_two_apply, Fin.prod_univ_two]
  exact ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))).trans_eq
    (mul_assoc _ _ _)

/-- Radial smooth mollification of a scalar potential `f` at scale `δ`. -/
def mollifyPotential {d : ℕ} (δ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  MeasureTheory.radialMollification MeasureTheory.normalizedRadialBump δ f x

private lemma mollifyPotential_eq_integral {d : ℕ} (δ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    mollifyPotential δ f x = ∫ y : EuclideanSpace ℝ (Fin d),
      MeasureTheory.rescaledMollifier MeasureTheory.normalizedRadialBump δ y * f (x - y) := by
  simp only [mollifyPotential, MeasureTheory.radialMollification_apply]
  congr 1; ext y; exact mul_comm _ _

theorem contDiff_mollifyPotential {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ (⊤ : ℕ∞) (mollifyPotential δ f) :=
  MeasureTheory.contDiff_radialMollification hδ
    (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm)
    MeasureTheory.contDiff_normalizedRadialBump hf_cont.locallyIntegrable

private lemma integral_rescaled_bump {d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ∫ y : EuclideanSpace ℝ (Fin d),
      MeasureTheory.rescaledMollifier MeasureTheory.normalizedRadialBump δ y = 1 := by
  rw [MeasureTheory.integral_rescaledMollifier hδ, MeasureTheory.integral_normalizedRadialBump]

private lemma integrable_rescaled_bump {d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    Integrable (MeasureTheory.rescaledMollifier (MeasureTheory.normalizedRadialBump :
      EuclideanSpace ℝ (Fin d) → ℝ) δ) volume :=
  MeasureTheory.integrable_rescaledMollifier hδ MeasureTheory.integrable_normalizedRadialBump

private lemma rescaled_bump_nonneg {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ MeasureTheory.rescaledMollifier MeasureTheory.normalizedRadialBump δ y :=
  MeasureTheory.rescaledMollifier_nonneg hδ.le MeasureTheory.normalizedRadialBump_nonneg y

private lemma rescaled_bump_eq_zero {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {y : EuclideanSpace ℝ (Fin d)} (hy : δ ≤ ‖y‖) :
    MeasureTheory.rescaledMollifier MeasureTheory.normalizedRadialBump δ y = 0 :=
  MeasureTheory.rescaledMollifier_eq_zero_of_le_norm hδ
    (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm) hy

private lemma continuous_gradient_of_a2 {d : ℕ} {M₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha2 : HasPotentialA2 M₁ f) :
    Continuous (gradient f) :=
  (LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal M₁ ha2.nonneg]
    exact ha2.lipschitz x y).continuous

private lemma norm_gradient_le_linear_of_a2 {d : ℕ} {M₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha2 : HasPotentialA2 M₁ f)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient f x‖ ≤ ‖gradient f 0‖ + M₁ * ‖x‖ := by
  have h1 := ha2.lipschitz x 0
  have h2 := norm_sub_norm_le (gradient f x) (gradient f 0)
  simp only [sub_zero] at h1; linarith

private lemma integrable_rescaled_mul_potential {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) {δ : ℝ} (hδ : 0 < δ) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      MeasureTheory.rescaledMollifier MeasureTheory.normalizedRadialBump δ y * f (x - y))
      volume := by
  simpa only [mul_comm] using
    MeasureTheory.integrable_mul_rescaledMollifier_of_locallyIntegrable hδ
      (MeasureTheory.contDiff_normalizedRadialBump (n := ⊤)).continuous
      (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm)
      hf_cont.locallyIntegrable x

private lemma integrable_rescaled_smul_gradient {d : ℕ} {M₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha2 : HasPotentialA2 M₁ f)
    {δ : ℝ} (hδ : 0 < δ) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      MeasureTheory.rescaledMollifier MeasureTheory.normalizedRadialBump δ y •
        gradient f (x - y)) volume := by
  have hρ_cont : Continuous (MeasureTheory.rescaledMollifier (MeasureTheory.normalizedRadialBump :
      EuclideanSpace ℝ (Fin d) → ℝ) δ) :=
    (MeasureTheory.contDiff_rescaledMollifier δ
      (MeasureTheory.contDiff_normalizedRadialBump (n := ⊤))).continuous
  let C₀ : ℝ := ‖gradient f 0‖ + M₁ * (‖x‖ + δ)
  have hC₀_nn : 0 ≤ C₀ := add_nonneg (norm_nonneg _) (mul_nonneg ha2.nonneg (by positivity))
  refine ((integrable_rescaled_bump hδ).const_mul C₀).mono'
    ((hρ_cont.smul ((continuous_gradient_of_a2 ha2).comp
      (continuous_const.sub continuous_id))).measurable.aestronglyMeasurable)
    (.of_forall fun y ↦ ?_)
  by_cases hy : δ ≤ ‖y‖
  · rw [rescaled_bump_eq_zero hδ hy, zero_smul, norm_zero]
    exact mul_nonneg hC₀_nn le_rfl
  · push Not at hy
    have hM₁ := ha2.nonneg
    have hxy : ‖x - y‖ ≤ ‖x‖ + δ := by linarith [norm_sub_le x y]
    have hle : ‖gradient f (x - y)‖ ≤ C₀ :=
      (norm_gradient_le_linear_of_a2 ha2 _).trans (by dsimp only [C₀]; gcongr)
    rw [norm_smul, Real.norm_of_nonneg (rescaled_bump_nonneg hδ y), mul_comm]
    exact mul_le_mul_of_nonneg_right hle (rescaled_bump_nonneg hδ y)

private lemma gradient_mollifyPotential_eq {d : ℕ} {M₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_diff : Differentiable ℝ f)
    (ha2 : HasPotentialA2 M₁ f) {δ : ℝ} (hδ : 0 < δ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    gradient (mollifyPotential δ f) x₀ = ∫ y : EuclideanSpace ℝ (Fin d),
      MeasureTheory.rescaledMollifier MeasureTheory.normalizedRadialBump δ y •
        gradient f (x₀ - y) := by
  let ρ : EuclideanSpace ℝ (Fin d) → ℝ :=
    MeasureTheory.rescaledMollifier MeasureTheory.normalizedRadialBump δ
  have hρ_cont : Continuous ρ :=
    (MeasureTheory.contDiff_rescaledMollifier δ
      (MeasureTheory.contDiff_normalizedRadialBump (n := ⊤))).continuous
  have hfderiv_eq : ∀ z, fderiv ℝ f z =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) (gradient f z) := fun z ↦
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).apply_symm_apply _).symm
  have hfderiv_cont : Continuous (fderiv ℝ f) := by
    rw [funext hfderiv_eq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).continuous.comp
      (continuous_gradient_of_a2 ha2)
  let C : ℝ := ‖gradient f 0‖ + M₁ * (‖x₀‖ + 1 + δ)
  have hC_nn : 0 ≤ C := add_nonneg (norm_nonneg _) (mul_nonneg ha2.nonneg (by positivity))
  have hF_diff := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x y ↦ ρ y * f (x - y)) (F' := fun x y ↦ ρ y • fderiv ℝ f (x - y))
    (Metric.ball_mem_nhds x₀ one_pos)
    (.of_forall fun x ↦ (hρ_cont.mul (hf_diff.continuous.comp
      (continuous_const.sub continuous_id))).measurable.aestronglyMeasurable)
    (integrable_rescaled_mul_potential hf_diff.continuous hδ x₀)
    ((hρ_cont.smul (hfderiv_cont.comp
      (continuous_const.sub continuous_id))).measurable.aestronglyMeasurable)
    (.of_forall fun y x hx ↦ by
      by_cases hy : δ ≤ ‖y‖
      · rw [show ρ y = 0 from rescaled_bump_eq_zero hδ hy, zero_smul, norm_zero]
        exact mul_nonneg hC_nn (rescaled_bump_nonneg hδ y)
      · push Not at hy
        have hmem : ‖x - x₀‖ < 1 := by simpa [dist_eq_norm] using hx
        have hxy : ‖x - y‖ ≤ ‖x₀‖ + 1 + δ := by
          linarith [norm_sub_le x y, norm_add_le (x - x₀) x₀,
            show ‖(x - x₀) + x₀‖ = ‖x‖ by simp, hmem, hy]
        have hM₁ := ha2.nonneg
        have hC_step : ‖fderiv ℝ f (x - y)‖ ≤ C := by
          rw [hfderiv_eq, LinearIsometryEquiv.norm_map]
          exact (norm_gradient_le_linear_of_a2 ha2 _).trans (by dsimp only [C]; gcongr)
        rw [norm_smul, Real.norm_of_nonneg (rescaled_bump_nonneg hδ y), mul_comm]
        exact mul_le_mul_of_nonneg_right hC_step (rescaled_bump_nonneg hδ y))
    ((integrable_rescaled_bump hδ).const_mul C)
    (.of_forall fun y x _ ↦ ((hf_diff (x - y)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const y)).const_mul (ρ y))
  rw [show mollifyPotential δ f = fun x ↦ ∫ y, ρ y * f (x - y) from
    funext (mollifyPotential_eq_integral δ f)]
  let L := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).toContinuousLinearMap
  have hF'_eq : ∫ y, ρ y • fderiv ℝ f (x₀ - y) = L (∫ y, ρ y • gradient f (x₀ - y)) := by
    rw [← L.integral_comp_comm (integrable_rescaled_smul_gradient ha2 hδ x₀)]
    congr 1; funext y; dsimp only [L]; rw [hfderiv_eq, map_smul]; rfl
  rw [hF'_eq] at hF_diff
  exact (hasGradientAt_iff_hasFDerivAt.mpr hF_diff).gradient

theorem hasPotentialA2_mollifyPotential {d : ℕ} {M₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_diff : Differentiable ℝ f)
    (ha2 : HasPotentialA2 M₁ f) {δ : ℝ} (hδ : 0 < δ) :
    HasPotentialA2 M₁ (mollifyPotential δ f) := by
  let ρ : EuclideanSpace ℝ (Fin d) → ℝ :=
    MeasureTheory.rescaledMollifier MeasureTheory.normalizedRadialBump δ
  rw [hasPotentialA2_def]
  refine ⟨(contDiff_mollifyPotential hf_diff.continuous hδ).differentiable (by simp),
    ha2.nonneg, fun x y ↦ ?_⟩
  rw [gradient_mollifyPotential_eq hf_diff ha2 hδ x, gradient_mollifyPotential_eq hf_diff ha2 hδ y,
    ← integral_sub (integrable_rescaled_smul_gradient ha2 hδ x)
      (integrable_rescaled_smul_gradient ha2 hδ y),
    show (fun z ↦ ρ z • gradient f (x - z) - ρ z • gradient f (y - z)) =
      fun z ↦ ρ z • (gradient f (x - z) - gradient f (y - z)) from
        funext fun z ↦ (smul_sub ..).symm]
  calc ‖∫ z, ρ z • (gradient f (x - z) - gradient f (y - z))‖
      ≤ ∫ z, ‖ρ z • (gradient f (x - z) - gradient f (y - z))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, ρ z * (M₁ * ‖x - y‖) := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
          ((integrable_rescaled_bump hδ).mul_const _) (.of_forall fun z ↦ ?_)
        dsimp only
        rw [norm_smul, Real.norm_of_nonneg (rescaled_bump_nonneg hδ z)]
        refine mul_le_mul_of_nonneg_left ?_ (rescaled_bump_nonneg hδ z)
        simpa [sub_sub_sub_cancel_right] using ha2.lipschitz (x - z) (y - z)
    _ = M₁ * ‖x - y‖ := by rw [integral_mul_const, integral_rescaled_bump hδ, one_mul]

theorem norm_gradient_mollifyPotential_sub_le {d : ℕ} {M₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_diff : Differentiable ℝ f)
    (ha2 : HasPotentialA2 M₁ f) {δ : ℝ} (hδ : 0 < δ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (mollifyPotential δ f) x - gradient f x‖ ≤ M₁ * δ := by
  let ρ : EuclideanSpace ℝ (Fin d) → ℝ :=
    MeasureTheory.rescaledMollifier MeasureTheory.normalizedRadialBump δ
  have hconst : gradient f x = ∫ y, ρ y • gradient f x := by
    rw [integral_smul_const, integral_rescaled_bump hδ, one_smul]
  rw [gradient_mollifyPotential_eq hf_diff ha2 hδ x, hconst,
    ← integral_sub (integrable_rescaled_smul_gradient ha2 hδ x)
      ((integrable_rescaled_bump hδ).smul_const _),
    show (fun y ↦ ρ y • gradient f (x - y) - ρ y • gradient f x) =
      fun y ↦ ρ y • (gradient f (x - y) - gradient f x) from funext fun y ↦ (smul_sub ..).symm]
  calc ‖∫ y, ρ y • (gradient f (x - y) - gradient f x)‖
      ≤ ∫ y, ‖ρ y • (gradient f (x - y) - gradient f x)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, ρ y * (M₁ * δ) := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
          ((integrable_rescaled_bump hδ).mul_const _) (.of_forall fun y ↦ ?_)
        dsimp only
        by_cases hy : δ ≤ ‖y‖
        · rw [show ρ y = 0 from rescaled_bump_eq_zero hδ hy, zero_smul, norm_zero, zero_mul]
        · push Not at hy
          rw [norm_smul, Real.norm_of_nonneg (rescaled_bump_nonneg hδ y)]
          refine mul_le_mul_of_nonneg_left ?_ (rescaled_bump_nonneg hδ y)
          have h1 := ha2.lipschitz (x - y) x
          rw [show (x - y) - x = -y by abel, norm_neg] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left hy.le ha2.nonneg)
    _ = M₁ * δ := by rw [integral_mul_const, integral_rescaled_bump hδ, one_mul]

theorem hasPotentialA1_mollifyPotential {d : ℕ} {m M₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha1 : HasPotentialA1 m f)
    (ha2 : HasPotentialA2 M₁ f) {δ : ℝ} (hδ : 0 < δ) :
    HasPotentialA1 m (mollifyPotential δ f) := by
  let ρ : EuclideanSpace ℝ (Fin d) → ℝ :=
    MeasureTheory.rescaledMollifier MeasureTheory.normalizedRadialBump δ
  have hρ_int := integrable_rescaled_bump (d := d) hδ
  have htan := (hasPotentialA1_iff_tangent.mp ha1).2.2
  rw [hasPotentialA1_iff_tangent]
  refine ⟨ha1.pos, (contDiff_mollifyPotential ha1.differentiable.continuous hδ).differentiable
    (by simp), fun x y ↦ ?_⟩
  have hint_f := integrable_rescaled_mul_potential ha1.differentiable.continuous hδ
  have hint_g := integrable_rescaled_smul_gradient ha2 hδ x
  let L := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (y - x)).toContinuousLinearMap
  have hL_eq : ∀ z, ρ z * ⟪gradient f (x - z), y - x⟫ = L (ρ z • gradient f (x - z)) := fun z ↦ by
    change _ = (InnerProductSpace.toDual ℝ _ (y - x)) (ρ z • gradient f (x - z))
    rw [InnerProductSpace.toDual_apply_apply, real_inner_smul_right, real_inner_comm]
  have hint_in : Integrable (fun z ↦ ρ z * ⟪gradient f (x - z), y - x⟫) volume :=
    (funext hL_eq) ▸ L.integrable_comp hint_g
  have hinner_eq : ⟪gradient (mollifyPotential δ f) x, y - x⟫ =
      ∫ z, ρ z * ⟪gradient f (x - z), y - x⟫ := by
    rw [gradient_mollifyPotential_eq ha1.differentiable ha2 hδ x, real_inner_comm]
    change L (∫ z, ρ z • gradient f (x - z)) = _
    rw [← L.integral_comp_comm hint_g]
    exact integral_congr_ae (.of_forall fun z ↦ (hL_eq z).symm)
  have hint_sum : Integrable
      (fun z ↦ ρ z * (f (x - z) + ⟪gradient f (x - z), y - x⟫ + (m / 2) * ‖x - y‖ ^ 2)) volume :=
    Integrable.congr (((hint_f x).add hint_in).add (hρ_int.mul_const ((m / 2) * ‖x - y‖ ^ 2)))
      (.of_forall fun z ↦ by dsimp only [Pi.add_apply]; ring)
  have hRHS_eq : mollifyPotential δ f x + ⟪gradient (mollifyPotential δ f) x, y - x⟫ +
      (m / 2) * ‖x - y‖ ^ 2 =
      ∫ z, ρ z * (f (x - z) + ⟪gradient f (x - z), y - x⟫ + (m / 2) * ‖x - y‖ ^ 2) := by
    rw [show (fun z ↦ ρ z * (f (x - z) + ⟪gradient f (x - z), y - x⟫ + (m / 2) * ‖x - y‖ ^ 2)) =
        fun z ↦ (ρ z * f (x - z) + ρ z * ⟪gradient f (x - z), y - x⟫) +
          ρ z * ((m / 2) * ‖x - y‖ ^ 2) from funext fun z ↦ by ring,
      integral_add (f := fun z ↦ ρ z * f (x - z) + ρ z * ⟪gradient f (x - z), y - x⟫)
        (g := fun z ↦ ρ z * ((m / 2) * ‖x - y‖ ^ 2)) ((hint_f x).add hint_in)
        (hρ_int.mul_const _),
      integral_add (f := fun z ↦ ρ z * f (x - z))
        (g := fun z ↦ ρ z * ⟪gradient f (x - z), y - x⟫) (hint_f x) hint_in,
      ← mollifyPotential_eq_integral, ← hinner_eq, integral_mul_const,
      integral_rescaled_bump hδ, one_mul]
  rw [hRHS_eq, mollifyPotential_eq_integral δ f y]
  refine integral_mono hint_sum (hint_f y) fun z ↦
    mul_le_mul_of_nonneg_left ?_ (rescaled_bump_nonneg hδ z)
  simpa [sub_sub_sub_cancel_right] using htan (x - z) (y - z)

theorem exists_bound_iteratedFDeriv_two_gradient_mollifyPotential {d : ℕ} {M₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_diff : Differentiable ℝ f)
    (ha2 : HasPotentialA2 M₁ f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x : EuclideanSpace ℝ (Fin d),
      ‖iteratedFDeriv ℝ 2 (gradient (mollifyPotential δ f)) x‖ ≤ L := by
  let E := EuclideanSpace ℝ (Fin d)
  let ρ : E → ℝ := MeasureTheory.rescaledMollifier MeasureTheory.normalizedRadialBump δ
  have hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ :=
    MeasureTheory.contDiff_rescaledMollifier δ MeasureTheory.contDiff_normalizedRadialBump
  have hρ_supp : HasCompactSupport ρ := MeasureTheory.hasCompactSupport_rescaledMollifier hδ
    (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm)
  have hgrad_loc : LocallyIntegrable (gradient f) volume :=
    (continuous_gradient_of_a2 ha2).locallyIntegrable
  let L₀ : ℝ →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℝ
  let L₁ := ContinuousLinearMap.precompL E L₀
  let L₂ := ContinuousLinearMap.precompL E L₁
  have hgrad_conv : gradient (mollifyPotential δ f) = MeasureTheory.convolution ρ (gradient f) L₀
      volume := funext fun x ↦ by
    rw [gradient_mollifyPotential_eq hf_diff ha2 hδ x, MeasureTheory.convolution_def]; rfl
  have hfderiv1 : fderiv ℝ (gradient (mollifyPotential δ f)) =
      MeasureTheory.convolution (fderiv ℝ ρ) (gradient f) L₁ volume := funext fun x ↦ by
    rw [hgrad_conv]
    exact (hρ_supp.hasFDerivAt_convolution_left L₀
      (hρ_cd.of_le (WithTop.coe_le_coe.mpr le_top)) hgrad_loc x).fderiv
  have hρ2_cd : ContDiff ℝ 1 (fderiv ℝ ρ) := hρ_cd.fderiv_right (by norm_num)
  have hρ2_cd2 : ContDiff ℝ 2 (fderiv ℝ ρ) := hρ_cd.fderiv_right (by norm_num)
  have hfderiv2 : ∀ x, fderiv ℝ (fderiv ℝ (gradient (mollifyPotential δ f))) x =
      MeasureTheory.convolution (fderiv ℝ (fderiv ℝ ρ)) (gradient f) L₂ volume x := fun x ↦ by
    rw [hfderiv1]
    exact ((hρ_supp.fderiv ℝ).hasFDerivAt_convolution_left L₁ hρ2_cd hgrad_loc x).fderiv
  have hρ2_supp : HasCompactSupport (fderiv ℝ ρ) := hρ_supp.fderiv ℝ
  have hρ2_int : Integrable (fderiv ℝ (fderiv ℝ ρ)) volume :=
    (hρ2_cd2.fderiv_right (m := (1 : WithTop ℕ∞)) (by norm_num)).continuous
      |>.integrable_of_hasCompactSupport (hρ2_supp.fderiv ℝ)
  have hρ2_zero : ∀ y : E, δ < ‖y‖ → fderiv ℝ (fderiv ℝ ρ) y = 0 := fun y hy ↦ by
    have hopen : IsOpen {z : E | δ < ‖z‖} := isOpen_lt continuous_const continuous_norm
    have hev2 : fderiv ℝ ρ =ᶠ[𝓝 y] 0 := Filter.eventuallyEq_of_mem (hopen.mem_nhds hy) fun z hz ↦ by
      have hz0 : ρ =ᶠ[𝓝 z] 0 := Filter.eventuallyEq_of_mem (hopen.mem_nhds hz) fun w hw ↦
        rescaled_bump_eq_zero hδ (le_of_lt hw)
      simpa using hz0.fderiv_eq
    simpa using hev2.fderiv_eq
  refine ⟨‖L₂‖ * (M₁ * δ) * ∫ y, ‖fderiv ℝ (fderiv ℝ ρ) y‖, by positivity [ha2.nonneg, hδ.le],
    fun x ↦ (norm_iteratedFDeriv_two_le_fderiv _ x).trans ?_⟩
  rw [hfderiv2 x, MeasureTheory.convolution_def]
  have hint₁ : Integrable (fun y ↦ L₂ (fderiv ℝ (fderiv ℝ ρ) y) (gradient f (x - y))) volume :=
    ((L₂.continuous.comp (hρ2_cd.continuous_fderiv one_ne_zero)).clm_apply
      ((continuous_gradient_of_a2 ha2).comp (continuous_const.sub continuous_id)))
      |>.integrable_of_hasCompactSupport ((hρ2_supp.fderiv ℝ).mono fun y hy h0 ↦ hy (by simp [h0]))
  have hint₂ : Integrable (fun y ↦ L₂ (fderiv ℝ (fderiv ℝ ρ) y) (gradient f x)) volume :=
    (L₂.flip (gradient f x)).integrable_comp hρ2_int
  have hzero_int : ∫ y, L₂ (fderiv ℝ (fderiv ℝ ρ) y) (gradient f x) = 0 := by
    change ∫ y, (L₂.flip (gradient f x)) (fderiv ℝ (fderiv ℝ ρ) y) = 0
    rw [(L₂.flip (gradient f x)).integral_comp_comm hρ2_int,
      TauCeti.integral_fderiv_eq_zero_of_hasCompactSupport hρ2_cd hρ2_supp, map_zero]
  rw [← sub_zero (∫ y, L₂ (fderiv ℝ (fderiv ℝ ρ) y) (gradient f (x - y))), ← hzero_int,
    ← integral_sub hint₁ hint₂,
    show (fun y ↦ L₂ (fderiv ℝ (fderiv ℝ ρ) y) (gradient f (x - y)) -
        L₂ (fderiv ℝ (fderiv ℝ ρ) y) (gradient f x)) =
      fun y ↦ L₂ (fderiv ℝ (fderiv ℝ ρ) y) (gradient f (x - y) - gradient f x) from
      funext fun y ↦ (map_sub ..).symm]
  calc ‖∫ y, L₂ (fderiv ℝ (fderiv ℝ ρ) y) (gradient f (x - y) - gradient f x)‖
      ≤ ∫ y, ‖L₂ (fderiv ℝ (fderiv ℝ ρ) y) (gradient f (x - y) - gradient f x)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y, (‖L₂‖ * (M₁ * δ)) * ‖fderiv ℝ (fderiv ℝ ρ) y‖ := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
          (hρ2_int.norm.const_mul _) (.of_forall fun y ↦ ?_)
        by_cases hy : δ < ‖y‖
        · simp [hρ2_zero y hy]
        · push Not at hy
          have h1 := ha2.lipschitz (x - y) x
          rw [show (x - y) - x = -y by abel, norm_neg] at h1
          have h2 : ‖gradient f (x - y) - gradient f x‖ ≤ M₁ * δ :=
            h1.trans (mul_le_mul_of_nonneg_left hy ha2.nonneg)
          exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
            (ContinuousLinearMap.le_opNorm _ _) h2 (norm_nonneg _) (by positivity))).trans_eq
            (by ring)
    _ = (‖L₂‖ * (M₁ * δ)) * ∫ y, ‖fderiv ℝ (fderiv ℝ ρ) y‖ := integral_const_mul _ _

theorem contDiff_and_bound_iteratedFDeriv_two_uldDrift {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cd : ContDiff ℝ (⊤ : ℕ∞) f)
    {L : ℝ} (hL : 0 ≤ L) (hbd : ∀ x, ‖iteratedFDeriv ℝ 2 (gradient f) x‖ ≤ L) (γ u : ℝ) :
    ContDiff ℝ 2 (uldDrift f γ u) ∧ ∃ L₂ : ℝ, 0 ≤ L₂ ∧
      ∀ z : EuclideanSpace ℝ (Fin (d + d)), ‖iteratedFDeriv ℝ 2 (uldDrift f γ u) z‖ ≤ L₂ := by
  let E := EuclideanSpace ℝ (Fin d); let Z := EuclideanSpace ℝ (Fin (d + d))
  let L_lin : Z →L[ℝ] Z :=
    (phasePack d).toContinuousLinearMap.comp ((phaseSnd d).prod ((-γ) • (phaseSnd d)))
  let L_out : E →L[ℝ] Z :=
    (phasePack d).toContinuousLinearMap.comp ((0 : E →L[ℝ] E).prod ((-u) • .id ℝ E))
  have heq : uldDrift f γ u = fun z ↦ L_lin z + L_out (gradient f (phaseFst d z)) :=
    funext fun z ↦ by
      rw [uldDrift_def]
      simp [L_lin, L_out, ← map_add, sub_eq_add_neg]
  have hgrad_cd : ContDiff ℝ (⊤ : ℕ∞) (gradient f) :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.contDiff.comp
      (hf_cd.fderiv_right (by simp))
  have hcomp_cd : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ L_out (gradient f (phaseFst d z))) :=
    L_out.contDiff.comp (hgrad_cd.comp (phaseFst d).contDiff)
  refine ⟨heq ▸ (L_lin.contDiff.add hcomp_cd).of_le (WithTop.coe_le_coe.mpr le_top),
    ‖L_out‖ * L * ‖phaseFst d‖ ^ 2, by positivity, fun z ↦ ?_⟩
  rw [heq]
  have hadd := iteratedFDeriv_add (i := 2) (L_lin.contDiff.of_le le_top)
    (hcomp_cd.of_le (WithTop.coe_le_coe.mpr le_top))
  have hlin0 : iteratedFDeriv ℝ 2 (L_lin : Z → Z) z = 0 := by
    rw [← norm_le_zero_iff]
    refine (norm_iteratedFDeriv_two_le_fderiv _ z).trans ?_
    rw [show fderiv ℝ (L_lin : Z → Z) = Function.const Z L_lin from funext fun _ ↦ L_lin.fderiv,
      fderiv_const]; simp
  have hcomp_it : iteratedFDeriv ℝ 2 (fun z ↦ L_out (gradient f (phaseFst d z))) z =
      L_out.compContinuousMultilinearMap
        ((iteratedFDeriv ℝ 2 (gradient f) (phaseFst d z)).compContinuousLinearMap
          fun _ ↦ phaseFst d) := by
    change iteratedFDeriv ℝ 2 (⇑L_out ∘ (gradient f ∘ ⇑(phaseFst d))) z = _
    rw [L_out.iteratedFDeriv_comp_left ((hgrad_cd.comp (phaseFst d).contDiff).contDiffAt)
        (WithTop.coe_le_coe.mpr le_top),
      (phaseFst d).iteratedFDeriv_comp_right hgrad_cd z (WithTop.coe_le_coe.mpr le_top)]
  change ‖iteratedFDeriv ℝ 2 (⇑L_lin + fun z ↦ L_out (gradient f (phaseFst d z))) z‖ ≤ _
  rw [hadd, Pi.add_apply, hlin0, zero_add, hcomp_it]
  refine ((L_out.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul_of_nonneg_left (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _)
      (norm_nonneg _))).trans ?_
  simp only [Finset.prod_const, Finset.card_fin]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hbd _) (by positivity))
    (norm_nonneg _)).trans_eq (by ring)

private lemma mollifyPotential_quadratic_lower_bound_uniform {d : ℕ} {m : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha1 : HasPotentialA1 m f)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (x : EuclideanSpace ℝ (Fin d)) :
    (m / 8) * ‖x‖ ^ 2 - (‖gradient f 0‖ ^ 2 / m - f 0 + m / 4) ≤ mollifyPotential δ f x := by
  let ρ : EuclideanSpace ℝ (Fin d) → ℝ :=
    MeasureTheory.rescaledMollifier MeasureTheory.normalizedRadialBump δ
  let C₁ : ℝ := ‖gradient f 0‖ ^ 2 / m - f 0 + m / 4
  have hconst : (m / 8) * ‖x‖ ^ 2 - C₁ = ∫ y, ρ y * ((m / 8) * ‖x‖ ^ 2 - C₁) := by
    rw [integral_mul_const, integral_rescaled_bump hδ0, one_mul]
  rw [hconst, mollifyPotential_eq_integral δ f x]
  refine integral_mono ((integrable_rescaled_bump hδ0).mul_const _)
    (integrable_rescaled_mul_potential ha1.differentiable.continuous hδ0 x) fun y ↦ ?_
  dsimp only
  by_cases hy : δ ≤ ‖y‖
  · have h0 : MeasureTheory.rescaledMollifier MeasureTheory.normalizedRadialBump δ y = 0 :=
      rescaled_bump_eq_zero hδ0 hy
    rw [show ρ y = 0 from h0, h0, zero_mul, zero_mul]
  · push Not at hy
    refine mul_le_mul_of_nonneg_left ?_ (rescaled_bump_nonneg hδ0 y)
    have h1 : ‖x‖ ≤ ‖x - y‖ + 1 := by
      linarith [norm_add_le (x - y) y, show ‖(x - y) + y‖ = ‖x‖ by simp, hy.le.trans hδ1]
    have hsq : 0 ≤ (‖x - y‖ - 1) ^ 2 := sq_nonneg _
    have h2 : ‖x‖ ^ 2 ≤ (‖x - y‖ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hnorm : ‖x‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hnorm ha1.pos.le
    have hlow := ha1.quadratic_lower_bound (x - y)
    dsimp only [C₁]; linarith

private lemma tendsto_mollifyPotential {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n : ℕ ↦ mollifyPotential ((n : ℝ) + 1)⁻¹ f x) atTop (𝓝 (f x)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨η, hη, hcont⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt η⁻¹
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let δ : ℝ := ((n : ℝ) + 1)⁻¹
  have hδ0 : 0 < δ := inv_pos.mpr hn1
  have hδη : δ < η := (inv_lt_comm₀ hn1 hη).mpr (by linarith [Nat.cast_le (α := ℝ).mpr hn])
  let ρ : EuclideanSpace ℝ (Fin d) → ℝ :=
    MeasureTheory.rescaledMollifier MeasureTheory.normalizedRadialBump δ
  have hconst : f x = ∫ y, ρ y * f x := by
    rw [integral_mul_const, integral_rescaled_bump hδ0, one_mul]
  rw [Real.dist_eq, mollifyPotential_eq_integral δ f x, hconst,
    ← integral_sub (integrable_rescaled_mul_potential hf_cont hδ0 x)
      ((integrable_rescaled_bump hδ0).mul_const _),
    show (fun y ↦ ρ y * f (x - y) - ρ y * f x) = fun y ↦ ρ y * (f (x - y) - f x) from
      funext fun y ↦ by ring,
    ← Real.norm_eq_abs]
  calc ‖∫ y, ρ y * (f (x - y) - f x)‖
      ≤ ∫ y, ‖ρ y * (f (x - y) - f x)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, ρ y * (ε / 2) := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
          ((integrable_rescaled_bump hδ0).mul_const _) (.of_forall fun y ↦ ?_)
        dsimp only
        by_cases hy : δ ≤ ‖y‖
        · rw [show ρ y = 0 from rescaled_bump_eq_zero hδ0 hy, zero_mul, norm_zero, zero_mul]
        · push Not at hy
          have hdist : dist (x - y) x < η := by
            rw [dist_eq_norm, show (x - y) - x = -y by abel, norm_neg]; exact hy.trans hδη
          have hfx := hcont hdist; rw [Real.dist_eq] at hfx
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rescaled_bump_nonneg hδ0 y)]
          exact mul_le_mul_of_nonneg_left hfx.le (rescaled_bump_nonneg hδ0 y)
    _ = ε / 2 := by rw [integral_mul_const, integral_rescaled_bump hδ0, one_mul]
    _ < ε := half_lt_self hε

private lemma integral_gibbsMeasure_eq {d : ℕ} {m : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha1 : HasPotentialA1 m f) (u : ℝ) {M : ℝ} {ψ : EuclideanSpace ℝ (Fin (d + d)) → ℝ}
    (hψ_m : Measurable ψ) (hψ_bd : ∀ z, |ψ z| ≤ M) :
    ∫ z, ψ z ∂(gibbsMeasure f u) = ∫ x : EuclideanSpace ℝ (Fin d),
      ((targetGibbsZ f)⁻¹ * Real.exp (-f x)) *
        (∫ v : EuclideanSpace ℝ (Fin d), ψ (phasePack d (x, v)) ∂(gaussianVec u)) := by
  have : IsProbabilityMeasure (targetGibbsMeasure f) := ha1.isProbabilityMeasure_targetGibbsMeasure
  have : IsProbabilityMeasure (gaussianVec (d := d) u) := isProbabilityMeasure_gaussianVec u
  rw [gibbsMeasure_def, integral_map (phasePack d).continuous.measurable.aemeasurable
    hψ_m.aestronglyMeasurable]
  have hint : Integrable (fun q ↦ ψ (phasePack d q))
      ((targetGibbsMeasure f).prod (gaussianVec u)) :=
    Integrable.of_bound (hψ_m.comp (phasePack d).continuous.measurable).aestronglyMeasurable M
      (.of_forall fun q ↦ by simpa [Real.norm_eq_abs] using hψ_bd (phasePack d q))
  rw [MeasureTheory.integral_prod _ hint, ha1.targetGibbsMeasure_eq_withDensity]
  have hρ_m : AEMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (targetGibbsZ f)⁻¹ * Real.exp (-f x)) volume :=
    (measurable_const.mul
      (Real.continuous_exp.comp ha1.differentiable.continuous.neg).measurable).aemeasurable
  have hρ_nn : 0 ≤ᵐ[volume] fun x : EuclideanSpace ℝ (Fin d) ↦
      (targetGibbsZ f)⁻¹ * Real.exp (-f x) :=
    .of_forall fun x ↦ mul_nonneg (inv_nonneg.mpr ha1.targetGibbsZ_pos.le) (Real.exp_pos _).le
  rw [TauCeti.Probability.integral_withDensity_ofReal hρ_m hρ_nn]
  simp only [smul_eq_mul]

theorem tendsto_integral_gibbsMeasure_mollifyPotential {d : ℕ} {m M₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    (u : ℝ) {M : ℝ} {φ : ℕ → EuclideanSpace ℝ (Fin (d + d)) → ℝ}
    {φ₀ : EuclideanSpace ℝ (Fin (d + d)) → ℝ}
    (hφ_meas : ∀ n, Measurable (φ n)) (hφ₀_meas : Measurable φ₀) (hφ_bd : ∀ n z, |φ n z| ≤ M)
    (hφ_tend : ∀ z, Tendsto (fun n ↦ φ n z) atTop (𝓝 (φ₀ z))) :
    Tendsto
      (fun n : ℕ ↦ ∫ z, φ n z ∂(gibbsMeasure (mollifyPotential ((n : ℝ) + 1)⁻¹ f) u))
      atTop (𝓝 (∫ z, φ₀ z ∂(gibbsMeasure f u))) := by
  let fₙ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n ↦ mollifyPotential ((n : ℝ) + 1)⁻¹ f
  have hδ_pos : ∀ n : ℕ, 0 < ((n : ℝ) + 1)⁻¹ := fun n ↦ inv_pos.mpr (by positivity)
  have hδ_le : ∀ n : ℕ, ((n : ℝ) + 1)⁻¹ ≤ 1 := fun n ↦
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have ha1_n : ∀ n, HasPotentialA1 m (fₙ n) := fun n ↦
    hasPotentialA1_mollifyPotential ha1 ha2 (hδ_pos n)
  let C₁ : ℝ := ‖gradient f 0‖ ^ 2 / m - f 0 + m / 4
  have hlow_n : ∀ n x, (m / 8) * ‖x‖ ^ 2 - C₁ ≤ fₙ n x := fun n x ↦
    mollifyPotential_quadratic_lower_bound_uniform ha1 (hδ_pos n) (hδ_le n) x
  have hquad_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-((m / 8) * ‖x‖ ^ 2 - C₁))) volume := by
    simpa only [pow_zero, one_mul] using integrable_pow_mul_exp_neg_of_quadratic_lower
      (f := fun x : EuclideanSpace ℝ (Fin d) ↦ (m / 8) * ‖x‖ ^ 2 - C₁)
      ((continuous_const.mul (continuous_norm.pow 2)).sub continuous_const)
      (by linarith [ha1.pos]) (fun _ ↦ le_rfl) 0
  have hZ_tend : Tendsto (fun n ↦ targetGibbsZ (fₙ n)) atTop (𝓝 (targetGibbsZ f)) := by
    simp only [targetGibbsZ_def]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ Real.exp (-((m / 8) * ‖x‖ ^ 2 - C₁)))
      (fun n ↦ (Real.continuous_exp.comp
        ((ha1_n n).differentiable.continuous.neg)).measurable.aestronglyMeasurable)
      hquad_int (fun n ↦ .of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (neg_le_neg (hlow_n n x)))
      (.of_forall fun x ↦ (Real.continuous_exp.tendsto _).comp
        (tendsto_mollifyPotential ha1.differentiable.continuous x).neg)
  have hZ_inv_tend : Tendsto (fun n ↦ (targetGibbsZ (fₙ n))⁻¹) atTop (𝓝 (targetGibbsZ f)⁻¹) :=
    hZ_tend.inv₀ ha1.targetGibbsZ_pos.ne'
  have hZ_inv_ev : ∀ᶠ n in atTop, (targetGibbsZ (fₙ n))⁻¹ ≤ 2 * (targetGibbsZ f)⁻¹ :=
    (hZ_inv_tend.eventually (gt_mem_nhds (by linarith [inv_pos.mpr ha1.targetGibbsZ_pos]))).mono
      fun _ h ↦ h.le
  have hφ₀_bd : ∀ z, |φ₀ z| ≤ M := fun z ↦
    le_of_tendsto ((continuous_abs.tendsto _).comp (hφ_tend z)) (.of_forall fun n ↦ hφ_bd n z)
  rw [funext fun n ↦ integral_gibbsMeasure_eq (ha1_n n) u (hφ_meas n) (hφ_bd n),
    integral_gibbsMeasure_eq ha1 u hφ₀_meas hφ₀_bd]
  have : IsProbabilityMeasure (gaussianVec (d := d) u) := isProbabilityMeasure_gaussianVec u
  have hZ_inv_pos : 0 < (targetGibbsZ f)⁻¹ := inv_pos.mpr ha1.targetGibbsZ_pos
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ (2 * (targetGibbsZ f)⁻¹ * M) * Real.exp (-((m / 8) * ‖x‖ ^ 2 - C₁)))
    (.of_forall fun n ↦ ((measurable_const.mul (Real.continuous_exp.comp
        (ha1_n n).differentiable.continuous.neg).measurable).stronglyMeasurable.mul
      (StronglyMeasurable.integral_prod_right (f := fun x v ↦ φ n (phasePack d (x, v)))
        ((hφ_meas n).comp (phasePack d).continuous.measurable).stronglyMeasurable)
      ).aestronglyMeasurable)
    (hZ_inv_ev.mono fun n hn ↦ .of_forall fun x ↦ ?_) (hquad_int.const_mul _)
    (.of_forall fun x ↦ ?_)
  · have h_inner_bd : ‖∫ v, φ n (phasePack d (x, v)) ∂(gaussianVec u)‖ ≤ M := by
      calc ‖∫ v, φ n (phasePack d (x, v)) ∂(gaussianVec u)‖
          ≤ ∫ _v, M ∂(gaussianVec u) :=
            norm_integral_le_of_norm_le (integrable_const M) (.of_forall fun v ↦ by
              simpa [Real.norm_eq_abs] using hφ_bd n (phasePack d (x, v)))
        _ = M := by simp
    rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (ha1_n n).targetGibbsZ_pos.le)
      (Real.exp_pos _).le)]
    exact (mul_le_mul (mul_le_mul hn (Real.exp_le_exp.mpr (neg_le_neg (hlow_n n x)))
        (Real.exp_pos _).le (by positivity)) h_inner_bd (norm_nonneg _) (by positivity)).trans_eq
      (by ring)
  · have h_inner_tend : Tendsto
        (fun n ↦ ∫ v : EuclideanSpace ℝ (Fin d), φ n (phasePack d (x, v)) ∂(gaussianVec u))
        atTop (𝓝 (∫ v : EuclideanSpace ℝ (Fin d), φ₀ (phasePack d (x, v)) ∂(gaussianVec u))) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ M)
        (fun n ↦ ((hφ_meas n).comp ((phasePack d).continuous.measurable.comp
          (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
        (integrable_const M)
        (fun n ↦ .of_forall fun v ↦ by simpa [Real.norm_eq_abs] using hφ_bd n (phasePack d (x, v)))
        (.of_forall fun v ↦ hφ_tend (phasePack d (x, v)))
    exact (hZ_inv_tend.mul ((Real.continuous_exp.tendsto _).comp
      (tendsto_mollifyPotential ha1.differentiable.continuous x).neg)).mul h_inner_tend

end SmoothMollification

/-! ### Kolmogorov Backward IBP, Cutoff, Time Integration, and `C_b` Extension -/

section KolmogorovInvariance

/-- Unnormalized Gibbs density weight `exp (-H(x, v))` on phase space `Euc(d + d)`. -/
def gibbsWeight {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (u : ℝ)
    (z : EuclideanSpace ℝ (Fin (d + d))) : ℝ :=
  Real.exp (-gibbsPotential f u (phaseFst d z) (phaseSnd d z))

theorem gibbsWeight_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (u : ℝ)
    (z : EuclideanSpace ℝ (Fin (d + d))) :
    gibbsWeight f u z = Real.exp (-gibbsPotential f u (phaseFst d z) (phaseSnd d z)) := by
  rw [gibbsWeight]

theorem integrable_pow_mul_gibbsWeight {d : ℕ} {m : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha1 : HasPotentialA1 m f) {u : ℝ} (hu : 0 < u) (k : ℕ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin (d + d)) ↦ ‖z‖ ^ k * gibbsWeight f u z)
      volume := by
  let c : ℝ := min (m / 4) (1 / (2 * u))
  let C₀ : ℝ := ‖gradient f 0‖ ^ 2 / m - f 0
  have hq : Integrable (fun z : EuclideanSpace ℝ (Fin (d + d)) ↦
      ‖z‖ ^ k * Real.exp (-(f (phaseFst d z) + (1 / (2 * u)) * ‖phaseSnd d z‖ ^ 2)))
      volume := by
    refine integrable_pow_mul_exp_neg_of_quadratic_lower
      (f := fun z ↦ f (phaseFst d z) + (1 / (2 * u)) * ‖phaseSnd d z‖ ^ 2)
      ((ha1.differentiable.continuous.comp (phaseFst d).continuous).add
        (continuous_const.mul ((phaseSnd d).continuous.norm.pow 2)))
      (c := c) (C₀ := C₀) (lt_min (by positivity [ha1.pos]) (by positivity)) (fun z ↦ ?_) k
    have hlow := ha1.quadratic_lower_bound (phaseFst d z)
    have hnorm := norm_phaseFst_sq_add_norm_phaseSnd_sq z
    have h1 : c * ‖phaseFst d z‖ ^ 2 ≤ (m / 4) * ‖phaseFst d z‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have h2 : c * ‖phaseSnd d z‖ ^ 2 ≤ (1 / (2 * u)) * ‖phaseSnd d z‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    dsimp only [C₀]
    rw [← hnorm, mul_add]
    linarith
  simpa only [gibbsWeight, gibbsPotential_apply] using hq

theorem integral_kolmogorovOperator_mul_gibbsWeight_eq_zero_of_hasCompactSupport {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cd : ContDiff ℝ (⊤ : ℕ∞) f) {γ u : ℝ}
    (hu : 0 < u) (s : ℝ) {g : EuclideanSpace ℝ (Fin (d + d)) → ℝ} (hg_cd : ContDiff ℝ 2 g)
    (hg_supp : HasCompactSupport g) :
    ∫ z : EuclideanSpace ℝ (Fin (d + d)),
      kolmogorovOperator (uldDiffMatrix d γ u) (uldDrift f γ u) s z
        (g z) (gradient g z) (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ g) s z) *
        gibbsWeight f u z = 0 := by
  let E := EuclideanSpace ℝ (Fin d); let Z := EuclideanSpace ℝ (Fin (d + d))
  let q : Fin d → Z := fun j ↦ phasePack d (EuclideanSpace.single j 1, 0)
  let p : Fin d → Z := fun j ↦ phasePack d (0, EuclideanSpace.single j 1)
  let w : Z → ℝ := gibbsWeight f u
  let F₁ : Fin d → Z → ℝ := fun j z ↦ phaseSnd d z j * g z * w z
  let F₂ : Fin d → Z → ℝ := fun j z ↦ (-u * gradient f (phaseFst d z) j) * g z * w z
  let F₃ : Fin d → Z → ℝ := fun j z ↦ (γ * u) * fderiv ℝ g z (p j) * w z
  have hgrad_cd : ContDiff ℝ (⊤ : ℕ∞) (gradient f) :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.contDiff.comp
      (hf_cd.fderiv_right (by simp))
  have hw_cd : ContDiff ℝ (⊤ : ℕ∞) w := by
    have heq : w = fun z ↦ Real.exp
        (-(f (phaseFst d z) + (1 / (2 * u)) * ⟪phaseSnd d z, phaseSnd d z⟫)) :=
      funext fun z ↦ by
        dsimp only [w, gibbsWeight]; rw [gibbsPotential_apply, real_inner_self_eq_norm_sq]
    rw [heq]
    exact ((hf_cd.comp (phaseFst d).contDiff).add
      (contDiff_const.mul ((phaseSnd d).contDiff.inner ℝ (phaseSnd d).contDiff))).neg.exp
  have hw_c1 : ContDiff ℝ 1 w := hw_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  have hg_c1 : ContDiff ℝ 1 g := hg_cd.of_le one_le_two
  have hF₁_c1 : ∀ j, ContDiff ℝ 1 (F₁ j) := fun j ↦
    ((((EuclideanSpace.proj (𝕜 := ℝ) j).comp (phaseSnd d)).contDiff.of_le
      (WithTop.coe_le_coe.mpr le_top)).mul hg_c1).mul hw_c1
  have hF₂_c1 : ∀ j, ContDiff ℝ 1 (F₂ j) := fun j ↦
    (((contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp
      (hgrad_cd.comp (phaseFst d).contDiff))).of_le (WithTop.coe_le_coe.mpr le_top)).mul
      hg_c1).mul hw_c1
  have hF₃_c1 : ∀ j, ContDiff ℝ 1 (F₃ j) := fun j ↦
    ((contDiff_const.mul ((hg_cd.fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiff_const)).mul hw_c1)
  have hF₁_supp : ∀ j, HasCompactSupport (F₁ j) := fun _ ↦ hg_supp.mul_left.mul_right
  have hF₂_supp : ∀ j, HasCompactSupport (F₂ j) := fun _ ↦ hg_supp.mul_left.mul_right
  have hF₃_supp : ∀ j, HasCompactSupport (F₃ j) := fun _ ↦
    (((hg_supp.fderiv ℝ).mono fun z hz h0 ↦ hz (by simp [h0])).mul_left).mul_right
  have hpt : ∀ z : Z,
      kolmogorovOperator (uldDiffMatrix d γ u) (uldDrift f γ u) s z
        (g z) (gradient g z) (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ g) s z) * w z =
      ∑ j : Fin d, (fderiv ℝ (F₁ j) z (q j) + fderiv ℝ (F₂ j) z (p j) +
        fderiv ℝ (F₃ j) z (p j)) := fun z ↦ by
    have hline : ∀ h : Z, HasDerivAt (fun t : ℝ ↦ z + t • h) h 0 := fun h ↦ by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add z
    have hd_val : ∀ {H : Z → ℝ}, ContDiff ℝ 1 H → ∀ h val,
        HasDerivAt (fun t : ℝ ↦ H (z + t • h)) val 0 → fderiv ℝ H z h = val :=
      fun hH h val hdv ↦ ((hH.differentiable one_ne_zero z).hasFDerivAt.comp_hasDerivAt_of_eq 0
        (hline h) (by simp)).unique hdv
    have hq_fst : ∀ j (t : ℝ), phaseFst d (z + t • q j) =
        phaseFst d z + t • EuclideanSpace.single j 1 := fun j t ↦ by
      simp only [map_add, map_smul, q, phaseFst_phasePack]
    have hq_snd : ∀ j (t : ℝ), phaseSnd d (z + t • q j) = phaseSnd d z := fun j t ↦ by
      simp only [map_add, map_smul, q, phaseSnd_phasePack, smul_zero, add_zero]
    have hp_fst : ∀ j (t : ℝ), phaseFst d (z + t • p j) = phaseFst d z := fun j t ↦ by
      simp only [map_add, map_smul, p, phaseFst_phasePack, smul_zero, add_zero]
    have hp_snd : ∀ j (t : ℝ), phaseSnd d (z + t • p j) =
        phaseSnd d z + t • EuclideanSpace.single j 1 := fun j t ↦ by
      simp only [map_add, map_smul, p, phaseSnd_phasePack]
    have hw_q : ∀ j, HasDerivAt (fun t : ℝ ↦ w (z + t • q j))
        (-gradient f (phaseFst d z) j * w z) 0 := fun j ↦ by
      have hl : HasDerivAt (fun t : ℝ ↦ phaseFst d z + t • EuclideanSpace.single j (1 : ℝ))
          (EuclideanSpace.single j 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add
          (phaseFst d z)
      have hf_d : HasDerivAt (fun t : ℝ ↦ f (phaseFst d z + t • EuclideanSpace.single j 1))
          (gradient f (phaseFst d z) j) 0 := by
        have hg_at := ((hf_cd.differentiable (by simp)
          (phaseFst d z)).hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
        simpa only [Function.comp_def, ← inner_gradient_left, EuclideanSpace.inner_single_right,
          one_mul, starRingEnd_apply, star_trivial] using hg_at
      have hexp := ((hf_d.add_const ((1 / (2 * u)) * ‖phaseSnd d z‖ ^ 2)).neg).exp
      have heq : (fun t : ℝ ↦ w (z + t • q j)) = fun t ↦ Real.exp
          (-(f (phaseFst d z + t • EuclideanSpace.single j 1) +
            1 / (2 * u) * ‖phaseSnd d z‖ ^ 2)) :=
        funext fun t ↦ by dsimp only [w, gibbsWeight]; rw [gibbsPotential_apply, hq_fst, hq_snd]
      rw [heq]
      refine hexp.congr_deriv ?_
      simp only [Pi.neg_apply, zero_smul, add_zero, w, gibbsWeight, gibbsPotential_apply]; ring
    have hw_p : ∀ j, HasDerivAt (fun t : ℝ ↦ w (z + t • p j))
        (-(u⁻¹ * phaseSnd d z j) * w z) 0 := fun j ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ phaseSnd d z + t • EuclideanSpace.single j (1 : ℝ))
          (EuclideanSpace.single j 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add
          (phaseSnd d z)
      have hsq : HasDerivAt (fun t : ℝ ↦ ‖phaseSnd d z + t • EuclideanSpace.single j 1‖ ^ 2)
          (2 * phaseSnd d z j) 0 := by
        have hi := HasDerivAt.inner ℝ hlin hlin
        simp only [zero_smul, add_zero, real_inner_self_eq_norm_sq, starRingEnd_apply, star_trivial,
          EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, one_mul] at hi
        exact hi.congr_deriv (two_mul (phaseSnd d z j)).symm
      have hpot := ((hsq.const_mul (1 / (2 * u))).const_add (f (phaseFst d z))).neg.exp
      have heq : (fun t : ℝ ↦ w (z + t • p j)) = fun t ↦ Real.exp
          (-(f (phaseFst d z) +
            1 / (2 * u) * ‖phaseSnd d z + t • EuclideanSpace.single j 1‖ ^ 2)) :=
        funext fun t ↦ by dsimp only [w, gibbsWeight]; rw [gibbsPotential_apply, hp_fst, hp_snd]
      rw [heq]
      refine hpot.congr_deriv ?_
      simp only [Pi.neg_apply, zero_smul, add_zero, w, gibbsWeight, gibbsPotential_apply]
      field_simp [hu.ne']
    have hF_sum : ∀ j : Fin d,
        fderiv ℝ (F₁ j) z (q j) + fderiv ℝ (F₂ j) z (p j) + fderiv ℝ (F₃ j) z (p j) =
        (phaseSnd d z j * fderiv ℝ g z (q j) +
          (-γ * phaseSnd d z j - u * gradient f (phaseFst d z) j) * fderiv ℝ g z (p j) +
          (γ * u) * fderiv ℝ (fderiv ℝ g) z (p j) (p j)) * w z := fun j ↦ by
      have hg_q : HasDerivAt (fun t : ℝ ↦ g (z + t • q j)) (fderiv ℝ g z (q j)) 0 :=
        (hg_c1.differentiable one_ne_zero z).hasFDerivAt.comp_hasDerivAt_of_eq 0
          (hline (q j)) (by simp)
      have hg_p : HasDerivAt (fun t : ℝ ↦ g (z + t • p j)) (fderiv ℝ g z (p j)) 0 :=
        (hg_c1.differentiable one_ne_zero z).hasFDerivAt.comp_hasDerivAt_of_eq 0
          (hline (p j)) (by simp)
      have hg'_p : HasDerivAt (fun t : ℝ ↦ fderiv ℝ g (z + t • p j) (p j))
          (fderiv ℝ (fderiv ℝ g) z (p j) (p j)) 0 :=
        (ContinuousLinearMap.apply ℝ ℝ (p j)).hasFDerivAt.comp_hasDerivAt 0
          (((hg_cd.fderiv_right (m := 1) (by norm_num)).differentiable
            one_ne_zero z).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hline (p j)) (by simp))
      have hd1 : fderiv ℝ (F₁ j) z (q j) = phaseSnd d z j *
          (fderiv ℝ g z (q j) * w z + g z * (-gradient f (phaseFst d z) j * w z)) := by
        refine hd_val (hF₁_c1 j) (q j) _ ?_
        have hm := (hg_q.const_mul (phaseSnd d z j)).mul (hw_q j)
        have heq : (fun t : ℝ ↦ F₁ j (z + t • q j)) = fun t ↦
            (phaseSnd d z j * g (z + t • q j)) * w (z + t • q j) :=
          funext fun t ↦ by dsimp only [F₁]; rw [hq_snd]
        exact heq ▸ hm.congr_deriv (by rw [zero_smul, add_zero]; ring)
      have hd2 : fderiv ℝ (F₂ j) z (p j) = (-u * gradient f (phaseFst d z) j) *
          (fderiv ℝ g z (p j) * w z + g z * (-(u⁻¹ * phaseSnd d z j) * w z)) := by
        refine hd_val (hF₂_c1 j) (p j) _ ?_
        have hm := (hg_p.const_mul (-u * gradient f (phaseFst d z) j)).mul (hw_p j)
        have heq : (fun t : ℝ ↦ F₂ j (z + t • p j)) = fun t ↦
            ((-u * gradient f (phaseFst d z) j) * g (z + t • p j)) * w (z + t • p j) :=
          funext fun t ↦ by dsimp only [F₂]; rw [hp_fst]
        exact heq ▸ hm.congr_deriv (by rw [zero_smul, add_zero]; ring)
      have hd3 : fderiv ℝ (F₃ j) z (p j) = (γ * u) *
          (fderiv ℝ (fderiv ℝ g) z (p j) (p j) * w z +
            fderiv ℝ g z (p j) * (-(u⁻¹ * phaseSnd d z j) * w z)) := by
        refine hd_val (hF₃_c1 j) (p j) _ ?_
        have hm := (hg'_p.const_mul (γ * u)).mul (hw_p j)
        exact hm.congr_deriv (by rw [zero_smul, add_zero]; ring)
      rw [hd1, hd2, hd3]; field_simp [hu.ne']; ring
    have hvec : uldDrift f γ u z = ∑ j : Fin d, (phaseSnd d z j • q j +
        (-γ * phaseSnd d z j - u * gradient f (phaseFst d z) j) • p j) := by
      have hqf : ∀ j, phaseFst d (q j) = EuclideanSpace.single j 1 := fun j ↦ phaseFst_phasePack _ _
      have hqs : ∀ j, phaseSnd d (q j) = 0 := fun j ↦ phaseSnd_phasePack _ _
      have hpf : ∀ j, phaseFst d (p j) = 0 := fun j ↦ phaseFst_phasePack _ _
      have hps : ∀ j, phaseSnd d (p j) = EuclideanSpace.single j 1 := fun j ↦ phaseSnd_phasePack _ _
      rw [← phasePack_phaseFst_phaseSnd (uldDrift f γ u z),
        ← phasePack_phaseFst_phaseSnd (∑ j : Fin d, _)]
      congr 1; ext1
      · simp only [uldDrift_apply, phaseFst_phasePack, map_sum, map_add, map_smul, hqf, hpf,
          smul_zero, add_zero]
        exact euclideanSpace_eq_sum_single (phaseSnd d z)
      · simp only [uldDrift_apply, phaseSnd_phasePack, map_sum, map_add, map_smul, hqs, hps,
          smul_zero, zero_add]
        conv_lhs =>
          rw [euclideanSpace_eq_sum_single (-γ • phaseSnd d z - u • gradient f (phaseFst d z))]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; simp
    have hdrift : ⟪gradient g z, uldDrift f γ u z⟫ = ∑ j : Fin d,
        (phaseSnd d z j * fderiv ℝ g z (q j) +
          (-γ * phaseSnd d z j - u * gradient f (phaseFst d z) j) * fderiv ℝ g z (p j)) := by
      rw [inner_gradient_left, hvec, map_sum]
      simp only [map_add, map_smul, smul_eq_mul]
    have hhess : ∑ a : Fin (d + d), ∑ b : Fin (d + d), uldDiffMatrix d γ u a b *
          TauCeti.PDE.spatialHessianMatrix (fun _ ↦ g) s z a b =
        ∑ j : Fin d, (γ * u) * fderiv ℝ (fderiv ℝ g) z (p j) (p j) := by
      have hdiag : ∀ a : Fin (d + d), ∑ b : Fin (d + d), uldDiffMatrix d γ u a b *
          TauCeti.PDE.spatialHessianMatrix (fun _ ↦ g) s z a b =
          (if d ≤ (a : ℕ) then γ * u else 0) *
            fderiv ℝ (fderiv ℝ g) z (EuclideanSpace.single a 1) (EuclideanSpace.single a 1) := by
        intro a
        rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [uldDiffMatrix_def, hba.symm])
          (fun ha ↦ absurd (Finset.mem_univ a) ha)]
        simp [uldDiffMatrix_def, TauCeti.PDE.spatialHessianMatrix_apply]
      simp_rw [hdiag, Fin.sum_univ_add, Fin.val_castAdd, Fin.val_natAdd]
      have hleft : ∑ j : Fin d, (if d ≤ (j : ℕ) then γ * u else 0) *
          fderiv ℝ (fderiv ℝ g) z (EuclideanSpace.single (Fin.castAdd d j) 1)
            (EuclideanSpace.single (Fin.castAdd d j) 1) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [not_le.mpr j.isLt]
      rw [hleft, zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.le_add_right d j) h), ← phasePack_single_natAdd]
    rw [kolmogorovOperator_apply, hdrift, hhess, ← Finset.sum_add_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hF_sum j]
  have hpt_eq : (fun z : Z ↦ kolmogorovOperator (uldDiffMatrix d γ u) (uldDrift f γ u) s z
      (g z) (gradient g z) (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ g) s z) * w z) =
      fun z ↦ ∑ j : Fin d, (fderiv ℝ (F₁ j) z (q j) + fderiv ℝ (F₂ j) z (p j) +
        fderiv ℝ (F₃ j) z (p j)) := funext hpt
  rw [hpt_eq]
  have hi1 : ∀ j, Integrable (fun z ↦ fderiv ℝ (F₁ j) z (q j)) volume := fun j ↦
    TauCeti.integrable_fderiv_apply_of_hasCompactSupport (hF₁_c1 j) (hF₁_supp j) (q j)
  have hi2 : ∀ j, Integrable (fun z ↦ fderiv ℝ (F₂ j) z (p j)) volume := fun j ↦
    TauCeti.integrable_fderiv_apply_of_hasCompactSupport (hF₂_c1 j) (hF₂_supp j) (p j)
  have hi3 : ∀ j, Integrable (fun z ↦ fderiv ℝ (F₃ j) z (p j)) volume := fun j ↦
    TauCeti.integrable_fderiv_apply_of_hasCompactSupport (hF₃_c1 j) (hF₃_supp j) (p j)
  rw [integral_finsetSum (μ := volume)
    (f := fun j z ↦ fderiv ℝ (F₁ j) z (q j) + fderiv ℝ (F₂ j) z (p j) + fderiv ℝ (F₃ j) z (p j))
    Finset.univ fun j _ ↦ ((hi1 j).add (hi2 j)).add (hi3 j)]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have h12 : Integrable (fun z ↦ fderiv ℝ (F₁ j) z (q j) + fderiv ℝ (F₂ j) z (p j)) volume :=
    (hi1 j).add (hi2 j)
  rw [integral_add h12 (hi3 j), integral_add (hi1 j) (hi2 j),
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (hF₁_c1 j) (hF₁_supp j) (q j),
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (hF₂_c1 j) (hF₂_supp j) (p j),
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (hF₃_c1 j) (hF₃_supp j) (p j),
    add_zero, add_zero]


end KolmogorovInvariance

end Papers.arxiv_2508_16485

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haishan Ye, Xiangyu Chang, "Stochastic
   Diagonal Estimation Based on Matrix Quadratic Form Oracles", arXiv:2506.15360,
   https://arxiv.org/abs/2506.15360v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.SecondOrderTaylor
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2506_15360.GaussianMoments

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Probability.Independence.Integration

/-!
# Zeroth-Order Hessian Quadratic Form Estimation

Formalization of Proposition `\label{prop:uAu}` (Section 2, Preliminaries) of Ye and Chang
(`arXiv:2506.15360`), connecting the directional Hessian quadratic form $u^\top \nabla^2 f(x) u$
to a three-point symmetric central second difference, establishing deterministic and
high-probability Gaussian remainder bounds, and demonstrating the necessity of the Lipschitz
constant $\gamma$ omitted in the paper's unscaled high-probability display.

## Main declarations
- `Papers.arxiv_2506_15360.quadFormApprox`
- `Papers.arxiv_2506_15360.fderiv_two_self_eq_central_diff_sub`
- `Papers.arxiv_2506_15360.abs_central_diff_error_le`
- `Papers.arxiv_2506_15360.stdGaussianVec_norm_le_prob`
- `Papers.arxiv_2506_15360.prop_uAu_prob_bound`
- `Papers.arxiv_2506_15360.unscaledCounterexampleFun`
- `Papers.arxiv_2506_15360.contDiff_unscaledCounterexampleFun`
- `Papers.arxiv_2506_15360.lipschitzWith_fderiv_two_unscaledCounterexampleFun`
- `Papers.arxiv_2506_15360.prop_uAu_unscaled_counterexample`
- `Papers.arxiv_2506_15360.prop_uAu_unscaled_counterexample_concrete`
-/

public section

noncomputable section

namespace Papers.arxiv_2506_15360

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology

/-! ### 1. Exact central second-difference decomposition and deterministic bound -/

/-- Three-point symmetric central second-difference estimator
$(f(x + \alpha u) + f(x - \alpha u) - 2 f(x)) / \alpha^2$ for the directional Hessian quadratic
form $u^\top \nabla^2 f(x) u$. -/
def quadFormApprox {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (x : E) (α : ℝ) (u : E) : ℝ :=
  (f (x + α • u) + f (x - α • u) - 2 * f x) / α ^ 2

/-- Definitional unfolding of `quadFormApprox`. -/
theorem quadFormApprox_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (x : E) (α : ℝ) (u : E) :
    quadFormApprox f x α u = (f (x + α • u) + f (x - α • u) - 2 * f x) / α ^ 2 := by
  rw [quadFormApprox]

@[simp, grind =]
theorem quadFormApprox_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (x : E) (α : ℝ) (u : E) :
    quadFormApprox f x α u = (f (x + α • u) + f (x - α • u) - 2 * f x) / α ^ 2 := by
  rw [quadFormApprox]

/-- Exact central second-difference identity (`\label{prop:uAu}`, first display): for any `α ≠ 0`,
`fderiv ℝ (fderiv ℝ f) x u u` equals `quadFormApprox f x α u` minus the normalized sum of
second-order Fréchet Taylor remainders at `α • u` and `-(α • u)`. -/
theorem fderiv_two_self_eq_central_diff_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x : E) {α : ℝ} (hα : α ≠ 0) (u : E) :
    fderiv ℝ (fderiv ℝ f) x u u =
      quadFormApprox f x α u -
        (ContDiff.taylorRemainder2 f x (α • u) + ContDiff.taylorRemainder2 f x (-(α • u))) /
          α ^ 2 := by
  have h1 : ContDiff.taylorRemainder2 f x (α • u) =
      f (x + α • u) - f x - α * fderiv ℝ f x u -
        (1 / 2 : ℝ) * (α ^ 2 * fderiv ℝ (fderiv ℝ f) x u u) := by
    simp only [ContDiff.taylorRemainder2_apply, map_smul, smul_apply, smul_eq_mul]
    ring
  have h2 : ContDiff.taylorRemainder2 f x (-(α • u)) =
      f (x - α • u) - f x + α * fderiv ℝ f x u -
        (1 / 2 : ℝ) * (α ^ 2 * fderiv ℝ (fderiv ℝ f) x u u) := by
    simp only [ContDiff.taylorRemainder2_apply, ← sub_eq_add_neg, map_neg, map_smul,
      neg_apply, smul_apply, smul_eq_mul]
    ring
  rw [quadFormApprox_def, h1, h2]
  field_simp [hα]
  ring

/-- Deterministic Lipschitz-Hessian remainder bound (`\label{prop:uAu}`, repaired with the Hessian
Lipschitz constant `γ`): if `f` is `C²` with `γ`-Lipschitz second Fréchet derivative and `0 < α`,
then `|(taylorRemainder2 f x (α • u) + taylorRemainder2 f x (-(α • u))) / α ^ 2| ≤
γ * α * ‖u‖ ^ 3 / 3`. -/
theorem abs_central_diff_error_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {γ : ℝ≥0} (hf : ContDiff ℝ 2 f)
    (hL : LipschitzWith γ (fderiv ℝ (fderiv ℝ f))) (x : E) {α : ℝ} (hα : 0 < α) (u : E) :
    |(ContDiff.taylorRemainder2 f x (α • u) + ContDiff.taylorRemainder2 f x (-(α • u))) /
        α ^ 2| ≤
      (γ : ℝ) * α * ‖u‖ ^ 3 / 3 := by
  have hnorm_pos : ‖α • u‖ = α * ‖u‖ := by
    rw [norm_smul, Real.norm_of_nonneg hα.le]
  have hnorm_neg : ‖-(α • u)‖ = α * ‖u‖ := by
    rw [norm_neg, hnorm_pos]
  have hr1 : |ContDiff.taylorRemainder2 f x (α • u)| ≤
      (1 / 6 : ℝ) * γ * (α * ‖u‖) ^ 3 := by
    simpa only [Real.norm_eq_abs, hnorm_pos] using
      ContDiff.norm_taylorRemainder2_le_sixth_of_lipschitzWith_fderiv_two hf hL x (α • u)
  have hr2 : |ContDiff.taylorRemainder2 f x (-(α • u))| ≤
      (1 / 6 : ℝ) * γ * (α * ‖u‖) ^ 3 := by
    simpa only [Real.norm_eq_abs, hnorm_neg] using
      ContDiff.norm_taylorRemainder2_le_sixth_of_lipschitzWith_fderiv_two hf hL x (-(α • u))
  rw [abs_div, abs_of_pos (sq_pos_of_pos hα)]
  calc
    |ContDiff.taylorRemainder2 f x (α • u) + ContDiff.taylorRemainder2 f x (-(α • u))| / α ^ 2
      ≤ (|ContDiff.taylorRemainder2 f x (α • u)| +
          |ContDiff.taylorRemainder2 f x (-(α • u))|) / α ^ 2 :=
        div_le_div_of_nonneg_right (abs_add_le _ _) (sq_nonneg α)
    _ ≤ ((1 / 6 : ℝ) * γ * (α * ‖u‖) ^ 3 + (1 / 6 : ℝ) * γ * (α * ‖u‖) ^ 3) / α ^ 2 :=
        div_le_div_of_nonneg_right (add_le_add hr1 hr2) (sq_nonneg α)
    _ = (γ : ℝ) * α * ‖u‖ ^ 3 / 3 := by
        field_simp [hα.ne']
        ring

/-! ### 2. Gaussian Euclidean norm tail bound and high-probability error bound -/

private lemma gaussianPDFReal_mul_exp_three_eighths_sq (x : ℝ) :
    gaussianPDFReal 0 1 x * Real.exp ((3 / 8 : ℝ) * x ^ 2) =
      (√(2 * π))⁻¹ * Real.exp (-(1 / 8 : ℝ) * x ^ 2) := by
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

private lemma integrable_exp_three_eighths_sq_gaussianReal :
    Integrable (fun x : ℝ ↦ Real.exp ((3 / 8 : ℝ) * x ^ 2)) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
  have heq : (fun x : ℝ ↦ (gaussianPDF 0 1 x).toReal • Real.exp ((3 / 8 : ℝ) * x ^ 2)) =
      fun x : ℝ ↦ (√(2 * π))⁻¹ * Real.exp (-(1 / 8 : ℝ) * x ^ 2) := by
    ext x
    rw [toReal_gaussianPDF, smul_eq_mul, gaussianPDFReal_mul_exp_three_eighths_sq]
  rw [heq]
  exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).const_mul _

private lemma integral_exp_three_eighths_sq_gaussianReal :
    ∫ x : ℝ, Real.exp ((3 / 8 : ℝ) * x ^ 2) ∂(gaussianReal 0 1) = 2 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have heq : (fun x : ℝ ↦ gaussianPDFReal 0 1 x • Real.exp ((3 / 8 : ℝ) * x ^ 2)) =
      fun x : ℝ ↦ (√(2 * π))⁻¹ * Real.exp (-(1 / 8 : ℝ) * x ^ 2) := by
    ext x
    rw [smul_eq_mul, gaussianPDFReal_mul_exp_three_eighths_sq]
  rw [heq, integral_const_mul, integral_gaussian (1 / 8 : ℝ)]
  have hpi : π / (1 / 8 : ℝ) = 2 ^ 2 * (2 * π) := by ring
  have hsqrt : √(π / (1 / 8 : ℝ)) = 2 * √(2 * π) := by
    rw [hpi, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hne : √(2 * π) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  rw [hsqrt]
  field_simp [hne]

private lemma integrable_exp_three_eighths_norm_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {u : Ω → EuclideanSpace ℝ (Fin d)}
    (hu : IsStdGaussianVec (fun ω i ↦ u ω i) P) :
    Integrable (fun ω ↦ Real.exp ((3 / 8 : ℝ) * ‖u ω‖ ^ 2)) P := by
  have hind : ProbabilityTheory.iIndepFun
      (fun (i : Fin d) ω ↦ Real.exp ((3 / 8 : ℝ) * u ω i ^ 2)) P :=
    hu.iIndepFun.comp (fun _ x ↦ Real.exp ((3 / 8 : ℝ) * x ^ 2)) (fun _ ↦ by fun_prop)
  have hint_coord : ∀ i : Fin d,
      Integrable (fun ω ↦ Real.exp ((3 / 8 : ℝ) * u ω i ^ 2)) P := by
    intro i
    have hlaw := hu.hasLaw_coord i
    have hint1 : Integrable (fun x : ℝ ↦ Real.exp ((3 / 8 : ℝ) * x ^ 2))
        (P.map (fun ω ↦ u ω i)) := by
      rw [hlaw.map_eq]
      exact integrable_exp_three_eighths_sq_gaussianReal
    exact (integrable_map_measure hint1.aestronglyMeasurable hlaw.aemeasurable).mp hint1
  have hprod_int : ∀ s : Finset (Fin d),
      Integrable (fun ω ↦ ∏ i ∈ s, Real.exp ((3 / 8 : ℝ) * u ω i ^ 2)) P := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hae : ∀ i, AEMeasurable (fun ω ↦ Real.exp ((3 / 8 : ℝ) * u ω i ^ 2))
          (ProbabilityTheory.Kernel.const Unit P ∘ₘ Measure.dirac ()) := by
        simpa using fun i ↦ (hint_coord i).aemeasurable
      have hpair : (∏ i ∈ s, fun ω ↦ Real.exp ((3 / 8 : ℝ) * u ω i ^ 2)) ⟂ᵢ[P]
          (fun ω ↦ Real.exp ((3 / 8 : ℝ) * u ω a ^ 2)) :=
        ProbabilityTheory.Kernel.iIndepFun.indepFun_finsetProd_of_notMem₀ hind hae ha
      have ih' : Integrable (∏ i ∈ s, fun ω ↦ Real.exp ((3 / 8 : ℝ) * u ω i ^ 2)) P := by
        convert ih using 1
        ext ω
        simp
      have hmul := hpair.integrable_mul ih' (hint_coord a)
      convert hmul using 1
      ext ω
      simp [Finset.prod_insert ha, mul_comm]
  convert hprod_int Finset.univ using 1
  ext ω
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Real.exp_sum]

private lemma integral_exp_three_eighths_norm_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {u : Ω → EuclideanSpace ℝ (Fin d)}
    (hu : IsStdGaussianVec (fun ω i ↦ u ω i) P) :
    ∫ ω, Real.exp ((3 / 8 : ℝ) * ‖u ω‖ ^ 2) ∂P = (2 : ℝ) ^ d := by
  have heq : (fun ω ↦ Real.exp ((3 / 8 : ℝ) * ‖u ω‖ ^ 2)) =
      fun ω ↦ ∏ i : Fin d, Real.exp ((3 / 8 : ℝ) * u ω i ^ 2) := by
    ext ω
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Real.exp_sum]
  rw [heq, hu.iIndepFun.integral_fun_prod_comp
    (f := fun (_ : Fin d) (x : ℝ) ↦ Real.exp ((3 / 8 : ℝ) * x ^ 2))
    (fun i ↦ hu.aemeasurable_coord i) (fun _ ↦ by fun_prop)]
  have hcoord : ∀ i : Fin d, ∫ ω, Real.exp ((3 / 8 : ℝ) * u ω i ^ 2) ∂P = 2 := by
    intro i
    have hlaw := hu.hasLaw_coord i
    rw [← integral_exp_three_eighths_sq_gaussianReal, ← hlaw.map_eq,
      integral_map hlaw.aemeasurable (by fun_prop)]
  simp [hcoord]

private lemma two_le_exp_three_quarters : (2 : ℝ) ≤ Real.exp (3 / 4 : ℝ) := by
  have hpow : (2 : ℝ) ^ 4 ≤ (Real.exp (3 / 4 : ℝ)) ^ 4 := by
    rw [← Real.exp_nat_mul]
    norm_num
    have hexp3 : (2.7182818283 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
      pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at hexp3
    norm_num at hexp3
    linarith
  exact (pow_le_pow_iff_left₀ (by norm_num) (Real.exp_nonneg _) (by norm_num)).mp hpow

/-- High-probability Euclidean norm bound for a standard `d`-dimensional Gaussian random vector
$u \sim \mathcal{N}(0, I_d)$ (Ye and Chang 2025, Lemma 4, cited in the proof of
`\label{prop:uAu}`): for any `0 < δ < 1`,
`P {ω | ‖u ω‖ ≤ 2 * d + 3 * Real.log (1 / δ)} ≥ 1 - δ`. -/
theorem stdGaussianVec_norm_le_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {u : Ω → EuclideanSpace ℝ (Fin d)}
    (hu : IsStdGaussianVec (fun ω i ↦ u ω i) P) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ P.real {ω | ‖u ω‖ ≤ 2 * (d : ℝ) + 3 * Real.log (1 / δ)} := by
  have hlog : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ0 hδ1)
  set R : ℝ := 2 * (d : ℝ) + 3 * Real.log (1 / δ)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have huniv : {ω | ‖u ω‖ ≤ R} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, R, Nat.cast_zero, mul_zero, zero_add]
      have hu0 : u ω = 0 := Subsingleton.elim _ _
      rw [hu0, norm_zero]
      positivity
    rw [huniv, probReal_univ]
    linarith
  · have hR2 : 2 ≤ R := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
      dsimp [R]
      linarith
    let u' : Ω → EuclideanSpace ℝ (Fin d) :=
      fun ω ↦ WithLp.toLp 2 (fun i ↦ (hu.aemeasurable_coord i).mk (fun ω' ↦ u ω' i) ω)
    have hu'_meas : Measurable u' :=
      (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
        (Measurable.of_eval fun i ↦ (hu.aemeasurable_coord i).measurable_mk)
    have hu'_ae : u =ᵐ[P] u' := by
      have hcoord : ∀ᵐ ω ∂P, ∀ i : Fin d,
          u ω i = (hu.aemeasurable_coord i).mk (fun ω' ↦ u ω' i) ω :=
        ae_all_iff.mpr fun i ↦ (hu.aemeasurable_coord i).ae_eq_mk
      filter_upwards [hcoord] with ω hω
      ext i
      exact hω i
    have hset_ae : {ω | ‖u ω‖ ≤ R} =ᵐ[P] {ω | ‖u' ω‖ ≤ R} := by
      filter_upwards [hu'_ae] with ω hω
      simp [hω]
    have hmeas_le : MeasurableSet {ω | ‖u' ω‖ ≤ R} :=
      measurableSet_le (continuous_norm.measurable.comp hu'_meas) measurable_const
    have hint_u' : Integrable (fun ω ↦ Real.exp ((3 / 8 : ℝ) * ‖u' ω‖ ^ 2)) P := by
      refine (integrable_exp_three_eighths_norm_sq hu).congr ?_
      filter_upwards [hu'_ae] with ω hω
      rw [hω]
    have heq_int_u' : ∫ ω, Real.exp ((3 / 8 : ℝ) * ‖u' ω‖ ^ 2) ∂P = (2 : ℝ) ^ d := by
      rw [← integral_exp_three_eighths_norm_sq hu]
      refine integral_congr_ae ?_
      filter_upwards [hu'_ae] with ω hω
      rw [hω]
    have hmeas_mgf : Measurable
        (fun ω ↦ ENNReal.ofReal (Real.exp ((3 / 8 : ℝ) * ‖u' ω‖ ^ 2))) :=
      ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp
          ((continuous_const.mul (continuous_norm.pow 2)).measurable.comp hu'_meas))
    have hmarkov := mul_meas_ge_le_lintegral (μ := P) hmeas_mgf
      (ENNReal.ofReal (Real.exp ((3 / 8 : ℝ) * R)))
    rw [← ofReal_integral_eq_lintegral_ofReal hint_u'
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _), heq_int_u'] at hmarkov
    have hsub_mgf : {ω | R < ‖u' ω‖} ⊆
        {ω | ENNReal.ofReal (Real.exp ((3 / 8 : ℝ) * R)) ≤
          ENNReal.ofReal (Real.exp ((3 / 8 : ℝ) * ‖u' ω‖ ^ 2))} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have h1 : 1 ≤ ‖u' ω‖ := by linarith
      have hsq : R < ‖u' ω‖ ^ 2 := by nlinarith
      linarith
    have hcompl_eq : {ω | ‖u' ω‖ ≤ R}ᶜ = {ω | R < ‖u' ω‖} := by
      ext ω
      simp
    have hcompl_le : P.real {ω | ‖u' ω‖ ≤ R}ᶜ ≤ (2 : ℝ) ^ d / Real.exp ((3 / 8 : ℝ) * R) := by
      rw [hcompl_eq, measureReal_def, le_div_iff₀ (Real.exp_pos _), mul_comm]
      have hmul_enn : ENNReal.ofReal (Real.exp ((3 / 8 : ℝ) * R)) * P {ω | R < ‖u' ω‖} ≤
          ENNReal.ofReal ((2 : ℝ) ^ d) :=
        (mul_le_mul_right (measure_mono hsub_mgf) _).trans hmarkov
      have hfin : P {ω | R < ‖u' ω‖} ≠ ∞ := measure_ne_top P _
      have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmul_enn
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
        ENNReal.toReal_ofReal (by positivity)] at htoReal
    have hratio_le : (2 : ℝ) ^ d / Real.exp ((3 / 8 : ℝ) * R) ≤ δ := by
      have hexp_split : Real.exp ((3 / 8 : ℝ) * R) =
          (Real.exp (3 / 4 : ℝ)) ^ d * (1 / δ) ^ (9 / 8 : ℝ) := by
        have harg : (3 / 8 : ℝ) * R = (d : ℝ) * (3 / 4 : ℝ) + (9 / 8 : ℝ) * Real.log (1 / δ) := by
          dsimp [R]
          ring
        rw [harg, Real.exp_add, Real.exp_nat_mul, mul_comm (9 / 8 : ℝ), Real.exp_mul,
          Real.exp_log (one_div_pos.mpr hδ0)]
      have hbase_le : (2 / Real.exp (3 / 4 : ℝ)) ^ d ≤ 1 :=
        pow_le_one₀ (div_nonneg zero_le_two (Real.exp_nonneg _))
          ((div_le_one (Real.exp_pos _)).mpr two_le_exp_three_quarters)
      have hdelta_le : δ ^ (9 / 8 : ℝ) ≤ δ := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1.le (by norm_num : (1 : ℝ) ≤ 9 / 8)
      calc
        (2 : ℝ) ^ d / Real.exp ((3 / 8 : ℝ) * R)
          = (2 / Real.exp (3 / 4 : ℝ)) ^ d * δ ^ (9 / 8 : ℝ) := by
              rw [hexp_split, div_pow, one_div, inv_rpow hδ0.le]
              field_simp [(Real.exp_pos _).ne']
        _ ≤ 1 * δ :=
              mul_le_mul hbase_le hdelta_le (rpow_nonneg hδ0.le _) zero_le_one
        _ = δ := one_mul δ
    rw [measureReal_congr hset_ae]
    have hcompl_real := measureReal_compl (μ := P) hmeas_le
    rw [probReal_univ] at hcompl_real
    linarith

/-- High-probability central second-difference approximation bound (`\label{prop:uAu}`, second
display, repaired with the Hessian Lipschitz constant `γ`): for `0 < α` and `0 < δ < 1`,
with probability at least `1 - δ`, the error is at most
`γ * α * (2 * d + 3 * Real.log (1 / δ)) ^ 3 / 3`. -/
theorem prop_uAu_prob_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {γ : ℝ≥0}
    (hf : ContDiff ℝ 2 f) (hL : LipschitzWith γ (fderiv ℝ (fderiv ℝ f)))
    (x : EuclideanSpace ℝ (Fin d)) {α : ℝ} (hα : 0 < α)
    {u : Ω → EuclideanSpace ℝ (Fin d)} (hu : IsStdGaussianVec (fun ω i ↦ u ω i) P)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤
      P.real {ω |
        |(ContDiff.taylorRemainder2 f x (α • u ω) +
            ContDiff.taylorRemainder2 f x (-(α • u ω))) / α ^ 2| ≤
          (γ : ℝ) * α * (2 * (d : ℝ) + 3 * Real.log (1 / δ)) ^ 3 / 3} := by
  have hlog : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ0 hδ1)
  have hR_nonneg : 0 ≤ 2 * (d : ℝ) + 3 * Real.log (1 / δ) := by positivity
  refine (stdGaussianVec_norm_le_prob hu hδ0 hδ1).trans (measureReal_mono ?_)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hdet := abs_central_diff_error_le hf hL x hα (u ω)
  have hpow : ‖u ω‖ ^ 3 ≤ (2 * (d : ℝ) + 3 * Real.log (1 / δ)) ^ 3 :=
    pow_le_pow_left₀ (norm_nonneg _) hω 3
  have hcoeff : 0 ≤ (γ : ℝ) * α / 3 := by positivity
  calc
    |(ContDiff.taylorRemainder2 f x (α • u ω) +
        ContDiff.taylorRemainder2 f x (-(α • u ω))) / α ^ 2|
      ≤ (γ : ℝ) * α * ‖u ω‖ ^ 3 / 3 := hdet
    _ = ((γ : ℝ) * α / 3) * ‖u ω‖ ^ 3 := by ring
    _ ≤ ((γ : ℝ) * α / 3) * (2 * (d : ℝ) + 3 * Real.log (1 / δ)) ^ 3 :=
        mul_le_mul_of_nonneg_left hpow hcoeff
    _ = (γ : ℝ) * α * (2 * (d : ℝ) + 3 * Real.log (1 / δ)) ^ 3 / 3 := by ring

/-! ### 3. Counterexample to the unscaled bound in Eq. (355) -/

private def cubicAbs1D (t : ℝ) : ℝ := 1000 * |t| ^ 3

private def cubicAbs1D' (t : ℝ) : ℝ := 3000 * t * |t|

private def cubicAbs1D'' (t : ℝ) : ℝ := 6000 * |t|

private lemma hasDerivAt_cubicAbs1D (t : ℝ) : HasDerivAt cubicAbs1D (cubicAbs1D' t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : cubicAbs1D =ᶠ[𝓝 t] fun s : ℝ ↦ -1000 * s ^ 3 := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      rw [cubicAbs1D, abs_of_neg hs]
      ring
    have hd : HasDerivAt (fun s : ℝ ↦ -1000 * s ^ 3) (-1000 * (3 * t ^ 2)) t := by
      simpa using (hasDerivAt_pow 3 t).const_mul (-1000 : ℝ)
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [cubicAbs1D', abs_of_neg ht]
    ring
  · have h0 : cubicAbs1D' 0 = 0 := by simp [cubicAbs1D']
    rw [h0, hasDerivAt_iff_tendsto_slope, tendsto_zero_iff_norm_tendsto_zero]
    have hcont : Continuous (fun y : ℝ ↦ 1000 * |y| ^ 2) := by fun_prop
    have htend : Tendsto (fun y : ℝ ↦ 1000 * |y| ^ 2) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by simpa using hcont.tendsto (0 : ℝ))
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [slope_def_field, cubicAbs1D, abs_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
      Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_abs, Nat.abs_ofNat]
    have hy0 : |y| ≠ 0 := abs_ne_zero.mpr hy
    field_simp [hy0]
  · have hev : cubicAbs1D =ᶠ[𝓝 t] fun s : ℝ ↦ 1000 * s ^ 3 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [cubicAbs1D, abs_of_pos hs]
    have hd : HasDerivAt (fun s : ℝ ↦ 1000 * s ^ 3) (1000 * (3 * t ^ 2)) t := by
      simpa using (hasDerivAt_pow 3 t).const_mul (1000 : ℝ)
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [cubicAbs1D', abs_of_pos ht]
    ring

private lemma hasDerivAt_cubicAbs1D' (t : ℝ) : HasDerivAt cubicAbs1D' (cubicAbs1D'' t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : cubicAbs1D' =ᶠ[𝓝 t] fun s : ℝ ↦ -3000 * s ^ 2 := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      rw [cubicAbs1D', abs_of_neg hs]
      ring
    have hd : HasDerivAt (fun s : ℝ ↦ -3000 * s ^ 2) (-3000 * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul (-3000 : ℝ)
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [cubicAbs1D'', abs_of_neg ht]
    ring
  · have h0 : cubicAbs1D'' 0 = 0 := by simp [cubicAbs1D'']
    rw [h0, hasDerivAt_iff_tendsto_slope, tendsto_zero_iff_norm_tendsto_zero]
    have hcont : Continuous (fun y : ℝ ↦ 3000 * |y|) := by fun_prop
    have htend : Tendsto (fun y : ℝ ↦ 3000 * |y|) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by simpa using hcont.tendsto (0 : ℝ))
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [slope_def_field, cubicAbs1D', abs_zero, mul_zero, sub_zero,
      Real.norm_eq_abs, abs_div, abs_mul, abs_abs, Nat.abs_ofNat]
    have hy0 : |y| ≠ 0 := abs_ne_zero.mpr hy
    field_simp [hy0]
  · have hev : cubicAbs1D' =ᶠ[𝓝 t] fun s : ℝ ↦ 3000 * s ^ 2 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [cubicAbs1D', abs_of_pos hs]
      ring
    have hd : HasDerivAt (fun s : ℝ ↦ 3000 * s ^ 2) (3000 * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul (3000 : ℝ)
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [cubicAbs1D'', abs_of_pos ht]
    ring

private lemma contDiff_cubicAbs1D : ContDiff ℝ 2 cubicAbs1D := by
  have hc1' : ContDiff ℝ 1 cubicAbs1D' := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_cubicAbs1D' t).differentiableAt, ?_⟩
    have heq : deriv cubicAbs1D' = cubicAbs1D'' :=
      funext fun t ↦ (hasDerivAt_cubicAbs1D' t).deriv
    rw [heq]
    unfold cubicAbs1D''
    fun_prop
  have htwo : (2 : WithTop ℕ∞) = (1 : ℕ) + 1 := rfl
  rw [htwo, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_cubicAbs1D t).differentiableAt, fun h ↦ by simp at h, ?_⟩
  have heq : deriv cubicAbs1D = cubicAbs1D' :=
    funext fun t ↦ (hasDerivAt_cubicAbs1D t).deriv
  rw [heq]
  exact hc1'

private def coordZeroCLM : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0

/-- Counterexample function $f : \mathbb{R}^1 \to \mathbb{R}$, $f(x) = 1000 |x_0|^3$, which is $C^2$
with $6000$-Lipschitz Hessian and violates the unscaled bound in Eq. (355) when $\gamma$ is
omitted. -/
def unscaledCounterexampleFun (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  1000 * |x 0| ^ 3

/-- Definitional unfolding of `unscaledCounterexampleFun`. -/
theorem unscaledCounterexampleFun_def (x : EuclideanSpace ℝ (Fin 1)) :
    unscaledCounterexampleFun x = 1000 * |x 0| ^ 3 := by
  rw [unscaledCounterexampleFun]

@[simp, grind =]
theorem unscaledCounterexampleFun_apply (x : EuclideanSpace ℝ (Fin 1)) :
    unscaledCounterexampleFun x = 1000 * |x 0| ^ 3 := by
  rw [unscaledCounterexampleFun]

/-- `unscaledCounterexampleFun` is twice continuously Fréchet differentiable on
`EuclideanSpace ℝ (Fin 1)`. -/
theorem contDiff_unscaledCounterexampleFun : ContDiff ℝ 2 unscaledCounterexampleFun := by
  have heq : unscaledCounterexampleFun = cubicAbs1D ∘ coordZeroCLM := by
    ext x
    rfl
  rw [heq]
  exact contDiff_cubicAbs1D.comp coordZeroCLM.contDiff

private lemma fderiv_unscaledCounterexampleFun_apply (x v : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ unscaledCounterexampleFun x v = cubicAbs1D' (x 0) * v 0 := by
  have heq : unscaledCounterexampleFun = cubicAbs1D ∘ coordZeroCLM := by
    ext z
    rfl
  have hcomp : HasFDerivAt (cubicAbs1D ∘ coordZeroCLM)
      ((ContinuousLinearMap.toSpanSingleton ℝ (cubicAbs1D' (coordZeroCLM x))).comp
        coordZeroCLM) x :=
    ((hasDerivAt_cubicAbs1D (coordZeroCLM x)).hasFDerivAt.comp x coordZeroCLM.hasFDerivAt)
  rw [heq, hcomp.fderiv]
  simp [coordZeroCLM, mul_comm]

private lemma fderiv_two_unscaledCounterexampleFun_apply (x v w : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fderiv ℝ unscaledCounterexampleFun) x v w = cubicAbs1D'' (x 0) * (v 0 * w 0) := by
  let B : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) coordZeroCLM
  have hB : ∀ s : ℝ, ∀ u : EuclideanSpace ℝ (Fin 1), B s u = s * u 0 := fun _ _ ↦ rfl
  have hf1 : fderiv ℝ unscaledCounterexampleFun = B ∘ cubicAbs1D' ∘ coordZeroCLM := by
    ext z u
    rw [fderiv_unscaledCounterexampleFun_apply]
    simp [hB, coordZeroCLM]
  have hd_mid : HasFDerivAt (cubicAbs1D' ∘ coordZeroCLM)
      ((ContinuousLinearMap.toSpanSingleton ℝ (cubicAbs1D'' (coordZeroCLM x))).comp
        coordZeroCLM) x :=
    ((hasDerivAt_cubicAbs1D' (coordZeroCLM x)).hasFDerivAt.comp x coordZeroCLM.hasFDerivAt)
  have hd_all : HasFDerivAt (B ∘ cubicAbs1D' ∘ coordZeroCLM)
      (B.comp ((ContinuousLinearMap.toSpanSingleton ℝ (cubicAbs1D'' (coordZeroCLM x))).comp
        coordZeroCLM)) x :=
    B.hasFDerivAt.comp x hd_mid
  rw [hf1, hd_all.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul]
  rw [hB]
  simp only [coordZeroCLM, PiLp.proj_apply]
  ring

/-- The second Fréchet derivative of `unscaledCounterexampleFun` is `6000`-Lipschitz. -/
theorem lipschitzWith_fderiv_two_unscaledCounterexampleFun :
    LipschitzWith 6000 (fderiv ℝ (fderiv ℝ unscaledCounterexampleFun)) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  simp only [sub_apply, fderiv_two_unscaledCounterexampleFun_apply,
    Real.norm_eq_abs, ← sub_mul, abs_mul]
  have hdiff : |cubicAbs1D'' (x 0) - cubicAbs1D'' (y 0)| ≤ 6000 * ‖x - y‖ := by
    have habs : |cubicAbs1D'' (x 0) - cubicAbs1D'' (y 0)| ≤ 6000 * |x 0 - y 0| := by
      simp only [cubicAbs1D'', ← mul_sub, abs_mul, Nat.abs_ofNat]
      exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le (x 0) (y 0)) (by norm_num)
    have hcoord : |x 0 - y 0| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := (2 : ℝ≥0∞)) (x - y) 0
    exact habs.trans (mul_le_mul_of_nonneg_left hcoord (by norm_num))
  have hv : |v 0| ≤ ‖v‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := (2 : ℝ≥0∞)) v 0
  have hw : |w 0| ≤ ‖w‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := (2 : ℝ≥0∞)) w 0
  calc
    |cubicAbs1D'' (x 0) - cubicAbs1D'' (y 0)| * (|v 0| * |w 0|)
      ≤ (6000 * ‖x - y‖) * (‖v‖ * ‖w‖) :=
        mul_le_mul hdiff (mul_le_mul hv hw (abs_nonneg _) (norm_nonneg _))
          (by positivity) (by positivity)
    _ = (6000 : ℝ) * ‖x - y‖ * ‖v‖ * ‖w‖ := by ring

private lemma unscaledCounterexample_err_at_zero (u : EuclideanSpace ℝ (Fin 1)) :
    |(ContDiff.taylorRemainder2 unscaledCounterexampleFun 0 ((1 : ℝ) • u) +
        ContDiff.taylorRemainder2 unscaledCounterexampleFun 0 (-((1 : ℝ) • u))) /
      (1 : ℝ) ^ 2| =
      2000 * |u 0| ^ 3 := by
  have hf0 : unscaledCounterexampleFun 0 = 0 := by simp [unscaledCounterexampleFun]
  have hf1 : fderiv ℝ unscaledCounterexampleFun 0 = 0 := by
    ext v
    rw [fderiv_unscaledCounterexampleFun_apply]
    simp [cubicAbs1D']
  have hf2 : fderiv ℝ (fderiv ℝ unscaledCounterexampleFun) 0 = 0 := by
    ext v w
    rw [fderiv_two_unscaledCounterexampleFun_apply]
    simp [cubicAbs1D'']
  rw [ContDiff.taylorRemainder2_apply, ContDiff.taylorRemainder2_apply, hf0, hf1, hf2]
  simp only [one_smul, zero_add, zero_apply, smul_zero, sub_zero,
    one_pow, div_one, unscaledCounterexampleFun_apply, PiLp.neg_apply, abs_neg]
  rw [← two_mul, show (2 : ℝ) * (1000 * |u 0| ^ 3) = 2000 * |u 0| ^ 3 by ring, abs_of_nonneg]
  positivity

private lemma unscaled_rhs_lt_two_thousand :
    1 * (2 * (1 : ℝ) + 3 * Real.log (1 / (1 / 10 : ℝ))) ^ 3 / 3 < 2000 := by
  have hlog : Real.log (1 / (1 / 10 : ℝ)) < 3 := by
    rw [show (1 / (1 / 10 : ℝ)) = 10 by norm_num, Real.log_lt_iff_lt_exp (by norm_num)]
    have hexp3 : (2.7182818283 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
      pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at hexp3
    norm_num at hexp3
    linarith
  have hbase : 2 * (1 : ℝ) + 3 * Real.log (1 / (1 / 10 : ℝ)) < 11 := by linarith
  have hcube : (2 * (1 : ℝ) + 3 * Real.log (1 / (1 / 10 : ℝ))) ^ 3 < 11 ^ 3 :=
    pow_lt_pow_left₀ hbase (by positivity) (by norm_num)
  linarith

private lemma gaussianReal_one_le_abs_gt_tenth :
    (1 / 10 : ℝ) < (gaussianReal 0 1).real {t : ℝ | 1 ≤ |t|} := by
  have hdisj : Disjoint (Set.Icc (-3 / 2 : ℝ) (-1)) (Set.Icc (1 : ℝ) (3 / 2)) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    linarith [ht1.2, ht2.1]
  have hsub : Set.Icc (-3 / 2 : ℝ) (-1) ∪ Set.Icc (1 : ℝ) (3 / 2) ⊆ {t : ℝ | 1 ≤ |t|} := by
    intro t ht
    simp only [Set.mem_union, Set.mem_Icc, Set.mem_ofPred_eq] at ht ⊢
    rcases ht with ⟨_, ht2⟩ | ⟨ht1, _⟩
    · exact le_abs.mpr (Or.inr (by linarith))
    · exact le_abs.mpr (Or.inl ht1)
  have hlow : ∀ t ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2),
      (√(2 * π))⁻¹ * Real.exp (-9 / 8 : ℝ) ≤ gaussianPDFReal 0 1 t := by
    intro t ht
    rw [Set.mem_Icc] at ht
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    nlinarith
  have hset_int : ∀ s : Set ℝ, MeasurableSet s → s ⊆ Set.Icc (-3 / 2 : ℝ) (3 / 2) →
      (gaussianReal 0 1).real s ≥ ((√(2 * π))⁻¹ * Real.exp (-9 / 8 : ℝ)) * volume.real s := by
    intro s hs hsub_s
    have hs_fin : volume s ≠ ∞ :=
      ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono hsub_s)
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero s,
      ENNReal.toReal_ofReal (integral_nonneg fun x ↦ gaussianPDFReal_nonneg 0 1 x)]
    have hconst : ∫ _ in s, ((√(2 * π))⁻¹ * Real.exp (-9 / 8 : ℝ)) =
        ((√(2 * π))⁻¹ * Real.exp (-9 / 8 : ℝ)) * volume.real s := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const hs_fin)
      (integrable_gaussianPDFReal 0 1).integrableOn hs fun t ht ↦ hlow t (hsub_s ht)
  have h1 : ((√(2 * π))⁻¹ * Real.exp (-9 / 8 : ℝ)) * (1 / 2 : ℝ) ≤
      (gaussianReal 0 1).real (Set.Icc (-3 / 2 : ℝ) (-1)) := by
    have hvol1 : volume.real (Set.Icc (-3 / 2 : ℝ) (-1)) = 1 / 2 := by
      rw [Real.volume_real_Icc]
      norm_num
    rw [← hvol1]
    exact hset_int _ measurableSet_Icc fun t ht ↦ ⟨ht.1, by linarith [ht.2]⟩
  have h2 : ((√(2 * π))⁻¹ * Real.exp (-9 / 8 : ℝ)) * (1 / 2 : ℝ) ≤
      (gaussianReal 0 1).real (Set.Icc (1 : ℝ) (3 / 2)) := by
    have hvol2 : volume.real (Set.Icc (1 : ℝ) (3 / 2)) = 1 / 2 := by
      rw [Real.volume_real_Icc]
      norm_num
    rw [← hvol2]
    exact hset_int _ measurableSet_Icc fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩
  have hsum_le :
      (√(2 * π))⁻¹ * Real.exp (-9 / 8 : ℝ) ≤ (gaussianReal 0 1).real {t : ℝ | 1 ≤ |t|} := by
    calc
      (√(2 * π))⁻¹ * Real.exp (-9 / 8 : ℝ)
        = ((√(2 * π))⁻¹ * Real.exp (-9 / 8 : ℝ)) * (1 / 2) +
            ((√(2 * π))⁻¹ * Real.exp (-9 / 8 : ℝ)) * (1 / 2) := by ring
      _ ≤ (gaussianReal 0 1).real (Set.Icc (-3 / 2 : ℝ) (-1)) +
            (gaussianReal 0 1).real (Set.Icc (1 : ℝ) (3 / 2)) := add_le_add h1 h2
      _ = (gaussianReal 0 1).real (Set.Icc (-3 / 2 : ℝ) (-1) ∪ Set.Icc (1 : ℝ) (3 / 2)) := by
          rw [measureReal_union hdisj measurableSet_Icc]
      _ ≤ (gaussianReal 0 1).real {t : ℝ | 1 ≤ |t|} := measureReal_mono hsub
  have hnum : (1 / 10 : ℝ) < (√(2 * π))⁻¹ * Real.exp (-9 / 8 : ℝ) := by
    have hsqrt_lt : √(2 * π) < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith [Real.pi_le_four]
    have hexp_lt : Real.exp (9 / 8 : ℝ) < 10 / 3 := by
      have hpow : (Real.exp (9 / 8 : ℝ)) ^ 8 < (10 / 3 : ℝ) ^ 8 := by
        rw [← Real.exp_nat_mul]
        norm_num
        have hexp9 : (Real.exp 1) ^ 9 < (2.7182818286 : ℝ) ^ 9 :=
          pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_nonneg _) (by norm_num)
        rw [← Real.exp_nat_mul] at hexp9
        norm_num at hexp9
        linarith
      exact lt_of_pow_lt_pow_left₀ 8 (by norm_num) hpow
    have hprod_lt : √(2 * π) * Real.exp (9 / 8 : ℝ) < 10 := by
      nlinarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 2 * π by positivity), Real.exp_pos (9 / 8 : ℝ)]
    have hinv : (10 : ℝ)⁻¹ < (√(2 * π) * Real.exp (9 / 8 : ℝ))⁻¹ :=
      inv_strictAnti₀ (by positivity) hprod_lt
    have heq_inv : (√(2 * π) * Real.exp (9 / 8 : ℝ))⁻¹ = (√(2 * π))⁻¹ * Real.exp (-9 / 8 : ℝ) := by
      rw [mul_inv, show (-9 / 8 : ℝ) = -(9 / 8 : ℝ) by ring, Real.exp_neg]
    linarith
  exact hnum.trans_le hsum_le

/-- Counterexample to the unscaled high-probability statement in Eq. (355) of Ye and Chang
(`arXiv:2506.15360`): for $d = 1$, $f(x) = 1000 |x_0|^3$ (which is $C^2$ with $6000$-Lipschitz
Hessian), $x = 0$, $\alpha = 1$, and $\delta = 1/10$, the probability that the error satisfies the
unscaled bound is strictly less than $1 - \delta = 9/10$. -/
theorem prop_uAu_unscaled_counterexample {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {u : Ω → EuclideanSpace ℝ (Fin 1)}
    (hu : IsStdGaussianVec (fun ω i ↦ u ω i) P) :
    P.real {ω |
      |(ContDiff.taylorRemainder2 unscaledCounterexampleFun 0 ((1 : ℝ) • u ω) +
          ContDiff.taylorRemainder2 unscaledCounterexampleFun 0 (-((1 : ℝ) • u ω))) /
        (1 : ℝ) ^ 2| ≤
      1 * (2 * (1 : ℝ) + 3 * Real.log (1 / (1 / 10 : ℝ))) ^ 3 / 3} < 1 - (1 / 10 : ℝ) := by
  have hlaw : HasLaw (fun ω ↦ u ω 0) (gaussianReal 0 1) P := hu.hasLaw_coord 0
  have hmeas_set : MeasurableSet {t : ℝ | 1 ≤ |t|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hprob_ge : (1 / 10 : ℝ) < P.real {ω | 1 ≤ |u ω 0|} := by
    have hpre : {ω | 1 ≤ |u ω 0|} = (fun ω ↦ u ω 0) ⁻¹' {t : ℝ | 1 ≤ |t|} := rfl
    rw [hpre, measureReal_def, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hmeas_set,
      hlaw.map_eq, ← measureReal_def]
    exact gaussianReal_one_le_abs_gt_tenth
  have hdisj_compl : {ω |
      |(ContDiff.taylorRemainder2 unscaledCounterexampleFun 0 ((1 : ℝ) • u ω) +
          ContDiff.taylorRemainder2 unscaledCounterexampleFun 0 (-((1 : ℝ) • u ω))) /
        (1 : ℝ) ^ 2| ≤
      1 * (2 * (1 : ℝ) + 3 * Real.log (1 / (1 / 10 : ℝ))) ^ 3 / 3} ⊆
      {ω | 1 ≤ |u ω 0|}ᶜ := by
    intro ω hω hge
    simp only [Set.mem_ofPred_eq] at hω hge
    rw [unscaledCounterexample_err_at_zero] at hω
    have hpow : (1 : ℝ) ≤ |u ω 0| ^ 3 := one_le_pow₀ hge
    have hrhs := unscaled_rhs_lt_two_thousand
    linarith
  let u0' : Ω → ℝ := hlaw.aemeasurable.mk (fun ω ↦ u ω 0)
  have hu0'_ae : (fun ω ↦ u ω 0) =ᵐ[P] u0' := hlaw.aemeasurable.ae_eq_mk
  have hmeas_u0' : MeasurableSet {ω | 1 ≤ |u0' ω|} :=
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp hlaw.aemeasurable.measurable_mk)
  have hae_set : {ω | 1 ≤ |u ω 0|} =ᵐ[P] {ω | 1 ≤ |u0' ω|} := by
    filter_upwards [hu0'_ae] with ω hω
    simp [hω]
  have hae_compl : {ω | 1 ≤ |u ω 0|}ᶜ =ᵐ[P] {ω | 1 ≤ |u0' ω|}ᶜ := hae_set.compl
  have hcompl_real := measureReal_compl (μ := P) hmeas_u0'
  rw [probReal_univ] at hcompl_real
  calc
    P.real {ω |
      |(ContDiff.taylorRemainder2 unscaledCounterexampleFun 0 ((1 : ℝ) • u ω) +
          ContDiff.taylorRemainder2 unscaledCounterexampleFun 0 (-((1 : ℝ) • u ω))) /
        (1 : ℝ) ^ 2| ≤
      1 * (2 * (1 : ℝ) + 3 * Real.log (1 / (1 / 10 : ℝ))) ^ 3 / 3}
      ≤ P.real {ω | 1 ≤ |u ω 0|}ᶜ := measureReal_mono hdisj_compl
    _ = P.real {ω | 1 ≤ |u0' ω|}ᶜ := measureReal_congr hae_compl
    _ = 1 - P.real {ω | 1 ≤ |u0' ω|} := hcompl_real
    _ = 1 - P.real {ω | 1 ≤ |u ω 0|} := by rw [measureReal_congr hae_set]
    _ < 1 - (1 / 10 : ℝ) := by linarith

/-- Concrete instantiation of `prop_uAu_unscaled_counterexample` on the pushforward of the
one-dimensional standard Gaussian measure `gaussianReal 0 1` to `EuclideanSpace ℝ (Fin 1)`. -/
theorem prop_uAu_unscaled_counterexample_concrete :
    let emb : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
    let P : Measure (EuclideanSpace ℝ (Fin 1)) := (gaussianReal 0 1).map emb
    P.real {u |
      |(ContDiff.taylorRemainder2 unscaledCounterexampleFun 0 ((1 : ℝ) • u) +
          ContDiff.taylorRemainder2 unscaledCounterexampleFun 0 (-((1 : ℝ) • u))) /
        (1 : ℝ) ^ 2| ≤
      1 * (2 * (1 : ℝ) + 3 * Real.log (1 / (1 / 10 : ℝ))) ^ 3 / 3} < 1 - (1 / 10 : ℝ) := by
  intro emb P
  have hemb_meas : Measurable emb :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp
      (Measurable.of_eval fun _ ↦ measurable_id)
  have hP_prob : IsProbabilityMeasure P :=
    ⟨by rw [Measure.map_apply hemb_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hu : IsStdGaussianVec (fun (u : EuclideanSpace ℝ (Fin 1)) i ↦ u i) P := by
    rw [isStdGaussianVec_def]
    refine ⟨iIndepFun.of_subsingleton, fun i ↦ ?_⟩
    fin_cases i
    change HasLaw coordZeroCLM (gaussianReal 0 1) P
    refine ⟨coordZeroCLM.continuous.measurable.aemeasurable, ?_⟩
    rw [Measure.map_map coordZeroCLM.continuous.measurable hemb_meas]
    have hcomp : (coordZeroCLM : EuclideanSpace ℝ (Fin 1) → ℝ) ∘ emb = id := by
      ext t
      rfl
    rw [hcomp, Measure.map_id]
  exact @prop_uAu_unscaled_counterexample (EuclideanSpace ℝ (Fin 1)) _ P hP_prob id hu

end Papers.arxiv_2506_15360

end

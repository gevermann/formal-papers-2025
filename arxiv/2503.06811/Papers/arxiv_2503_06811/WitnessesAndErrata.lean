module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Messoud Efendiev, Vitali Vougalter, "On the
   well-posedness of a certain model with the bi-Laplacian appearing in the Mathematical
   Biology", arXiv:2503.06811, https://arxiv.org/abs/2503.06811. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.06811/README.md.
-/

public import Papers.arxiv_2503_06811.ParabolicTrace

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.MeasureTheory.Function.Lp.Product

/-!
# Intended-Domain Gaussian Witnesses and Global-`L²` Errata Counterexample

This module constructs concrete, smooth, non-degenerate intended-domain objects on `ℝ` satisfying
all kernel, regularity, initial-data, contraction, and Fourier-support hypotheses from Efendiev
and Vougalter (`arXiv:2503.06811`), together with a genuine-carrier counterexample showing that
literal substitution of `ℝ⁺ = (0, ∞)` into the global `L²` parabolic Sobolev definition
`(1.8)`–`(1.9)` fails to admit solutions under the paper's standing assumptions:

1. **Gaussian kernel and `H⁴(ℝ)` initial datum**:
   * `stdGaussian`: the standard real Gaussian `x ↦ exp (-x² / 2)`, realized via Schwartz decay
     as an element `gaussianKernel : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4` satisfying
     `KernelAssumptions gaussianKernel` and a nonzero initial datum `gaussianH4 : SpaceH4`.
   * `paperFourierReal_stdGaussian`, `paperFourierReal_gaussianKernel_ne_zero`: exact Fourier
     fixed-point formula and everywhere nonvanishing Fourier profile on `ℝ`.
2. **Nonlinear and constant-in-`u` Carathéodory reactions**:
   * `witnessReaction l`: `u x ↦ l * sin u * stdGaussian x + stdGaussian x`, satisfying
     `ReactionAssumptions (witnessReaction l) l l stdGaussian` and the positive-measure
     Fourier-support overlap condition for every `l > 0`.
   * `constGaussianReaction`: `(u, x) ↦ stdGaussian x`, satisfying
     `ReactionAssumptions constGaussianReaction 1 l stdGaussian` and the Fourier-support overlap
     condition for every `l > 0`.
   * `intended_domain_witness_check` and `exists_intended_domain_witness`: simultaneous joint
     satisfiability of all local and global well-posedness hypotheses on non-degenerate objects.
3. **Global-`L²(ℝ × (0, ∞))` Sobolev space and counterexample (`GlobalParabolicW142`)**:
   * `globalSpaceTimeMeasure` and `GlobalParabolicW142`: literal `W^{1,(4,2)}(ℝ × (0, ∞))`
     carrier obtained by replacing `[0, T]` with `(0, ∞)` in `(1.8)`–`(1.9)`.
   * `globalParabolicW142_nontrivial`: inhabitation of `GlobalParabolicW142` by `(x, t) ↦
     exp (-x² / 2) * exp (-t)`.
   * `errata_no_globalParabolicW142_solution`: simultaneous verification of all contraction and
     Fourier-support hypotheses at `a = 0`, `b = 0`, `T = 1`, `G = gaussianKernel`,
     `F = constGaussianReaction`, `u₀ = 0`, `l = (2 * kernelConst gaussianKernel * √5)⁻¹`,
     together with proofs that no `w : GlobalParabolicW142` satisfies the PDE `(1.1)` either
     `globalSpaceTimeMeasure`-a.e. or slicewise a.e. in `t ∈ (0, ∞)` and `x ∈ ℝ`.

## Source correspondence

* `main.tex`:
  * Assumption 1.1, `\label{ic}`: `gaussianKernel`, `kernelAssumptions_gaussianKernel`,
    `gaussianH4`, `gaussianH4_ne_zero`
  * Assumption 1.2, `\label{qlt}`: `witnessReaction`, `reactionAssumptions_witnessReaction`,
    `intended_domain_witness_check`, `exists_intended_domain_witness`
  * Corollary 1.4 (`main.tex:395-401`, `1062-1070`): `support_overlap_witnessReaction`,
    `constGaussianReaction`, `support_overlap_constGaussian`, `GlobalParabolicW142`,
    `errata_no_globalParabolicW142_solution`

## Formalization notes

* Corollary 1.4 (`main.tex:397-398`, `1065-1066`) states global
  well-posedness in `W^{1,(4,2)}(ℝ × ℝ⁺)`. Literally interpreting `W^{1,(4,2)}(ℝ × (0, ∞))` as
  requiring global `L²(ℝ × (0, ∞))` integrability (`GlobalParabolicW142`) fails under all
  assumptions of Theorem 1.3 and Corollary 1.4 when `G * F(0, ·) ≠ 0`, as established by
  `errata_no_globalParabolicW142_solution`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal NNReal SchwartzMap Topology

namespace Papers.arxiv_2503_06811

/-! ### Section 1: Standard Gaussian kernel, `H⁴(ℝ)` initial datum, and Fourier support -/

private def gaussianSchwartz : 𝓢(ℝ, ℝ) :=
  (SchwartzMap.gaussian (V := ℝ) (b := (1 / 2 : ℂ)) (by norm_num)).postcompCLM Complex.reCLM

/-- Standard real Gaussian `x ↦ exp (-x ^ 2 / 2)` on `ℝ`. -/
def stdGaussian (x : ℝ) : ℝ :=
  Real.exp (-x ^ 2 / 2)

/-- Definitional unfolding of `stdGaussian`. -/
theorem stdGaussian_def (x : ℝ) : stdGaussian x = Real.exp (-x ^ 2 / 2) := by
  unfold stdGaussian; rfl

/-- Evaluation formula for `stdGaussian`. -/
@[simp, grind =]
theorem stdGaussian_apply (x : ℝ) : stdGaussian x = Real.exp (-x ^ 2 / 2) := by
  unfold stdGaussian; rfl

private lemma gaussianSchwartz_apply (x : ℝ) : gaussianSchwartz x = stdGaussian x := by
  rw [gaussianSchwartz, SchwartzMap.postcompCLM_apply, SchwartzMap.gaussian_apply]
  have heq : -(1 / 2 : ℂ) * (‖x‖ : ℂ) ^ 2 = ((-x ^ 2 / 2 : ℝ) : ℂ) := by
    rw [Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs]
    push_cast
    ring
  rw [heq, ← Complex.ofReal_exp, Complex.reCLM_apply, Complex.ofReal_re, stdGaussian_def]

private lemma gaussianSchwartz_coe : (gaussianSchwartz : ℝ → ℝ) = stdGaussian :=
  funext gaussianSchwartz_apply

private lemma iteratedDeriv_gaussianSchwartz (i : ℕ) :
    iteratedDeriv i stdGaussian =
      (((SchwartzMap.derivCLM ℝ ℝ)^[i] gaussianSchwartz) : ℝ → ℝ) := by
  rw [← gaussianSchwartz_coe]
  induction i with
  | zero => simp
  | succ i ih =>
      ext x
      rw [iteratedDeriv_succ, Function.iterate_succ', Function.comp_apply,
        SchwartzMap.derivCLM_apply, ih]

/-- Smoothness of `stdGaussian` on `ℝ`. -/
theorem contDiff_stdGaussian : ContDiff ℝ ∞ stdGaussian := by
  rw [← gaussianSchwartz_coe]
  exact gaussianSchwartz.smooth'

/-- Continuity of `stdGaussian` on `ℝ`. -/
theorem continuous_stdGaussian : Continuous stdGaussian :=
  contDiff_stdGaussian.continuous

/-- Strict positivity of `stdGaussian` everywhere on `ℝ`. -/
theorem stdGaussian_pos (x : ℝ) : 0 < stdGaussian x := by
  rw [stdGaussian_def]
  exact Real.exp_pos _

/-- Nonnegativity of `stdGaussian` everywhere on `ℝ`. -/
theorem stdGaussian_nonneg (x : ℝ) : 0 ≤ stdGaussian x :=
  (stdGaussian_pos x).le

/-- Pointwise upper bound `stdGaussian x ≤ 1` for all `x : ℝ`. -/
theorem stdGaussian_le_one (x : ℝ) : stdGaussian x ≤ 1 := by
  rw [stdGaussian_def, Real.exp_le_one_iff]
  have hsq : 0 ≤ x ^ 2 := sq_nonneg x
  linarith

/-- Value of `stdGaussian` at `0`. -/
theorem stdGaussian_zero : stdGaussian 0 = 1 := by
  rw [stdGaussian_def]
  simp

/-- Every classical derivative of `stdGaussian` is Lebesgue integrable on `ℝ`. -/
theorem integrable_iteratedDeriv_stdGaussian (i : ℕ) :
    Integrable (iteratedDeriv i stdGaussian) (volume : Measure ℝ) := by
  rw [iteratedDeriv_gaussianSchwartz i]
  exact ((SchwartzMap.derivCLM ℝ ℝ)^[i] gaussianSchwartz).integrable

/-- Every classical derivative of `stdGaussian` belongs to `L²(ℝ; ℝ)`. -/
theorem memLp_iteratedDeriv_stdGaussian (i : ℕ) :
    MemLp (iteratedDeriv i stdGaussian) 2 (volume : Measure ℝ) := by
  rw [iteratedDeriv_gaussianSchwartz i]
  exact ((SchwartzMap.derivCLM ℝ ℝ)^[i] gaussianSchwartz).memLp 2 volume

/-- Integrability of `stdGaussian` on `ℝ`. -/
theorem integrable_stdGaussian : Integrable stdGaussian (volume : Measure ℝ) := by
  simpa only [iteratedDeriv_zero] using integrable_iteratedDeriv_stdGaussian 0

/-- Square-integrability of `stdGaussian` on `ℝ`. -/
theorem memLp_stdGaussian : MemLp stdGaussian 2 (volume : Measure ℝ) := by
  simpa only [iteratedDeriv_zero] using memLp_iteratedDeriv_stdGaussian 0

/-- Concrete Gaussian interaction kernel `G(x) = exp (-x ^ 2 / 2)` in `W^{4,1}(ℝ)`. -/
def gaussianKernel : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4 :=
  kernelOfContDiff (contDiff_stdGaussian.of_le (by decide)) fun i _ ↦
    integrable_iteratedDeriv_stdGaussian i

/-- Definitional unfolding of `gaussianKernel`. -/
theorem gaussianKernel_def :
    gaussianKernel =
      kernelOfContDiff (contDiff_stdGaussian.of_le (by decide)) fun i _ ↦
        integrable_iteratedDeriv_stdGaussian i := by
  unfold gaussianKernel; rfl

/-- Almost everywhere on `ℝ`, `kernelVal gaussianKernel` agrees with `stdGaussian`. -/
theorem kernelVal_gaussianKernel_ae : kernelVal gaussianKernel =ᵐ[volume] stdGaussian := by
  rw [gaussianKernel_def]
  exact kernelVal_kernelOfContDiff_ae _ _

/-- `gaussianKernel` satisfies the nontrivial kernel regularity assumptions. -/
theorem kernelAssumptions_gaussianKernel : KernelAssumptions gaussianKernel := by
  rw [gaussianKernel_def]
  exact kernelAssumptions_kernelOfContDiff _ _ (x₀ := 0)
    (by rw [stdGaussian_zero]; exact one_ne_zero)

/-- Concrete nonzero Gaussian initial datum `u₀(x) = exp (-x ^ 2 / 2)` in `H⁴(ℝ)`. -/
def gaussianH4 : SpaceH4 :=
  h4OfContDiff stdGaussian (contDiff_stdGaussian.of_le (by decide)) fun i _ ↦
    memLp_iteratedDeriv_stdGaussian i

/-- Definitional unfolding of `gaussianH4`. -/
theorem gaussianH4_def :
    gaussianH4 =
      h4OfContDiff stdGaussian (contDiff_stdGaussian.of_le (by decide)) fun i _ ↦
        memLp_iteratedDeriv_stdGaussian i := by
  unfold gaussianH4; rfl

/-- Almost everywhere on `ℝ`, `h4ValueLp gaussianH4` agrees with `stdGaussian`. -/
theorem coeFn_h4ValueLp_gaussianH4_ae :
    (h4ValueLp gaussianH4 : ℝ → ℝ) =ᵐ[volume] stdGaussian := by
  rw [gaussianH4_def]
  exact coeFn_h4ValueLp_h4OfContDiff_ae _ _ _

/-- The Gaussian initial datum `gaussianH4` is nonzero in `H⁴(ℝ)`. -/
theorem gaussianH4_ne_zero : gaussianH4 ≠ 0 := by
  intro hzero
  have hval0 : (h4ValueLp gaussianH4 : ℝ → ℝ) =ᵐ[volume] (0 : ℝ → ℝ) := by
    rw [hzero, h4ValueLp_zero]
    exact MeasureTheory.Lp.coeFn_zero ℝ 2 volume
  have hae : stdGaussian =ᵐ[volume] (0 : ℝ → ℝ) :=
    coeFn_h4ValueLp_gaussianH4_ae.symm.trans hval0
  have h0 := congrFun
    ((Continuous.ae_eq_iff_eq (volume : Measure ℝ) continuous_stdGaussian continuous_zero).mp hae) 0
  rw [Pi.zero_apply] at h0
  have hpos : 0 < stdGaussian 0 := stdGaussian_pos 0
  linarith

/-- Exact unitary angular-frequency Fourier transform of `stdGaussian`:
`paperFourierReal stdGaussian p = (Real.exp (-p ^ 2 / 2) : ℂ)`. -/
theorem paperFourierReal_stdGaussian (p : ℝ) :
    paperFourierReal stdGaussian p = (Real.exp (-p ^ 2 / 2) : ℂ) := by
  rw [paperFourierReal_def, paperFourier_def]
  have hfn : (fun x : ℝ ↦ (stdGaussian x : ℂ)) =
      fun x : ℝ ↦ Real.exp (-(x ^ 2) / 2) • (1 : ℂ) := by
    ext x
    rw [stdGaussian_def, Complex.real_smul, mul_one]
  rw [hfn, MeasureTheory.bochnerFourier_gaussian_real (1 : ℂ) p, Complex.real_smul, mul_one]

/-- `paperFourierReal stdGaussian p` is nonzero for every frequency `p ∈ ℝ`. -/
theorem paperFourierReal_stdGaussian_ne_zero (p : ℝ) :
    paperFourierReal stdGaussian p ≠ 0 := by
  rw [paperFourierReal_stdGaussian]
  exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)

/-- Exact unitary angular-frequency Fourier transform of `kernelVal gaussianKernel`. -/
theorem paperFourierReal_gaussianKernel (p : ℝ) :
    paperFourierReal (kernelVal gaussianKernel) p = (Real.exp (-p ^ 2 / 2) : ℂ) := by
  rw [paperFourierReal_eq_inv_sqrt_two_pi_mul_integral]
  have hint : ∫ x : ℝ, Complex.exp (-Complex.I * p * x) * (kernelVal gaussianKernel x : ℂ) =
      ∫ x : ℝ, Complex.exp (-Complex.I * p * x) * (stdGaussian x : ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [kernelVal_gaussianKernel_ae] with x hx
    rw [hx]
  rw [hint, ← paperFourierReal_eq_inv_sqrt_two_pi_mul_integral, paperFourierReal_stdGaussian]

/-- The Fourier transform `paperFourierReal (kernelVal gaussianKernel)` vanishes nowhere on `ℝ`. -/
theorem paperFourierReal_gaussianKernel_ne_zero :
    ∀ p : ℝ, paperFourierReal (kernelVal gaussianKernel) p ≠ 0 := by
  intro p
  rw [paperFourierReal_gaussianKernel]
  exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)

/-! ### Section 2: Nonlinear and constant-in-`u` Carathéodory reactions and joint witnesses -/

private lemma support_overlap_of_reaction_zero {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ}
    (hF : ReactionAssumptions F k l h) (h0 : ∀ x : ℝ, F 0 x = stdGaussian x) :
    volume
      (Function.support (realFourierLp (reactionSuperpositionLp hF 0)) ∩
        Function.support (paperFourierReal (kernelVal gaussianKernel))) ≠ 0 := by
  have hae_sup : (reactionSuperpositionLp hF 0 : ℝ → ℝ) =ᵐ[volume] stdGaussian := by
    filter_upwards [coeFn_reactionSuperpositionLp hF 0,
      MeasureTheory.Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx hzx
    rw [hx, hzx, Pi.zero_apply, h0 x]
  have hlp_eq : reactionSuperpositionLp hF 0 = memLp_stdGaussian.toLp stdGaussian :=
    MeasureTheory.Lp.ext (hae_sup.trans memLp_stdGaussian.coeFn_toLp.symm)
  have hfour_ae :
      (realFourierLp (reactionSuperpositionLp hF 0) : ℝ → ℂ) =ᵐ[volume]
        paperFourierReal stdGaussian := by
    rw [hlp_eq, realFourierLp_def]
    exact ae_eq_paperFourierLp_realToComplexLp_of_integrable integrable_stdGaussian
      memLp_stdGaussian
  intro hnull
  have hcompl :
      ({p : ℝ |
          ¬ p ∉ Function.support (realFourierLp (reactionSuperpositionLp hF 0)) ∩
            Function.support (paperFourierReal (kernelVal gaussianKernel))}) =
        Function.support (realFourierLp (reactionSuperpositionLp hF 0)) ∩
          Function.support (paperFourierReal (kernelVal gaussianKernel)) := by
    ext p; simp
  have hnot_mem :
      ∀ᵐ p ∂(volume : Measure ℝ),
        p ∉ Function.support (realFourierLp (reactionSuperpositionLp hF 0)) ∩
          Function.support (paperFourierReal (kernelVal gaussianKernel)) := by
    rw [ae_iff, hcompl]
    exact hnull
  have hae_false : ∀ᵐ p ∂(volume : Measure ℝ), False := by
    filter_upwards [hfour_ae, hnot_mem] with p hp hnot
    apply hnot
    refine ⟨?_, ?_⟩
    · rw [Function.mem_support, hp]
      exact paperFourierReal_stdGaussian_ne_zero p
    · rw [Function.mem_support]
      exact paperFourierReal_gaussianKernel_ne_zero p
  have huniv0 : (volume : Measure ℝ) Set.univ = 0 := by
    have hcomp : ({p : ℝ | False}ᶜ : Set ℝ) = Set.univ := by ext p; simp
    rw [← hcomp]
    exact ae_iff.mp hae_false
  have hIcc0 : (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1) = 0 :=
    measure_mono_null (Set.subset_univ _) huniv0
  rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one] at hIcc0
  exact one_ne_zero hIcc0

/-- Concrete nonlinear Carathéodory reaction `F(u, x) = l * sin u * stdGaussian x + stdGaussian x`
with `F(0, x) = stdGaussian x` and uniform Lipschitz constant `l`. -/
def witnessReaction (l : ℝ) (u x : ℝ) : ℝ :=
  l * Real.sin u * stdGaussian x + stdGaussian x

/-- Definitional unfolding of `witnessReaction`. -/
theorem witnessReaction_def (l u x : ℝ) :
    witnessReaction l u x = l * Real.sin u * stdGaussian x + stdGaussian x := by
  unfold witnessReaction; rfl

/-- Evaluation formula for `witnessReaction`. -/
@[simp, grind =]
theorem witnessReaction_apply (l u x : ℝ) :
    witnessReaction l u x = l * Real.sin u * stdGaussian x + stdGaussian x := by
  unfold witnessReaction; rfl

/-- For every `l > 0`, `witnessReaction l` satisfies the Carathéodory measurability, linear
growth, and uniform Lipschitz assumptions with `k = l`, Lipschitz constant `l`, and
`h = stdGaussian`. -/
theorem reactionAssumptions_witnessReaction {l : ℝ} (hl : 0 < l) :
    ReactionAssumptions (witnessReaction l) l l stdGaussian where
  k_pos := hl
  l_pos := hl
  h_nonneg := stdGaussian_nonneg
  h_memLp := memLp_stdGaussian
  caratheodory_meas := fun u ↦ by
    have hcont : Continuous (fun x : ℝ ↦ witnessReaction l u x) := by
      simp only [witnessReaction_def]
      exact ((continuous_const.mul continuous_stdGaussian).add continuous_stdGaussian)
    exact hcont.aestronglyMeasurable
  growth_bound := fun u x ↦ by
    rw [witnessReaction_def]
    have htri : |l * Real.sin u * stdGaussian x + stdGaussian x| ≤
        |l * Real.sin u * stdGaussian x| + |stdGaussian x| := abs_add_le _ _
    have h1 : |l * Real.sin u * stdGaussian x| ≤ l * |u| := by
      rw [abs_mul, abs_mul, abs_of_pos hl, abs_of_nonneg (stdGaussian_nonneg x)]
      calc l * |Real.sin u| * stdGaussian x
          ≤ l * |u| * stdGaussian x :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs hl.le)
              (stdGaussian_nonneg x)
        _ ≤ l * |u| * 1 :=
            mul_le_mul_of_nonneg_left (stdGaussian_le_one x)
              (mul_nonneg hl.le (abs_nonneg u))
        _ = l * |u| := mul_one _
    have h2 : |stdGaussian x| = stdGaussian x := abs_of_nonneg (stdGaussian_nonneg x)
    linarith
  lipschitz_bound := fun u₁ u₂ x ↦ by
    rw [witnessReaction_def, witnessReaction_def]
    have hsub : l * Real.sin u₁ * stdGaussian x + stdGaussian x -
        (l * Real.sin u₂ * stdGaussian x + stdGaussian x) =
        l * (Real.sin u₁ - Real.sin u₂) * stdGaussian x := by ring
    have hsin : |Real.sin u₁ - Real.sin u₂| ≤ |u₁ - u₂| := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
        Real.lipschitzWith_sin.dist_le_mul u₁ u₂
    rw [hsub, abs_mul, abs_mul, abs_of_pos hl, abs_of_nonneg (stdGaussian_nonneg x)]
    calc l * |Real.sin u₁ - Real.sin u₂| * stdGaussian x
        ≤ l * |u₁ - u₂| * stdGaussian x :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsin hl.le) (stdGaussian_nonneg x)
      _ ≤ l * |u₁ - u₂| * 1 :=
          mul_le_mul_of_nonneg_left (stdGaussian_le_one x)
            (mul_nonneg hl.le (abs_nonneg _))
      _ = l * |u₁ - u₂| := mul_one _

/-- For every `l > 0`, the Fourier transforms of `witnessReaction l 0` and
`kernelVal gaussianKernel` have positive-measure support intersection on `ℝ`. -/
theorem support_overlap_witnessReaction {l : ℝ} (hl : 0 < l) :
    volume
      (Function.support
          (realFourierLp (reactionSuperpositionLp (reactionAssumptions_witnessReaction hl) 0)) ∩
        Function.support (paperFourierReal (kernelVal gaussianKernel))) ≠ 0 :=
  support_overlap_of_reaction_zero (reactionAssumptions_witnessReaction hl) fun x ↦ by simp

/-- Constant-in-`u` Gaussian reaction `(u, x) ↦ stdGaussian x`. -/
def constGaussianReaction (_u x : ℝ) : ℝ :=
  stdGaussian x

/-- Definitional unfolding of `constGaussianReaction`. -/
theorem constGaussianReaction_def (u x : ℝ) :
    constGaussianReaction u x = stdGaussian x := by
  unfold constGaussianReaction; rfl

/-- Evaluation formula for `constGaussianReaction`. -/
@[simp, grind =]
theorem constGaussianReaction_apply (u x : ℝ) :
    constGaussianReaction u x = stdGaussian x := by
  unfold constGaussianReaction; rfl

/-- For every `l > 0`, `constGaussianReaction` satisfies the Carathéodory reaction assumptions
with growth constant `1`, Lipschitz constant `l`, and `h = stdGaussian`. -/
theorem reactionAssumptions_constGaussian {l : ℝ} (hl : 0 < l) :
    ReactionAssumptions constGaussianReaction 1 l stdGaussian where
  k_pos := one_pos
  l_pos := hl
  h_nonneg := stdGaussian_nonneg
  h_memLp := memLp_stdGaussian
  caratheodory_meas := fun _ ↦ by
    simpa only [constGaussianReaction_def] using continuous_stdGaussian.aestronglyMeasurable
  growth_bound := fun u x ↦ by
    rw [constGaussianReaction_def, abs_of_nonneg (stdGaussian_nonneg x), one_mul]
    linarith [abs_nonneg u]
  lipschitz_bound := fun u₁ u₂ x ↦ by
    rw [constGaussianReaction_def, constGaussianReaction_def, sub_self, abs_zero]
    exact mul_nonneg hl.le (abs_nonneg _)

/-- For every `l > 0`, the Fourier transforms of `constGaussianReaction 0` and
`kernelVal gaussianKernel` have positive-measure support intersection on `ℝ`. -/
theorem support_overlap_constGaussian {l : ℝ} (hl : 0 < l) :
    volume
      (Function.support
          (realFourierLp (reactionSuperpositionLp (reactionAssumptions_constGaussian hl) 0)) ∩
        Function.support (paperFourierReal (kernelVal gaussianKernel))) ≠ 0 :=
  support_overlap_of_reaction_zero (reactionAssumptions_constGaussian hl) fun _ ↦
    constGaussianReaction_def 0 _

/-- Concrete Lipschitz constant `(2 * kernelConst gaussianKernel * √5)⁻¹` used at
`a = 0`, `b = 0`, `T = 1` to achieve contraction factor `1 / 2 < 1`. -/
def errataLipschitzConst : ℝ :=
  (2 * kernelConst gaussianKernel * Real.sqrt 5)⁻¹

/-- Definitional unfolding of `errataLipschitzConst`. -/
theorem errataLipschitzConst_def :
    errataLipschitzConst = (2 * kernelConst gaussianKernel * Real.sqrt 5)⁻¹ := by
  unfold errataLipschitzConst; rfl

/-- Strict positivity of `errataLipschitzConst`. -/
theorem errataLipschitzConst_pos : 0 < errataLipschitzConst := by
  rw [errataLipschitzConst_def]
  have hg : 0 < kernelConst gaussianKernel := kernelConst_pos kernelAssumptions_gaussianKernel
  positivity

/-- At `a = 0`, `b = 0`, `T = 1`, `G = gaussianKernel`, and `l = errataLipschitzConst`, the
contraction factor equals `1 / 2 < 1`. -/
theorem errataLipschitzConst_contraction :
    kernelConst gaussianKernel * errataLipschitzConst *
      Real.sqrt (1 ^ 2 * Real.exp (2 * 0 * 1) * (1 + 2 * (0 + |(0 : ℝ)| + 1) ^ 2) + 2) < 1 := by
  rw [errataLipschitzConst_def]
  have hg : 0 < kernelConst gaussianKernel := kernelConst_pos kernelAssumptions_gaussianKernel
  have h5 : (1 ^ 2 * Real.exp (2 * 0 * 1) * (1 + 2 * (0 + |(0 : ℝ)| + 1) ^ 2) + 2 : ℝ) = 5 := by
    norm_num
  have hsq5 : (Real.sqrt 5 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [h5]
  have hval : kernelConst gaussianKernel * (2 * kernelConst gaussianKernel * Real.sqrt 5)⁻¹ *
      Real.sqrt 5 = 1 / 2 := by
    field_simp [hg.ne', hsq5]
  linarith

/-- Joint intended-domain non-vacuity check: `gaussianH4 ≠ 0`, `gaussianKernel`, and
`witnessReaction errataLipschitzConst` simultaneously satisfy all kernel regularity, nonlinear
Carathéodory reaction, contraction, and Fourier-support overlap hypotheses at
`a = 0`, `b = 0`, `T = 1`. -/
theorem intended_domain_witness_check :
    gaussianH4 ≠ 0 ∧
      KernelAssumptions gaussianKernel ∧
      ReactionAssumptions (witnessReaction errataLipschitzConst)
        errataLipschitzConst errataLipschitzConst stdGaussian ∧
      kernelConst gaussianKernel * errataLipschitzConst *
        Real.sqrt (1 ^ 2 * Real.exp (2 * 0 * 1) * (1 + 2 * (0 + |(0 : ℝ)| + 1) ^ 2) + 2) < 1 ∧
      volume
        (Function.support
            (realFourierLp
              (reactionSuperpositionLp
                (reactionAssumptions_witnessReaction errataLipschitzConst_pos) 0)) ∩
          Function.support (paperFourierReal (kernelVal gaussianKernel))) ≠ 0 :=
  ⟨gaussianH4_ne_zero, kernelAssumptions_gaussianKernel,
    reactionAssumptions_witnessReaction errataLipschitzConst_pos,
    errataLipschitzConst_contraction,
    support_overlap_witnessReaction errataLipschitzConst_pos⟩

/-- For arbitrary parameters `a, b : ℝ` and `0 < T`, choosing a small Lipschitz constant `l > 0`
makes `gaussianH4`, `gaussianKernel`, and `witnessReaction l` satisfy all kernel, Carathéodory
reaction, contraction, and Fourier-support overlap hypotheses simultaneously. -/
theorem exists_intended_domain_witness (a b : ℝ) {T : ℝ} (hT : 0 < T) :
    ∃ l : ℝ, ∃ hl : 0 < l,
      gaussianH4 ≠ 0 ∧
        KernelAssumptions gaussianKernel ∧
        ReactionAssumptions (witnessReaction l) l l stdGaussian ∧
        kernelConst gaussianKernel * l *
          Real.sqrt (T ^ 2 * Real.exp (2 * a * T) * (1 + 2 * (a + |b| + 1) ^ 2) + 2) < 1 ∧
        volume
          (Function.support
              (realFourierLp (reactionSuperpositionLp (reactionAssumptions_witnessReaction hl) 0)) ∩
            Function.support (paperFourierReal (kernelVal gaussianKernel))) ≠ 0 := by
  let S : ℝ := Real.sqrt (T ^ 2 * Real.exp (2 * a * T) * (1 + 2 * (a + |b| + 1) ^ 2) + 2)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hg : 0 < kernelConst gaussianKernel := kernelConst_pos kernelAssumptions_gaussianKernel
  let l : ℝ := (2 * kernelConst gaussianKernel * S)⁻¹
  have hl : 0 < l := by positivity
  refine ⟨l, hl, gaussianH4_ne_zero, kernelAssumptions_gaussianKernel,
    reactionAssumptions_witnessReaction hl, ?_, support_overlap_witnessReaction hl⟩
  have hval : kernelConst gaussianKernel * l * S = 1 / 2 := by
    dsimp only [l]
    field_simp [hg.ne', hS_pos.ne']
  change kernelConst gaussianKernel * l * S < 1
  linarith

/-! ### Section 3: Global `W^{1,(4,2)}(ℝ × (0, ∞))` carrier and errata counterexample -/

/-- Global space-time product measure `dx ⊗ dt` on `ℝ × (0, ∞)`. -/
def globalSpaceTimeMeasure : Measure (ℝ × ℝ) :=
  (volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Set.Ioi 0))

/-- Definitional unfolding of `globalSpaceTimeMeasure`. -/
theorem globalSpaceTimeMeasure_def :
    globalSpaceTimeMeasure =
      (volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Set.Ioi 0)) := by
  unfold globalSpaceTimeMeasure; rfl

private instance instSigmaFiniteGlobalSpaceTimeMeasure :
    SigmaFinite globalSpaceTimeMeasure := by
  rw [globalSpaceTimeMeasure_def]
  infer_instance

/-- Literal global `L²(ℝ × (0, ∞))` parabolic Sobolev space `W^{1,(4,2)}(ℝ × (0, ∞))` obtained
by replacing `[0, T]` with `(0, ∞)` in `(1.8)`–`(1.9)`. -/
@[ext]
structure GlobalParabolicW142 : Type where
  /-- The `L²(ℝ × (0, ∞))` value component. -/
  val : MeasureTheory.Lp ℝ 2 globalSpaceTimeMeasure
  /-- The fourth-order spatial weak derivative `∂_x^4 u ∈ L²(ℝ × (0, ∞))`. -/
  dx4 : MeasureTheory.Lp ℝ 2 globalSpaceTimeMeasure
  /-- The first-order temporal weak derivative `∂_t u ∈ L²(ℝ × (0, ∞))`. -/
  dt : MeasureTheory.Lp ℝ 2 globalSpaceTimeMeasure
  /-- Distributional fourth-order spatial weak derivative identity against smooth compactly
  supported test functions in `ℝ × (0, ∞)`. -/
  hasWeakDx4 : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ Set.univ ×ˢ Set.Ioi 0 →
    ∫ z, val z * iteratedDeriv 4 (fun x ↦ φ (x, z.2)) z.1 ∂globalSpaceTimeMeasure =
      ∫ z, dx4 z * φ z ∂globalSpaceTimeMeasure
  /-- Distributional first-order temporal weak derivative identity against smooth compactly
  supported test functions in `ℝ × (0, ∞)`. -/
  hasWeakDt : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ Set.univ ×ˢ Set.Ioi 0 →
    ∫ z, val z * deriv (fun t ↦ φ (z.1, t)) z.2 ∂globalSpaceTimeMeasure =
      -∫ z, dt z * φ z ∂globalSpaceTimeMeasure

private lemma memLp_exp_neg_Ioi :
    MemLp (fun t : ℝ ↦ Real.exp (-t)) 2 ((volume : Measure ℝ).restrict (Set.Ioi 0)) := by
  refine (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr ?_
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-2 * t)) (Set.Ioi 0) (volume : Measure ℝ) :=
    integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0
  refine hint.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
  exact congrArg Real.exp (by push_cast; ring)

private lemma schwartz_mul_iteratedDeriv_four (f g : 𝓢(ℝ, ℝ)) :
    ∫ x : ℝ, f x * iteratedDeriv 4 (g : ℝ → ℝ) x =
      ∫ x : ℝ, iteratedDeriv 4 (f : ℝ → ℝ) x * g x := by
  let D := SchwartzMap.derivCLM ℝ ℝ
  have hstep : ∀ u v : 𝓢(ℝ, ℝ),
      ∫ x : ℝ, u x * deriv (v : ℝ → ℝ) x = -∫ x : ℝ, (D u) x * v x := by
    intro u v
    rw [SchwartzMap.integral_mul_deriv_eq_neg_deriv_mul u v]
    rfl
  have hd : ∀ (k : ℕ) (u : 𝓢(ℝ, ℝ)),
      ((D^[k] u : 𝓢(ℝ, ℝ)) : ℝ → ℝ) = iteratedDeriv k (u : ℝ → ℝ) := by
    intro k u
    induction k with
    | zero => simp
    | succ k ih =>
        ext x
        rw [Function.iterate_succ', Function.comp_apply, SchwartzMap.derivCLM_apply, ih,
          iteratedDeriv_succ]
  let f1 := D f
  let f2 := D f1
  let f3 := D f2
  let f4 := D f3
  let g1 := D g
  let g2 := D g1
  let g3 := D g2
  have hg4 : iteratedDeriv 4 (g : ℝ → ℝ) = deriv (g3 : ℝ → ℝ) := by
    have h3 : (g3 : ℝ → ℝ) = iteratedDeriv 3 (g : ℝ → ℝ) := hd 3 g
    rw [h3, iteratedDeriv_succ]
  have hg3 : (g3 : ℝ → ℝ) = deriv (g2 : ℝ → ℝ) := funext (SchwartzMap.derivCLM_apply ℝ g2)
  have hg2 : (g2 : ℝ → ℝ) = deriv (g1 : ℝ → ℝ) := funext (SchwartzMap.derivCLM_apply ℝ g1)
  have hg1 : (g1 : ℝ → ℝ) = deriv (g : ℝ → ℝ) := funext (SchwartzMap.derivCLM_apply ℝ g)
  have hf4 : (f4 : ℝ → ℝ) = iteratedDeriv 4 (f : ℝ → ℝ) := hd 4 f
  calc ∫ x : ℝ, f x * iteratedDeriv 4 (g : ℝ → ℝ) x
      = ∫ x : ℝ, f x * deriv (g3 : ℝ → ℝ) x := by rw [hg4]
    _ = -∫ x : ℝ, f1 x * g3 x := hstep f g3
    _ = -∫ x : ℝ, f1 x * deriv (g2 : ℝ → ℝ) x := by rw [hg3]
    _ = -(-∫ x : ℝ, f2 x * g2 x) := by rw [hstep f1 g2]
    _ = ∫ x : ℝ, f2 x * deriv (g1 : ℝ → ℝ) x := by rw [neg_neg, hg2]
    _ = -∫ x : ℝ, f3 x * g1 x := hstep f2 g1
    _ = -∫ x : ℝ, f3 x * deriv (g : ℝ → ℝ) x := by rw [hg1]
    _ = -(-∫ x : ℝ, f4 x * g x) := by rw [hstep f3 g]
    _ = ∫ x : ℝ, iteratedDeriv 4 (f : ℝ → ℝ) x * g x := by rw [neg_neg, hf4]

private lemma globalSpaceTimeMeasure_le_volume :
    globalSpaceTimeMeasure ≤ (volume : Measure (ℝ × ℝ)) := by
  rw [globalSpaceTimeMeasure_def, Measure.volume_eq_prod]
  exact Measure.prod_mono le_rfl Measure.restrict_le_self

private lemma integrable_global_prod_compact {F : ℝ × ℝ → ℝ}
    (hF : Continuous F) (hFc : HasCompactSupport F) :
    Integrable F globalSpaceTimeMeasure := by
  have hfin : IsFiniteMeasureOnCompacts globalSpaceTimeMeasure :=
    ⟨fun K hK ↦ lt_of_le_of_lt (globalSpaceTimeMeasure_le_volume K) hK.measure_lt_top⟩
  exact hF.integrable_of_hasCompactSupport hFc

private lemma iteratedDeriv_fst_eq_iteratedFDeriv {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (n : ℕ) (x t : ℝ) :
    iteratedDeriv n (fun s ↦ φ (s, t)) x =
      iteratedFDeriv ℝ n φ (x, t) (fun _ ↦ (1, 0)) := by
  induction n generalizing x with
  | zero => simp [iteratedDeriv_zero, iteratedFDeriv_zero_apply]
  | succ n ih =>
      rw [iteratedDeriv_succ]
      have hf : (fun s ↦ iteratedDeriv n (fun u ↦ φ (u, t)) s) =
          fun s ↦ iteratedFDeriv ℝ n φ (s, t) (fun _ ↦ (1, 0)) := funext ih
      change deriv (fun s ↦ iteratedDeriv n (fun u ↦ φ (u, t)) s) x = _
      rw [hf]
      let mn : Fin n → ℝ × ℝ := fun _ ↦ (1, 0)
      have hd1 : DifferentiableAt ℝ (iteratedFDeriv ℝ n φ) (x, t) :=
        hφ.differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top n) (x, t)
      have hd2 : HasFDerivAt (fun s : ℝ ↦ (s, t)) (ContinuousLinearMap.inl ℝ ℝ ℝ) x :=
        (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
      have hd3 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ ℝ × ℝ) ℝ mn).hasFDerivAt
        (x := iteratedFDeriv ℝ n φ (x, t))
      have hc := (hd3.comp x (hd1.hasFDerivAt.comp x hd2)).hasDerivAt.deriv
      exact hc.trans (by
        simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
          ContinuousLinearMap.inl_apply, iteratedFDeriv_succ_apply_left]; rfl)

/-- Non-triviality witness for `GlobalParabolicW142`: the decaying space-time Gaussian
`(x, t) ↦ stdGaussian x * exp (-t)` defines a nonzero element of `GlobalParabolicW142`. -/
theorem globalParabolicW142_nontrivial :
    ∃ w : GlobalParabolicW142, w.val ≠ 0 := by
  let uRep : ℝ × ℝ → ℝ := fun z ↦ stdGaussian z.1 * Real.exp (-z.2)
  let dx4Rep : ℝ × ℝ → ℝ := fun z ↦ iteratedDeriv 4 stdGaussian z.1 * Real.exp (-z.2)
  let dtRep : ℝ × ℝ → ℝ := fun z ↦ stdGaussian z.1 * (-Real.exp (-z.2))
  have hu_mem : MemLp uRep 2 globalSpaceTimeMeasure := by
    rw [globalSpaceTimeMeasure_def]
    exact MeasureTheory.MemLp.mul_prod memLp_stdGaussian memLp_exp_neg_Ioi
  have hdx4_mem : MemLp dx4Rep 2 globalSpaceTimeMeasure := by
    rw [globalSpaceTimeMeasure_def]
    exact MeasureTheory.MemLp.mul_prod (memLp_iteratedDeriv_stdGaussian 4) memLp_exp_neg_Ioi
  have hdt_mem : MemLp dtRep 2 globalSpaceTimeMeasure := by
    rw [globalSpaceTimeMeasure_def]
    exact MeasureTheory.MemLp.mul_prod memLp_stdGaussian (MeasureTheory.MemLp.neg memLp_exp_neg_Ioi)
  let w : GlobalParabolicW142 :=
    { val := hu_mem.toLp uRep
      dx4 := hdx4_mem.toLp dx4Rep
      dt := hdt_mem.toLp dtRep
      hasWeakDx4 := fun φ hφ hsupp _hsub ↦ by
        let fL : ℝ × ℝ → ℝ := fun z ↦
          uRep z * iteratedDeriv 4 (fun x ↦ φ (x, z.2)) z.1
        let fR : ℝ × ℝ → ℝ := fun z ↦ dx4Rep z * φ z
        have hL_ae : (fun z ↦ hu_mem.toLp uRep z *
            iteratedDeriv 4 (fun x ↦ φ (x, z.2)) z.1) =ᵐ[globalSpaceTimeMeasure] fL := by
          filter_upwards [hu_mem.coeFn_toLp] with z hz; rw [hz]
        have hR_ae : (fun z ↦ hdx4_mem.toLp dx4Rep z * φ z) =ᵐ[globalSpaceTimeMeasure] fR := by
          filter_upwards [hdx4_mem.coeFn_toLp] with z hz; rw [hz]
        let m4 : Fin 4 → ℝ × ℝ := fun _ ↦ (1, 0)
        have hfL_eq : fL = fun z : ℝ × ℝ ↦ uRep z * iteratedFDeriv ℝ 4 φ z m4 := by
          ext ⟨x, t⟩; dsimp only [fL, m4]; rw [iteratedDeriv_fst_eq_iteratedFDeriv hφ 4 x t]
        have hcontL : Continuous fL := by
          rw [hfL_eq]
          have hcont_u : Continuous uRep :=
            (continuous_stdGaussian.comp continuous_fst).mul
              (Real.continuous_exp.comp continuous_snd.neg)
          have hcont_d4 : Continuous (fun z : ℝ × ℝ ↦ iteratedFDeriv ℝ 4 φ z m4) :=
            (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 4 ↦ ℝ × ℝ) ℝ m4).continuous.comp
              ((hφ.of_le (by decide) : ContDiff ℝ 4 φ).continuous_iteratedFDeriv le_rfl)
          exact hcont_u.mul hcont_d4
        have hsuppL : HasCompactSupport fL := by
          rw [hfL_eq]
          exact ((hsupp.iteratedFDeriv (𝕜 := ℝ) 4).comp_left
            (g := fun A : ContinuousMultilinearMap ℝ _ ℝ ↦ A m4) rfl).mul_left
        have hcontR : Continuous fR :=
          ((((contDiff_stdGaussian.of_le (by decide) :
            ContDiff ℝ 4 stdGaussian).continuous_iteratedDeriv 4 le_rfl).comp
            continuous_fst).mul
            (Real.continuous_exp.comp continuous_snd.neg)).mul hφ.continuous
        have hL_int : Integrable fL globalSpaceTimeMeasure :=
          integrable_global_prod_compact hcontL hsuppL
        have hR_int : Integrable fR globalSpaceTimeMeasure :=
          integrable_global_prod_compact hcontR hsupp.mul_left
        rw [integral_congr_ae hL_ae, integral_congr_ae hR_ae]
        rw [globalSpaceTimeMeasure_def] at hL_int hR_int ⊢
        rw [integral_prod_symm fL hL_int, integral_prod_symm fR hR_int]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        let φt : ℝ → ℝ := fun x ↦ φ (x, t)
        have hφt_cd : ContDiff ℝ ∞ φt := hφ.comp (contDiff_id.prodMk contDiff_const)
        have hφt_supp : HasCompactSupport φt :=
          HasCompactSupport.of_support_subset_isCompact (hsupp.isCompact.image continuous_fst)
            fun x hx ↦ ⟨(x, t), subset_tsupport φ hx, rfl⟩
        let φS : 𝓢(ℝ, ℝ) := hφt_supp.toSchwartzMap hφt_cd
        have hφS_eq : (φS : ℝ → ℝ) = φt :=
          funext (HasCompactSupport.toSchwartzMap_toFun hφt_supp hφt_cd)
        have hpullL : (∫ x : ℝ, fL (x, t)) =
            Real.exp (-t) * ∫ x : ℝ, gaussianSchwartz x * iteratedDeriv 4 (φS : ℝ → ℝ) x := by
          rw [← integral_const_mul]
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          dsimp only [fL, uRep]
          rw [gaussianSchwartz_apply, hφS_eq]
          ring
        have hpullR : (∫ x : ℝ, fR (x, t)) =
            Real.exp (-t) * ∫ x : ℝ, iteratedDeriv 4 (gaussianSchwartz : ℝ → ℝ) x * φS x := by
          rw [← integral_const_mul]
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          dsimp only [fR, dx4Rep]
          rw [gaussianSchwartz_coe, hφS_eq]
          ring
        rw [hpullL, hpullR, schwartz_mul_iteratedDeriv_four gaussianSchwartz φS]
      hasWeakDt := fun φ hφ hsupp hsub ↦ by
        let fL : ℝ × ℝ → ℝ := fun z ↦ uRep z * deriv (fun t ↦ φ (z.1, t)) z.2
        let fR : ℝ × ℝ → ℝ := fun z ↦ dtRep z * φ z
        have hL_ae : (fun z ↦ hu_mem.toLp uRep z *
            deriv (fun t ↦ φ (z.1, t)) z.2) =ᵐ[globalSpaceTimeMeasure] fL := by
          filter_upwards [hu_mem.coeFn_toLp] with z hz; rw [hz]
        have hR_ae : (fun z ↦ hdt_mem.toLp dtRep z * φ z) =ᵐ[globalSpaceTimeMeasure] fR := by
          filter_upwards [hdt_mem.coeFn_toLp] with z hz; rw [hz]
        have hfL_eq : fL = fun z : ℝ × ℝ ↦ uRep z * fderiv ℝ φ z (0, 1) := by
          ext ⟨x, t⟩
          have hd1 : DifferentiableAt ℝ φ (x, t) :=
            (hφ.of_le (by exact_mod_cast le_top)).differentiable one_ne_zero (x, t)
          have hd2 : HasFDerivAt (fun s : ℝ ↦ (x, s)) (ContinuousLinearMap.inr ℝ ℝ ℝ) t :=
            (hasFDerivAt_const x t).prodMk (hasFDerivAt_id t)
          have hd := (hd1.hasFDerivAt.comp t hd2).hasDerivAt.deriv
          dsimp only [fL]
          simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.inr_apply] using congrArg (uRep (x, t) * ·) hd
        have hcontL : Continuous fL := by
          rw [hfL_eq]
          have hcont_u : Continuous uRep :=
            (continuous_stdGaussian.comp continuous_fst).mul
              (Real.continuous_exp.comp continuous_snd.neg)
          have hcont_dt : Continuous (fun z : ℝ × ℝ ↦ fderiv ℝ φ z (0, 1)) :=
            ((hφ.of_le (by exact_mod_cast le_top)).continuous_fderiv one_ne_zero).clm_apply
              continuous_const
          exact hcont_u.mul hcont_dt
        have hsuppL : HasCompactSupport fL := by
          rw [hfL_eq]
          exact ((hsupp.fderiv ℝ).comp_left
            (g := fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L (0, 1)) rfl).mul_left
        have hcontR : Continuous fR :=
          ((continuous_stdGaussian.comp continuous_fst).mul
            (Real.continuous_exp.comp continuous_snd.neg).neg).mul hφ.continuous
        have hL_int : Integrable fL globalSpaceTimeMeasure :=
          integrable_global_prod_compact hcontL hsuppL
        have hR_int : Integrable fR globalSpaceTimeMeasure :=
          integrable_global_prod_compact hcontR hsupp.mul_left
        rw [integral_congr_ae hL_ae, integral_congr_ae hR_ae]
        rw [globalSpaceTimeMeasure_def] at hL_int hR_int ⊢
        rw [integral_prod fL hL_int, integral_prod fR hR_int, ← integral_neg]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        let ψx : ℝ → ℝ := fun t ↦ φ (x, t)
        have hψx_cd : ContDiff ℝ ∞ ψx := hφ.comp (contDiff_const.prodMk contDiff_id)
        have hψx_supp : HasCompactSupport ψx :=
          HasCompactSupport.of_support_subset_isCompact (hsupp.isCompact.image continuous_snd)
            fun t ht ↦ ⟨(x, t), subset_tsupport φ ht, rfl⟩
        have hψx_tsupp : tsupport ψx ⊆ Set.Ioi 0 := by
          have hsub_tr : tsupport ψx ⊆ {t : ℝ | (x, t) ∈ tsupport φ} :=
            closure_minimal (fun t ht ↦ subset_tsupport φ ht)
              (isClosed_tsupport φ |>.preimage (continuous_const.prodMk continuous_id))
          exact fun t ht ↦ (hsub (hsub_tr ht)).2
        have hd_tsupp : tsupport (deriv ψx) ⊆ Set.Ioi 0 :=
          tsupport_deriv_subset.trans hψx_tsupp
        have hcomplL : ∀ t ∉ Set.Ioi 0, Real.exp (-t) * deriv ψx t = 0 := fun t ht ↦ by
          have h0 : deriv ψx t = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hd_tsupp hm)
          rw [h0, mul_zero]
        have hcomplR : ∀ t ∉ Set.Ioi 0, (-Real.exp (-t)) * ψx t = 0 := fun t ht ↦ by
          have h0 : ψx t = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hψx_tsupp hm)
          rw [h0, mul_zero]
        have hpullL : (∫ t in Set.Ioi 0, fL (x, t)) =
            stdGaussian x * ∫ t : ℝ, Real.exp (-t) * deriv ψx t := by
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcomplL, ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
          dsimp only [fL, uRep, ψx]
          ring
        have hpullR : -(∫ t in Set.Ioi 0, fR (x, t)) =
            stdGaussian x * (-∫ t : ℝ, (-Real.exp (-t)) * ψx t) := by
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcomplR, mul_neg,
            ← integral_const_mul]
          congr 1
          refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
          dsimp only [fR, dtRep, ψx]
          ring
        have hcont_exp : Continuous (fun t : ℝ ↦ Real.exp (-t)) := by fun_prop
        let expNeg : ℝ → ℝ := fun t ↦ Real.exp (-t)
        let expNeg' : ℝ → ℝ := fun t ↦ -Real.exp (-t)
        have hibp : ∫ t : ℝ, expNeg t * deriv ψx t = -∫ t : ℝ, expNeg' t * ψx t := by
          refine MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
            (u := expNeg) (u' := expNeg') (v := ψx) (v' := deriv ψx)
            (fun t _ ↦ ?_) (fun t _ ↦ ?_) ?_ ?_ ?_
          · simpa only [expNeg, expNeg', Function.comp_def, mul_neg, mul_one] using
              (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
          · exact ((hψx_cd.of_le (by exact_mod_cast le_top)).differentiable
              one_ne_zero t).hasDerivAt
          · exact (hcont_exp.mul (hψx_cd.continuous_deriv
              (by exact_mod_cast le_top))).integrable_of_hasCompactSupport hψx_supp.deriv.mul_left
          · exact (hcont_exp.neg.mul hψx_cd.continuous).integrable_of_hasCompactSupport
              hψx_supp.mul_left
          · exact (hcont_exp.mul hψx_cd.continuous).integrable_of_hasCompactSupport
              hψx_supp.mul_left
        rw [hpullL, hpullR]
        exact congrArg (stdGaussian x * ·) hibp }
  refine ⟨w, ?_⟩
  intro hzero
  have hval0 : (w.val : ℝ × ℝ → ℝ) =ᵐ[globalSpaceTimeMeasure] 0 := by
    rw [hzero]
    exact MeasureTheory.Lp.coeFn_zero ℝ 2 globalSpaceTimeMeasure
  have hae0 : uRep =ᵐ[globalSpaceTimeMeasure] 0 := hu_mem.coeFn_toLp.symm.trans hval0
  have hpos : 0 < globalSpaceTimeMeasure {z : ℝ × ℝ | uRep z ≠ 0} := by
    rw [globalSpaceTimeMeasure_def]
    have hsub : (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ⊆ {z : ℝ × ℝ | uRep z ≠ 0} := by
      intro z _
      rw [Set.mem_ofPred_eq]
      exact mul_ne_zero (stdGaussian_pos z.1).ne' (Real.exp_pos _).ne'
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Ioo,
      Set.Ioo_inter_Ioi, max_eq_left le_rfl]
    simp [Real.volume_Ioo]
  rw [Filter.EventuallyEq, ae_iff] at hae0
  exact hpos.ne' hae0

private lemma exp_neg_one_le_conv_gaussianKernel {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Real.exp (-1) ≤ ∫ y : ℝ, kernelVal gaussianKernel (x - y) * stdGaussian y := by
  have hsub_ae : (fun y : ℝ ↦ kernelVal gaussianKernel (x - y)) =ᵐ[volume]
      fun y : ℝ ↦ stdGaussian (x - y) :=
    (Measure.measurePreserving_sub_left (volume : Measure ℝ) x).quasiMeasurePreserving.ae_eq_comp
      kernelVal_gaussianKernel_ae
  have heq : ∫ y : ℝ, kernelVal gaussianKernel (x - y) * stdGaussian y =
      ∫ y : ℝ, stdGaussian (x - y) * stdGaussian y := by
    refine integral_congr_ae ?_
    filter_upwards [hsub_ae] with y hy
    rw [hy]
  rw [heq]
  have hint : Integrable (fun y : ℝ ↦ stdGaussian (x - y) * stdGaussian y) (volume : Measure ℝ) :=
    (memLp_stdGaussian.comp_measurePreserving
      (Measure.measurePreserving_sub_left volume x)).integrable_mul memLp_stdGaussian
  have hset : ∫ y in Set.Icc (0 : ℝ) 1, Real.exp (-1) ≤
      ∫ y in Set.Icc (0 : ℝ) 1, stdGaussian (x - y) * stdGaussian y := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      hint.integrableOn measurableSet_Icc fun y hy ↦ ?_
    rw [stdGaussian_def, stdGaussian_def, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hxy : |x - y| ≤ 1 :=
      abs_sub_le_iff.mpr ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩
    have hxy_sq : (x - y) ^ 2 ≤ 1 := by
      have := sq_le_sq' (by linarith [abs_nonneg (x - y)]) hxy
      simpa only [sq_abs, one_pow] using this
    have hy_sq : y ^ 2 ≤ 1 := by
      nlinarith [hy.1, hy.2]
    linarith
  have hconst : ∫ _y in Set.Icc (0 : ℝ) 1, Real.exp (-1) = Real.exp (-1) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_one, ENNReal.toReal_one, one_mul]
  have hmono : ∫ y in Set.Icc (0 : ℝ) 1, stdGaussian (x - y) * stdGaussian y ≤
      ∫ y : ℝ, stdGaussian (x - y) * stdGaussian y :=
    setIntegral_le_integral hint (.of_forall fun y ↦
      mul_nonneg (stdGaussian_nonneg _) (stdGaussian_nonneg _))
  linarith

private lemma errata_no_globalParabolicW142_spaceTime :
    ¬ ∃ w : GlobalParabolicW142,
      ∀ᵐ z ∂globalSpaceTimeMeasure,
        w.dt z = -w.dx4 z +
          ∫ y : ℝ, kernelVal gaussianKernel (z.1 - y) *
            constGaussianReaction (w.val (y, z.2)) y := by
  rintro ⟨w, hw⟩
  let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Ioi 0
  have hS_meas : MeasurableSet S := measurableSet_Icc.prod measurableSet_Ioi
  have hsq_int : IntegrableOn (fun z : ℝ × ℝ ↦ ‖(w.dt + w.dx4) z‖ ^ 2) S
      globalSpaceTimeMeasure :=
    (MeasureTheory.Lp.memLp (w.dt + w.dx4)).norm.integrable_sq.integrableOn
  have hbound : ∀ᵐ z ∂(globalSpaceTimeMeasure.restrict S),
      ‖Real.exp (-1) ^ 2‖ ≤ ‖(w.dt + w.dx4) z‖ ^ 2 := by
    filter_upwards [(MeasureTheory.Lp.coeFn_add w.dt w.dx4).filter_mono
        (ae_mono Measure.restrict_le_self),
      hw.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem hS_meas] with z hadd hpde hzS
    rw [hadd, Pi.add_apply, hpde]
    have hsum_eq : -w.dx4 z +
        (∫ y : ℝ, kernelVal gaussianKernel (z.1 - y) *
          constGaussianReaction (w.val (y, z.2)) y) + w.dx4 z =
        ∫ y : ℝ, kernelVal gaussianKernel (z.1 - y) * stdGaussian y := by
      simp only [constGaussianReaction_def]
      ring
    rw [hsum_eq]
    have hlow := exp_neg_one_le_conv_gaussianKernel hzS.1
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs,
      abs_of_pos (lt_of_lt_of_le (Real.exp_pos _) hlow)]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hlow 2
  have hconst_int : IntegrableOn (fun _ : ℝ × ℝ ↦ Real.exp (-1) ^ 2) S globalSpaceTimeMeasure :=
    hsq_int.mono' aestronglyMeasurable_const hbound
  have hconst_iff := (MeasureTheory.integrableOn_const_iff (C := Real.exp (-1) ^ 2)
    (s := S) (μ := globalSpaceTimeMeasure)).mp hconst_int
  rcases hconst_iff with h0 | hfin
  · have hpos : (0 : ℝ) < Real.exp (-1) ^ 2 := pow_pos (Real.exp_pos _) 2
    rw [eNorm_eq_zero] at h0
    exact hpos.ne' h0
  · have htop : globalSpaceTimeMeasure S = ⊤ := by
      rw [globalSpaceTimeMeasure_def, Measure.prod_prod,
        Measure.restrict_apply_self, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
        Real.volume_Ioi, one_mul]
    rw [htop] at hfin
    exact lt_irrefl ⊤ hfin

private lemma errata_no_globalParabolicW142_slice :
    ¬ ∃ w : GlobalParabolicW142,
      ∀ᵐ t ∂(volume : Measure ℝ).restrict (Set.Ioi 0), ∀ᵐ x ∂(volume : Measure ℝ),
        w.dt (x, t) = -w.dx4 (x, t) +
          ∫ y : ℝ, kernelVal gaussianKernel (x - y) *
            constGaussianReaction (w.val (y, t)) y := by
  rintro ⟨w, hw⟩
  let g := w.dt + w.dx4
  have hg_sq : Integrable (fun z : ℝ × ℝ ↦ ‖g z‖ ^ 2)
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Set.Ioi 0))) := by
    rw [← globalSpaceTimeMeasure_def]
    exact (MeasureTheory.Lp.memLp g).norm.integrable_sq
  have ht_int : Integrable (fun t : ℝ ↦ ∫ x : ℝ, ‖g (x, t)‖ ^ 2)
      ((volume : Measure ℝ).restrict (Set.Ioi 0)) :=
    hg_sq.integral_prod_right
  have hx_int : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioi 0)),
      Integrable (fun x : ℝ ↦ ‖g (x, t)‖ ^ 2) (volume : Measure ℝ) :=
    hg_sq.prod_left_ae
  have hadd_slice : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioi 0)),
      ∀ᵐ x ∂(volume : Measure ℝ), g (x, t) = w.dt (x, t) + w.dx4 (x, t) := by
    have hadd : (g : ℝ × ℝ → ℝ) =ᵐ[(volume : Measure ℝ).prod
        ((volume : Measure ℝ).restrict (Set.Ioi 0))] fun z ↦ w.dt z + w.dx4 z := by
      rw [← globalSpaceTimeMeasure_def]
      exact MeasureTheory.Lp.coeFn_add w.dt w.dx4
    exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hadd)
  have hbound_t : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioi 0)),
      ‖Real.exp (-1) ^ 2‖ ≤ ∫ x : ℝ, ‖g (x, t)‖ ^ 2 := by
    filter_upwards [hw, hx_int, hadd_slice] with t ht_pde ht_int ht_add
    have hset : ∫ x in Set.Icc (0 : ℝ) 1, Real.exp (-1) ^ 2 ≤
        ∫ x in Set.Icc (0 : ℝ) 1, ‖g (x, t)‖ ^ 2 := by
      refine setIntegral_mono_ae_restrict (integrableOn_const (hs := measure_Icc_lt_top.ne))
        ht_int.integrableOn ?_
      filter_upwards [ht_pde.filter_mono (ae_mono Measure.restrict_le_self),
        ht_add.filter_mono (ae_mono Measure.restrict_le_self),
        ae_restrict_mem measurableSet_Icc] with x hx_pde hx_add hx_mem
      rw [hx_add, hx_pde]
      have hsum_eq : -w.dx4 (x, t) +
          (∫ y : ℝ, kernelVal gaussianKernel (x - y) *
            constGaussianReaction (w.val (y, t)) y) + w.dx4 (x, t) =
          ∫ y : ℝ, kernelVal gaussianKernel (x - y) * stdGaussian y := by
        simp only [constGaussianReaction_def]
        ring
      rw [hsum_eq]
      have hlow := exp_neg_one_le_conv_gaussianKernel hx_mem
      rw [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le (Real.exp_pos _) hlow)]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hlow 2
    have hconst : ∫ _x in Set.Icc (0 : ℝ) 1, Real.exp (-1) ^ 2 = Real.exp (-1) ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, sub_zero,
        ENNReal.ofReal_one, ENNReal.toReal_one, one_mul]
    have hmono : ∫ x in Set.Icc (0 : ℝ) 1, ‖g (x, t)‖ ^ 2 ≤ ∫ x : ℝ, ‖g (x, t)‖ ^ 2 :=
      setIntegral_le_integral ht_int (.of_forall fun _ ↦ sq_nonneg _)
    have hge : Real.exp (-1) ^ 2 ≤ ∫ x : ℝ, ‖g (x, t)‖ ^ 2 := by linarith
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hge
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ Real.exp (-1) ^ 2) (Set.Ioi 0)
      (volume : Measure ℝ) :=
    ht_int.mono' aestronglyMeasurable_const hbound_t
  have hconst_iff := (MeasureTheory.integrableOn_const_iff (C := Real.exp (-1) ^ 2)
    (s := Set.Ioi (0 : ℝ)) (μ := (volume : Measure ℝ))).mp hconst_int
  rcases hconst_iff with h0 | hfin
  · have hpos : (0 : ℝ) < Real.exp (-1) ^ 2 := pow_pos (Real.exp_pos _) 2
    rw [eNorm_eq_zero] at h0
    exact hpos.ne' h0
  · rw [Real.volume_Ioi] at hfin
    exact lt_irrefl ⊤ hfin

/-- **Global-`L²` counterexample**: at `a = 0`, `b = 0`, `T = 1`, `G = gaussianKernel`,
`F = constGaussianReaction`, `u₀ = 0`, and `l = errataLipschitzConst`, all kernel, Carathéodory
reaction, contraction, and Fourier-support overlap hypotheses hold simultaneously, yet there does
not exist `w : GlobalParabolicW142` satisfying the nonlocal reaction-diffusion PDE on
`ℝ × (0, ∞)` either `globalSpaceTimeMeasure`-almost everywhere or slicewise almost everywhere. -/
theorem errata_no_globalParabolicW142_solution :
    0 < errataLipschitzConst ∧
      KernelAssumptions gaussianKernel ∧
      ReactionAssumptions constGaussianReaction 1 errataLipschitzConst stdGaussian ∧
      kernelConst gaussianKernel * errataLipschitzConst *
        Real.sqrt (1 ^ 2 * Real.exp (2 * 0 * 1) * (1 + 2 * (0 + |(0 : ℝ)| + 1) ^ 2) + 2) < 1 ∧
      volume
        (Function.support
            (realFourierLp
              (reactionSuperpositionLp
                (reactionAssumptions_constGaussian errataLipschitzConst_pos) 0)) ∩
          Function.support (paperFourierReal (kernelVal gaussianKernel))) ≠ 0 ∧
      (¬ ∃ w : GlobalParabolicW142,
        ∀ᵐ z ∂globalSpaceTimeMeasure,
          w.dt z = -w.dx4 z +
            ∫ y : ℝ, kernelVal gaussianKernel (z.1 - y) *
              constGaussianReaction (w.val (y, z.2)) y) ∧
      (¬ ∃ w : GlobalParabolicW142,
        ∀ᵐ t ∂(volume : Measure ℝ).restrict (Set.Ioi 0), ∀ᵐ x ∂(volume : Measure ℝ),
          w.dt (x, t) = -w.dx4 (x, t) +
            ∫ y : ℝ, kernelVal gaussianKernel (x - y) *
              constGaussianReaction (w.val (y, t)) y) :=
  ⟨errataLipschitzConst_pos, kernelAssumptions_gaussianKernel,
    reactionAssumptions_constGaussian errataLipschitzConst_pos,
    errataLipschitzConst_contraction,
    support_overlap_constGaussian errataLipschitzConst_pos,
    errata_no_globalParabolicW142_spaceTime,
    errata_no_globalParabolicW142_slice⟩

end Papers.arxiv_2503_06811

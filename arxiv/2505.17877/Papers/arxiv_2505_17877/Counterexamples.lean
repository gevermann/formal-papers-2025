module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Derrida, Shahar Lutati, Eliya
   Nachmani, "Toward Optimal ANC: Establishing Mutual Information Lower Bound", arXiv:2505.17877
   (v1), https://arxiv.org/abs/2505.17877v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.TimeSeries.FunctionalDependence
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2505_17877.InformationBound
public import Papers.arxiv_2505_17877.SupportBound
public import TauCeti.Probability.Distributions.Gaussian.Basic
public import TauCeti.Probability.Distributions.Gaussian.Moments

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.InfinitePi

/-!
# Stationary Ergodic Gaussian Counterexamples for ANC Bounds

This module constructs an explicit stationary ergodic i.i.d. bivariate Gaussian process carrier on
`ℤ → ℝ × ℝ` together with single-tap scaling and unit-delay LTI filters, and proves five formal
Case-2 counterexamples for `arXiv:2505.17877v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_17877.gaussianPairMeasure`,
  `Papers.arxiv_2505_17877.ergodic_intShift_gaussianPairMeasure`,
  `Papers.arxiv_2505_17877.fstGaussianProcess`,
  `Papers.arxiv_2505_17877.sndGaussianProcess`,
  `Papers.arxiv_2505_17877.sumGaussianProcess`: stationary ergodic i.i.d. bivariate Gaussian
  process carrier and exact mutual information $I(Z_1(n); Z_1(n) + Z_2(n)) = \frac{1}{2}\log(1 +
  v_1 / v_2)$.
- `Papers.arxiv_2505_17877.scaleTapFilter`, `Papers.arxiv_2505_17877.delayOneFilter`:
  single-tap scaling and unit-delay LTI filters.
- In `Papers.arxiv_2505_17877`:
  `exists_stationary_ergodic_gaussian_info_bound_counterexample_pos_entropy`,
  `exists_stationary_ergodic_gaussian_info_bound_counterexample_neg_entropy`,
  `exists_stationary_ergodic_gaussian_eq8_counterexample`,
  `exists_unified_nmseDB_counterexample_of_entropy_gt_half`,
  `exists_stationary_ergodic_gaussian_delay_mutualInfo_counterexample`:
  standard-Lean-axioms Case-2 counterexamples refuting literal Lemma 1 / Equation (2),
  Equation (8), and Theorem 2 / Equation (13).

## Source correspondence

Corresponds to `neurips_2025_arxiv.tex`, Section 4 (Lemma 1 /
Equation 2, lines 163–170; Equation 8, lines 234–238) and Section 6 (Theorem 2 / Equation 13,
lines 278–284).

## Formalization notes

All five theorems satisfy every standing assumption of `arXiv:2505.17877v1` (joint zero-mean WSS,
shift ergodicity, $\ell^1$-summability, and Gaussian marginals) and serve as formal Case-2
refutations (see `Papers/arxiv_2505_17877/README.md`, `## Refuted Key Results` and
`## Formalization Notes`).
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2505_17877

/-! ### 1. Stationary Ergodic i.i.d. Bivariate Gaussian Process Carrier -/

section GaussianPairCarrier

/-- Stationary ergodic i.i.d. bivariate Gaussian product measure on `ℤ → ℝ × ℝ` with independent
centered coordinates of variances `v₁` and `v₂`. -/
noncomputable def gaussianPairMeasure (v₁ v₂ : ℝ≥0) : Measure (ℤ → ℝ × ℝ) :=
  Measure.infinitePi fun _ : ℤ ↦ (gaussianReal 0 v₁).prod (gaussianReal 0 v₂)

/-- Definitional equality for `gaussianPairMeasure`. -/
lemma gaussianPairMeasure_def (v₁ v₂ : ℝ≥0) :
    gaussianPairMeasure v₁ v₂ =
      Measure.infinitePi fun _ : ℤ ↦ (gaussianReal 0 v₁).prod (gaussianReal 0 v₂) := by
  rfl

/-- `gaussianPairMeasure v₁ v₂` is a probability measure. -/
instance instIsProbabilityMeasureGaussianPairMeasure (v₁ v₂ : ℝ≥0) :
    IsProbabilityMeasure (gaussianPairMeasure v₁ v₂) := by
  rw [gaussianPairMeasure_def]
  infer_instance

/-- The two-sided shift `ProbabilityTheory.intShift (ℝ × ℝ)` is ergodic under
`gaussianPairMeasure v₁ v₂`. -/
theorem ergodic_intShift_gaussianPairMeasure (v₁ v₂ : ℝ≥0) :
    Ergodic (ProbabilityTheory.intShift (ℝ × ℝ)) (gaussianPairMeasure v₁ v₂) := by
  rw [gaussianPairMeasure_def]
  exact ProbabilityTheory.ergodic_intShift_infinitePi_const
    ((gaussianReal 0 v₁).prod (gaussianReal 0 v₂))

/-- First coordinate Gaussian process $Z_1(n, \omega) = \omega(n)_1$ on `ℤ → ℝ × ℝ`. -/
def fstGaussianProcess (n : ℤ) (ω : ℤ → ℝ × ℝ) : ℝ :=
  (ω n).1

/-- Definitional equality for `fstGaussianProcess`. -/
lemma fstGaussianProcess_def :
    fstGaussianProcess = fun (n : ℤ) (ω : ℤ → ℝ × ℝ) ↦ (ω n).1 := by
  rfl

/-- Pointwise evaluation of `fstGaussianProcess`. -/
@[simp, grind =]
lemma fstGaussianProcess_apply (n : ℤ) (ω : ℤ → ℝ × ℝ) :
    fstGaussianProcess n ω = (ω n).1 := by
  rfl

/-- Second coordinate Gaussian process $Z_2(n, \omega) = \omega(n)_2$ on `ℤ → ℝ × ℝ`. -/
def sndGaussianProcess (n : ℤ) (ω : ℤ → ℝ × ℝ) : ℝ :=
  (ω n).2

/-- Definitional equality for `sndGaussianProcess`. -/
lemma sndGaussianProcess_def :
    sndGaussianProcess = fun (n : ℤ) (ω : ℤ → ℝ × ℝ) ↦ (ω n).2 := by
  rfl

/-- Pointwise evaluation of `sndGaussianProcess`. -/
@[simp, grind =]
lemma sndGaussianProcess_apply (n : ℤ) (ω : ℤ → ℝ × ℝ) :
    sndGaussianProcess n ω = (ω n).2 := by
  rfl

/-- Sum Gaussian process $(Z_1 + Z_2)(n, \omega) = Z_1(n, \omega) + Z_2(n, \omega)$ on
`ℤ → ℝ × ℝ`. -/
def sumGaussianProcess (n : ℤ) (ω : ℤ → ℝ × ℝ) : ℝ :=
  fstGaussianProcess n ω + sndGaussianProcess n ω

/-- Definitional equality for `sumGaussianProcess`. -/
lemma sumGaussianProcess_def :
    sumGaussianProcess = fun (n : ℤ) (ω : ℤ → ℝ × ℝ) ↦
      fstGaussianProcess n ω + sndGaussianProcess n ω := by
  rfl

/-- Pointwise evaluation of `sumGaussianProcess`. -/
@[simp, grind =]
lemma sumGaussianProcess_apply (n : ℤ) (ω : ℤ → ℝ × ℝ) :
    sumGaussianProcess n ω = fstGaussianProcess n ω + sndGaussianProcess n ω := by
  rfl

@[fun_prop]
private lemma measurable_fstGaussianProcess (n : ℤ) : Measurable (fstGaussianProcess n) := by
  rw [fstGaussianProcess_def]; exact measurable_fst.comp (measurable_pi_apply n)

@[fun_prop]
private lemma measurable_sndGaussianProcess (n : ℤ) : Measurable (sndGaussianProcess n) := by
  rw [sndGaussianProcess_def]; exact measurable_snd.comp (measurable_pi_apply n)

@[fun_prop]
private lemma measurable_sumGaussianProcess (n : ℤ) : Measurable (sumGaussianProcess n) := by
  rw [sumGaussianProcess_def]
  exact (measurable_fstGaussianProcess n).add (measurable_sndGaussianProcess n)

private lemma indepFun_eval_comp_gaussianPairMeasure (v₁ v₂ : ℝ≥0) {n m : ℤ} (hnm : n ≠ m)
    {f g : ℝ × ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    (fun ω : ℤ → ℝ × ℝ ↦ f (ω n)) ⟂ᵢ[gaussianPairMeasure v₁ v₂] (fun ω ↦ g (ω m)) := by
  have hi := TauCeti.Probability.iIndepFun_eval_infinitePi
    (fun _ : ℤ ↦ (gaussianReal 0 v₁).prod (gaussianReal 0 v₂))
  rw [← gaussianPairMeasure_def] at hi
  exact (hi.indepFun hnm).comp hf hg

/-- Each coordinate `fstGaussianProcess n` has centered Gaussian law `gaussianReal 0 v₁` under
`gaussianPairMeasure v₁ v₂`. -/
theorem map_fstGaussianProcess (v₁ v₂ : ℝ≥0) (n : ℤ) :
    (gaussianPairMeasure v₁ v₂).map (fstGaussianProcess n) = gaussianReal 0 v₁ := by
  have heq : fstGaussianProcess n = Prod.fst ∘ (fun ω : ℤ → ℝ × ℝ ↦ ω n) := by ext ω; simp
  rw [heq, ← Measure.map_map measurable_fst (measurable_pi_apply n), gaussianPairMeasure_def,
    Measure.infinitePi_map_eval (fun _ : ℤ ↦ (gaussianReal 0 v₁).prod (gaussianReal 0 v₂)) n,
    Measure.map_fst_prod, measure_univ, one_smul]

/-- Each coordinate `sndGaussianProcess n` has centered Gaussian law `gaussianReal 0 v₂` under
`gaussianPairMeasure v₁ v₂`. -/
theorem map_sndGaussianProcess (v₁ v₂ : ℝ≥0) (n : ℤ) :
    (gaussianPairMeasure v₁ v₂).map (sndGaussianProcess n) = gaussianReal 0 v₂ := by
  have heq : sndGaussianProcess n = Prod.snd ∘ (fun ω : ℤ → ℝ × ℝ ↦ ω n) := by ext ω; simp
  rw [heq, ← Measure.map_map measurable_snd (measurable_pi_apply n), gaussianPairMeasure_def,
    Measure.infinitePi_map_eval (fun _ : ℤ ↦ (gaussianReal 0 v₁).prod (gaussianReal 0 v₂)) n,
    Measure.map_snd_prod, measure_univ, one_smul]

/-- For every pair of time indices `n, m : ℤ`, `fstGaussianProcess n` and `sndGaussianProcess m`
are independent under `gaussianPairMeasure v₁ v₂`. -/
theorem indepFun_fstGaussianProcess_sndGaussianProcess (v₁ v₂ : ℝ≥0) (n m : ℤ) :
    fstGaussianProcess n ⟂ᵢ[gaussianPairMeasure v₁ v₂] sndGaussianProcess m := by
  by_cases hnm : n = m
  · subst hnm
    rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_fstGaussianProcess n).aemeasurable
      (measurable_sndGaussianProcess n).aemeasurable, map_fstGaussianProcess,
        map_sndGaussianProcess]
    have hpair : (fun ω : ℤ → ℝ × ℝ ↦ (fstGaussianProcess n ω, sndGaussianProcess n ω)) =
        fun ω ↦ ω n := by ext ω <;> simp
    rw [hpair, gaussianPairMeasure_def,
      Measure.infinitePi_map_eval (fun _ : ℤ ↦ (gaussianReal 0 v₁).prod (gaussianReal 0 v₂)) n]
  · exact indepFun_eval_comp_gaussianPairMeasure v₁ v₂ hnm measurable_fst measurable_snd

/-- Each coordinate `sumGaussianProcess n = Z₁(n) + Z₂(n)` has centered Gaussian law
`gaussianReal 0 (v₁ + v₂)` under `gaussianPairMeasure v₁ v₂`. -/
theorem map_sumGaussianProcess (v₁ v₂ : ℝ≥0) (n : ℤ) :
    (gaussianPairMeasure v₁ v₂).map (sumGaussianProcess n) = gaussianReal 0 (v₁ + v₂) := by
  have hsum : sumGaussianProcess n = fstGaussianProcess n + sndGaussianProcess n := by ext ω; simp
  have hadd := (indepFun_fstGaussianProcess_sndGaussianProcess v₁ v₂ n n).map_add_eq_map_conv_map₀'
    (measurable_fstGaussianProcess n).aemeasurable (measurable_sndGaussianProcess n).aemeasurable
  rw [map_fstGaussianProcess, map_sndGaussianProcess, gaussianReal_conv_gaussianReal, add_zero]
    at hadd
  rw [hsum]; exact hadd inferInstance inferInstance

private lemma isWhiteNoise_of_map_gaussianReal {X : ℤ → (ℤ → ℝ × ℝ) → ℝ}
    {μ : Measure (ℤ → ℝ × ℝ)} [IsProbabilityMeasure μ] {v : ℝ≥0}
    (hmeas : ∀ n : ℤ, Measurable (X n)) (hmap : ∀ n : ℤ, μ.map (X n) = gaussianReal 0 v)
    (hind : ∀ n m : ℤ, n ≠ m → X n ⟂ᵢ[μ] X m) :
    ProbabilityTheory.IsWhiteNoise X (v : ℝ) μ := by
  have hL2 : ∀ n : ℤ, MemLp (X n) 2 μ :=
    fun n ↦ memLp_of_map_eq_gaussianReal (hmeas n) (hmap n)
  have hmean : ∀ n : ℤ, ∫ ω, X n ω ∂μ = 0 := fun n ↦ by
    have hm : ∫ ω, X n ω ∂μ = ∫ x : ℝ, id x ∂(μ.map (X n)) :=
      (integral_map (hmeas n).aemeasurable aestronglyMeasurable_id).symm
    rw [hm, hmap n]; exact integral_id_gaussianReal
  have hvar : ∀ n : ℤ, Var[X n; μ] = (v : ℝ) := fun n ↦ by
    rw [variance_eq_sub (hL2 n), hmean n, zero_pow two_ne_zero, sub_zero]
    exact integral_sq_of_map_eq_gaussianReal (hmeas n) (hmap n)
  exact ⟨hL2, hmean, hvar, fun n m hnm ↦ (hind n m hnm).covariance_eq_zero (hL2 n) (hL2 m)⟩

/-- The first coordinate process `fstGaussianProcess` is weak white noise with innovation variance
`v₁` under `gaussianPairMeasure v₁ v₂`. -/
theorem isWhiteNoise_fstGaussianProcess (v₁ v₂ : ℝ≥0) :
    ProbabilityTheory.IsWhiteNoise fstGaussianProcess (v₁ : ℝ) (gaussianPairMeasure v₁ v₂) :=
  isWhiteNoise_of_map_gaussianReal measurable_fstGaussianProcess (map_fstGaussianProcess v₁ v₂)
    fun _ _ hnm ↦ indepFun_eval_comp_gaussianPairMeasure v₁ v₂ hnm measurable_fst measurable_fst

/-- The second coordinate process `sndGaussianProcess` is weak white noise with innovation variance
`v₂` under `gaussianPairMeasure v₁ v₂`. -/
theorem isWhiteNoise_sndGaussianProcess (v₁ v₂ : ℝ≥0) :
    ProbabilityTheory.IsWhiteNoise sndGaussianProcess (v₂ : ℝ) (gaussianPairMeasure v₁ v₂) :=
  isWhiteNoise_of_map_gaussianReal measurable_sndGaussianProcess (map_sndGaussianProcess v₁ v₂)
    fun _ _ hnm ↦ indepFun_eval_comp_gaussianPairMeasure v₁ v₂ hnm measurable_snd measurable_snd

/-- The sum process `sumGaussianProcess = Z₁ + Z₂` is weak white noise with innovation variance
`v₁ + v₂` under `gaussianPairMeasure v₁ v₂`. -/
theorem isWhiteNoise_sumGaussianProcess (v₁ v₂ : ℝ≥0) :
    ProbabilityTheory.IsWhiteNoise sumGaussianProcess ((v₁ : ℝ) + v₂)
      (gaussianPairMeasure v₁ v₂) := by
  rw [← NNReal.coe_add]
  exact isWhiteNoise_of_map_gaussianReal measurable_sumGaussianProcess
    (map_sumGaussianProcess v₁ v₂) fun _ _ hnm ↦
      indepFun_eval_comp_gaussianPairMeasure v₁ v₂ hnm
        (measurable_fst.add measurable_snd) (measurable_fst.add measurable_snd)

/-- The independent coordinate processes `fstGaussianProcess` and `sndGaussianProcess` are jointly
zero-mean WSS under `gaussianPairMeasure v₁ v₂`. -/
theorem isJointlyZeroMeanWSS_fstGaussianProcess_sndGaussianProcess (v₁ v₂ : ℝ≥0) :
    IsJointlyZeroMeanWSS fstGaussianProcess sndGaussianProcess (gaussianPairMeasure v₁ v₂) := by
  have h1 := IsWhiteNoise.isZeroMeanWSS (isWhiteNoise_fstGaussianProcess v₁ v₂)
  have h2 := IsWhiteNoise.isZeroMeanWSS (isWhiteNoise_sndGaussianProcess v₁ v₂)
  refine ⟨h1, h2, fun n m ↦ ?_⟩
  rw [(indepFun_fstGaussianProcess_sndGaussianProcess v₁ v₂ n m).integral_fun_mul_eq_mul_integral
      (h1.memLp n).aestronglyMeasurable (h2.memLp m).aestronglyMeasurable,
    (indepFun_fstGaussianProcess_sndGaussianProcess v₁ v₂ 0
      (m - n)).integral_fun_mul_eq_mul_integral
      (h1.memLp 0).aestronglyMeasurable (h2.memLp (m - n)).aestronglyMeasurable,
    h1.integral_eq_zero n, h2.integral_eq_zero m, h1.integral_eq_zero 0,
    h2.integral_eq_zero (m - n), mul_zero]

/-- The sum process `sumGaussianProcess = Z₁ + Z₂` and `fstGaussianProcess = Z₁` are jointly
zero-mean WSS under `gaussianPairMeasure v₁ v₂`. -/
theorem isJointlyZeroMeanWSS_sumGaussianProcess_fstGaussianProcess (v₁ v₂ : ℝ≥0) :
    IsJointlyZeroMeanWSS sumGaussianProcess fstGaussianProcess (gaussianPairMeasure v₁ v₂) := by
  have hsum := IsWhiteNoise.isZeroMeanWSS (isWhiteNoise_sumGaussianProcess v₁ v₂)
  have h1 := IsWhiteNoise.isZeroMeanWSS (isWhiteNoise_fstGaussianProcess v₁ v₂)
  have h2 := IsWhiteNoise.isZeroMeanWSS (isWhiteNoise_sndGaussianProcess v₁ v₂)
  refine ⟨hsum, h1, fun n m ↦ ?_⟩
  have hexp : ∀ a b : ℤ,
      (fun ω : ℤ → ℝ × ℝ ↦ sumGaussianProcess a ω * fstGaussianProcess b ω) =
        fun ω ↦ fstGaussianProcess a ω * fstGaussianProcess b ω +
          sndGaussianProcess a ω * fstGaussianProcess b ω := fun a b ↦ by
    ext ω; rw [sumGaussianProcess_apply]; ring
  rw [hexp n m, hexp 0 (m - n),
    integral_add (f := fun ω ↦ fstGaussianProcess n ω * fstGaussianProcess m ω)
      (g := fun ω ↦ sndGaussianProcess n ω * fstGaussianProcess m ω)
      ((h1.memLp n).integrable_mul (h1.memLp m)) ((h2.memLp n).integrable_mul (h1.memLp m)),
    integral_add (f := fun ω ↦ fstGaussianProcess 0 ω * fstGaussianProcess (m - n) ω)
      (g := fun ω ↦ sndGaussianProcess 0 ω * fstGaussianProcess (m - n) ω)
      ((h1.memLp 0).integrable_mul (h1.memLp (m - n)))
      ((h2.memLp 0).integrable_mul (h1.memLp (m - n))),
    h1.isJointlyZeroMeanWSS_self.2.2 n m,
    (isJointlyZeroMeanWSS_fstGaussianProcess_sndGaussianProcess v₁ v₂).symm.2.2 n m]

/-- The cross-correlation sequence between `sumGaussianProcess` and `fstGaussianProcess` is
absolutely summable over `ℤ` under `gaussianPairMeasure v₁ v₂`. -/
theorem summable_abs_crossCorr_sumGaussianProcess_fstGaussianProcess (v₁ v₂ : ℝ≥0) :
    Summable (fun τ : ℤ ↦
      |crossCorr sumGaussianProcess fstGaussianProcess (gaussianPairMeasure v₁ v₂) τ|) := by
  set μ := gaussianPairMeasure v₁ v₂
  have hsum := IsWhiteNoise.isZeroMeanWSS (isWhiteNoise_sumGaussianProcess v₁ v₂)
  have h1 := IsWhiteNoise.isZeroMeanWSS (isWhiteNoise_fstGaussianProcess v₁ v₂)
  refine summable_of_ne_finset_zero (s := {0}) fun τ hτ ↦ ?_
  have hτ0 : (0 : ℤ) ≠ -τ := by have := Finset.notMem_singleton.mp hτ; omega
  have hind : sumGaussianProcess 0 ⟂ᵢ[μ] fstGaussianProcess (-τ) :=
    indepFun_eval_comp_gaussianPairMeasure v₁ v₂ hτ0 (measurable_fst.add measurable_snd)
      measurable_fst
  rw [crossCorr_apply, hind.integral_fun_mul_eq_mul_integral
    (hsum.memLp 0).aestronglyMeasurable (h1.memLp (-τ)).aestronglyMeasurable,
    hsum.integral_eq_zero 0, h1.integral_eq_zero (-τ), mul_zero, abs_zero]

private lemma cancellationMutualInfo_fstGaussianProcess_sumGaussianProcess_eq
    (v₁ : ℝ≥0) {v₂ : ℝ≥0} (hv₂ : v₂ ≠ 0) (n : ℤ) :
    cancellationMutualInfo fstGaussianProcess sumGaussianProcess (gaussianPairMeasure v₁ v₂) n =
      ENNReal.ofReal (2⁻¹ * Real.log (1 + (v₁ : ℝ) / v₂)) := by
  set μ := gaussianPairMeasure v₁ v₂
  have hd : Measurable (sumGaussianProcess n) := measurable_sumGaussianProcess n
  have hy : Measurable (fstGaussianProcess n) := measurable_fstGaussianProcess n
  have hZ2 : Measurable (sndGaussianProcess n) := measurable_sndGaussianProcess n
  have hd2 : MemLp (sumGaussianProcess n) 2 μ :=
    memLp_of_map_eq_gaussianReal hd (map_sumGaussianProcess v₁ v₂ n)
  have hres_eq : residualError sumGaussianProcess fstGaussianProcess id = sndGaussianProcess := by
    ext m ω; simp
  have he2 : MemLp (residualError sumGaussianProcess fstGaussianProcess id n) 2 μ :=
    hres_eq ▸ memLp_of_map_eq_gaussianReal hZ2 (map_sndGaussianProcess v₁ v₂ n)
  have hbridge := disturbanceEntropy_sub_cancellationMutualInfo_eq hd hy measurable_id hd2 he2
  rw [hres_eq] at hbridge
  have hI0 : cancellationMutualInfo fstGaussianProcess sndGaussianProcess μ n = 0 :=
    (cancellationMutualInfo_eq_zero_iff_indepFun hy.aemeasurable hZ2.aemeasurable).mpr
      (indepFun_fstGaussianProcess_sndGaussianProcess v₁ v₂ n n)
  have hHd : disturbanceEntropy sumGaussianProcess μ n =
      ((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * ((v₁ + v₂ : ℝ≥0) : ℝ)) : ℝ) : EReal) :=
    disturbanceEntropy_of_map_eq_gaussianReal (map_sumGaussianProcess v₁ v₂ n)
      (add_ne_zero.mpr (Or.inr hv₂))
  have hHZ2 : disturbanceEntropy sndGaussianProcess μ n =
      ((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (v₂ : ℝ)) : ℝ) : EReal) :=
    disturbanceEntropy_of_map_eq_gaussianReal (map_sndGaussianProcess v₁ v₂ n) hv₂
  rw [hI0, EReal.coe_ennreal_zero, sub_zero, hHd, hHZ2] at hbridge
  set I := cancellationMutualInfo fstGaussianProcess sumGaussianProcess μ n
  have hI_ne_top : I ≠ ⊤ := fun htop ↦ by
    rw [htop, EReal.coe_ennreal_top, EReal.sub_top] at hbridge
    exact EReal.bot_ne_coe _ hbridge
  rw [← EReal.coe_ennreal_toReal hI_ne_top, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at hbridge
  have hv₂_pos : (0 : ℝ) < v₂ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂)
  have hlog : 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * ((v₁ + v₂ : ℝ≥0) : ℝ)) -
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (v₂ : ℝ)) =
        2⁻¹ * Real.log (1 + (v₁ : ℝ) / v₂) := by
    rw [NNReal.coe_add, ← mul_sub, ← Real.log_div (by positivity) (by positivity)]
    congr 2; field_simp; ring
  have hI_real : I.toReal = 2⁻¹ * Real.log (1 + (v₁ : ℝ) / v₂) := by linarith
  rw [← ENNReal.ofReal_toReal hI_ne_top, hI_real]

/-- **Exact Gaussian mutual information** $I(Z_1(n); Z_1(n) + Z_2(n)) = \frac{1}{2}
\log(1 + v_1 / v_2)$ for independent centered Gaussians $Z_1(n) \sim \mathcal{N}(0, v_1)$ and
$Z_2(n) \sim \mathcal{N}(0, v_2)$ with $v_2 \ne 0$ under `gaussianPairMeasure v₁ v₂`. -/
theorem cancellationMutualInfoReal_fstGaussianProcess_sumGaussianProcess
    (v₁ : ℝ≥0) {v₂ : ℝ≥0} (hv₂ : v₂ ≠ 0) (n : ℤ) :
    cancellationMutualInfoReal fstGaussianProcess sumGaussianProcess (gaussianPairMeasure v₁ v₂) n =
      2⁻¹ * Real.log (1 + (v₁ : ℝ) / v₂) := by
  have hv₂_pos : (0 : ℝ) < v₂ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂)
  have hnonneg : 0 ≤ 2⁻¹ * Real.log (1 + (v₁ : ℝ) / v₂) :=
    mul_nonneg (by norm_num)
      (Real.log_nonneg (by linarith [div_nonneg (NNReal.coe_nonneg v₁) hv₂_pos.le]))
  rw [cancellationMutualInfoReal_apply,
    cancellationMutualInfo_fstGaussianProcess_sumGaussianProcess_eq v₁ hv₂ n,
    ENNReal.toReal_ofReal hnonneg]

private lemma cancellationMutualInfo_fstGaussianProcess_sumGaussianProcess_ne_top
    (v₁ : ℝ≥0) {v₂ : ℝ≥0} (hv₂ : v₂ ≠ 0) (n : ℤ) :
    cancellationMutualInfo fstGaussianProcess sumGaussianProcess
      (gaussianPairMeasure v₁ v₂) n ≠ ⊤ := by
  rw [cancellationMutualInfo_fstGaussianProcess_sumGaussianProcess_eq v₁ hv₂ n]
  exact ENNReal.ofReal_ne_top

private lemma processPower_sndGaussianProcess (v₁ v₂ : ℝ≥0) :
    processPower sndGaussianProcess (gaussianPairMeasure v₁ v₂) = (v₂ : ℝ) :=
  integral_sq_of_map_eq_gaussianReal (measurable_sndGaussianProcess 0)
    (map_sndGaussianProcess v₁ v₂ 0)

private lemma processPower_sumGaussianProcess (v₁ v₂ : ℝ≥0) :
    processPower sumGaussianProcess (gaussianPairMeasure v₁ v₂) = (v₁ : ℝ) + v₂ := by
  rw [processPower_apply, ← NNReal.coe_add]
  exact integral_sq_of_map_eq_gaussianReal (measurable_sumGaussianProcess 0)
    (map_sumGaussianProcess v₁ v₂ 0)

end GaussianPairCarrier

/-! ### 2. Single-Tap Scaling and Unit-Delay LTI Filters -/

section ElementaryFilters

/-- Single-tap zero-delay LTI scaling filter $h(k) = c \delta_{k, 0}$. -/
@[expose] def scaleTapFilter (c : ℝ) (k : ℤ) : ℝ :=
  if k = 0 then c else 0

/-- Definitional equality for `scaleTapFilter`. -/
lemma scaleTapFilter_def (c : ℝ) :
    scaleTapFilter c = fun k : ℤ ↦ if k = 0 then c else 0 := by rfl

/-- Pointwise evaluation of `scaleTapFilter` at lag $k \in \mathbb{Z}$. -/
@[simp, grind =]
lemma scaleTapFilter_apply (c : ℝ) (k : ℤ) :
    scaleTapFilter c k = if k = 0 then c else 0 := by rfl

/-- Unit-delay single-tap LTI filter $s(k) = \delta_{k, 1}$. -/
@[expose] def delayOneFilter (k : ℤ) : ℝ :=
  if k = 1 then 1 else 0

/-- Definitional equality for `delayOneFilter`. -/
lemma delayOneFilter_def :
    delayOneFilter = fun k : ℤ ↦ if k = 1 then (1 : ℝ) else 0 := by rfl

/-- Pointwise evaluation of `delayOneFilter` at lag $k \in \mathbb{Z}$. -/
@[simp, grind =]
lemma delayOneFilter_apply (k : ℤ) :
    delayOneFilter k = if k = 1 then 1 else 0 := by rfl

/-- Every single-tap scaling filter `scaleTapFilter c` is $\ell^1$-summable. -/
theorem summable_abs_scaleTapFilter (c : ℝ) :
    Summable (fun k : ℤ ↦ |scaleTapFilter c k|) := by
  refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
  rw [scaleTapFilter_apply, ite_eq_right (fun h0 ↦ absurd (Finset.mem_singleton.mpr h0) hk),
    abs_zero]

/-- The squared $H_2$ norm of `scaleTapFilter c` equals $c^2$. -/
theorem filterH2NormSq_scaleTapFilter (c : ℝ) :
    filterH2NormSq (scaleTapFilter c) = c ^ 2 := by
  rw [filterH2NormSq_eq_tsum_sq (summable_abs_scaleTapFilter c), tsum_eq_single 0]
  · simp [scaleTapFilter_apply]
  · intro k hk; simp [scaleTapFilter_apply, hk]

/-- Filtering a process $x$ through `scaleTapFilter c` scales $x$ pointwise by $c$:
`primaryDisturbance (scaleTapFilter c) x = fun n ω ↦ c * x n ω`. -/
theorem primaryDisturbance_scaleTapFilter {Ω : Type*} (c : ℝ) (x : ℤ → Ω → ℝ) :
    primaryDisturbance (scaleTapFilter c) x = fun n ω ↦ c * x n ω := by
  ext n ω
  rw [primaryDisturbance_apply, ltiFilter_apply, tsum_eq_single 0]
  · simp [scaleTapFilter_apply]
  · intro k hk; simp [scaleTapFilter_apply, hk]

/-- Filtering $x$ through the unit impulse `scaleTapFilter 1` recovers $x$. -/
theorem primaryDisturbance_scaleTapFilter_one {Ω : Type*} (x : ℤ → Ω → ℝ) :
    primaryDisturbance (scaleTapFilter 1) x = x := by
  ext n ω; rw [primaryDisturbance_scaleTapFilter]; exact one_mul (x n ω)

/-- Passing $y$ through the unit-impulse secondary path `scaleTapFilter 1` recovers $y$. -/
theorem antiNoiseLTI_scaleTapFilter_one {Ω : Type*} (y : ℤ → Ω → ℝ) :
    antiNoiseLTI (scaleTapFilter 1) y = y := by
  rw [antiNoiseLTI_def, ← primaryDisturbance_def, primaryDisturbance_scaleTapFilter_one]

/-- Passing $y$ through the zero secondary path `scaleTapFilter 0` yields the zero signal. -/
theorem antiNoiseLTI_scaleTapFilter_zero {Ω : Type*} (y : ℤ → Ω → ℝ) :
    antiNoiseLTI (scaleTapFilter 0) y = fun _ _ ↦ 0 := by
  ext n ω; rw [antiNoiseLTI_apply, ← primaryDisturbance_apply, primaryDisturbance_scaleTapFilter]
  exact zero_mul (y n ω)

/-- Under unit-impulse secondary path `scaleTapFilter 1`, `residualErrorLTI` coincides with
instantaneous identity cancellation `residualError d y id`. -/
theorem residualErrorLTI_antiNoiseLTI_scaleTapFilter_one {Ω : Type*} (d y : ℤ → Ω → ℝ) :
    residualErrorLTI d (antiNoiseLTI (scaleTapFilter 1) y) = residualError d y id := by
  rw [antiNoiseLTI_scaleTapFilter_one]; rfl

/-- The unit-delay filter `delayOneFilter` is $\ell^1$-summable. -/
theorem summable_abs_delayOneFilter :
    Summable (fun k : ℤ ↦ |delayOneFilter k|) := by
  refine summable_of_ne_finset_zero (s := {1}) fun k hk ↦ ?_
  rw [delayOneFilter_apply, ite_eq_right (fun h1 ↦ absurd (Finset.mem_singleton.mpr h1) hk),
    abs_zero]

/-- Filtering a process $y$ through `delayOneFilter` shifts time by one step:
`antiNoiseLTI delayOneFilter y = fun n ω ↦ y (n - 1) ω`. -/
theorem antiNoiseLTI_delayOneFilter {Ω : Type*} (y : ℤ → Ω → ℝ) :
    antiNoiseLTI delayOneFilter y = fun n ω ↦ y (n - 1) ω := by
  ext n ω
  rw [antiNoiseLTI_apply, ltiFilter_apply, tsum_eq_single 1]
  · simp [delayOneFilter_apply]
  · intro k hk; simp [delayOneFilter_apply, hk]

end ElementaryFilters

/-! ### 3. Stationary Ergodic Gaussian Counterexamples -/

section Counterexamples

private lemma posEntropy_gaussianPair_facts :
    let v₁ : ℝ≥0 := ⟨Real.exp 2 - 1, sub_nonneg.mpr (Real.one_le_exp (by norm_num))⟩
    let v₂ : ℝ≥0 := 1
    let μ := gaussianPairMeasure v₁ v₂
    (3 / 2 : ℝ) < disturbanceEntropyReal sumGaussianProcess μ 0 ∧
      cancellationMutualInfoReal fstGaussianProcess sumGaussianProcess μ 0 = 1 ∧
      processPower sumGaussianProcess μ = Real.exp 2 ∧
      processPower sndGaussianProcess μ = 1 := by
  let v₁ : ℝ≥0 := ⟨Real.exp 2 - 1, sub_nonneg.mpr (Real.one_le_exp (by norm_num))⟩
  let v₂ : ℝ≥0 := 1
  have hv₂ : v₂ ≠ 0 := one_ne_zero
  let v : ℝ≥0 := v₁ + v₂
  have hv : v ≠ 0 := add_ne_zero.mpr (Or.inr hv₂)
  let μ := gaussianPairMeasure v₁ v₂
  have hH_gt : (3 / 2 : ℝ) < disturbanceEntropyReal sumGaussianProcess μ 0 := by
    rw [disturbanceEntropyReal_of_map_eq_gaussianReal (map_sumGaussianProcess v₁ v₂ 0) hv]
    have hv_coe : (v : ℝ) = Real.exp 2 := by
      change (Real.exp 2 - 1) + (1 : ℝ) = Real.exp 2; ring
    have harg : 2 * Real.pi * Real.exp 1 * (v : ℝ) = (2 * Real.pi) * Real.exp 3 := by
      rw [hv_coe, show (3 : ℝ) = 1 + 2 by norm_num, Real.exp_add]; ring
    have hpi_gt : (1 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
    rw [harg, Real.log_mul (by positivity) (Real.exp_pos 3).ne', Real.log_exp]
    linarith [Real.log_pos hpi_gt]
  have hI_eq : cancellationMutualInfoReal fstGaussianProcess sumGaussianProcess μ 0 = 1 := by
    rw [cancellationMutualInfoReal_fstGaussianProcess_sumGaussianProcess v₁ hv₂ 0]
    have hdiv : 1 + (v₁ : ℝ) / v₂ = Real.exp 2 := by
      change 1 + (Real.exp 2 - 1) / (1 : ℝ) = Real.exp 2; ring
    rw [hdiv, Real.log_exp]; norm_num
  have hpow_sum : processPower sumGaussianProcess μ = Real.exp 2 := by
    rw [processPower_sumGaussianProcess]; change (Real.exp 2 - 1) + (1 : ℝ) = Real.exp 2; ring
  exact ⟨hH_gt, hI_eq, hpow_sum, processPower_sndGaussianProcess v₁ v₂⟩

/-- **Counterexample 1 (Lemma 1 / Equation 2 failure for $H(d(0)) > 1/2$).** -/
theorem exists_stationary_ergodic_gaussian_info_bound_counterexample_pos_entropy :
    ∃ (μ : Measure (ℤ → ℝ × ℝ)) (_ : IsProbabilityMeasure μ)
      (x d y : ℤ → (ℤ → ℝ × ℝ) → ℝ) (p : ℤ → ℝ) (f : ℝ → ℝ) (v : ℝ≥0),
      v ≠ 0 ∧ p = scaleTapFilter 1 ∧ Summable (fun k : ℤ ↦ |p k|) ∧
      d = primaryDisturbance p x ∧ Measurable (d 0) ∧ Measurable (y 0) ∧ Measurable f ∧
      Ergodic (ProbabilityTheory.intShift (ℝ × ℝ)) μ ∧ IsJointlyZeroMeanWSS d y μ ∧
      Summable (fun τ : ℤ ↦ |autoCorr x μ τ|) ∧ μ.map (d 0) = gaussianReal 0 v ∧
      MemLp (residualError d y f 0) 2 μ ∧ cancellationMutualInfo y d μ 0 ≠ ⊤ ∧
      1 / 2 < disturbanceEntropyReal d μ 0 ∧ 0 < cancellationMutualInfoReal y d μ 0 ∧
      cancellationMutualInfoReal y d μ 0 < disturbanceEntropyReal d μ 0 ∧
      processPower (residualError d y f) μ <
        processPower d μ *
          (1 - cancellationMutualInfoReal y d μ 0 / disturbanceEntropyReal d μ 0) := by
  obtain ⟨hH_gt, hI_eq, hpow_d, hpow_e⟩ := posEntropy_gaussianPair_facts
  let v₁ : ℝ≥0 := ⟨Real.exp 2 - 1, sub_nonneg.mpr (Real.one_le_exp (by norm_num))⟩
  let v₂ : ℝ≥0 := 1
  have hv₂ : v₂ ≠ 0 := one_ne_zero
  let v : ℝ≥0 := v₁ + v₂
  let μ := gaussianPairMeasure v₁ v₂
  let d := primaryDisturbance (scaleTapFilter 1) sumGaussianProcess
  have hd_eq : d = sumGaussianProcess := primaryDisturbance_scaleTapFilter_one sumGaussianProcess
  have hres_eq : residualError d fstGaussianProcess id = sndGaussianProcess := by
    ext n ω; rw [residualError_apply, hd_eq, sumGaussianProcess_apply]; simp only [id_eq]; ring
  have hlt : processPower (residualError d fstGaussianProcess id) μ <
      processPower d μ *
        (1 - cancellationMutualInfoReal fstGaussianProcess d μ 0 / disturbanceEntropyReal d μ 0)
          := by
    rw [hres_eq, hpow_e, hd_eq, hpow_d, hI_eq]
    have hdiv_lt : 1 / disturbanceEntropyReal sumGaussianProcess μ 0 < (2 / 3 : ℝ) :=
      (div_lt_iff₀ (by linarith)).mpr (by linarith)
    have hexp1_gt : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have hexp2_gt : (4 : ℝ) < Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    nlinarith
  refine ⟨μ, inferInstance, sumGaussianProcess, d, fstGaussianProcess, scaleTapFilter 1, id, v,
    add_ne_zero.mpr (Or.inr hv₂), rfl, summable_abs_scaleTapFilter 1, rfl,
    hd_eq ▸ measurable_sumGaussianProcess 0, measurable_fstGaussianProcess 0, measurable_id,
    ergodic_intShift_gaussianPairMeasure v₁ v₂,
    hd_eq ▸ isJointlyZeroMeanWSS_sumGaussianProcess_fstGaussianProcess v₁ v₂,
    IsWhiteNoise.summable_abs_autoCorr (isWhiteNoise_sumGaussianProcess v₁ v₂),
    hd_eq ▸ map_sumGaussianProcess v₁ v₂ 0,
    hres_eq ▸ memLp_of_map_eq_gaussianReal (measurable_sndGaussianProcess 0)
      (map_sndGaussianProcess v₁ v₂ 0),
    hd_eq ▸ cancellationMutualInfo_fstGaussianProcess_sumGaussianProcess_ne_top v₁ hv₂ 0,
    by rw [hd_eq]; linarith, by rw [hd_eq, hI_eq]; norm_num,
    by rw [hd_eq, hI_eq]; linarith, hlt⟩

/-- **Counterexample 2 (Lemma 1 / Equation 2 failure for $H(d(0)) < 0$).** -/
theorem exists_stationary_ergodic_gaussian_info_bound_counterexample_neg_entropy :
    ∃ (μ : Measure (ℤ → ℝ × ℝ)) (_ : IsProbabilityMeasure μ)
      (x d y : ℤ → (ℤ → ℝ × ℝ) → ℝ) (p : ℤ → ℝ) (f : ℝ → ℝ) (v : ℝ≥0),
      v ≠ 0 ∧ p = scaleTapFilter 1 ∧ Summable (fun k : ℤ ↦ |p k|) ∧
      d = primaryDisturbance p x ∧ Measurable (d 0) ∧ Measurable (y 0) ∧ Measurable f ∧
      Ergodic (ProbabilityTheory.intShift (ℝ × ℝ)) μ ∧ IsJointlyZeroMeanWSS d y μ ∧
      Summable (fun τ : ℤ ↦ |autoCorr x μ τ|) ∧ μ.map (d 0) = gaussianReal 0 v ∧
      MemLp (residualError d y f 0) 2 μ ∧ cancellationMutualInfo y d μ 0 ≠ ⊤ ∧
      disturbanceEntropyReal d μ 0 < 0 ∧ 0 < cancellationMutualInfoReal y d μ 0 ∧
      processPower (residualError d y f) μ <
        processPower d μ *
          (1 - cancellationMutualInfoReal y d μ 0 / disturbanceEntropyReal d μ 0) := by
  let c : ℝ := (4 * Real.pi * Real.exp 3)⁻¹
  have hc_pos : 0 < c := by positivity
  let v₁ : ℝ≥0 := ⟨c, hc_pos.le⟩
  let v₂ : ℝ≥0 := ⟨c, hc_pos.le⟩
  have hv₂ : v₂ ≠ 0 := NNReal.coe_ne_zero.mp hc_pos.ne'
  let v : ℝ≥0 := v₁ + v₂
  have hv : v ≠ 0 := add_ne_zero.mpr (Or.inr hv₂)
  let μ := gaussianPairMeasure v₁ v₂
  let d := primaryDisturbance (scaleTapFilter 1) sumGaussianProcess
  have hd_eq : d = sumGaussianProcess := primaryDisturbance_scaleTapFilter_one sumGaussianProcess
  have hgauss : μ.map (d 0) = gaussianReal 0 v := hd_eq ▸ map_sumGaussianProcess v₁ v₂ 0
  have hres_eq : residualError d fstGaussianProcess id = sndGaussianProcess := by
    ext n ω; rw [residualError_apply, hd_eq, sumGaussianProcess_apply]; simp only [id_eq]; ring
  have hH_eq : disturbanceEntropyReal d μ 0 = -1 := by
    rw [disturbanceEntropyReal_of_map_eq_gaussianReal hgauss hv]
    have hv_coe : (v : ℝ) = (2 * Real.pi * Real.exp 3)⁻¹ := by
      change c + c = (2 * Real.pi * Real.exp 3)⁻¹; dsimp only [c]; ring
    have harg : 2 * Real.pi * Real.exp 1 * (v : ℝ) = Real.exp (-2) := by
      rw [hv_coe, show (-2 : ℝ) = 1 - 3 by norm_num, Real.exp_sub]; field_simp
    rw [harg, Real.log_exp]; norm_num
  have hI_pos : 0 < cancellationMutualInfoReal fstGaussianProcess d μ 0 := by
    rw [hd_eq, cancellationMutualInfoReal_fstGaussianProcess_sumGaussianProcess v₁ hv₂ 0]
    have hdiv : 1 + (v₁ : ℝ) / v₂ = 2 := by change 1 + c / c = 2; rw [div_self hc_pos.ne']; norm_num
    rw [hdiv]; exact mul_pos (by norm_num) (Real.log_pos one_lt_two)
  have hlt : processPower (residualError d fstGaussianProcess id) μ <
      processPower d μ *
        (1 - cancellationMutualInfoReal fstGaussianProcess d μ 0 / disturbanceEntropyReal d μ 0)
          := by
    have hpow_d : processPower d μ = 2 * c := by
      rw [hd_eq, processPower_sumGaussianProcess]; change c + c = 2 * c; ring
    have hpow_e : processPower (residualError d fstGaussianProcess id) μ = c := by
      rw [hres_eq, processPower_sndGaussianProcess]; rfl
    rw [hpow_e, hpow_d, hH_eq]
    have hgt : (1 : ℝ) < 1 - cancellationMutualInfoReal fstGaussianProcess d μ 0 / (-1) := by
      linarith
    nlinarith
  refine ⟨μ, inferInstance, sumGaussianProcess, d, fstGaussianProcess, scaleTapFilter 1, id, v, hv,
    rfl, summable_abs_scaleTapFilter 1, rfl, hd_eq ▸ measurable_sumGaussianProcess 0,
    measurable_fstGaussianProcess 0, measurable_id, ergodic_intShift_gaussianPairMeasure v₁ v₂,
    hd_eq ▸ isJointlyZeroMeanWSS_sumGaussianProcess_fstGaussianProcess v₁ v₂,
    IsWhiteNoise.summable_abs_autoCorr (isWhiteNoise_sumGaussianProcess v₁ v₂), hgauss,
    hres_eq ▸ memLp_of_map_eq_gaussianReal (measurable_sndGaussianProcess 0)
      (map_sndGaussianProcess v₁ v₂ 0),
    hd_eq ▸ cancellationMutualInfo_fstGaussianProcess_sumGaussianProcess_ne_top v₁ hv₂ 0,
    by rw [hH_eq]; norm_num, hI_pos, hlt⟩

/-- **Counterexample 3 (Equation 8 failure for $\|P(z)\|_2^2 = 4 > 1$).** -/
theorem exists_stationary_ergodic_gaussian_eq8_counterexample :
    ∃ (μ : Measure (ℤ → ℝ × ℝ)) (_ : IsProbabilityMeasure μ)
      (x d y : ℤ → (ℤ → ℝ × ℝ) → ℝ) (p : ℤ → ℝ) (f : ℝ → ℝ) (v : ℝ≥0),
      v ≠ 0 ∧ p = scaleTapFilter 2 ∧ Summable (fun k : ℤ ↦ |p k|) ∧
      1 < filterH2NormSq p ∧ d = primaryDisturbance p x ∧ Measurable (d 0) ∧
      Measurable (y 0) ∧ Measurable f ∧ Ergodic (ProbabilityTheory.intShift (ℝ × ℝ)) μ ∧
      IsJointlyZeroMeanWSS d y μ ∧ Summable (fun τ : ℤ ↦ |autoCorr x μ τ|) ∧
      μ.map (d 0) = gaussianReal 0 v ∧ MemLp (residualError d y f 0) 2 μ ∧
      cancellationMutualInfo y d μ 0 ≠ ⊤ ∧ 0 < disturbanceEntropyReal d μ 0 ∧
      disturbanceEntropyReal d μ 0 ≤ 1 / 2 ∧
      cancellationMutualInfoReal y d μ 0 < disturbanceEntropyReal d μ 0 ∧
      nmseDB (residualError d y f) d μ <
        10 * Real.logb 10 (1 - cancellationMutualInfoReal y d μ 0 / disturbanceEntropyReal d μ 0) +
          10 * Real.logb 10 (filterH2NormSq p) := by
  let v₁ : ℝ≥0 := ⟨(8 * Real.pi)⁻¹, by positivity⟩
  let v₂ : ℝ≥0 := 1
  let v : ℝ≥0 := ⟨(2 * Real.pi)⁻¹, by positivity⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (inv_pos.mpr (mul_pos two_pos Real.pi_pos)).ne'
  let μ := gaussianPairMeasure v₁ v₂
  let d := primaryDisturbance (scaleTapFilter 2) fstGaussianProcess
  let f : ℝ → ℝ := fun _ ↦ 0
  have hd_eq : d = fun n ω ↦ 2 * fstGaussianProcess n ω :=
    primaryDisturbance_scaleTapFilter 2 fstGaussianProcess
  have hd_meas : Measurable (d 0) :=
    hd_eq ▸ measurable_const.mul (measurable_fstGaussianProcess 0)
  have hgauss : μ.map (d 0) = gaussianReal 0 v := by
    have hfun : d 0 = (2 * ·) ∘ fstGaussianProcess 0 := by rw [hd_eq]; rfl
    rw [hfun, ← Measure.map_map (measurable_const_mul 2) (measurable_fstGaussianProcess 0),
      map_fstGaussianProcess, gaussianReal_map_const_mul, mul_zero]
    congr 1; ext; change (2 : ℝ) ^ 2 * (8 * Real.pi)⁻¹ = (2 * Real.pi)⁻¹; ring
  have hres_eq : residualError d sndGaussianProcess f = d := by ext n ω; simp [f]
  have hH_eq : disturbanceEntropyReal d μ 0 = 1 / 2 := by
    rw [disturbanceEntropyReal_of_map_eq_gaussianReal hgauss hv]
    have harg : 2 * Real.pi * Real.exp 1 * (v : ℝ) = Real.exp 1 := by
      change 2 * Real.pi * Real.exp 1 * (2 * Real.pi)⁻¹ = Real.exp 1; field_simp
    rw [harg, Real.log_exp]; norm_num
  have hind : sndGaussianProcess 0 ⟂ᵢ[μ] d 0 := by
    have hcomp : d 0 = (fun z : ℝ ↦ 2 * z) ∘ fstGaussianProcess 0 := by rw [hd_eq]; rfl
    rw [hcomp]
    exact (indepFun_fstGaussianProcess_sndGaussianProcess v₁ v₂ 0 0).symm.comp
      measurable_id (measurable_const_mul 2)
  have hI0 : cancellationMutualInfo sndGaussianProcess d μ 0 = 0 :=
    (cancellationMutualInfo_eq_zero_iff_indepFun
      (measurable_sndGaussianProcess 0).aemeasurable hd_meas.aemeasurable).mpr hind
  have hI_real : cancellationMutualInfoReal sndGaussianProcess d μ 0 = 0 := by
    rw [cancellationMutualInfoReal_apply, hI0, ENNReal.toReal_zero]
  have hnmseDB : nmseDB (residualError d sndGaussianProcess f) d μ = 0 := by
    have hpow_d : processPower d μ = (2 * Real.pi)⁻¹ :=
      integral_sq_of_map_eq_gaussianReal hd_meas hgauss
    have hnmse : nmse (residualError d sndGaussianProcess f) d μ = 1 := by
      rw [hres_eq, nmse_apply, div_self (by rw [hpow_d]; positivity)]
    rw [nmseDB_apply, hnmse, toDecibels_apply, Real.logb_one, mul_zero]
  have hH2 : filterH2NormSq (scaleTapFilter 2) = 4 := by
    rw [filterH2NormSq_scaleTapFilter 2]; norm_num
  have hlt : nmseDB (residualError d sndGaussianProcess f) d μ <
      10 * Real.logb 10 (1 - cancellationMutualInfoReal sndGaussianProcess d μ 0 /
        disturbanceEntropyReal d μ 0) + 10 * Real.logb 10 (filterH2NormSq (scaleTapFilter 2)) := by
    rw [hnmseDB, hI_real, hH_eq, hH2, zero_div, sub_zero, Real.logb_one, mul_zero, zero_add]
    exact mul_pos (by norm_num) (Real.logb_pos (by norm_num) (by norm_num))
  refine ⟨μ, inferInstance, fstGaussianProcess, d, sndGaussianProcess, scaleTapFilter 2, f, v, hv,
    rfl, summable_abs_scaleTapFilter 2, by rw [hH2]; norm_num, rfl, hd_meas,
    measurable_sndGaussianProcess 0, measurable_const, ergodic_intShift_gaussianPairMeasure v₁ v₂,
    (isJointlyZeroMeanWSS_fstGaussianProcess_sndGaussianProcess v₁ v₂).primaryDisturbance_left
      (summable_abs_scaleTapFilter 2),
    IsWhiteNoise.summable_abs_autoCorr (isWhiteNoise_fstGaussianProcess v₁ v₂),
    hgauss, by rw [hres_eq]; exact memLp_of_map_eq_gaussianReal hd_meas hgauss,
    hI0 ▸ ENNReal.zero_ne_top, by rw [hH_eq]; norm_num, by rw [hH_eq],
    by rw [hI_real, hH_eq]; norm_num, hlt⟩

/-- **Counterexample 4 (Theorem 2 / Equation 13 failure for $H(d(0)) > 1/2$).** -/
theorem exists_unified_nmseDB_counterexample_of_entropy_gt_half :
    ∃ (μ : Measure (ℤ → ℝ × ℝ)) (_ : IsProbabilityMeasure μ)
      (x d y : ℤ → (ℤ → ℝ × ℝ) → ℝ) (p s : ℤ → ℝ) (v : ℝ≥0),
      v ≠ 0 ∧ p = scaleTapFilter 1 ∧ s = scaleTapFilter 1 ∧
      Summable (fun k : ℤ ↦ |p k|) ∧ Summable (fun k : ℤ ↦ |s k|) ∧
      d = primaryDisturbance p x ∧ Measurable (d 0) ∧ Measurable (antiNoiseLTI s y 0) ∧
      Ergodic (ProbabilityTheory.intShift (ℝ × ℝ)) μ ∧ IsJointlyZeroMeanWSS d y μ ∧
      Summable (fun τ : ℤ ↦ |autoCorr x μ τ|) ∧ Summable (fun τ : ℤ ↦ |autoCorr d μ τ|) ∧
      Summable (fun τ : ℤ ↦ |autoCorr y μ τ|) ∧ Summable (fun τ : ℤ ↦ |crossCorr d y μ τ|) ∧
      μ.map (d 0) = gaussianReal 0 v ∧ MemLp (residualErrorLTI d (antiNoiseLTI s y) 0) 2 μ ∧
      cancellationMutualInfo (antiNoiseLTI s y) d μ 0 ≠ ⊤ ∧
      1 / 2 < disturbanceEntropyReal d μ 0 ∧
      0 < cancellationMutualInfoReal (antiNoiseLTI s y) d μ 0 ∧
      cancellationMutualInfoReal (antiNoiseLTI s y) d μ 0 < disturbanceEntropyReal d μ 0 ∧
      ∀ supportBoundDB : ℝ,
        nmseDB (residualErrorLTI d (antiNoiseLTI s y)) d μ <
          max (10 * Real.logb 10 (1 - cancellationMutualInfoReal (antiNoiseLTI s y) d μ 0 /
            disturbanceEntropyReal d μ 0)) supportBoundDB := by
  obtain ⟨hH_gt, hIa_eq, hpow_d, hpow_e⟩ := posEntropy_gaussianPair_facts
  let v₁ : ℝ≥0 := ⟨Real.exp 2 - 1, sub_nonneg.mpr (Real.one_le_exp (by norm_num))⟩
  let v₂ : ℝ≥0 := 1
  have hv₂ : v₂ ≠ 0 := one_ne_zero
  let v : ℝ≥0 := v₁ + v₂
  let μ := gaussianPairMeasure v₁ v₂
  let d := primaryDisturbance (scaleTapFilter 1) sumGaussianProcess
  have hd_eq : d = sumGaussianProcess := primaryDisturbance_scaleTapFilter_one sumGaussianProcess
  have ha_eq : antiNoiseLTI (scaleTapFilter 1) fstGaussianProcess = fstGaussianProcess :=
    antiNoiseLTI_scaleTapFilter_one fstGaussianProcess
  have hres_eq :
      residualErrorLTI d (antiNoiseLTI (scaleTapFilter 1) fstGaussianProcess) =
        sndGaussianProcess := by
    ext n ω; rw [residualErrorLTI_apply, hd_eq, ha_eq, sumGaussianProcess_apply]; ring
  have hnmse_eq :
      nmse (residualErrorLTI d (antiNoiseLTI (scaleTapFilter 1) fstGaussianProcess)) d μ =
        (Real.exp 2)⁻¹ := by
    rw [nmse_apply, hres_eq, hpow_e, hd_eq, hpow_d, one_div]
  have hnmse_lt :
      nmse (residualErrorLTI d (antiNoiseLTI (scaleTapFilter 1) fstGaussianProcess)) d μ <
        1 - cancellationMutualInfoReal (antiNoiseLTI (scaleTapFilter 1) fstGaussianProcess) d μ 0 /
          disturbanceEntropyReal d μ 0 := by
    rw [hnmse_eq, ha_eq, hd_eq, hIa_eq]
    have hdiv_lt : 1 / disturbanceEntropyReal sumGaussianProcess μ 0 < (2 / 3 : ℝ) :=
      (div_lt_iff₀ (by linarith)).mpr (by linarith)
    have hexp1_gt : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have hexp2_gt : (4 : ℝ) < Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    have hinv_lt : (Real.exp 2)⁻¹ < (4 : ℝ)⁻¹ :=
      (inv_lt_inv₀ (Real.exp_pos 2) (by norm_num)).mpr hexp2_gt
    linarith
  have hbranch1_lt :
      nmseDB (residualErrorLTI d (antiNoiseLTI (scaleTapFilter 1) fstGaussianProcess)) d μ <
        10 * Real.logb 10
          (1 - cancellationMutualInfoReal
            (antiNoiseLTI (scaleTapFilter 1) fstGaussianProcess) d μ 0 /
            disturbanceEntropyReal d μ 0) := by
    rw [nmseDB_apply, toDecibels_apply]
    exact mul_lt_mul_of_pos_left
      (Real.logb_lt_logb (by norm_num) (hnmse_eq ▸ inv_pos.mpr (Real.exp_pos 2)) hnmse_lt)
      (by norm_num)
  refine ⟨μ, inferInstance, sumGaussianProcess, d, fstGaussianProcess, scaleTapFilter 1,
    scaleTapFilter 1, v, add_ne_zero.mpr (Or.inr hv₂), rfl, rfl, summable_abs_scaleTapFilter 1,
    summable_abs_scaleTapFilter 1, rfl, hd_eq ▸ measurable_sumGaussianProcess 0,
    by rw [ha_eq]; exact measurable_fstGaussianProcess 0,
    ergodic_intShift_gaussianPairMeasure v₁ v₂,
    hd_eq ▸ isJointlyZeroMeanWSS_sumGaussianProcess_fstGaussianProcess v₁ v₂,
    IsWhiteNoise.summable_abs_autoCorr (isWhiteNoise_sumGaussianProcess v₁ v₂),
    hd_eq ▸ IsWhiteNoise.summable_abs_autoCorr (isWhiteNoise_sumGaussianProcess v₁ v₂),
    IsWhiteNoise.summable_abs_autoCorr (isWhiteNoise_fstGaussianProcess v₁ v₂),
    hd_eq ▸ summable_abs_crossCorr_sumGaussianProcess_fstGaussianProcess v₁ v₂,
    hd_eq ▸ map_sumGaussianProcess v₁ v₂ 0,
    hres_eq ▸ memLp_of_map_eq_gaussianReal (measurable_sndGaussianProcess 0)
      (map_sndGaussianProcess v₁ v₂ 0),
    by rw [ha_eq, hd_eq]
       exact cancellationMutualInfo_fstGaussianProcess_sumGaussianProcess_ne_top v₁ hv₂ 0,
    by rw [hd_eq]; linarith, by rw [ha_eq, hd_eq, hIa_eq]; norm_num,
    by rw [ha_eq, hd_eq, hIa_eq]; linarith,
    fun supportBoundDB ↦ lt_of_lt_of_le hbranch1_lt (le_max_left _ supportBoundDB)⟩

/-- **Counterexample 5 (Single-sample marginal mutual information failure under unit delay).** -/
theorem exists_stationary_ergodic_gaussian_delay_mutualInfo_counterexample :
    ∃ (μ : Measure (ℤ → ℝ × ℝ)) (_ : IsProbabilityMeasure μ)
      (x d y : ℤ → (ℤ → ℝ × ℝ) → ℝ) (p s : ℤ → ℝ) (v : ℝ≥0),
      v ≠ 0 ∧ p = scaleTapFilter 1 ∧ s = delayOneFilter ∧
      Summable (fun k : ℤ ↦ |p k|) ∧ Summable (fun k : ℤ ↦ |s k|) ∧
      d = primaryDisturbance p x ∧ Measurable (d 0) ∧ (∀ k : ℤ, Measurable (y k)) ∧
      Measurable (antiNoiseLTI s y 0) ∧ Ergodic (ProbabilityTheory.intShift (ℝ × ℝ)) μ ∧
      IsJointlyZeroMeanWSS d y μ ∧ Summable (fun τ : ℤ ↦ |autoCorr x μ τ|) ∧
      Summable (fun τ : ℤ ↦ |autoCorr d μ τ|) ∧ Summable (fun τ : ℤ ↦ |autoCorr y μ τ|) ∧
      Summable (fun τ : ℤ ↦ |crossCorr d y μ τ|) ∧ μ.map (d 0) = gaussianReal 0 v ∧
      MemLp (residualErrorLTI d (antiNoiseLTI s y) 0) 2 μ ∧
      cancellationMutualInfo (antiNoiseLTI s y) d μ 0 ≠ ⊤ ∧
      disturbanceEntropyReal d μ 0 = 1 / 2 ∧ cancellationMutualInfoReal y d μ 0 = 0 ∧
      0 < cancellationMutualInfoReal (antiNoiseLTI s y) d μ 0 ∧
      cancellationMutualInfoReal (antiNoiseLTI s y) d μ 0 < disturbanceEntropyReal d μ 0 ∧
      nmseDB (residualErrorLTI d (antiNoiseLTI s y)) d μ <
        10 * Real.logb 10 (1 - cancellationMutualInfoReal y d μ 0 /
          disturbanceEntropyReal d μ 0) := by
  let c : ℝ := (4 * Real.pi)⁻¹
  have hc_pos : 0 < c := by positivity
  let v₁ : ℝ≥0 := ⟨c, hc_pos.le⟩
  let v₂ : ℝ≥0 := ⟨c, hc_pos.le⟩
  have hv₂ : v₂ ≠ 0 := NNReal.coe_ne_zero.mp hc_pos.ne'
  let v : ℝ≥0 := v₁ + v₂
  have hv : v ≠ 0 := add_ne_zero.mpr (Or.inr hv₂)
  let μ := gaussianPairMeasure v₁ v₂
  let d := primaryDisturbance (scaleTapFilter 1) sumGaussianProcess
  let y : ℤ → (ℤ → ℝ × ℝ) → ℝ := fun n ω ↦ fstGaussianProcess (n + 1) ω
  have hd_eq : d = sumGaussianProcess := primaryDisturbance_scaleTapFilter_one sumGaussianProcess
  have ha_eq : antiNoiseLTI delayOneFilter y = fstGaussianProcess := by
    rw [antiNoiseLTI_delayOneFilter y]; ext n ω; simp [y]
  have hres_eq : residualErrorLTI d (antiNoiseLTI delayOneFilter y) = sndGaussianProcess := by
    ext n ω; rw [residualErrorLTI_apply, hd_eq, ha_eq, sumGaussianProcess_apply]; ring
  have hgauss : μ.map (d 0) = gaussianReal 0 v := hd_eq ▸ map_sumGaussianProcess v₁ v₂ 0
  have hH_eq : disturbanceEntropyReal d μ 0 = 1 / 2 := by
    rw [disturbanceEntropyReal_of_map_eq_gaussianReal hgauss hv]
    have hv_coe : (v : ℝ) = (2 * Real.pi)⁻¹ := by
      change c + c = (2 * Real.pi)⁻¹; dsimp only [c]; ring
    have harg : 2 * Real.pi * Real.exp 1 * (v : ℝ) = Real.exp 1 := by rw [hv_coe]; field_simp
    rw [harg, Real.log_exp]; norm_num
  have hy_meas : ∀ k : ℤ, Measurable (y k) := fun k ↦ measurable_fstGaussianProcess (k + 1)
  have hy_indep : y 0 ⟂ᵢ[μ] d 0 := by
    have hcomp1 : y 0 = Prod.fst ∘ (fun ω : ℤ → ℝ × ℝ ↦ ω (0 + 1)) := by ext ω; simp [y]
    have hcomp2 : d 0 = (fun q : ℝ × ℝ ↦ q.1 + q.2) ∘ (fun ω : ℤ → ℝ × ℝ ↦ ω 0) := by
      ext ω; rw [hd_eq, sumGaussianProcess_apply]; simp
    rw [hcomp1, hcomp2]
    exact indepFun_eval_comp_gaussianPairMeasure v₁ v₂ (by decide : (0 + 1 : ℤ) ≠ 0)
      measurable_fst (measurable_fst.add measurable_snd)
  have hIy_eq : cancellationMutualInfoReal y d μ 0 = 0 :=
    cancellationMutualInfoReal_eq_zero_of_indepFun
      (hy_meas 0).aemeasurable (hd_eq ▸ measurable_sumGaussianProcess 0).aemeasurable hy_indep
  have hIa_eq :
      cancellationMutualInfoReal (antiNoiseLTI delayOneFilter y) d μ 0 = 2⁻¹ * Real.log 2 := by
    rw [ha_eq, hd_eq, cancellationMutualInfoReal_fstGaussianProcess_sumGaussianProcess v₁ hv₂ 0]
    have hdiv : 1 + (v₁ : ℝ) / v₂ = 2 := by change 1 + c / c = 2; rw [div_self hc_pos.ne']; norm_num
    rw [hdiv]
  have hIa_pos : 0 < cancellationMutualInfoReal (antiNoiseLTI delayOneFilter y) d μ 0 := by
    rw [hIa_eq]; exact mul_pos (by norm_num) (Real.log_pos one_lt_two)
  have hIa_lt :
      cancellationMutualInfoReal (antiNoiseLTI delayOneFilter y) d μ 0 <
        disturbanceEntropyReal d μ 0 := by
    rw [hIa_eq, hH_eq]
    have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have hlog_lt : Real.log 2 < 1 := by
      simpa [Real.log_exp] using Real.log_lt_log (by norm_num) hexp1
    linarith
  have hdy_wss : IsJointlyZeroMeanWSS d y μ := by
    have hsf := isJointlyZeroMeanWSS_sumGaussianProcess_fstGaussianProcess v₁ v₂
    have hy_wss : IsZeroMeanWSS y μ := by
      refine ⟨⟨fun n ↦ hsf.2.1.memLp (n + 1),
        fun n ↦ by rw [hsf.2.1.integral_eq_zero (n + 1), hsf.2.1.integral_eq_zero (0 + 1)],
        fun t s' ↦ ?_⟩, fun n ↦ hsf.2.1.integral_eq_zero (n + 1)⟩
      change cov[fstGaussianProcess (t + 1), fstGaussianProcess (s' + 1); μ] =
        cov[fstGaussianProcess (t - s' + 1), fstGaussianProcess (0 + 1); μ]
      have h1 := hsf.2.1.isWeaklyStationary.cov_sub_eq_autocovariance (t + 1) (t - s')
      have h2 := hsf.2.1.isWeaklyStationary.cov_sub_eq_autocovariance (t - s' + 1) (t - s')
      rw [show (t + 1) - (t - s') = s' + 1 by ring] at h1
      rw [show (t - s' + 1) - (t - s') = 0 + 1 by ring] at h2
      rw [h1, h2]
    refine ⟨hd_eq ▸ hsf.1, hy_wss, fun n m ↦ ?_⟩
    rw [hd_eq]
    change ∫ ω, sumGaussianProcess n ω * fstGaussianProcess (m + 1) ω ∂μ =
      ∫ ω, sumGaussianProcess 0 ω * fstGaussianProcess (m - n + 1) ω ∂μ
    rw [hsf.2.2 n (m + 1), show (m + 1) - n = m - n + 1 by ring]
  have hy_auto_sum : Summable (fun τ : ℤ ↦ |autoCorr y μ τ|) := by
    have hauto : ∀ τ : ℤ, autoCorr y μ τ = autoCorr fstGaussianProcess μ τ := fun τ ↦ by
      have h1 := IsWhiteNoise.isZeroMeanWSS (isWhiteNoise_fstGaussianProcess v₁ v₂)
      rw [autoCorr_apply]
      change ∫ ω, fstGaussianProcess (0 + 1) ω * fstGaussianProcess (-τ + 1) ω ∂μ =
        autoCorr fstGaussianProcess μ τ
      rw [show (-τ + 1 : ℤ) = (0 + 1) - τ by ring, h1.integral_mul_sub_eq_autoCorr (0 + 1) τ]
    simp_rw [hauto]
    exact IsWhiteNoise.summable_abs_autoCorr (isWhiteNoise_fstGaussianProcess v₁ v₂)
  have hdy_cross_sum : Summable (fun τ : ℤ ↦ |crossCorr d y μ τ|) := by
    have hcross : ∀ τ : ℤ,
        crossCorr d y μ τ = crossCorr sumGaussianProcess fstGaussianProcess μ (τ - 1) := fun τ ↦ by
      rw [crossCorr_apply, crossCorr_apply, hd_eq]
      change ∫ ω, sumGaussianProcess 0 ω * fstGaussianProcess (-τ + 1) ω ∂μ =
        ∫ ω, sumGaussianProcess 0 ω * fstGaussianProcess (-(τ - 1)) ω ∂μ
      rw [show (-τ + 1 : ℤ) = -(τ - 1) by ring]
    simp_rw [hcross]
    exact (Equiv.subRight 1).summable_iff.mpr
      (summable_abs_crossCorr_sumGaussianProcess_fstGaussianProcess v₁ v₂)
  have hlt : nmseDB (residualErrorLTI d (antiNoiseLTI delayOneFilter y)) d μ <
      10 * Real.logb 10 (1 -
        cancellationMutualInfoReal y d μ 0 / disturbanceEntropyReal d μ 0) := by
    have hpow_d : processPower d μ = 2 * c := by
      rw [hd_eq, processPower_sumGaussianProcess]; change c + c = 2 * c; ring
    have hpow_e : processPower (residualErrorLTI d (antiNoiseLTI delayOneFilter y)) μ = c := by
      rw [hres_eq, processPower_sndGaussianProcess]; rfl
    have hnmse : nmse (residualErrorLTI d (antiNoiseLTI delayOneFilter y)) d μ = 1 / 2 := by
      rw [nmse_apply, hpow_e, hpow_d]; field_simp [hc_pos.ne']
    rw [nmseDB_apply, hnmse, toDecibels_apply, hIy_eq, hH_eq, zero_div, sub_zero, Real.logb_one,
      mul_zero]
    exact mul_neg_of_pos_of_neg (by norm_num)
      (Real.logb_neg (by norm_num) (by norm_num) (by norm_num))
  refine ⟨μ, inferInstance, sumGaussianProcess, d, y, scaleTapFilter 1, delayOneFilter, v, hv, rfl,
    rfl, summable_abs_scaleTapFilter 1, summable_abs_delayOneFilter, rfl,
    hd_eq ▸ measurable_sumGaussianProcess 0, hy_meas, ha_eq ▸ measurable_fstGaussianProcess 0,
    ergodic_intShift_gaussianPairMeasure v₁ v₂, hdy_wss,
    IsWhiteNoise.summable_abs_autoCorr (isWhiteNoise_sumGaussianProcess v₁ v₂),
    hd_eq ▸ IsWhiteNoise.summable_abs_autoCorr (isWhiteNoise_sumGaussianProcess v₁ v₂),
    hy_auto_sum, hdy_cross_sum, hgauss,
    hres_eq ▸ memLp_of_map_eq_gaussianReal (measurable_sndGaussianProcess 0)
      (map_sndGaussianProcess v₁ v₂ 0),
    ha_eq ▸ hd_eq ▸ cancellationMutualInfo_fstGaussianProcess_sumGaussianProcess_ne_top v₁ hv₂ 0,
    hH_eq, hIy_eq, hIa_pos, hIa_lt, hlt⟩

end Counterexamples

end Papers.arxiv_2505_17877

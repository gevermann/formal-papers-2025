module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude Godrèche, Jean-Marc Luck, "The first
   positive position of a lattice random walk", arXiv:2510.17329 (v1),
   https://arxiv.org/abs/2510.17329, DOI: https://doi.org/10.1088/1742-5468/ae2ed2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17329.Defs
public import Papers.arxiv_2510_17329.Factorization
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Topology.Order.IntermediateValue

/-!
# Enhancement Factor and Dilution Invariance of Finite-Range Walks

Formalizes Section 2.2 of `paper.tex` (`arXiv:2510.17329v1`):
Fourier representation of return probabilities `ℙ(x_n = 0)`, summability of the return-probability
series defining the enhancement factor `ℰ`, the inequality `1 ≤ ℰ`, the contour/Fourier integral
formula (`\ref{eoint}`), the unit-circle log-polynomial integral identity, positivity of the real
part of the root product, root-product formulas for `ℰ` (`\ref{eprod}`) and `ℰ √D`
(`\ref{ewdprod}`), and lazy-dilution invariance.

## Main declarations

* `Papers.«arxiv-2510.17329».walkLaw_eval_eq_zero_prob`: Fourier representation of `ℙ(x_n = 0)`.
* `Papers.«arxiv-2510.17329».summable_inv_mul_returnProb`,
  `Papers.«arxiv-2510.17329».one_le_enhancementFactor`: convergence of the defining series and
  lower bound `1 ≤ ℰ` (`\ref{edef}`).
* `Papers.«arxiv-2510.17329».enhancementFactor_eq_exp_integral`: Fourier integral representation
  of `ℰ` (`\ref{eoint}`).
* `Papers.«arxiv-2510.17329».integral_log_unitCircle_eq_zero`: unit-circle logarithmic integral
  identity for `‖y‖ ≤ 1`.
* `Papers.«arxiv-2510.17329».prod_roots_re_pos`,
  `Papers.«arxiv-2510.17329».enhancementFactor_eq_rootEnhancement`,
  `Papers.«arxiv-2510.17329».enhancementFactor_mul_sqrt_diffusionCoeff`: root-product formulas
  (`\ref{eprod}` and `\ref{ewdprod}`).
* `Papers.«arxiv-2510.17329».diluteStepDist_isSymmFiniteRangeStepDist`,
  `Papers.«arxiv-2510.17329».diluteStepDist_invariance`: scaling of `D` and `ℰ` and invariance of
  `ℰ √D` under lazy dilution.

## Source correspondence

* `paper.tex` (`arXiv:2510.17329v1`), Section `\ref{key}`,
  Subsection 2.2 (`\ref{edef}`--`\ref{ewdprod}` and Remark 2).
-/

namespace Papers.arxiv_2510_17329

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter

public section

/-! ### Section 2.2: Return Probabilities and Summability -/

private lemma integral_exp_I_int_mul (k : ℤ) :
    (1 / (2 * Real.pi : ℂ)) *
      ∫ α in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k : ℂ) * α) =
      if k = 0 then 1 else 0 := by
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
    simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      sub_zero, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_one, ↓reduceIte]
    exact one_div_mul_cancel h2pi
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    have hkc : Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    let F : ℝ → ℂ := fun α ↦ Complex.exp (Complex.I * (k : ℂ) * α) / (Complex.I * (k : ℂ))
    have hderiv : ∀ α ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (Complex.exp (Complex.I * (k : ℂ) * α)) α := fun α _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (k : ℂ) * (t : ℂ)) (Complex.I * (k : ℂ)) α := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := α)).const_mul (Complex.I * (k : ℂ))
      have h2 := (h1.cexp).div_const (Complex.I * (k : ℂ))
      rwa [mul_div_cancel_right₀ _ hkc] at h2
    have hint : IntervalIntegrable (fun α : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * α))
        volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hper : Complex.exp (Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have harg : Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [harg, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    dsimp [F]
    rw [hper]
    simp

private lemma integral_exp_stepPMF {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (α : ℝ) :
    ∫ x : ℤ, Complex.exp (Complex.I * (x : ℂ) * α) ∂(stepPMF hρ).toMeasure =
      (stepFourier K ρ α : ℂ) := by
  have hint : Integrable (fun x : ℤ ↦ Complex.exp (Complex.I * (x : ℂ) * α))
      (stepPMF hρ).toMeasure :=
    Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
      (Filter.Eventually.of_forall fun x ↦ by
        rw [show Complex.I * (x : ℂ) * α = (((x : ℝ) * α : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I])
  rw [PMF.integral_eq_tsum _ _ hint, tsum_eq_sum (s := Finset.Icc (-(K : ℤ)) K)]
  · rw [← stepGenFun_exp_I_mul hρ α, stepGenFun_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [stepPMF_apply, ENNReal.toReal_ofReal (hρ.nonneg k), Complex.real_smul,
      ← Complex.exp_int_mul]
    congr 2; ring
  · intro k hk
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
    have habs : (K : ℤ) < |k| := by
      rcases hk with hlt | hgt
      · exact lt_abs.mpr (Or.inr (by omega))
      · exact lt_abs.mpr (Or.inl hgt)
    simp [stepPMF_apply, hρ.support_subset k habs]

private lemma integral_exp_convolutionPower {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (n : ℕ) (α : ℝ) :
    ∫ x : ℤ, Complex.exp (Complex.I * (x : ℂ) * α) ∂((stepPMF hρ).toMeasure.convolutionPower n) =
      (stepFourier K ρ α : ℂ) ^ n := by
  induction n with
  | zero =>
    rw [Measure.convolutionPower_zero, integral_dirac]
    simp
  | succ n ih =>
    rw [Measure.convolutionPower_succ, pow_succ, ← ih, ← integral_exp_stepPMF hρ α]
    have hconv : ((stepPMF hρ).toMeasure.convolutionPower n ∗ (stepPMF hρ).toMeasure) =
        (((stepPMF hρ).toMeasure.convolutionPower n).prod (stepPMF hρ).toMeasure).map
          (fun p : ℤ × ℤ ↦ p.1 + p.2) := rfl
    rw [hconv, integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop))]
    have hprod : (fun p : ℤ × ℤ ↦ Complex.exp (Complex.I * ((p.1 + p.2 : ℤ) : ℂ) * α)) =
        (fun p : ℤ × ℤ ↦ Complex.exp (Complex.I * (p.1 : ℂ) * α) *
          Complex.exp (Complex.I * (p.2 : ℂ) * α)) := by
      ext p; push_cast; rw [← Complex.exp_add]; congr 1; ring
    rw [hprod]
    exact integral_prod_mul (fun x : ℤ ↦ Complex.exp (Complex.I * (x : ℂ) * α))
      (fun x : ℤ ↦ Complex.exp (Complex.I * (x : ℂ) * α))

/-- Fourier integral formula `ℙ(x_n = 0) = (1 / (2 π)) ∫_0^{2π} ρ̃(α)^n dα` for `n`-step
return to the origin. -/
theorem walkLaw_eval_eq_zero_prob {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (n : ℕ) :
    (walkLaw hρ).real {ω : ℕ → ℤ | ω n = 0} =
      (1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi), stepFourier K ρ α ^ n := by
  have hprob : (walkLaw hρ) {ω : ℕ → ℤ | ω n = 0} =
      ((stepPMF hρ).toMeasure.convolutionPower n) {0} := by
    rw [walkLaw_def, Measure.markovChainLaw_setOf_apply_eq_comp, Measure.additiveWalk_pow,
      Measure.bind_apply (m := Measure.dirac (0 : ℤ)) (measurableSet_singleton 0)
        (ProbabilityTheory.Kernel.aemeasurable _),
      lintegral_dirac, Measure.additiveWalk_apply' _ _ (measurableSet_singleton 0)]
    congr 1; ext x; simp
  have hreal : ((walkLaw hρ).real {ω : ℕ → ℤ | ω n = 0} : ℂ) =
      ((((stepPMF hρ).toMeasure.convolutionPower n) {0}).toReal : ℂ) := by
    rw [Measure.real_def, hprob]
  have hfub : ∫ α in (0 : ℝ)..(2 * Real.pi),
      (∫ x : ℤ, Complex.exp (Complex.I * (x : ℂ) * α)
        ∂((stepPMF hρ).toMeasure.convolutionPower n)) =
      ∫ x : ℤ, (∫ α in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (x : ℂ) * α)) ∂((stepPMF hρ).toMeasure.convolutionPower n) := by
    simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    refine integral_integral_swap ?_
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
      (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry]
    rw [show Complex.I * (p.2 : ℂ) * (p.1 : ℂ) =
      (((p.2 : ℝ) * p.1 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hcomplex : ((walkLaw hρ).real {ω : ℕ → ℤ | ω n = 0} : ℂ) =
      (((1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi), stepFourier K ρ α ^ n : ℝ) : ℂ) := by
    rw [hreal]
    have hcast_int : (((1 / (2 * Real.pi)) *
        ∫ α in (0 : ℝ)..(2 * Real.pi), stepFourier K ρ α ^ n : ℝ) : ℂ) =
        (1 / (2 * Real.pi : ℂ)) *
          ∫ α in (0 : ℝ)..(2 * Real.pi), (stepFourier K ρ α : ℂ) ^ n := by
      rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
        Complex.ofReal_ofNat, ← intervalIntegral.integral_ofReal]
      congr 2; ext α; push_cast; rfl
    rw [hcast_int]
    simp_rw [← integral_exp_convolutionPower hρ n]
    rw [hfub, ← integral_const_mul]
    simp_rw [integral_exp_I_int_mul]
    have hind : (fun a : ℤ ↦ if a = 0 then (1 : ℂ) else 0) =
        ({0} : Set ℤ).indicator (fun _ ↦ (1 : ℂ)) := by
      ext a; simp [Pi.single_apply]
    rw [hind, integral_indicator_const (1 : ℂ) (measurableSet_singleton (0 : ℤ))]
    simp [Measure.real_def]
  exact Complex.ofReal_inj.mp hcomplex

private lemma one_sub_cos_ge_sq_div_pi_sq {α : ℝ} (hα1 : -Real.pi ≤ α) (hα2 : α ≤ Real.pi) :
    2 / Real.pi ^ 2 * α ^ 2 ≤ 1 - Real.cos α := by
  have hhalf_abs : |α / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2),
      div_le_div_iff_of_pos_right (two_pos : (0 : ℝ) < 2), abs_le]
    exact ⟨hα1, hα2⟩
  have hsin_ge := Real.mul_abs_le_abs_sin hhalf_abs
  have hcos_id : 1 - Real.cos α = 2 * Real.sin (α / 2) ^ 2 := by
    have h := Real.cos_two_mul (α / 2)
    have hsq := Real.sin_sq_add_cos_sq (α / 2)
    rw [show 2 * (α / 2) = α by ring] at h
    linarith
  rw [hcos_id]
  have hsq_le : (2 / Real.pi * |α / 2|) ^ 2 ≤ Real.sin (α / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (α / 2))]
    exact pow_le_pow_left₀ (by positivity) hsin_ge 2
  have hsimp : 2 * (2 / Real.pi * |α / 2|) ^ 2 = 2 / Real.pi ^ 2 * α ^ 2 := by
    rw [mul_pow, sq_abs, div_pow]; ring
  linarith

private lemma one_sub_cos_pos_of_mem_Ioo {α : ℝ} (h1 : 0 < α) (h2 : α < 2 * Real.pi) :
    0 < 1 - Real.cos α := by
  have hpi := Real.pi_pos
  rcases le_or_gt α Real.pi with hle | hgt
  · have hsq := one_sub_cos_ge_sq_div_pi_sq (by linarith) hle
    have hsq_pos : 0 < 2 / Real.pi ^ 2 * α ^ 2 := by positivity
    linarith
  · have hcos_eq : 1 - Real.cos α = 1 - Real.cos (2 * Real.pi - α) := by
      rw [Real.cos_two_pi_sub]
    rw [hcos_eq]
    have hsq := one_sub_cos_ge_sq_div_pi_sq (α := 2 * Real.pi - α) (by linarith) (by linarith)
    have hsub : 0 < 2 * Real.pi - α := by linarith
    have hsq_pos : 0 < 2 / Real.pi ^ 2 * (2 * Real.pi - α) ^ 2 := by positivity
    linarith

private lemma ae_ne_two_pi :
    ∀ᵐ α ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi))), α ≠ 2 * Real.pi := by
  rw [ae_restrict_iff' measurableSet_Ioc, ae_iff]
  refine measure_mono_null (fun α hα ↦ ?_) (@Real.volume_singleton (2 * Real.pi))
  simp only [Set.mem_ofPred_eq, Classical.not_imp, Decidable.not_not] at hα
  exact hα.2

private lemma abs_stepFourier_le_max_exp {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) {α : ℝ} (hα1 : -Real.pi ≤ α) (hα2 : α ≤ Real.pi) :
    |stepFourier K ρ α| ≤
      max (Real.exp (-(4 * ρ 1 / Real.pi ^ 2) * α ^ 2))
        (Real.exp (-(4 * ρ 1 / Real.pi ^ 2) * (Real.pi - |α|) ^ 2)) := by
  set c : ℝ := 4 * ρ 1 / Real.pi ^ 2
  have hρ1 : 0 ≤ ρ 1 := le_of_lt hρ.pos_one
  have h1 : stepFourier K ρ α ≤ Real.exp (-c * α ^ 2) := by
    have hge1 := one_sub_stepFourier_ge hρ α
    have hge2 := one_sub_cos_ge_sq_div_pi_sq hα1 hα2
    have hmul : 2 * ρ 1 * (2 / Real.pi ^ 2 * α ^ 2) ≤ 2 * ρ 1 * (1 - Real.cos α) :=
      mul_le_mul_of_nonneg_left hge2 (by positivity)
    have hexp := Real.add_one_le_exp (-c * α ^ 2)
    have hc : 2 * ρ 1 * (2 / Real.pi ^ 2 * α ^ 2) = c * α ^ 2 := by dsimp [c]; ring
    linarith
  have h2 : -stepFourier K ρ α ≤ Real.exp (-c * (Real.pi - |α|) ^ 2) := by
    have hβ1 : -Real.pi ≤ Real.pi - |α| := by linarith [abs_nonneg α, abs_le.mpr ⟨hα1, hα2⟩]
    have hβ2 : Real.pi - |α| ≤ Real.pi := by linarith [abs_nonneg α]
    have hcos_eq : 1 + Real.cos α = 1 - Real.cos (Real.pi - |α|) := by
      rw [Real.cos_pi_sub, Real.cos_abs]; ring
    have hge1 := one_add_stepFourier_ge hρ α
    have hge2 := one_sub_cos_ge_sq_div_pi_sq hβ1 hβ2
    rw [← hcos_eq] at hge2
    have hmul : 2 * ρ 1 * (2 / Real.pi ^ 2 * (Real.pi - |α|) ^ 2) ≤ 2 * ρ 1 * (1 + Real.cos α) :=
      mul_le_mul_of_nonneg_left hge2 (by positivity)
    have hexp := Real.add_one_le_exp (-c * (Real.pi - |α|) ^ 2)
    have hc : 2 * ρ 1 * (2 / Real.pi ^ 2 * (Real.pi - |α|) ^ 2) =
        c * (Real.pi - |α|) ^ 2 := by dsimp [c]; ring
    linarith
  rw [abs_le]
  exact ⟨by linarith [le_max_right (Real.exp (-c * α ^ 2)) (Real.exp (-c * (Real.pi - |α|) ^ 2))],
    by linarith [le_max_left (Real.exp (-c * α ^ 2)) (Real.exp (-c * (Real.pi - |α|) ^ 2))]⟩

private lemma returnProb_le_inv_sqrt {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (n : ℕ) :
    (walkLaw hρ).real {ω : ℕ → ℤ | ω (n + 1) = 0} ≤
      (1 / Real.sqrt (Real.pi * (4 * ρ 1 / Real.pi ^ 2))) * ((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
  let c : ℝ := 4 * ρ 1 / Real.pi ^ 2
  have hc_pos : 0 < c := by have := hρ.pos_one; have := Real.pi_pos; positivity
  let m : ℝ := ((n + 1 : ℕ) : ℝ)
  have hm_pos : 0 < m := by positivity
  have hmc_pos : 0 < m * c := mul_pos hm_pos hc_pos
  have hper : Function.Periodic (fun α : ℝ ↦ stepFourier K ρ α ^ (n + 1)) (2 * Real.pi) := by
    intro α
    dsimp only
    congr 1
    simp only [stepFourier_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    rw [mul_add, ← Real.cos_periodic.int_mul k ((k : ℝ) * α)]
  have hint_shift : ∫ α in (0 : ℝ)..(2 * Real.pi), stepFourier K ρ α ^ (n + 1) =
      ∫ α in (-Real.pi)..Real.pi, stepFourier K ρ α ^ (n + 1) := by
    have h := hper.intervalIntegral_add_eq (-Real.pi) 0
    simpa [show (-Real.pi : ℝ) + 2 * Real.pi = Real.pi by ring] using h.symm
  let g1 : ℝ → ℝ := fun α ↦ Real.exp (-(m * c) * α ^ 2)
  let g2 : ℝ → ℝ := fun α ↦ Real.exp (-(m * c) * (Real.pi - |α|) ^ 2)
  have hdom : ∀ α ∈ Set.Icc (-Real.pi) Real.pi,
      stepFourier K ρ α ^ (n + 1) ≤ g1 α + g2 α := fun α hα ↦ by
    have hmax := abs_stepFourier_le_max_exp hρ hα.1 hα.2
    calc
      stepFourier K ρ α ^ (n + 1) ≤ |stepFourier K ρ α ^ (n + 1)| := le_abs_self _
      _ = |stepFourier K ρ α| ^ (n + 1) := abs_pow _ _
      _ ≤ (max (Real.exp (-c * α ^ 2)) (Real.exp (-c * (Real.pi - |α|) ^ 2))) ^ (n + 1) :=
          pow_le_pow_left₀ (abs_nonneg _) hmax (n + 1)
      _ ≤ g1 α + g2 α := by
          rcases le_total (Real.exp (-c * α ^ 2)) (Real.exp (-c * (Real.pi - |α|) ^ 2)) with
            hle | hle
          · rw [max_eq_right hle, ← Real.exp_nat_mul]
            have hmul : ((n + 1 : ℕ) : ℝ) * (-c * (Real.pi - |α|) ^ 2) =
                -(m * c) * (Real.pi - |α|) ^ 2 := by dsimp [m]; ring
            rw [hmul]; linarith [Real.exp_pos (-(m * c) * α ^ 2)]
          · rw [max_eq_left hle, ← Real.exp_nat_mul]
            have hmul : ((n + 1 : ℕ) : ℝ) * (-c * α ^ 2) = -(m * c) * α ^ 2 := by dsimp [m]; ring
            rw [hmul]; linarith [Real.exp_pos (-(m * c) * (Real.pi - |α|) ^ 2)]
  have hg1_int : Integrable g1 volume := integrable_exp_neg_mul_sq hmc_pos
  have hg2_int : Integrable g2 volume := by
    have hsplit : g2 = fun α ↦ if 0 ≤ α then Real.exp (-(m * c) * (α - Real.pi) ^ 2)
        else Real.exp (-(m * c) * (α + Real.pi) ^ 2) := by
      ext α; dsimp [g2]
      split_ifs with h0
      · rw [abs_of_nonneg h0]; congr 1; ring
      · rw [abs_of_neg (not_le.mp h0)]; congr 1; ring
    have ha : Integrable (fun α : ℝ ↦ Real.exp (-(m * c) * (α - Real.pi) ^ 2)) volume :=
      hg1_int.comp_sub_right Real.pi
    have hb : Integrable (fun α : ℝ ↦ Real.exp (-(m * c) * (α + Real.pi) ^ 2)) volume :=
      hg1_int.comp_add_right Real.pi
    rw [hsplit]
    exact Integrable.piecewise (μ := volume) measurableSet_Ici.nullMeasurableSet
      ha.integrableOn hb.integrableOn
  have hg2_eq : ∫ α in (-Real.pi)..Real.pi, g2 α = ∫ α in (-Real.pi)..Real.pi, g1 α := by
    have hadj2 := intervalIntegral.integral_add_adjacent_intervals
      (hg2_int.intervalIntegrable (a := -Real.pi) (b := 0))
      (hg2_int.intervalIntegrable (a := 0) (b := Real.pi))
    have hadj1 := intervalIntegral.integral_add_adjacent_intervals
      (hg1_int.intervalIntegrable (a := -Real.pi) (b := 0))
      (hg1_int.intervalIntegrable (a := 0) (b := Real.pi))
    have hl : ∫ α in (-Real.pi)..0, g2 α = ∫ α in 0..Real.pi, g1 α := by
      have hcongr : ∫ α in (-Real.pi)..0, g2 α = ∫ α in (-Real.pi)..0, g1 (α + Real.pi) := by
        refine intervalIntegral.integral_congr fun α hα ↦ ?_
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hα
        dsimp [g1, g2]
        by_cases h0 : α = 0
        · subst h0; simp
        · rw [abs_of_neg (lt_of_le_of_ne hα.2 h0)]; congr 1; ring
      rw [hcongr, intervalIntegral.integral_comp_add_right g1 Real.pi]; simp
    have hr : ∫ α in 0..Real.pi, g2 α = ∫ α in (-Real.pi)..0, g1 α := by
      have hcongr : ∫ α in 0..Real.pi, g2 α = ∫ α in 0..Real.pi, g1 (α - Real.pi) := by
        refine intervalIntegral.integral_congr fun α hα ↦ ?_
        rw [Set.uIcc_of_le Real.pi_pos.le] at hα
        dsimp [g1, g2]
        rw [abs_of_nonneg hα.1]; congr 1; ring
      rw [hcongr, intervalIntegral.integral_comp_sub_right g1 Real.pi]; simp
    linarith
  have hg1_le : ∫ α in (-Real.pi)..Real.pi, g1 α ≤ Real.sqrt (Real.pi / (m * c)) := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), ← integral_gaussian (m * c)]
    exact setIntegral_le_integral hg1_int (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
  have hcont_f : IntervalIntegrable (fun α : ℝ ↦ stepFourier K ρ α ^ (n + 1)) volume
      (-Real.pi) Real.pi :=
    Continuous.intervalIntegrable (by
      have h : (fun α : ℝ ↦ stepFourier K ρ α ^ (n + 1)) =
          fun α ↦ (∑ k ∈ Finset.Icc (-(K : ℤ)) K, ρ k * Real.cos ((k : ℝ) * α)) ^ (n + 1) := by
        ext α; rw [stepFourier_def]
      rw [h]; fun_prop) (-Real.pi) Real.pi
  have hint_mono := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hcont_f
    ((hg1_int.add hg2_int).intervalIntegrable) hdom
  have hadd_g : ∫ α in (-Real.pi)..Real.pi, (g1 α + g2 α) =
      (∫ α in (-Real.pi)..Real.pi, g1 α) + (∫ α in (-Real.pi)..Real.pi, g2 α) :=
    intervalIntegral.integral_add (hg1_int.intervalIntegrable) (hg2_int.intervalIntegrable)
  dsimp only [Pi.add_apply] at hint_mono
  rw [hadd_g, hg2_eq] at hint_mono
  rw [walkLaw_eval_eq_zero_prob hρ (n + 1), hint_shift]
  have hsqrt_id : (1 / (2 * Real.pi)) * (2 * Real.sqrt (Real.pi / (m * c))) =
      (1 / Real.sqrt (Real.pi * c)) * m ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul hm_pos.le, Real.sqrt_mul Real.pi_pos.le,
      Real.rpow_neg hm_pos.le, ← Real.sqrt_eq_rpow]
    have hpi_sq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_pos.le
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
    have hc_ne : Real.sqrt c ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc_pos)
    have hm_ne : Real.sqrt m ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hm_pos)
    field_simp [hpi_ne, hc_ne, hm_ne]
    nlinarith [hpi_sq]
  calc
    (1 / (2 * Real.pi)) * ∫ α in (-Real.pi)..Real.pi, stepFourier K ρ α ^ (n + 1)
        ≤ (1 / (2 * Real.pi)) * (2 * Real.sqrt (Real.pi / (m * c))) := by
          have h2pi_pos : 0 < 1 / (2 * Real.pi) := by have := Real.pi_pos; positivity
          nlinarith
    _ = (1 / Real.sqrt (Real.pi * (4 * ρ 1 / Real.pi ^ 2))) * ((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
          hsqrt_id

/-- Summability of `∑_{n ≥ 1} (1 / n) ℙ(x_n = 0)` defining the enhancement exponent. -/
theorem summable_inv_mul_returnProb {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) :
    Summable (fun n : ℕ ↦
      (1 / ((n + 1 : ℕ) : ℝ)) * (walkLaw hρ).real {ω : ℕ → ℤ | ω (n + 1) = 0}) := by
  let C : ℝ := 1 / Real.sqrt (Real.pi * (4 * ρ 1 / Real.pi ^ 2))
  have hbase : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).comp_injective
      (add_left_injective 1)
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (by positivity) measureReal_nonneg)
    (fun n ↦ ?_) (hbase.mul_left C)
  have hle := returnProb_le_inv_sqrt hρ n
  let m : ℝ := ((n + 1 : ℕ) : ℝ)
  have hm_pos : 0 < m := by positivity
  have hpow : (1 / m) * (C * m ^ (-(1 / 2 : ℝ))) = C * (m ^ (3 / 2 : ℝ))⁻¹ := by
    rw [one_div, ← Real.rpow_neg_one m, ← mul_assoc, mul_comm (m ^ (-1 : ℝ)) C, mul_assoc,
      ← Real.rpow_add hm_pos, show (-1 : ℝ) + -(1 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num,
      Real.rpow_neg hm_pos.le]
  calc
    (1 / m) * (walkLaw hρ).real {ω : ℕ → ℤ | ω (n + 1) = 0}
        ≤ (1 / m) * (C * m ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = C * (m ^ (3 / 2 : ℝ))⁻¹ := hpow

/-- Lower bound `1 ≤ ℰ` on the enhancement factor from nonnegative return probabilities. -/
theorem one_le_enhancementFactor {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) :
    1 ≤ enhancementFactor hρ := by
  rw [enhancementFactor_def, ← Real.exp_zero, Real.exp_le_exp]
  refine mul_nonneg (by positivity) (tsum_nonneg fun n ↦ ?_)
  exact mul_nonneg (by positivity) measureReal_nonneg

/-! ### Section 2.2: Contour / Fourier Integral Identity -/

private lemma intervalIntegrable_log_one_sub_cos :
    IntervalIntegrable (fun α : ℝ ↦ Real.log (1 - Real.cos α)) volume 0 (2 * Real.pi) := by
  have hint1 : IntervalIntegrable (fun α : ℝ ↦ Real.log (1 - Real.cos α)) volume 0 Real.pi := by
    have hlog := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := Real.pi)).abs
    have hdom : IntervalIntegrable (fun α : ℝ ↦ |Real.log (2 / Real.pi ^ 2)| + 2 * |Real.log α| +
        Real.log 2) volume 0 Real.pi :=
      (intervalIntegrable_const.add (hlog.const_mul 2)).add intervalIntegrable_const
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le] at hdom ⊢
    refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with α hα
    have hα_pos : 0 < α := hα.1
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hsq_pos : 0 < 2 / Real.pi ^ 2 * α ^ 2 := by positivity
    have hpos : 0 < 1 - Real.cos α := by
      have hsq := one_sub_cos_ge_sq_div_pi_sq (by linarith) hα.2
      linarith
    have hlow : Real.log (2 / Real.pi ^ 2) + 2 * Real.log α ≤ Real.log (1 - Real.cos α) := by
      have h := Real.log_le_log hsq_pos (one_sub_cos_ge_sq_div_pi_sq (by linarith) hα.2)
      rw [Real.log_mul (by positivity) (ne_of_gt (sq_pos_of_ne_zero (ne_of_gt hα_pos))),
        Real.log_pow] at h
      simpa using h
    have hhigh : Real.log (1 - Real.cos α) ≤ Real.log 2 :=
      Real.log_le_log hpos (by linarith [Real.neg_one_le_cos α])
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le (Real.log (2 / Real.pi ^ 2)), neg_abs_le (Real.log α),
        Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)],
      by linarith [abs_nonneg (Real.log (2 / Real.pi ^ 2)), abs_nonneg (Real.log α)]⟩
  have hint2 : IntervalIntegrable (fun α : ℝ ↦ Real.log (1 - Real.cos α)) volume
      Real.pi (2 * Real.pi) := by
    have hcomp := hint1.comp_sub_left (2 * Real.pi)
    rw [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] at hcomp
    refine hcomp.symm.congr fun α _ ↦ ?_
    rw [Real.cos_two_pi_sub]
  exact hint1.trans hint2

private lemma intervalIntegrable_log_one_sub_stepFourier {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) :
    IntervalIntegrable (fun α : ℝ ↦ Real.log (1 - stepFourier K ρ α)) volume 0 (2 * Real.pi) := by
  have hdom : IntervalIntegrable
      (fun α : ℝ ↦ |Real.log (2 * ρ 1)| + |Real.log (1 - Real.cos α)| + Real.log 2)
      volume 0 (2 * Real.pi) :=
    (intervalIntegrable_const.add intervalIntegrable_log_one_sub_cos.abs).add
      intervalIntegrable_const
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)] at hdom ⊢
  refine hdom.mono' (Measurable.aestronglyMeasurable (by
    have h : (fun α : ℝ ↦ Real.log (1 - stepFourier K ρ α)) =
        fun α ↦ Real.log (1 - ∑ k ∈ Finset.Icc (-(K : ℤ)) K, ρ k * Real.cos ((k : ℝ) * α)) := by
      ext α; rw [stepFourier_def]
    rw [h]; fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_ne_two_pi] with α hα hne
  have hcos_pos : 0 < 1 - Real.cos α :=
    one_sub_cos_pos_of_mem_Ioo hα.1 (lt_of_le_of_ne hα.2 hne)
  have hpos : 0 < 1 - stepFourier K ρ α := by
    have := hρ.pos_one; have := one_sub_stepFourier_ge hρ α; nlinarith
  have hlow : Real.log (2 * ρ 1) + Real.log (1 - Real.cos α) ≤
      Real.log (1 - stepFourier K ρ α) := by
    have h := Real.log_le_log (mul_pos (by have := hρ.pos_one; positivity) hcos_pos)
      (one_sub_stepFourier_ge hρ α)
    rwa [Real.log_mul (by have := hρ.pos_one; positivity) (ne_of_gt hcos_pos)] at h
  have hhigh : Real.log (1 - stepFourier K ρ α) ≤ Real.log 2 :=
    Real.log_le_log hpos (by linarith [neg_abs_le (stepFourier K ρ α), abs_stepFourier_le_one hρ α])
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [neg_abs_le (Real.log (2 * ρ 1)), neg_abs_le (Real.log (1 - Real.cos α)),
      Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)],
    by linarith [abs_nonneg (Real.log (2 * ρ 1)), abs_nonneg (Real.log (1 - Real.cos α))]⟩

/-- Fourier logarithmic integral representation of the enhancement factor `ℰ`. -/
theorem enhancementFactor_eq_exp_integral {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) :
    enhancementFactor hρ =
      Real.exp (-(1 / 2 : ℝ) *
        ((1 / (2 * Real.pi)) *
          ∫ α in (0 : ℝ)..(2 * Real.pi), Real.log (1 - stepFourier K ρ α))) := by
  let a : ℕ → ℝ := fun n ↦
    (1 / ((n + 1 : ℕ) : ℝ)) * (walkLaw hρ).real {ω : ℕ → ℤ | ω (n + 1) = 0}
  let r : ℕ → ℝ := fun m ↦ 1 - 1 / ((m + 2 : ℕ) : ℝ)
  have hr_bounds : ∀ m : ℕ, 1 / 2 ≤ r m ∧ r m < 1 := fun m ↦ by
    dsimp [r]
    have hm2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
    have hdiv_le : 1 / ((m + 2 : ℕ) : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hm2
    have hdiv_pos : 0 < 1 / ((m + 2 : ℕ) : ℝ) := by positivity
    exact ⟨by linarith, by linarith⟩
  have hr_tendsto : Tendsto r atTop (nhds 1) := by
    have hinv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    have hr_eq : r = fun m : ℕ ↦ 1 - (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1) := by
      ext m; dsimp only [r]; push_cast; ring
    rw [hr_eq]
    simpa using tendsto_const_nhds.sub hinv
  have hfixed_r : ∀ m : ℕ,
      (∑' n : ℕ, r m ^ (n + 1) * a n) =
        -(1 / (2 * Real.pi)) *
          ∫ α in (0 : ℝ)..(2 * Real.pi), Real.log (1 - r m * stepFourier K ρ α) := fun m ↦ by
    rcases hr_bounds m with ⟨hr_ge, hr_lt⟩
    have hr_pos : 0 < r m := by linarith
    have hsum_r : Summable (fun n : ℕ ↦ r m ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) := by
      have hs := (Real.hasSum_pow_div_log_of_abs_lt_one
        (abs_lt.mpr ⟨by linarith, hr_lt⟩)).summable
      simpa [Nat.cast_add, Nat.cast_one] using hs
    let F : ℕ → ℝ → ℝ := fun n α ↦
      (r m * stepFourier K ρ α) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)
    have hF_int : ∀ n : ℕ,
        Integrable (F n) (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := fun n ↦ by
      have hc : Continuous (F n) := by
        have h : F n = fun α ↦ (r m * ∑ k ∈ Finset.Icc (-(K : ℤ)) K,
            ρ k * Real.cos ((k : ℝ) * α)) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
          ext α; dsimp [F]; rw [stepFourier_def]
        rw [h]; fun_prop
      exact hc.integrableOn_Ioc
    have hF_norm_sum : Summable (fun n : ℕ ↦
        ∫ α in Set.Ioc 0 (2 * Real.pi), ‖F n α‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun n ↦ ?_) (hsum_r.mul_left (2 * Real.pi))
      have hle_pt : ∀ α : ℝ, ‖F n α‖ ≤ r m ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := fun α ↦ by
        rw [Real.norm_eq_abs]
        dsimp [F]
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)),
          abs_pow, abs_mul, abs_of_pos hr_pos]
        exact div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (by positivity)
            (mul_le_of_le_one_right hr_pos.le (abs_stepFourier_le_one hρ α)) _) (by positivity)
      calc
        ∫ α in Set.Ioc 0 (2 * Real.pi), ‖F n α‖
            ≤ ∫ _ in Set.Ioc 0 (2 * Real.pi), (r m ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) :=
              setIntegral_mono_on (hF_int n).norm (integrableOn_const measure_Ioc_lt_top.ne)
                measurableSet_Ioc fun α _ ↦ hle_pt α
        _ = (2 * Real.pi) * (r m ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) := by
              simp [max_eq_left (by positivity : (0 : ℝ) ≤ 2 * Real.pi), smul_eq_mul]
    have hfub := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_norm_sum
    have hpt_tsum : ∀ α : ℝ,
        (∑' n : ℕ, F n α) = -Real.log (1 - r m * stepFourier K ρ α) := fun α ↦ by
      have habs : |r m * stepFourier K ρ α| < 1 := by
        rw [abs_mul, abs_of_pos hr_pos]
        exact lt_of_le_of_lt (mul_le_of_le_one_right hr_pos.le (abs_stepFourier_le_one hρ α)) hr_lt
      have hs := (Real.hasSum_pow_div_log_of_abs_lt_one habs).tsum_eq
      simpa [F, Nat.cast_add, Nat.cast_one] using hs
    simp_rw [hpt_tsum] at hfub
    rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hfub
    have hterm_eq : ∀ n : ℕ, (1 / (2 * Real.pi)) * (∫ α in Set.Ioc 0 (2 * Real.pi), F n α) =
        r m ^ (n + 1) * a n := fun n ↦ by
      rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      have hpull : ∫ α in (0 : ℝ)..(2 * Real.pi), F n α =
          (r m ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
            ∫ α in (0 : ℝ)..(2 * Real.pi), stepFourier K ρ α ^ (n + 1) := by
        have h : (fun α : ℝ ↦ F n α) =
            fun α ↦ (r m ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) * stepFourier K ρ α ^ (n + 1) := by
          ext α; dsimp [F]; rw [mul_pow]; ring
        rw [h, intervalIntegral.integral_const_mul]
      rw [hpull]
      dsimp [a]
      rw [walkLaw_eval_eq_zero_prob hρ (n + 1)]
      ring
    have hmul := congrArg (fun x : ℝ ↦ (1 / (2 * Real.pi)) * x) hfub
    rw [← tsum_mul_left] at hmul
    simp_rw [hterm_eq] at hmul
    rw [hmul, intervalIntegral.integral_neg]
    ring
  have hlim_lhs :
      Tendsto (fun m : ℕ ↦ ∑' n : ℕ, r m ^ (n + 1) * a n) atTop (nhds (∑' n : ℕ, a n)) := by
    refine tendsto_tsum_of_dominated_convergence (summable_inv_mul_returnProb hρ)
      (fun n ↦ ?_) (Filter.Eventually.of_forall fun m n ↦ ?_)
    · simpa using (hr_tendsto.pow (n + 1)).mul_const (a n)
    · rcases hr_bounds m with ⟨hr_ge, hr_lt⟩
      have ha_nn : 0 ≤ a n := mul_nonneg (by positivity) measureReal_nonneg
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (by linarith) _) ha_nn)]
      exact mul_le_of_le_one_left ha_nn (pow_le_one₀ (by linarith) hr_lt.le)
  have hlim_rhs : Tendsto (fun m : ℕ ↦ -(1 / (2 * Real.pi)) *
      ∫ α in (0 : ℝ)..(2 * Real.pi), Real.log (1 - r m * stepFourier K ρ α)) atTop
      (nhds (-(1 / (2 * Real.pi)) *
        ∫ α in (0 : ℝ)..(2 * Real.pi), Real.log (1 - stepFourier K ρ α))) := by
    refine Tendsto.const_mul _ ?_
    let bound : ℝ → ℝ := fun α ↦
      |Real.log ((1 / 2) * (1 - stepFourier K ρ α))| + Real.log 2
    have hbound_int : IntervalIntegrable bound volume 0 (2 * Real.pi) := by
      have hcongr : IntervalIntegrable
          (fun α : ℝ ↦ |Real.log (1 / 2) + Real.log (1 - stepFourier K ρ α)| + Real.log 2)
          volume 0 (2 * Real.pi) :=
        (intervalIntegrable_const.add (intervalIntegrable_log_one_sub_stepFourier hρ)).abs.add
          intervalIntegrable_const
      refine hcongr.congr_ae ?_
      rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_ne_two_pi] with α hα hne
      have hpos : 0 < 1 - stepFourier K ρ α := by
        have := hρ.pos_one; have := one_sub_stepFourier_ge hρ α
        have := one_sub_cos_pos_of_mem_Ioo hα.1 (lt_of_le_of_ne hα.2 hne)
        nlinarith
      dsimp [bound]
      rw [Real.log_mul (by norm_num) (ne_of_gt hpos)]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence bound
      (Filter.Eventually.of_forall fun m ↦ Measurable.aestronglyMeasurable (by
        have h : (fun α : ℝ ↦ Real.log (1 - r m * stepFourier K ρ α)) =
            fun α ↦ Real.log (1 - r m *
              ∑ k ∈ Finset.Icc (-(K : ℤ)) K, ρ k * Real.cos ((k : ℝ) * α)) := by
          ext α; rw [stepFourier_def]
        rw [h]; fun_prop))
      (Filter.Eventually.of_forall fun m ↦ ?_) hbound_int ?_
    · rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        ← ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_ne_two_pi] with α hα hne
      rcases hr_bounds m with ⟨hr_ge, hr_lt⟩
      have hpos : 0 < 1 - stepFourier K ρ α := by
        have := hρ.pos_one; have := one_sub_stepFourier_ge hρ α
        have := one_sub_cos_pos_of_mem_Ioo hα.1 (lt_of_le_of_ne hα.2 hne)
        nlinarith
      have hlow_arg : (1 / 2) * (1 - stepFourier K ρ α) ≤ 1 - r m * stepFourier K ρ α := by
        have h1 : 1 - r m * stepFourier K ρ α =
            (1 - r m) + r m * (1 - stepFourier K ρ α) := by ring
        rw [h1]; nlinarith
      have hhigh_arg : 1 - r m * stepFourier K ρ α ≤ 2 := by
        have habs := abs_le.mp (abs_stepFourier_le_one hρ α)
        nlinarith
      have hlog_ge := Real.log_le_log (mul_pos (by norm_num) hpos) hlow_arg
      have hlog_le :=
        Real.log_le_log (lt_of_lt_of_le (mul_pos (by norm_num) hpos) hlow_arg) hhigh_arg
      dsimp [bound]
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le (Real.log ((1 / 2) * (1 - stepFourier K ρ α))),
          Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)],
        by linarith [abs_nonneg (Real.log ((1 / 2) * (1 - stepFourier K ρ α)))]⟩
    · rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        ← ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_ne_two_pi] with α hα hne
      have hpos : 0 < 1 - stepFourier K ρ α := by
        have := hρ.pos_one; have := one_sub_stepFourier_ge hρ α
        have := one_sub_cos_pos_of_mem_Ioo hα.1 (lt_of_le_of_ne hα.2 hne)
        nlinarith
      refine (Real.continuousAt_log (ne_of_gt hpos)).tendsto.comp ?_
      simpa using tendsto_const_nhds.sub (hr_tendsto.mul_const (stepFourier K ρ α))
  have hsum_eq : ∑' n : ℕ, a n =
      -(1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi), Real.log (1 - stepFourier K ρ α) :=
    tendsto_nhds_unique (hlim_lhs.congr fun m ↦ hfixed_r m) hlim_rhs
  rw [enhancementFactor_def]
  change Real.exp ((1 / 2 : ℝ) * ∑' n : ℕ, a n) = _
  rw [hsum_eq]; congr 1; ring

/-! ### Section 2.2: Unit-Circle Logarithmic Integral and Root Products -/

/-- Unit-circle logarithmic integral identity `∫_0^{2π} ln ‖(y + e^{iα})(y + e^{-iα})‖ dα = 0`
for `‖y‖ ≤ 1`. -/
theorem integral_log_unitCircle_eq_zero {y : ℂ} (hy : ‖y‖ ≤ 1) :
    ∫ α in (0 : ℝ)..(2 * Real.pi),
      Real.log ‖(y + Complex.exp (Complex.I * α)) *
        (y + (Complex.exp (Complex.I * α))⁻¹)‖ = 0 := by
  have havg : Real.circleAverage
      (fun z : ℂ ↦ Real.log ‖(y + z) * (y + z⁻¹)‖) 0 1 = 0 := by
    have hcongr : Real.circleAverage
        (fun z : ℂ ↦ Real.log ‖(y + z) * (y + z⁻¹)‖) 0 1 =
        Real.circleAverage
          (fun z : ℂ ↦ Real.log ‖z + y‖ + Real.log ‖z + star y‖) 0 1 := by
      refine Real.circleAverage_congr_codiscreteWithin ?_ (zero_ne_one' ℝ).symm
      have hcod : {z : ℂ | z + y ≠ 0 ∧ z + star y ≠ 0} ∈
          codiscreteWithin (Metric.sphere (0 : ℂ) |1|) := by
        rw [codiscreteWithin_iff_locallyFiniteComplementWithin]
        intro z _
        refine ⟨Set.univ, univ_mem, ?_⟩
        refine Set.Finite.subset (s := {-y, -star y}) (by simp) fun w hw ↦ ?_
        simp only [Set.univ_inter, Set.mem_sdiff, Set.mem_ofPred_eq, not_and_or,
          Decidable.not_not] at hw
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rcases hw.2 with h1 | h2
        · exact Or.inl (eq_neg_of_add_eq_zero_left h1)
        · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
      filter_upwards [hcod, self_mem_codiscreteWithin (Metric.sphere (0 : ℂ) |1|)] with z hz hs
      simp only [Metric.mem_sphere, dist_zero_right, abs_one] at hs
      have hz_inv : z⁻¹ = star z := by
        apply inv_eq_of_mul_eq_one_right
        rw [← starRingEnd_apply, Complex.mul_conj]
        norm_cast
        rw [Complex.normSq_eq_norm_sq, hs, one_pow]
      have hnorm_eq : ‖(y + z) * (y + z⁻¹)‖ = ‖z + y‖ * ‖z + star y‖ := by
        rw [norm_mul, add_comm y z, hz_inv, ← norm_star (y + star z), star_add, star_star,
          add_comm (star y) z]
      rw [hnorm_eq, Real.log_mul (norm_ne_zero_iff.mpr hz.1) (norm_ne_zero_iff.mpr hz.2)]
    rw [hcongr, ← Pi.add_def, Real.circleAverage_add
      (MeromorphicOn.circleIntegrable_log_norm (fun _ _ ↦ by fun_prop))
      (MeromorphicOn.circleIntegrable_log_norm (fun _ _ ↦ by fun_prop)),
      circleAverage_log_norm_add_const_eq_posLog,
      circleAverage_log_norm_add_const_eq_posLog,
      (Real.posLog_eq_zero_iff _).mpr (by simpa using hy),
      (Real.posLog_eq_zero_iff _).mpr (by simpa using hy), add_zero]
  rw [Real.circleAverage_def, smul_eq_mul, mul_eq_zero] at havg
  rcases havg with h2pi | hint
  · exact absurd h2pi (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero))
  · refine Eq.trans ?_ hint
    refine intervalIntegral.integral_congr fun α _ ↦ ?_
    simp [circleMap, mul_comm (α : ℂ) Complex.I]

/-- Strict positivity `0 < Re(∏_a z_a)` of the real root product. -/
theorem prod_roots_re_pos {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) :
    0 < (∏ a : Fin (K - 1), rf.roots a).re := by
  let p1 : ℂ := ∏ a : Fin (K - 1), rf.roots a
  let p2 : ℂ := ∏ a : Fin (K - 1), (1 + rf.roots a)
  have him := rootFactorization_im_eq_zero hρ rf
  have hp1_eq : p1 = (p1.re : ℂ) := Complex.ext rfl (by simpa [p1] using him.1)
  have hp2_eq : p2 = (p2.re : ℂ) := Complex.ext rfl (by simpa [p2] using him.2.1)
  have hp2_ne : p2 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ ↦ rf.one_add_ne_zero a
  have hp1_ne : p1 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ ↦ rf.ne_zero a
  have hp2_re_ne : p2.re ≠ 0 := fun h ↦ hp2_ne (by rw [hp2_eq, h, Complex.ofReal_zero])
  have hp1_re_ne : p1.re ≠ 0 := fun h ↦ hp1_ne (by rw [hp1_eq, h, Complex.ofReal_zero])
  have hprod_id : (∏ a : Fin (K - 1), ((1 + rf.roots a) * (1 + (rf.roots a)⁻¹))) =
      p2 ^ 2 / p1 := by
    rw [eq_div_iff hp1_ne]
    dsimp [p1, p2]
    rw [sq, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    have hza := rf.ne_zero a
    field_simp [hza]; ring
  have hD := diffusionCoeff_eq_prod_real hρ rf
  rw [hprod_id, hp2_eq, hp1_eq, ← Complex.ofReal_pow, ← Complex.ofReal_div,
    Complex.ofReal_re] at hD
  have hD_pos := diffusionCoeff_pos hρ
  have hρK_pos := hρ.pos_range
  have hsq_pos : 0 < p2.re ^ 2 := sq_pos_of_ne_zero hp2_re_ne
  have hdiv_pos : 0 < p2.re ^ 2 / p1.re := by nlinarith
  exact (div_pos_iff_of_pos_left hsq_pos).mp hdiv_pos

private lemma prod_one_add_roots_re_pos {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) :
    0 < (∏ a : Fin (K - 1), (1 + rf.roots a)).re := by
  let f : ℝ → ℝ := fun t ↦ (∏ a : Fin (K - 1), (1 + (t : ℂ) * rf.roots a)).re
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hf0 : f 0 = 1 := by simp [f]
  have hf1 : f 1 = (∏ a : Fin (K - 1), (1 + rf.roots a)).re := by simp [f]
  have hf_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≠ 0 := fun t ht hft ↦ by
    have him : (∏ a : Fin (K - 1), (1 + (t : ℂ) * rf.roots a)).im = 0 := by
      have hsym := rootFactorization_conj_symm hρ rf
      rw [← Complex.conj_eq_iff_im, starRingEnd_apply, star_prod]
      have hconj : ∀ a : Fin (K - 1),
          star (1 + (t : ℂ) * rf.roots a) = 1 + (t : ℂ) * star (rf.roots a) := fun _ ↦ by simp
      simp_rw [hconj, Finset.prod_eq_multiset_prod]
      have hm1 : (Finset.univ.val.map fun x ↦ 1 + (t : ℂ) * star (rf.roots x)) =
          ((Finset.univ.val.map rf.roots).map star).map (fun z : ℂ ↦ 1 + (t : ℂ) * z) := by
        rw [Multiset.map_map, Multiset.map_map]; rfl
      have hm2 : (Finset.univ.val.map fun a ↦ 1 + (t : ℂ) * rf.roots a) =
          (Finset.univ.val.map rf.roots).map (fun z : ℂ ↦ 1 + (t : ℂ) * z) := by
        rw [Multiset.map_map]; rfl
      rw [hm1, hm2, hsym]
    have hprod_zero : (∏ a : Fin (K - 1), (1 + (t : ℂ) * rf.roots a)) = 0 :=
      Complex.ext hft him
    rw [Finset.prod_eq_zero_iff] at hprod_zero
    rcases hprod_zero with ⟨a, _, ha⟩
    have h1 : (t : ℂ) * rf.roots a = -1 := eq_neg_of_add_eq_zero_right ha
    have hnorm := congrArg norm h1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1, norm_neg,
      norm_one] at hnorm
    have hlt := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg (rf.roots a))
    linarith [rf.norm_lt_one a]
  rw [← hf1]
  by_contra hle
  push Not at hle
  rcases intermediate_value_Icc' zero_le_one hf_cont.continuousOn ⟨hle, by linarith⟩ with
    ⟨t, ht, hft⟩
  exact hf_ne t ht hft

/-- Root-product formula `ℰ = √((1 / ρ_K) Re(∏_a z_a))` for the enhancement factor. -/
theorem enhancementFactor_eq_rootEnhancement {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) :
    enhancementFactor hρ = rootEnhancement ρ rf := by
  let g0 : ℝ → ℝ := fun α ↦
    Real.log ‖((-1 : ℂ) + Complex.exp (Complex.I * α)) *
      ((-1 : ℂ) + (Complex.exp (Complex.I * α))⁻¹)‖
  let ga : Fin (K - 1) → ℝ → ℝ := fun a α ↦
    Real.log ‖(rf.roots a + Complex.exp (Complex.I * α)) *
      (rf.roots a + (Complex.exp (Complex.I * α))⁻¹)‖
  have hg0_int : IntervalIntegrable g0 volume 0 (2 * Real.pi) := by
    have hcongr : IntervalIntegrable (fun α : ℝ ↦ Real.log 2 + Real.log (1 - Real.cos α))
        volume 0 (2 * Real.pi) :=
      intervalIntegrable_const.add intervalIntegrable_log_one_sub_cos
    refine hcongr.congr_ae ?_
    rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_ne_two_pi] with α hα hne
    set z : ℂ := Complex.exp (Complex.I * α)
    have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
    have hz_inv : z⁻¹ = star z := by
      apply inv_eq_of_mul_eq_one_right
      rw [← starRingEnd_apply, Complex.mul_conj]
      norm_cast
      have hnorm : ‖z‖ = 1 := by
        dsimp [z]
        rw [show Complex.I * (α : ℂ) = (α : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
    have hprod_eq : ((-1 : ℂ) + z) * ((-1 : ℂ) + z⁻¹) =
        ((2 * (1 - Real.cos α) : ℝ) : ℂ) := by
      rw [hz_inv]
      have hre : z + star z = ((2 * Real.cos α : ℝ) : ℂ) := by
        dsimp only [z]
        rw [show Complex.I * (α : ℂ) = (α : ℂ) * Complex.I by ring,
          ← starRingEnd_apply, Complex.add_conj, Complex.exp_ofReal_mul_I_re]
      have hmul : z * star z = 1 := by
        rw [← hz_inv, mul_inv_cancel₀ hz_ne]
      calc
        ((-1 : ℂ) + z) * ((-1 : ℂ) + star z)
            = 1 - (z + star z) + z * star z := by ring
        _ = ((2 * (1 - Real.cos α) : ℝ) : ℂ) := by rw [hre, hmul]; push_cast; ring
    have hcos_pos : 0 < 1 - Real.cos α :=
      one_sub_cos_pos_of_mem_Ioo hα.1 (lt_of_le_of_ne hα.2 hne)
    dsimp [g0]
    rw [hprod_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      Real.log_mul (by norm_num) (ne_of_gt hcos_pos)]
  have hga_int : ∀ a : Fin (K - 1), IntervalIntegrable (ga a) volume 0 (2 * Real.pi) := fun a ↦ by
    have hexp_cont : Continuous (fun α : ℝ ↦ Complex.exp (Complex.I * (α : ℂ))) := by fun_prop
    have hcont : Continuous (ga a) := by
      refine Continuous.log (Continuous.norm
        ((continuous_const.add hexp_cont).mul
          (continuous_const.add (hexp_cont.inv₀ fun _ ↦ Complex.exp_ne_zero _)))) fun α ↦ ?_
      rw [norm_ne_zero_iff]
      apply mul_ne_zero
      · intro h0
        have h1 : rf.roots a = -Complex.exp (Complex.I * α) := eq_neg_of_add_eq_zero_left h0
        have hnorm := congrArg norm h1
        rw [norm_neg, show Complex.I * (α : ℂ) = (α : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I] at hnorm
        linarith [rf.norm_lt_one a]
      · intro h0
        have h1 : rf.roots a = -(Complex.exp (Complex.I * α))⁻¹ := eq_neg_of_add_eq_zero_left h0
        have hnorm := congrArg norm h1
        rw [norm_neg, norm_inv, show Complex.I * (α : ℂ) = (α : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, inv_one] at hnorm
        linarith [rf.norm_lt_one a]
    exact hcont.intervalIntegrable 0 (2 * Real.pi)
  have hlog_eq : ∀ᵐ α ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi))),
      Real.log (1 - stepFourier K ρ α) =
        (Real.log (ρ K) - ∑ a : Fin (K - 1), Real.log ‖rf.roots a‖) +
          g0 α + ∑ a : Fin (K - 1), ga a α := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_ne_two_pi] with α hα hne
    set z : ℂ := Complex.exp (Complex.I * α)
    have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
    have hpos : 0 < 1 - stepFourier K ρ α := by
      have := hρ.pos_one; have := one_sub_stepFourier_ge hρ α
      have := one_sub_cos_pos_of_mem_Ioo hα.1 (lt_of_le_of_ne hα.2 hne)
      nlinarith
    have hchar := charLaurent_eq_prod₂ hρ rf hz_ne
    rw [charLaurent_exp_I_mul hρ α] at hchar
    have hnorm := congrArg norm hchar
    rw [Complex.norm_real (1 - stepFourier K ρ α), Real.norm_eq_abs, abs_of_pos hpos,
      mul_assoc (ρ K : ℂ), norm_mul, norm_mul (ρ K : ℂ) ((1 - z) * (1 - z⁻¹)),
      Complex.norm_real (ρ K), Real.norm_eq_abs, abs_of_pos hρ.pos_range, norm_prod,
      show ‖(1 - z) * (1 - z⁻¹)‖ = ‖((-1 : ℂ) + z) * ((-1 : ℂ) + z⁻¹)‖ by
        congr 1; ring] at hnorm
    have h0_ne : ‖((-1 : ℂ) + z) * ((-1 : ℂ) + z⁻¹)‖ ≠ 0 := by
      intro h0
      rw [h0, mul_zero, zero_mul] at hnorm
      linarith
    have hterm_ne : ∀ a : Fin (K - 1),
        ‖(rf.roots a + z) * (rf.roots a + z⁻¹) / rf.roots a‖ ≠ 0 := fun a ↦ by
      rw [norm_div, div_ne_zero_iff]
      refine ⟨?_, norm_ne_zero_iff.mpr (rf.ne_zero a)⟩
      rw [norm_mul]
      apply mul_ne_zero
      · intro h0; rw [norm_eq_zero] at h0
        have hn := congrArg norm (eq_neg_of_add_eq_zero_left h0)
        have hzn : ‖z‖ = 1 := by
          dsimp [z]; rw [show Complex.I * (α : ℂ) = (α : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I]
        rw [norm_neg, hzn] at hn; linarith [rf.norm_lt_one a]
      · intro h0; rw [norm_eq_zero] at h0
        have hn := congrArg norm (eq_neg_of_add_eq_zero_left h0)
        have hzn : ‖z‖ = 1 := by
          dsimp [z]; rw [show Complex.I * (α : ℂ) = (α : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I]
        rw [norm_neg, norm_inv, hzn, inv_one] at hn; linarith [rf.norm_lt_one a]
    have hprod_ne : (∏ a : Fin (K - 1),
        ‖(rf.roots a + z) * (rf.roots a + z⁻¹) / rf.roots a‖) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun a _ ↦ hterm_ne a
    rw [hnorm, Real.log_mul (mul_ne_zero (ne_of_gt hρ.pos_range) h0_ne) hprod_ne,
      Real.log_mul (ne_of_gt hρ.pos_range) h0_ne,
      Real.log_prod fun a _ ↦ hterm_ne a]
    have hsum_terms : ∑ a : Fin (K - 1),
        Real.log ‖(rf.roots a + z) * (rf.roots a + z⁻¹) / rf.roots a‖ =
        (∑ a : Fin (K - 1), ga a α) - ∑ a : Fin (K - 1), Real.log ‖rf.roots a‖ := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [norm_div, Real.log_div _ (norm_ne_zero_iff.mpr (rf.ne_zero a))]
      have ht := hterm_ne a
      rw [norm_div, div_ne_zero_iff] at ht
      exact ht.1
    rw [hsum_terms]
    dsimp [g0]
    ring
  have hint_eval : ∫ α in (0 : ℝ)..(2 * Real.pi), Real.log (1 - stepFourier K ρ α) =
      (2 * Real.pi) * (Real.log (ρ K) - ∑ a : Fin (K - 1), Real.log ‖rf.roots a‖) := by
    have hcongr := intervalIntegral.integral_congr_ae (by
      rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      exact (ae_restrict_iff' measurableSet_Ioc).mp hlog_eq)
    have hsum_int : IntervalIntegrable (fun α ↦ ∑ a : Fin (K - 1), ga a α)
        volume 0 (2 * Real.pi) := by
      have hs := IntervalIntegrable.sum Finset.univ fun a _ ↦ hga_int a
      convert hs using 1
      ext α
      simp
    have hsum_zero : ∫ α in (0 : ℝ)..(2 * Real.pi), (∑ a : Fin (K - 1), ga a α) = 0 := by
      have hgen : ∀ s : Finset (Fin (K - 1)),
          ∫ α in (0 : ℝ)..(2 * Real.pi), (∑ a ∈ s, ga a α) = 0 := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          have hs_int : IntervalIntegrable (fun α ↦ ∑ b ∈ s, ga b α) volume 0 (2 * Real.pi) := by
            have hs := IntervalIntegrable.sum s fun b _ ↦ hga_int b
            convert hs using 1
            ext α
            simp
          rw [intervalIntegral.integral_add (hga_int a) hs_int,
            integral_log_unitCircle_eq_zero (le_of_lt (rf.norm_lt_one a)), ih, add_zero]
      exact hgen Finset.univ
    rw [hcongr,
      intervalIntegral.integral_add (intervalIntegrable_const.add hg0_int) hsum_int,
      intervalIntegral.integral_add intervalIntegrable_const hg0_int,
      hsum_zero,
      integral_log_unitCircle_eq_zero (by norm_num : ‖(-1 : ℂ)‖ ≤ 1),
      add_zero, add_zero, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul]
  rw [enhancementFactor_eq_exp_integral hρ, hint_eval, rootEnhancement_def]
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by have := Real.pi_ne_zero; positivity
  have hre_pos := prod_roots_re_pos hρ rf
  have hcancel : -(1 / 2 : ℝ) * ((1 / (2 * Real.pi)) * ((2 * Real.pi) *
      (Real.log (ρ K) - ∑ a : Fin (K - 1), Real.log ‖rf.roots a‖))) =
      (1 / 2 : ℝ) * Real.log ((1 / ρ K) * (∏ a : Fin (K - 1), rf.roots a).re) := by
    have hprod_norm : (∏ a : Fin (K - 1), ‖rf.roots a‖) =
        (∏ a : Fin (K - 1), rf.roots a).re := by
      rw [← norm_prod]
      have him := (rootFactorization_im_eq_zero hρ rf).1
      have hp_eq : (∏ a : Fin (K - 1), rf.roots a) =
          (((∏ a : Fin (K - 1), rf.roots a).re : ℝ) : ℂ) := Complex.ext rfl him
      conv_lhs => rw [hp_eq]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hre_pos]
    rw [← Real.log_prod fun a _ ↦ norm_ne_zero_iff.mpr (rf.ne_zero a), hprod_norm,
      Real.log_mul (by have := hρ.pos_range; positivity) (ne_of_gt hre_pos),
      Real.log_div one_ne_zero (ne_of_gt hρ.pos_range), Real.log_one, zero_sub]
    field_simp [hpi_ne]; ring
  rw [hcancel, Real.sqrt_eq_rpow,
    Real.rpow_def_of_pos (mul_pos (by have := hρ.pos_range; positivity) hre_pos)]
  congr 1; ring

/-- Combined root-product formula `ℰ √D = Re(∏_a (1 + z_a))`. -/
theorem enhancementFactor_mul_sqrt_diffusionCoeff {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) :
    enhancementFactor hρ * Real.sqrt (diffusionCoeff K ρ) =
      (∏ a : Fin (K - 1), (1 + rf.roots a)).re := by
  let p1 : ℂ := ∏ a : Fin (K - 1), rf.roots a
  let p2 : ℂ := ∏ a : Fin (K - 1), (1 + rf.roots a)
  have him := rootFactorization_im_eq_zero hρ rf
  have hp1_eq : p1 = (p1.re : ℂ) := Complex.ext rfl (by simpa [p1] using him.1)
  have hp2_eq : p2 = (p2.re : ℂ) := Complex.ext rfl (by simpa [p2] using him.2.1)
  have hp1_ne : p1 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ ↦ rf.ne_zero a
  have hprod_id : (∏ a : Fin (K - 1), ((1 + rf.roots a) * (1 + (rf.roots a)⁻¹))) =
      p2 ^ 2 / p1 := by
    rw [eq_div_iff hp1_ne]
    dsimp [p1, p2]
    rw [sq, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    have hza := rf.ne_zero a
    field_simp [hza]; ring
  have hD := diffusionCoeff_eq_prod_real hρ rf
  rw [hprod_id, hp2_eq, hp1_eq, ← Complex.ofReal_pow, ← Complex.ofReal_div,
    Complex.ofReal_re] at hD
  rw [enhancementFactor_eq_rootEnhancement hρ rf, rootEnhancement_def, hD,
    ← Real.sqrt_mul (by have := hρ.pos_range; have := prod_roots_re_pos hρ rf; positivity)]
  have hcancel : (1 / ρ K) * p1.re * (ρ K * (p2.re ^ 2 / p1.re)) = p2.re ^ 2 := by
    have hρK_ne : ρ K ≠ 0 := ne_of_gt hρ.pos_range
    have hp1_re_ne : p1.re ≠ 0 := ne_of_gt (prod_roots_re_pos hρ rf)
    field_simp [hρK_ne, hp1_re_ne]
  rw [hcancel, Real.sqrt_sq (le_of_lt (prod_one_add_roots_re_pos hρ rf))]

/-! ### Section 2.2: Lazy Dilution Invariance -/

/-- Preservation of standing step-distribution assumptions under lazy dilution (`0 ≤ p₀ < 1`). -/
theorem diluteStepDist_isSymmFiniteRangeStepDist {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) {p₀ : ℝ} (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ < 1) :
    IsSymmFiniteRangeStepDist K (diluteStepDist p₀ ρ) where
  one_le_range := hρ.one_le_range
  nonneg k := by
    by_cases hk : k = 0
    · subst hk; rw [diluteStepDist_zero]; have := hρ.nonneg 0; nlinarith
    · rw [diluteStepDist_of_ne_zero _ _ hk]; exact mul_nonneg (by linarith) (hρ.nonneg k)
  support_subset k hk := by
    have hk0 : k ≠ 0 := by
      have := hρ.one_le_range; intro h; subst h; simp at hk; omega
    rw [diluteStepDist_of_ne_zero _ _ hk0, hρ.support_subset k hk, mul_zero]
  sum_eq_one := by
    have hK := hρ.one_le_range
    have h0mem : (0 : ℤ) ∈ Finset.Icc (-(K : ℤ)) K :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← Finset.add_sum_erase _ _ h0mem, diluteStepDist_zero]
    have herase : ∑ k ∈ (Finset.Icc (-(K : ℤ)) K).erase 0, diluteStepDist p₀ ρ k =
        (1 - p₀) * ∑ k ∈ (Finset.Icc (-(K : ℤ)) K).erase 0, ρ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [diluteStepDist_of_ne_zero _ _ (Finset.ne_of_mem_erase hk)]
    rw [herase]
    have hsum0 := hρ.sum_eq_one
    rw [← Finset.add_sum_erase _ _ h0mem] at hsum0
    nlinarith
  symm k := by
    by_cases hk : k = 0
    · subst hk; simp
    · rw [diluteStepDist_of_ne_zero _ _ (neg_ne_zero.mpr hk),
        diluteStepDist_of_ne_zero _ _ hk, hρ.symm k]
  pos_one := by
    rw [diluteStepDist_of_ne_zero _ _ one_ne_zero]
    exact mul_pos (by linarith) hρ.pos_one
  pos_range := by
    have hK := hρ.one_le_range
    rw [diluteStepDist_of_ne_zero _ _ (by omega)]
    exact mul_pos (by linarith) hρ.pos_range

private lemma poly_coeff_sum_range (K m : ℕ) (f : ℤ → ℝ) :
    (∑ j ∈ Finset.range (2 * K + 1), Polynomial.C (f ((j : ℤ) - K)) * Polynomial.X ^ j).coeff m =
      if m < 2 * K + 1 then f ((m : ℤ) - K) else 0 := by
  have hgen : ∀ s : Finset ℕ,
      (∑ j ∈ s, Polynomial.C (f ((j : ℤ) - K)) * Polynomial.X ^ j).coeff m =
        if m ∈ s then f ((m : ℤ) - K) else 0 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      by_cases hma : m = a
      · subst hma; simp [ha]
      · simp [hma]
  have h := hgen (Finset.range (2 * K + 1))
  simp only [Finset.mem_range] at h
  exact h

private lemma charPoly_diluteStepDist (K : ℕ) (ρ : ℤ → ℝ) (p₀ : ℝ) :
    charPoly K (diluteStepDist p₀ ρ) = Polynomial.C (1 - p₀) * charPoly K ρ := by
  ext m
  rw [charPoly_def, charPoly_def, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
    Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    poly_coeff_sum_range, poly_coeff_sum_range]
  by_cases hmK : m = K
  · subst hmK
    have hlt : m < 2 * m + 1 := by omega
    simp [hlt, diluteStepDist_zero]
    ring
  · have hsub : ((m : ℤ) - K) ≠ 0 := by omega
    by_cases hlt : m < 2 * K + 1
    · simp [hmK, hlt, diluteStepDist_of_ne_zero p₀ ρ hsub]
    · simp [hmK, hlt]

private def RootFactorization.dilute {K : ℕ} {ρ : ℤ → ℝ} (hK : 1 ≤ K)
    (rf : RootFactorization K ρ) (p₀ : ℝ) : RootFactorization K (diluteStepDist p₀ ρ) where
  roots := rf.roots
  norm_pos := rf.norm_pos
  norm_lt_one := rf.norm_lt_one
  poly_eq := by
    rw [charPoly_diluteStepDist, Polynomial.map_mul, Polynomial.map_C, rf.poly_eq,
      diluteStepDist_of_ne_zero p₀ ρ (by omega),
      ← mul_assoc (Polynomial.C ((algebraMap ℝ ℂ) (1 - p₀))),
      ← mul_assoc (Polynomial.C ((algebraMap ℝ ℂ) (1 - p₀))),
      ← Polynomial.C_mul, Complex.coe_algebraMap, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
      show (1 - p₀) * -ρ K = -((1 - p₀) * ρ K) by ring, Complex.ofReal_neg]

/-- Scaling of `D` and `ℰ` and invariance of `ℰ √D` under lazy dilution (`0 ≤ p₀ < 1`). -/
theorem diluteStepDist_invariance {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) {p₀ : ℝ} (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ < 1) :
    let hρ' := diluteStepDist_isSymmFiniteRangeStepDist hρ hp₀0 hp₀1
    diffusionCoeff K (diluteStepDist p₀ ρ) = (1 - p₀) * diffusionCoeff K ρ ∧
      enhancementFactor hρ' = enhancementFactor hρ / Real.sqrt (1 - p₀) ∧
      enhancementFactor hρ' * Real.sqrt (diffusionCoeff K (diluteStepDist p₀ ρ)) =
        enhancementFactor hρ * Real.sqrt (diffusionCoeff K ρ) := by
  dsimp only
  set hρ' := diluteStepDist_isSymmFiniteRangeStepDist hρ hp₀0 hp₀1
  have hK := hρ.one_le_range
  have hD : diffusionCoeff K (diluteStepDist p₀ ρ) = (1 - p₀) * diffusionCoeff K ρ := by
    rw [diffusionCoeff_def, diffusionCoeff_def, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr (M := ℝ) rfl fun k _ ↦ ?_
    by_cases hk : (k : ℤ) = 0
    · rw [hk, diluteStepDist_zero]; simp
    · rw [diluteStepDist_of_ne_zero _ _ hk]; ring
  rcases exists_rootFactorization hρ with ⟨rf⟩
  let rf' := rf.dilute hK p₀
  have hE : enhancementFactor hρ' = enhancementFactor hρ / Real.sqrt (1 - p₀) := by
    rw [enhancementFactor_eq_rootEnhancement hρ' rf', enhancementFactor_eq_rootEnhancement hρ rf,
      rootEnhancement_def, rootEnhancement_def]
    dsimp [rf', RootFactorization.dilute]
    rw [diluteStepDist_of_ne_zero p₀ ρ (by omega)]
    have h1mp : 1 - p₀ ≠ 0 := by linarith
    have hρK : ρ K ≠ 0 := ne_of_gt hρ.pos_range
    have harg : (1 / ((1 - p₀) * ρ K)) * (∏ a : Fin (K - 1), rf.roots a).re =
        ((1 / ρ K) * (∏ a : Fin (K - 1), rf.roots a).re) * (1 / (1 - p₀)) := by
      field_simp [h1mp, hρK]
    rw [harg, Real.sqrt_mul (by have := hρ.pos_range; have := prod_roots_re_pos hρ rf; positivity),
      Real.sqrt_div zero_le_one, Real.sqrt_one]
    simp only [div_eq_mul_inv, one_mul]
  have hprod : enhancementFactor hρ' * Real.sqrt (diffusionCoeff K (diluteStepDist p₀ ρ)) =
      enhancementFactor hρ * Real.sqrt (diffusionCoeff K ρ) := by
    rw [enhancementFactor_mul_sqrt_diffusionCoeff hρ' rf',
      enhancementFactor_mul_sqrt_diffusionCoeff hρ rf]
    rfl
  exact ⟨hD, hE, hprod⟩

end

end Papers.arxiv_2510_17329

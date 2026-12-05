module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamie M. Taylor, David Pardo, "Stochastic
   Quadrature Rules for Solving PDEs using Neural Networks", arXiv:2504.11976 (v3),
   https://arxiv.org/abs/2504.11976v3. Original paper copyright (c) 2026 Jamie M. Taylor, David
   Pardo, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Quadrature.MonteCarlo
public import PaperLib.NumericalAnalysis.Quadrature.StochasticMesh

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Stochastic Quadrature Theory, Appendix B Bounds, and Literature Rules (`arXiv:2504.11976v3`)

This module formalizes Sections 4.1, 4.2, 6.1, and Appendix B of Jamie M. Taylor and David Pardo,
*Stochastic Quadrature Rules for Solving PDEs using Neural Networks* (`arXiv:2504.11976v3`), proved
under standard Lean axioms:

1. **Section 4.1 (Monte Carlo, Importance Sampling, and Stratified MC)**:
   - Unbiasedness, corrected $|\Omega|^2 / N$ variance identity, non-uniform-bound event,
     importance sampling unbiasedness/variance/zero-variance optimal density, uniform importance
     sampling recovering vanilla MC, stratified MC unbiasedness/variance/piecewise-constant
     exactness, and two-element stratified MC unbiasedness, variance, and Neyman optimal
     allocation.
   - `mc_variance_printed_formula_counterexample`: compiling counterexample on $(0, 2)$ with
     $N = 1$ and $f(x) = x_0$ refuting the missing $|\Omega|$ factor in the printed MC variance
     formula (`StochasticIntegrationFinal.tex:219`).
2. **Section 4.2 & Appendix B (Propositions B.1, B.2, B.3 and Remark 4.1)**:
   - `prop_appendixB1_master_error_bound`, `prop_appendixB2_element_error_bound`,
     `remark_nonlinear_pullback_unbiased`, `remark_nonlinear_pullback_exact_of_poly`,
     `prop_appendixB3_global_unbiased`, `prop_appendixB3_uniform_error_bound`, and
     `prop_appendixB3_variance_bound`.
   - `prop_appendixB3_positive_exponent_counterexample`: refutes the printed $h^d \lesssim N$
     scaling in Proposition B.3 on $(0, 1)$.
3. **Section 6.1 (Literature Unbiased Rules $P_0$, $P_1$, and 1D $P_3$)**:
   - Haber's order-0 rule $P_0$ on $[0, 1]^d$, coincidence with stratified MC, and $O(N^{-1-2/d})$
     variance.
   - Haber's order-1 antipodal rule $P_1$ on $[-1, 1]^d$, $O(N^{-1-4/d})$ variance, and
     `p1Antipodal_printed_weight_counterexample` refuting the printed $1 / 2^{d-1}$ weights.
   - Siegel–O'Brien's 1D order-3 rule $P_3$ (3 pts on $[-1, 1]$): probability measure,
     deterministic order 3 for $t \neq 0$, stochastic order 3, unbiasedness, and negative-weight
     witness (with uniform $C^4$ bounds, 2D/3D $P_3$ rules, and mesh variances in
     `SiegelOBrienRules`).
-/

public section

namespace Papers.arxiv_2504_11976

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology ContDiff ENNReal

local notation "E^" d:70 => EuclideanSpace ℝ (Fin d)

private lemma euclidIoo_subset_closedBall {a b r : ℝ} (ha : -r ≤ a) (hb : b ≤ r) :
    Quadrature.euclidIoo a b ⊆ Metric.closedBall (0 : E^1) r := fun x hx ↦ by
  rw [Quadrature.euclidIoo_def] at hx
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩

private lemma memLp_coord_euclidIoo {a b r : ℝ} (ha : -r ≤ a) (hb : b ≤ r) :
    MemLp (fun y : E^1 ↦ y 0) 2 (volume.restrict (Quadrature.euclidIoo a b)) := by
  refine (memLp_two_iff_integrable_sq
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).aestronglyMeasurable).mpr ?_
  exact (((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).pow 2).continuousOn.integrableOn_compact
    (isCompact_closedBall 0 r)).mono_set (euclidIoo_subset_closedBall ha hb)

/-! ### 1. Section 4.1: Monte Carlo, Importance Sampling, and Stratified MC -/

/-- Vanilla Monte Carlo variance formula printed in Section 4.1
(`StochasticIntegrationFinal.tex:219`), which omits one factor of $|\Omega|$. -/
def printedMcVarianceFormula {d N : ℕ} (Ω : Set (E^d)) (f : E^d → ℝ) : ℝ :=
  ((volume Ω).toReal / (N : ℝ)) *
    ((1 / (volume Ω).toReal) * (∫ x in Ω, (f x) ^ 2) -
      ((1 / (volume Ω).toReal) * (∫ x in Ω, f x)) ^ 2)

theorem printedMcVarianceFormula_def {d N : ℕ} (Ω : Set (E^d)) (f : E^d → ℝ) :
    printedMcVarianceFormula (N := N) Ω f =
      ((volume Ω).toReal / (N : ℝ)) *
        ((1 / (volume Ω).toReal) * (∫ x in Ω, (f x) ^ 2) -
          ((1 / (volume Ω).toReal) * (∫ x in Ω, f x)) ^ 2) := by rfl

/-- Unbiasedness of vanilla Monte Carlo (Section 4.1, `StochasticIntegrationFinal.tex:216-221`). -/
theorem mc_unbiased {d N : ℕ} {Ω : Set (E^d)} {f : E^d → ℝ} (hΩ₀ : volume Ω ≠ 0)
    (hΩ_top : volume Ω ≠ ⊤) (hN : 0 < N) (hf : IntegrableOn f Ω volume) :
    ∫ x, Quadrature.monteCarloEval Ω x f ∂(Quadrature.mcSampleMeasure Ω N) = ∫ y in Ω, f y :=
  Quadrature.integral_monteCarloEval hΩ₀ hΩ_top hN hf

/-- Corrected variance identity for vanilla Monte Carlo with prefactor $|\Omega|^2 / N$. -/
theorem mc_variance_corrected {d N : ℕ} {Ω : Set (E^d)} {f : E^d → ℝ} (hΩ₀ : volume Ω ≠ 0)
    (hΩ_top : volume Ω ≠ ⊤) (hN : 0 < N) (hf : MemLp f 2 (volume.restrict Ω)) :
    ProbabilityTheory.variance (fun x ↦ Quadrature.monteCarloEval Ω x f)
        (Quadrature.mcSampleMeasure Ω N) =
      ((volume Ω).toReal ^ 2 / (N : ℝ)) *
        ((1 / (volume Ω).toReal) * (∫ y in Ω, (f y) ^ 2) -
          ((1 / (volume Ω).toReal) * (∫ y in Ω, f y)) ^ 2) :=
  Quadrature.variance_monteCarloEval hΩ₀ hΩ_top hN hf

/-- **Counterexample to printed MC variance (`StochasticIntegrationFinal.tex:219`)**: on
$\Omega = (0, 2) \subset \mathbb{R}^1$, $N = 1$, and $f(x) = x_0$, the true Monte Carlo variance
is $4 / 3$ whereas `printedMcVarianceFormula` gives $2 / 3$. -/
theorem mc_variance_printed_formula_counterexample :
    ProbabilityTheory.variance
        (fun x ↦ Quadrature.monteCarloEval (Quadrature.euclidIoo 0 2) x (fun y ↦ y 0))
        (Quadrature.mcSampleMeasure (Quadrature.euclidIoo 0 2) 1) = 4 / 3 ∧
      printedMcVarianceFormula (N := 1) (Quadrature.euclidIoo 0 2) (fun y ↦ y 0) = 2 / 3 ∧
      ProbabilityTheory.variance
          (fun x ↦ Quadrature.monteCarloEval (Quadrature.euclidIoo 0 2) x (fun y ↦ y 0))
          (Quadrature.mcSampleMeasure (Quadrature.euclidIoo 0 2) 1) ≠
        printedMcVarianceFormula (N := 1) (Quadrature.euclidIoo 0 2) (fun y ↦ y 0) := by
  have h := Quadrature.variance_monteCarloEval_coord_twoIoo (N := 1) one_pos
  norm_num at h
  have hvol : (volume (Quadrature.euclidIoo 0 2)).toReal = 2 := by
    rw [Quadrature.volume_euclidIoo]; norm_num
  have hdiff := h.1
  rw [Quadrature.variance_monteCarloEval (by rw [Quadrature.volume_euclidIoo]; simp)
    (by rw [Quadrature.volume_euclidIoo]; exact ENNReal.ofReal_ne_top) one_pos
    (memLp_coord_euclidIoo (by norm_num) le_rfl), hvol] at hdiff
  have hprint_eq : printedMcVarianceFormula (N := 1) (Quadrature.euclidIoo 0 2) (fun y ↦ y 0) =
      (2 / 3 : ℝ) := by
    rw [printedMcVarianceFormula_def, hvol]; push_cast at hdiff ⊢; linarith
  exact ⟨h.1, hprint_eq, by rw [h.1, hprint_eq]; norm_num⟩

/-- Absence of uniform deterministic error bound for vanilla Monte Carlo
(`StochasticIntegrationFinal.tex:223-226`). -/
theorem mc_large_error_prob_pos {d N : ℕ} {Ω : Set (E^d)} (hΩ_open : IsOpen Ω)
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω) (hN : 0 < N) {ε : ℝ} (hε : 0 < ε)
    {f : E^d → ℝ} (hf : ContinuousOn f (closure Ω)) :
    0 < (Quadrature.mcSampleMeasure Ω N)
      {x | Quadrature.monteCarloMaxError Ω f - ε ≤
        |Quadrature.monteCarloEval Ω x f - ∫ y in Ω, f y|} :=
  Quadrature.monteCarloEval_large_error_prob_pos hΩ_open hΩ_ne hΩ_bdd hN hε hf

/-- Importance sampling unbiasedness (`StochasticIntegrationFinal.tex:230-236`). -/
theorem mc_importanceSampling_unbiased {d N : ℕ} {Ω : Set (E^d)} {ρ f : E^d → ℝ}
    (hΩ : MeasurableSet Ω) (hρ_pos : ∀ y ∈ Ω, 0 < ρ y) (hρ_int : IntegrableOn ρ Ω volume)
    (hρ_one : ∫ y in Ω, ρ y = 1) (hN : 0 < N) (hf : IntegrableOn f Ω volume) :
    ∫ x, Quadrature.importanceSamplingEval ρ x f ∂(Quadrature.isSampleMeasure Ω ρ N) =
      ∫ y in Ω, f y :=
  Quadrature.integral_importanceSamplingEval hΩ hρ_pos hρ_int hρ_one hN hf

/-- Importance sampling variance identity (`StochasticIntegrationFinal.tex:230-236`). -/
theorem mc_importanceSampling_variance {d N : ℕ} {Ω : Set (E^d)} {ρ f : E^d → ℝ}
    (hΩ : MeasurableSet Ω) (hρ_pos : ∀ y ∈ Ω, 0 < ρ y) (hρ_int : IntegrableOn ρ Ω volume)
    (hρ_one : ∫ y in Ω, ρ y = 1) (hN : 0 < N)
    (hf_sq : IntegrableOn (fun y ↦ (f y) ^ 2 / ρ y) Ω volume)
    (hfm : AEStronglyMeasurable f (volume.restrict Ω)) :
    ProbabilityTheory.variance (fun x ↦ Quadrature.importanceSamplingEval ρ x f)
        (Quadrature.isSampleMeasure Ω ρ N) =
      (1 / (N : ℝ)) * ((∫ y in Ω, (f y) ^ 2 / ρ y) - (∫ y in Ω, f y) ^ 2) :=
  Quadrature.variance_importanceSamplingEval hΩ hρ_pos hρ_int hρ_one hN hf_sq hfm

/-- Zero-variance importance sampling for strictly positive integrands
(`StochasticIntegrationFinal.tex:236`). -/
theorem mc_importanceSampling_zero_variance {d N : ℕ} {Ω : Set (E^d)} {f : E^d → ℝ}
    (hΩ : MeasurableSet Ω) (hΩ₀ : volume Ω ≠ 0) (hf_int : IntegrableOn f Ω volume)
    (hf_pos : ∀ y ∈ Ω, 0 < f y) (hN : 0 < N) :
    ProbabilityTheory.variance
        (fun x ↦ Quadrature.importanceSamplingEval (fun y ↦ f y / ∫ z in Ω, f z) x f)
        (Quadrature.isSampleMeasure Ω (fun y ↦ f y / ∫ z in Ω, f z) N) = 0 :=
  Quadrature.variance_importanceSamplingEval_proportional_eq_zero hΩ hΩ₀ hf_int hf_pos hN

/-- Stratified Monte Carlo unbiasedness (`StochasticIntegrationFinal.tex:238-245`). -/
theorem mc_stratified_unbiased {d M : ℕ} {Ω : Set (E^d)} {E : Fin M → Set (E^d)}
    {f : E^d → ℝ} (hE_meas : ∀ k, MeasurableSet (E k)) (hE₀ : ∀ k, volume (E k) ≠ 0)
    (hE_top : ∀ k, volume (E k) ≠ ⊤)
    (hE_disj : Pairwise fun j k ↦ AEDisjoint volume (E j) (E k))
    (hE_cover : volume (symmDiff Ω (⋃ k, E k)) = 0) (hf : IntegrableOn f Ω volume) :
    ∫ x, Quadrature.stratifiedMonteCarloEval E x f ∂(Quadrature.stratifiedSampleMeasure E) =
      ∫ y in Ω, f y :=
  Quadrature.integral_stratifiedMonteCarloEval hE_meas hE₀ hE_top hE_disj hE_cover hf

/-- Stratified Monte Carlo variance identity (`StochasticIntegrationFinal.tex:238-245`). -/
theorem mc_stratified_variance {d M : ℕ} {Ω : Set (E^d)} {E : Fin M → Set (E^d)}
    {f : E^d → ℝ} (hE₀ : ∀ k, volume (E k) ≠ 0) (hE_top : ∀ k, volume (E k) ≠ ⊤)
    (hE_cover : volume (symmDiff Ω (⋃ k, E k)) = 0)
    (hf : MemLp f 2 (volume.restrict Ω)) :
    ProbabilityTheory.variance (fun x ↦ Quadrature.stratifiedMonteCarloEval E x f)
        (Quadrature.stratifiedSampleMeasure E) =
      ∑ k : Fin M, (volume (E k)).toReal *
        ((∫ y in E k, (f y) ^ 2) - (1 / (volume (E k)).toReal) * (∫ y in E k, f y) ^ 2) :=
  Quadrature.variance_stratifiedMonteCarloEval hE₀ hE_top hE_cover hf

/-- Exactness and zero variance of stratified MC on piecewise-constant functions
(`StochasticIntegrationFinal.tex:238-245`). -/
theorem mc_stratified_piecewiseConst {d M : ℕ} {Ω : Set (E^d)} {E : Fin M → Set (E^d)}
    {x : Fin M → E^d} {f : E^d → ℝ} {c : Fin M → ℝ}
    (hE_meas : ∀ k, MeasurableSet (E k)) (hE₀ : ∀ k, volume (E k) ≠ 0)
    (hE_top : ∀ k, volume (E k) ≠ ⊤)
    (hE_disj : Pairwise fun j k ↦ AEDisjoint volume (E j) (E k))
    (hE_cover : volume (symmDiff Ω (⋃ k, E k)) = 0)
    (hc : ∀ k, ∀ y ∈ E k, f y = c k) (hx : ∀ k, x k ∈ E k) :
    Quadrature.stratifiedMonteCarloEval E x f = ∫ y in Ω, f y ∧
      ProbabilityTheory.variance (fun z ↦ Quadrature.stratifiedMonteCarloEval E z f)
        (Quadrature.stratifiedSampleMeasure E) = 0 :=
  ⟨(Quadrature.stratifiedMonteCarloEval_piecewiseConst hE_meas hE_top hE_disj hE_cover hc hx).2,
    Quadrature.variance_stratifiedMonteCarloEval_piecewiseConst hE_meas hE₀ hE_top hc⟩

/-- Uniform importance sampling with $\mathcal{P}(\mathbf{x}) = 1 / |\Omega|$ coincides with
vanilla Monte Carlo (`StochasticIntegrationFinal.tex:236`). -/
theorem mc_importanceSampling_uniform_eq_mc {d N : ℕ} {Ω : Set (E^d)}
    (hΩ₀ : volume Ω ≠ 0) (hΩ_top : volume Ω ≠ ⊤) :
    let ρ : E^d → ℝ := fun _ ↦ 1 / (volume Ω).toReal
    (∀ (x : Fin N → E^d) (f : E^d → ℝ),
      Quadrature.importanceSamplingEval ρ x f = Quadrature.monteCarloEval Ω x f) ∧
    Quadrature.isSampleMeasure Ω ρ N = Quadrature.mcSampleMeasure Ω N := by
  intro ρ
  refine ⟨fun x f ↦ ?_, ?_⟩
  · rw [Quadrature.importanceSamplingEval_def, Quadrature.monteCarloEval_def]
    simp only [ρ, one_div, div_inv_eq_mul, ← Finset.sum_mul]; ring
  · rw [Quadrature.isSampleMeasure_def, Quadrature.mcSampleMeasure_def]
    congr 1; funext _
    dsimp only [ρ]
    rw [Quadrature.importanceSamplingMeasure_def, withDensity_const, ProbabilityTheory.cond,
      one_div, ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hΩ₀ hΩ_top),
      ENNReal.ofReal_toReal hΩ_top]

/-- Two-element stratified Monte Carlo rule (`StochasticIntegrationFinal.tex:244-245`). -/
def twoElementStratifiedMcEval {d N₁ N₂ : ℕ} (E₁ E₂ : Set (E^d))
    (p : (Fin N₁ → E^d) × (Fin N₂ → E^d)) (f : E^d → ℝ) : ℝ :=
  Quadrature.monteCarloEval E₁ p.1 f + Quadrature.monteCarloEval E₂ p.2 f

theorem twoElementStratifiedMcEval_def {d N₁ N₂ : ℕ} (E₁ E₂ : Set (E^d))
    (p : (Fin N₁ → E^d) × (Fin N₂ → E^d)) (f : E^d → ℝ) :
    twoElementStratifiedMcEval E₁ E₂ p f =
      Quadrature.monteCarloEval E₁ p.1 f + Quadrature.monteCarloEval E₂ p.2 f := by rfl

/-- Product sampling measure for two-element stratified Monte Carlo
(`StochasticIntegrationFinal.tex:244-245`). -/
def twoElementStratifiedMcMeasure {d : ℕ} (E₁ E₂ : Set (E^d)) (N₁ N₂ : ℕ) :
    Measure ((Fin N₁ → E^d) × (Fin N₂ → E^d)) :=
  (Quadrature.mcSampleMeasure E₁ N₁).prod (Quadrature.mcSampleMeasure E₂ N₂)

theorem twoElementStratifiedMcMeasure_def {d : ℕ} (E₁ E₂ : Set (E^d)) (N₁ N₂ : ℕ) :
    twoElementStratifiedMcMeasure E₁ E₂ N₁ N₂ =
      (Quadrature.mcSampleMeasure E₁ N₁).prod (Quadrature.mcSampleMeasure E₂ N₂) := by rfl

private lemma integral_prod_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {g : α → ℝ} (hg : Integrable g μ) : ∫ p : α × β, g p.1 ∂(μ.prod ν) = ∫ x, g x ∂μ := by
  rw [integral_prod _ (hg.comp_fst ν)]; simp

private lemma integral_prod_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {g : β → ℝ} (hg : Integrable g ν) : ∫ p : α × β, g p.2 ∂(μ.prod ν) = ∫ y, g y ∂ν := by
  rw [integral_prod _ (hg.comp_snd μ)]; simp

/-- Unbiasedness of two-element stratified Monte Carlo
(`StochasticIntegrationFinal.tex:244-245`). -/
theorem twoElementStratifiedMc_unbiased {d N₁ N₂ : ℕ} {Ω E₁ E₂ : Set (E^d)} {f : E^d → ℝ}
    (hE₂_meas : MeasurableSet E₂) (hdisj : AEDisjoint volume E₁ E₂)
    (hcov : volume (symmDiff Ω (E₁ ∪ E₂)) = 0) (hE₁₀ : volume E₁ ≠ 0) (hE₁_top : volume E₁ ≠ ⊤)
    (hE₂₀ : volume E₂ ≠ 0) (hE₂_top : volume E₂ ≠ ⊤) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (hf : IntegrableOn f Ω volume) :
    ∫ p, twoElementStratifiedMcEval E₁ E₂ p f
      ∂(twoElementStratifiedMcMeasure E₁ E₂ N₁ N₂) = ∫ x in Ω, f x := by
  have hcov_ae : Ω =ᵐ[volume] E₁ ∪ E₂ := measure_symmDiff_eq_zero_iff.mp hcov
  have hf_u : IntegrableOn f (E₁ ∪ E₂) volume := (integrableOn_congr_set_ae hcov_ae).mp hf
  have hf₁ := hf_u.mono_set Set.subset_union_left; have hf₂ := hf_u.mono_set Set.subset_union_right
  have := Quadrature.isProbabilityMeasure_mcSampleMeasure hE₁₀ hE₁_top N₁
  have := Quadrature.isProbabilityMeasure_mcSampleMeasure hE₂₀ hE₂_top N₂
  have hg₁ := Quadrature.integrable_monteCarloEval (N := N₁) hE₁₀ hE₁_top hf₁
  have hg₂ := Quadrature.integrable_monteCarloEval (N := N₂) hE₂₀ hE₂_top hf₂
  simp_rw [twoElementStratifiedMcEval_def, twoElementStratifiedMcMeasure_def]
  rw [integral_add (hg₁.comp_fst _) (hg₂.comp_snd _), integral_prod_fst hg₁, integral_prod_snd hg₂,
    Quadrature.integral_monteCarloEval hE₁₀ hE₁_top hN₁ hf₁,
    Quadrature.integral_monteCarloEval hE₂₀ hE₂_top hN₂ hf₂,
    ← setIntegral_union₀ hdisj hE₂_meas.nullMeasurableSet hf₁ hf₂,
    setIntegral_congr_set hcov_ae]

/-- Variance decomposition for two-element stratified Monte Carlo
(`StochasticIntegrationFinal.tex:244-245`): $\mathrm{Var} = \sigma_1^2 / N_1 + \sigma_2^2 / N_2$. -/
theorem twoElementStratifiedMc_variance {d N₁ N₂ : ℕ} {Ω E₁ E₂ : Set (E^d)} {f : E^d → ℝ}
    (hcov : volume (symmDiff Ω (E₁ ∪ E₂)) = 0) (hE₁₀ : volume E₁ ≠ 0) (hE₁_top : volume E₁ ≠ ⊤)
    (hE₂₀ : volume E₂ ≠ 0) (hE₂_top : volume E₂ ≠ ⊤) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (hf : MemLp f 2 (volume.restrict Ω)) :
    ProbabilityTheory.variance (fun p ↦ twoElementStratifiedMcEval E₁ E₂ p f)
        (twoElementStratifiedMcMeasure E₁ E₂ N₁ N₂) =
      ProbabilityTheory.variance (fun x ↦ Quadrature.monteCarloEval E₁ x f)
          (Quadrature.mcSampleMeasure E₁ 1) / (N₁ : ℝ) +
        ProbabilityTheory.variance (fun x ↦ Quadrature.monteCarloEval E₂ x f)
          (Quadrature.mcSampleMeasure E₂ 1) / (N₂ : ℝ) := by
  have hf_u : MemLp f 2 (volume.restrict (E₁ ∪ E₂)) := by
    rwa [← Measure.restrict_congr_set (measure_symmDiff_eq_zero_iff.mp hcov)]
  have hf₁ := hf_u.mono_measure (Measure.restrict_mono Set.subset_union_left le_rfl)
  have hf₂ := hf_u.mono_measure (Measure.restrict_mono Set.subset_union_right le_rfl)
  have := Quadrature.isProbabilityMeasure_mcSampleMeasure hE₁₀ hE₁_top N₁
  have := Quadrature.isProbabilityMeasure_mcSampleMeasure hE₂₀ hE₂_top N₂
  let μ₁ := Quadrature.mcSampleMeasure E₁ N₁; let μ₂ := Quadrature.mcSampleMeasure E₂ N₂
  let g₁ := fun x : Fin N₁ → E^d ↦ Quadrature.monteCarloEval E₁ x f
  let g₂ := fun y : Fin N₂ → E^d ↦ Quadrature.monteCarloEval E₂ y f
  have hg₁ : MemLp g₁ 2 μ₁ := Quadrature.memLp_monteCarloEval hE₁₀ hE₁_top hf₁
  have hg₂ : MemLp g₂ 2 μ₂ := Quadrature.memLp_monteCarloEval hE₂₀ hE₂_top hf₂
  have hg₁_int := hg₁.integrable one_le_two; have hg₂_int := hg₂.integrable one_le_two
  have hvar_add : ProbabilityTheory.variance (fun p : (Fin N₁ → E^d) × (Fin N₂ → E^d) ↦
      g₁ p.1 + g₂ p.2) (μ₁.prod μ₂) =
      ProbabilityTheory.variance g₁ μ₁ + ProbabilityTheory.variance g₂ μ₂ := by
    have hm : ∫ p, (g₁ p.1 + g₂ p.2) ∂(μ₁.prod μ₂) = (∫ x, g₁ x ∂μ₁) + ∫ y, g₂ y ∂μ₂ := by
      rw [integral_add (hg₁_int.comp_fst μ₂) (hg₂_int.comp_snd μ₁),
        integral_prod_fst hg₁_int, integral_prod_snd hg₂_int]
    have hae_sum : AEMeasurable (fun p : (Fin N₁ → E^d) × (Fin N₂ → E^d) ↦ g₁ p.1 + g₂ p.2)
        (μ₁.prod μ₂) := ((hg₁_int.comp_fst μ₂).add (hg₂_int.comp_snd μ₁)).aemeasurable
    rw [ProbabilityTheory.variance_eq_integral hae_sum,
      ProbabilityTheory.variance_eq_integral hg₁.aemeasurable,
      ProbabilityTheory.variance_eq_integral hg₂.aemeasurable, hm]
    let d₁ := fun x ↦ g₁ x - ∫ z, g₁ z ∂μ₁; let d₂ := fun y ↦ g₂ y - ∫ z, g₂ z ∂μ₂
    have hd₁ : MemLp d₁ 2 μ₁ := hg₁.sub (memLp_const _)
    have hd₂ : MemLp d₂ 2 μ₂ := hg₂.sub (memLp_const _)
    simp_rw [show ∀ p : (Fin N₁ → E^d) × (Fin N₂ → E^d),
        (g₁ p.1 + g₂ p.2 - ((∫ x, g₁ x ∂μ₁) + ∫ y, g₂ y ∂μ₂)) ^ 2 =
          d₁ p.1 ^ 2 + 2 * (d₁ p.1 * d₂ p.2) + d₂ p.2 ^ 2 from fun p ↦ by dsimp [d₁, d₂]; ring]
    have hi₁ := hd₁.integrable_sq.comp_fst μ₂; have hi₂ := hd₂.integrable_sq.comp_snd μ₁
    have hi₁₂ := ((hd₁.integrable one_le_two).mul_prod (hd₂.integrable one_le_two)).const_mul 2
    have hi₁' : Integrable (fun p : (Fin N₁ → E^d) × (Fin N₂ → E^d) ↦
        d₁ p.1 ^ 2 + 2 * (d₁ p.1 * d₂ p.2)) (μ₁.prod μ₂) := hi₁.add hi₁₂
    rw [integral_add hi₁' hi₂, integral_add hi₁ hi₁₂,
      integral_prod_fst hd₁.integrable_sq, integral_prod_snd hd₂.integrable_sq,
      integral_const_mul, integral_prod_mul,
      show ∫ x, d₁ x ∂μ₁ = 0 by simp [d₁, integral_sub hg₁_int (integrable_const _)]]
    simp [d₁, d₂]
  rw [show (fun p ↦ twoElementStratifiedMcEval E₁ E₂ p f) = fun p ↦ g₁ p.1 + g₂ p.2 from rfl,
    twoElementStratifiedMcMeasure_def, hvar_add,
    Quadrature.variance_monteCarloEval hE₁₀ hE₁_top hN₁ hf₁,
    Quadrature.variance_monteCarloEval hE₁₀ hE₁_top one_pos hf₁,
    Quadrature.variance_monteCarloEval hE₂₀ hE₂_top hN₂ hf₂,
    Quadrature.variance_monteCarloEval hE₂₀ hE₂_top one_pos hf₂]
  push_cast; ring

/-- Neyman optimal sample allocation for two elements (`StochasticIntegrationFinal.tex:244-245`):
variance is minimized uniquely at $n_1 = N \sigma_1 / (\sigma_1 + \sigma_2)$. -/
theorem twoElementOptimalAllocation_min {N σ₁ σ₂ n₁ : ℝ} (hN : 0 < N)
    (hσ : 0 < σ₁ + σ₂) (hn₁ : 0 < n₁) (hn₁N : n₁ < N) :
    (σ₁ ^ 2 / n₁ + σ₂ ^ 2 / (N - n₁) - (σ₁ + σ₂) ^ 2 / N =
      (σ₁ * (N - n₁) - σ₂ * n₁) ^ 2 / (N * n₁ * (N - n₁))) ∧
    ((σ₁ + σ₂) ^ 2 / N ≤ σ₁ ^ 2 / n₁ + σ₂ ^ 2 / (N - n₁)) ∧
    (σ₁ ^ 2 / n₁ + σ₂ ^ 2 / (N - n₁) = (σ₁ + σ₂) ^ 2 / N ↔
      n₁ = N * σ₁ / (σ₁ + σ₂)) := by
  have hN₂ : 0 < N - n₁ := sub_pos.mpr hn₁N
  have hden : 0 < N * n₁ * (N - n₁) := by positivity
  have hid : σ₁ ^ 2 / n₁ + σ₂ ^ 2 / (N - n₁) - (σ₁ + σ₂) ^ 2 / N =
      (σ₁ * (N - n₁) - σ₂ * n₁) ^ 2 / (N * n₁ * (N - n₁)) := by
    field_simp [hN.ne', hn₁.ne', hN₂.ne']; ring
  refine ⟨hid, ?_, ?_⟩
  · have : 0 ≤ (σ₁ * (N - n₁) - σ₂ * n₁) ^ 2 / (N * n₁ * (N - n₁)) := by positivity
    linarith
  · rw [← sub_eq_zero, hid, div_eq_zero_iff, sq_eq_zero_iff]
    simp only [hden.ne', or_false]
    exact ⟨fun h ↦ (eq_div_iff hσ.ne').mpr (by linarith),
      fun h ↦ by have := (eq_div_iff hσ.ne').mp h; linarith⟩

/-- Neyman optimal allocation versus equal splitting $N_1 = N_2 = N / 2$
(`StochasticIntegrationFinal.tex:244-245`): strictly smaller iff $\sigma_1 \ne \sigma_2$. -/
theorem twoElementOptimalAllocation_vs_equal {N σ₁ σ₂ : ℝ} (hN : 0 < N) :
    ((σ₁ ^ 2 / (N / 2) + σ₂ ^ 2 / (N / 2)) - (σ₁ + σ₂) ^ 2 / N = (σ₁ - σ₂) ^ 2 / N) ∧
    ((σ₁ + σ₂) ^ 2 / N ≤ σ₁ ^ 2 / (N / 2) + σ₂ ^ 2 / (N / 2)) ∧
    ((σ₁ + σ₂) ^ 2 / N < σ₁ ^ 2 / (N / 2) + σ₂ ^ 2 / (N / 2) ↔ σ₁ ≠ σ₂) ∧
    ((σ₁ + σ₂) ^ 2 / N = σ₁ ^ 2 / (N / 2) + σ₂ ^ 2 / (N / 2) ↔ σ₁ = σ₂) := by
  have hid : (σ₁ ^ 2 / (N / 2) + σ₂ ^ 2 / (N / 2)) - (σ₁ + σ₂) ^ 2 / N = (σ₁ - σ₂) ^ 2 / N := by
    field_simp [hN.ne']; ring
  refine ⟨hid, ?_, ?_, ?_⟩
  · have : 0 ≤ (σ₁ - σ₂) ^ 2 / N := by positivity
    linarith
  · rw [← sub_pos, hid, div_pos_iff_of_pos_right hN, sq_pos_iff, sub_ne_zero]
  · rw [eq_comm, ← sub_eq_zero, hid, div_eq_zero_iff, sq_eq_zero_iff, sub_eq_zero]; simp [hN.ne']

/-- Neyman lower bound for integer two-element stratified MC allocations $N_1 + N_2 = N$
(`StochasticIntegrationFinal.tex:244-245`). -/
theorem twoElementStratifiedMc_variance_ge_optimal {d N₁ N₂ N : ℕ} {Ω E₁ E₂ : Set (E^d)}
    {f : E^d → ℝ} (hcov : volume (symmDiff Ω (E₁ ∪ E₂)) = 0)
    (hE₁₀ : volume E₁ ≠ 0) (hE₁_top : volume E₁ ≠ ⊤)
    (hE₂₀ : volume E₂ ≠ 0) (hE₂_top : volume E₂ ≠ ⊤)
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hN : N₁ + N₂ = N) (hf : MemLp f 2 (volume.restrict Ω))
    (hσ_pos : 0 < Real.sqrt (ProbabilityTheory.variance (fun x ↦ Quadrature.monteCarloEval E₁ x f)
        (Quadrature.mcSampleMeasure E₁ 1)) +
      Real.sqrt (ProbabilityTheory.variance (fun x ↦ Quadrature.monteCarloEval E₂ x f)
        (Quadrature.mcSampleMeasure E₂ 1))) :
    let σ₁ := Real.sqrt (ProbabilityTheory.variance (fun x ↦ Quadrature.monteCarloEval E₁ x f)
      (Quadrature.mcSampleMeasure E₁ 1))
    let σ₂ := Real.sqrt (ProbabilityTheory.variance (fun x ↦ Quadrature.monteCarloEval E₂ x f)
      (Quadrature.mcSampleMeasure E₂ 1))
    ((σ₁ + σ₂) ^ 2 / (N : ℝ) ≤
      ProbabilityTheory.variance (fun p ↦ twoElementStratifiedMcEval E₁ E₂ p f)
        (twoElementStratifiedMcMeasure E₁ E₂ N₁ N₂)) ∧
    (ProbabilityTheory.variance (fun p ↦ twoElementStratifiedMcEval E₁ E₂ p f)
        (twoElementStratifiedMcMeasure E₁ E₂ N₁ N₂) = (σ₁ + σ₂) ^ 2 / (N : ℝ) ↔
      (N₁ : ℝ) = (N : ℝ) * σ₁ / (σ₁ + σ₂)) := by
  intro σ₁ σ₂
  have hσ₁ : σ₁ ^ 2 = ProbabilityTheory.variance (fun x ↦ Quadrature.monteCarloEval E₁ x f)
      (Quadrature.mcSampleMeasure E₁ 1) := Real.sq_sqrt (ProbabilityTheory.variance_nonneg _ _)
  have hσ₂ : σ₂ ^ 2 = ProbabilityTheory.variance (fun x ↦ Quadrature.monteCarloEval E₂ x f)
      (Quadrature.mcSampleMeasure E₂ 1) := Real.sq_sqrt (ProbabilityTheory.variance_nonneg _ _)
  rw [twoElementStratifiedMc_variance hcov hE₁₀ hE₁_top hE₂₀ hE₂_top hN₁ hN₂ hf, ← hσ₁, ← hσ₂,
    show (N₂ : ℝ) = (N : ℝ) - (N₁ : ℝ) by
      have : (N₁ : ℝ) + (N₂ : ℝ) = (N : ℝ) := by exact_mod_cast hN
      linarith]
  have hmin := twoElementOptimalAllocation_min (Nat.cast_pos.mpr (by omega : 0 < N))
    hσ_pos (Nat.cast_pos.mpr hN₁) (Nat.cast_lt.mpr (by omega : N₁ < N))
  exact ⟨hmin.2.1, hmin.2.2⟩

/-! ### 2. Section 4.2 & Appendix B: Propositions B.1–B.3, Remark 4.1, and Counterexamples -/

/-- **Proposition B.1 (`StochasticIntegrationFinal.tex:1302-1312`)**: on a bounded convex
measurable master element $\Omega_0$ with nonempty interior, any order-$p$ quadrature rule with
nonnegative weights supported in $\overline{\Omega}_0$ satisfies the $C^{p+1}$ error bound with
constant $C_M = \frac{2 |\Omega_0| \mathrm{diam}(\Omega_0)^{p+1}}{(p+1)!}$. -/
theorem prop_appendixB1_master_error_bound {d J p : ℕ} {Ω₀ : Set (E^d)}
    (hconv : Convex ℝ Ω₀) (hbdd : Bornology.IsBounded Ω₀) (hint : (interior Ω₀).Nonempty)
    (hmeas : MeasurableSet Ω₀) {ξ : Quadrature.QuadratureRule d J}
    (hsupp : ξ.SupportedIn (closure Ω₀)) (hnonneg : ξ.HasNonnegWeights)
    (hexact : ξ.IsExactOrder Ω₀ p) {f : E^d → ℝ}
    (hf : ContDiffOn ℝ (p + 1) f (closure Ω₀)) :
    |ξ.eval f - ∫ y in Ω₀, f y| ≤
      (2 * (volume Ω₀).toReal * (Metric.diam Ω₀) ^ (p + 1) / ((p + 1).factorial : ℝ)) *
        Quadrature.derivSupNormOn (closure Ω₀) (p + 1) f :=
  Quadrature.abs_eval_sub_setIntegral_le_of_isExactOrder
    hconv hbdd hint hmeas hsupp hnonneg hexact hf

/-- **Proposition B.2 (`StochasticIntegrationFinal.tex:1334-1353`)**: under the affine pushforward
`(A.pushRule ξ).eval f = ∑ j, det(A) * w_j * f(y + A x_j)`, an order-$p$ bound on $\Omega_0$
scales by $|E| \mathrm{diam}(E)^{p+1} \kappa^{p+1}$. -/
theorem prop_appendixB2_element_error_bound {d J p : ℕ} (hd : 0 < d) {Ω₀ : Set (E^d)}
    (hconv : Convex ℝ Ω₀) (hbdd : Bornology.IsBounded Ω₀) (hint : (interior Ω₀).Nonempty)
    {C_M κ : ℝ} (hC_M : 0 ≤ C_M) {ξ : Quadrature.QuadratureRule d J}
    (hmaster : ∀ g : E^d → ℝ, ContDiffOn ℝ (p + 1) g (closure Ω₀) →
      |ξ.eval g - ∫ z in Ω₀, g z| ≤ C_M * Quadrature.derivSupNormOn (closure Ω₀) (p + 1) g)
    {A : Quadrature.AffineElement d} (hcond : A.condNumber ≤ κ) {f : E^d → ℝ}
    (hf : ContDiffOn ℝ (p + 1) f (closure (A.region Ω₀))) :
    |(A.pushRule ξ).eval f - ∫ x in A.region Ω₀, f x| ≤
      (C_M * κ ^ (p + 1) / ((volume Ω₀).toReal * (Metric.diam Ω₀) ^ (p + 1))) *
        (volume (A.region Ω₀)).toReal * (Metric.diam (A.region Ω₀)) ^ (p + 1) *
        Quadrature.derivSupNormOn (closure (A.region Ω₀)) (p + 1) f :=
  Quadrature.abs_pushRule_eval_sub_setIntegral_le hd hconv hbdd hint hC_M hmaster hcond hf

/-- **Remark 4.1(i) (`StochasticIntegrationFinal.tex:355-365`)**: nonlinear diffeomorphism
pullback unbiasedness. -/
theorem remark_nonlinear_pullback_unbiased {d J : ℕ} {Ω₀ : Set (E^d)} (hopen : IsOpen Ω₀)
    {μ : Measure (Quadrature.QuadratureRule d J)} (hunb : Quadrature.IsUnbiasedRule μ Ω₀)
    {φ : E^d → E^d} (hinj : InjOn φ Ω₀) (hdiff : ∀ x ∈ Ω₀, DifferentiableAt ℝ φ x)
    {f : E^d → ℝ} (hf : IntegrableOn f (φ '' Ω₀) volume) :
    ∫ ξ, Quadrature.nonlinearPullbackEval φ ξ f ∂μ = ∫ x in φ '' Ω₀, f x :=
  Quadrature.integral_nonlinearPullbackEval hopen hunb hinj hdiff hf

/-- **Remark 4.1(ii) (`StochasticIntegrationFinal.tex:355-365`)**: if $\varphi$ is injective and
$C^1$ on open $\Omega_0$ with $\det D\varphi(x) > 0$, $\xi$ is supported in $\Omega_0$ and exact of
order $p$, and $x \mapsto f(\varphi(x)) \det(D\varphi(x))$ agrees on $\Omega_0$ with a polynomial
$P$ of degree $\le p$, then `nonlinearPullbackEval φ ξ f = ∫_{φ '' Ω₀} f`. -/
theorem remark_nonlinear_pullback_exact_of_poly {d J p : ℕ} {Ω₀ : Set (E^d)} (hopen : IsOpen Ω₀)
    {ξ : Quadrature.QuadratureRule d J} (hsupp : ξ.SupportedIn Ω₀)
    (hexact : ξ.IsExactOrder Ω₀ p) {φ : E^d → E^d} (hinj : InjOn φ Ω₀)
    (hdiff : ∀ x ∈ Ω₀, DifferentiableAt ℝ φ x)
    (hdet : ∀ x ∈ Ω₀, 0 < (fderiv ℝ φ x).det) {f : E^d → ℝ}
    {P : MvPolynomial (Fin d) ℝ} (hdeg : P.totalDegree ≤ p)
    (heq : ∀ x ∈ Ω₀, f (φ x) * (fderiv ℝ φ x).det = Quadrature.evalMvPoly P x) :
    Quadrature.nonlinearPullbackEval φ ξ f = ∫ y in φ '' Ω₀, f y := by
  have hφ' : ∀ x ∈ Ω₀, HasFDerivWithinAt φ (fderiv ℝ φ x) Ω₀ x :=
    fun x hx ↦ (hdiff x hx).hasFDerivAt.hasFDerivWithinAt
  have hQ_eq : Quadrature.nonlinearPullbackEval φ ξ f = ξ.eval (Quadrature.evalMvPoly P) := by
    rw [Quadrature.nonlinearPullbackEval_def, Quadrature.QuadratureRule.eval_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := hsupp j
    rw [abs_of_pos (hdet _ hj), mul_assoc, mul_comm (fderiv ℝ φ (ξ.nodes j)).det _,
      heq _ hj]
  have hI_eq : ∫ y in φ '' Ω₀, f y = ∫ x in Ω₀, Quadrature.evalMvPoly P x := by
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume hopen.measurableSet hφ' hinj f]
    refine setIntegral_congr_fun hopen.measurableSet fun x hx ↦ ?_
    rw [smul_eq_mul, abs_of_pos (hdet x hx), mul_comm, heq x hx]
  rw [hQ_eq, hI_eq, hexact P hdeg]

/-- Global mesh unbiasedness (`StochasticIntegrationFinal.tex:335-337`). -/
theorem prop_appendixB3_global_unbiased {d J N_e : ℕ}
    {μ : Measure (Quadrature.QuadratureRule d J)} [IsProbabilityMeasure μ]
    {Ω₀ Ω : Set (E^d)} (hunb : Quadrature.IsUnbiasedRule μ Ω₀)
    (hΩ₀ : MeasurableSet Ω₀) {elems : Fin N_e → Quadrature.AffineElement d}
    (hdisj : Pairwise fun m n ↦ AEDisjoint volume ((elems m).region Ω₀) ((elems n).region Ω₀))
    (hcov : volume (symmDiff Ω (⋃ n, (elems n).region Ω₀)) = 0) {f : E^d → ℝ}
    (hf : IntegrableOn f Ω volume) :
    ∫ ξ, Quadrature.meshEval elems ξ f ∂(Quadrature.meshSampleMeasure μ N_e) = ∫ x in Ω, f x :=
  Quadrature.integral_meshEval hunb hΩ₀ hdisj hcov hf

/-- **Proposition B.3 (repaired uniform error bound, `StochasticIntegrationFinal.tex:1383-1403`)**:
under the corrected inverse scaling $N_e h^d \le c_{\mathrm{num}}$ and
$h \le c_{\mathrm{num}} N^{-1/d}$, the global quadrature error is
$O(N^{-(p+1)/d} |f|_{C^{p+1}(\overline{\Omega})})$. -/
theorem prop_appendixB3_uniform_error_bound {d J N_e p : ℕ} (hd : 0 < d) (hJ : 0 < J)
    (hNe : 0 < N_e) {Ω₀ Ω : Set (E^d)} (hΩ₀_conv : Convex ℝ Ω₀)
    (hΩ₀_bdd : Bornology.IsBounded Ω₀) (hΩ₀_int : (interior Ω₀).Nonempty)
    (hΩ₀_meas : MeasurableSet Ω₀) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_conv : Convex ℝ (closure Ω)) {elems : Fin N_e → Quadrature.AffineElement d}
    (hsub : ∀ n : Fin N_e, (elems n).region Ω₀ ⊆ closure Ω)
    (hdisj : Pairwise fun m n ↦ AEDisjoint volume ((elems m).region Ω₀) ((elems n).region Ω₀))
    (hcov : volume (symmDiff Ω (⋃ n, (elems n).region Ω₀)) = 0)
    {C_M h c_diam c_vol κ c_num : ℝ} (hC_M : 0 ≤ C_M) (hh : 0 < h) (hc_diam : 0 < c_diam)
    (hc_vol : 0 < c_vol) (hc_num : 0 < c_num)
    (hdiam : ∀ n : Fin N_e, Metric.diam ((elems n).region Ω₀) ≤ c_diam * h)
    (hvol : ∀ n : Fin N_e, (volume ((elems n).region Ω₀)).toReal ≤ c_vol * h ^ d)
    (hcond : ∀ n : Fin N_e, (elems n).condNumber ≤ κ) (hNe_h : (N_e : ℝ) * h ^ d ≤ c_num)
    (hh_N : h ≤ c_num * ((J * N_e : ℕ) : ℝ) ^ (-(1 : ℝ) / (d : ℝ)))
    {ξ : Fin N_e → Quadrature.QuadratureRule d J}
    (hmaster : ∀ n : Fin N_e, ∀ g : E^d → ℝ, ContDiffOn ℝ (p + 1) g (closure Ω₀) →
      |(ξ n).eval g - ∫ z in Ω₀, g z| ≤ C_M * Quadrature.derivSupNormOn (closure Ω₀) (p + 1) g)
    {f : E^d → ℝ} (hf : ContDiffOn ℝ (p + 1) f (closure Ω)) :
    |Quadrature.meshEval elems ξ f - ∫ x in Ω, f x| ≤
      Quadrature.meshElementConst Ω₀ p C_M κ c_vol c_diam * c_num ^ (p + 2) *
        (((J * N_e : ℕ) : ℝ) ^ (-(((p + 1 : ℕ) : ℝ) / (d : ℝ)))) *
        Quadrature.derivSupNormOn (closure Ω) (p + 1) f :=
  Quadrature.abs_meshEval_sub_setIntegral_le hd hJ hNe hΩ₀_conv hΩ₀_bdd hΩ₀_int hΩ₀_meas hΩ_bdd
    hΩ_conv hsub hdisj hcov hC_M hh hc_diam hc_vol hc_num hdiam hvol hcond hNe_h hh_N hmaster hf

/-- **Proposition B.3 (repaired variance bound, `StochasticIntegrationFinal.tex:1383-1403`)**:
under i.i.d. unbiased sampling and $N_e h^d \le c_{\mathrm{num}}$,
$h \le c_{\mathrm{num}} N^{-1/d}$, the global variance is
$O(N^{-1-(2p+2)/d} |f|_{C^{p+1}(\overline{\Omega})}^2)$. -/
theorem prop_appendixB3_variance_bound {d J N_e p : ℕ} (hd : 0 < d) (hJ : 0 < J) (hNe : 0 < N_e)
    {μ : Measure (Quadrature.QuadratureRule d J)} [IsProbabilityMeasure μ] {Ω₀ Ω : Set (E^d)}
    (hunb : Quadrature.IsUnbiasedRule μ Ω₀) (hΩ₀_conv : Convex ℝ Ω₀)
    (hΩ₀_bdd : Bornology.IsBounded Ω₀) (hΩ₀_int : (interior Ω₀).Nonempty)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conv : Convex ℝ (closure Ω))
    {elems : Fin N_e → Quadrature.AffineElement d}
    (hsub : ∀ n : Fin N_e, (elems n).region Ω₀ ⊆ closure Ω)
    {C_M h c_diam c_vol κ c_num : ℝ} (hC_M : 0 ≤ C_M) (hh : 0 < h) (hc_diam : 0 < c_diam)
    (hc_vol : 0 < c_vol) (hc_num : 0 < c_num)
    (hdiam : ∀ n : Fin N_e, Metric.diam ((elems n).region Ω₀) ≤ c_diam * h)
    (hvol : ∀ n : Fin N_e, (volume ((elems n).region Ω₀)).toReal ≤ c_vol * h ^ d)
    (hcond : ∀ n : Fin N_e, (elems n).condNumber ≤ κ) (hNe_h : (N_e : ℝ) * h ^ d ≤ c_num)
    (hh_N : h ≤ c_num * ((J * N_e : ℕ) : ℝ) ^ (-(1 : ℝ) / (d : ℝ)))
    (hmaster : ∀ᵐ ξ ∂μ, ∀ g : E^d → ℝ, ContDiffOn ℝ (p + 1) g (closure Ω₀) →
      |ξ.eval g - ∫ z in Ω₀, g z| ≤ C_M * Quadrature.derivSupNormOn (closure Ω₀) (p + 1) g)
    {f : E^d → ℝ} (hf : ContDiffOn ℝ (p + 1) f (closure Ω)) :
    ProbabilityTheory.variance (fun ξ ↦ Quadrature.meshEval elems ξ f)
        (Quadrature.meshSampleMeasure μ N_e) ≤
      (Quadrature.meshElementConst Ω₀ p C_M κ c_vol c_diam) ^ 2 * c_num ^ (d + 2 * p + 3) *
        (((J * N_e : ℕ) : ℝ) ^ (-1 - (((2 * p + 2 : ℕ) : ℝ) / (d : ℝ)))) *
        (Quadrature.derivSupNormOn (closure Ω) (p + 1) f) ^ 2 :=
  Quadrature.variance_meshEval_le hd hJ hNe hunb hΩ₀_conv hΩ₀_bdd hΩ₀_int hΩ_bdd hΩ_conv hsub hC_M
    hh hc_diam hc_vol hc_num hdiam hvol hcond hNe_h hh_N hmaster hf

/-! ### 3. Section 6.1: Literature Unbiased Rules ($P_0$, $P_1$, and Siegel–O'Brien $P_3$) -/

/-- Closed unit hypercube $[0, 1]^d \subset \mathbb{R}^d$, master element for $P_0$. -/
def p0UnitCube (d : ℕ) : Set (E^d) := {x | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1}

theorem p0UnitCube_def (d : ℕ) :
    p0UnitCube d = {x : E^d | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1} := by rfl

@[simp, grind =] theorem mem_p0UnitCube_iff {d : ℕ} {x : E^d} :
    x ∈ p0UnitCube d ↔ ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1 := by rfl

private lemma isProbabilityMeasure_map_of {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma p0UnitCube_eq_preimage_pi (d : ℕ) : p0UnitCube d =
    (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) :=
  Set.ext fun _ ↦ ⟨fun hx i _ ↦ hx i, fun hx i ↦ hx i (Set.mem_univ i)⟩

/-- `p0UnitCube d` is closed. -/
theorem isClosed_p0UnitCube (d : ℕ) : IsClosed (p0UnitCube d) := by
  rw [p0UnitCube_def, Set.ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj i).continuous

/-- `p0UnitCube d` is compact. -/
theorem isCompact_p0UnitCube (d : ℕ) : IsCompact (p0UnitCube d) := by
  have himg : p0UnitCube d = (EuclideanSpace.equiv (Fin d) ℝ).symm ''
      Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) :=
    Set.ext fun x ↦ ⟨fun hx ↦ ⟨WithLp.ofLp x, fun i _ ↦ hx i, rfl⟩,
      fun ⟨y, hy, hxy⟩ i ↦ hxy ▸ hy i (Set.mem_univ i)⟩
  exact himg ▸ (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous

/-- `p0UnitCube d` is measurable. -/
theorem measurableSet_p0UnitCube (d : ℕ) : MeasurableSet (p0UnitCube d) :=
  (isClosed_p0UnitCube d).measurableSet

/-- `p0UnitCube d` is convex. -/
theorem convex_p0UnitCube (d : ℕ) : Convex ℝ (p0UnitCube d) := fun _ hx _ hy _ _ ha hb hab i ↦ by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact convex_Icc (0 : ℝ) 1 (hx i) (hy i) ha hb hab

/-- `p0UnitCube d` has Lebesgue volume $1$. -/
@[simp] theorem volume_p0UnitCube (d : ℕ) : volume (p0UnitCube d) = 1 := by
  rw [p0UnitCube_eq_preimage_pi, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  simp [Real.volume_Icc]

theorem volume_p0UnitCube_toReal (d : ℕ) : (volume (p0UnitCube d)).toReal = 1 := by
  rw [volume_p0UnitCube]; norm_num

/-- Nonempty interior of `p0UnitCube d` (containing $(1/2, \dots, 1/2)$). -/
theorem interior_p0UnitCube_nonempty (d : ℕ) : (interior (p0UnitCube d)).Nonempty := by
  let h : E^d := WithLp.toLp 2 fun _ : Fin d ↦ (1 / 2 : ℝ)
  let U : Set (E^d) := (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹'
    Set.univ.pi (fun _ : Fin d ↦ Metric.ball (1 / 2 : ℝ) (1 / 4))
  have hmem : h ∈ U := fun i _ ↦ by simp only [Metric.mem_ball, Real.dist_eq, h]; norm_num
  have hopen : IsOpen U := (isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball).preimage
    (EuclideanSpace.equiv (Fin d) ℝ).continuous
  have hsub : U ⊆ p0UnitCube d := fun x hx i ↦ by
    have hi := hx i (Set.mem_univ i)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hi
    exact ⟨by linarith, by linarith⟩
  exact ⟨h, interior_mono hsub (hopen.interior_eq.symm ▸ hmem)⟩

/-- Haber's order-0 rule $P_0$ on $[0, 1]^d$ (`StochasticIntegrationFinal.tex:553-560`):
$Q_M(f; x) = f(x)$. -/
def p0CubeRule {d : ℕ} (x : E^d) : Quadrature.QuadratureRule d 1 := ⟨![x], ![1]⟩

theorem p0CubeRule_def {d : ℕ} (x : E^d) :
    p0CubeRule x = ⟨![x], ![1]⟩ := by rfl

@[simp, grind =] theorem p0CubeRule_eval {d : ℕ} (x : E^d) (f : E^d → ℝ) :
    (p0CubeRule x).eval f = f x := by
  rw [Quadrature.QuadratureRule.eval_def, Fin.sum_univ_one]; simp [p0CubeRule]

@[fun_prop] theorem continuous_p0CubeRule {d : ℕ} : Continuous (p0CubeRule (d := d)) :=
  Quadrature.QuadratureRule.continuous_mk
    (continuous_pi fun j ↦ by fin_cases j; exact continuous_id) continuous_const

@[fun_prop] theorem measurable_p0CubeRule {d : ℕ} : Measurable (p0CubeRule (d := d)) :=
  continuous_p0CubeRule.measurable

theorem hasNonnegWeights_p0CubeRule {d : ℕ} (x : E^d) :
    (p0CubeRule x).HasNonnegWeights := fun j ↦ by fin_cases j; norm_num [p0CubeRule]

theorem supportedIn_p0CubeRule {d : ℕ} {x : E^d} (hx : x ∈ p0UnitCube d) :
    (p0CubeRule x).SupportedIn (p0UnitCube d) := fun j ↦ by fin_cases j; exact hx

theorem isExactOrder_p0CubeRule_zero {d : ℕ} (x : E^d) :
    (p0CubeRule x).IsExactOrder (p0UnitCube d) 0 := by
  intro P hP
  have hc : P = MvPolynomial.C (P.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hP)
  rw [hc]
  have hfn : Quadrature.evalMvPoly (d := d) (MvPolynomial.C (P.coeff 0)) = fun _ ↦ P.coeff 0 :=
    funext fun y ↦ Quadrature.evalMvPoly_C (P.coeff 0) y
  rw [hfn, p0CubeRule_eval, setIntegral_const, Measure.real,
    volume_p0UnitCube_toReal, smul_eq_mul, one_mul]

/-- The probability measure on `QuadratureRule d 1` induced by uniform sampling
$x \sim \mathcal{U}([0,1]^d)$. -/
def p0CubeMeasure (d : ℕ) : Measure (Quadrature.QuadratureRule d 1) :=
  (ProbabilityTheory.cond volume (p0UnitCube d)).map p0CubeRule

theorem p0CubeMeasure_def (d : ℕ) :
    p0CubeMeasure d = (ProbabilityTheory.cond volume (p0UnitCube d)).map p0CubeRule := by rfl

instance instIsProbabilityMeasureP0CubeMeasure (d : ℕ) :
    IsProbabilityMeasure (p0CubeMeasure d) := by
  have : IsProbabilityMeasure (ProbabilityTheory.cond volume (p0UnitCube d)) :=
    cond_isProbabilityMeasure_of_finite (by simp [volume_p0UnitCube]) (by simp [volume_p0UnitCube])
  exact isProbabilityMeasure_map_of measurable_p0CubeRule

private lemma isClosedEmbedding_p0CubeRule (d : ℕ) :
    Topology.IsClosedEmbedding (p0CubeRule (d := d)) :=
  (show Function.LeftInverse (fun ξ : Quadrature.QuadratureRule d 1 ↦ ξ.nodes 0)
      (p0CubeRule (d := d)) from fun _ ↦ rfl).isClosedEmbedding
    ((continuous_apply 0).comp Quadrature.QuadratureRule.continuous_nodes) continuous_p0CubeRule

/-- Stochastic order 0 of `p0CubeMeasure d` on `[0,1]^d`. -/
theorem isStochasticOrder_p0CubeMeasure (d : ℕ) :
    Quadrature.IsStochasticOrder (p0CubeMeasure d) (p0UnitCube d) 0 := by
  rw [Quadrature.isStochasticOrder_iff]
  have hmeas := (isClosedEmbedding_p0CubeRule d).isClosed_range.measurableSet
  have hae : ∀ᵐ ξ ∂(p0CubeMeasure d), ξ ∈ Set.range (p0CubeRule (d := d)) := by
    rw [ae_iff, p0CubeMeasure_def]
    change (Measure.map p0CubeRule (ProbabilityTheory.cond volume (p0UnitCube d)))
      (Set.range (p0CubeRule (d := d)))ᶜ = 0
    rw [Measure.map_apply measurable_p0CubeRule hmeas.compl]
    simp [show p0CubeRule ⁻¹' (Set.range (p0CubeRule (d := d)))ᶜ = ∅ by ext; simp]
  filter_upwards [hae] with ξ hξ
  rcases hξ with ⟨x, rfl⟩
  exact isExactOrder_p0CubeRule_zero x

/-- Unbiasedness of `p0CubeMeasure d` on `[0,1]^d`. -/
theorem isUnbiasedRule_p0CubeMeasure (d : ℕ) :
    Quadrature.IsUnbiasedRule (p0CubeMeasure d) (p0UnitCube d) := by
  intro f hf
  have hemb := (isClosedEmbedding_p0CubeRule d).measurableEmbedding
  have hvol1 : volume (p0UnitCube d) = 1 := volume_p0UnitCube d
  have hcomp : ((fun ξ : Quadrature.QuadratureRule d 1 ↦ ξ.eval f) ∘ p0CubeRule) = f :=
    funext fun x ↦ p0CubeRule_eval x f
  refine ⟨?_, ?_⟩
  · rw [p0CubeMeasure_def, hemb.integrable_map_iff, hcomp, ProbabilityTheory.cond, hvol1,
      inv_one, one_smul]
    exact hf
  · rw [p0CubeMeasure_def, hemb.integral_map]
    simp_rw [p0CubeRule_eval, ProbabilityTheory.cond, hvol1, inv_one, one_smul]

/-- Exact coincidence of $P_0$ on an affine mesh with stratified Monte Carlo
(`StochasticIntegrationFinal.tex:553-560`). -/
theorem meshEval_p0CubeRule_eq_stratified {d N_e : ℕ}
    (elems : Fin N_e → Quadrature.AffineElement d) (z : Fin N_e → E^d) (f : E^d → ℝ) :
    Quadrature.meshEval elems (fun n ↦ p0CubeRule (z n)) f =
      Quadrature.stratifiedMonteCarloEval (fun n ↦ (elems n).region (p0UnitCube d))
        (fun n ↦ (elems n).toMap (z n)) f := by
  rw [Quadrature.meshEval_def, Quadrature.stratifiedMonteCarloEval_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Quadrature.AffineElement.pushRule_eval, p0CubeRule_eval,
    (elems n).volume_region_toReal (p0UnitCube d), volume_p0UnitCube_toReal, mul_one]

/-- Uniform error and $O(N^{-1-2/d})$ variance of $P_0$ on quasi-uniform affine meshes. -/
theorem p0Cube_mesh_error_and_variance {d N_e : ℕ} (hd : 0 < d) (hNe : 0 < N_e)
    {Ω : Set (E^d)} (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conv : Convex ℝ (closure Ω))
    {elems : Fin N_e → Quadrature.AffineElement d}
    (hsub : ∀ n : Fin N_e, (elems n).region (p0UnitCube d) ⊆ closure Ω)
    (hdisj : Pairwise fun m n ↦
      AEDisjoint volume ((elems m).region (p0UnitCube d)) ((elems n).region (p0UnitCube d)))
    (hcov : volume (symmDiff Ω (⋃ n, (elems n).region (p0UnitCube d))) = 0)
    {h c_diam c_vol κ c_num : ℝ} (hh : 0 < h) (hc_diam : 0 < c_diam)
    (hc_vol : 0 < c_vol) (hc_num : 0 < c_num)
    (hdiam : ∀ n : Fin N_e, Metric.diam ((elems n).region (p0UnitCube d)) ≤ c_diam * h)
    (hvol : ∀ n : Fin N_e, (volume ((elems n).region (p0UnitCube d))).toReal ≤ c_vol * h ^ d)
    (hcond : ∀ n : Fin N_e, (elems n).condNumber ≤ κ) (hNe_h : (N_e : ℝ) * h ^ d ≤ c_num)
    (hh_N : h ≤ c_num * ((N_e : ℕ) : ℝ) ^ (-(1 : ℝ) / (d : ℝ)))
    {f : E^d → ℝ} (hf : ContDiffOn ℝ 1 f (closure Ω)) :
    let C_M := 2 * (volume (p0UnitCube d)).toReal * (Metric.diam (p0UnitCube d)) ^ 1 / 1
    (∀ z : Fin N_e → E^d, (∀ n, z n ∈ p0UnitCube d) →
      |Quadrature.meshEval elems (fun n ↦ p0CubeRule (z n)) f - ∫ x in Ω, f x| ≤
        Quadrature.meshElementConst (p0UnitCube d) 0 C_M κ c_vol c_diam * c_num ^ 2 *
          ((N_e : ℝ) ^ (-(1 : ℝ) / (d : ℝ))) * Quadrature.derivSupNormOn (closure Ω) 1 f) ∧
    ProbabilityTheory.variance (fun ξ ↦ Quadrature.meshEval elems ξ f)
        (Quadrature.meshSampleMeasure (p0CubeMeasure d) N_e) ≤
      (Quadrature.meshElementConst (p0UnitCube d) 0 C_M κ c_vol c_diam) ^ 2 *
        c_num ^ (d + 3) * ((N_e : ℝ) ^ (-1 - (2 : ℝ) / (d : ℝ))) *
        (Quadrature.derivSupNormOn (closure Ω) 1 f) ^ 2 := by
  intro C_M
  have hC_M : 0 ≤ C_M := by dsimp [C_M]; positivity
  have hmaster_all : ∀ x ∈ p0UnitCube d, ∀ g : E^d → ℝ,
      ContDiffOn ℝ 1 g (closure (p0UnitCube d)) →
      |(p0CubeRule x).eval g - ∫ z in p0UnitCube d, g z| ≤
        C_M * Quadrature.derivSupNormOn (closure (p0UnitCube d)) 1 g := by
    intro x hx g hg
    have hsupp' : (p0CubeRule x).SupportedIn (closure (p0UnitCube d)) := by
      rw [(isClosed_p0UnitCube d).closure_eq]
      exact supportedIn_p0CubeRule hx
    simpa [C_M] using
      prop_appendixB1_master_error_bound (convex_p0UnitCube d) (isCompact_p0UnitCube d).isBounded
        (interior_p0UnitCube_nonempty d) (measurableSet_p0UnitCube d) hsupp'
        (hasNonnegWeights_p0CubeRule x) (isExactOrder_p0CubeRule_zero x) hg
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · have hstep := prop_appendixB3_uniform_error_bound hd one_pos hNe (convex_p0UnitCube d)
      (isCompact_p0UnitCube d).isBounded (interior_p0UnitCube_nonempty d)
      (measurableSet_p0UnitCube d) hΩ_bdd hΩ_conv hsub hdisj hcov hC_M hh hc_diam hc_vol hc_num
      hdiam hvol hcond hNe_h (by simpa [one_mul, neg_div] using hh_N)
      (fun n ↦ hmaster_all (z n) (hz n)) hf
    simpa [one_mul, neg_div] using hstep
  · have himg_meas : MeasurableSet (p0CubeRule '' p0UnitCube d) :=
      (isClosedEmbedding_p0CubeRule d).measurableEmbedding.measurableSet_image.mpr
        (measurableSet_p0UnitCube d)
    have hae_img : ∀ᵐ ξ ∂(p0CubeMeasure d), ξ ∈ p0CubeRule '' p0UnitCube d := by
      rw [ae_iff, p0CubeMeasure_def]
      change (Measure.map p0CubeRule (ProbabilityTheory.cond volume (p0UnitCube d)))
        (p0CubeRule '' p0UnitCube d)ᶜ = 0
      rw [Measure.map_apply measurable_p0CubeRule himg_meas.compl]
      have hpre : p0CubeRule ⁻¹' (p0CubeRule '' p0UnitCube d)ᶜ = (p0UnitCube d)ᶜ := by
        ext x; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_image]
        exact not_congr ⟨fun ⟨y, hy, hxy⟩ ↦ (isClosedEmbedding_p0CubeRule d).injective hxy ▸ hy,
          fun hx ↦ ⟨x, hx, rfl⟩⟩
      rw [hpre]
      have hae_x := ae_cond_mem (μ := volume) (measurableSet_p0UnitCube d)
      rwa [ae_iff] at hae_x
    have hae : ∀ᵐ ξ ∂(p0CubeMeasure d), ∀ g : E^d → ℝ,
        ContDiffOn ℝ 1 g (closure (p0UnitCube d)) →
        |ξ.eval g - ∫ z in p0UnitCube d, g z| ≤
          C_M * Quadrature.derivSupNormOn (closure (p0UnitCube d)) 1 g :=
      hae_img.mono fun _ ⟨x, hx, hEq⟩ g hg ↦ hEq ▸ hmaster_all x hx g hg
    have hvar := prop_appendixB3_variance_bound hd one_pos hNe (isUnbiasedRule_p0CubeMeasure d)
      (convex_p0UnitCube d) (isCompact_p0UnitCube d).isBounded (interior_p0UnitCube_nonempty d)
      hΩ_bdd hΩ_conv hsub hC_M hh hc_diam hc_vol hc_num hdiam hvol hcond hNe_h
      (by simpa [one_mul, neg_div] using hh_N) hae hf
    simpa [one_mul] using hvar

/-- **Counterexample to the printed scaling in Proposition B.3
(`StochasticIntegrationFinal.tex:1384`)**: on the fixed domain $\Omega = (0, 1) \subset
\mathbb{R}^1$ with $\Omega_0 = (0, 1)$, $J = 1$, $p = 0$, $P_0$, and $f(x) = x_0$, for every
$N_e \ge 2$ there is an open affine partition $(E_n)_{n=1}^{N_e}$ and length scale $h = N_e$
satisfying all printed hypotheses of Proposition B.3 with constant $1$, yet
$\mathrm{Var}(Q(f)) \ge 1 / 192$, refuting any $O(N^{-3})$ bound. -/
theorem prop_appendixB3_positive_exponent_counterexample :
    ∀ N_e : ℕ, 2 ≤ N_e →
      ∃ elems : Fin N_e → Quadrature.AffineElement 1,
        let Ω : Set (E^1) := Quadrature.euclidIoo 0 1
        let h : ℝ := (N_e : ℝ)
        (∀ n : Fin N_e, (elems n).region Ω ⊆ Ω) ∧
        (Pairwise fun m n ↦ AEDisjoint volume ((elems m).region Ω) ((elems n).region Ω)) ∧
        volume (symmDiff Ω (⋃ n, (elems n).region Ω)) = 0 ∧
        (∀ n : Fin N_e, Metric.diam ((elems n).region Ω) ≤ 1 * h) ∧
        (∀ n : Fin N_e, (volume ((elems n).region Ω)).toReal ≤ 1 * h ^ 1) ∧
        (∀ n : Fin N_e, (elems n).condNumber ≤ 1) ∧
        (h ^ 1 ≤ ((1 * N_e : ℕ) : ℝ) ∧ ((1 * N_e : ℕ) : ℝ) ≤ h ^ 1) ∧
        (1 / 192 : ℝ) ≤ ProbabilityTheory.variance
          (fun ξ ↦ Quadrature.meshEval elems ξ (fun x ↦ x 0))
          (Quadrature.meshSampleMeasure
            ((ProbabilityTheory.cond volume Ω).map p0CubeRule) N_e) := by
  intro N_e hNe
  have hNe_pos : 0 < N_e := by omega
  let m : ℕ := N_e - 1; have hm_pos : 0 < m := by omega
  have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  let scale : Fin N_e → ℝ := fun n ↦ if n.1 = 0 then 1 / 2 else 1 / (2 * (m : ℝ))
  let shift : Fin N_e → ℝ := fun n ↦
    if n.1 = 0 then 0 else 1 / 2 + ((n.1 - 1 : ℕ) : ℝ) / (2 * (m : ℝ))
  have hscale_pos : ∀ n : Fin N_e, 0 < scale n := fun n ↦ by dsimp [scale]; split_ifs <;> positivity
  let mkElem : Fin N_e → Quadrature.AffineElement 1 := fun n ↦
    let lin : E^1 ≃L[ℝ] E^1 := ContinuousLinearEquiv.equivOfInverse
      (scale n • ContinuousLinearMap.id ℝ (E^1)) ((scale n)⁻¹ • ContinuousLinearMap.id ℝ (E^1))
      (fun x ↦ by simp [smul_smul, mul_inv_cancel₀ (hscale_pos n).ne'])
      (fun x ↦ by simp [smul_smul, inv_mul_cancel₀ (hscale_pos n).ne'])
    have hdet : 0 < LinearMap.det lin.toLinearMap := by
      rw [show (lin.toLinearMap : E^1 →ₗ[ℝ] E^1) = scale n • LinearMap.id by ext x i; simp [lin],
        LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin, pow_one]
      exact hscale_pos n
    ⟨lin, WithLp.toLp 2 ![shift n], hdet⟩
  refine ⟨mkElem, ?_⟩; dsimp only
  let Ω : Set (E^1) := Quadrature.euclidIoo 0 1
  have htoMap_zero : ∀ (n : Fin N_e) (x : E^1), (mkElem n).toMap x 0 = shift n + scale n * x 0 :=
    fun n x ↦ by
      simp [Quadrature.AffineElement.toMap_apply, mkElem, ContinuousLinearEquiv.equivOfInverse]
  have hreg_eq : ∀ n : Fin N_e, (mkElem n).region Ω =
      Quadrature.euclidIoo (shift n) (shift n + scale n) := fun n ↦ by
    ext y
    simp only [Quadrature.AffineElement.region_def, Set.mem_image, Ω, Quadrature.euclidIoo_def,
      Set.mem_ofPred_eq, Set.mem_Ioo]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨WithLp.toLp 2 ![(y 0 - shift n) / scale n],
      ⟨by simpa using div_pos (by linarith [hy.1]) (hscale_pos n),
       by simpa [div_lt_one (hscale_pos n)] using (by linarith [hy.2] : y 0 - shift n < scale n)⟩,
      by ext i; fin_cases i
         change ((mkElem n).toMap !₂[(y 0 - shift n) / scale n]) 0 = y 0
         rw [htoMap_zero]; simp only [Matrix.cons_val_fin_one]
         field_simp [(hscale_pos n).ne']; ring⟩⟩
    subst hxy; rw [htoMap_zero]; have hs := hscale_pos n
    exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have hshift_nonneg : ∀ n : Fin N_e, 0 ≤ shift n := fun n ↦ by
    dsimp [shift]; split_ifs <;> positivity
  have hend_le_one : ∀ n : Fin N_e, shift n + scale n ≤ 1 := fun n ↦ by
    dsimp [shift, scale]; split_ifs with h0
    · norm_num
    · have hnum : (((n.1 - 1 : ℕ) : ℝ) + 1) ≤ (m : ℝ) := by
        exact_mod_cast (by omega : n.1 - 1 + 1 ≤ m)
      have hdiv : (((n.1 - 1 : ℕ) : ℝ) + 1) / (2 * (m : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
      have : 1 / 2 + ((n.1 - 1 : ℕ) : ℝ) / (2 * (m : ℝ)) + 1 / (2 * (m : ℝ)) =
          1 / 2 + (((n.1 - 1 : ℕ) : ℝ) + 1) / (2 * (m : ℝ)) := by ring
      linarith
  have hsub_Ω : ∀ n : Fin N_e, (mkElem n).region Ω ⊆ Ω := fun n y hy ↦ by
    rw [hreg_eq n] at hy; dsimp only [Ω]; rw [Quadrature.euclidIoo_def] at hy ⊢
    exact ⟨lt_of_le_of_lt (hshift_nonneg n) hy.1, lt_of_lt_of_le hy.2 (hend_le_one n)⟩
  have hdisj : Pairwise fun i j : Fin N_e ↦
      AEDisjoint volume ((mkElem i).region Ω) ((mkElem j).region Ω) := by
    have hdisj_lt : ∀ i j : Fin N_e, i.1 < j.1 →
        Disjoint ((mkElem i).region Ω) ((mkElem j).region Ω) := fun i j hij ↦ by
      rw [hreg_eq i, hreg_eq j, Set.disjoint_left]; intro y hyi hyj
      rw [Quadrature.euclidIoo_def] at hyi hyj
      have hle : shift i + scale i ≤ shift j := by
        dsimp [shift, scale]; split_ifs with hi hj hj
        · omega
        · have : (0 : ℝ) ≤ ((j.1 - 1 : ℕ) : ℝ) / (2 * (m : ℝ)) := by positivity
          linarith
        · omega
        · have h1 : (((i.1 - 1 : ℕ) : ℝ) + 1) ≤ ((j.1 - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : (i.1 - 1 : ℕ) + 1 ≤ j.1 - 1)
          have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ))
          have h2' : (((i.1 - 1 : ℕ) : ℝ) / (2 * (m : ℝ))) + 1 / (2 * (m : ℝ)) =
              (((i.1 - 1 : ℕ) : ℝ) + 1) / (2 * (m : ℝ)) := by ring
          linarith
      linarith [hyi.2, hyj.1]
    intro i j hij
    rcases Nat.lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact (hdisj_lt i j hlt).aedisjoint
    · exact False.elim (hij (Fin.ext heq))
    · exact (hdisj_lt j i hgt).symm.aedisjoint
  have hcov : volume (symmDiff Ω (⋃ n, (mkElem n).region Ω)) = 0 := by
    have hsub_union : (⋃ n, (mkElem n).region Ω) ⊆ Ω := Set.iUnion_subset hsub_Ω
    have hmeas_u : MeasurableSet (⋃ n, (mkElem n).region Ω) :=
      MeasurableSet.iUnion fun n ↦ by rw [hreg_eq n]; exact Quadrature.measurableSet_euclidIoo _ _
    have hvol_u : volume (⋃ n, (mkElem n).region Ω) =
      ∑ n : Fin N_e, volume ((mkElem n).region Ω) := by
      rw [measure_iUnion₀ hdisj fun n ↦ by
        rw [hreg_eq n]; exact (Quadrature.measurableSet_euclidIoo _ _).nullMeasurableSet,
          tsum_fintype]
    have hvol_sum : ∑ n : Fin N_e, volume ((mkElem n).region Ω) = 1 := by
      have hterm : ∀ n : Fin N_e, volume ((mkElem n).region Ω) = ENNReal.ofReal (scale n) :=
        fun n ↦ by rw [hreg_eq n, Quadrature.volume_euclidIoo]; congr 1; ring
      simp_rw [hterm, ← ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ (hscale_pos n).le)]
      have hsum_r : ∑ n : Fin N_e, scale n = 1 := by
        have hz : (⟨0, hNe_pos⟩ : Fin N_e) ∈ Finset.univ := Finset.mem_univ _
        rw [← Finset.add_sum_erase Finset.univ scale hz]
        have h0_val : scale ⟨0, hNe_pos⟩ = 1 / 2 := by simp [scale]
        have herase : ∑ n ∈ Finset.univ.erase (⟨0, hNe_pos⟩ : Fin N_e), scale n = 1 / 2 := by
          rw [Finset.sum_congr rfl (g := fun _ ↦ 1 / (2 * (m : ℝ))) fun n hn ↦ by
                have hne : n.1 ≠ 0 := fun h0 ↦ (Finset.ne_of_mem_erase hn) (Fin.ext h0)
                dsimp [scale]; simp [hne],
            Finset.sum_const, Finset.card_erase_of_mem hz, Finset.card_fin, nsmul_eq_mul]
          change ((N_e - 1 : ℕ) : ℝ) * (1 / (2 * (m : ℝ))) = 1 / 2
          rw [show ((N_e - 1 : ℕ) : ℝ) = (m : ℝ) by rfl]; field_simp [hm_r.ne']
        linarith
      rw [hsum_r, ENNReal.ofReal_one]
    have hΩ_vol : volume Ω = 1 := by simp [Ω, Quadrature.volume_euclidIoo]
    rw [symmDiff_def, Set.sdiff_eq_empty.mpr hsub_union, Set.union_empty,
      measure_sdiff hsub_union hmeas_u.nullMeasurableSet (by rw [hvol_u, hvol_sum]; simp),
      hvol_u, hvol_sum, hΩ_vol, tsub_self]
  have hdiam_le : ∀ n : Fin N_e, Metric.diam ((mkElem n).region Ω) ≤ 1 * (N_e : ℝ) := fun n ↦ by
    have hmono := Metric.diam_mono (hsub_Ω n)
      (Metric.isBounded_closedBall.subset (euclidIoo_subset_closedBall (by norm_num) le_rfl))
    have hΩ_diam : Metric.diam Ω ≤ 1 := by
      refine Metric.diam_le_of_forall_dist_le zero_le_one fun x hx y hy ↦ ?_
      dsimp only [Ω] at hx hy; rw [Quadrature.euclidIoo_def] at hx hy
      rw [dist_eq_norm, EuclideanSpace.norm_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
      exact abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    have h1_le : (1 : ℝ) ≤ (N_e : ℝ) := by exact_mod_cast (by omega : 1 ≤ N_e)
    linarith
  have hvol_le : ∀ n : Fin N_e, (volume ((mkElem n).region Ω)).toReal ≤ 1 * (N_e : ℝ) ^ 1 :=
    fun n ↦ by
      rw [hreg_eq n, Quadrature.volume_euclidIoo,
        ENNReal.toReal_ofReal (by have := hscale_pos n; linarith)]
      have hscale_le1 : scale n ≤ 1 := by
        dsimp [scale]; split_ifs
        · norm_num
        · rw [one_div_le (by positivity) zero_lt_one]
          have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
          linarith
      have h1_le : (1 : ℝ) ≤ (N_e : ℝ) := by exact_mod_cast (by omega : 1 ≤ N_e)
      linarith [(show shift n + scale n - shift n = scale n by ring)]
  have hcond_le : ∀ n : Fin N_e, (mkElem n).condNumber ≤ 1 := fun n ↦ by
    rw [Quadrature.AffineElement.condNumber_def]
    have hlin : ‖((mkElem n).linear : E^1 →L[ℝ] E^1)‖ ≤ scale n :=
      ContinuousLinearMap.opNorm_le_bound _ (hscale_pos n).le fun x ↦ by
        rw [show ((mkElem n).linear : E^1 →L[ℝ] E^1) x = scale n • x by
              ext i; simp [mkElem, ContinuousLinearEquiv.equivOfInverse],
          norm_smul, Real.norm_of_nonneg (hscale_pos n).le]
    have hsymm : ‖((mkElem n).linear.symm : E^1 →L[ℝ] E^1)‖ ≤ (scale n)⁻¹ :=
      ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (hscale_pos n).le) fun x ↦ by
        rw [show ((mkElem n).linear.symm : E^1 →L[ℝ] E^1) x = (scale n)⁻¹ • x by ext i; rfl,
          norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hscale_pos n).le)]
    calc ‖((mkElem n).linear : E^1 →L[ℝ] E^1)‖ * ‖((mkElem n).linear.symm : E^1 →L[ℝ] E^1)‖
        ≤ scale n * (scale n)⁻¹ := mul_le_mul hlin hsymm (norm_nonneg _) (hscale_pos n).le
      _ = 1 := mul_inv_cancel₀ (hscale_pos n).ne'
  refine ⟨hsub_Ω, hdisj, hcov, hdiam_le, hvol_le, hcond_le, ⟨by simp, by simp⟩, ?_⟩
  let μ : Measure (Quadrature.QuadratureRule 1 1) :=
    (ProbabilityTheory.cond volume Ω).map p0CubeRule
  have hΩ_vol1 : volume Ω = 1 := by simp [Ω, Quadrature.volume_euclidIoo]
  have hcond_eq : ProbabilityTheory.cond volume Ω = volume.restrict Ω := by
    rw [ProbabilityTheory.cond, hΩ_vol1, inv_one, one_smul]
  have : IsProbabilityMeasure (ProbabilityTheory.cond volume Ω) :=
    cond_isProbabilityMeasure_of_finite (by simp [hΩ_vol1]) (by simp [hΩ_vol1])
  have : IsProbabilityMeasure μ := isProbabilityMeasure_map_of measurable_p0CubeRule
  let f : E^1 → ℝ := fun x ↦ x 0
  let Y : Fin N_e → Quadrature.QuadratureRule 1 1 → ℝ := fun n ξ_n ↦
    ((mkElem n).pushRule ξ_n).eval f
  have hY_memLp : ∀ n : Fin N_e, MemLp (Y n) 2 μ := fun n ↦ by
    have hcont : Continuous (fun z : E^1 ↦ f ((mkElem n).toMap z)) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp (mkElem n).continuous_toMap
    have hf_memLp : MemLp (fun z : E^1 ↦ f ((mkElem n).toMap z)) 2 (volume.restrict Ω) :=
      (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).mpr
        (((hcont.pow 2).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 1)).mono_set (euclidIoo_subset_closedBall (by norm_num) le_rfl))
    have hcomp : Y n ∘ p0CubeRule = fun z : E^1 ↦ (mkElem n).det * f ((mkElem n).toMap z) :=
      funext fun z ↦ by simp [Y, Quadrature.AffineElement.pushRule_eval, p0CubeRule_eval]
    rw [show μ = (volume.restrict Ω).map p0CubeRule by simp [μ, hcond_eq]]
    have hYm : Measurable (Y n) :=
      (Quadrature.QuadratureRule.measurable_eval
        (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable).comp
        (mkElem n).measurable_pushRule
    exact (memLp_map_measure_iff hYm.aestronglyMeasurable measurable_p0CubeRule.aemeasurable).mpr
      (hcomp ▸ hf_memLp.const_mul _)
  rw [show (fun ξ : Fin N_e → Quadrature.QuadratureRule 1 1 ↦ Quadrature.meshEval mkElem ξ f) =
        ∑ n : Fin N_e, fun ξ ↦ Y n (ξ n) by ext ξ; simp [Quadrature.meshEval_def, Y],
    Quadrature.meshSampleMeasure_def, ProbabilityTheory.variance_sum_pi hY_memLp]
  refine le_trans ?_ (Finset.single_le_sum (fun n _ ↦ ProbabilityTheory.variance_nonneg (Y n) μ)
    (Finset.mem_univ (⟨0, hNe_pos⟩ : Fin N_e)))
  have hvar0 : ProbabilityTheory.variance (Y ⟨0, hNe_pos⟩) μ = 1 / 192 := by
    have hemb := (isClosedEmbedding_p0CubeRule 1).measurableEmbedding
    have hdet0 : (mkElem ⟨0, hNe_pos⟩).det = 1 / 2 := by
      rw [Quadrature.AffineElement.det_def,
        show (mkElem ⟨0, hNe_pos⟩).linear.toLinearMap = (1 / 2 : ℝ) • LinearMap.id by
          ext x i; simp [mkElem, ContinuousLinearEquiv.equivOfInverse, scale],
        LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin, pow_one]
    have hcomp0 : Y ⟨0, hNe_pos⟩ ∘ p0CubeRule = fun z : E^1 ↦ (1 / 4 : ℝ) * z 0 :=
      funext fun z ↦ by
        dsimp [Function.comp_def, Y]
        rw [Quadrature.AffineElement.pushRule_eval, p0CubeRule_eval, hdet0]
        change (1 / 2 : ℝ) * ((mkElem ⟨0, hNe_pos⟩).toMap z) 0 = _
        rw [htoMap_zero]; dsimp [shift, scale]; simp; ring
    have hmc0 : ProbabilityTheory.variance (fun z : E^1 ↦ z 0)
        (ProbabilityTheory.cond volume Ω) = 1 / 12 := by
      have hz_memLp : MemLp (fun z : E^1 ↦ z 0) 2 (volume.restrict Ω) :=
        memLp_coord_euclidIoo (by norm_num) le_rfl
      have h1 := (Quadrature.variance_monteCarloEval_coord_unitIoo (N := 1) one_pos).1
      rw [Quadrature.variance_monteCarloEval (by rw [Quadrature.volume_euclidIoo]; norm_num)
        (by rw [Quadrature.volume_euclidIoo]; exact ENNReal.ofReal_ne_top) one_pos hz_memLp] at h1
      have hint_eq : ∫ y in Ω, y 0 = 1 / 2 := by
        have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hΩ_vol1]⟩
        have hmc := Quadrature.integral_monteCarloEval_coord_unitIoo (N := 1) one_pos
        rwa [Quadrature.integral_monteCarloEval (by rw [Quadrature.volume_euclidIoo]; norm_num)
          (by rw [Quadrature.volume_euclidIoo]; exact ENNReal.ofReal_ne_top) one_pos
          (hz_memLp.integrable one_le_two)] at hmc
      have hint_sq_eq : ∫ y in Ω, (y 0) ^ 2 = 1 / 3 := by
        have hvol_real : (volume Ω).toReal = 1 := by simp [hΩ_vol1]
        rw [hvol_real, Nat.cast_one, hint_eq] at h1; linarith
      rw [ProbabilityTheory.variance_eq_sub (hcond_eq ▸ hz_memLp), hcond_eq, hint_eq]
      change (∫ y in Ω, (y 0) ^ 2) - (1 / 2 : ℝ) ^ 2 = 1 / 12; rw [hint_sq_eq]; norm_num
    have hvar_map : ProbabilityTheory.variance (Y ⟨0, hNe_pos⟩) μ =
        ProbabilityTheory.variance (Y ⟨0, hNe_pos⟩ ∘ p0CubeRule)
          (ProbabilityTheory.cond volume Ω) := by
      rw [ProbabilityTheory.variance_eq_integral (hY_memLp ⟨0, hNe_pos⟩).aemeasurable,
        ProbabilityTheory.variance_eq_integral
          ((hY_memLp ⟨0, hNe_pos⟩).aestronglyMeasurable.comp_measurable
            measurable_p0CubeRule).aemeasurable,
        show μ = (ProbabilityTheory.cond volume Ω).map p0CubeRule from rfl,
        hemb.integral_map, hemb.integral_map]
      simp
    rw [hvar_map, hcomp0, ProbabilityTheory.variance_const_mul, hmc0]; norm_num
  exact hvar0.symm.le

/-- Printed $P_1$ rule (`StochasticIntegrationFinal.tex:562-566`) with weights $1 / 2^{d-1}$. -/
def printedP1AntipodalRule {d : ℕ} (x : E^d) : Quadrature.QuadratureRule d 2 :=
  ⟨![x, -x], ![1 / (2 : ℝ) ^ (d - 1), 1 / (2 : ℝ) ^ (d - 1)]⟩

theorem printedP1AntipodalRule_def {d : ℕ} (x : E^d) :
    printedP1AntipodalRule x =
      ⟨![x, -x], ![1 / (2 : ℝ) ^ (d - 1), 1 / (2 : ℝ) ^ (d - 1)]⟩ := by rfl

/-- **Counterexample to printed $P_1$ weights $1 / 2^{d-1}$
(`StochasticIntegrationFinal.tex:562-566`)**: for all $d \ge 2$, `printedP1AntipodalRule x` fails
order-1 exactness on `[-1, 1]^d`; at $d = 2$ it evaluates $f \equiv 1$ to $1 \ne 4$, refuting both
order-1 exactness and unbiasedness. -/
theorem p1Antipodal_printed_weight_counterexample :
    (∀ {d : ℕ}, 2 ≤ d → ∀ x : E^d,
      ¬ (printedP1AntipodalRule x).IsExactOrder (Quadrature.symmCube d) 1) ∧
    (∀ x : E^2, (printedP1AntipodalRule x).eval (fun _ ↦ 1) = 1 ∧
      ∫ _ in Quadrature.symmCube 2, (1 : ℝ) = 4) ∧
    ¬ Quadrature.IsUnbiasedRule
        ((ProbabilityTheory.cond volume (Quadrature.symmCube 2)).map
          (printedP1AntipodalRule (d := 2))) (Quadrature.symmCube 2) := by
  have heval : ∀ {d : ℕ} (x : E^d),
      (printedP1AntipodalRule x).eval (fun _ ↦ 1) = 2 / (2 : ℝ) ^ (d - 1) := fun x ↦ by
    simp [printedP1AntipodalRule_def, Quadrature.QuadratureRule.eval_def, Fin.sum_univ_two]; ring
  have hint : ∀ d : ℕ, ∫ _ in Quadrature.symmCube d, (1 : ℝ) = (2 : ℝ) ^ d := fun d ↦ by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
      Quadrature.volume_symmCube_toReal]
  refine ⟨fun {d} hd x hex ↦ ?_, fun x ↦ ⟨by rw [heval]; norm_num, by rw [hint]; norm_num⟩, ?_⟩
  · have h1 := (Quadrature.QuadratureRule.isExactOrder_iff.mp hex) 1 (by simp)
    rw [show Quadrature.evalMvPoly (1 : MvPolynomial (Fin d) ℝ) = fun _ ↦ 1 by
      ext; simp [Quadrature.evalMvPoly_def], heval, hint] at h1
    have hp : (2 : ℝ) ≤ (2 : ℝ) ^ (d - 1) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ d - 1)
    have hge : (4 : ℝ) ≤ (2 : ℝ) ^ d := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd; norm_num at this; exact this
    linarith [(div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ (d - 1))).mpr hp]
  · intro hunb
    have hvol0 : volume (Quadrature.symmCube 2) ≠ 0 := by rw [Quadrature.volume_symmCube]; norm_num
    have hvolT : volume (Quadrature.symmCube 2) ≠ ⊤ := by rw [Quadrature.volume_symmCube]; simp
    have : IsProbabilityMeasure (ProbabilityTheory.cond volume (Quadrature.symmCube 2)) :=
      cond_isProbabilityMeasure_of_finite hvol0 hvolT
    have hmeas : Measurable (printedP1AntipodalRule (d := 2)) :=
      Quadrature.QuadratureRule.measurable_mk
        (measurable_pi_iff.mpr fun j ↦ by fin_cases j <;> fun_prop)
        (measurable_pi_iff.mpr fun j ↦ by fin_cases j <;> exact measurable_const)
    have hme : Measurable (fun ξ : Quadrature.QuadratureRule 2 2 ↦ ξ.eval (fun _ ↦ 1)) := by
      simp_rw [Quadrature.QuadratureRule.eval_def, mul_one]
      exact Finset.measurable_sum _ fun j _ ↦
        (measurable_pi_apply j).comp Quadrature.QuadratureRule.measurable_weights
    have h1 := ((Quadrature.isUnbiasedRule_iff.mp hunb) (fun _ ↦ 1) (integrableOn_const hvolT)).2
    rw [integral_map hmeas.aemeasurable hme.aestronglyMeasurable] at h1
    simp only [heval, hint, show (2 : ℝ) / (2 : ℝ) ^ (2 - 1) = 1 by norm_num, integral_const,
      probReal_univ, one_smul] at h1
    norm_num at h1

/-- Global $O(N^{-2/d})$ uniform error and $O(N^{-1-4/d})$ variance of Haber's $P_1$ antipodal rule
on `Quadrature.symmCube d` (`StochasticIntegrationFinal.tex:562-566`). -/
theorem p1Antipodal_mesh_error_and_variance {d N_e : ℕ} (hd : 0 < d) (hNe : 0 < N_e)
    {Ω : Set (E^d)} (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conv : Convex ℝ (closure Ω))
    {elems : Fin N_e → Quadrature.AffineElement d}
    (hsub : ∀ n : Fin N_e, (elems n).region (Quadrature.symmCube d) ⊆ closure Ω)
    (hdisj : Pairwise fun m n ↦
      AEDisjoint volume ((elems m).region (Quadrature.symmCube d))
        ((elems n).region (Quadrature.symmCube d)))
    (hcov : volume (symmDiff Ω (⋃ n, (elems n).region (Quadrature.symmCube d))) = 0)
    {h c_diam c_vol κ c_num : ℝ} (hh : 0 < h) (hc_diam : 0 < c_diam)
    (hc_vol : 0 < c_vol) (hc_num : 0 < c_num)
    (hdiam : ∀ n : Fin N_e, Metric.diam ((elems n).region (Quadrature.symmCube d)) ≤ c_diam * h)
    (hvol : ∀ n : Fin N_e,
      (volume ((elems n).region (Quadrature.symmCube d))).toReal ≤ c_vol * h ^ d)
    (hcond : ∀ n : Fin N_e, (elems n).condNumber ≤ κ) (hNe_h : (N_e : ℝ) * h ^ d ≤ c_num)
    (hh_N : h ≤ c_num * ((2 * N_e : ℕ) : ℝ) ^ (-(1 : ℝ) / (d : ℝ)))
    {f : E^d → ℝ} (hf : ContDiffOn ℝ 2 f (closure Ω)) :
    let Ω₀ := Quadrature.symmCube d
    let C_M := 2 * (volume Ω₀).toReal * (Metric.diam Ω₀) ^ 2 / 2
    (∀ z : Fin N_e → E^d, (∀ n, z n ∈ Ω₀) →
      |Quadrature.meshEval elems (fun n ↦ Quadrature.antipodalCubeRule (z n)) f -
          ∫ x in Ω, f x| ≤
        Quadrature.meshElementConst Ω₀ 1 C_M κ c_vol c_diam * c_num ^ 3 *
          (((2 * N_e : ℕ) : ℝ) ^ (-(2 : ℝ) / (d : ℝ))) *
          Quadrature.derivSupNormOn (closure Ω) 2 f) ∧
    ProbabilityTheory.variance (fun ξ ↦ Quadrature.meshEval elems ξ f)
        (Quadrature.meshSampleMeasure
          ((ProbabilityTheory.cond volume Ω₀).map Quadrature.antipodalCubeRule) N_e) ≤
      (Quadrature.meshElementConst Ω₀ 1 C_M κ c_vol c_diam) ^ 2 *
        c_num ^ (d + 5) * (((2 * N_e : ℕ) : ℝ) ^ (-1 - (4 : ℝ) / (d : ℝ))) *
        (Quadrature.derivSupNormOn (closure Ω) 2 f) ^ 2 := by
  intro Ω₀ C_M
  have hC_M : 0 ≤ C_M := by dsimp [C_M]; positivity
  have hΩ₀_int : (interior Ω₀).Nonempty := by
    let U : Set (E^d) := (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹'
      Set.univ.pi (fun _ : Fin d ↦ Metric.ball (0 : ℝ) (1 / 2))
    have hopen : IsOpen U := (isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball).preimage
      (EuclideanSpace.equiv (Fin d) ℝ).continuous
    have hsubU : U ⊆ Ω₀ := fun x hx i ↦ by
      have hi := hx i (Set.mem_univ i); rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hi
      exact ⟨by linarith, by linarith⟩
    exact ⟨0, interior_mono hsubU (hopen.interior_eq.symm ▸ fun i _ ↦ by simp [Metric.mem_ball])⟩
  have hmaster_all : ∀ x ∈ Ω₀, ∀ g : E^d → ℝ, ContDiffOn ℝ 2 g (closure Ω₀) →
      |(Quadrature.antipodalCubeRule x).eval g - ∫ z in Ω₀, g z| ≤
        C_M * Quadrature.derivSupNormOn (closure Ω₀) 2 g := fun x hx g hg ↦
    prop_appendixB1_master_error_bound (Quadrature.convex_symmCube d)
      (Quadrature.isCompact_symmCube d).isBounded hΩ₀_int (Quadrature.measurableSet_symmCube d)
      (by rw [(Quadrature.isClosed_symmCube d).closure_eq]; intro j; fin_cases j
          · exact hx
          · exact Quadrature.neg_mem_symmCube_iff.mpr hx)
      (Quadrature.hasNonnegWeights_antipodalCubeRule x)
      (Quadrature.isExactOrder_antipodalCubeRule_one hd x) hg
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · simpa [neg_div] using prop_appendixB3_uniform_error_bound hd (by decide) hNe
      (Quadrature.convex_symmCube d) (Quadrature.isCompact_symmCube d).isBounded hΩ₀_int
      (Quadrature.measurableSet_symmCube d) hΩ_bdd hΩ_conv hsub hdisj hcov hC_M hh hc_diam hc_vol
      hc_num hdiam hvol hcond hNe_h (by simpa [neg_div] using hh_N)
      (fun n ↦ hmaster_all (z n) (hz n)) hf
  let μ₁ : Measure (Quadrature.QuadratureRule d 2) :=
    (ProbabilityTheory.cond volume Ω₀).map Quadrature.antipodalCubeRule
  have hμ₁_prob : IsProbabilityMeasure μ₁ := by
    have : IsProbabilityMeasure (ProbabilityTheory.cond volume Ω₀) :=
      cond_isProbabilityMeasure_of_finite
        (by rw [Quadrature.volume_symmCube]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne')
        (by rw [Quadrature.volume_symmCube]; exact ENNReal.ofReal_ne_top)
    exact isProbabilityMeasure_map_of Quadrature.measurable_antipodalCubeRule
  have himg_meas : MeasurableSet (Quadrature.antipodalCubeRule '' Ω₀) :=
    ((show Function.LeftInverse (fun ξ : Quadrature.QuadratureRule d 2 ↦ ξ.nodes 0)
        (Quadrature.antipodalCubeRule (d := d)) from fun _ ↦ rfl).isClosedEmbedding
      ((continuous_apply 0).comp Quadrature.QuadratureRule.continuous_nodes)
      Quadrature.continuous_antipodalCubeRule).measurableEmbedding.measurableSet_image.mpr
      (Quadrature.measurableSet_symmCube d)
  have hae_img : ∀ᵐ ξ ∂μ₁, ξ ∈ Quadrature.antipodalCubeRule '' Ω₀ := by
    rw [ae_iff]; change μ₁ (Quadrature.antipodalCubeRule '' Ω₀)ᶜ = 0
    rw [Measure.map_apply Quadrature.measurable_antipodalCubeRule himg_meas.compl]
    have hpre : Quadrature.antipodalCubeRule ⁻¹' (Quadrature.antipodalCubeRule '' Ω₀)ᶜ = Ω₀ᶜ := by
      ext x; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_image]
      exact not_congr ⟨fun ⟨y, hy, hxy⟩ ↦ by
        have : y = x := congrArg (fun ξ : Quadrature.QuadratureRule d 2 ↦ ξ.nodes 0) hxy
        exact this ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
    rw [hpre]; have hae_x := ae_cond_mem (μ := volume) (Quadrature.measurableSet_symmCube d)
    rwa [ae_iff] at hae_x
  simpa using prop_appendixB3_variance_bound hd (by decide) hNe
    (Quadrature.isUnbiasedRule_map_antipodalCubeRule hd) (Quadrature.convex_symmCube d)
    (Quadrature.isCompact_symmCube d).isBounded hΩ₀_int hΩ_bdd hΩ_conv hsub hC_M hh hc_diam
    hc_vol hc_num hdiam hvol hcond hNe_h (by simpa [neg_div] using hh_N)
    (hae_img.mono fun _ ⟨x, hx, hEq⟩ g hg ↦ hEq ▸ hmaster_all x hx g hg) hf

/-! #### Siegel–O'Brien Order-3 Rules $P_3$ in 1D, 2D, and 3D
(`StochasticIntegrationFinal.tex:568-579`) -/

/-- The 3-point Siegel–O'Brien $P_3$ rule on $[-1, 1] \subset \mathbb{R}^1$
(`StochasticIntegrationFinal.tex:568-579`). -/
def p3Rule1D (t : ℝ) : Quadrature.QuadratureRule 1 3 :=
  ⟨![WithLp.toLp 2 ![t], 0, WithLp.toLp 2 ![-t]],
    ![1 / (3 * t ^ 2), 2 - 2 / (3 * t ^ 2), 1 / (3 * t ^ 2)]⟩

theorem p3Rule1D_def (t : ℝ) :
    p3Rule1D t = ⟨![WithLp.toLp 2 ![t], 0, WithLp.toLp 2 ![-t]],
      ![1 / (3 * t ^ 2), 2 - 2 / (3 * t ^ 2), 1 / (3 * t ^ 2)]⟩ := by rfl

@[simp, grind =] theorem p3Rule1D_eval (t : ℝ) (f : E^1 → ℝ) :
    (p3Rule1D t).eval f =
      (f (WithLp.toLp 2 ![t]) - 2 * f 0 + f (WithLp.toLp 2 ![-t])) / (3 * t ^ 2) + 2 * f 0 := by
  rw [Quadrature.QuadratureRule.eval_def, Fin.sum_univ_three]
  dsimp [p3Rule1D]
  ring

@[fun_prop] theorem measurable_p3Rule1D : Measurable p3Rule1D := by
  refine Quadrature.QuadratureRule.measurable_mk (measurable_pi_iff.mpr fun j ↦ ?_)
    (measurable_pi_iff.mpr fun j ↦ ?_)
  · fin_cases j
    · exact (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun k ↦ by fin_cases k; exact measurable_id)
    · exact measurable_const
    · exact (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun k ↦ by fin_cases k; exact measurable_neg)
  · fin_cases j
    · exact measurable_const.div (measurable_const.mul (measurable_id.pow_const 2))
    · exact measurable_const.sub
        (measurable_const.div (measurable_const.mul (measurable_id.pow_const 2)))
    · exact measurable_const.div (measurable_const.mul (measurable_id.pow_const 2))

private lemma measurableEmbedding_p3Rule1D : MeasurableEmbedding p3Rule1D := by
  let pr0 : Quadrature.QuadratureRule 1 3 → ℝ := fun ξ ↦ (ξ.nodes 0) 0
  have hpr0 : Measurable pr0 :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp (measurable_pi_apply 0)).comp
      Quadrature.QuadratureRule.measurable_nodes
  refine ⟨fun a b h ↦ by simpa [pr0, p3Rule1D] using congrArg pr0 h, measurable_p3Rule1D,
    fun s hs ↦ ?_⟩
  have heq : p3Rule1D '' s =
      ((fun ξ ↦ (p3Rule1D (pr0 ξ), ξ)) ⁻¹' Set.diagonal _) ∩ (pr0 ⁻¹' s) := by
    ext ξ; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_diagonal_iff]
    exact ⟨fun ⟨t, ht, hξ⟩ ↦ ⟨by rw [← hξ]; rfl, by rw [← hξ]; simpa [pr0, p3Rule1D] using ht⟩,
      fun ⟨h1, h2⟩ ↦ ⟨pr0 ξ, h2, h1⟩⟩
  rw [heq]
  exact (isClosed_diagonal.measurableSet.preimage
    ((measurable_p3Rule1D.comp hpr0).prodMk measurable_id)).inter (hs.preimage hpr0)

/-- The sampling measure for `p3Rule1D` on $(0, 1)$ with density $3 t^2$. -/
def p3SampleMeasure1D : Measure ℝ :=
  (volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity (fun t ↦ ENNReal.ofReal (3 * t ^ 2))

theorem p3SampleMeasure1D_def :
    p3SampleMeasure1D =
      (volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity (fun t ↦ ENNReal.ofReal (3 * t ^ 2)) :=
  by rfl

private lemma setIntegral_p3Density1D : ∫ t in Set.Ioo (0 : ℝ) 1, 3 * t ^ 2 = 1 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ by simpa using ((hasDerivAt_pow 3 t).congr_deriv (by ring)))
      ((by fun_prop : Continuous fun t : ℝ ↦ 3 * t ^ 2).intervalIntegrable 0 1)]
  norm_num

instance instIsProbabilityMeasureP3SampleMeasure1D : IsProbabilityMeasure p3SampleMeasure1D := by
  refine ⟨?_⟩
  have hint : IntegrableOn (fun t : ℝ ↦ 3 * t ^ 2) (Set.Ioo 0 1) volume :=
    ((by fun_prop : Continuous fun t : ℝ ↦ 3 * t ^ 2).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
  rw [p3SampleMeasure1D_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioo
      fun t _ ↦ by positivity), setIntegral_p3Density1D, ENNReal.ofReal_one]

/-- Induced probability measure `p3Measure1D` on 3-point 1D rules. -/
def p3Measure1D : Measure (Quadrature.QuadratureRule 1 3) := p3SampleMeasure1D.map p3Rule1D

theorem p3Measure1D_def : p3Measure1D = p3SampleMeasure1D.map p3Rule1D := by rfl

instance instIsProbabilityMeasureP3Measure1D : IsProbabilityMeasure p3Measure1D :=
  isProbabilityMeasure_map_of measurable_p3Rule1D

private lemma setIntegral_symmCube1_pow (k : ℕ) :
    ∫ y in Quadrature.symmCube 1, (y 0) ^ k = ∫ t in (-1 : ℝ)..1, t ^ k := by
  let e : E^1 ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hmp : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
      (volume_preserving_funUnique (Fin 1) ℝ)
  have hpre : Quadrature.symmCube 1 = e ⁻¹' Set.Icc (-1 : ℝ) 1 := by
    ext x
    simp only [Quadrature.mem_symmCube_iff, Set.mem_preimage, Set.mem_Icc, e,
      MeasurableEquiv.trans_apply, MeasurableEquiv.funUnique_apply]
    exact ⟨fun h ↦ h 0, fun h i ↦ by fin_cases i; exact h⟩
  rw [hpre, (show (fun y : E^1 ↦ (y 0) ^ k) = fun y ↦ (e y) ^ k by ext y; simp [e]),
    hmp.setIntegral_preimage_emb e.measurableEmbedding (fun t : ℝ ↦ t ^ k) (Set.Icc (-1) 1),
    integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

/-- For every $t \neq 0$, `p3Rule1D t` is exact of order $3$ on $[-1, 1]$. -/
theorem isExactOrder_p3Rule1D_three {t : ℝ} (ht : t ≠ 0) :
    (p3Rule1D t).IsExactOrder (Quadrature.symmCube 1) 3 := by
  intro P hP
  have hmono_int : ∀ s ∈ P.support,
      IntegrableOn (Quadrature.evalMvPoly (MvPolynomial.monomial s (P.coeff s)))
        (Quadrature.symmCube 1) volume := fun _ _ ↦
    (Quadrature.continuous_evalMvPoly _).continuousOn.integrableOn_compact
      (Quadrature.isCompact_symmCube 1)
  have hfun : Quadrature.evalMvPoly P = fun y ↦
      ∑ s ∈ P.support, Quadrature.evalMvPoly (MvPolynomial.monomial s (P.coeff s)) y := by
    ext y; conv_lhs => rw [P.as_sum]
    simp_rw [Quadrature.evalMvPoly_def]
    exact map_sum (MvPolynomial.eval (WithLp.ofLp y)) _ P.support
  have hmono : ∀ s ∈ P.support,
      (p3Rule1D t).eval (Quadrature.evalMvPoly (MvPolynomial.monomial s (P.coeff s))) =
        ∫ y in Quadrature.symmCube 1,
          Quadrature.evalMvPoly (MvPolynomial.monomial s (P.coeff s)) y := fun s hs ↦ by
    have hdeg : s 0 ≤ 3 := by
      have hd1 : s.sum (fun _ e ↦ e) ≤ 3 := (Finset.le_sup hs).trans hP
      have h0 : s.sum (fun _ e ↦ e) = s 0 := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_one]
      exact h0 ▸ hd1
    have heval : Quadrature.evalMvPoly (MvPolynomial.monomial s (P.coeff s)) =
        fun y : E^1 ↦ P.coeff s * (y 0) ^ (s 0) := by
      ext y; rw [Quadrature.evalMvPoly_def, MvPolynomial.eval_monomial]
      change P.coeff s * s.prod (fun n e ↦ y n ^ e) = P.coeff s * y 0 ^ s 0
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_one]
    rw [heval, p3Rule1D_eval, integral_const_mul, setIntegral_symmCube1_pow]
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
    interval_cases h : s 0
    · simp only [pow_zero, mul_one, intervalIntegral.integral_const, smul_eq_mul]; ring
    · simp only [pow_one, mul_zero, Matrix.cons_val_fin_one, PiLp.zero_apply]
      rw [show ∫ x in (-1 : ℝ)..1, x = 0 by rw [integral_id]; norm_num, mul_zero]
      field_simp [ht2]; ring
    · rw [show ∫ x in (-1 : ℝ)..1, x ^ 2 = 2 / 3 by rw [integral_pow]; norm_num]
      simp only [Matrix.cons_val_fin_one, PiLp.zero_apply,
        show (0 : ℝ) ^ 2 = 0 by norm_num, mul_zero, sub_zero, add_zero]
      field_simp [ht2]; ring
    · rw [show ∫ x in (-1 : ℝ)..1, x ^ 3 = 0 by rw [integral_pow]; norm_num, mul_zero]
      simp only [Matrix.cons_val_fin_one, PiLp.zero_apply,
        show (0 : ℝ) ^ 3 = 0 by norm_num, mul_zero, sub_zero, add_zero,
        show (-t) ^ 3 = -(t ^ 3) by ring]
      field_simp [ht2]; ring
  rw [hfun, show (p3Rule1D t).eval (fun y ↦
      ∑ s ∈ P.support, Quadrature.evalMvPoly (MvPolynomial.monomial s (P.coeff s)) y) =
      ∑ s ∈ P.support,
        (p3Rule1D t).eval (Quadrature.evalMvPoly (MvPolynomial.monomial s (P.coeff s))) by
      rw [Quadrature.QuadratureRule.eval_def]
      simp_rw [Finset.mul_sum, Quadrature.QuadratureRule.eval_def]; exact Finset.sum_comm,
    integral_finsetSum P.support hmono_int]
  exact Finset.sum_congr rfl hmono

/-- Stochastic order 3 of `p3Measure1D` on $[-1, 1]$. -/
theorem isStochasticOrder_p3Measure1D :
    Quadrature.IsStochasticOrder p3Measure1D (Quadrature.symmCube 1) 3 := by
  rw [Quadrature.isStochasticOrder_iff]
  have hIoo_meas : MeasurableSet (p3Rule1D '' Set.Ioo (0 : ℝ) 1) :=
    measurableEmbedding_p3Rule1D.measurableSet_image.mpr measurableSet_Ioo
  have hae : ∀ᵐ ξ ∂p3Measure1D, ξ ∈ p3Rule1D '' Set.Ioo (0 : ℝ) 1 := by
    rw [ae_iff, p3Measure1D_def]
    change (p3SampleMeasure1D.map p3Rule1D) (p3Rule1D '' Set.Ioo (0 : ℝ) 1)ᶜ = 0
    rw [Measure.map_apply measurable_p3Rule1D hIoo_meas.compl]
    have hpre : p3Rule1D ⁻¹' (p3Rule1D '' Set.Ioo (0 : ℝ) 1)ᶜ = (Set.Ioo (0 : ℝ) 1)ᶜ := by
      ext t; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_image]
      exact not_congr ⟨fun ⟨s, hs, hst⟩ ↦ measurableEmbedding_p3Rule1D.injective hst ▸ hs,
        fun ht ↦ ⟨t, ht, rfl⟩⟩
    rw [hpre, p3SampleMeasure1D_def, withDensity_apply _ measurableSet_Ioo.compl]
    rw [Measure.restrict_restrict measurableSet_Ioo.compl, Set.compl_inter_self,
      Measure.restrict_empty, lintegral_zero_measure]
  filter_upwards [hae] with _ ⟨t, ht, hEq⟩
  exact hEq ▸ isExactOrder_p3Rule1D_three ht.1.ne'

private lemma measurePreserving_neg_real : MeasurePreserving (fun t : ℝ ↦ -t) volume volume := by
  have hmap : Measure.map (fun t : ℝ ↦ -t) volume = volume := by
    let L : ℝ →ₗ[ℝ] ℝ := (-1 : ℝ) • LinearMap.id
    have hdet : LinearMap.det L = -1 := by simp [L]
    have hne : LinearMap.det L ≠ 0 := by rw [hdet]; norm_num
    rw [(show (fun t : ℝ ↦ -t) = L by ext; simp [L]),
      Measure.map_linearMap_addHaar_eq_smul_addHaar volume hne, hdet]
    norm_num
  exact ⟨measurable_neg, hmap⟩

/-- Unbiasedness of `p3Measure1D` on $[-1, 1]$. -/
theorem isUnbiasedRule_p3Measure1D :
    Quadrature.IsUnbiasedRule p3Measure1D (Quadrature.symmCube 1) := by
  intro f hf
  have hemb := measurableEmbedding_p3Rule1D
  let e : E^1 ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hmp : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
      (volume_preserving_funUnique (Fin 1) ℝ)
  have he_symm : ∀ t : ℝ, e.symm t = WithLp.toLp 2 ![t] := fun t ↦ by
    ext i; fin_cases i; simp [e]
  have hpre : e.symm ⁻¹' Quadrature.symmCube 1 = Set.Icc (-1 : ℝ) 1 := by
    ext t
    simp only [Set.mem_preimage, Quadrature.mem_symmCube_iff, Set.mem_Icc, he_symm]
    exact ⟨fun h ↦ by simpa using h 0, fun h i ↦ by fin_cases i; simpa using h⟩
  have hmp_symm : MeasurePreserving e.symm volume volume := hmp.symm e
  have hf_Icc : IntegrableOn (f ∘ e.symm) (Set.Icc (-1 : ℝ) 1) volume := by
    rw [← hpre]
    exact (hmp_symm.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr hf
  have hint_pos : IntegrableOn (fun t : ℝ ↦ f (WithLp.toLp 2 ![t])) (Set.Ioo 0 1) volume := by
    refine (hf_Icc.mono_set
      (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc (by norm_num) le_rfl))).congr_fun
      (fun t _ ↦ by simp [he_symm]) measurableSet_Ioo
  have hint_neg : IntegrableOn (fun t : ℝ ↦ f (WithLp.toLp 2 ![-t])) (Set.Ioo 0 1) volume := by
    have hpre_neg : (fun t : ℝ ↦ -t) ⁻¹' Set.Icc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) 1 := by
      ext t; simp only [Set.mem_preimage, Set.mem_Icc]
      exact ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
        fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩
    have hf_neg_Icc :
        IntegrableOn ((f ∘ e.symm) ∘ (fun t : ℝ ↦ -t)) (Set.Icc (-1 : ℝ) 1) volume := by
      rw [← hpre_neg]
      exact (measurePreserving_neg_real.integrableOn_comp_preimage
        (Homeomorph.neg ℝ).toMeasurableEquiv.measurableEmbedding).mpr hf_Icc
    exact (hf_neg_Icc.mono_set
      (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc (by norm_num) le_rfl))).congr_fun
      (fun t _ ↦ by simp [he_symm]) measurableSet_Ioo
  let g1 : ℝ → ℝ := fun t ↦ f (WithLp.toLp 2 ![t]) + f (WithLp.toLp 2 ![-t])
  let g2 : ℝ → ℝ := fun t ↦ (6 * t ^ 2 - 2) * f 0
  have hint_g2 : IntegrableOn g2 (Set.Ioo (0 : ℝ) 1) volume :=
    ((by fun_prop : Continuous g2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Set.Ioo_subset_Icc_self
  have hae_eq : (fun t : ℝ ↦ (ENNReal.ofReal (3 * t ^ 2)).toReal • (p3Rule1D t).eval f)
      =ᵐ[volume.restrict (Set.Ioo 0 1)] (fun t ↦ g1 t + g2 t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht_ne : t ≠ 0 := ht.1.ne'
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, p3Rule1D_eval]
    dsimp [g1, g2]
    field_simp [ht_ne]
    ring
  refine ⟨?_, ?_⟩
  · rw [p3Measure1D_def, hemb.integrable_map_iff, p3SampleMeasure1D_def,
      integrable_withDensity_iff_integrable_smul₀'
        (by fun_prop : Continuous fun t : ℝ ↦ 3 * t ^ 2).aemeasurable.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact ((hint_pos.add hint_neg).add hint_g2).congr hae_eq.symm
  · rw [p3Measure1D_def, hemb.integral_map, p3SampleMeasure1D_def,
      integral_withDensity_eq_integral_toReal_smul₀
        (by fun_prop : Continuous fun t : ℝ ↦ 3 * t ^ 2).aemeasurable.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    rw [integral_congr_ae hae_eq]
    have hg2_int : ∫ t in Set.Ioo (0 : ℝ) 1, g2 t = 0 := by
      dsimp [g2]
      rw [integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ ↦ by
            simpa using (((hasDerivAt_pow 3 t).const_mul 2).sub
              ((hasDerivAt_id t).const_mul 2)).congr_deriv (by ring))
          ((by fun_prop : Continuous fun t : ℝ ↦ 6 * t ^ 2 - 2).intervalIntegrable 0 1)]
      norm_num
    have hint_sum : IntegrableOn
        (fun t ↦ f (WithLp.toLp 2 ![t]) + f (WithLp.toLp 2 ![-t])) (Set.Ioo (0 : ℝ) 1) volume :=
      hint_pos.add hint_neg
    rw [show (fun t : ℝ ↦ g1 t + g2 t) =
      fun t ↦ (f (WithLp.toLp 2 ![t]) + f (WithLp.toLp 2 ![-t])) + g2 t from rfl,
      integral_add hint_sum hint_g2, hg2_int, add_zero, integral_add hint_pos hint_neg]
    have hI1 : ∫ y in Quadrature.symmCube 1, f y = ∫ t in Set.Ioo (-1 : ℝ) 1, f (e.symm t) := by
      rw [← hmp_symm.setIntegral_preimage_emb e.symm.measurableEmbedding f
        (Quadrature.symmCube 1), hpre, integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo]
    have hsplit : Set.Ioo (-1 : ℝ) 1 =ᵐ[volume] Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo (0 : ℝ) 1 :=
      ae_eq_set.mpr ⟨measure_mono_null (fun t ht ↦ by
        simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_union, not_or, not_and, not_lt] at ht
        exact Set.mem_singleton_iff.mpr
          (le_antisymm (not_lt.mp fun hlt ↦ not_le.mpr ht.1.2 (ht.2.2 hlt)) (ht.2.1 ht.1.1)))
        (by simp), by rw [Set.sdiff_eq_empty.mpr (Set.union_subset
          (Set.Ioo_subset_Ioo_right (by norm_num)) (Set.Ioo_subset_Ioo_left (by norm_num))),
          measure_empty]⟩
    have hI_left : ∫ t in Set.Ioo (-1 : ℝ) 0, f (e.symm t) =
        ∫ t in Set.Ioo (0 : ℝ) 1, f (WithLp.toLp 2 ![-t]) := by
      rw [← measurePreserving_neg_real.setIntegral_preimage_emb
        (Homeomorph.neg ℝ).toMeasurableEquiv.measurableEmbedding (fun t ↦ f (e.symm t))
        (Set.Ioo (-1) 0), show (fun t : ℝ ↦ -t) ⁻¹' Set.Ioo (-1 : ℝ) 0 = Set.Ioo (0 : ℝ) 1 by
          ext t; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;> intro h <;>
            exact ⟨by linarith [h.2], by linarith [h.1]⟩]
      exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by simp [he_symm]
    have hint_left : IntegrableOn (fun t : ℝ ↦ f (e.symm t)) (Set.Ioo (-1 : ℝ) 0) volume :=
      hf_Icc.mono_set (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl (by norm_num)))
    have hint_right : IntegrableOn (fun t : ℝ ↦ f (e.symm t)) (Set.Ioo (0 : ℝ) 1) volume :=
      hint_pos.congr_fun (fun t _ ↦ by simp [he_symm]) measurableSet_Ioo
    rw [hI1, setIntegral_congr_set hsplit, setIntegral_union
      (Set.disjoint_left.mpr fun t h1 h2 ↦ by linarith [h1.2, h2.1]) measurableSet_Ioo
      hint_left hint_right, hI_left, add_comm]
    exact congrArg (_ + ·) (setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by simp [he_symm])

/-- Negative center-weight witness for `p3Rule1D` when $0 < t < 1 / \sqrt{3}$. -/
theorem p3Rule1D_center_weight_neg {t : ℝ} (ht0 : 0 < t) (ht : t < 1 / Real.sqrt 3) :
    (p3Rule1D t).weights 1 < 0 := by
  dsimp [p3Rule1D]
  have ht2 : t ^ 2 < 1 / 3 := by
    have hsq := pow_lt_pow_left₀ ht ht0.le (show 2 ≠ 0 by decide)
    rwa [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq
  have hdiv : 2 / (3 * t ^ 2) > 2 := by rw [gt_iff_lt, lt_div_iff₀ (by positivity)]; linarith
  linarith

end

end Papers.arxiv_2504_11976

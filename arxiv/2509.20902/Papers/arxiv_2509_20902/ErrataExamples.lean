module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Nesterov, "Universal Complexity
   Bounds for Universal Gradient Methods in Nonlinear Optimization", arXiv:2509.20902,
   https://arxiv.org/abs/2509.20902. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2509_20902.DualUniversalGM
public import Papers.arxiv_2509_20902.NonconvexGGM
public import Papers.arxiv_2509_20902.NonHolderExamples

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Counterexamples for Statement Discrepancies in Universal Gradient Methods

Self-contained concrete counterexamples on canonical real optimization carriers documenting five
statement discrepancies identified while formalizing Nesterov's universal gradient methods: the
$N = 1$ boundary in the nonconvex Universal General Gradient Method, the unshifted iterate average
and $1 / S_k$ Bregman factor in the Primal Gradient Method, Step-1 trial-point evaluation in the
Dual Gradient Method, and uniformly bounded gradients versus global curvature regularity.

## Main declarations

- `Papers.«arxiv-2509.20902».th_GGM_N_eq_one_counterexample`,
  `Papers.«arxiv-2509.20902».th_PGM_unshifted_avg_counterexample`,
  `Papers.«arxiv-2509.20902».eq_RatePGM_one_div_S_counterexample`,
  `Papers.«arxiv-2509.20902».met_DGM_printed_step_counterexample`,
  `Papers.«arxiv-2509.20902».bounded_grad_not_hasGlobalCurvatureDom_counterexample`.
- `Papers.«arxiv-2509.20902».dgmPrintedTrial0` (`Papers.«arxiv-2509.20902».dgmPrintedTrial0_def`,
  `Papers.«arxiv-2509.20902».isMinOn_dgmPrintedTrial0`),
  `Papers.«arxiv-2509.20902».dgmPrintedStepCond0`
  (`Papers.«arxiv-2509.20902».dgmPrintedStepCond0_def`,
  `Papers.«arxiv-2509.20902».dgmPrintedStepCond0_iff`).
- `Papers.«arxiv-2509.20902».chirpBoundedGradObj`
  (`Papers.«arxiv-2509.20902».chirpBoundedGradObj_def`,
  `Papers.«arxiv-2509.20902».chirpBoundedGradObj_apply`),
  `Papers.«arxiv-2509.20902».chirpBoundedGradDeriv`
  (`Papers.«arxiv-2509.20902».chirpBoundedGradDeriv_def`,
  `Papers.«arxiv-2509.20902».chirpBoundedGradDeriv_apply`).

## Source correspondence

Read against `SelfGMArXiv.tex` (`arXiv:2509.20902v1`):
- Section 2 (`\label{sc-Mod}`, line 345, `\label{ass-Dom}`): `chirpBoundedGradObj`,
  `chirpBoundedGradDeriv`, `bounded_grad_not_hasGlobalCurvatureDom_counterexample`.
- Section 4 (`\label{sc-NonConv}`, lines 903, 912, `\label{th-GGM}`, `\label{eq-GGMStop}`,
  `\label{eq-UpMG}`): `th_GGM_N_eq_one_counterexample`.
- Section 5 (`\label{sc-UMSimple}`, lines 1111, 1116, 1119, 1208, 1210, 1212, 1226,
  `\label{met-PGM}`, `\label{th-PGM}`, `\label{eq-RatePGM}`, `\label{met-DGM}`, `\label{th-DGM}`,
  `\label{eq-RateDGM}`): `th_PGM_unshifted_avg_counterexample`,
  `eq_RatePGM_one_div_S_counterexample`, `dgmPrintedTrial0`, `dgmPrintedStepCond0`,
  `isMinOn_dgmPrintedTrial0`, `met_DGM_printed_step_counterexample`.

These concrete counterexamples correspond to the five formalization notes recorded in
`README.md#formalization-notes` for `arXiv:2509.20902v1` (`SelfGMArXiv.tex` lines 345, 903/912,
1111/1119, 1116, and 1210/1212/1226).
-/

public section
noncomputable section

open Filter Optimization Set Topology
open scoped InnerProductSpace Real

namespace Papers.arxiv_2509_20902

/-! ### 1. Boundary case $N = 1$ for the nonconvex Universal General Gradient Method -/

private lemma globalCurvatureIntegral_exConsRight_eq {r : ℝ} (hr : 0 ≤ r) :
    globalCurvatureIntegral exConsRight univ r =
      r ^ (3 / 2 : ℝ) * globalCurvatureIntegral exConsRight univ 1 := by
  simpa only [mul_one] using globalCurvatureIntegral_exConsRight_smul (r := 1) hr

private lemma integralComplexityGauge_exConsRight_eq {t : ℝ} (ht : 0 ≤ t) :
    integralComplexityGauge exConsRight univ t =
      (t / globalCurvatureIntegral exConsRight univ 1) ^ (2 / 3 : ℝ) := by
  set σ₁ : ℝ := globalCurvatureIntegral exConsRight univ 1
  have hσ₁ : 0 < σ₁ := globalCurvatureIntegral_exConsRight_one_pos
  have hr_nn : 0 ≤ (t / σ₁) ^ (2 / 3 : ℝ) := Real.rpow_nonneg (div_nonneg ht hσ₁.le) _
  have hr_mem := mem_curvatureDomain_univ_of_pos globalCurvatureBound_exConsRight_one_pos hr_nn
  have hne : ∃ t₀ ∈ curvatureDomain (univ : Set ℝ), 0 < globalCurvatureBound exConsRight univ t₀ :=
    ⟨1, mem_curvatureDomain_univ_of_pos globalCurvatureBound_exConsRight_one_pos zero_le_one,
      globalCurvatureBound_exConsRight_one_pos⟩
  refine integralComplexityGauge_eq hasGlobalCurvatureDom_exConsRight hne hr_mem ?_
  rw [globalCurvatureIntegral_exConsRight_eq hr_nn, ← Real.rpow_mul (div_nonneg ht hσ₁.le),
    show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, Real.rpow_one, div_mul_cancel₀ _ hσ₁.ne']

/-- Concrete $N = 1$ counterexample for the nonconvex Universal General Gradient Method Lipschitz
bound: on $Q = \mathbb{R}$ with $f(x) = \frac{2}{3} |x|^{3/2}$, $x_0 = 1$, $f_* = 0$,
$\Delta_0 = f(x_0) - f_*$, and $M_0 = \hat{\gamma}_f(\Delta_0)$, large $\delta > 0$ satisfies all
hypotheses and the stopping condition at $N = 1$, yet $\hat{\gamma}_f(2 \Delta_0 / N) < M_0$,
reversing $M_k \le \hat{\gamma}_f(\varepsilon_N)$ at $k = 0$. -/
theorem th_GGM_N_eq_one_counterexample :
    let Q : Set ℝ := Set.univ; let f : ℝ → ℝ := exConsRight
    let g : ℝ → StrongDual ℝ ℝ := fun x ↦ innerSL ℝ (exConsRightDeriv x)
    let x₀ : ℝ := 1; let fStar : ℝ := 0; let Δ₀ : ℝ := f x₀ - fStar
    let M₀ : ℝ := integralCurvatureScaleBound f Set.univ Δ₀
    let σ₁ : ℝ := globalCurvatureIntegral f Set.univ 1
    let δ : ℝ := (2 : ℝ) ^ (5 / 2 : ℝ) * Δ₀ * (2 * σ₁ / Δ₀ + 1); let N : ℕ := 1
    IsClosed Q ∧ Convex ℝ Q ∧ HasGlobalCurvatureDom f Set.univ ∧
      (∀ z : ℝ, HasFDerivAt f (g z) z) ∧ (∀ z ∈ Q, fStar ≤ f z) ∧ x₀ ∈ Q ∧
      0 < M₀ ∧ M₀ ≤ integralCurvatureScaleBound f Set.univ Δ₀ ∧ 0 < δ ∧ 1 ≤ N ∧
      (N : ℝ) * globalCurvatureIntegral f Set.univ
        ((2 : ℝ) ^ (5 / 2 : ℝ) * (Δ₀ / ((N : ℝ) * δ))) < Δ₀ ∧
      integralCurvatureScaleBound f Set.univ (2 * Δ₀ / (N : ℝ)) < ggmLip Q f g δ x₀ M₀ 0 := by
  intro Q f g x₀ fStar Δ₀ M₀ σ₁ δ N
  have hΔ₀_val : Δ₀ = 2 / 3 := by change exConsRight 1 - 0 = 2 / 3; rw [exConsRight_apply]; norm_num
  have hΔ₀_pos : 0 < Δ₀ := by linarith
  have hσ₁_pos : 0 < σ₁ := globalCurvatureIntegral_exConsRight_one_pos
  have hs_half : integralComplexityGauge f Set.univ (Δ₀ / 2) = ((Δ₀ / 2) / σ₁) ^ (2 / 3 : ℝ) :=
    integralComplexityGauge_exConsRight_eq (by positivity)
  have hs_half_pos : 0 < integralComplexityGauge f Set.univ (Δ₀ / 2) := by rw [hs_half]; positivity
  have hM₀_pos : 0 < M₀ := by dsimp only [M₀]; rw [integralCurvatureScaleBound_def]; positivity
  set c : ℝ := 2 * σ₁ / Δ₀ + 1
  have hc_gt_one : 1 < c := by
    dsimp only [c]; linarith [div_pos (mul_pos zero_lt_two hσ₁_pos) hΔ₀_pos]
  have hc_pos : 0 < c := zero_lt_one.trans hc_gt_one
  have hδ_pos : 0 < δ := by change 0 < (2 : ℝ) ^ (5 / 2 : ℝ) * Δ₀ * c; positivity
  have hN1 : (N : ℝ) = 1 := by dsimp only [N]; norm_num
  have hstop : (N : ℝ) * globalCurvatureIntegral f Set.univ
      ((2 : ℝ) ^ (5 / 2 : ℝ) * (Δ₀ / ((N : ℝ) * δ))) < Δ₀ := by
    have h25 : (0 : ℝ) < (2 : ℝ) ^ (5 / 2 : ℝ) := by positivity
    have harg : (2 : ℝ) ^ (5 / 2 : ℝ) * (Δ₀ / ((N : ℝ) * δ)) = 1 / c := by
      rw [hN1, one_mul]; dsimp only [δ]; change _ * (Δ₀ / (_ * Δ₀ * c)) = 1 / c
      field_simp [h25.ne', hΔ₀_pos.ne', hc_pos.ne']
    rw [harg, hN1, one_mul, globalCurvatureIntegral_exConsRight_eq (by positivity)]
    have hrpow_lt : (1 / c) ^ (3 / 2 : ℝ) < 1 / c := by
      simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt (by positivity)
        ((div_lt_one hc_pos).2 hc_gt_one) (by norm_num : (1 : ℝ) < 3 / 2)
    have hc_bound : 2 * σ₁ < c * Δ₀ :=
      (div_lt_iff₀ hΔ₀_pos).1 (by dsimp only [c]; linarith : 2 * σ₁ / Δ₀ < c)
    have hdiv_lt : (1 / c) * σ₁ < Δ₀ := by rw [one_div_mul_eq_div, div_lt_iff₀ hc_pos]; linarith
    exact (mul_lt_mul_of_pos_right hrpow_lt hσ₁_pos).trans hdiv_lt
  have hrev : integralCurvatureScaleBound f Set.univ (2 * Δ₀ / (N : ℝ)) <
      ggmLip Q f g δ x₀ M₀ 0 := by
    rw [ggmLip_zero, hN1, div_one]; dsimp only [M₀]
    rw [integralCurvatureScaleBound_def, integralCurvatureScaleBound_def,
      show 2 * Δ₀ / 2 = Δ₀ by ring]
    set s : ℝ := integralComplexityGauge f Set.univ (Δ₀ / 2)
    have hs₁_eq : integralComplexityGauge f Set.univ Δ₀ = (2 : ℝ) ^ (2 / 3 : ℝ) * s := by
      rw [integralComplexityGauge_exConsRight_eq hΔ₀_pos.le,
        show Δ₀ / σ₁ = 2 * ((Δ₀ / 2) / σ₁) by ring, Real.mul_rpow zero_le_two (by positivity),
        ← hs_half]
    have hs₁_sq : integralComplexityGauge f Set.univ Δ₀ ^ 2 = (2 : ℝ) ^ (4 / 3 : ℝ) * s ^ 2 := by
      rw [hs₁_eq, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (2 / 3 : ℝ)) 2,
        ← Real.rpow_mul zero_le_two]; norm_num
    have hpow_gt : (2 : ℝ) < (2 : ℝ) ^ (4 / 3 : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num : (1 : ℝ) < 4 / 3)
    have hden_lt : 2 * s ^ 2 < integralComplexityGauge f Set.univ Δ₀ ^ 2 := by
      rw [hs₁_sq]; exact mul_lt_mul_of_pos_right hpow_gt (sq_pos_of_pos hs_half_pos)
    exact (div_lt_div_of_pos_left (by positivity) (by positivity) hden_lt).trans_eq
      (by field_simp [hs_half_pos.ne'])
  refine ⟨isClosed_univ, convex_univ, hasGlobalCurvatureDom_exConsRight,
    fun z ↦ (hasDerivAt_exConsRight z).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
      dsimp only [g]; rw [innerSL_apply_apply]; simp),
    fun z _ ↦ by dsimp only [fStar, f]; rw [exConsRight_apply]; positivity,
    mem_univ _, hM₀_pos, le_rfl, hδ_pos, le_rfl, hstop, hrev⟩

/-! ### 2 & 3. Counterexamples for the Universal Primal Gradient Method -/

private lemma fderiv_quad_real (x v : ℝ) :
    fderiv ℝ (fun z : ℝ ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x v = x * v := by
  rw [(hasFDerivAt_half_norm_sq x).fderiv, innerSL_apply_apply]; simp [mul_comm]

private lemma convexOn_quad_real : ConvexOn ℝ univ (fun z : ℝ ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) :=
  strongConvexOn_zero.mp ((strongConvexOn_half_norm_sq convex_univ).mono zero_le_one)

private lemma differentiableAt_quad_real (z : ℝ) (_ : z ∈ (univ : Set ℝ)) :
    DifferentiableAt ℝ (fun u : ℝ ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) z :=
  (hasFDerivAt_half_norm_sq z).differentiableAt

private lemma curvatureScaleBound_quad_real_one :
    curvatureScaleBound (fun z : ℝ ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) 1 = 1 := by
  let f : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  have hne : ∃ t₀ : ℝ, 0 < globalCurvatureBound f univ t₀ :=
    ⟨1, by rw [globalCurvatureBound_half_norm_sq zero_le_one]; norm_num⟩
  have hs : complexityGauge f (1 / 2 : ℝ) = 1 :=
    complexityGauge_eq hasGlobalCurvatureDom_half_norm_sq convexOn_quad_real hne zero_le_one
      (by rw [globalCurvatureBound_half_norm_sq zero_le_one]; norm_num)
  rw [curvatureScaleBound_def, hs]; norm_num

private lemma bregmanMapObj_quad_real_zero {M : ℝ} (hM : M ≠ 0) (x z : ℝ) :
    bregmanMapObj (fun u : ℝ ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) (fun u : ℝ ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2)
        (fun _ ↦ 0) M x z =
      ((M - 1) / (2 * M)) * x ^ 2 + (M / 2) * (z - ((M - 1) / M) * x) ^ 2 := by
  rw [bregmanMapObj_def, fderiv_quad_real, bregmanDivergence_half_norm_sq]
  simp only [Real.norm_eq_abs, sq_abs]; field_simp [hM]; ring

private lemma bregmanMap_quad_real_zero {M : ℝ} (hM : 0 < M) (x : ℝ) :
    bregmanMap univ (fun u : ℝ ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) (fun u : ℝ ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2)
        (fun _ ↦ 0) M x = ((M - 1) / M) * x := by
  refine bregmanMap_eq_of_isMinOn (strongConvexOn_half_norm_sq convex_univ) zero_lt_one
    (convexOn_const 0 convex_univ) hM (mem_univ _) fun z _ ↦ ?_
  change bregmanMapObj _ _ _ M x (((M - 1) / M) * x) ≤ bregmanMapObj _ _ _ M x z
  rw [bregmanMapObj_quad_real_zero hM.ne', bregmanMapObj_quad_real_zero hM.ne', sub_self]
  linarith [show 0 ≤ (M / 2) * (z - (M - 1) / M * x) ^ 2 by positivity]

private lemma bregmanMapVal_quad_real_zero {M : ℝ} (hM : 0 < M) (x : ℝ) :
    bregmanMapVal univ (fun u : ℝ ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) (fun u : ℝ ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2)
        (fun _ ↦ 0) M x = ((M - 1) / (2 * M)) * x ^ 2 := by
  rw [bregmanMapVal_def, bregmanMap_quad_real_zero hM, bregmanMapObj_quad_real_zero hM.ne',
    sub_self]; ring

/-- Concrete $k = 0$ counterexample for the unshifted weighted average
$S_k^{-1} \sum_{i=0}^k L_{i+1}^{-1} (f(x_i) + \Psi(x_i))$ in the Universal Primal Gradient Method:
on $Q = \mathbb{R}$ with $f(x) = d(x) = \frac{1}{2} \|x\|^2$, $\Psi(x) = 10 \|x\|$,
$\varepsilon = 1$, $L_0 = 1$, $x_0 = 1$, and minimizer $x^* = 0$, all hypotheses hold while the
unshifted $k = 0$ average equals $21 / 2$, exceeding both rate bounds. -/
theorem th_PGM_unshifted_avg_counterexample :
    let Q : Set ℝ := Set.univ; let f : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2; let d : ℝ → ℝ := f
    let Ψ : ℝ → ℝ := fun x ↦ 10 * ‖x‖; let ε : ℝ := 1; let L₀ : ℝ := 1
    let x₀ : ℝ := 1; let xStar : ℝ := 0
    let unshiftedAvg : ℝ := (1 / pgmWeightSum Q f d Ψ ε x₀ L₀ 0) * ∑ i ∈ Finset.range 1,
      (1 / pgmLip Q f d Ψ ε x₀ L₀ (i + 1)) *
        (f (pgmPoint Q f d Ψ ε x₀ L₀ i) + Ψ (pgmPoint Q f d Ψ ε x₀ L₀ i))
    IsClosed Q ∧ StrongConvexOn Q 1 d ∧ (∀ z ∈ Q, DifferentiableAt ℝ d z) ∧
      ConvexOn ℝ Q Ψ ∧ LowerSemicontinuousOn Ψ Q ∧ HasGlobalCurvatureDom f Set.univ ∧
      ConvexOn ℝ Set.univ f ∧ 0 < ε ∧ 0 < L₀ ∧ L₀ ≤ curvatureScaleBound f ε ∧ x₀ ∈ Q ∧
      xStar ∈ Q ∧ IsMinOn (fun x ↦ f x + Ψ x) Q xStar ∧
      ε / 2 + (2 / ((0 : ℝ) + 1)) * curvatureScaleBound f ε * bregmanDivergence d xStar x₀ <
        unshiftedAvg - (f xStar + Ψ xStar) ∧
      (1 / pgmWeightSum Q f d Ψ ε x₀ L₀ 0) *
          (∑ i ∈ Finset.range 1, (1 / pgmLip Q f d Ψ ε x₀ L₀ (i + 1)) *
            (f (pgmPoint Q f d Ψ ε x₀ L₀ i) +
              fderiv ℝ f (pgmPoint Q f d Ψ ε x₀ L₀ i) (xStar - pgmPoint Q f d Ψ ε x₀ L₀ i))) +
        Ψ xStar + ε / 2 +
        (1 / pgmWeightSum Q f d Ψ ε x₀ L₀ 0) * bregmanDivergence d xStar x₀ < unshiftedAvg := by
  intro Q f d Ψ ε L₀ x₀ xStar unshiftedAvg
  have hΨ_conv : ConvexOn ℝ Q Ψ := ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
    dsimp only [Ψ]; refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, smul_eq_mul,
      smul_eq_mul]; ring⟩
  have hΨ_cont : Continuous Ψ := by dsimp only [Ψ]; fun_prop
  have hγ : curvatureScaleBound f ε = 1 := curvatureScaleBound_quad_real_one
  have hmin : IsMinOn (fun x ↦ f x + Ψ x) Q xStar := fun x _ ↦ by
    change f 0 + Ψ 0 ≤ f x + Ψ x; dsimp only [f, Ψ]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero]; positivity
  have hL₁_pos : 0 < pgmLip Q f d Ψ ε x₀ L₀ 1 := pgmLip_pos zero_lt_one 1
  have hL₁_le : pgmLip Q f d Ψ ε x₀ L₀ 1 ≤ 1 :=
    (pgmLip_le_curvatureScaleBound hasGlobalCurvatureDom_half_norm_sq convexOn_quad_real
      zero_lt_one zero_lt_one hγ.symm.le 1).trans_eq hγ
  have hunshifted : unshiftedAvg = 21 / 2 := by
    dsimp only [unshiftedAvg]; rw [Finset.sum_range_one, pgmWeightSum_zero, pgmPoint_zero,
      show f x₀ + Ψ x₀ = 21 / 2 by dsimp only [f, Ψ, x₀]; norm_num]; field_simp [hL₁_pos.ne']
  have hbreg : bregmanDivergence d xStar x₀ = 1 / 2 := by
    dsimp only [d, f, xStar, x₀]; rw [bregmanDivergence_half_norm_sq]; norm_num
  have hlt₁ : ε / 2 + (2 / ((0 : ℝ) + 1)) * curvatureScaleBound f ε * bregmanDivergence d xStar x₀ <
      unshiftedAvg - (f xStar + Ψ xStar) := by
    rw [hγ, hbreg, hunshifted, show f xStar + Ψ xStar = 0 by dsimp only [f, Ψ, xStar]; norm_num]
    dsimp only [ε]; norm_num
  have hlt₂ :
      (1 / pgmWeightSum Q f d Ψ ε x₀ L₀ 0) *
          (∑ i ∈ Finset.range 1, (1 / pgmLip Q f d Ψ ε x₀ L₀ (i + 1)) *
            (f (pgmPoint Q f d Ψ ε x₀ L₀ i) +
              fderiv ℝ f (pgmPoint Q f d Ψ ε x₀ L₀ i) (xStar - pgmPoint Q f d Ψ ε x₀ L₀ i))) +
        Ψ xStar + ε / 2 +
        (1 / pgmWeightSum Q f d Ψ ε x₀ L₀ 0) * bregmanDivergence d xStar x₀ < unshiftedAvg := by
    rw [Finset.sum_range_one, pgmWeightSum_zero, pgmPoint_zero, hbreg, hunshifted,
      show f x₀ + fderiv ℝ f x₀ (xStar - x₀) = -1 / 2 by
        dsimp only [f, x₀, xStar]; rw [fderiv_quad_real]; norm_num,
      show Ψ xStar = 0 by dsimp only [Ψ, xStar]; norm_num]
    set L₁ := pgmLip Q f d Ψ ε x₀ L₀ 1
    rw [show (1 / (1 / L₁)) * ((1 / L₁) * (-1 / 2)) + 0 + ε / 2 + (1 / (1 / L₁)) * (1 / 2) =
      L₁ / 2 by dsimp only [ε]; field_simp [hL₁_pos.ne']; ring]; linarith
  exact ⟨isClosed_univ, strongConvexOn_half_norm_sq convex_univ, differentiableAt_quad_real,
    hΨ_conv, hΨ_cont.continuousOn.lowerSemicontinuousOn, hasGlobalCurvatureDom_half_norm_sq,
    convexOn_quad_real, zero_lt_one, zero_lt_one, hγ.symm.le, mem_univ _, mem_univ _, hmin, hlt₁,
    hlt₂⟩

/-- Concrete $k = 0$ counterexample showing that the weighted Primal Gradient Method rate bound
requires $2 / S_k$ rather than $1 / S_k$ in front of $D_d(y, x_0)$ even for `pgmAvgObj`: on
$Q = \mathbb{R}$ with $f(x) = d(x) = \frac{1}{2} \|x\|^2$, $\Psi = 0$, $\varepsilon = 1$,
$L_0 = 1$, $x_0 = 4$, and $y = 0$, all hypotheses hold while the $1 / S_0$ bound evaluates to
$-7 / 2 < 0$, strictly below `pgmAvgObj Q f d Ψ ε x₀ L₀ 0 = 0`. -/
theorem eq_RatePGM_one_div_S_counterexample :
    let Q : Set ℝ := Set.univ; let f : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2; let d : ℝ → ℝ := f
    let Ψ : ℝ → ℝ := fun _ ↦ 0; let ε : ℝ := 1; let L₀ : ℝ := 1; let x₀ : ℝ := 4; let y : ℝ := 0
    IsClosed Q ∧ StrongConvexOn Q 1 d ∧ (∀ z ∈ Q, DifferentiableAt ℝ d z) ∧
      ConvexOn ℝ Q Ψ ∧ LowerSemicontinuousOn Ψ Q ∧ HasGlobalCurvatureDom f Set.univ ∧
      ConvexOn ℝ Set.univ f ∧ 0 < ε ∧ 0 < L₀ ∧ L₀ ≤ curvatureScaleBound f ε ∧ x₀ ∈ Q ∧ y ∈ Q ∧
      (1 / pgmWeightSum Q f d Ψ ε x₀ L₀ 0) *
          (∑ i ∈ Finset.range 1, (1 / pgmLip Q f d Ψ ε x₀ L₀ (i + 1)) *
            (f (pgmPoint Q f d Ψ ε x₀ L₀ i) +
              fderiv ℝ f (pgmPoint Q f d Ψ ε x₀ L₀ i) (y - pgmPoint Q f d Ψ ε x₀ L₀ i))) +
        Ψ y + ε / 2 + (1 / pgmWeightSum Q f d Ψ ε x₀ L₀ 0) * bregmanDivergence d y x₀ <
        pgmAvgObj Q f d Ψ ε x₀ L₀ 0 := by
  intro Q f d Ψ ε L₀ x₀ y
  have hγ : curvatureScaleBound f ε = 1 := curvatureScaleBound_quad_real_one
  have hbmap : bregmanMap Q f d Ψ 1 4 = 0 := by
    dsimp only [Q, f, d, Ψ]; rw [bregmanMap_quad_real_zero zero_lt_one 4]; norm_num
  have hcond0 : pgmStepCond Q f d Ψ L₀ ε x₀ 0 := by
    rw [pgmStepCond_def]; dsimp only [L₀, ε, x₀]; rw [pow_zero, one_mul, hbmap]
    dsimp only [f]; rw [fderiv_quad_real]; norm_num
  have hidx : pgmStepIndex Q f d Ψ L₀ ε x₀ = 0 := by
    by_contra hne; exact not_pgmStepCond_of_lt_pgmStepIndex ⟨0, hcond0⟩ (Nat.pos_of_ne_zero hne)
      hcond0
  have hL₁ : pgmLip Q f d Ψ ε x₀ L₀ 1 = 1 / 2 := by
    rw [pgmLip_succ, pgmLip_zero, pgmPoint_zero, hidx]; dsimp only [L₀]; norm_num
  have hx₁ : pgmPoint Q f d Ψ ε x₀ L₀ 1 = 0 := by
    simpa only [pgmPoint_succ_eq_bregmanMap, pgmPoint_zero, hL₁,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num] using hbmap
  have hS₀ : pgmWeightSum Q f d Ψ ε x₀ L₀ 0 = 2 := by rw [pgmWeightSum_zero, hL₁]; norm_num
  have havg : pgmAvgObj Q f d Ψ ε x₀ L₀ 0 = 0 := by
    rw [pgmAvgObj_def, Finset.sum_range_one, hS₀, hL₁, hx₁]; dsimp only [f, Ψ]; norm_num
  have hlhs :
      (1 / pgmWeightSum Q f d Ψ ε x₀ L₀ 0) *
          (∑ i ∈ Finset.range 1, (1 / pgmLip Q f d Ψ ε x₀ L₀ (i + 1)) *
            (f (pgmPoint Q f d Ψ ε x₀ L₀ i) +
              fderiv ℝ f (pgmPoint Q f d Ψ ε x₀ L₀ i) (y - pgmPoint Q f d Ψ ε x₀ L₀ i))) +
        Ψ y + ε / 2 + (1 / pgmWeightSum Q f d Ψ ε x₀ L₀ 0) * bregmanDivergence d y x₀ = -7 / 2 := by
    rw [Finset.sum_range_one, hS₀, hL₁, pgmPoint_zero]; dsimp only [d, f, Ψ, ε, x₀, y]
    rw [fderiv_quad_real, bregmanDivergence_half_norm_sq]; norm_num
  refine ⟨isClosed_univ, strongConvexOn_half_norm_sq convex_univ, differentiableAt_quad_real,
    convexOn_const 0 convex_univ, continuousOn_const.lowerSemicontinuousOn,
    hasGlobalCurvatureDom_half_norm_sq, convexOn_quad_real, zero_lt_one, zero_lt_one, hγ.symm.le,
    mem_univ _, mem_univ _, by rw [hlhs, havg]; norm_num⟩

/-! ### 4. Trial-point evaluation counterexample for the Universal Dual Gradient Method -/

section DGMCounterexample

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Initial ($k = 0$) Step-1 trial point $x_{0, i} = \mathcal{B}_{2^i L_0}(x_0)$ of the Universal
Dual Gradient Method, minimizing
$x \mapsto D_d(x, x_0) + \frac{1}{2^i L_0} (f(x_0) + Df(x_0)(x - x_0) + \Psi(x))$ over $Q$. -/
def dgmPrintedTrial0 (Q : Set E) (f d Ψ : E → ℝ) (L₀ : ℝ) (x₀ : E) (i : ℕ) : E :=
  bregmanMap Q f d Ψ ((2 : ℝ) ^ i * L₀) x₀

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».dgmPrintedTrial0`. -/
theorem dgmPrintedTrial0_def (Q : Set E) (f d Ψ : E → ℝ) (L₀ : ℝ) (x₀ : E) (i : ℕ) :
    dgmPrintedTrial0 Q f d Ψ L₀ x₀ i = bregmanMap Q f d Ψ ((2 : ℝ) ^ i * L₀) x₀ := by rfl

/-- Optimality of `dgmPrintedTrial0` for the $k = 0$ dual estimate-sequence Step-1 objective
$x \mapsto D_d(x, x_0) + \frac{1}{2^i L_0} (f(x_0) + Df(x_0)(x - x_0) + \Psi(x))$ on $Q$. -/
theorem isMinOn_dgmPrintedTrial0 [FiniteDimensional ℝ E] {Q : Set E} {f d Ψ : E → ℝ} {L₀ : ℝ}
    {x₀ : E} (hQ_closed : IsClosed Q) (hd_sc : StrongConvexOn Q 1 d)
    (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z) (hΨ_conv : ConvexOn ℝ Q Ψ)
    (hΨ_lsc : LowerSemicontinuousOn Ψ Q) (hx₀ : x₀ ∈ Q) (hL₀ : 0 < L₀) (i : ℕ) :
    IsMinOn (fun x ↦ bregmanDivergence d x x₀ +
      (1 / ((2 : ℝ) ^ i * L₀)) * (f x₀ + fderiv ℝ f x₀ (x - x₀) + Ψ x))
      Q (dgmPrintedTrial0 Q f d Ψ L₀ x₀ i) := by
  have hM_pos : 0 < (2 : ℝ) ^ i * L₀ := mul_pos (pow_pos zero_lt_two i) hL₀
  have hmin := isMinOn_bregmanMap hQ_closed ⟨x₀, hx₀⟩ hd_sc zero_lt_one hd_diff hΨ_conv hΨ_lsc
    (f := f) hM_pos x₀
  intro y hy
  have hmul := mul_le_mul_of_nonneg_left
    (hmin hy : bregmanMapObj f d Ψ ((2 : ℝ) ^ i * L₀) x₀
      (bregmanMap Q f d Ψ ((2 : ℝ) ^ i * L₀) x₀) ≤ bregmanMapObj f d Ψ ((2 : ℝ) ^ i * L₀) x₀ y)
    (one_div_nonneg.mpr hM_pos.le)
  have hrewrite : ∀ z : E, (1 / ((2 : ℝ) ^ i * L₀)) *
      bregmanMapObj f d Ψ ((2 : ℝ) ^ i * L₀) x₀ z =
      bregmanDivergence d z x₀ +
        (1 / ((2 : ℝ) ^ i * L₀)) * (f x₀ + fderiv ℝ f x₀ (z - x₀) + Ψ z) := fun z ↦ by
    rw [bregmanMapObj_def]; field_simp [hM_pos.ne']; ring
  rw [hrewrite, hrewrite] at hmul; change _ ≤ _; rw [dgmPrintedTrial0_def]; exact hmul

/-- Initial ($k = 0$) Step-1 line-search predicate testing the Bregman relaxation condition at the
trial minimizer `dgmPrintedTrial0 Q f d Ψ L₀ x₀ i`. -/
def dgmPrintedStepCond0 (Q : Set E) (f d Ψ : E → ℝ) (L₀ ε : ℝ) (x₀ : E) (i : ℕ) : Prop :=
  let M := (2 : ℝ) ^ i * L₀; let x₀ᵢ := dgmPrintedTrial0 Q f d Ψ L₀ x₀ i
  f (bregmanMap Q f d Ψ M x₀ᵢ) + Ψ (bregmanMap Q f d Ψ M x₀ᵢ) ≤ bregmanMapVal Q f d Ψ M x₀ᵢ + ε / 2

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».dgmPrintedStepCond0`. -/
theorem dgmPrintedStepCond0_def (Q : Set E) (f d Ψ : E → ℝ) (L₀ ε : ℝ) (x₀ : E) (i : ℕ) :
    dgmPrintedStepCond0 Q f d Ψ L₀ ε x₀ i =
      (f (bregmanMap Q f d Ψ ((2 : ℝ) ^ i * L₀) (dgmPrintedTrial0 Q f d Ψ L₀ x₀ i)) +
          Ψ (bregmanMap Q f d Ψ ((2 : ℝ) ^ i * L₀) (dgmPrintedTrial0 Q f d Ψ L₀ x₀ i)) ≤
        bregmanMapVal Q f d Ψ ((2 : ℝ) ^ i * L₀) (dgmPrintedTrial0 Q f d Ψ L₀ x₀ i) + ε / 2) := by
  rfl

/-- Equivalence unfolding `Papers.«arxiv-2509.20902».dgmPrintedStepCond0`. -/
@[simp, grind =]
theorem dgmPrintedStepCond0_iff (Q : Set E) (f d Ψ : E → ℝ) (L₀ ε : ℝ) (x₀ : E) (i : ℕ) :
    dgmPrintedStepCond0 Q f d Ψ L₀ ε x₀ i ↔
      f (bregmanMap Q f d Ψ ((2 : ℝ) ^ i * L₀) (dgmPrintedTrial0 Q f d Ψ L₀ x₀ i)) +
          Ψ (bregmanMap Q f d Ψ ((2 : ℝ) ^ i * L₀) (dgmPrintedTrial0 Q f d Ψ L₀ x₀ i)) ≤
        bregmanMapVal Q f d Ψ ((2 : ℝ) ^ i * L₀) (dgmPrintedTrial0 Q f d Ψ L₀ x₀ i) + ε / 2 :=
  Iff.rfl

/-- Concrete $k = 0$ counterexample showing that evaluating $y_k$ and the line-search condition at
the Step-1 minimizer $x_{k, i_k}$ rather than at $x_k$ in the Universal Dual Gradient Method
violates $\frac{1}{2 L_1} \tilde{f}(y_0) \le \phi_1^* + S_0 \frac{\varepsilon}{4}$: on
$Q = \mathbb{R}$ with $f(x) = d(x) = \frac{1}{2} \|x\|^2$, $\Psi = 0$, $\varepsilon = 1$,
$L_0 = 3 / 4$, and $x_0 = 4$, all standing hypotheses hold and $i = 0$ passes
`dgmPrintedStepCond0` with $x_1 = -4 / 3$, $y_0 = 4 / 9$, $L_1 = 3 / 8$, $S_0 = 8 / 3$, and
$\phi_1(x_1) = -32 / 9$, yet $-26 / 9 < 32 / 243$. -/
theorem met_DGM_printed_step_counterexample :
    let Q : Set ℝ := Set.univ; let f : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2; let d : ℝ → ℝ := f
    let Ψ : ℝ → ℝ := fun _ ↦ 0; let ε : ℝ := 1; let L₀ : ℝ := 3 / 4; let x₀ : ℝ := 4
    let x₁ : ℝ := dgmPrintedTrial0 Q f d Ψ L₀ x₀ 0
    let y₀ : ℝ := bregmanMap Q f d Ψ ((2 : ℝ) ^ 0 * L₀) x₁
    let L₁ : ℝ := (1 / 2 : ℝ) * ((2 : ℝ) ^ 0 * L₀); let S₀ : ℝ := 1 / L₁
    let φ₁ : ℝ → ℝ := fun x ↦
      bregmanDivergence d x x₀ + (1 / (2 * L₁)) * (f x₀ + fderiv ℝ f x₀ (x - x₀) + Ψ x)
    IsClosed Q ∧ StrongConvexOn Q 1 d ∧ (∀ z ∈ Q, DifferentiableAt ℝ d z) ∧
      ConvexOn ℝ Q Ψ ∧ LowerSemicontinuousOn Ψ Q ∧ HasGlobalCurvatureDom f Set.univ ∧
      ConvexOn ℝ Set.univ f ∧ 0 < ε ∧ 0 < L₀ ∧ L₀ ≤ curvatureScaleBound f ε ∧ x₀ ∈ Q ∧
      (∀ i : ℕ, IsMinOn (fun x ↦ bregmanDivergence d x x₀ +
        (1 / ((2 : ℝ) ^ i * L₀)) * (f x₀ + fderiv ℝ f x₀ (x - x₀) + Ψ x))
        Q (dgmPrintedTrial0 Q f d Ψ L₀ x₀ i)) ∧
      x₁ = -4 / 3 ∧ y₀ = 4 / 9 ∧ dgmPrintedStepCond0 Q f d Ψ L₀ ε x₀ 0 ∧
      IsMinOn φ₁ Q x₁ ∧ φ₁ x₁ = -32 / 9 ∧
      φ₁ x₁ + S₀ * (ε / 4) < (1 / (2 * L₁)) * (f y₀ + Ψ y₀) := by
  intro Q f d Ψ ε L₀ x₀ x₁ y₀ L₁ S₀ φ₁
  have hd_sc : StrongConvexOn Q 1 d := strongConvexOn_half_norm_sq convex_univ
  have hΨ_conv : ConvexOn ℝ Q Ψ := convexOn_const 0 convex_univ
  have hΨ_lsc : LowerSemicontinuousOn Ψ Q := continuousOn_const.lowerSemicontinuousOn
  have hγ : curvatureScaleBound f ε = 1 := curvatureScaleBound_quad_real_one
  have hL₀_pos : 0 < L₀ := by dsimp only [L₀]; norm_num
  have hL₀_le : L₀ ≤ curvatureScaleBound f ε := by rw [hγ]; dsimp only [L₀]; norm_num
  have htrial_min := isMinOn_dgmPrintedTrial0 (f := f) isClosed_univ hd_sc
    differentiableAt_quad_real hΨ_conv hΨ_lsc (mem_univ x₀) hL₀_pos
  have hx₁ : x₁ = -4 / 3 := by
    dsimp only [x₁, Q, f, d, Ψ, L₀, x₀]
    rw [dgmPrintedTrial0_def, pow_zero, one_mul, bregmanMap_quad_real_zero (by norm_num)]; norm_num
  have hy₀ : y₀ = 4 / 9 := by
    rw [show y₀ = bregmanMap Q f d Ψ L₀ x₁ by dsimp only [y₀]; rw [pow_zero, one_mul], hx₁]
    dsimp only [Q, f, d, Ψ, L₀]; rw [bregmanMap_quad_real_zero (by norm_num)]; norm_num
  have hcond : dgmPrintedStepCond0 Q f d Ψ L₀ ε x₀ 0 := by
    rw [dgmPrintedStepCond0_iff]
    change f y₀ + Ψ y₀ ≤ bregmanMapVal Q f d Ψ ((2 : ℝ) ^ 0 * L₀) x₁ + ε / 2
    rw [hy₀, hx₁, pow_zero, one_mul]; dsimp only [Q, f, d, Ψ, L₀, ε]
    rw [bregmanMapVal_quad_real_zero (by norm_num)]; norm_num
  have hφ₁_min : IsMinOn φ₁ Q x₁ := by
    simpa only [φ₁, x₁, L₁, show 2 * ((1 / 2 : ℝ) * ((2 : ℝ) ^ 0 * L₀)) = (2 : ℝ) ^ 0 * L₀ by ring]
      using htrial_min 0
  have hφ₁_val : φ₁ x₁ = -32 / 9 := by
    dsimp only [φ₁, L₁]; rw [hx₁]; dsimp only [d, f, Ψ, L₀, x₀]
    rw [bregmanDivergence_half_norm_sq, fderiv_quad_real]; norm_num
  have hfail : φ₁ x₁ + S₀ * (ε / 4) < (1 / (2 * L₁)) * (f y₀ + Ψ y₀) := by
    rw [hφ₁_val, hy₀]; dsimp only [S₀, L₁, L₀, ε, f, Ψ]; norm_num
  exact ⟨isClosed_univ, hd_sc, differentiableAt_quad_real, hΨ_conv, hΨ_lsc,
    hasGlobalCurvatureDom_half_norm_sq, convexOn_quad_real, zero_lt_one, hL₀_pos, hL₀_le,
    mem_univ _, htrial_min, hx₁, hy₀, hcond, hφ₁_min, hφ₁_val, hfail⟩

end DGMCounterexample

/-! ### 5. Uniformly bounded gradient counterexample to global curvature regularity -/

/-- Smooth scalar chirp-damped objective $f(x) = \sin(x^2) / \sqrt{1 + x^2}$ on $\mathbb{R}$, whose
derivative is uniformly bounded on $\mathbb{R}$ while $\hat{\mu}_f(\mathbb{R}; \tau) / \tau$ stays
bounded away from $0$ along rapid oscillations near $\infty$. -/
def chirpBoundedGradObj (x : ℝ) : ℝ := Real.sin (x ^ 2) / Real.sqrt (1 + x ^ 2)

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».chirpBoundedGradObj`. -/
theorem chirpBoundedGradObj_def (x : ℝ) :
    chirpBoundedGradObj x = Real.sin (x ^ 2) / Real.sqrt (1 + x ^ 2) := by rfl

/-- Pointwise evaluation of `Papers.«arxiv-2509.20902».chirpBoundedGradObj`. -/
@[simp, grind =]
theorem chirpBoundedGradObj_apply (x : ℝ) :
    chirpBoundedGradObj x = Real.sin (x ^ 2) / Real.sqrt (1 + x ^ 2) := by rfl

/-- Fréchet derivative functional of `chirpBoundedGradObj` at `x : ℝ`, represented in
`StrongDual ℝ ℝ` via `innerSL ℝ`. -/
def chirpBoundedGradDeriv (x : ℝ) : StrongDual ℝ ℝ :=
  innerSL ℝ ((2 * x * Real.cos (x ^ 2)) / Real.sqrt (1 + x ^ 2) -
    (x * Real.sin (x ^ 2)) / (Real.sqrt (1 + x ^ 2) ^ 3))

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».chirpBoundedGradDeriv`. -/
theorem chirpBoundedGradDeriv_def (x : ℝ) :
    chirpBoundedGradDeriv x = innerSL ℝ ((2 * x * Real.cos (x ^ 2)) / Real.sqrt (1 + x ^ 2) -
      (x * Real.sin (x ^ 2)) / (Real.sqrt (1 + x ^ 2) ^ 3)) := by rfl

/-- Evaluation of `Papers.«arxiv-2509.20902».chirpBoundedGradDeriv` on `v : ℝ`. -/
@[simp, grind =]
theorem chirpBoundedGradDeriv_apply (x v : ℝ) :
    chirpBoundedGradDeriv x v = ((2 * x * Real.cos (x ^ 2)) / Real.sqrt (1 + x ^ 2) -
      (x * Real.sin (x ^ 2)) / (Real.sqrt (1 + x ^ 2) ^ 3)) * v := by
  rw [chirpBoundedGradDeriv_def, innerSL_apply_apply]; simp [mul_comm]

private lemma hasDerivAt_chirpBoundedGradObj (x : ℝ) :
    HasDerivAt chirpBoundedGradObj ((2 * x * Real.cos (x ^ 2)) / Real.sqrt (1 + x ^ 2) -
      (x * Real.sin (x ^ 2)) / (Real.sqrt (1 + x ^ 2) ^ 3)) x := by
  have hpos : 0 < 1 + x ^ 2 := by positivity
  have hs_pos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.2 hpos
  have hpow : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  refine ((hpow.sin).div (HasDerivAt.sqrt (hpow.const_add 1) hpos.ne') hs_pos.ne').congr_deriv
    (by field_simp [hs_pos.ne'])

private lemma hasFDerivAt_chirpBoundedGradObj (x : ℝ) :
    HasFDerivAt chirpBoundedGradObj (chirpBoundedGradDeriv x) x :=
  (hasDerivAt_chirpBoundedGradObj x).hasFDerivAt.congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp; ring)

private lemma norm_chirpBoundedGradDeriv_le (x : ℝ) : ‖chirpBoundedGradDeriv x‖ ≤ 3 := by
  rw [chirpBoundedGradDeriv_def, innerSL_apply_norm, Real.norm_eq_abs]
  set s : ℝ := Real.sqrt (1 + x ^ 2)
  have hs_ge_one : 1 ≤ s := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by nlinarith)
  have hs_pos : 0 < s := zero_lt_one.trans_le hs_ge_one
  have hdiv : |x| / s ≤ 1 := (div_le_one hs_pos).2 (Real.sqrt_sq_eq_abs x ▸
    Real.sqrt_le_sqrt (by linarith))
  have hterm₁ : |(2 * x * Real.cos (x ^ 2)) / s| ≤ 2 := by
    rw [abs_div, abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_of_pos hs_pos,
      show 2 * |x| * |Real.cos (x ^ 2)| / s = 2 * (|x| / s) * |Real.cos (x ^ 2)| by ring]
    nlinarith [Real.abs_cos_le_one (x ^ 2), abs_nonneg (Real.cos (x ^ 2)),
      div_nonneg (abs_nonneg x) hs_pos.le]
  have hterm₂ : |(x * Real.sin (x ^ 2)) / s ^ 3| ≤ 1 := by
    have hs_sq : 1 ≤ s ^ 2 := by nlinarith
    rw [abs_div, abs_mul, abs_pow, abs_of_pos hs_pos, show |x| * |Real.sin (x ^ 2)| / s ^ 3 =
      ((|x| / s) * |Real.sin (x ^ 2)|) / s ^ 2 by field_simp [hs_pos.ne']]
    refine (div_le_one (by positivity)).2 ?_
    nlinarith [Real.abs_sin_le_one (x ^ 2), abs_nonneg (Real.sin (x ^ 2)),
      div_nonneg (abs_nonneg x) hs_pos.le]
  exact (abs_sub _ _).trans (by linarith)

private lemma abs_chirpBoundedGradObj_sub_le (x y : ℝ) :
    |chirpBoundedGradObj x - chirpBoundedGradObj y| ≤ 3 * |x - y| := by
  simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ ↦ (hasFDerivAt_chirpBoundedGradObj z).hasFDerivWithinAt)
    (fun z _ ↦ norm_chirpBoundedGradDeriv_le z) (mem_univ y) (mem_univ x)

private lemma bddAbove_globalCurvatureSet_chirpBoundedGradObj (t : ℝ) :
    BddAbove (globalCurvatureSet chirpBoundedGradObj univ t) := by
  refine ⟨6 * max t 0, fun d hd ↦ ?_⟩
  rcases mem_globalCurvatureSet_iff.1 hd with ⟨x, _, y, _, α, hα, hxy, rfl⟩
  set z : ℝ := α • x + (1 - α) • y
  have hprod : 0 < α * (1 - α) := mul_pos hα.1 (sub_pos.2 hα.2)
  have hxz : |x - z| = (1 - α) * |x - y| := by
    dsimp only [z]; rw [smul_eq_mul, smul_eq_mul,
      show x - (α * x + (1 - α) * y) = (1 - α) * (x - y) by ring, abs_mul,
      abs_of_pos (sub_pos.2 hα.2)]
  have hyz : |y - z| = α * |x - y| := by
    dsimp only [z]; rw [smul_eq_mul, smul_eq_mul,
      show y - (α * x + (1 - α) * y) = -(α * (x - y)) by ring, abs_neg, abs_mul, abs_of_pos hα.1]
  have hnum : |α * chirpBoundedGradObj x + (1 - α) * chirpBoundedGradObj y -
      chirpBoundedGradObj z| ≤ (α * (1 - α)) * (6 * |x - y|) := by
    rw [show α * chirpBoundedGradObj x + (1 - α) * chirpBoundedGradObj y - chirpBoundedGradObj z =
      α * (chirpBoundedGradObj x - chirpBoundedGradObj z) +
        (1 - α) * (chirpBoundedGradObj y - chirpBoundedGradObj z) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hα.1, abs_of_pos (sub_pos.2 hα.2)]
    have h1 := mul_le_mul_of_nonneg_left (abs_chirpBoundedGradObj_sub_le x z) hα.1.le
    have h2 := mul_le_mul_of_nonneg_left (abs_chirpBoundedGradObj_sub_le y z) (sub_pos.2 hα.2).le
    rw [hxz] at h1; rw [hyz] at h2; linarith
  rw [div_le_iff₀ hprod, mul_comm (6 * max t 0)]
  have hxy0 : |x - y| ≤ t := by simpa only [Real.norm_eq_abs] using hxy
  exact hnum.trans (mul_le_mul_of_nonneg_left (by linarith [le_max_left t 0]) hprod.le)

private lemma not_hasGlobalCurvatureDom_chirpBoundedGradObj :
    ¬ HasGlobalCurvatureDom chirpBoundedGradObj univ := by
  intro hdom
  let a : ℕ → ℝ := fun n ↦ 2 * Real.pi * (n : ℝ) + 3 * Real.pi / 2
  let b : ℕ → ℝ := fun n ↦ 2 * Real.pi * (n : ℝ) + 5 * Real.pi / 2
  let x : ℕ → ℝ := fun n ↦ Real.sqrt (a n); let y : ℕ → ℝ := fun n ↦ Real.sqrt (b n)
  let τ : ℕ → ℝ := fun n ↦ y n - x n
  have hpi_gt := Real.pi_gt_three; have hpi_lt := Real.pi_lt_four
  have ha_gt : ∀ n : ℕ, 4 < a n := fun n ↦ by dsimp only [a]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ by linarith [ha_gt n]
  have hab_sub : ∀ n : ℕ, b n - a n = Real.pi := fun n ↦ by dsimp only [a, b]; ring
  have hb_pos : ∀ n : ℕ, 0 < b n := fun n ↦ by linarith [ha_pos n, hab_sub n, hpi_gt]
  have hτ_pos : ∀ n : ℕ, 0 < τ n := fun n ↦
    sub_pos.2 (Real.sqrt_lt_sqrt (ha_pos n).le (by linarith [hab_sub n, hpi_gt]))
  have hτ_prod : ∀ n : ℕ, τ n * (y n + x n) = Real.pi := fun n ↦ by
    dsimp only [τ, x, y]
    nlinarith [Real.sq_sqrt (ha_pos n).le, Real.sq_sqrt (hb_pos n).le, hab_sub n]
  have hτ_ub : ∀ n : ℕ, τ n ≤ 4 / Real.sqrt (1 + a n) := fun n ↦ by
    have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have hsqrt_lt : Real.sqrt (1 + a n) < 2 * x n := by
      dsimp only [x]; rw [← h4, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      exact Real.sqrt_lt_sqrt (by positivity) (by linarith [ha_gt n])
    rw [le_div_iff₀ (by positivity : 0 < Real.sqrt (1 + a n))]; nlinarith [hτ_prod n, hτ_pos n]
  have hlb : ∀ n : ℕ, (1 / 8 : ℝ) ≤
      globalCurvatureBound chirpBoundedGradObj univ (τ n) / τ n := fun n ↦ by
    have hx_sq := Real.sq_sqrt (ha_pos n).le; have hy_sq := Real.sq_sqrt (hb_pos n).le
    have ha_eq : a n = (Real.pi / 2 + Real.pi) + (n : ℝ) * (2 * Real.pi) := by dsimp only [a]; ring
    have hsin_x : Real.sin ((x n) ^ 2) = -1 := by
      rw [hx_sq, ha_eq, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]
    have hcos_x : Real.cos ((x n) ^ 2) = 0 := by
      rw [hx_sq, ha_eq, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
    have hsin_y : Real.sin ((y n) ^ 2) = 1 := by
      rw [hy_sq, show b n = Real.pi / 2 + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) by
        dsimp only [b]; push_cast; ring, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    have hcurv := abs_sub_sub_le_globalCurvatureBound hdom (mem_univ (x n)) (mem_univ (y n))
      (hasFDerivAt_chirpBoundedGradObj (x n)).hasFDerivWithinAt
    rw [Real.norm_eq_abs, abs_of_pos (hτ_pos n)] at hcurv
    set s_a : ℝ := Real.sqrt (1 + a n); set s_b : ℝ := Real.sqrt (1 + b n)
    have hsa_pos : 0 < s_a := Real.sqrt_pos.2 (by linarith [ha_pos n])
    have heval : chirpBoundedGradObj (y n) - chirpBoundedGradObj (x n) -
        chirpBoundedGradDeriv (x n) (τ n) = 1 / s_b + 1 / s_a - (x n * τ n) / s_a ^ 3 := by
      rw [chirpBoundedGradObj_apply, chirpBoundedGradObj_apply, chirpBoundedGradDeriv_apply,
        hsin_x, hcos_x, hsin_y, hx_sq, hy_sq]
      change 1 / s_b - (-1) / s_a - ((2 * x n * 0) / s_a - (x n * (-1)) / s_a ^ 3) * τ n = _; ring
    have hxt_le : x n * τ n ≤ (1 / 3 : ℝ) * (1 + a n) := by
      have h1 := mul_le_mul_of_nonneg_right (by linarith [hτ_pos n] : 2 * x n ≤ y n + x n)
        (hτ_pos n).le
      dsimp only [a]; nlinarith [hτ_prod n, Nat.cast_nonneg (α := ℝ) n]
    have hrem_le : (x n * τ n) / s_a ^ 3 ≤ (1 / 3 : ℝ) / s_a := by
      have hsa_cub : s_a ^ 3 = (1 + a n) * s_a := by
        rw [pow_succ, sq, Real.mul_self_sqrt (by linarith [ha_pos n])]
      rw [hsa_cub, div_le_div_iff₀ (by positivity) hsa_pos]; nlinarith
    have hhalf_le : (1 / 8 : ℝ) * (4 / s_a) ≤ 1 / s_a - (1 / 3 : ℝ) / s_a := by
      rw [show (1 / 8 : ℝ) * (4 / s_a) = (1 / 2 : ℝ) / s_a by ring,
        show 1 / s_a - (1 / 3 : ℝ) / s_a = (2 / 3 : ℝ) / s_a by ring]
      exact div_le_div_of_nonneg_right (by norm_num) hsa_pos.le
    have hlow : (1 / 8 : ℝ) * τ n ≤ 1 / s_b + 1 / s_a - (x n * τ n) / s_a ^ 3 := by
      linarith [mul_le_mul_of_nonneg_left (hτ_ub n) (by norm_num : (0 : ℝ) ≤ 1 / 8),
        (by positivity : 0 ≤ 1 / s_b)]
    rw [le_div_iff₀ (hτ_pos n)]; exact hlow.trans (heval.symm ▸ (le_abs_self _).trans hcurv)
  have ha_top : Tendsto (fun n : ℕ ↦ 1 + a n) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_atTop_add_const_right _ _
      (Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop))
  have hinv : Tendsto (fun n : ℕ ↦ 4 / Real.sqrt (1 + a n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp ha_top))
  have hτ_zero := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
    (fun n ↦ (hτ_pos n).le) hτ_ub
  have hseq_zero := hdom.tendsto_div_zero.comp
    (tendsto_nhdsWithin_iff.2 ⟨hτ_zero, Eventually.of_forall hτ_pos⟩)
  linarith [ge_of_tendsto' hseq_zero hlb]

/-- Concrete counterexample showing that uniform gradient norm boundedness on a convex domain
(or equivalently the $\nu = 0$ Hölder gradient bound $\|Df(x) - Df(y)\|_* \le L \|x - y\|^0$) does
not imply `HasGlobalCurvatureDom`: on $D = \mathbb{R}$, `chirpBoundedGradObj` is everywhere Fréchet
differentiable with $\|Df(x)\|_* \le 3$, $6$-bounded gradient differences, and bounded curvature
sets for all $t \in \Gamma(D)$, yet `¬ HasGlobalCurvatureDom chirpBoundedGradObj D`. -/
theorem bounded_grad_not_hasGlobalCurvatureDom_counterexample :
    let D : Set ℝ := Set.univ
    (Convex ℝ D ∧ D.Nonempty) ∧
      (∀ x ∈ D, HasFDerivWithinAt chirpBoundedGradObj (chirpBoundedGradDeriv x) D x) ∧
      ((∀ x ∈ D, ‖chirpBoundedGradDeriv x‖ ≤ 3) ∧ (∀ x ∈ D, ∀ y ∈ D,
        ‖chirpBoundedGradDeriv x - chirpBoundedGradDeriv y‖ ≤ 6 * ‖x - y‖ ^ (0 : ℝ))) ∧
      (∀ t ∈ curvatureDomain D, BddAbove (globalCurvatureSet chirpBoundedGradObj D t)) ∧
      ¬ HasGlobalCurvatureDom chirpBoundedGradObj D :=
  ⟨⟨convex_univ, univ_nonempty⟩, fun x _ ↦ (hasFDerivAt_chirpBoundedGradObj x).hasFDerivWithinAt,
    ⟨fun x _ ↦ norm_chirpBoundedGradDeriv_le x, fun x _ y _ ↦ by
      rw [Real.rpow_zero, mul_one]
      exact (norm_sub_le _ _).trans
        (by linarith [norm_chirpBoundedGradDeriv_le x, norm_chirpBoundedGradDeriv_le y])⟩,
    fun t _ ↦ bddAbove_globalCurvatureSet_chirpBoundedGradObj t,
    not_hasGlobalCurvatureDom_chirpBoundedGradObj⟩

end Papers.arxiv_2509_20902
end

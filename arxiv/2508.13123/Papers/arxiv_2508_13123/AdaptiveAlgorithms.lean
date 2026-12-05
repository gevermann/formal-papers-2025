module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Beilina, I. Gainova, G. Bocharov, "A
   time-adaptive optimization approach for reconstructing immune response in a mathematical
   model of acute HIV infection using clinical data", arXiv:2508.13123 (v1),
   https://arxiv.org/abs/2508.13123v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.AdaptiveMarking
public import Papers.arxiv_2508_13123.AdjointOptimality
public import Papers.arxiv_2508_13123.ClinicalCTL

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Sort

/-!
# Conjugate Gradient and Time-Adaptive Conjugate Gradient Optimization Algorithms

This module formalizes in Lean under standard Lean axioms the discrete control residual, the
Conjugate Gradient Algorithm (CGA, Algorithm 1), the Adaptive Conjugate Gradient Algorithm (ACGA,
Algorithm 2), its bridge to global threshold and Dörfler bulk marking, and local midpoint time-mesh
refinement for reconstructing the immune-response profile $E(t)$ in acute HIV-1 infection.

## Main declarations

* `Papers.arxiv_2508_13123.discreteControlResidual`,
  `Papers.arxiv_2508_13123.printedLambda3Gradient`,
  `Papers.arxiv_2508_13123.printed_lambda3_gradient_discrepancy_table1`
* `Papers.arxiv_2508_13123.cgaBeta`, `Papers.arxiv_2508_13123.cgaStepSize`,
  `Papers.arxiv_2508_13123.cgaDirection`, `Papers.arxiv_2508_13123.cgaControlUpdate`,
  `Papers.arxiv_2508_13123.cga_initial_step_strict_descent`,
  `Papers.arxiv_2508_13123.bakushinskiiKokurinGamma`,
  `Papers.arxiv_2508_13123.CGAStoppingCriterion`,
  `Papers.arxiv_2508_13123.ACGAStoppingCriterion`
* `Papers.arxiv_2508_13123.TimePartition.cellResidualMag`,
  `Papers.arxiv_2508_13123.TimePartition.acgaWeightedMarkedCells`,
  `Papers.arxiv_2508_13123.TimePartition.acgaMarkedCells`,
  `Papers.arxiv_2508_13123.TimePartition.acgaWeightedMarkedCells_eq_acgaMarkedCells`,
  `Papers.arxiv_2508_13123.TimePartition.isDorflerMarked_acgaMarkedCells`
* `Papers.arxiv_2508_13123.TimePartition.cellMidpoint`,
  `Papers.arxiv_2508_13123.TimePartition.refineCells`,
  `Papers.arxiv_2508_13123.TimePartition.refineCells_maxStep_le`,
  `Papers.arxiv_2508_13123.TimePartition.refineCells_univ_maxStep`,
  `Papers.arxiv_2508_13123.TimePartition.piecewiseConstSpace_mono_refineCells`,
  `Papers.arxiv_2508_13123.TimePartition.isConformingRefinementStep_refineCells`

## Source correspondence

* `HIV_2025_v14.tex`, Section 6 (`\label{theorem2_1}`, lines 1286--1289, 1499--1502) and Section
  7 (`\label{gradient2}`, line 1635):
  `discreteControlResidual`, `printedLambda3Gradient`,
  `printed_lambda3_gradient_discrepancy_table1`.
* `HIV_2025_v14.tex`, Section 7, Algorithms 1--2 (`\label{alg:cga}`, lines 1556--1737) and
  Section 8 (line 1771, Table 4):
  `cgaBeta`, `cgaStepSize`, `cgaDirection`, `cgaControlUpdate`, `bakushinskiiKokurinGamma`,
  `CGAStoppingCriterion`, `TimePartition.acgaMarkedCells`, `clinicalAcgaBeta`,
  `TimePartition.refineCells`, `ACGAStoppingCriterion`.

## Formalization Notes

* In `arXiv:2508.13123` (v1), Section 7, line 1635, the discrete nodal
  gradient is printed with ${\lambda_3}_\tau^m(t_i){u_2}_\tau^m(t_i)$ (`lam 2`), whereas
  `\label{Frder2}`, and `\label{resid}` derive
  ${\lambda_2}_\tau{u_2}_\tau$ (`lam 1`). Here `printed_lambda3_gradient_discrepancy_table1`
  exhibits a standing-assumption clinical trajectory pair with $\lambda_2(t) \ne \lambda_3(t)$ and
  $u_2(t) > 0$, so `\label{gradient2}` disagrees with `discreteControlResidual`.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology intervalIntegral

namespace Papers.arxiv_2508_13123

/-! ### 1. Discrete Control Residual $R(E_\tau)$ vs. Printed $\lambda_3$ Gradient $G^m$ -/

/-- Discrete control gradient residual
$R(E_\tau)(t) = \gamma(E_\tau(t) - E_0(t)) + d(t)\lambda_{2,\tau}(t)u_{2,\tau}(t)$ from
`\label{theorem2_1}` and `\label{resid}` ($u_2$, $\lambda_2$ have 0-based index `1`). -/
def discreteControlResidual (d E₀ : ℝ → ℝ) (γ : ℝ) (lam_τ u_τ : ℝ → StateVec)
    (E_τ : ℝ → ℝ) (t : ℝ) : ℝ := γ * (E_τ t - E₀ t) + d t * lam_τ t 1 * u_τ t 1
theorem discreteControlResidual_def (d E₀ : ℝ → ℝ) (γ : ℝ) (lam_τ u_τ : ℝ → StateVec)
    (E_τ : ℝ → ℝ) : discreteControlResidual d E₀ γ lam_τ u_τ E_τ =
      fun t ↦ γ * (E_τ t - E₀ t) + d t * lam_τ t 1 * u_τ t 1 := by rfl
@[simp, grind =] theorem discreteControlResidual_apply (d E₀ : ℝ → ℝ) (γ : ℝ)
    (lam_τ u_τ : ℝ → StateVec) (E_τ : ℝ → ℝ) (t : ℝ) :
    discreteControlResidual d E₀ γ lam_τ u_τ E_τ t =
      γ * (E_τ t - E₀ t) + d t * lam_τ t 1 * u_τ t 1 := by rfl
/-- Broken-$P^0$ closure of `discreteControlResidual` on `Q : TimePartition T`. -/
theorem discreteControlResidual_mem_piecewiseConstSpace {T : ℝ} (Q : TimePartition T)
    {d E₀ E_τ : ℝ → ℝ} (γ : ℝ) {lam_τ u_τ : ℝ → StateVec} (hd : d ∈ Q.piecewiseConstSpace)
    (hE₀ : E₀ ∈ Q.piecewiseConstSpace) (hE_τ : E_τ ∈ Q.piecewiseConstSpace)
    (hlam : Q.IsPiecewiseConstOn (fun t ↦ lam_τ t 1))
    (hu : Q.IsPiecewiseConstOn (fun t ↦ u_τ t 1)) :
    discreteControlResidual d E₀ γ lam_τ u_τ E_τ ∈ Q.piecewiseConstSpace := by
  rw [TimePartition.mem_piecewiseConstSpace_iff] at hd hE₀ hE_τ ⊢
  rw [discreteControlResidual_def]; exact ((hE_τ.sub hE₀).smul γ).add ((hd.mul hlam).mul hu)
/-- Broken-$P^0$ membership of `discreteControlResidual` on `Q.stateFEMSet u₀` and
`Q.adjointFEMSpace`. -/
theorem discreteControlResidual_mem_piecewiseConstSpace_of_fem {T : ℝ} (Q : TimePartition T)
    {d E₀ E_τ : ℝ → ℝ} (γ : ℝ) {u₀ : Fin 3 → ℝ} {lam_τ u_τ : ℝ → StateVec}
    (hd : d ∈ Q.piecewiseConstSpace) (hE₀ : E₀ ∈ Q.piecewiseConstSpace)
    (hu_τ : (fun t i ↦ u_τ t i) ∈ Q.stateFEMSet u₀)
    (hlam_τ : (fun t i ↦ lam_τ t i) ∈ Q.adjointFEMSpace) (hE_τ : E_τ ∈ Q.piecewiseConstSpace) :
    discreteControlResidual d E₀ γ lam_τ u_τ E_τ ∈ Q.piecewiseConstSpace := by
  rw [TimePartition.mem_stateFEMSet_iff] at hu_τ
  rw [TimePartition.mem_adjointFEMSpace_iff] at hlam_τ
  exact discreteControlResidual_mem_piecewiseConstSpace Q γ hd hE₀ hE_τ (hlam_τ.1 1) (hu_τ.1 1)

/-- Printed nodal gradient
$G^m(t) = \gamma(E_\tau(t) - E_0(t)) + d(t)\lambda_{3,\tau}(t)u_{2,\tau}(t)$ from
`\label{gradient2}` (using `lam_τ t 2`). -/
def printedLambda3Gradient (d E₀ : ℝ → ℝ) (γ : ℝ) (lam_τ u_τ : ℝ → StateVec)
    (E_τ : ℝ → ℝ) (t : ℝ) : ℝ := γ * (E_τ t - E₀ t) + d t * lam_τ t 2 * u_τ t 1
theorem printedLambda3Gradient_def (d E₀ : ℝ → ℝ) (γ : ℝ) (lam_τ u_τ : ℝ → StateVec)
    (E_τ : ℝ → ℝ) : printedLambda3Gradient d E₀ γ lam_τ u_τ E_τ =
      fun t ↦ γ * (E_τ t - E₀ t) + d t * lam_τ t 2 * u_τ t 1 := by rfl
@[simp, grind =] theorem printedLambda3Gradient_apply (d E₀ : ℝ → ℝ) (γ : ℝ)
    (lam_τ u_τ : ℝ → StateVec) (E_τ : ℝ → ℝ) (t : ℝ) :
    printedLambda3Gradient d E₀ γ lam_τ u_τ E_τ t =
      γ * (E_τ t - E₀ t) + d t * lam_τ t 2 * u_τ t 1 := by rfl
/-- Broken-$P^0$ closure of `printedLambda3Gradient` on `Q : TimePartition T`. -/
theorem printedLambda3Gradient_mem_piecewiseConstSpace {T : ℝ} (Q : TimePartition T)
    {d E₀ E_τ : ℝ → ℝ} (γ : ℝ) {lam_τ u_τ : ℝ → StateVec} (hd : d ∈ Q.piecewiseConstSpace)
    (hE₀ : E₀ ∈ Q.piecewiseConstSpace) (hE_τ : E_τ ∈ Q.piecewiseConstSpace)
    (hlam : Q.IsPiecewiseConstOn (fun t ↦ lam_τ t 2))
    (hu : Q.IsPiecewiseConstOn (fun t ↦ u_τ t 1)) :
    printedLambda3Gradient d E₀ γ lam_τ u_τ E_τ ∈ Q.piecewiseConstSpace := by
  rw [TimePartition.mem_piecewiseConstSpace_iff] at hd hE₀ hE_τ ⊢
  rw [printedLambda3Gradient_def]; exact ((hE_τ.sub hE₀).smul γ).add ((hd.mul hlam).mul hu)

/-- Exact pointwise discrepancy between `discreteControlResidual` and `printedLambda3Gradient`. -/
theorem discreteControlResidual_sub_printedLambda3Gradient (d E₀ : ℝ → ℝ) (γ : ℝ)
    (lam_τ u_τ : ℝ → StateVec) (E_τ : ℝ → ℝ) (t : ℝ) :
    discreteControlResidual d E₀ γ lam_τ u_τ E_τ t -
        printedLambda3Gradient d E₀ γ lam_τ u_τ E_τ t =
      d t * (lam_τ t 1 - lam_τ t 2) * u_τ t 1 := by
  simp only [discreteControlResidual_apply, printedLambda3Gradient_apply]; ring
/-- Agreement criterion when $d(t) \ne 0$ and $u_{2,\tau}(t) \ne 0$. -/
theorem discreteControlResidual_eq_printedLambda3Gradient_iff {d : ℝ → ℝ} (E₀ : ℝ → ℝ) (γ : ℝ)
    {lam_τ u_τ : ℝ → StateVec} (E_τ : ℝ → ℝ) {t : ℝ} (hd : d t ≠ 0) (hu : u_τ t 1 ≠ 0) :
    discreteControlResidual d E₀ γ lam_τ u_τ E_τ t =
        printedLambda3Gradient d E₀ γ lam_τ u_τ E_τ t ↔ lam_τ t 1 = lam_τ t 2 := by
  rw [← sub_eq_zero, discreteControlResidual_sub_printedLambda3Gradient, mul_eq_zero, mul_eq_zero,
    or_iff_left hu, or_iff_right hd, sub_eq_zero]

private lemma eq_zero_of_hasDerivWithinAt_Icc_right_of_eq_zero_on_Ioo {T D : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hfT : f T = 0) (hf_deriv : HasDerivWithinAt f D (Set.Icc 0 T) T)
    (hzero : ∀ t ∈ Set.Ioo 0 T, f t = 0) : D = 0 := by
  have hev : f =ᶠ[nhdsWithin T (Set.Icc 0 T)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hT), self_mem_nhdsWithin] with r hr_pos hr_Icc
    exact (eq_or_lt_of_le hr_Icc.2).elim (fun h ↦ h ▸ hfT) fun hlt ↦ hzero r ⟨hr_pos, hlt⟩
  have h0 := (hasDerivWithinAt_const T (Set.Icc 0 T) (0 : ℝ)).congr_of_eventuallyEq hev hfT
  simpa using congrArg (fun L ↦ L 1) ((uniqueDiffOn_Icc hT T ⟨hT.le, le_rfl⟩).eq hf_deriv h0)

/-- Standing-assumption clinical discrepancy witness for `table1Rates`, `table1DeathRate`, and
`paperInitState` on any positive horizon $T > 0$: there exist $E \in M_E$, admissible observations
$g_1, g_2$, strict smoothing weight $z$, and $t \in (0, T)$ along $(u, \lambda)$ with $u_2(t) > 0$,
$\lambda_2(t) \ne \lambda_3(t)$, and `discreteControlResidual` $\ne$ `printedLambda3Gradient`. -/
theorem printed_lambda3_gradient_discrepancy_table1 {T : ℝ} (hT : 0 < T) :
    ∃ (E g₁ g₂ z : ℝ → ℝ) (t : ℝ),
      E ∈ admissibleControlSet T ∧ IsAdmissibleObservation T g₁ ∧
      IsAdmissibleObservation T g₂ ∧ IsStrictSmoothingWeight T z ∧ t ∈ Set.Ioo 0 T ∧
      let d := fun _ : ℝ ↦ table1DeathRate
      let u := forwardTrajectory table1Rates d E paperInitState T
      let lam := adjointTrajectory table1Rates d E g₁ g₂ z z u T
      0 < u t 1 ∧ lam t 1 ≠ lam t 2 ∧ ∀ (E₀ : ℝ → ℝ) (γ : ℝ),
        discreteControlResidual d E₀ γ lam u E t ≠ printedLambda3Gradient d E₀ γ lam u E t := by
  let d : ℝ → ℝ := fun _ ↦ table1DeathRate; let E : ℝ → ℝ := fun _ ↦ 1
  have hd : IsAdmissibleDeathRate T d := isAdmissibleDeathRate_const T table1DeathRate_pos
  have hE : E ∈ admissibleControlSet T := const_mem_admissibleControlSet T ⟨le_rfl, by norm_num⟩
  have hE_nn : ∀ s ∈ Set.Icc 0 T, 0 ≤ E s := fun _ _ ↦ zero_le_one
  let u := forwardTrajectory table1Rates d E paperInitState T
  have hu01 : ∀ s ∈ Set.Icc 0 T, 0 < u s 0 + u s 1 := fun _ hs ↦
    forwardTrajectory_tcell_sum_pos table1Rates hT.le hd hE.1 hE_nn
      isAdmissibleInitState_paperInitState hs
  have hu2 : ∀ s ∈ Set.Icc 0 T, 0 < u s 2 := fun _ hs ↦
    forwardTrajectory_two_pos table1Rates hT.le hd hE.1 hE_nn
      isAdmissibleInitState_paperInitState hs
  have hT_mem : T ∈ Set.Icc 0 T := ⟨hT.le, le_rfl⟩
  let g₁ : ℝ → ℝ := fun _ ↦ u T 0 + u T 1; let g₂ : ℝ → ℝ := fun _ ↦ 10 * u T 2
  let z : ℝ → ℝ := fun _ ↦ 1 / 2
  have hg₁ : IsAdmissibleObservation T g₁ := isAdmissibleObservation_const T (hu01 T hT_mem)
  have hg₂ : IsAdmissibleObservation T g₂ :=
    isAdmissibleObservation_const T (mul_pos (by norm_num) (hu2 T hT_mem))
  have hz : IsStrictSmoothingWeight T z :=
    isStrictSmoothingWeight_const T ⟨by norm_num, by norm_num⟩
  have hzw := (isSmoothingWeight_iff T z).mp hz.isSmoothingWeight
  let lam := adjointTrajectory table1Rates d E g₁ g₂ z z u T
  have hlam : IsAdjointSolution table1Rates d E g₁ g₂ z z u T lam :=
    isAdjointSolution_adjointTrajectory table1Rates hT.le hd.1 hE.1 hg₁ hg₂ hzw.1 hzw.1
      (continuousOn_forwardTrajectory table1Rates d E paperInitState T) hu01 hu2
  have hlamT : lam T = 0 := ((isAdjointSolution_iff table1Rates d E g₁ g₂ z z u T lam).mp hlam).1
  have hex : ∃ t ∈ Set.Ioo 0 T, lam t 1 ≠ lam t 2 := by
    by_contra! hall
    have hD0 := eq_zero_of_hasDerivWithinAt_Icc_right_of_eq_zero_on_Ioo hT (by simp [hlamT])
      ((hlam.hasDerivWithinAt_coord 1 hT_mem).sub (hlam.hasDerivWithinAt_coord 2 hT_mem))
      fun r hr ↦ sub_eq_zero.mpr (hall r hr)
    simp only [hlamT, PiLp.zero_apply, hivAdjointVectorField_one, hivAdjointVectorField_two,
      neg_zero, zero_mul, mul_zero, add_zero, zero_add, sub_zero] at hD0
    have hlt : log10 (u T 2) < log10 (g₂ T) := strictMonoOn_log10 (hu2 T hT_mem)
      (mul_pos (by norm_num) (hu2 T hT_mem)) (by dsimp only [g₂]; linarith [hu2 T hT_mem])
    have hfac : 0 < 1 / (u T 2 * Real.log 10) :=
      one_div_pos.mpr (mul_pos (hu2 T hT_mem) (Real.log_pos (by norm_num)))
    have hrhs : 1 / (u T 2 * Real.log 10) * (log10 (u T 2) - log10 (g₂ T)) * z T < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hfac (sub_neg.mpr hlt)) (by dsimp [z]; norm_num)
    dsimp only [g₁] at hD0; rw [sub_self, mul_zero, zero_mul, zero_sub, neg_eq_zero] at hD0
    exact hrhs.ne hD0
  obtain ⟨t, ht, hne⟩ := hex
  have hu1_pos : 0 < u t 1 := forwardTrajectory_one_pos table1Rates hd hE.1 hE_nn
    isAdmissibleInitState_paperInitState ⟨ht.1, ht.2.le⟩
  have hd_pos : 0 < d t := hd.2 t (Set.Ioo_subset_Icc_self ht)
  exact ⟨E, g₁, g₂, z, t, hE, hg₁, hg₂, hz, ht, hu1_pos, hne, fun E₀ γ heq ↦ hne
    ((discreteControlResidual_eq_printedLambda3Gradient_iff E₀ γ E hd_pos.ne' hu1_pos.ne').mp heq)⟩

/-! ### 2. Conjugate Gradient Algorithm (CGA, Algorithm 1) and Iterative Regularization -/

/-- $L^2(0, T)$ norm $\|v\|_{L^2(0, T)} = \sqrt{\int_0^T v(t)^2\,dt}$ on $[0, T]$. -/
def intervalL2Norm (T : ℝ) (v : ℝ → ℝ) : ℝ := Real.sqrt (∫ t in (0 : ℝ)..T, v t ^ 2)
theorem intervalL2Norm_def (T : ℝ) (v : ℝ → ℝ) :
    intervalL2Norm T v = Real.sqrt (∫ t in (0 : ℝ)..T, v t ^ 2) := by rfl
theorem intervalL2Norm_nonneg (T : ℝ) (v : ℝ → ℝ) : 0 ≤ intervalL2Norm T v := Real.sqrt_nonneg _
@[simp] theorem intervalL2Norm_zero (T : ℝ) : intervalL2Norm T 0 = 0 := by simp [intervalL2Norm_def]

/-- Fletcher--Reeves conjugate-gradient parameter
$\beta^m = \|G^m\|_{L^2(0, T)}^2 / \|G^{m-1}\|_{L^2(0, T)}^2$. -/
def cgaBeta (T : ℝ) (G_curr G_prev : ℝ → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T, G_curr t ^ 2) / (∫ t in (0 : ℝ)..T, G_prev t ^ 2)
theorem cgaBeta_def (T : ℝ) (G_curr G_prev : ℝ → ℝ) : cgaBeta T G_curr G_prev =
    (∫ t in (0 : ℝ)..T, G_curr t ^ 2) / (∫ t in (0 : ℝ)..T, G_prev t ^ 2) := by rfl
/-- Nonnegativity of `cgaBeta` for $0 \le T$. -/
theorem cgaBeta_nonneg {T : ℝ} (hT : 0 ≤ T) (G_curr G_prev : ℝ → ℝ) :
    0 ≤ cgaBeta T G_curr G_prev :=
  div_nonneg (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)
    (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)
/-- Exact cellwise quadrature formula for `cgaBeta` on broken-$P^0$ gradients over `Q`. -/
theorem cgaBeta_of_isPiecewiseConstOn {T : ℝ} (Q : TimePartition T) {G_curr G_prev : ℝ → ℝ}
    (hcurr : Q.IsPiecewiseConstOn G_curr) (hprev : Q.IsPiecewiseConstOn G_prev) :
    cgaBeta T G_curr G_prev = (∑ k : Fin Q.N, Q.step k * Q.cellValue G_curr k ^ 2) /
      (∑ k : Fin Q.N, Q.step k * Q.cellValue G_prev k ^ 2) := by
  rw [cgaBeta_def, Q.integral_sq_of_isPiecewiseConstOn hcurr,
    Q.integral_sq_of_isPiecewiseConstOn hprev]

/-- Conjugate-gradient step size $r^m = -\langle G^m, d^m \rangle_{L^2(0, T)} /
(\gamma_m \|d^m\|_{L^2(0, T)}^2)$ in Algorithm 1. -/
def cgaStepSize (T γ_m : ℝ) (G_m d_m : ℝ → ℝ) : ℝ :=
  -(∫ t in (0 : ℝ)..T, G_m t * d_m t) / (γ_m * ∫ t in (0 : ℝ)..T, d_m t ^ 2)
theorem cgaStepSize_def (T γ_m : ℝ) (G_m d_m : ℝ → ℝ) : cgaStepSize T γ_m G_m d_m =
    -(∫ t in (0 : ℝ)..T, G_m t * d_m t) / (γ_m * ∫ t in (0 : ℝ)..T, d_m t ^ 2) := by rfl
/-- Exact cellwise quadrature formula for `cgaStepSize` on broken-$P^0$ functions over `Q`. -/
theorem cgaStepSize_of_isPiecewiseConstOn {T : ℝ} (Q : TimePartition T) (γ_m : ℝ)
    {G_m d_m : ℝ → ℝ} (hG : Q.IsPiecewiseConstOn G_m) (hd : Q.IsPiecewiseConstOn d_m) :
    cgaStepSize T γ_m G_m d_m =
      -(∑ k : Fin Q.N, Q.step k * (Q.cellValue G_m k * Q.cellValue d_m k)) /
        (γ_m * ∑ k : Fin Q.N, Q.step k * Q.cellValue d_m k ^ 2) := by
  rw [cgaStepSize_def, Q.integral_mul_of_isPiecewiseConstOn hG hd,
    Q.integral_sq_of_isPiecewiseConstOn hd]

/-- Conjugate-gradient search-direction update in Algorithm 1:
$d^0 = -G^0$ at $m = 0$, and $d^m = -G^m + \beta^m d^{m-1}$ for $m \ge 1$. -/
def cgaDirection (T : ℝ) (m : ℕ) (G_curr G_prev d_prev : ℝ → ℝ) (t : ℝ) : ℝ :=
  if m = 0 then -G_curr t else -G_curr t + cgaBeta T G_curr G_prev * d_prev t
theorem cgaDirection_def (T : ℝ) (m : ℕ) (G_curr G_prev d_prev : ℝ → ℝ) :
    cgaDirection T m G_curr G_prev d_prev =
      fun t ↦ if m = 0 then -G_curr t else -G_curr t + cgaBeta T G_curr G_prev * d_prev t := by rfl
@[simp, grind =] theorem cgaDirection_apply (T : ℝ) (m : ℕ) (G_curr G_prev d_prev : ℝ → ℝ)
    (t : ℝ) : cgaDirection T m G_curr G_prev d_prev t =
      if m = 0 then -G_curr t else -G_curr t + cgaBeta T G_curr G_prev * d_prev t := by rfl
@[simp] theorem cgaDirection_zero (T : ℝ) (G_curr G_prev d_prev : ℝ → ℝ) :
    cgaDirection T 0 G_curr G_prev d_prev = -G_curr := by ext t; simp
theorem cgaDirection_succ (T : ℝ) (m : ℕ) (G_curr G_prev d_prev : ℝ → ℝ) (t : ℝ) :
    cgaDirection T (m + 1) G_curr G_prev d_prev t =
      -G_curr t + cgaBeta T G_curr G_prev * d_prev t := by simp
/-- Broken-$P^0$ subspace invariance of `cgaDirection` on `Q : TimePartition T`. -/
theorem cgaDirection_mem_piecewiseConstSpace {T : ℝ} (Q : TimePartition T) (m : ℕ)
    {G_curr G_prev d_prev : ℝ → ℝ} (hG : G_curr ∈ Q.piecewiseConstSpace)
    (hd : d_prev ∈ Q.piecewiseConstSpace) :
    cgaDirection T m G_curr G_prev d_prev ∈ Q.piecewiseConstSpace := by
  rw [TimePartition.mem_piecewiseConstSpace_iff] at hG hd ⊢
  rcases eq_or_ne m 0 with rfl | hm
  · rw [cgaDirection_zero]; exact hG.neg
  · have heq : cgaDirection T m G_curr G_prev d_prev =
        -G_curr + cgaBeta T G_curr G_prev • d_prev := by ext t; simp [hm]
    rw [heq]; exact hG.neg.add (hd.smul _)

/-- Conjugate-gradient control update $E_\tau^{m+1}(t) = E_\tau^m(t) + r^m d^m(t)$. -/
def cgaControlUpdate (r_m : ℝ) (E_m d_m : ℝ → ℝ) (t : ℝ) : ℝ := E_m t + r_m * d_m t
theorem cgaControlUpdate_def (r_m : ℝ) (E_m d_m : ℝ → ℝ) :
    cgaControlUpdate r_m E_m d_m = fun t ↦ E_m t + r_m * d_m t := by rfl
@[simp, grind =] theorem cgaControlUpdate_apply (r_m : ℝ) (E_m d_m : ℝ → ℝ) (t : ℝ) :
    cgaControlUpdate r_m E_m d_m t = E_m t + r_m * d_m t := by rfl
/-- Broken-$P^0$ subspace invariance of `cgaControlUpdate` on `Q : TimePartition T`. -/
theorem cgaControlUpdate_mem_piecewiseConstSpace {T : ℝ} (Q : TimePartition T) (r_m : ℝ)
    {E_m d_m : ℝ → ℝ} (hE : E_m ∈ Q.piecewiseConstSpace) (hd : d_m ∈ Q.piecewiseConstSpace) :
    cgaControlUpdate r_m E_m d_m ∈ Q.piecewiseConstSpace := by
  have heq : cgaControlUpdate r_m E_m d_m = E_m + r_m • d_m := by ext t; simp
  rw [heq]; exact Q.piecewiseConstSpace.add_mem hE (Q.piecewiseConstSpace.smul_mem r_m hd)

/-- Strict $L^2$ descent of the initial CGA step ($m = 0$, $d_0 = -G_0$): when $\gamma_0 > 0$ and
$\int_0^T G_0(t)^2\,dt > 0$, we obtain $r_0 = 1/\gamma_0 > 0$, $E_1 = E_0 - (1/\gamma_0) G_0$, and
$\int_0^T G_0(t)(E_1(t) - E_0(t))\,dt = -(1/\gamma_0)\int_0^T G_0(t)^2\,dt < 0$. -/
theorem cga_initial_step_strict_descent {T γ₀ : ℝ} {E₀ G₀ : ℝ → ℝ}
    (hγ₀ : 0 < γ₀) (hG₀ : 0 < ∫ t in (0 : ℝ)..T, G₀ t ^ 2) :
    let d₀ := -G₀; let r₀ := cgaStepSize T γ₀ G₀ d₀; let E₁ := cgaControlUpdate r₀ E₀ d₀
    r₀ = 1 / γ₀ ∧ 0 < r₀ ∧ E₁ = E₀ - (1 / γ₀) • G₀ ∧
      (∫ t in (0 : ℝ)..T, G₀ t * (E₁ t - E₀ t)) = -(1 / γ₀) * (∫ t in (0 : ℝ)..T, G₀ t ^ 2) ∧
      (∫ t in (0 : ℝ)..T, G₀ t * (E₁ t - E₀ t)) < 0 := by
  intro d₀ r₀ E₁
  have hr₀ : r₀ = 1 / γ₀ := by
    simp only [r₀, d₀, cgaStepSize_def, Pi.neg_apply, mul_neg, neg_sq,
      intervalIntegral.integral_neg, neg_neg, ← sq]
    rw [mul_comm γ₀, ← div_div, div_self hG₀.ne']
  have hE₁ : E₁ = E₀ - (1 / γ₀) • G₀ := by
    ext t; change E₀ t + r₀ * (-G₀ t) = E₀ t - (1 / γ₀) * G₀ t; rw [hr₀]; ring
  have hint : (∫ t in (0 : ℝ)..T, G₀ t * (E₁ t - E₀ t)) =
      -(1 / γ₀) * (∫ t in (0 : ℝ)..T, G₀ t ^ 2) := by
    have hpt : (fun t ↦ G₀ t * (E₁ t - E₀ t)) = fun t ↦ (-(1 / γ₀)) * G₀ t ^ 2 := by
      ext t; rw [hE₁]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hpt, intervalIntegral.integral_const_mul]
  exact ⟨hr₀, hr₀ ▸ one_div_pos.mpr hγ₀, hE₁, hint,
    hint ▸ mul_neg_of_neg_of_pos (neg_neg_of_pos (one_div_pos.mpr hγ₀)) hG₀⟩

/-- Bakushinskii--Kokurin iterative regularization schedule $\gamma_m = \gamma_0 / (m + 1)^p$. -/
def bakushinskiiKokurinGamma (γ₀ p : ℝ) (m : ℕ) : ℝ := γ₀ / ((m : ℝ) + 1) ^ p
theorem bakushinskiiKokurinGamma_def (γ₀ p : ℝ) (m : ℕ) :
    bakushinskiiKokurinGamma γ₀ p m = γ₀ / ((m : ℝ) + 1) ^ p := by rfl
@[simp] theorem bakushinskiiKokurinGamma_zero (γ₀ p : ℝ) :
    bakushinskiiKokurinGamma γ₀ p 0 = γ₀ := by
  rw [bakushinskiiKokurinGamma_def, Nat.cast_zero, zero_add, Real.one_rpow, div_one]
/-- Strict positivity $\gamma_m > 0$ of `bakushinskiiKokurinGamma` whenever $\gamma_0 > 0$. -/
theorem bakushinskiiKokurinGamma_pos {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (p : ℝ) (m : ℕ) :
    0 < bakushinskiiKokurinGamma γ₀ p m := by
  rw [bakushinskiiKokurinGamma_def]; exact div_pos hγ₀ (Real.rpow_pos_of_pos (by positivity) p)
/-- Strict antitonicity (`StrictAnti`) of $\gamma_m = \gamma_0 / (m + 1)^p$ for $\gamma_0, p >
0$. -/
theorem strictAnti_bakushinskiiKokurinGamma {γ₀ p : ℝ} (hγ₀ : 0 < γ₀) (hp : 0 < p) :
    StrictAnti (bakushinskiiKokurinGamma γ₀ p) := fun m n hmn ↦ by
  rw [bakushinskiiKokurinGamma_def, bakushinskiiKokurinGamma_def]
  have hm_pos : 0 < (m : ℝ) + 1 := by positivity
  have hlt : (m : ℝ) + 1 < (n : ℝ) + 1 := by exact_mod_cast Nat.add_lt_add_right hmn 1
  exact div_lt_div_of_pos_left hγ₀ (Real.rpow_pos_of_pos hm_pos p)
    (Real.rpow_lt_rpow hm_pos.le hlt hp)
/-- Vanishing limit $\lim_{m \to \infty} \gamma_m = 0$ whenever $p > 0$. -/
theorem tendsto_bakushinskiiKokurinGamma_zero (γ₀ : ℝ) {p : ℝ} (hp : 0 < p) :
    Tendsto (bakushinskiiKokurinGamma γ₀ p) atTop (nhds 0) := by
  have heq : bakushinskiiKokurinGamma γ₀ p = fun m : ℕ ↦ γ₀ * ((m : ℝ) + 1) ^ (-p) := by
    ext m; rw [bakushinskiiKokurinGamma_def, Real.rpow_neg (by positivity), div_eq_mul_inv]
  rw [heq, ← mul_zero γ₀]
  exact ((tendsto_rpow_neg_atTop hp).comp
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)).const_mul γ₀

/-- Three-branch CGA stopping criterion in Step 6 of Algorithm 1: $\|G^m\|_{L^2} \le \theta$,
gradient blow-up $M_{\mathrm{grow}}\|G^{m-1}\|_{L^2} \le \|G^m\|_{L^2}$, or relative control
stabilization $\|E^m - E^{m-1}\|_{L^2} \le \varepsilon_{\mathrm{stab}}\|E^m\|_{L^2}$. -/
def CGAStoppingCriterion (T θ M_grow ε_stab : ℝ) (G_curr G_prev E_curr E_prev : ℝ → ℝ) : Prop :=
  intervalL2Norm T G_curr ≤ θ ∨ M_grow * intervalL2Norm T G_prev ≤ intervalL2Norm T G_curr ∨
    intervalL2Norm T (E_curr - E_prev) ≤ ε_stab * intervalL2Norm T E_curr
theorem cgaStoppingCriterion_def (T θ M_grow ε_stab : ℝ) (G_curr G_prev E_curr E_prev : ℝ → ℝ) :
    CGAStoppingCriterion T θ M_grow ε_stab G_curr G_prev E_curr E_prev =
      (intervalL2Norm T G_curr ≤ θ ∨ M_grow * intervalL2Norm T G_prev ≤ intervalL2Norm T G_curr ∨
        intervalL2Norm T (E_curr - E_prev) ≤ ε_stab * intervalL2Norm T E_curr) := by rfl
@[simp, grind =] theorem cgaStoppingCriterion_iff (T θ M_grow ε_stab : ℝ)
    (G_curr G_prev E_curr E_prev : ℝ → ℝ) :
    CGAStoppingCriterion T θ M_grow ε_stab G_curr G_prev E_curr E_prev ↔
      intervalL2Norm T G_curr ≤ θ ∨ M_grow * intervalL2Norm T G_prev ≤ intervalL2Norm T G_curr ∨
        intervalL2Norm T (E_curr - E_prev) ≤ ε_stab * intervalL2Norm T E_curr := by rfl
/-- Stationary controls $E^m = E^{m-1}$ satisfy `CGAStoppingCriterion` when
$\varepsilon_{\mathrm{stab}} \ge 0$. -/
theorem cgaStoppingCriterion_of_control_eq (T θ M_grow : ℝ) {ε_stab : ℝ} (hε : 0 ≤ ε_stab)
    (G_curr G_prev E_curr : ℝ → ℝ) :
    CGAStoppingCriterion T θ M_grow ε_stab G_curr G_prev E_curr E_curr :=
  Or.inr (Or.inr (by
    rw [sub_self, intervalL2Norm_zero]; exact mul_nonneg hε (intervalL2Norm_nonneg T E_curr)))

/-- Outer ACGA mesh-refinement stopping predicate (Algorithm 2, Step 7 and `\label{theorem3}`). -/
def ACGAStoppingCriterion (T γ θ ε_grad : ℝ) (R_curr G_curr G_prev : ℝ → ℝ) : Prop :=
  intervalL2Norm T R_curr / γ ≤ θ ∨ intervalL2Norm T G_prev ≤ intervalL2Norm T G_curr ∨
    |intervalL2Norm T G_curr - intervalL2Norm T G_prev| ≤ ε_grad
theorem acgaStoppingCriterion_def (T γ θ ε_grad : ℝ) (R_curr G_curr G_prev : ℝ → ℝ) :
    ACGAStoppingCriterion T γ θ ε_grad R_curr G_curr G_prev =
      (intervalL2Norm T R_curr / γ ≤ θ ∨ intervalL2Norm T G_prev ≤ intervalL2Norm T G_curr ∨
        |intervalL2Norm T G_curr - intervalL2Norm T G_prev| ≤ ε_grad) := by rfl
@[simp, grind =] theorem acgaStoppingCriterion_iff (T γ θ ε_grad : ℝ)
    (R_curr G_curr G_prev : ℝ → ℝ) :
    ACGAStoppingCriterion T γ θ ε_grad R_curr G_curr G_prev ↔
      intervalL2Norm T R_curr / γ ≤ θ ∨ intervalL2Norm T G_prev ≤ intervalL2Norm T G_curr ∨
        |intervalL2Norm T G_curr - intervalL2Norm T G_prev| ≤ ε_grad := by rfl

/-! ### 3. Adaptive Conjugate Gradient Algorithm (ACGA) Marking and Dörfler Bulk Bridge -/

/-- Clinical mesh-refinement threshold parameter $\tilde{\beta}_k = 0.875 = 7/8 \in (0, 1)$. -/
def clinicalAcgaBeta : ℝ := 7 / 8
theorem clinicalAcgaBeta_def : clinicalAcgaBeta = 7 / 8 := by rfl
theorem clinicalAcgaBeta_mem_Ioo : clinicalAcgaBeta ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [clinicalAcgaBeta_def]; constructor <;> norm_num

namespace TimePartition

variable {T : ℝ}

/-- Cellwise residual magnitude $|R_\tau|_{J_k}| = |\mathrm{cellValue}(R_\tau, k)|$ on $J_k$. -/
def cellResidualMag (Q : TimePartition T) (R_τ : ℝ → ℝ) (k : Fin Q.N) : ℝ := |Q.cellValue R_τ k|
theorem cellResidualMag_def (Q : TimePartition T) (R_τ : ℝ → ℝ) :
    Q.cellResidualMag R_τ = fun k ↦ |Q.cellValue R_τ k| := by rfl
@[simp, grind =] theorem cellResidualMag_apply (Q : TimePartition T) (R_τ : ℝ → ℝ)
    (k : Fin Q.N) : Q.cellResidualMag R_τ k = |Q.cellValue R_τ k| := by rfl
theorem cellResidualMag_nonneg (Q : TimePartition T) (R_τ : ℝ → ℝ) (k : Fin Q.N) :
    0 ≤ Q.cellResidualMag R_τ k := abs_nonneg _
theorem maxIndicator_cellResidualMag_nonneg (Q : TimePartition T) (R_τ : ℝ → ℝ) :
    0 ≤ FiniteElement.maxIndicator Finset.univ (Q.cellResidualMag R_τ) :=
  FiniteElement.maxIndicator_nonneg fun k _ ↦ Q.cellResidualMag_nonneg R_τ k

/-- Exact identification of $\sup_{t \in (0, T]} |R_\tau(t)|/\gamma$ on $(0, T]$ for broken-$P^0$
residuals $R_\tau \in V_\tau^E$ and $\gamma > 0$. -/
theorem sSup_weighted_abs_Ioc_eq_maxIndicator_div (Q : TimePartition T) {R_τ : ℝ → ℝ}
    (hR : R_τ ∈ Q.piecewiseConstSpace) {γ : ℝ} (hγ : 0 < γ) :
    sSup ((fun t ↦ |R_τ t| / γ) '' Set.Ioc 0 T) =
      FiniteElement.maxIndicator Finset.univ (Q.cellResidualMag R_τ) / γ := by
  rw [mem_piecewiseConstSpace_iff] at hR
  set M := FiniteElement.maxIndicator Finset.univ (Q.cellResidualMag R_τ)
  have hU : (Finset.univ : Finset (Fin Q.N)).Nonempty := ⟨⟨0, Q.N_pos⟩, Finset.mem_univ _⟩
  have hub : ∀ y ∈ (fun t ↦ |R_τ t| / γ) '' Set.Ioc 0 T, y ≤ M / γ := by
    rintro _ ⟨t, ht, rfl⟩; obtain ⟨k, hk⟩ := Q.exists_mem_cell_of_mem_Ioc ht; dsimp only
    rw [hR.apply_eq_cellValue_of_mem_cell hk, ← Q.cellResidualMag_apply]
    exact div_le_div_of_nonneg_right (FiniteElement.le_maxIndicator (Finset.mem_univ k)) hγ.le
  obtain ⟨k₀, _, hk₀⟩ := FiniteElement.exists_mem_eq_maxIndicator hU (η := Q.cellResidualMag R_τ)
  have hmem : M / γ ∈ (fun t ↦ |R_τ t| / γ) '' Set.Ioc 0 T :=
    ⟨Q.nodes k₀.succ, Q.cell_subset_Ioc k₀ (Q.nodes_succ_mem_cell k₀), by
      dsimp only; rw [← Q.cellValue_def R_τ k₀, ← Q.cellResidualMag_apply, hk₀]⟩
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup ⟨M / γ, hub⟩ hmem)
/-- Unweighted supremum $\sup_{t \in (0, T]} |R_\tau(t)|$ on $(0, T]$ for $R_\tau \in V_\tau^E$. -/
theorem sSup_abs_Ioc_eq_maxIndicator (Q : TimePartition T) {R_τ : ℝ → ℝ}
    (hR : R_τ ∈ Q.piecewiseConstSpace) : sSup ((fun t ↦ |R_τ t|) '' Set.Ioc 0 T) =
      FiniteElement.maxIndicator Finset.univ (Q.cellResidualMag R_τ) := by
  simpa only [div_one] using Q.sSup_weighted_abs_Ioc_eq_maxIndicator_div hR zero_lt_one

/-- Weighted ACGA refinement marking criterion. -/
def acgaWeightedMarkedCells (Q : TimePartition T) (R_τ : ℝ → ℝ) (γ β_tilde : ℝ) :
    Finset (Fin Q.N) := Finset.univ.filter fun k ↦
  β_tilde * (FiniteElement.maxIndicator Finset.univ (Q.cellResidualMag R_τ) / γ) ≤
    Q.cellResidualMag R_τ k / γ
theorem acgaWeightedMarkedCells_def (Q : TimePartition T) (R_τ : ℝ → ℝ) (γ β_tilde : ℝ) :
    Q.acgaWeightedMarkedCells R_τ γ β_tilde = Finset.univ.filter fun k ↦
      β_tilde * (FiniteElement.maxIndicator Finset.univ (Q.cellResidualMag R_τ) / γ) ≤
        Q.cellResidualMag R_τ k / γ := by rfl
@[simp, grind =] theorem mem_acgaWeightedMarkedCells (Q : TimePartition T) (R_τ : ℝ → ℝ)
    (γ β_tilde : ℝ) (k : Fin Q.N) : k ∈ Q.acgaWeightedMarkedCells R_τ γ β_tilde ↔
      β_tilde * (FiniteElement.maxIndicator Finset.univ (Q.cellResidualMag R_τ) / γ) ≤
        Q.cellResidualMag R_τ k / γ := by simp [acgaWeightedMarkedCells_def]

/-- Unweighted ACGA refinement marking set
$\tilde{\beta} \max_j |R_\tau|_{J_j}| \le |R_\tau|_{J_k}|$. -/
def acgaMarkedCells (Q : TimePartition T) (R_τ : ℝ → ℝ) (β_tilde : ℝ) : Finset (Fin Q.N) :=
  Finset.univ.filter fun k ↦
    β_tilde * FiniteElement.maxIndicator Finset.univ (Q.cellResidualMag R_τ) ≤
      Q.cellResidualMag R_τ k
theorem acgaMarkedCells_def (Q : TimePartition T) (R_τ : ℝ → ℝ) (β_tilde : ℝ) :
    Q.acgaMarkedCells R_τ β_tilde = Finset.univ.filter fun k ↦
      β_tilde * FiniteElement.maxIndicator Finset.univ (Q.cellResidualMag R_τ) ≤
        Q.cellResidualMag R_τ k := by rfl
@[simp, grind =] theorem mem_acgaMarkedCells (Q : TimePartition T) (R_τ : ℝ → ℝ) (β_tilde : ℝ)
    (k : Fin Q.N) : k ∈ Q.acgaMarkedCells R_τ β_tilde ↔
      β_tilde * FiniteElement.maxIndicator Finset.univ (Q.cellResidualMag R_τ) ≤
        Q.cellResidualMag R_τ k := by simp [acgaMarkedCells_def]

/-- Exact $\gamma$-cancellation in Algorithm 2 for every $\gamma > 0$. -/
theorem acgaWeightedMarkedCells_eq_acgaMarkedCells (Q : TimePartition T) (R_τ : ℝ → ℝ)
    {γ : ℝ} (hγ : 0 < γ) (β_tilde : ℝ) :
    Q.acgaWeightedMarkedCells R_τ γ β_tilde = Q.acgaMarkedCells R_τ β_tilde := by
  ext k; rw [Q.mem_acgaWeightedMarkedCells, Q.mem_acgaMarkedCells, ← mul_div_assoc,
    div_le_div_iff_of_pos_right hγ]
/-- Pointwise equivalence on any cell $J_k$ between `\label{6.70}` and
$k \in \mathrm{acgaMarkedCells}(Q, R_\tau, \tilde{\beta})$. -/
theorem mem_acgaMarkedCells_iff_pointwise_Ioc (Q : TimePartition T) {R_τ : ℝ → ℝ}
    (hR : R_τ ∈ Q.piecewiseConstSpace) {γ : ℝ} (hγ : 0 < γ) (β_tilde : ℝ) {k : Fin Q.N}
    {t : ℝ} (ht : t ∈ Q.cell k) : k ∈ Q.acgaMarkedCells R_τ β_tilde ↔
      β_tilde * sSup ((fun s ↦ |R_τ s| / γ) '' Set.Ioc 0 T) ≤ |R_τ t| / γ := by
  rw [← Q.acgaWeightedMarkedCells_eq_acgaMarkedCells R_τ hγ β_tilde,
    Q.mem_acgaWeightedMarkedCells, Q.sSup_weighted_abs_Ioc_eq_maxIndicator_div hR hγ]
  rw [mem_piecewiseConstSpace_iff] at hR
  rw [hR.apply_eq_cellValue_of_mem_cell ht, Q.cellResidualMag_apply]
/-- Antitonicity of `acgaMarkedCells` with respect to $\tilde{\beta}$. -/
theorem acgaMarkedCells_anti (Q : TimePartition T) (R_τ : ℝ → ℝ) {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) :
    Q.acgaMarkedCells R_τ β₂ ⊆ Q.acgaMarkedCells R_τ β₁ := fun k hk ↦ by
  rw [Q.mem_acgaMarkedCells] at hk ⊢
  exact (mul_le_mul_of_nonneg_right hβ (Q.maxIndicator_cellResidualMag_nonneg R_τ)).trans hk
/-- Strict `FiniteElement.globalThresholdMark` is always a subset of `acgaMarkedCells`. -/
theorem globalThresholdMark_subset_acgaMarkedCells (Q : TimePartition T) (R_τ : ℝ → ℝ)
    (β_tilde : ℝ) : FiniteElement.globalThresholdMark Finset.univ (Q.cellResidualMag R_τ) β_tilde ⊆
      Q.acgaMarkedCells R_τ β_tilde := fun k hk ↦ by
  rw [FiniteElement.mem_globalThresholdMark] at hk; rw [Q.mem_acgaMarkedCells]; exact hk.2.le
/-- Nonemptiness of `Q.acgaMarkedCells R_τ β_tilde` for every $\tilde{\beta} \le 1$. -/
theorem acgaMarkedCells_nonempty (Q : TimePartition T) (R_τ : ℝ → ℝ) {β_tilde : ℝ}
    (hβ : β_tilde ≤ 1) : (Q.acgaMarkedCells R_τ β_tilde).Nonempty := by
  have hU : (Finset.univ : Finset (Fin Q.N)).Nonempty := ⟨⟨0, Q.N_pos⟩, Finset.mem_univ _⟩
  obtain ⟨k₀, _, hk₀⟩ := FiniteElement.exists_mem_eq_maxIndicator hU (η := Q.cellResidualMag R_τ)
  refine ⟨k₀, ?_⟩; rw [Q.mem_acgaMarkedCells, hk₀]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hβ (hk₀ ▸ Q.cellResidualMag_nonneg R_τ k₀)
/-- Nonemptiness of `Q.acgaMarkedCells R_τ clinicalAcgaBeta` at $\tilde{\beta} = 7/8$. -/
theorem acgaMarkedCells_clinicalAcgaBeta_nonempty (Q : TimePartition T) (R_τ : ℝ → ℝ) :
    (Q.acgaMarkedCells R_τ clinicalAcgaBeta).Nonempty :=
  Q.acgaMarkedCells_nonempty R_τ clinicalAcgaBeta_mem_Ioo.2.le
/-- Dörfler bulk-marking bridge for ACGA: for every $\tilde{\beta} \in (0, 1)$,
`Q.acgaMarkedCells R_τ β_tilde` satisfies `FiniteElement.IsDorflerMarked` with both
$1 / (1 + (N - 1)\tilde{\beta}^2)$ and $1 / N$. -/
theorem isDorflerMarked_acgaMarkedCells (Q : TimePartition T) (R_τ : ℝ → ℝ) {β_tilde : ℝ}
    (hβ : β_tilde ∈ Set.Ioo (0 : ℝ) 1) :
    FiniteElement.IsDorflerMarked Finset.univ (Q.acgaMarkedCells R_τ β_tilde)
        (Q.cellResidualMag R_τ) (1 / (1 + ((Q.N - 1 : ℕ) : ℝ) * β_tilde ^ 2)) ∧
      FiniteElement.IsDorflerMarked Finset.univ (Q.acgaMarkedCells R_τ β_tilde)
        (Q.cellResidualMag R_τ) (1 / (Q.N : ℝ)) := by
  have hnn : ∀ k ∈ (Finset.univ : Finset (Fin Q.N)), 0 ≤ Q.cellResidualMag R_τ k :=
    fun k _ ↦ Q.cellResidualMag_nonneg R_τ k
  have hU : (Finset.univ : Finset (Fin Q.N)).Nonempty := ⟨⟨0, Q.N_pos⟩, Finset.mem_univ _⟩
  have hcard : (Finset.univ : Finset (Fin Q.N)).card = Q.N := by simp
  have hsub := Q.globalThresholdMark_subset_acgaMarkedCells R_τ β_tilde
  have hd1 := (FiniteElement.isDorflerMarked_globalThresholdMark hnn hβ.2).mono_marked
    hsub (Finset.subset_univ _)
  have hd2 := (FiniteElement.isDorflerMarked_globalThresholdMark_inv_card hU hnn hβ.1.le
    hβ.2).mono_marked hsub (Finset.subset_univ _)
  rw [hcard] at hd1 hd2; exact ⟨hd1, hd2⟩

/-! ### 4. Local Midpoint Mesh Refinement $J_\tau^k \mapsto J_\tau^{k+1}$ -/

/-- Midpoint $(t_k + t_{k+1}) / 2$ of the $k$-th time cell $J_k = (t_k, t_{k+1}]$. -/
def cellMidpoint (Q : TimePartition T) (k : Fin Q.N) : ℝ :=
  (Q.nodes k.castSucc + Q.nodes k.succ) / 2
theorem cellMidpoint_def (Q : TimePartition T) (k : Fin Q.N) :
    Q.cellMidpoint k = (Q.nodes k.castSucc + Q.nodes k.succ) / 2 := by rfl
theorem cellMidpoint_mem_Ioo (Q : TimePartition T) (k : Fin Q.N) :
    Q.cellMidpoint k ∈ Set.Ioo (Q.nodes k.castSucc) (Q.nodes k.succ) := by
  rw [Q.cellMidpoint_def, Set.mem_Ioo]
  have hlt := Q.nodes_castSucc_lt_succ k; constructor <;> linarith
theorem cellMidpoint_mem_cell (Q : TimePartition T) (k : Fin Q.N) :
    Q.cellMidpoint k ∈ Q.cell k := Set.Ioo_subset_Ioc_self (Q.cellMidpoint_mem_Ioo k)
theorem cellMidpoint_sub_nodes_castSucc (Q : TimePartition T) (k : Fin Q.N) :
    Q.cellMidpoint k - Q.nodes k.castSucc = Q.step k / 2 := by
  rw [Q.cellMidpoint_def, Q.step_def]; ring
theorem nodes_succ_sub_cellMidpoint (Q : TimePartition T) (k : Fin Q.N) :
    Q.nodes k.succ - Q.cellMidpoint k = Q.step k / 2 := by
  rw [Q.cellMidpoint_def, Q.step_def]; ring
/-- No cell midpoint coincides with any coarse mesh node $t_i$. -/
theorem cellMidpoint_ne_nodes (Q : TimePartition T) (k : Fin Q.N) (i : Fin (Q.N + 1)) :
    Q.cellMidpoint k ≠ Q.nodes i := by
  have hm := Q.cellMidpoint_mem_Ioo k
  rcases le_or_gt i k.castSucc with hle | hgt
  · exact (lt_of_le_of_lt (Q.strictMono_nodes.monotone hle) hm.1).ne'
  · have hsucc : k.succ ≤ i := Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hgt))
    exact (lt_of_lt_of_le hm.2 (Q.strictMono_nodes.monotone hsucc)).ne
/-- Injectivity of `Q.cellMidpoint` across cells $k \in \mathrm{Fin}\,N$. -/
theorem injective_cellMidpoint (Q : TimePartition T) : Function.Injective Q.cellMidpoint :=
  fun j k hjk ↦ Q.eq_of_mem_cell (Q.cellMidpoint_mem_cell j) (hjk ▸ Q.cellMidpoint_mem_cell k)

private def coarseNodeFinset (Q : TimePartition T) : Finset ℝ :=
  Finset.univ.map ⟨Q.nodes, Q.strictMono_nodes.injective⟩
private def midNodeFinset (Q : TimePartition T) (M : Finset (Fin Q.N)) : Finset ℝ :=
  M.map ⟨Q.cellMidpoint, Q.injective_cellMidpoint⟩
private lemma disjoint_coarseNodeFinset_midNodeFinset (Q : TimePartition T)
    (M : Finset (Fin Q.N)) : Disjoint Q.coarseNodeFinset (Q.midNodeFinset M) := by
  refine Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ ?_
  rcases Finset.mem_map.mp hx₁ with ⟨i, _, rfl⟩; rcases Finset.mem_map.mp hx₂ with ⟨k, _, hmid⟩
  exact Q.cellMidpoint_ne_nodes k i hmid
private def refinedNodeFinset (Q : TimePartition T) (M : Finset (Fin Q.N)) : Finset ℝ :=
  Q.coarseNodeFinset.disjUnion (Q.midNodeFinset M) (Q.disjoint_coarseNodeFinset_midNodeFinset M)
private lemma mem_refinedNodeFinset_iff (Q : TimePartition T) (M : Finset (Fin Q.N)) {x : ℝ} :
    x ∈ Q.refinedNodeFinset M ↔
      (∃ i : Fin (Q.N + 1), Q.nodes i = x) ∨ (∃ k ∈ M, Q.cellMidpoint k = x) := by
  simp [refinedNodeFinset, coarseNodeFinset, midNodeFinset]
private lemma card_refinedNodeFinset (Q : TimePartition T) (M : Finset (Fin Q.N)) :
    (Q.refinedNodeFinset M).card = (Q.N + M.card) + 1 := by
  simp only [refinedNodeFinset, coarseNodeFinset, midNodeFinset, Finset.card_disjUnion,
    Finset.card_map, Finset.card_univ, Fintype.card_fin]; omega
private lemma mem_Icc_of_mem_refinedNodeFinset (Q : TimePartition T) (M : Finset (Fin Q.N))
    {x : ℝ} (hx : x ∈ Q.refinedNodeFinset M) : x ∈ Set.Icc 0 T := by
  rcases (Q.mem_refinedNodeFinset_iff M).mp hx with ⟨i, rfl⟩ | ⟨k, _, rfl⟩
  · exact Q.nodes_mem_Icc i
  · exact Set.Ioc_subset_Icc_self (Q.cell_subset_Ioc k (Q.cellMidpoint_mem_cell k))

/-- Local midpoint time-mesh refinement $J_\tau^k \mapsto J_\tau^{k+1}$ bisecting every marked cell
$J_k = (t_k, t_{k+1}]$ ($k \in M$) at $(t_k + t_{k+1})/2$ while leaving unmarked cells intact. -/
def refineCells (Q : TimePartition T) (M : Finset (Fin Q.N)) : TimePartition T where
  N := Q.N + M.card
  N_pos := Nat.add_pos_left Q.N_pos M.card
  nodes := (Q.refinedNodeFinset M).orderEmbOfFin (Q.card_refinedNodeFinset M)
  nodes_zero := by
    have hz : 0 < (Q.N + M.card) + 1 := Nat.succ_pos _
    have h0 := (Q.mem_refinedNodeFinset_iff M).mpr (Or.inl ⟨0, Q.nodes_zero⟩)
    change (Q.refinedNodeFinset M).orderEmbOfFin (Q.card_refinedNodeFinset M) ⟨0, hz⟩ = 0
    rw [Finset.orderEmbOfFin_zero (Q.card_refinedNodeFinset M) hz]
    exact le_antisymm (Finset.min'_le _ 0 h0)
      ((Finset.le_min'_iff _ _).mpr fun x hx ↦ (Q.mem_Icc_of_mem_refinedNodeFinset M hx).1)
  nodes_last := by
    have hz : 0 < (Q.N + M.card) + 1 := Nat.succ_pos _
    have hT := (Q.mem_refinedNodeFinset_iff M).mpr (Or.inl ⟨Fin.last Q.N, Q.nodes_last⟩)
    change (Q.refinedNodeFinset M).orderEmbOfFin (Q.card_refinedNodeFinset M)
      ⟨(Q.N + M.card + 1) - 1, Nat.sub_lt hz zero_lt_one⟩ = T
    rw [Finset.orderEmbOfFin_last (Q.card_refinedNodeFinset M) hz]
    exact le_antisymm
      ((Finset.max'_le_iff _ _).mpr fun x hx ↦ (Q.mem_Icc_of_mem_refinedNodeFinset M hx).2)
      (Finset.le_max' _ T hT)
  strictMono_nodes :=
    ((Q.refinedNodeFinset M).orderEmbOfFin (Q.card_refinedNodeFinset M)).strictMono
/-- Exact cell count $(Q.\mathrm{refineCells}\,M).N = Q.N + |M|$. -/
@[simp] theorem refineCells_N (Q : TimePartition T) (M : Finset (Fin Q.N)) :
    (Q.refineCells M).N = Q.N + M.card := by rfl
/-- Exact node count $(Q.\mathrm{refineCells}\,M).\mathrm{nodeCount} = Q.\mathrm{nodeCount} +
|M|$. -/
@[simp] theorem refineCells_nodeCount (Q : TimePartition T) (M : Finset (Fin Q.N)) :
    (Q.refineCells M).nodeCount = Q.nodeCount + M.card := by
  rw [nodeCount_def, nodeCount_def, refineCells_N]; omega

private lemma range_nodes_refineCells (Q : TimePartition T) (M : Finset (Fin Q.N)) :
    Set.range (Q.refineCells M).nodes = (Q.refinedNodeFinset M : Set ℝ) :=
  Finset.range_orderEmbOfFin (Q.refinedNodeFinset M) (Q.card_refinedNodeFinset M)
/-- Exact characterization of the set of mesh nodes of `Q.refineCells M`. -/
theorem mem_range_nodes_refineCells_iff (Q : TimePartition T) (M : Finset (Fin Q.N)) {x : ℝ} :
    x ∈ Set.range (Q.refineCells M).nodes ↔
      (∃ i : Fin (Q.N + 1), Q.nodes i = x) ∨ (∃ k ∈ M, Q.cellMidpoint k = x) := by
  rw [Q.range_nodes_refineCells M, Finset.mem_coe, Q.mem_refinedNodeFinset_iff M]
/-- Every coarse mesh node `Q.nodes i` remains a node of `Q.refineCells M`. -/
theorem nodes_mem_refineCells (Q : TimePartition T) (M : Finset (Fin Q.N)) (i : Fin (Q.N + 1)) :
    ∃ j : Fin ((Q.refineCells M).N + 1), (Q.refineCells M).nodes j = Q.nodes i :=
  (Q.mem_range_nodes_refineCells_iff M).mpr (Or.inl ⟨i, rfl⟩)
/-- Every marked midpoint `(Q.nodes k.castSucc + Q.nodes k.succ) / 2` ($k \in M$) is a node of
`Q.refineCells M`. -/
theorem midpoint_mem_refineCells (Q : TimePartition T) {M : Finset (Fin Q.N)} {k : Fin Q.N}
    (hk : k ∈ M) : ∃ j : Fin ((Q.refineCells M).N + 1),
      (Q.refineCells M).nodes j = (Q.nodes k.castSucc + Q.nodes k.succ) / 2 := by
  rw [← Q.cellMidpoint_def]; exact (Q.mem_range_nodes_refineCells_iff M).mpr (Or.inr ⟨k, hk, rfl⟩)

private lemma not_mem_refinedNodeFinset_Ioo_cell (Q : TimePartition T) (M : Finset (Fin Q.N))
    (r : Fin (Q.refineCells M).N) {x : ℝ} (hx : x ∈ Q.refinedNodeFinset M) :
    x ∉ Set.Ioo ((Q.refineCells M).nodes r.castSucc) ((Q.refineCells M).nodes r.succ) := by
  intro hIoo; obtain ⟨j, rfl⟩ : x ∈ Set.range (Q.refineCells M).nodes :=
    Q.range_nodes_refineCells M ▸ hx
  have h1 := (Q.refineCells M).strictMono_nodes.lt_iff_lt.mp hIoo.1
  have h2 := (Q.refineCells M).strictMono_nodes.lt_iff_lt.mp hIoo.2
  simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2; omega
private lemma eq_cellMidpoint_of_mem_refinedNodeFinset_of_mem_Ioo (Q : TimePartition T)
    (M : Finset (Fin Q.N)) {k : Fin Q.N} {z : ℝ} (hz : z ∈ Q.refinedNodeFinset M)
    (hIoo : z ∈ Set.Ioo (Q.nodes k.castSucc) (Q.nodes k.succ)) : z = Q.cellMidpoint k := by
  rcases (Q.mem_refinedNodeFinset_iff M).mp hz with ⟨i, rfl⟩ | ⟨j, _, rfl⟩
  · have hi1 := Q.strictMono_nodes.lt_iff_lt.mp hIoo.1
    have hi2 := Q.strictMono_nodes.lt_iff_lt.mp hIoo.2
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hi1 hi2; omega
  · rw [Q.eq_of_mem_cell (Q.cellMidpoint_mem_cell j) (Set.Ioo_subset_Ioc_self hIoo)]
private lemma exists_cell_refineCells_of_adjacent (Q : TimePartition T) (M : Finset (Fin Q.N))
    {x y : ℝ} (hx : x ∈ Q.refinedNodeFinset M) (hy : y ∈ Q.refinedNodeFinset M) (hxy : x < y)
    (hadj : ∀ z ∈ Q.refinedNodeFinset M, ¬ (x < z ∧ z < y)) :
    ∃ r : Fin (Q.refineCells M).N,
      (Q.refineCells M).nodes r.castSucc = x ∧ (Q.refineCells M).nodes r.succ = y := by
  obtain ⟨i, rfl⟩ : x ∈ Set.range (Q.refineCells M).nodes := Q.range_nodes_refineCells M ▸ hx
  obtain ⟨j, rfl⟩ : y ∈ Set.range (Q.refineCells M).nodes := Q.range_nodes_refineCells M ▸ hy
  have hij : i.1 < j.1 := Fin.lt_def.mp ((Q.refineCells M).strictMono_nodes.lt_iff_lt.mp hxy)
  let r : Fin (Q.refineCells M).N := ⟨i.1, by omega⟩
  have hcast : r.castSucc = i := Fin.ext rfl
  refine ⟨r, congrArg (Q.refineCells M).nodes hcast, ?_⟩
  rcases eq_or_lt_of_le (Fin.le_def.mpr (by simpa [r] using Nat.succ_le_of_lt hij) : r.succ ≤ j)
    with heq | hlt
  · rw [heq]
  · exfalso
    have hz_mem : (Q.refineCells M).nodes r.succ ∈ Q.refinedNodeFinset M := by
      rw [← Finset.mem_coe, ← Q.range_nodes_refineCells M]; exact ⟨r.succ, rfl⟩
    exact hadj _ hz_mem ⟨hcast ▸ (Q.refineCells M).nodes_castSucc_lt_succ r,
      (Q.refineCells M).strictMono_nodes hlt⟩

/-- Every cell of `Q.refineCells M` is contained in a coarse cell `Q.cell k`, and if `k ∈ M`, its
step satisfies `(Q.refineCells M).step r ≤ Q.step k / 2`. -/
theorem exists_coarse_cell_superset_refineCells (Q : TimePartition T) (M : Finset (Fin Q.N))
    (r : Fin (Q.refineCells M).N) : ∃ k : Fin Q.N,
      Q.nodes k.castSucc ≤ (Q.refineCells M).nodes r.castSucc ∧
      (Q.refineCells M).nodes r.succ ≤ Q.nodes k.succ ∧ (Q.refineCells M).cell r ⊆ Q.cell k ∧
      (k ∈ M → (Q.refineCells M).step r ≤ Q.step k / 2) := by
  let R := Q.refineCells M; have hw_Ioo := R.cellMidpoint_mem_Ioo r
  obtain ⟨k, hk⟩ := Q.exists_mem_cell_of_mem_Ioc (R.cell_subset_Ioc r (R.cellMidpoint_mem_cell r))
  rw [Q.cell_def, Set.mem_Ioc] at hk
  have hleft_not := Q.not_mem_refinedNodeFinset_Ioo_cell M r
    ((Q.mem_refinedNodeFinset_iff M).mpr (Or.inl ⟨k.castSucc, rfl⟩))
  have hright_not := Q.not_mem_refinedNodeFinset_Ioo_cell M r
    ((Q.mem_refinedNodeFinset_iff M).mpr (Or.inl ⟨k.succ, rfl⟩))
  have ha : Q.nodes k.castSucc ≤ R.nodes r.castSucc :=
    not_lt.mp fun hlt ↦ hleft_not ⟨hlt, hk.1.trans hw_Ioo.2⟩
  have hb : R.nodes r.succ ≤ Q.nodes k.succ :=
    not_lt.mp fun hgt ↦ hright_not ⟨hw_Ioo.1.trans_le hk.2, hgt⟩
  refine ⟨k, ha, hb, by rw [R.cell_def, Q.cell_def]; exact Set.Ioc_subset_Ioc ha hb, fun hkM ↦ ?_⟩
  have hmid_not := Q.not_mem_refinedNodeFinset_Ioo_cell M r
    ((Q.mem_refinedNodeFinset_iff M).mpr (Or.inr ⟨k, hkM, rfl⟩))
  rw [R.step_def]
  rcases le_or_gt (Q.cellMidpoint k) (R.nodes r.castSucc) with hle | hgt
  · linarith [Q.nodes_succ_sub_cellMidpoint k]
  · have hle_mid : R.nodes r.succ ≤ Q.cellMidpoint k := not_lt.mp fun hlt ↦ hmid_not ⟨hgt, hlt⟩
    linarith [Q.cellMidpoint_sub_nodes_castSucc k]

/-- For every marked cell $k \in M$, both bisected halves $(t_k, m_k]$ and $(m_k, t_{k+1}]$ appear
as cells of `Q.refineCells M` of step $\tau_k / 2$. -/
theorem exists_bisected_halves_mem_refineCells (Q : TimePartition T) {M : Finset (Fin Q.N)}
    {k : Fin Q.N} (hk : k ∈ M) :
    (∃ r₁ : Fin (Q.refineCells M).N,
      (Q.refineCells M).cell r₁ = Set.Ioc (Q.nodes k.castSucc) (Q.cellMidpoint k) ∧
      (Q.refineCells M).step r₁ = Q.step k / 2) ∧
    (∃ r₂ : Fin (Q.refineCells M).N,
      (Q.refineCells M).cell r₂ = Set.Ioc (Q.cellMidpoint k) (Q.nodes k.succ) ∧
      (Q.refineCells M).step r₂ = Q.step k / 2) := by
  have hleft := (Q.mem_refinedNodeFinset_iff M).mpr (Or.inl ⟨k.castSucc, rfl⟩)
  have hmid := (Q.mem_refinedNodeFinset_iff M).mpr (Or.inr ⟨k, hk, rfl⟩)
  have hright := (Q.mem_refinedNodeFinset_iff M).mpr (Or.inl ⟨k.succ, rfl⟩)
  have hm := Q.cellMidpoint_mem_Ioo k
  obtain ⟨r₁, hr₁a, hr₁b⟩ := Q.exists_cell_refineCells_of_adjacent M hleft hmid hm.1 fun z hz h ↦
    (Q.eq_cellMidpoint_of_mem_refinedNodeFinset_of_mem_Ioo M hz ⟨h.1, h.2.trans hm.2⟩ ▸ h.2).false
  obtain ⟨r₂, hr₂a, hr₂b⟩ := Q.exists_cell_refineCells_of_adjacent M hmid hright hm.2 fun z hz h ↦
    (Q.eq_cellMidpoint_of_mem_refinedNodeFinset_of_mem_Ioo M hz ⟨hm.1.trans h.1, h.2⟩ ▸ h.1).false
  exact ⟨⟨r₁, by rw [(Q.refineCells M).cell_def, hr₁a, hr₁b],
      by rw [(Q.refineCells M).step_def, hr₁a, hr₁b, Q.cellMidpoint_sub_nodes_castSucc]⟩,
    ⟨r₂, by rw [(Q.refineCells M).cell_def, hr₂a, hr₂b],
      by rw [(Q.refineCells M).step_def, hr₂a, hr₂b, Q.nodes_succ_sub_cellMidpoint]⟩⟩

/-- Local midpoint refinement never increases `maxStep`: `(Q.refineCells M).maxStep ≤ Q.maxStep`. -/
theorem refineCells_maxStep_le (Q : TimePartition T) (M : Finset (Fin Q.N)) :
    (Q.refineCells M).maxStep ≤ Q.maxStep := by
  rw [(Q.refineCells M).maxStep_le_iff]; intro r
  obtain ⟨k, ha, hb, _, _⟩ := Q.exists_coarse_cell_superset_refineCells M r
  refine (?_ : (Q.refineCells M).step r ≤ Q.step k).trans (Q.step_le_maxStep k)
  rw [(Q.refineCells M).step_def, Q.step_def]; linarith
/-- Uniform midpoint refinement (`M = Finset.univ`) halves `maxStep` identically. -/
@[simp] theorem refineCells_univ_maxStep (Q : TimePartition T) :
    (Q.refineCells Finset.univ).maxStep = Q.maxStep / 2 := by
  refine le_antisymm ((Q.refineCells Finset.univ).maxStep_le_iff.mpr fun r ↦ ?_) ?_
  · obtain ⟨k, _, _, _, hhalf⟩ := Q.exists_coarse_cell_superset_refineCells Finset.univ r
    exact (hhalf (Finset.mem_univ k)).trans
      (div_le_div_of_nonneg_right (Q.step_le_maxStep k) zero_le_two)
  · have hU : (Finset.univ : Finset (Fin Q.N)).Nonempty := ⟨⟨0, Q.N_pos⟩, Finset.mem_univ _⟩
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' hU Q.step
    obtain ⟨⟨r₁, _, hstep₁⟩, _⟩ := Q.exists_bisected_halves_mem_refineCells (Finset.mem_univ k₀)
    rw [Q.maxStep_def, hk₀, ← hstep₁]; exact (Q.refineCells Finset.univ).step_le_maxStep r₁
/-- Broken-$P^0$ finite-element space monotonicity under local refinement (Step 5 of
Algorithm 2). -/
theorem piecewiseConstSpace_mono_refineCells (Q : TimePartition T) (M : Finset (Fin Q.N)) :
    Q.piecewiseConstSpace ≤ (Q.refineCells M).piecewiseConstSpace := fun v hv ↦ by
  rw [mem_piecewiseConstSpace_iff] at hv ⊢; intro r
  obtain ⟨k, _, _, hsub, _⟩ := Q.exists_coarse_cell_superset_refineCells M r
  exact ⟨Q.cellValue v k, fun t ht ↦ hv.apply_eq_cellValue_of_mem_cell (hsub ht)⟩

/-- Injectivity of `Q.cell` across cell indices `k : Fin Q.N`. -/
theorem injective_cell (Q : TimePartition T) : Function.Injective Q.cell :=
  fun _ k hjk ↦ Q.eq_of_mem_cell (hjk ▸ Q.nodes_succ_mem_cell k) (Q.nodes_succ_mem_cell k)
/-- Finite set $\{J_k \mid k \in \mathrm{Fin}\,N\}$ of half-open subcells of `Q`. -/
def cellFinset (Q : TimePartition T) : Finset (Set ℝ) :=
  Finset.univ.map ⟨Q.cell, Q.injective_cell⟩
@[simp] theorem card_cellFinset (Q : TimePartition T) : Q.cellFinset.card = Q.N := by
  simp [cellFinset]
/-- Conforming mesh-refinement theorem bridging `Q.refineCells M` to
`FiniteElement.IsConformingRefinementStep`. -/
theorem isConformingRefinementStep_refineCells (Q : TimePartition T) (M : Finset (Fin Q.N)) :
    FiniteElement.IsConformingRefinementStep Q.cellFinset (Q.refineCells M).cellFinset
      (M.map ⟨Q.cell, Q.injective_cell⟩) := by
  rw [FiniteElement.isConformingRefinementStep_iff]
  refine ⟨Finset.map_subset_map.mpr (Finset.subset_univ M), Finset.disjoint_left.mpr ?_, ?_, ?_⟩
  · rintro _ hk hr
    rcases Finset.mem_map.mp hk with ⟨k, hkM, rfl⟩
    rcases Finset.mem_map.mp hr with ⟨r, _, hcell_eq⟩
    change (Q.refineCells M).cell r = Q.cell k at hcell_eq
    have hm_mem : Q.cellMidpoint k ∈ (Q.refineCells M).cell r :=
      hcell_eq.symm ▸ Q.cellMidpoint_mem_cell k
    have hs_mem : Q.nodes k.succ ∈ (Q.refineCells M).cell r :=
      hcell_eq.symm ▸ Q.nodes_succ_mem_cell k
    rw [(Q.refineCells M).cell_def, Set.mem_Ioc] at hm_mem hs_mem
    exact Q.not_mem_refinedNodeFinset_Ioo_cell M r
      ((Q.mem_refinedNodeFinset_iff M).mpr (Or.inr ⟨k, hkM, rfl⟩))
      ⟨hm_mem.1, (Q.cellMidpoint_mem_Ioo k).2.trans_le hs_mem.2⟩
  · simp only [card_cellFinset, refineCells_N]; exact Nat.le_add_right Q.N M.card
  · intro hne; have hpos : 0 < M.card := by simpa using Finset.card_pos.mpr hne
    simp only [card_cellFinset, refineCells_N]; omega

/-- Single adaptive mesh-refinement step $J_\tau^k \mapsto J_\tau^{k+1}$ of Algorithm 2 bisecting
all cells in `Q.acgaMarkedCells R_τ β_tilde`. -/
def acgaRefineStep (Q : TimePartition T) (R_τ : ℝ → ℝ) (β_tilde : ℝ) : TimePartition T :=
  Q.refineCells (Q.acgaMarkedCells R_τ β_tilde)
theorem acgaRefineStep_def (Q : TimePartition T) (R_τ : ℝ → ℝ) (β_tilde : ℝ) :
    Q.acgaRefineStep R_τ β_tilde = Q.refineCells (Q.acgaMarkedCells R_τ β_tilde) := by rfl
/-- Strict growth of both cell count $N$ and node count $\mathrm{nno}$ under `acgaRefineStep`
whenever $\tilde{\beta} \le 1$. -/
theorem lt_N_and_nodeCount_acgaRefineStep (Q : TimePartition T) (R_τ : ℝ → ℝ) {β_tilde : ℝ}
    (hβ : β_tilde ≤ 1) : Q.N < (Q.acgaRefineStep R_τ β_tilde).N ∧
      Q.nodeCount < (Q.acgaRefineStep R_τ β_tilde).nodeCount := by
  have hpos := Finset.card_pos.mpr (Q.acgaMarkedCells_nonempty R_τ hβ)
  rw [acgaRefineStep_def, refineCells_N, refineCells_nodeCount]; exact ⟨by omega, by omega⟩

/-- Step 6 nodal linear-spline re-interpolation onto `Q.refineCells M` preserves
`IsAdmissibleObservation T` and reproduces `g` at every coarse node and every marked midpoint. -/
theorem isAdmissibleObservation_reinterpolateNodal_refineCells (Q : TimePartition T)
    (M : Finset (Fin Q.N)) {g : ℝ → ℝ} (hg : IsAdmissibleObservation T g) :
    IsAdmissibleObservation T ((Q.refineCells M).reinterpolateNodal g) ∧
      (∀ i : Fin (Q.N + 1), (Q.refineCells M).reinterpolateNodal g (Q.nodes i) = g (Q.nodes i)) ∧
      (∀ k ∈ M, (Q.refineCells M).reinterpolateNodal g (Q.cellMidpoint k) =
        g (Q.cellMidpoint k)) := by
  rw [isAdmissibleObservation_iff] at hg ⊢
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.2 Q.pos_horizon.le⟩ hg.1
  have hm_pos : 0 < g t₀ := hg.2 t₀ ht₀
  have hle_g : ∀ s ∈ Set.Icc 0 T, g t₀ ≤ g s := fun s hs ↦ isMinOn_iff.mp hmin s hs
  refine ⟨⟨(Q.refineCells M).continuousOn_reinterpolateNodal g, fun t _ ↦
      hm_pos.trans_le ((Q.refineCells M).le_reinterpolateNodal hle_g t)⟩,
    fun i ↦ ?_, fun k hk ↦ ?_⟩
  · obtain ⟨j, hj⟩ := Q.nodes_mem_refineCells M i
    rw [← hj, (Q.refineCells M).reinterpolateNodal_nodes]
  · obtain ⟨j, hj⟩ := Q.midpoint_mem_refineCells hk
    rw [← Q.cellMidpoint_def] at hj; rw [← hj, (Q.refineCells M).reinterpolateNodal_nodes]

end TimePartition

end Papers.arxiv_2508_13123

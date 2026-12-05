module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eliran Sherzer, Yehezkel Resheff, Miklos
   Telek, "An Unconstrained Optimization Approach to Moment Fitting with Phase Type
   Distributions", arXiv:2505.20379, https://arxiv.org/abs/2505.20379. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20379.Coxian
public import Papers.arxiv_2505_20379.GeneralReparam

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Joint Moment-Shape Fitting, Evaluation Metrics, and Queueing Error Analysis

This module formalizes joint moment and cumulative distribution function (CDF) shape fitting for
Markovian phase-type ($\mathrm{PH}(n)$) distributions, experimental accuracy metrics and
early-stopping certification, discrete queue-length error asymptotics versus $\ell^1$ and
1-Wasserstein distances, and a joint intended-domain witness on $\mathrm{Fin}\,3$ in Lean with
standard axioms.

## Main declarations

- **Joint moment and CDF shape fitting**:
  `shapeFitPenalty`, `jointMomentShapeLoss`, `unconstrainedJointMomentShapeLoss` (with `_def`,
  zero-point/trade-off `@[simp]` lemmas, and nonnegativity), `IsMarkovianPH.shapeFitPenalty_eq_cdf`,
  `IsMarkovianPH.shapeFitPenalty_eq_zero_iff`, `IsMarkovianPH.jointMomentShapeLoss_eq_zero_iff`,
  `contDiff_exp_smul_matrix`, `contDiff_phSurvival_core`, `contDiff_shapeFitPenalty`,
  `contDiffAt_jointMomentShapeLoss`, `differentiableAt_jointMomentShapeLoss`,
  `contDiffOn_unconstrainedJointMomentShapeLoss`,
  `differentiableOn_unconstrainedJointMomentShapeLoss`,
  `differentiableAt_unconstrainedGeneralMomentLoss`,
  `differentiableAt_unconstrainedJointMomentShapeLoss`, `generalPropertyLoss_jointMomentShape`,
  `sInf_unconstrainedJointMomentShapeLoss_eq`, `sInf_jointMomentShapeLoss_succ_le`.
- **MAPE, fit accuracy, success rate, and early-stopping certification**:
  `momentMAPE`, `momentMAPE_eq_zero_iff`, `momentMAPE_mul_left`, `IsAccurateFit`,
  `isAccurateFit_iff_sup'_le`, `isAccurateFit_take`, `successRate`, `successRate_nonneg`,
  `successRate_le_hundred`, `successRate_eq_hundred_iff`, `successRate_eq_zero_iff`,
  `successRate_mono_threshold`, `successRate_antitone_moments`,
  `isAccurateFit_of_momentFitLoss_relativeSqWeights_le`,
  `isAccurateFit_of_earlyStopping_momentFitLoss`,
  `isAccurateFit_of_earlyStopping_unconstrainedGeneral`,
  `isAccurateFit_of_earlyStopping_unconstrainedCoxian`.
- **Queue-length accumulated error, Kantorovich–Rubinstein duality, and stationary counterexample**:
  `IsNatPMF`, `accumulatedError`, `natL1Dist`, `natWasserstein1`,
  `IsNatPMF.summable_natWasserstein1`, `IsNatPMF.abs_tsum_sub_le_natWasserstein1`,
  `IsNatPMF.exists_lipschitz_tsum_sub_eq_natWasserstein1`,
  `IsNatPMF.tendsto_accumulatedError_natL1Dist`, `IsNatPMF.natL1Dist_le_two`,
  `IsNatPMF.natL1Dist_le_two_mul_natWasserstein1`, `geomQueuePMF`, `isNatPMF_geomQueuePMF`,
  `summable_firstMoment_geomQueuePMF`, `natL1Dist_geomQueuePMF_seven_tenths_half`,
  `tendsto_accumulatedError_geomQueuePMF_seven_tenths_half`,
  `natWasserstein1_geomQueuePMF_seven_tenths_half`,
  `not_tendsto_accumulatedError_natWasserstein1_geomQueuePMF`.
- **Non-degenerate intended-domain joint witness on `Fin 3`**:
  `intendedWitnessParam3`, `exists_intendedDomain_joint_witness_fin_three`.

## Source correspondence

- `arxiv.tex` (`arXiv:2505.20379v1`):
  - Section 5 (`\label{sec:framework}`, lines 704, 723) & Appendix B (`\label{sec:appB}`):
    phase-order embedding monotonicity and early-stopping threshold $\epsilon = 10^{-9}$.
  - Section 6.2 (`\label{sec:peva}`, lines 850–869) & Section 7 (`\label{sec:results}`,
    line 886): moment MAPE, $\max_{i \le M} \mathrm{MAPE}_i(j) \le \eta$, success rate $[\%]$,
    monotonicity in $\eta$ and antitonicity in number of fitted moments, and relative-weight
    ($w_i = m_i^{-2}$) accuracy certification at $\eta = 0.2\%$.
  - Section 8 (`\label{sec:shape}`, lines 1027–1075, `\label{eq:opt-unconstrained-shape}`):
    joint moment and CDF quantile shape-fitting objective, smoothness, and constrained-unconstrained
    infimum equivalence.
  - Section 9 (`\label{sec:queue}`, lines 1109–1121): stationary customer-count accumulated error
    $\mathrm{Accumulated\,Error}(j, l) = \sum_{i=0}^j |p_i - \hat{p}_{i,l}|$ at utilization
    $\rho = 0.7$.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Matrix Matrix.Norms.Elementwise Topology

namespace Papers.arxiv_2505_20379

/-! ### 1. Joint Fitting of Moments and CDF Shape -/

section JointMomentShapeFitting

/-- **CDF shape-fitting penalty**
$\sum_{j=0}^{J-1} ((1 - \bm{\alpha} e^{x_j \bm{T}} \mathds{1}_n) - y_j)^2$ measuring squared
deviations of the phase-type CDF expression at target points $(x_j, y_j)$. -/
noncomputable def shapeFitPenalty {n J : ℕ} (x y : Fin J → ℝ) (α : Fin n → ℝ)
    (T : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ j : Fin J, ((1 - (α ᵥ* NormedSpace.exp (x j • T)) ⬝ᵥ onesVec n) - y j) ^ 2

theorem shapeFitPenalty_def {n J : ℕ} (x y : Fin J → ℝ) (α : Fin n → ℝ)
    (T : Matrix (Fin n) (Fin n) ℝ) :
    shapeFitPenalty x y α T =
      ∑ j : Fin J, ((1 - (α ᵥ* NormedSpace.exp (x j • T)) ⬝ᵥ onesVec n) - y j) ^ 2 := rfl

@[simp, grind =]
theorem shapeFitPenalty_zero_points {n : ℕ} (x y : Fin 0 → ℝ) (α : Fin n → ℝ)
    (T : Matrix (Fin n) (Fin n) ℝ) : shapeFitPenalty x y α T = 0 := by simp [shapeFitPenalty_def]

/-- Nonnegativity of `shapeFitPenalty` for all parameters and evaluation points. -/
theorem shapeFitPenalty_nonneg {n J : ℕ} (x y : Fin J → ℝ) (α : Fin n → ℝ)
    (T : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ shapeFitPenalty x y α T :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- **Constrained joint moment and CDF shape-fitting objective**
$\mathrm{momentFitLoss}(w, m, \bm{\alpha}, \bm{T}) +
Q \cdot \mathrm{shapeFitPenalty}(x, y, \bm{\alpha}, \bm{T})$. -/
noncomputable def jointMomentShapeLoss {n l J : ℕ} (w m : Fin l → ℝ) (Q : ℝ)
    (x y : Fin J → ℝ) (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  momentFitLoss w m α T + Q * shapeFitPenalty x y α T

theorem jointMomentShapeLoss_def {n l J : ℕ} (w m : Fin l → ℝ) (Q : ℝ)
    (x y : Fin J → ℝ) (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) :
    jointMomentShapeLoss w m Q x y α T =
      momentFitLoss w m α T + Q * shapeFitPenalty x y α T := rfl

@[simp, grind =]
theorem jointMomentShapeLoss_zero_tradeoff {n l J : ℕ} (w m : Fin l → ℝ)
    (x y : Fin J → ℝ) (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) :
    jointMomentShapeLoss w m 0 x y α T = momentFitLoss w m α T := by simp [jointMomentShapeLoss_def]

@[simp, grind =]
theorem jointMomentShapeLoss_zero_points {n l : ℕ} (w m : Fin l → ℝ) (Q : ℝ)
    (x y : Fin 0 → ℝ) (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) :
    jointMomentShapeLoss w m Q x y α T = momentFitLoss w m α T := by simp [jointMomentShapeLoss_def]

/-- Nonnegativity of `jointMomentShapeLoss` whenever `∀ k, 0 ≤ w k` and `0 ≤ Q`. -/
theorem jointMomentShapeLoss_nonneg {n l J : ℕ} {w m : Fin l → ℝ} (hw : ∀ k, 0 ≤ w k)
    {Q : ℝ} (hQ : 0 ≤ Q) (x y : Fin J → ℝ) (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ jointMomentShapeLoss w m Q x y α T :=
  add_nonneg (momentFitLoss_nonneg hw α T) (mul_nonneg hQ (shapeFitPenalty_nonneg x y α T))

/-- **Unconstrained joint moment and CDF shape-fitting objective** obtained by composing
`jointMomentShapeLoss` with the general softmax-diagonal re-parametrization
$(\pi_\alpha, \pi_T)$. -/
noncomputable def unconstrainedJointMomentShapeLoss {n l J : ℕ} (w m : Fin l → ℝ) (Q : ℝ)
    (x y : Fin J → ℝ) (a γ : Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  jointMomentShapeLoss w m Q x y (piAlpha a γ Z) (piT a γ Z)

theorem unconstrainedJointMomentShapeLoss_def {n l J : ℕ} (w m : Fin l → ℝ) (Q : ℝ)
    (x y : Fin J → ℝ) (a γ : Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) :
    unconstrainedJointMomentShapeLoss w m Q x y a γ Z =
      jointMomentShapeLoss w m Q x y (piAlpha a γ Z) (piT a γ Z) := rfl

theorem unconstrainedJointMomentShapeLoss_eq_comp_piMap {n l J : ℕ} (w m : Fin l → ℝ) (Q : ℝ)
    (x y : Fin J → ℝ) (p : (Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) :
    unconstrainedJointMomentShapeLoss w m Q x y p.1 p.2.1 p.2.2 =
      jointMomentShapeLoss w m Q x y (piMap p).1 (piMap p).2 := rfl

/-- Explicit expanded summation formula for `unconstrainedJointMomentShapeLoss`. -/
theorem unconstrainedJointMomentShapeLoss_eq_sum {n l J : ℕ} (w m : Fin l → ℝ) (Q : ℝ)
    (x y : Fin J → ℝ) (a γ : Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) :
    unconstrainedJointMomentShapeLoss w m Q x y a γ Z =
      (∑ k : Fin l, w k * (phMatrixMoment (piAlpha a γ Z) (piT a γ Z) (k.val + 1) - m k) ^ 2) +
      Q * ∑ j : Fin J,
        ((1 - (piAlpha a γ Z ᵥ* NormedSpace.exp (x j • piT a γ Z)) ⬝ᵥ onesVec n) - y j) ^ 2 := by
  rw [unconstrainedJointMomentShapeLoss_def, jointMomentShapeLoss_def, momentFitLoss_def,
    shapeFitPenalty_def]

/-- **Measure-theoretic CDF bridge for `shapeFitPenalty`**: for any Markovian PH representation
`(α, T)` and nonnegative evaluation abscissas `0 ≤ x j`, `shapeFitPenalty` coincides with the
squared error of `ProbabilityTheory.cdf (phMeasure α T)`. -/
theorem IsMarkovianPH.shapeFitPenalty_eq_cdf {n J : ℕ} {α : Fin n → ℝ}
    {T : Matrix (Fin n) (Fin n) ℝ} (h : IsMarkovianPH α T) {x : Fin J → ℝ}
    (hx : ∀ j : Fin J, 0 ≤ x j) (y : Fin J → ℝ) :
    shapeFitPenalty x y α T =
      ∑ j : Fin J, (ProbabilityTheory.cdf (phMeasure α T) (x j) - y j) ^ 2 := by
  rw [shapeFitPenalty_def]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [h.cdf_phMeasure_of_nonneg (hx j)]

/-- For a Markovian PH representation `(α, T)` and `0 ≤ x j`, `shapeFitPenalty x y α T = 0` iff
`ProbabilityTheory.cdf (phMeasure α T) (x j) = y j` for all `j`. -/
theorem IsMarkovianPH.shapeFitPenalty_eq_zero_iff {n J : ℕ} {α : Fin n → ℝ}
    {T : Matrix (Fin n) (Fin n) ℝ} (h : IsMarkovianPH α T) {x : Fin J → ℝ}
    (hx : ∀ j : Fin J, 0 ≤ x j) (y : Fin J → ℝ) :
    shapeFitPenalty x y α T = 0 ↔
      ∀ j : Fin J, ProbabilityTheory.cdf (phMeasure α T) (x j) = y j := by
  rw [h.shapeFitPenalty_eq_cdf hx y, Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)]
  exact ⟨fun h0 j ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (h0 j (Finset.mem_univ j))),
    fun hy j _ ↦ by rw [hy j, sub_self, sq, mul_zero]⟩

/-- **Exact zero-loss characterization for `jointMomentShapeLoss`**: when `∀ k, 0 < w k`, `0 < Q`,
and `∀ j, 0 ≤ x j`, a Markovian PH representation `(α, T)` has zero joint loss iff it matches all
`l` target moments and all `J` target CDF values of `phMeasure α T`. -/
theorem IsMarkovianPH.jointMomentShapeLoss_eq_zero_iff {n l J : ℕ} {α : Fin n → ℝ}
    {T : Matrix (Fin n) (Fin n) ℝ} (h : IsMarkovianPH α T) {w m : Fin l → ℝ}
    (hw : ∀ k : Fin l, 0 < w k) {Q : ℝ} (hQ : 0 < Q) {x : Fin J → ℝ}
    (hx : ∀ j : Fin J, 0 ≤ x j) (y : Fin J → ℝ) :
    jointMomentShapeLoss w m Q x y α T = 0 ↔
      (∀ k : Fin l, phMatrixMoment α T (k.val + 1) = m k) ∧
      (∀ j : Fin J, ProbabilityTheory.cdf (phMeasure α T) (x j) = y j) := by
  rw [jointMomentShapeLoss_def]
  have hm_nn : 0 ≤ momentFitLoss w m α T := momentFitLoss_nonneg (fun k ↦ (hw k).le) α T
  have hs_nn : 0 ≤ Q * shapeFitPenalty x y α T :=
    mul_nonneg hQ.le (shapeFitPenalty_nonneg x y α T)
  have hsum_zero : momentFitLoss w m α T + Q * shapeFitPenalty x y α T = 0 ↔
      momentFitLoss w m α T = 0 ∧ shapeFitPenalty x y α T = 0 := by
    refine ⟨fun h0 ↦ ⟨by linarith, ?_⟩, fun ⟨h1, h2⟩ ↦ by rw [h1, h2, mul_zero, add_zero]⟩
    exact (mul_eq_zero.mp (by linarith : Q * shapeFitPenalty x y α T = 0)).resolve_left hQ.ne'
  rw [hsum_zero, momentFitLoss_eq_zero_iff hw, h.shapeFitPenalty_eq_zero_iff hx y]

private noncomputable def matToCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)
      map_add' := fun A B ↦ by ext v i; simp
      map_smul' := fun c A ↦ by ext v i; simp }

private theorem matToCLM_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    matToCLM n M v = M *ᵥ v := rfl

private theorem matToCLM_pow_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ∀ (m : ℕ) (v : Fin n → ℝ), ((matToCLM n M) ^ m) v = (M ^ m) *ᵥ v
  | 0, v => by simp
  | m + 1, v => by
      change ((matToCLM n M) ^ m) (matToCLM n M v) = (M ^ m * M) *ᵥ v
      rw [matToCLM_apply, matToCLM_pow_apply M m (M *ᵥ v), Matrix.mulVec_mulVec]

private theorem exp_apply_eq_clm_exp {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    NormedSpace.exp M i j = (NormedSpace.exp (matToCLM n M)) (Pi.single j 1) i := by
  let evalIJ : ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.apply ℝ (Fin n → ℝ) (Pi.single j 1))
  have hhas := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (matToCLM n M)).map
    evalIJ.toLinearMap.toAddMonoidHom evalIJ.continuous
  have hterm : ∀ m : ℕ,
      (evalIJ.toLinearMap.toAddMonoidHom ∘
        fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹) • (matToCLM n M) ^ m) m =
      ((m.factorial : ℝ)⁻¹) * (M ^ m) i j := fun m ↦ by
    change evalIJ (((m.factorial : ℝ)⁻¹) • (matToCLM n M) ^ m) = _
    rw [map_smul, smul_eq_mul]; congr 1
    change (((matToCLM n M) ^ m) (Pi.single j 1)) i = (M ^ m) i j
    rw [matToCLM_pow_apply, Matrix.mulVec_single_one]; rfl
  exact (exp_apply_eq_tsum M i j).trans
    ((tsum_congr fun m ↦ (hterm m).symm).trans hhas.tsum_eq)

private theorem contDiff_mat_entry {n : ℕ} (i j : Fin n) :
    ContDiff ℝ ⊤ (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A i j) := contDiff_apply_apply ℝ i j

private theorem contDiff_mat_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {Φ : E → Matrix (Fin n) (Fin n) ℝ} :
    ContDiff ℝ ⊤ Φ ↔ ∀ i j, ContDiff ℝ ⊤ (fun x ↦ Φ x i j) :=
  (contDiff_pi (𝕜 := ℝ) (F' := fun _ : Fin n ↦ Fin n → ℝ) (Φ := Φ)).trans
    (forall_congr' fun i ↦ contDiff_pi (𝕜 := ℝ) (F' := fun _ : Fin n ↦ ℝ) (Φ := fun x ↦ Φ x i))

/-- **Smoothness (`ContDiff ℝ ⊤`) of the scaled matrix exponential** `T ↦ NormedSpace.exp (t • T)`
on `Matrix (Fin n) (Fin n) ℝ` equipped with the elementwise norm. -/
theorem contDiff_exp_smul_matrix {n : ℕ} (t : ℝ) :
    ContDiff ℝ ⊤ (fun T : Matrix (Fin n) (Fin n) ℝ ↦ NormedSpace.exp (t • T)) := by
  refine contDiff_mat_iff.mpr fun i j ↦ ?_
  let evalIJ : ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.apply ℝ (Fin n → ℝ) (Pi.single j 1))
  have hexp_clm : ContDiff ℝ ⊤
      (NormedSpace.exp : ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) :=
    contDiff_iff_contDiffAt.mpr fun L ↦ (NormedSpace.exp_analytic (𝕂 := ℝ) L).contDiffAt
  have heq : (fun T : Matrix (Fin n) (Fin n) ℝ ↦ NormedSpace.exp (t • T) i j) =
      fun T ↦ evalIJ (NormedSpace.exp (matToCLM n (t • T))) :=
    funext fun T ↦ exp_apply_eq_clm_exp (t • T) i j
  rw [heq]
  exact evalIJ.contDiff.comp
    (hexp_clm.comp ((matToCLM n).contDiff.comp (contDiff_id.const_smul t)))

/-- **Smoothness (`ContDiff ℝ ⊤`) of the phase-type survival core**
`(α, T) ↦ (α ᵥ* NormedSpace.exp (t • T)) ⬝ᵥ onesVec n` on the entire ambient space. -/
theorem contDiff_phSurvival_core {n : ℕ} (t : ℝ) :
    ContDiff ℝ ⊤ (fun q : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦
      (q.1 ᵥ* NormedSpace.exp (t • q.2)) ⬝ᵥ onesVec n) := by
  have hexp : ContDiff ℝ ⊤
      (fun q : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦ NormedSpace.exp (t • q.2)) :=
    (contDiff_exp_smul_matrix t).comp contDiff_snd
  have heq : (fun q : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦
        (q.1 ᵥ* NormedSpace.exp (t • q.2)) ⬝ᵥ onesVec n) =
      fun q : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦
        ∑ j : Fin n, (∑ k : Fin n, q.1 k * NormedSpace.exp (t • q.2) k j) * onesVec n j := rfl
  rw [heq]
  refine ContDiff.sum fun j _ ↦ (ContDiff.sum fun k _ ↦ ?_).mul contDiff_const
  exact ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) k).comp contDiff_fst).mul
    ((contDiff_mat_entry k j).comp hexp)

/-- `shapeFitPenalty x y` is smooth (`ContDiff ℝ ⊤`) everywhere on
`(Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ`. -/
theorem contDiff_shapeFitPenalty {n J : ℕ} (x y : Fin J → ℝ) :
    ContDiff ℝ ⊤
      (fun q : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦ shapeFitPenalty x y q.1 q.2) := by
  have heq : (fun q : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦ shapeFitPenalty x y q.1 q.2) =
      fun q ↦ ∑ j : Fin J, ((1 - (q.1 ᵥ* NormedSpace.exp (x j • q.2)) ⬝ᵥ onesVec n) - y j) ^ 2 :=
    funext fun q ↦ shapeFitPenalty_def x y q.1 q.2
  rw [heq]
  exact ContDiff.sum fun j _ ↦
    ((contDiff_const.sub (contDiff_phSurvival_core (x j))).sub contDiff_const).pow 2

/-- At every `q = (α, T)` with `T.det ≠ 0`, `jointMomentShapeLoss w m Q x y` is `ContDiffAt ℝ ⊤`. -/
theorem contDiffAt_jointMomentShapeLoss {n l J : ℕ} (w m : Fin l → ℝ) (Q : ℝ)
    (x y : Fin J → ℝ) {q : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ} (hT : q.2.det ≠ 0) :
    ContDiffAt ℝ ⊤
      (fun r : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦
        jointMomentShapeLoss w m Q x y r.1 r.2) q := by
  have heq : (fun r : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦
        jointMomentShapeLoss w m Q x y r.1 r.2) =
      fun r ↦ momentFitLoss w m r.1 r.2 + Q * shapeFitPenalty x y r.1 r.2 :=
    funext fun r ↦ jointMomentShapeLoss_def w m Q x y r.1 r.2
  rw [heq]
  exact (contDiffAt_momentFitLoss w m hT).add
    (contDiffAt_const.mul (contDiff_shapeFitPenalty x y).contDiffAt)

/-- At every `q = (α, T)` with `T.det ≠ 0`, `jointMomentShapeLoss w m Q x y` is Fréchet
differentiable. -/
theorem differentiableAt_jointMomentShapeLoss {n l J : ℕ} (w m : Fin l → ℝ) (Q : ℝ)
    (x y : Fin J → ℝ) {q : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ} (hT : q.2.det ≠ 0) :
    DifferentiableAt ℝ
      (fun r : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦
        jointMomentShapeLoss w m Q x y r.1 r.2) q :=
  (contDiffAt_jointMomentShapeLoss w m Q x y hT).differentiableAt (by simp)

/-- `unconstrainedJointMomentShapeLoss` is smooth (`ContDiffOn ℝ ⊤`) on `generalParamDomain n`. -/
theorem contDiffOn_unconstrainedJointMomentShapeLoss {n l J : ℕ} (w m : Fin l → ℝ) (Q : ℝ)
    (x y : Fin J → ℝ) :
    ContDiffOn ℝ ⊤
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦
        unconstrainedJointMomentShapeLoss w m Q x y p.1 p.2.1 p.2.2)
      (generalParamDomain n) := fun p hp ↦
  ((contDiffAt_jointMomentShapeLoss w m Q x y
    (det_piT_ne_zero p.1 p.2.2 (mem_generalParamDomain_iff.mp hp))).comp p
    contDiff_piMap.contDiffAt).contDiffWithinAt

/-- `unconstrainedJointMomentShapeLoss` is Fréchet differentiable on `generalParamDomain n`. -/
theorem differentiableOn_unconstrainedJointMomentShapeLoss {n l J : ℕ} (w m : Fin l → ℝ) (Q : ℝ)
    (x y : Fin J → ℝ) :
    DifferentiableOn ℝ
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦
        unconstrainedJointMomentShapeLoss w m Q x y p.1 p.2.1 p.2.2)
      (generalParamDomain n) :=
  (contDiffOn_unconstrainedJointMomentShapeLoss w m Q x y).differentiableOn (by simp)

/-- Pointwise Fréchet differentiability of `unconstrainedGeneralMomentLoss` at every
`p ∈ generalParamDomain n`. -/
theorem differentiableAt_unconstrainedGeneralMomentLoss {n l : ℕ} (w m : Fin l → ℝ)
    {p : (Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ} (hp : p ∈ generalParamDomain n) :
    DifferentiableAt ℝ
      (fun r : (Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦
        unconstrainedGeneralMomentLoss w m r.1 r.2.1 r.2.2) p :=
  (differentiableOn_unconstrainedGeneralMomentLoss w m).differentiableAt
    ((isOpen_generalParamDomain n).mem_nhds hp)

/-- Pointwise Fréchet differentiability of `unconstrainedJointMomentShapeLoss` at every
`p ∈ generalParamDomain n`. -/
theorem differentiableAt_unconstrainedJointMomentShapeLoss {n l J : ℕ} (w m : Fin l → ℝ) (Q : ℝ)
    (x y : Fin J → ℝ) {p : (Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ}
    (hp : p ∈ generalParamDomain n) :
    DifferentiableAt ℝ
      (fun r : (Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦
        unconstrainedJointMomentShapeLoss w m Q x y r.1 r.2.1 r.2.2) p :=
  (differentiableOn_unconstrainedJointMomentShapeLoss w m Q x y).differentiableAt
    ((isOpen_generalParamDomain n).mem_nhds hp)

/-- **Reduction of `jointMomentShapeLoss` to `generalPropertyLoss` on `Fin (l + J)`**: combining
the `l` raw moments and `J` CDF evaluation points via `Fin.addCases` expresses the joint objective
as a special case of general differentiable property matching. -/
theorem generalPropertyLoss_jointMomentShape {n l J : ℕ} (w m : Fin l → ℝ) (Q : ℝ)
    (x y : Fin J → ℝ) (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) :
    generalPropertyLoss (Fin.addCases w (fun _ : Fin J ↦ Q)) (Fin.addCases m y)
        (Fin.addCases (fun k α' T' ↦ phMatrixMoment α' T' (k.val + 1))
          (fun j α' T' ↦ 1 - (α' ᵥ* NormedSpace.exp (x j • T')) ⬝ᵥ onesVec n)) α T =
      jointMomentShapeLoss w m Q x y α T := by
  rw [generalPropertyLoss_def, Fin.sum_univ_add, jointMomentShapeLoss_def, momentFitLoss_def,
    shapeFitPenalty_def, Finset.mul_sum]
  simp only [Fin.addCases_left, Fin.addCases_right]

/-- **Unconstrained vs. constrained infimum equality for joint moment and CDF shape fitting**: for
`0 < n`, `∀ k, 0 ≤ w k`, and `0 ≤ Q`, minimizing `unconstrainedJointMomentShapeLoss` over
`generalParamDomain n` achieves the exact same infimum as minimizing `jointMomentShapeLoss` over
all Markovian PH representations `{q | IsMarkovianPH q.1 q.2}`. -/
theorem sInf_unconstrainedJointMomentShapeLoss_eq {n l J : ℕ} (hn : 0 < n)
    {w : Fin l → ℝ} (hw : ∀ k, 0 ≤ w k) (m : Fin l → ℝ) {Q : ℝ} (hQ : 0 ≤ Q)
    (x y : Fin J → ℝ) :
    sInf ((fun p : (Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦
          unconstrainedJointMomentShapeLoss w m Q x y p.1 p.2.1 p.2.2) ''
        generalParamDomain n) =
      sInf ((fun q : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦
          jointMomentShapeLoss w m Q x y q.1 q.2) ''
        {q : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ | IsMarkovianPH q.1 q.2}) := by
  let wJ : Fin (l + J) → ℝ := Fin.addCases w (fun _ : Fin J ↦ Q)
  let gJ : Fin (l + J) → ℝ := Fin.addCases m y
  let fJ : Fin (l + J) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ → ℝ :=
    Fin.addCases (fun k α' T' ↦ phMatrixMoment α' T' (k.val + 1))
      (fun j α' T' ↦ 1 - (α' ᵥ* NormedSpace.exp (x j • T')) ⬝ᵥ onesVec n)
  have hwJ : ∀ idx : Fin (l + J), 0 ≤ wJ idx := fun idx ↦
    Fin.addCases (m := l) (n := J) (motive := fun idx ↦ 0 ≤ wJ idx)
      (fun k ↦ by simpa [wJ] using hw k) (fun _ ↦ by simpa [wJ] using hQ) idx
  have hfJ : ∀ (idx : Fin (l + J)) (q : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ),
      IsMarkovianPH q.1 q.2 → ContinuousAt (fun r ↦ fJ idx r.1 r.2) q := by
    intro idx q hq
    refine Fin.addCases (m := l) (n := J) (fun k ↦ ?_) (fun j ↦ ?_) idx
    · have heq : (fun r : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦ fJ (Fin.castAdd J k) r.1 r.2) =
          fun r ↦ phMatrixMoment r.1 r.2 (k.val + 1) := funext fun _ ↦ by simp [fJ]
      rw [heq]
      exact (contDiffAt_phMatrixMoment hq.isSubgenerator.det_ne_zero (k.val + 1)).continuousAt
    · have heq : (fun r : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦ fJ (Fin.natAdd l j) r.1 r.2) =
          fun r ↦ 1 - (r.1 ᵥ* NormedSpace.exp (x j • r.2)) ⬝ᵥ onesVec n :=
        funext fun _ ↦ by simp [fJ]
      rw [heq]
      exact (contDiff_const.sub (contDiff_phSurvival_core (x j))).continuous.continuousAt
  have h := sInf_unconstrainedGeneralPropertyLoss_eq hn hwJ gJ hfJ
  have hL : (fun p : (Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦
        unconstrainedGeneralPropertyLoss wJ gJ fJ p.1 p.2.1 p.2.2) =
      fun p ↦ unconstrainedJointMomentShapeLoss w m Q x y p.1 p.2.1 p.2.2 := funext fun p ↦ by
    rw [unconstrainedGeneralPropertyLoss_def, unconstrainedJointMomentShapeLoss_def]
    exact generalPropertyLoss_jointMomentShape w m Q x y _ _
  have hR : (fun q : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦
        generalPropertyLoss wJ gJ fJ q.1 q.2) =
      fun q ↦ jointMomentShapeLoss w m Q x y q.1 q.2 :=
    funext fun q ↦ generalPropertyLoss_jointMomentShape w m Q x y q.1 q.2
  rwa [hL, hR] at h

/-- **Phase-order monotonicity of optimal `jointMomentShapeLoss`**: for `0 < n`, `0 ≤ w k`,
`0 ≤ Q`, and `0 ≤ x j`, increasing the phase order from `n` to `n + 1` can only decrease or
preserve the constrained joint moment-shape infimum via `PH(n) ↪ PH(n + 1)`. -/
theorem sInf_jointMomentShapeLoss_succ_le {n l J : ℕ} (hn : 0 < n)
    {w : Fin l → ℝ} (hw : ∀ k, 0 ≤ w k) (m : Fin l → ℝ) {Q : ℝ} (hQ : 0 ≤ Q)
    {x : Fin J → ℝ} (hx : ∀ j, 0 ≤ x j) (y : Fin J → ℝ) :
    sInf ((fun q : (Fin (n + 1) → ℝ) × Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ ↦
          jointMomentShapeLoss w m Q x y q.1 q.2) '' {q | IsMarkovianPH q.1 q.2}) ≤
      sInf ((fun q : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦
          jointMomentShapeLoss w m Q x y q.1 q.2) '' {q | IsMarkovianPH q.1 q.2}) := by
  have hne : ((fun q : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦
        jointMomentShapeLoss w m Q x y q.1 q.2) '' {q | IsMarkovianPH q.1 q.2}).Nonempty := by
    obtain ⟨p, hp⟩ := generalParamDomain_nonempty n
    exact ⟨_, ⟨piMap p, isMarkovianPH_piMap_of_mem_generalParamDomain hn hp, rfl⟩⟩
  have hbdd : BddBelow ((fun q : (Fin (n + 1) → ℝ) × Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ ↦
        jointMomentShapeLoss w m Q x y q.1 q.2) '' {q | IsMarkovianPH q.1 q.2}) :=
    ⟨0, by rintro _ ⟨q, -, rfl⟩; exact jointMomentShapeLoss_nonneg hw hQ x y q.1 q.2⟩
  refine le_csInf hne ?_
  rintro _ ⟨⟨α, T⟩, hph, rfl⟩
  have hpad : jointMomentShapeLoss w m Q x y (padAlpha α) (padSubgenerator T) =
      jointMomentShapeLoss w m Q x y α T := by
    rw [jointMomentShapeLoss_def, jointMomentShapeLoss_def, momentFitLoss_def, momentFitLoss_def,
      hph.pad.shapeFitPenalty_eq_cdf hx y, hph.shapeFitPenalty_eq_cdf hx y]
    congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [hph.phMatrixMoment_pad]
    · congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [phMeasure_pad]
  dsimp only; rw [← hpad]
  exact csInf_le hbdd ⟨(padAlpha α, padSubgenerator T), hph.pad, rfl⟩

end JointMomentShapeFitting

/-! ### 2. MAPE, Fit Accuracy, Success Rate, and Early-Stopping Certification -/

section EvaluationMetrics

/-- **Individual-moment Mean Absolute Percentage Error (MAPE)**:
$\mathrm{MAPE}(m, \hat{m}) = |\frac{m - \hat{m}}{m}| \times 100$. -/
noncomputable def momentMAPE (target obtained : ℝ) : ℝ :=
  |(target - obtained) / target| * 100

theorem momentMAPE_def (target obtained : ℝ) :
    momentMAPE target obtained = |(target - obtained) / target| * 100 := rfl

/-- `momentMAPE` is always nonnegative. -/
theorem momentMAPE_nonneg (target obtained : ℝ) : 0 ≤ momentMAPE target obtained :=
  mul_nonneg (abs_nonneg _) (by norm_num)

@[simp, grind =]
theorem momentMAPE_self (target : ℝ) : momentMAPE target target = 0 := by simp [momentMAPE_def]

/-- For nonzero target `target ≠ 0`, `momentMAPE target obtained = 0` iff `obtained = target`. -/
theorem momentMAPE_eq_zero_iff {target obtained : ℝ} (ht : target ≠ 0) :
    momentMAPE target obtained = 0 ↔ obtained = target := by
  rw [momentMAPE_def, mul_eq_zero, or_iff_left (by norm_num : (100 : ℝ) ≠ 0), abs_eq_zero,
    div_eq_zero_iff, or_iff_left ht, sub_eq_zero, eq_comm]

/-- **Scale invariance of `momentMAPE`**: rescaling both `target` and `obtained` by any nonzero
factor `c ≠ 0` leaves `momentMAPE` unchanged. -/
theorem momentMAPE_mul_left {c : ℝ} (hc : c ≠ 0) (target obtained : ℝ) :
    momentMAPE (c * target) (c * obtained) = momentMAPE target obtained := by
  rw [momentMAPE_def, momentMAPE_def, ← mul_sub, mul_div_mul_left _ _ hc]

/-- **Instance accuracy predicate** $\max_{i < M} \mathrm{MAPE}(m_i, \hat{m}_i) \le \eta$: all `M`
fitted moments lie within relative percentage threshold `η`. -/
def IsAccurateFit {M : ℕ} (m mHat : Fin M → ℝ) (η : ℝ) : Prop :=
  ∀ i : Fin M, momentMAPE (m i) (mHat i) ≤ η

theorem isAccurateFit_def {M : ℕ} (m mHat : Fin M → ℝ) (η : ℝ) :
    IsAccurateFit m mHat η ↔ ∀ i : Fin M, momentMAPE (m i) (mHat i) ≤ η := Iff.rfl

@[simp, grind =]
theorem isAccurateFit_iff {M : ℕ} {m mHat : Fin M → ℝ} {η : ℝ} :
    IsAccurateFit m mHat η ↔ ∀ i : Fin M, momentMAPE (m i) (mHat i) ≤ η := Iff.rfl

/-- Exact moment recovery satisfies `IsAccurateFit m m η` for every `0 ≤ η`. -/
theorem isAccurateFit_self {M : ℕ} (m : Fin M → ℝ) {η : ℝ} (hη : 0 ≤ η) :
    IsAccurateFit m m η := fun i ↦ by rw [momentMAPE_self]; exact hη

/-- Monotonicity of `IsAccurateFit` with respect to the error tolerance `η`. -/
theorem IsAccurateFit.mono_threshold {M : ℕ} {m mHat : Fin M → ℝ} {η₁ η₂ : ℝ}
    (h : IsAccurateFit m mHat η₁) (hη : η₁ ≤ η₂) : IsAccurateFit m mHat η₂ :=
  fun i ↦ (h i).trans hη

/-- **Equivalence with finite maximum (`Finset.sup'`)**: for `0 < M`, `IsAccurateFit m mHat η` holds
iff the maximum individual-moment MAPE over `Fin M` is at most `η`. -/
theorem isAccurateFit_iff_sup'_le {M : ℕ} (hM : 0 < M) (m mHat : Fin M → ℝ) (η : ℝ) :
    IsAccurateFit m mHat η ↔
      (Finset.univ : Finset (Fin M)).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩)
        (fun i ↦ momentMAPE (m i) (mHat i)) ≤ η := by
  rw [Finset.sup'_le_iff, isAccurateFit_iff]
  exact ⟨fun h i _ ↦ h i, fun h i ↦ h i (Finset.mem_univ i)⟩

/-- **Prefix moment restriction**: if a fit is `η`-accurate on `M₂` moments and `M₁ ≤ M₂`, then it
is `η`-accurate on the first `M₁` moments. -/
theorem isAccurateFit_take {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) {m mHat : Fin M₂ → ℝ} {η : ℝ}
    (hacc : IsAccurateFit m mHat η) :
    IsAccurateFit (fun i : Fin M₁ ↦ m (Fin.castLE h i))
      (fun i : Fin M₁ ↦ mHat (Fin.castLE h i)) η := fun i ↦ hacc (Fin.castLE h i)

/-- **Dataset success rate $[\%]$**: percentage of the `S` benchmark instances whose `M` fitted
moments satisfy `IsAccurateFit` at tolerance `η`. -/
noncomputable def successRate {S M : ℕ} (m mHat : Fin S → Fin M → ℝ) (η : ℝ) : ℝ := by
  classical
  exact 100 *
    (((Finset.univ.filter fun j : Fin S ↦ IsAccurateFit (m j) (mHat j) η).card : ℝ) / (S : ℝ))

/-- Definitional expansion of `successRate` independent of the `DecidablePred` witness. -/
theorem successRate_def {S M : ℕ} (m mHat : Fin S → Fin M → ℝ) (η : ℝ)
    [DecidablePred fun j : Fin S ↦ IsAccurateFit (m j) (mHat j) η] :
    successRate m mHat η =
      100 * (((Finset.univ.filter fun j : Fin S ↦ IsAccurateFit (m j) (mHat j) η).card : ℝ) /
        (S : ℝ)) := by
  unfold successRate
  have hfilt :
      @Finset.filter (Fin S) (fun j ↦ IsAccurateFit (m j) (mHat j) η)
        (Classical.decPred _) Finset.univ =
      Finset.univ.filter (fun j ↦ IsAccurateFit (m j) (mHat j) η) :=
    Finset.filter_congr_decidable Finset.univ _ _
  exact congrArg (fun s : Finset (Fin S) ↦ 100 * ((s.card : ℝ) / (S : ℝ))) hfilt

@[simp, grind =]
theorem successRate_zero_instances {M : ℕ} (m mHat : Fin 0 → Fin M → ℝ) (η : ℝ) :
    successRate m mHat η = 0 := by classical rw [successRate_def]; simp

/-- Nonnegativity of `successRate` for all `S, M` and thresholds `η`. -/
theorem successRate_nonneg {S M : ℕ} (m mHat : Fin S → Fin M → ℝ) (η : ℝ) :
    0 ≤ successRate m mHat η := by classical rw [successRate_def]; positivity

/-- Upper bound `successRate m mHat η ≤ 100` for all `S, M` and thresholds `η`. -/
theorem successRate_le_hundred {S M : ℕ} (m mHat : Fin S → Fin M → ℝ) (η : ℝ) :
    successRate m mHat η ≤ 100 := by
  classical
  rw [successRate_def]
  rcases Nat.eq_zero_or_pos S with rfl | hS
  · simp
  · have hcard :
        ((Finset.univ.filter fun j : Fin S ↦ IsAccurateFit (m j) (mHat j) η).card : ℝ) ≤ S := by
      exact_mod_cast
        (Finset.card_filter_le (Finset.univ : Finset (Fin S)) _).trans_eq (Fintype.card_fin S)
    have hdiv :
        ((Finset.univ.filter fun j : Fin S ↦ IsAccurateFit (m j) (mHat j) η).card : ℝ) /
          (S : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr hS)).mpr hcard
    linarith

/-- For a nonempty dataset (`0 < S`), `successRate m mHat η = 100` iff every instance `j : Fin S` is
`η`-accurate. -/
theorem successRate_eq_hundred_iff {S M : ℕ} (hS : 0 < S) (m mHat : Fin S → Fin M → ℝ) (η : ℝ) :
    successRate m mHat η = 100 ↔ ∀ j : Fin S, IsAccurateFit (m j) (mHat j) η := by
  classical
  rw [successRate_def]
  have hS_ne : (S : ℝ) ≠ 0 := (Nat.cast_pos.mpr hS).ne'
  refine ⟨fun h j ↦ ?_, fun hall ↦ ?_⟩
  · have hdiv : ((Finset.univ.filter fun i : Fin S ↦ IsAccurateFit (m i) (mHat i) η).card : ℝ) /
        (S : ℝ) = 1 := by linarith
    have hcard : (Finset.univ.filter fun i : Fin S ↦ IsAccurateFit (m i) (mHat i) η).card =
        (Finset.univ : Finset (Fin S)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact_mod_cast (div_eq_one_iff_eq hS_ne).mp hdiv
    have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard.ge
    have hj : j ∈ Finset.univ.filter fun i : Fin S ↦ IsAccurateFit (m i) (mHat i) η := by
      rw [heq]; exact Finset.mem_univ j
    exact (Finset.mem_filter.mp hj).2
  · have hfilt : (Finset.univ.filter fun j : Fin S ↦ IsAccurateFit (m j) (mHat j) η) =
        Finset.univ := Finset.filter_eq_self.mpr fun j _ ↦ hall j
    rw [hfilt, Finset.card_univ, Fintype.card_fin, div_self hS_ne, mul_one]

/-- `successRate m mHat η = 0` iff no instance in `Fin S` is `η`-accurate. -/
theorem successRate_eq_zero_iff {S M : ℕ} (m mHat : Fin S → Fin M → ℝ) (η : ℝ) :
    successRate m mHat η = 0 ↔ ∀ j : Fin S, ¬ IsAccurateFit (m j) (mHat j) η := by
  classical
  rw [successRate_def]
  rcases Nat.eq_zero_or_pos S with rfl | hS
  · simp
  · rw [mul_eq_zero, or_iff_right (by norm_num : (100 : ℝ) ≠ 0), div_eq_zero_iff,
      or_iff_left (Nat.cast_pos.mpr hS).ne', Nat.cast_eq_zero, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    exact ⟨fun h j ↦ h (Finset.mem_univ j), fun h j _ ↦ h j⟩

/-- **Threshold monotonicity of `successRate`**: relaxing the MAPE threshold `η₁ ≤ η₂` never
decreases `successRate`. -/
theorem successRate_mono_threshold {S M : ℕ} (m mHat : Fin S → Fin M → ℝ)
    {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) : successRate m mHat η₁ ≤ successRate m mHat η₂ := by
  classical
  rw [successRate_def, successRate_def]
  have hsub : (Finset.univ.filter fun j : Fin S ↦ IsAccurateFit (m j) (mHat j) η₁) ⊆
      Finset.univ.filter fun j : Fin S ↦ IsAccurateFit (m j) (mHat j) η₂ :=
    fun j hj ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.mono_threshold hη⟩
  have hcard : ((Finset.univ.filter fun j : Fin S ↦ IsAccurateFit (m j) (mHat j) η₁).card : ℝ) ≤
      ((Finset.univ.filter fun j : Fin S ↦ IsAccurateFit (m j) (mHat j) η₂).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcard (Nat.cast_nonneg S))
    (by norm_num)

/-- **Moment-count antitonicity of `successRate`**: when `M₁ ≤ M₂`, the success rate of fitting all
`M₂` moments is bounded above by the success rate of fitting the first `M₁` moments. -/
theorem successRate_antitone_moments {S M₁ M₂ : ℕ} (h : M₁ ≤ M₂)
    (m mHat : Fin S → Fin M₂ → ℝ) (η : ℝ) :
    successRate m mHat η ≤
      successRate (fun j i ↦ m j (Fin.castLE h i)) (fun j i ↦ mHat j (Fin.castLE h i)) η := by
  classical
  rw [successRate_def, successRate_def]
  have hsub : (Finset.univ.filter fun j : Fin S ↦ IsAccurateFit (m j) (mHat j) η) ⊆
      Finset.univ.filter fun j : Fin S ↦
        IsAccurateFit (fun i ↦ m j (Fin.castLE h i)) (fun i ↦ mHat j (Fin.castLE h i)) η :=
    fun j hj ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ j, isAccurateFit_take h (Finset.mem_filter.mp hj).2⟩
  have hcard : ((Finset.univ.filter fun j : Fin S ↦ IsAccurateFit (m j) (mHat j) η).card : ℝ) ≤
      ((Finset.univ.filter fun j : Fin S ↦
        IsAccurateFit (fun i ↦ m j (Fin.castLE h i))
          (fun i ↦ mHat j (Fin.castLE h i)) η).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcard (Nat.cast_nonneg S))
    (by norm_num)

/-- **Relative-weight loss to MAPE certification**: if `∀ k, m k ≠ 0`, `0 ≤ η`, and the
`relativeSqWeights m` moment-fitting loss is at most `(η / 100) ^ 2`, then `(α, T)` achieves
`IsAccurateFit` at tolerance `η`. -/
theorem isAccurateFit_of_momentFitLoss_relativeSqWeights_le {n l : ℕ} {m : Fin l → ℝ}
    (hm : ∀ k : Fin l, m k ≠ 0) {η : ℝ} (hη : 0 ≤ η) {α : Fin n → ℝ}
    {T : Matrix (Fin n) (Fin n) ℝ}
    (hloss : momentFitLoss (relativeSqWeights m) m α T ≤ (η / 100) ^ 2) :
    IsAccurateFit m (fun k ↦ phMatrixMoment α T (k.val + 1)) η := by
  intro k
  have hsingle : relativeSqWeights m k * (phMatrixMoment α T (k.val + 1) - m k) ^ 2 ≤
      momentFitLoss (relativeSqWeights m) m α T := by
    rw [momentFitLoss_def]
    exact Finset.single_le_sum
      (f := fun i : Fin l ↦ relativeSqWeights m i * (phMatrixMoment α T (i.val + 1) - m i) ^ 2)
      (fun i _ ↦ mul_nonneg (relativeSqWeights_pos (hm i)).le (sq_nonneg _)) (Finset.mem_univ k)
  have hsq_eq : relativeSqWeights m k * (phMatrixMoment α T (k.val + 1) - m k) ^ 2 =
      |((m k - phMatrixMoment α T (k.val + 1)) / m k)| ^ 2 := by
    rw [sq_abs, relativeSqWeights_apply, div_eq_mul_inv]; ring
  have hsq_le : |((m k - phMatrixMoment α T (k.val + 1)) / m k)| ^ 2 ≤ (η / 100) ^ 2 :=
    hsq_eq ▸ hsingle.trans hloss
  have habs_le : |((m k - phMatrixMoment α T (k.val + 1)) / m k)| ≤ η / 100 := by
    nlinarith [abs_nonneg ((m k - phMatrixMoment α T (k.val + 1)) / m k)]
  rw [momentMAPE_def]; linarith

/-- **Early-stopping accuracy certification ($\epsilon = 10^{-9} \implies \eta = 0.2\%$)**: when all
target moments are strictly positive and the `relativeSqWeights m` moment loss falls below
`10⁻¹ ^ 9`, every moment has MAPE at most `1 / 5` (`0.2%`, since `(0.2 / 100)^2 = 4 × 10^{-6} >
10^{-9}`). -/
theorem isAccurateFit_of_earlyStopping_momentFitLoss {n l : ℕ} {m : Fin l → ℝ}
    (hm : ∀ k : Fin l, 0 < m k) {α : Fin n → ℝ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hstop : momentFitLoss (relativeSqWeights m) m α T < (10 : ℝ)⁻¹ ^ 9) :
    IsAccurateFit m (fun k ↦ phMatrixMoment α T (k.val + 1)) (1 / 5) :=
  isAccurateFit_of_momentFitLoss_relativeSqWeights_le (fun k ↦ (hm k).ne') (by norm_num)
    (hstop.le.trans (by norm_num : (10 : ℝ)⁻¹ ^ 9 ≤ ((1 / 5 : ℝ) / 100) ^ 2))

/-- **Unconstrained general early-stopping certification**: `unconstrainedGeneralMomentLoss` below
`10⁻¹ ^ 9` certifies `0.2%` moment accuracy (`η = 1 / 5`) for `(piAlpha a γ Z, piT a γ Z)`. -/
theorem isAccurateFit_of_earlyStopping_unconstrainedGeneral {n l : ℕ} {m : Fin l → ℝ}
    (hm : ∀ k : Fin l, 0 < m k) {a γ : Fin n → ℝ} {Z : Matrix (Fin n) (Fin n) ℝ}
    (hstop : unconstrainedGeneralMomentLoss (relativeSqWeights m) m a γ Z < (10 : ℝ)⁻¹ ^ 9) :
    IsAccurateFit m (fun k ↦ phMatrixMoment (piAlpha a γ Z) (piT a γ Z) (k.val + 1)) (1 / 5) := by
  rw [unconstrainedGeneralMomentLoss_def] at hstop
  exact isAccurateFit_of_earlyStopping_momentFitLoss hm hstop

/-- **Unconstrained Coxian early-stopping certification**: `unconstrainedCoxianMomentLoss` below
`10⁻¹ ^ 9` certifies `0.2%` moment accuracy (`η = 1 / 5`) for `coxianMoment (phiLambda γ u)
(phiP γ u)`. -/
theorem isAccurateFit_of_earlyStopping_unconstrainedCoxian {n l : ℕ} {m : Fin l → ℝ}
    (hm : ∀ k : Fin l, 0 < m k) {γ : Fin n → ℝ} {u : Fin (n - 1) → ℝ}
    (hstop : unconstrainedCoxianMomentLoss (relativeSqWeights m) m γ u < (10 : ℝ)⁻¹ ^ 9) :
    IsAccurateFit m (fun k ↦ coxianMoment (phiLambda γ u) (phiP γ u) (k.val + 1)) (1 / 5) := by
  rw [unconstrainedCoxianMomentLoss_eq_momentFitLoss] at hstop
  simpa only [coxianMoment_def] using isAccurateFit_of_earlyStopping_momentFitLoss hm hstop

end EvaluationMetrics

/-! ### 3. Queue-Length Accumulated Error, Total Variation, and 1-Wasserstein Distance -/

section QueueLengthError

/-- A function `p : ℕ → ℝ` is a **probability mass function on `ℕ`** if its values are nonnegative
and sum to `1` (`HasSum p 1`). -/
def IsNatPMF (p : ℕ → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ HasSum p 1

theorem isNatPMF_def (p : ℕ → ℝ) : IsNatPMF p ↔ (∀ i, 0 ≤ p i) ∧ HasSum p 1 := Iff.rfl

@[simp, grind =]
theorem isNatPMF_iff {p : ℕ → ℝ} : IsNatPMF p ↔ (∀ i, 0 ≤ p i) ∧ HasSum p 1 := Iff.rfl

theorem IsNatPMF.nonneg {p : ℕ → ℝ} (hp : IsNatPMF p) (i : ℕ) : 0 ≤ p i := hp.1 i
theorem IsNatPMF.hasSum {p : ℕ → ℝ} (hp : IsNatPMF p) : HasSum p 1 := hp.2
theorem IsNatPMF.summable {p : ℕ → ℝ} (hp : IsNatPMF p) : Summable p := hp.2.summable
theorem IsNatPMF.tsum_eq_one {p : ℕ → ℝ} (hp : IsNatPMF p) : ∑' i : ℕ, p i = 1 := hp.2.tsum_eq

/-- Partial sums of `IsNatPMF p` over any finite subset `s : Finset ℕ` are at most `1`. -/
theorem IsNatPMF.sum_le_one {p : ℕ → ℝ} (hp : IsNatPMF p) (s : Finset ℕ) : ∑ i ∈ s, p i ≤ 1 := by
  rw [← hp.tsum_eq_one]; exact hp.summable.sum_le_tsum s fun i _ ↦ hp.nonneg i

/-- Every mass `p i` of `IsNatPMF p` is bounded above by `1`. -/
theorem IsNatPMF.le_one {p : ℕ → ℝ} (hp : IsNatPMF p) (i : ℕ) : p i ≤ 1 := by
  simpa using hp.sum_le_one {i}

/-- **Queue-length accumulated absolute error** $\sum_{i=0}^j |p_i - \hat{p}_i|$ up to customer
count `j`. -/
noncomputable def accumulatedError (p pHat : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (j + 1), |p i - pHat i|

theorem accumulatedError_def (p pHat : ℕ → ℝ) (j : ℕ) :
    accumulatedError p pHat j = ∑ i ∈ Finset.range (j + 1), |p i - pHat i| := rfl

@[simp, grind =]
theorem accumulatedError_zero (p pHat : ℕ → ℝ) : accumulatedError p pHat 0 = |p 0 - pHat 0| := by
  simp [accumulatedError_def]

theorem accumulatedError_succ (p pHat : ℕ → ℝ) (j : ℕ) :
    accumulatedError p pHat (j + 1) = accumulatedError p pHat j + |p (j + 1) - pHat (j + 1)| :=
  Finset.sum_range_succ _ (j + 1)

theorem accumulatedError_nonneg (p pHat : ℕ → ℝ) (j : ℕ) : 0 ≤ accumulatedError p pHat j :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- `accumulatedError p pHat` is monotone in the truncation index `j`. -/
theorem accumulatedError_mono (p pHat : ℕ → ℝ) : Monotone (accumulatedError p pHat) :=
  fun _ _ hij ↦ Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.add_le_add_right hij 1)) fun _ _ _ ↦ abs_nonneg _

/-- **Discrete $\ell^1$ distance** (twice total variation distance) $\sum_{i=0}^\infty
|p_i - \hat{p}_i|$ on `ℕ`. -/
noncomputable def natL1Dist (p pHat : ℕ → ℝ) : ℝ := ∑' i : ℕ, |p i - pHat i|

theorem natL1Dist_def (p pHat : ℕ → ℝ) : natL1Dist p pHat = ∑' i : ℕ, |p i - pHat i| := rfl

theorem natL1Dist_nonneg (p pHat : ℕ → ℝ) : 0 ≤ natL1Dist p pHat := tsum_nonneg fun _ ↦ abs_nonneg _

theorem natL1Dist_comm (p pHat : ℕ → ℝ) : natL1Dist p pHat = natL1Dist pHat p := by
  simp_rw [natL1Dist_def, abs_sub_comm]

@[simp, grind =]
theorem natL1Dist_self (p : ℕ → ℝ) : natL1Dist p p = 0 := by simp [natL1Dist_def]

/-- **Discrete 1-Wasserstein distance** $W_1(p, \hat{p}) = \sum_{j=0}^\infty
|\sum_{i=0}^j p_i - \sum_{i=0}^j \hat{p}_i|$ on `ℕ`. -/
noncomputable def natWasserstein1 (p pHat : ℕ → ℝ) : ℝ :=
  ∑' j : ℕ, |(∑ i ∈ Finset.range (j + 1), p i) - (∑ i ∈ Finset.range (j + 1), pHat i)|

theorem natWasserstein1_def (p pHat : ℕ → ℝ) :
    natWasserstein1 p pHat =
      ∑' j : ℕ, |(∑ i ∈ Finset.range (j + 1), p i) - (∑ i ∈ Finset.range (j + 1), pHat i)| := rfl

theorem natWasserstein1_nonneg (p pHat : ℕ → ℝ) : 0 ≤ natWasserstein1 p pHat :=
  tsum_nonneg fun _ ↦ abs_nonneg _

theorem natWasserstein1_comm (p pHat : ℕ → ℝ) :
    natWasserstein1 p pHat = natWasserstein1 pHat p := by
  simp_rw [natWasserstein1_def, abs_sub_comm]

@[simp, grind =]
theorem natWasserstein1_self (p : ℕ → ℝ) : natWasserstein1 p p = 0 := by simp [natWasserstein1_def]

private theorem sum_range_cdf_diff_eq_weighted_sum (p : ℕ → ℝ) :
    ∀ N : ℕ, ∑ j ∈ Finset.range N,
      ((∑ i ∈ Finset.range (N + 1), p i) - ∑ i ∈ Finset.range (j + 1), p i) =
      ∑ i ∈ Finset.range (N + 1), (i : ℝ) * p i
  | 0 => by simp
  | N + 1 => by
      have ih := sum_range_cdf_diff_eq_weighted_sum p N
      have hsplit : ∑ j ∈ Finset.range N,
          ((∑ i ∈ Finset.range (N + 2), p i) - ∑ i ∈ Finset.range (j + 1), p i) =
        (∑ j ∈ Finset.range N,
          ((∑ i ∈ Finset.range (N + 1), p i) - ∑ i ∈ Finset.range (j + 1), p i)) +
          (N : ℝ) * p (N + 1) := by
        have hstep : ∀ j : ℕ, (∑ i ∈ Finset.range (N + 2), p i) - ∑ i ∈ Finset.range (j + 1), p i =
            ((∑ i ∈ Finset.range (N + 1), p i) - ∑ i ∈ Finset.range (j + 1), p i) + p (N + 1) :=
          fun j ↦ by rw [Finset.sum_range_succ _ (N + 1)]; ring
        simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [Finset.sum_range_succ _ N, hsplit, ih, Finset.sum_range_succ p (N + 1),
        Finset.sum_range_succ (fun i : ℕ ↦ (i : ℝ) * p i) (N + 1), Nat.cast_add, Nat.cast_one]
      ring

private theorem IsNatPMF.summable_tail {p : ℕ → ℝ} (hp : IsNatPMF p)
    (hm : Summable fun i : ℕ ↦ (i : ℝ) * p i) :
    Summable fun j : ℕ ↦ 1 - ∑ i ∈ Finset.range (j + 1), p i := by
  have htail_nn : ∀ j : ℕ, 0 ≤ 1 - ∑ i ∈ Finset.range (j + 1), p i :=
    fun j ↦ sub_nonneg.mpr (hp.sum_le_one _)
  refine summable_of_sum_range_le (c := ∑' i : ℕ, (i : ℝ) * p i) htail_nn fun M ↦ ?_
  have htend_F : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range (N + 1), p i) atTop (𝓝 1) :=
    hp.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have htend_lhs : Tendsto
      (fun N : ℕ ↦ ∑ j ∈ Finset.range M,
        ((∑ i ∈ Finset.range (N + 1), p i) - ∑ i ∈ Finset.range (j + 1), p i))
      atTop (𝓝 (∑ j ∈ Finset.range M, (1 - ∑ i ∈ Finset.range (j + 1), p i))) :=
    tendsto_finsetSum _ fun j _ ↦
      htend_F.sub (tendsto_const_nhds (x := ∑ i ∈ Finset.range (j + 1), p i))
  refine le_of_tendsto htend_lhs ?_
  filter_upwards [eventually_ge_atTop M] with N hMN
  have hterm_nn : ∀ j ∈ Finset.range N,
      0 ≤ (∑ i ∈ Finset.range (N + 1), p i) - ∑ i ∈ Finset.range (j + 1), p i := fun j hj ↦
    sub_nonneg.mpr (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.add_le_add_right (Finset.mem_range.mp hj).le 1))
      fun _ _ _ ↦ hp.nonneg _)
  calc ∑ j ∈ Finset.range M, ((∑ i ∈ Finset.range (N + 1), p i) - ∑ i ∈ Finset.range (j + 1), p i)
      ≤ ∑ j ∈ Finset.range N,
          ((∑ i ∈ Finset.range (N + 1), p i) - ∑ i ∈ Finset.range (j + 1), p i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMN) fun j hj _ ↦ hterm_nn j hj
    _ = ∑ i ∈ Finset.range (N + 1), (i : ℝ) * p i := sum_range_cdf_diff_eq_weighted_sum p N
    _ ≤ ∑' i : ℕ, (i : ℝ) * p i :=
        hm.sum_le_tsum _ fun i _ ↦ mul_nonneg (Nat.cast_nonneg i) (hp.nonneg i)

private theorem IsNatPMF.tendsto_mul_tail_zero {p : ℕ → ℝ} (hp : IsNatPMF p)
    (hm : Summable fun i : ℕ ↦ (i : ℝ) * p i) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * (1 - ∑ i ∈ Finset.range (N + 1), p i)) atTop (𝓝 0) := by
  have hnn : ∀ N : ℕ, 0 ≤ (N : ℝ) * (1 - ∑ i ∈ Finset.range (N + 1), p i) :=
    fun N ↦ mul_nonneg (Nat.cast_nonneg N) (sub_nonneg.mpr (hp.sum_le_one _))
  have hub : ∀ N : ℕ, (N : ℝ) * (1 - ∑ i ∈ Finset.range (N + 1), p i) ≤
      (∑' i : ℕ, (i : ℝ) * p i) - ∑ i ∈ Finset.range (N + 1), (i : ℝ) * p i := fun N ↦ by
    have htail_eq : 1 - ∑ i ∈ Finset.range (N + 1), p i = ∑' k : ℕ, p (k + (N + 1)) := by
      linarith [hp.summable.sum_add_tsum_nat_add (N + 1), hp.tsum_eq_one]
    have hmom_eq : (∑' i : ℕ, (i : ℝ) * p i) - ∑ i ∈ Finset.range (N + 1), (i : ℝ) * p i =
        ∑' k : ℕ, ((k + (N + 1) : ℕ) : ℝ) * p (k + (N + 1)) := by
      linarith [hm.sum_add_tsum_nat_add (N + 1)]
    rw [htail_eq, hmom_eq, ← tsum_mul_left]
    refine ((hp.summable.comp_injective (add_left_injective (N + 1))).mul_left (N : ℝ)).tsum_le_tsum
      (fun k ↦ mul_le_mul_of_nonneg_right
        (by exact_mod_cast (by omega : N ≤ k + (N + 1))) (hp.nonneg _))
      (hm.comp_injective (add_left_injective (N + 1)))
  have htend_rem : Tendsto
      (fun N : ℕ ↦ (∑' i : ℕ, (i : ℝ) * p i) - ∑ i ∈ Finset.range (N + 1), (i : ℝ) * p i)
      atTop (𝓝 0) := by
    simpa [sub_self] using (tendsto_const_nhds (x := ∑' i : ℕ, (i : ℝ) * p i)).sub
      (hm.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  exact squeeze_zero hnn hub htend_rem

private theorem abs_apply_le_of_one_lipschitz {f : ℕ → ℝ} (hf : ∀ n : ℕ, |f (n + 1) - f n| ≤ 1) :
    ∀ i : ℕ, |f i| ≤ |f 0| + (i : ℝ)
  | 0 => by simp
  | i + 1 => by
      have htri : |f (i + 1)| ≤ |f (i + 1) - f i| + |f i| := by
        simpa [sub_add_cancel] using abs_add_le (f (i + 1) - f i) (f i)
      rw [Nat.cast_add, Nat.cast_one]
      linarith [abs_apply_le_of_one_lipschitz hf i, hf i]

private theorem IsNatPMF.summable_lipschitz_mul {p : ℕ → ℝ} (hp : IsNatPMF p)
    (hm : Summable fun i : ℕ ↦ (i : ℝ) * p i) {f : ℕ → ℝ} (hf : ∀ n : ℕ, |f (n + 1) - f n| ≤ 1) :
    Summable fun i : ℕ ↦ f i * p i := by
  refine Summable.of_norm_bounded ((hp.summable.mul_left |f 0|).add hm) fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp.nonneg i)]
  linarith [mul_le_mul_of_nonneg_right (abs_apply_le_of_one_lipschitz hf i) (hp.nonneg i)]

private theorem sum_by_parts_nat (f p pHat : ℕ → ℝ) :
    ∀ N : ℕ, ∑ i ∈ Finset.range (N + 1), (f i * p i - f i * pHat i) =
      f N * ((∑ i ∈ Finset.range (N + 1), p i) - ∑ i ∈ Finset.range (N + 1), pHat i) -
        ∑ j ∈ Finset.range N, (f (j + 1) - f j) *
          ((∑ i ∈ Finset.range (j + 1), p i) - ∑ i ∈ Finset.range (j + 1), pHat i)
  | 0 => by simp; ring
  | N + 1 => by
      have ih := sum_by_parts_nat f p pHat N
      have hsum_L := Finset.sum_range_succ (fun i ↦ f i * p i - f i * pHat i) (N + 1)
      have hsum_R := Finset.sum_range_succ
        (fun j ↦ (f (j + 1) - f j) *
          ((∑ i ∈ Finset.range (j + 1), p i) - ∑ i ∈ Finset.range (j + 1), pHat i)) N
      have hp_succ := Finset.sum_range_succ p (N + 1)
      have hq_succ := Finset.sum_range_succ pHat (N + 1)
      linear_combination ih + hsum_L + hsum_R - f (N + 1) * hp_succ + f (N + 1) * hq_succ

/-- **Summability of the 1-Wasserstein series** for any `IsNatPMF p` and `IsNatPMF pHat` with
finite first moments. -/
theorem IsNatPMF.summable_natWasserstein1 {p pHat : ℕ → ℝ}
    (hp : IsNatPMF p) (hq : IsNatPMF pHat)
    (hm_p : Summable fun i : ℕ ↦ (i : ℝ) * p i) (hm_q : Summable fun i : ℕ ↦ (i : ℝ) * pHat i) :
    Summable fun j : ℕ ↦
      |(∑ i ∈ Finset.range (j + 1), p i) - (∑ i ∈ Finset.range (j + 1), pHat i)| := by
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun j ↦ ?_)
    ((hp.summable_tail hm_p).add (hq.summable_tail hm_q))
  have hrew : (∑ i ∈ Finset.range (j + 1), p i) - (∑ i ∈ Finset.range (j + 1), pHat i) =
      (1 - ∑ i ∈ Finset.range (j + 1), pHat i) - (1 - ∑ i ∈ Finset.range (j + 1), p i) := by ring
  rw [hrew]
  exact (abs_sub _ _).trans
    (by rw [abs_of_nonneg (sub_nonneg.mpr (hq.sum_le_one _)),
        abs_of_nonneg (sub_nonneg.mpr (hp.sum_le_one _)), add_comm])

private theorem IsNatPMF.tsum_lipschitz_sub_eq {p pHat : ℕ → ℝ}
    (hp : IsNatPMF p) (hq : IsNatPMF pHat)
    (hm_p : Summable fun i : ℕ ↦ (i : ℝ) * p i) (hm_q : Summable fun i : ℕ ↦ (i : ℝ) * pHat i)
    {f : ℕ → ℝ} (hf : ∀ n : ℕ, |f (n + 1) - f n| ≤ 1) :
    (∑' i : ℕ, f i * p i) - (∑' i : ℕ, f i * pHat i) =
      ∑' j : ℕ, (f (j + 1) - f j) *
        ((∑ i ∈ Finset.range (j + 1), pHat i) - ∑ i ∈ Finset.range (j + 1), p i) := by
  have hfp := hp.summable_lipschitz_mul hm_p hf
  have hfq := hq.summable_lipschitz_mul hm_q hf
  have hw := hp.summable_natWasserstein1 hq hm_p hm_q
  have hdiff_sum : Summable fun j : ℕ ↦ (f (j + 1) - f j) *
      ((∑ i ∈ Finset.range (j + 1), pHat i) - ∑ i ∈ Finset.range (j + 1), p i) := by
    refine Summable.of_norm_bounded hw fun j ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_sub_comm (∑ i ∈ Finset.range (j + 1), pHat i)]
    exact mul_le_of_le_one_left (abs_nonneg _) (hf j)
  have htend_lhs : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range (N + 1), (f i * p i - f i * pHat i))
      atTop (𝓝 ((∑' i : ℕ, f i * p i) - ∑' i : ℕ, f i * pHat i)) :=
    (hfp.hasSum.sub hfq.hasSum).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have htend_bnd : Tendsto
      (fun N : ℕ ↦ f N * ((∑ i ∈ Finset.range (N + 1), p i) - ∑ i ∈ Finset.range (N + 1), pHat i))
      atTop (𝓝 0) := by
    let tp : ℕ → ℝ := fun N ↦ 1 - ∑ i ∈ Finset.range (N + 1), p i
    let tq : ℕ → ℝ := fun N ↦ 1 - ∑ i ∈ Finset.range (N + 1), pHat i
    have htp0 : Tendsto tp atTop (𝓝 0) := by
      simpa [tp, sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (hp.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
    have htq0 : Tendsto tq atTop (𝓝 0) := by
      simpa [tq, sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (hq.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
    have hub_lim : Tendsto
        (fun N : ℕ ↦ |f 0| * tp N + |f 0| * tq N + (N : ℝ) * tp N + (N : ℝ) * tq N)
        atTop (𝓝 0) := by
      simpa using (((htp0.const_mul |f 0|).add (htq0.const_mul |f 0|)).add
        (hp.tendsto_mul_tail_zero hm_p)).add (hq.tendsto_mul_tail_zero hm_q)
    refine squeeze_zero_norm (fun N ↦ ?_) hub_lim
    rw [Real.norm_eq_abs, abs_mul]
    have hΔ : |(∑ i ∈ Finset.range (N + 1), p i) - ∑ i ∈ Finset.range (N + 1), pHat i| ≤
        tp N + tq N := by
      have hrew : (∑ i ∈ Finset.range (N + 1), p i) - ∑ i ∈ Finset.range (N + 1), pHat i =
          tq N - tp N := by dsimp [tp, tq]; ring
      rw [hrew]
      exact (abs_sub _ _).trans
        (by rw [abs_of_nonneg (sub_nonneg.mpr (hq.sum_le_one _)),
            abs_of_nonneg (sub_nonneg.mpr (hp.sum_le_one _)), add_comm])
    linarith [mul_le_mul (abs_apply_le_of_one_lipschitz hf N) hΔ (abs_nonneg _) (by positivity)]
  have htend_rhs : Tendsto
      (fun N : ℕ ↦ f N * ((∑ i ∈ Finset.range (N + 1), p i) - ∑ i ∈ Finset.range (N + 1), pHat i) -
        ∑ j ∈ Finset.range N,
          (f (j + 1) - f j) *
            ((∑ i ∈ Finset.range (j + 1), p i) - ∑ i ∈ Finset.range (j + 1), pHat i))
      atTop (𝓝 (∑' j : ℕ, (f (j + 1) - f j) *
        ((∑ i ∈ Finset.range (j + 1), pHat i) - ∑ i ∈ Finset.range (j + 1), p i))) := by
    have hadd := htend_bnd.add hdiff_sum.hasSum.tendsto_sum_nat
    rw [zero_add] at hadd
    refine hadd.congr fun N ↦ ?_
    have hneg : ∑ j ∈ Finset.range N, (f (j + 1) - f j) *
          ((∑ i ∈ Finset.range (j + 1), pHat i) - ∑ i ∈ Finset.range (j + 1), p i) =
        -∑ j ∈ Finset.range N, (f (j + 1) - f j) *
          ((∑ i ∈ Finset.range (j + 1), p i) - ∑ i ∈ Finset.range (j + 1), pHat i) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  exact tendsto_nhds_unique htend_lhs (htend_rhs.congr fun N ↦ (sum_by_parts_nat f p pHat N).symm)

/-- **Kantorovich–Rubinstein 1-Lipschitz upper bound on `ℕ`**: for any `IsNatPMF p, pHat` with
finite first moments and every 1-Lipschitz test function `f : ℕ → ℝ`,
`|(∑' i, f i * p i) - (∑' i, f i * pHat i)| ≤ natWasserstein1 p pHat`. -/
theorem IsNatPMF.abs_tsum_sub_le_natWasserstein1 {p pHat : ℕ → ℝ}
    (hp : IsNatPMF p) (hq : IsNatPMF pHat)
    (hm_p : Summable fun i : ℕ ↦ (i : ℝ) * p i) (hm_q : Summable fun i : ℕ ↦ (i : ℝ) * pHat i)
    {f : ℕ → ℝ} (hf : ∀ n : ℕ, |f (n + 1) - f n| ≤ 1) :
    |(∑' i : ℕ, f i * p i) - (∑' i : ℕ, f i * pHat i)| ≤ natWasserstein1 p pHat := by
  rw [hp.tsum_lipschitz_sub_eq hq hm_p hm_q hf, natWasserstein1_def]
  have hw := hp.summable_natWasserstein1 hq hm_p hm_q
  have hterm_le : ∀ j : ℕ,
      |(f (j + 1) - f j) *
        ((∑ i ∈ Finset.range (j + 1), pHat i) - ∑ i ∈ Finset.range (j + 1), p i)| ≤
      |(∑ i ∈ Finset.range (j + 1), p i) - ∑ i ∈ Finset.range (j + 1), pHat i| := fun j ↦ by
    rw [abs_mul, abs_sub_comm (∑ i ∈ Finset.range (j + 1), pHat i)]
    exact mul_le_of_le_one_left (abs_nonneg _) (hf j)
  have hsum_abs := Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm_le hw
  exact (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hsum_abs).trans
    (hsum_abs.tsum_le_tsum hterm_le hw)

/-- **Kantorovich–Rubinstein 1-Lipschitz attainment on `ℕ`**: for any `IsNatPMF p, pHat` with
finite first moments, there exists a 1-Lipschitz function `f : ℕ → ℝ` with `f 0 = 0` achieving
`(∑' i, f i * p i) - (∑' i, f i * pHat i) = natWasserstein1 p pHat`. -/
theorem IsNatPMF.exists_lipschitz_tsum_sub_eq_natWasserstein1 {p pHat : ℕ → ℝ}
    (hp : IsNatPMF p) (hq : IsNatPMF pHat)
    (hm_p : Summable fun i : ℕ ↦ (i : ℝ) * p i) (hm_q : Summable fun i : ℕ ↦ (i : ℝ) * pHat i) :
    ∃ f : ℕ → ℝ, f 0 = 0 ∧ (∀ n : ℕ, |f (n + 1) - f n| ≤ 1) ∧
      (∑' i : ℕ, f i * p i) - (∑' i : ℕ, f i * pHat i) = natWasserstein1 p pHat := by
  let step : ℕ → ℝ := fun n ↦
    if (∑ i ∈ Finset.range (n + 1), p i) ≤ ∑ i ∈ Finset.range (n + 1), pHat i then 1 else -1
  let f : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, step k
  have hdiff : ∀ n : ℕ, f (n + 1) - f n = step n := fun n ↦ by simp [f, Finset.sum_range_succ]
  have hf_lip : ∀ n : ℕ, |f (n + 1) - f n| ≤ 1 := fun n ↦ by
    rw [hdiff n]; dsimp [step]; split_ifs <;> norm_num
  refine ⟨f, by simp [f], hf_lip, ?_⟩
  rw [hp.tsum_lipschitz_sub_eq hq hm_p hm_q hf_lip, natWasserstein1_def]
  refine tsum_congr fun j ↦ ?_
  rw [hdiff j]; dsimp [step]; split_ifs with hle
  · rw [one_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  · rw [neg_one_mul, neg_sub, abs_of_pos (sub_pos.mpr (not_le.mp hle))]

/-- For any two probability mass functions `p, pHat` on `ℕ`, `|p i - pHat i|` is summable. -/
theorem IsNatPMF.summable_abs_sub {p pHat : ℕ → ℝ} (hp : IsNatPMF p) (hq : IsNatPMF pHat) :
    Summable fun i : ℕ ↦ |p i - pHat i| :=
  Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun i ↦ (abs_sub _ _).trans (by rw [abs_of_nonneg (hp.nonneg i), abs_of_nonneg (hq.nonneg i)]))
    (hp.summable.add hq.summable)

/-- **Exact asymptotic limit of `accumulatedError`**: as $j \to \infty$, `accumulatedError p pHat j`
converges to the $\ell^1$ distance `natL1Dist p pHat`. -/
theorem IsNatPMF.tendsto_accumulatedError_natL1Dist {p pHat : ℕ → ℝ}
    (hp : IsNatPMF p) (hq : IsNatPMF pHat) :
    Tendsto (accumulatedError p pHat) atTop (𝓝 (natL1Dist p pHat)) := by
  rw [natL1Dist_def]
  exact (hp.summable_abs_sub hq).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

/-- Uniform $\ell^1$ upper bound `natL1Dist p pHat ≤ 2` for any two PMFs on `ℕ`. -/
theorem IsNatPMF.natL1Dist_le_two {p pHat : ℕ → ℝ} (hp : IsNatPMF p) (hq : IsNatPMF pHat) :
    natL1Dist p pHat ≤ 2 := by
  rw [natL1Dist_def]
  calc ∑' i : ℕ, |p i - pHat i|
      ≤ ∑' i : ℕ, (p i + pHat i) := (hp.summable_abs_sub hq).tsum_le_tsum
          (fun i ↦ (abs_sub _ _).trans
            (by rw [abs_of_nonneg (hp.nonneg i), abs_of_nonneg (hq.nonneg i)]))
          (hp.summable.add hq.summable)
    _ = (∑' i : ℕ, p i) + ∑' i : ℕ, pHat i := hp.summable.tsum_add hq.summable
    _ = 2 := by rw [hp.tsum_eq_one, hq.tsum_eq_one]; norm_num

/-- **General $\ell^1$ vs. $W_1$ inequality on `ℕ`**: whenever the 1-Wasserstein series is
summable, `natL1Dist p pHat ≤ 2 * natWasserstein1 p pHat`. -/
theorem IsNatPMF.natL1Dist_le_two_mul_natWasserstein1 {p pHat : ℕ → ℝ}
    (hp : IsNatPMF p) (hq : IsNatPMF pHat)
    (hw : Summable fun j : ℕ ↦
      |(∑ i ∈ Finset.range (j + 1), p i) - (∑ i ∈ Finset.range (j + 1), pHat i)|) :
    natL1Dist p pHat ≤ 2 * natWasserstein1 p pHat := by
  let D : ℕ → ℝ := fun j ↦
    |(∑ i ∈ Finset.range (j + 1), p i) - (∑ i ∈ Finset.range (j + 1), pHat i)|
  have hstep : ∀ N : ℕ, accumulatedError p pHat N + D N ≤ 2 * ∑ j ∈ Finset.range (N + 1), D j := by
    intro N; induction N with
    | zero =>
      rw [accumulatedError_zero, Finset.sum_range_one]; dsimp [D]
      rw [Finset.sum_singleton, Finset.sum_singleton]; linarith
    | succ N ih =>
      rw [accumulatedError_succ, Finset.sum_range_succ _ (N + 1)]
      have htri : |p (N + 1) - pHat (N + 1)| ≤ D (N + 1) + D N := by
        have hrew : p (N + 1) - pHat (N + 1) =
            ((∑ i ∈ Finset.range (N + 2), p i) - ∑ i ∈ Finset.range (N + 2), pHat i) -
            ((∑ i ∈ Finset.range (N + 1), p i) - ∑ i ∈ Finset.range (N + 1), pHat i) := by
          rw [Finset.sum_range_succ p (N + 1), Finset.sum_range_succ pHat (N + 1)]; ring
        rw [hrew]; exact abs_sub _ _
      linarith
  refine le_of_tendsto (hp.tendsto_accumulatedError_natL1Dist hq) (Eventually.of_forall fun N ↦ ?_)
  have hDN : 0 ≤ D N := abs_nonneg _
  have hpart : ∑ j ∈ Finset.range (N + 1), D j ≤ natWasserstein1 p pHat :=
    hw.sum_le_tsum _ fun _ _ ↦ abs_nonneg _
  linarith [hstep N]

/-- **Stationary customer-count PMF of an $M/M/1$ single-server queue** at utilization $\rho$:
$p_i = (1 - \rho) \rho^i$. -/
noncomputable def geomQueuePMF (ρ : ℝ) (i : ℕ) : ℝ := (1 - ρ) * ρ ^ i

theorem geomQueuePMF_def (ρ : ℝ) (i : ℕ) : geomQueuePMF ρ i = (1 - ρ) * ρ ^ i := rfl

/-- Exact cumulative sum `∑ i ∈ Finset.range (j + 1), geomQueuePMF ρ i = 1 - ρ ^ (j + 1)`. -/
theorem sum_range_geomQueuePMF (ρ : ℝ) :
    ∀ j : ℕ, ∑ i ∈ Finset.range (j + 1), geomQueuePMF ρ i = 1 - ρ ^ (j + 1)
  | 0 => by simp [geomQueuePMF_def]
  | j + 1 => by
      rw [Finset.sum_range_succ, sum_range_geomQueuePMF ρ j, geomQueuePMF_def, pow_succ]; ring

/-- For utilization `0 ≤ ρ` and `ρ < 1`, `geomQueuePMF ρ` is a valid probability mass function on
`ℕ` (`IsNatPMF`). -/
theorem isNatPMF_geomQueuePMF {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    IsNatPMF (geomQueuePMF ρ) := by
  have hsub : 0 < 1 - ρ := sub_pos.mpr hρ1
  refine ⟨fun i ↦ mul_nonneg hsub.le (pow_nonneg hρ0 i), ?_⟩
  have hgeom := (hasSum_geometric_of_lt_one hρ0 hρ1).mul_left (1 - ρ)
  rwa [mul_inv_cancel₀ hsub.ne'] at hgeom

/-- For `0 ≤ ρ` and `ρ < 1`, `geomQueuePMF ρ` has finite first moment on `ℕ`. -/
theorem summable_firstMoment_geomQueuePMF {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable fun i : ℕ ↦ (i : ℝ) * geomQueuePMF ρ i := by
  have hnorm : ‖ρ‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hρ0]
  refine ((summable_pow_mul_geometric_of_norm_lt_one 1 hnorm).mul_left (1 - ρ)).congr fun i ↦ ?_
  rw [geomQueuePMF_def, pow_one]; ring

/-- **Exact $\ell^1$ distance at utilization $\rho = 7/10$ vs. $\hat{\rho} = 1/2$**:
`natL1Dist (geomQueuePMF (7 / 10)) (geomQueuePMF (1 / 2)) = 12 / 25` (`0.48`). -/
theorem natL1Dist_geomQueuePMF_seven_tenths_half :
    natL1Dist (geomQueuePMF (7 / 10)) (geomQueuePMF (1 / 2)) = 12 / 25 := by
  have hp := isNatPMF_geomQueuePMF (by norm_num : (0 : ℝ) ≤ 7 / 10) (by norm_num)
  have hq := isNatPMF_geomQueuePMF (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [natL1Dist_def, ← (hp.summable_abs_sub hq).sum_add_tsum_nat_add 2]
  have hhead : ∑ i ∈ Finset.range 2,
      |geomQueuePMF (7 / 10) i - geomQueuePMF (1 / 2) i| = 6 / 25 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num [geomQueuePMF_def]
  have htail_ge : ∀ k : ℕ, geomQueuePMF (1 / 2) (k + 2) ≤ geomQueuePMF (7 / 10) (k + 2) :=
    fun k ↦ by
      rw [geomQueuePMF_def, geomQueuePMF_def, pow_add, pow_add]
      have hpow : (1 / 2 : ℝ) ^ k ≤ (7 / 10 : ℝ) ^ k :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) k
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
  have htail_eq :
      (∑' k : ℕ, |geomQueuePMF (7 / 10) (k + 2) - geomQueuePMF (1 / 2) (k + 2)|) =
        (∑' k : ℕ, geomQueuePMF (7 / 10) (k + 2)) - ∑' k : ℕ, geomQueuePMF (1 / 2) (k + 2) := by
    simp_rw [fun k ↦ abs_of_nonneg (sub_nonneg.mpr (htail_ge k))]
    exact (hp.summable.comp_injective (add_left_injective 2)).tsum_sub
      (hq.summable.comp_injective (add_left_injective 2))
  have htp : ∑' k : ℕ, geomQueuePMF (7 / 10) (k + 2) = 49 / 100 := by
    have hsplit := hp.summable.sum_add_tsum_nat_add 2
    have hsum2 : ∑ i ∈ Finset.range 2, geomQueuePMF (7 / 10) i = 51 / 100 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num [geomQueuePMF_def]
    rw [hp.tsum_eq_one, hsum2] at hsplit; linarith
  have htq : ∑' k : ℕ, geomQueuePMF (1 / 2) (k + 2) = 1 / 4 := by
    have hsplit := hq.summable.sum_add_tsum_nat_add 2
    have hsum2 : ∑ i ∈ Finset.range 2, geomQueuePMF (1 / 2) i = 3 / 4 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num [geomQueuePMF_def]
    rw [hq.tsum_eq_one, hsum2] at hsplit; linarith
  rw [hhead, htail_eq, htp, htq]; norm_num

/-- **Asymptotic limit of `accumulatedError` at $\rho = 7/10$ vs. $\hat{\rho} = 1/2$**:
`accumulatedError` converges to `12 / 25` as $j \to \infty$. -/
theorem tendsto_accumulatedError_geomQueuePMF_seven_tenths_half :
    Tendsto (accumulatedError (geomQueuePMF (7 / 10)) (geomQueuePMF (1 / 2)))
      atTop (𝓝 (12 / 25)) := by
  rw [← natL1Dist_geomQueuePMF_seven_tenths_half]
  exact (isNatPMF_geomQueuePMF (by norm_num) (by norm_num)).tendsto_accumulatedError_natL1Dist
    (isNatPMF_geomQueuePMF (by norm_num) (by norm_num))

/-- **Exact 1-Wasserstein distance at utilization $\rho = 7/10$ vs. $\hat{\rho} = 1/2$**:
`natWasserstein1 (geomQueuePMF (7 / 10)) (geomQueuePMF (1 / 2)) = 4 / 3`. -/
theorem natWasserstein1_geomQueuePMF_seven_tenths_half :
    natWasserstein1 (geomQueuePMF (7 / 10)) (geomQueuePMF (1 / 2)) = 4 / 3 := by
  rw [natWasserstein1_def]
  have hterm : ∀ j : ℕ,
      |(∑ i ∈ Finset.range (j + 1), geomQueuePMF (7 / 10) i) -
          (∑ i ∈ Finset.range (j + 1), geomQueuePMF (1 / 2) i)| =
        (7 / 10 : ℝ) * (7 / 10 : ℝ) ^ j - (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j := fun j ↦ by
    rw [sum_range_geomQueuePMF, sum_range_geomQueuePMF]
    have hpow : (1 / 2 : ℝ) ^ (j + 1) ≤ (7 / 10 : ℝ) ^ (j + 1) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) (j + 1)
    have hsub : (1 - (7 / 10 : ℝ) ^ (j + 1)) - (1 - (1 / 2 : ℝ) ^ (j + 1)) =
        -((7 / 10 : ℝ) ^ (j + 1) - (1 / 2 : ℝ) ^ (j + 1)) := by ring
    rw [hsub, abs_neg, abs_of_nonneg (sub_nonneg.mpr hpow), pow_succ', pow_succ']
  simp_rw [hterm]
  have h1 := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 7 / 10) (by norm_num)).mul_left
    (7 / 10 : ℝ)
  have h2 := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left
    (1 / 2 : ℝ)
  rw [(h1.sub h2).tsum_eq]; norm_num

/-- **Counterexample to asymptotic equivalence with 1-Wasserstein distance**: for stationary
single-server queue-length PMFs at utilization $\rho = 7/10$ and $\hat{\rho} = 1/2$,
`accumulatedError` converges to `12 / 25` rather than the 1-Wasserstein distance `4 / 3`. -/
theorem not_tendsto_accumulatedError_natWasserstein1_geomQueuePMF :
    ¬ Tendsto (accumulatedError (geomQueuePMF (7 / 10)) (geomQueuePMF (1 / 2)))
      atTop (𝓝 (natWasserstein1 (geomQueuePMF (7 / 10)) (geomQueuePMF (1 / 2)))) := by
  intro htend
  have heq := tendsto_nhds_unique tendsto_accumulatedError_geomQueuePMF_seven_tenths_half htend
  rw [natWasserstein1_geomQueuePMF_seven_tenths_half] at heq
  norm_num at heq

end QueueLengthError

/-! ### 4. Non-Degenerate Intended-Domain Joint Satisfiability Witness (`n = 3`) -/

section IntendedDomainWitness

/-- Concrete 3-phase unconstrained parameter tuple with distinct initial logits `![0, 1, -1]`,
distinct nonzero rate scales `![1, 2, 3]`, and asymmetric off-diagonal transition logits. -/
def intendedWitnessParam3 : (Fin 3 → ℝ) × (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ :=
  (![0, 1, -1], ![1, 2, 3], Matrix.of ![![0, 1, 2], ![-1, 0, 1], ![2, -1, 0]])

theorem intendedWitnessParam3_def :
    intendedWitnessParam3 =
      (![0, 1, -1], ![1, 2, 3], Matrix.of ![![0, 1, 2], ![-1, 0, 1], ![2, -1, 0]]) := rfl

/-- `intendedWitnessParam3` lies in the open general parameter domain `generalParamDomain 3`. -/
theorem intendedWitnessParam3_mem_generalParamDomain :
    intendedWitnessParam3 ∈ generalParamDomain 3 := by
  rw [mem_generalParamDomain_iff, intendedWitnessParam3_def]
  intro i; fin_cases i <;> norm_num

/-- **Joint intended-domain satisfiability witness on `Fin 3`**: `p₃ = intendedWitnessParam3 ∈
generalParamDomain 3` maps under `piMap` to a genuinely 3-dimensional Markovian PH representation
`(α, T)` with distinct phase exit intensities (`T 0 0 = -1`, `T 1 1 = -4`, `T 2 2 = -9`) that
simultaneously satisfies `IsInteriorMarkovianPH`, `IsPositiveMarkovianPH`, `IsMarkovianPH`,
`IsProbabilityMeasure (phMeasure α T)`, the exact measure-theoretic CDF and raw moment identities,
Fréchet differentiability of both `unconstrainedGeneralMomentLoss` and
`unconstrainedJointMomentShapeLoss`, and `IsAccurateFit` at `η = 1 / 5` (`0.2%`). -/
theorem exists_intendedDomain_joint_witness_fin_three :
    ∃ p₃ : (Fin 3 → ℝ) × (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ,
      p₃ ∈ generalParamDomain 3 ∧
      let α := (piMap p₃).1
      let T := (piMap p₃).2
      let m : Fin 5 → ℝ := fun k ↦ phMatrixMoment α T (k.val + 1)
      let w : Fin 5 → ℝ := relativeSqWeights m
      let x : Fin 3 → ℝ := ![1 / 2, 1, 2]
      let y : Fin 3 → ℝ := fun j ↦ ProbabilityTheory.cdf (phMeasure α T) (x j)
      T 0 0 = -1 ∧ T 1 1 = -4 ∧ T 2 2 = -9 ∧
      IsInteriorMarkovianPH α T ∧ IsPositiveMarkovianPH α T ∧ IsMarkovianPH α T ∧
      IsProbabilityMeasure (phMeasure α T) ∧
      (∀ t : ℝ, 0 ≤ t → ProbabilityTheory.cdf (phMeasure α T) t =
        1 - (α ᵥ* NormedSpace.exp (t • T)) ⬝ᵥ onesVec 3) ∧
      (∀ i : ℕ, ∫ t : ℝ, t ^ i ∂(phMeasure α T) = phMatrixMoment α T i ∧
        0 < phMatrixMoment α T i) ∧
      DifferentiableAt ℝ
        (fun r : (Fin 3 → ℝ) × (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ ↦
          unconstrainedGeneralMomentLoss w m r.1 r.2.1 r.2.2) p₃ ∧
      DifferentiableAt ℝ
        (fun r : (Fin 3 → ℝ) × (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ ↦
          unconstrainedJointMomentShapeLoss w m (1 / 20) x y r.1 r.2.1 r.2.2) p₃ ∧
      unconstrainedJointMomentShapeLoss w m (1 / 20) x y p₃.1 p₃.2.1 p₃.2.2 = 0 ∧
      IsAccurateFit m (fun k ↦ phMatrixMoment α T (k.val + 1)) (1 / 5) ∧
      (∀ j : Fin 3, ProbabilityTheory.cdf (phMeasure α T) (x j) = y j) := by
  let p₃ := intendedWitnessParam3
  have hp₃ : p₃ ∈ generalParamDomain 3 := intendedWitnessParam3_mem_generalParamDomain
  have hInt : IsInteriorMarkovianPH (piMap p₃).1 (piMap p₃).2 :=
    isInteriorMarkovianPH_piMap (by decide) hp₃
  have hPH : IsMarkovianPH (piMap p₃).1 (piMap p₃).2 := hInt.isMarkovianPH
  let m : Fin 5 → ℝ := fun k ↦ phMatrixMoment (piMap p₃).1 (piMap p₃).2 (k.val + 1)
  let w : Fin 5 → ℝ := relativeSqWeights m
  let x : Fin 3 → ℝ := ![1 / 2, 1, 2]
  let y : Fin 3 → ℝ := fun j ↦ ProbabilityTheory.cdf (phMeasure (piMap p₃).1 (piMap p₃).2) (x j)
  have hx : ∀ j : Fin 3, 0 ≤ x j := fun j ↦ by fin_cases j <;> norm_num [x]
  have hw_pos : ∀ k : Fin 5, 0 < w k :=
    fun k ↦ relativeSqWeights_pos (hPH.phMatrixMoment_pos (k.val + 1)).ne'
  refine ⟨p₃, hp₃, ?_, ?_, ?_, hInt, hInt.isPositiveMarkovianPH, hPH,
    hPH.isProbabilityMeasure_phMeasure, fun _ ht ↦ hPH.cdf_phMeasure_of_nonneg ht,
    fun i ↦ ⟨hPH.integral_pow_phMeasure i, hPH.phMatrixMoment_pos i⟩,
    differentiableAt_unconstrainedGeneralMomentLoss w m hp₃,
    differentiableAt_unconstrainedJointMomentShapeLoss w m (1 / 20) x y hp₃, ?_,
    isAccurateFit_self m (by norm_num), fun _ ↦ rfl⟩
  · simp [p₃, intendedWitnessParam3_def, piT_apply_self]
  · simp [p₃, intendedWitnessParam3_def, piT_apply_self]; norm_num
  · simp [p₃, intendedWitnessParam3_def, piT_apply_self]; norm_num
  · rw [unconstrainedJointMomentShapeLoss_eq_comp_piMap]
    exact (hPH.jointMomentShapeLoss_eq_zero_iff hw_pos (by norm_num) hx y).mpr
      ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

end IntendedDomainWitness

end Papers.arxiv_2505_20379

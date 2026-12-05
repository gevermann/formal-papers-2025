module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fuying Li, Yajun Wang, Zhuxian Lian, Wen
   Chen, "Efficient Spectral Efficiency Maximization Design for IRS-aided MIMO Systems",
   arXiv:2510.26279 (v1), https://arxiv.org/abs/2510.26279v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_26279/README.md.
-/

public import PaperLib.InformationTheory.MimoCapacity.Waterfilling
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2510_26279.AuxiliarySubproblem
public import Papers.arxiv_2510_26279.ChannelModel
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.Matrix.Fischer
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Order.IntermediateValue

/-!
# ADMM Decomposition and SVD Water-Filling Precoding Subproblem

This module formalizes under standard Lean axioms Sections III-A and III-B of Fuying Li,
Yajun Wang, Zhuxian Lian, and Wen Chen, *"Efficient Spectral Efficiency Maximization Design for
IRS-aided MIMO Systems"* (`arXiv:2510.26279v1`), covering the auxiliary-variable ADMM
reformulation, augmented Lagrangian, dual variable update, precoding matrix subproblem, existence
and global optimality of truncated-SVD water-filling precoding for fixed IRS phases, and an
exact KKT and $2 \times 2$ counterexample analysis of the precoder subproblem.

## Main declarations

* `Papers.arxiv_2510_26279.IsAdmmReformulationSol`,
  `Papers.arxiv_2510_26279.spectralEfficiencyMax_iff_admmReformulationSol`,
  `Papers.arxiv_2510_26279.exists_isAdmmReformulationSol` — auxiliary-variable
  ADMM reformulation, its exact equivalence with spectral efficiency maximization, and global
  existence of optimal reformulation solutions.
* `Papers.arxiv_2510_26279.augmentedLagrangian`,
  `Papers.arxiv_2510_26279.augmentedLagrangian_eq_auxSubproblemObj`,
  `Papers.arxiv_2510_26279.augmentedLagrangian_on_feasible_zero_dual`,
  `Papers.arxiv_2510_26279.augmentedLagrangian_theta_le_iff`,
  `Papers.arxiv_2510_26279.admmDualUpdate`,
  `Papers.arxiv_2510_26279.isHermitian_admmDualUpdate`,
  `Papers.arxiv_2510_26279.admmDualUpdate_eq_self_iff` — scaled augmented Lagrangian,
  equivalence with the auxiliary-variable objective, phase-subproblem equivalence, Hermiticity
  preservation, and fixed-point characterization of the dual update.
* `Papers.arxiv_2510_26279.precoderSubproblemObj`,
  `Papers.arxiv_2510_26279.augmentedLagrangian_G_le_iff`,
  `Papers.arxiv_2510_26279.waterFillPowerFun`,
  `Papers.arxiv_2510_26279.waterFillPowerFun_eq_waterfillPower`,
  `Papers.arxiv_2510_26279.IsWaterFillingPower`,
  `Papers.arxiv_2510_26279.isWaterFillingPower_iff_eq_waterfillPower`,
  `Papers.arxiv_2510_26279.exists_isWaterFillingPower`,
  `Papers.arxiv_2510_26279.svdPrecoder`,
  `Papers.arxiv_2510_26279.isTransmitPowerFeasible_svdPrecoder`,
  `Papers.arxiv_2510_26279.effectiveChannel_mul_svdPrecoder_outer`,
  `Papers.arxiv_2510_26279.svdPrecoder_maximizes_fixedPhase_spectralEfficiency`,
  `Papers.arxiv_2510_26279.spectralEfficiency_svdPrecoder_eq_waterfillCapacity` — precoder
  subproblem objective, canonical water-filling bridge and uniqueness, IVT existence of
  water-filling power allocations, power feasibility, and global optimality and canonical
  water-filling capacity equivalence of SVD water-filling precoding for the fixed-phase spectral
  efficiency problem via Sylvester's determinant identity and Hadamard's inequality.
* `Papers.arxiv_2510_26279.frobeniusSubproblem_diagonal_minimizer`,
  `Papers.arxiv_2510_26279.exists_frobeniusSubproblem_minimizer`,
  `Papers.arxiv_2510_26279.eq6_vs_eq7_counterexample` — exact KKT minimizer of the quadratic
  Frobenius subproblem and an explicit $2 \times 2$ witness separating capacity water-filling
  from quadratic Frobenius minimization.

## Source correspondence

* `SE.tex`, Section III-A, `\label{eq3}`:
  `Papers.arxiv_2510_26279.IsAdmmReformulationSol`,
  `Papers.arxiv_2510_26279.spectralEfficiencyMax_iff_admmReformulationSol`,
  `Papers.arxiv_2510_26279.exists_isAdmmReformulationSol`.
* `SE.tex`, Section III-A, and Section III-C,
  `\label{eq11}`:
  `Papers.arxiv_2510_26279.augmentedLagrangian`,
  `Papers.arxiv_2510_26279.augmentedLagrangian_eq_auxSubproblemObj`,
  `Papers.arxiv_2510_26279.augmentedLagrangian_on_feasible_zero_dual`,
  `Papers.arxiv_2510_26279.augmentedLagrangian_theta_le_iff`,
  `Papers.arxiv_2510_26279.admmDualUpdate`,
  `Papers.arxiv_2510_26279.isHermitian_admmDualUpdate`,
  `Papers.arxiv_2510_26279.admmDualUpdate_eq_self_iff`.
* `SE.tex`, Section III-B, `\label{eq7}`:
  `Papers.arxiv_2510_26279.precoderSubproblemObj`,
  `Papers.arxiv_2510_26279.augmentedLagrangian_G_le_iff`,
  `Papers.arxiv_2510_26279.waterFillPowerFun`,
  `Papers.arxiv_2510_26279.waterFillPowerFun_eq_waterfillPower`,
  `Papers.arxiv_2510_26279.IsWaterFillingPower`,
  `Papers.arxiv_2510_26279.isWaterFillingPower_iff_eq_waterfillPower`,
  `Papers.arxiv_2510_26279.exists_isWaterFillingPower`,
  `Papers.arxiv_2510_26279.svdPrecoder`,
  `Papers.arxiv_2510_26279.isTransmitPowerFeasible_svdPrecoder`,
  `Papers.arxiv_2510_26279.effectiveChannel_mul_svdPrecoder_outer`,
  `Papers.arxiv_2510_26279.svdPrecoder_maximizes_fixedPhase_spectralEfficiency`,
  `Papers.arxiv_2510_26279.spectralEfficiency_svdPrecoder_eq_waterfillCapacity`.

## Source discrepancies

* **Precoder subproblem update in Section III-B (`\label{eq6}` vs. `\label{eq7}`)**: In
  `SE.tex` (Section III-B), the ADMM $\mathbf{G}$-subproblem in
  Eq. (6) minimizes the quadratic augmented-Lagrangian Frobenius penalty
  $\|\mathbf{Y}^k - \mathbf{I}_{M_r} - C\mathbf{H}\mathbf{G}\mathbf{G}^{\mathrm{H}}
  \mathbf{H}^{\mathrm{H}} + \mathbf{Z}^k\|_F^2$ subject to $\|\mathbf{G}\|_F^2 = M_s$, whereas
  Eq. (7) updates $\mathbf{G}^{k+1} = \mathbf{V}\boldsymbol{A}^{1/2}$ using standard
  capacity water-filling $p_j = \max(0, \mu - (C\sigma_j^2)^{-1})$. While Eq. (7) globally
  maximizes the fixed-phase spectral efficiency problem
  $\max_{\|\mathbf{G}\|_F^2 = M_s} \log_2 \det(\mathbf{I}_{M_r} + C\mathbf{H}\mathbf{G}
  \mathbf{G}^{\mathrm{H}}\mathbf{H}^{\mathrm{H}})$ (proved in
  `Papers.arxiv_2510_26279.svdPrecoder_maximizes_fixedPhase_spectralEfficiency`), it does not
  in general minimize Eq. (6). When $\mathbf{Y}^k - \mathbf{I}_{M_r} + \mathbf{Z}^k =
  \mathbf{U}\mathrm{diag}(\mu_1, \dots, \mu_{M_s})\mathbf{U}^{\mathrm{H}}$, the KKT-optimal
  diagonal power allocation for Eq. (6) is instead
  $p_{\mathrm{Frob}, j} = \max(0, \mu_j - \nu / (C\sigma_j^2)) / (C\sigma_j^2)$
  (`Papers.arxiv_2510_26279.frobeniusSubproblem_diagonal_minimizer`). For the $2 \times 2$
  instance $C = 1$, $\mathbf{H} = \mathrm{diag}(2, 1)$, $\mathbf{Y} = \mathbf{I}_2$,
  $\mathbf{Z} = \mathbf{0}$ (`Papers.arxiv_2510_26279.eq6_vs_eq7_counterexample`), capacity
  water-filling gives $p = (11/8, 5/8)$ with Eq. (6) objective $1961/64$, whereas
  $p_{\mathrm{alt}} = (1/8, 15/8)$ achieves $241/64 < 1961/64$ and $p_{\mathrm{Frob}} =
  (2/17, 32/17)$ attains the global minimum $64/17$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2510_26279

open Matrix
open scoped ComplexOrder InnerProductSpace Matrix.Norms.Frobenius

/-! ### Auxiliary Matrix Norm and Trace Helpers -/

section Helpers

private lemma frobenius_norm_sq_eq_trace {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℂ) :
    ((‖B‖ ^ 2 : ℝ) : ℂ) = (Bᴴ * B).trace := by
  rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

private lemma isHermitian_diagonal_ofReal {n : Type*} [DecidableEq n] (d : n → ℝ) :
    (Matrix.diagonal (fun i ↦ (d i : ℂ))).IsHermitian := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

private lemma norm_sq_conjTranspose_mul_le {Mt Ms : ℕ}
    (V : Matrix (Fin Mt) (Fin Ms) ℂ) (hV : Vᴴ * V = 1)
    (G : Matrix (Fin Mt) (Fin Ms) ℂ) :
    ‖Vᴴ * G‖ ^ 2 ≤ ‖G‖ ^ 2 := by
  let P : Matrix (Fin Mt) (Fin Mt) ℂ := 1 - V * Vᴴ
  have hPH : Pᴴ = P := by
    simp only [P, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have hPP : P * P = P := by
    calc (1 - V * Vᴴ) * (1 - V * Vᴴ)
        = 1 - V * Vᴴ - V * Vᴴ + V * (Vᴴ * V) * Vᴴ := by
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
              Matrix.mul_assoc]
            abel
      _ = 1 - V * Vᴴ := by
            rw [hV, Matrix.mul_one]
            abel
  have hGram : (P * G)ᴴ * (P * G) = Gᴴ * G - (Vᴴ * G)ᴴ * (Vᴴ * G) := by
    calc (P * G)ᴴ * (P * G)
        = Gᴴ * (Pᴴ * P) * G := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Gᴴ * (1 - V * Vᴴ) * G := by rw [hPH, hPP]
      _ = Gᴴ * G - (Vᴴ * G)ᴴ * (Vᴴ * G) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.conjTranspose_mul,
              Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have htr : ((P * G)ᴴ * (P * G)).trace = (Gᴴ * G).trace - ((Vᴴ * G)ᴴ * (Vᴴ * G)).trace := by
    rw [hGram, Matrix.trace_sub]
  rw [← frobenius_norm_sq_eq_trace, ← frobenius_norm_sq_eq_trace, ← frobenius_norm_sq_eq_trace,
    ← Complex.ofReal_sub] at htr
  have hreal : ‖P * G‖ ^ 2 = ‖G‖ ^ 2 - ‖Vᴴ * G‖ ^ 2 := Complex.ofReal_injective htr
  linarith [sq_nonneg ‖P * G‖]

private lemma frobenius_norm_sq_isometry_conj {Mr Ms : ℕ}
    (U : Matrix (Fin Mr) (Fin Ms) ℂ) (hU : Uᴴ * U = 1)
    (A : Matrix (Fin Ms) (Fin Ms) ℂ) :
    ‖U * A * Uᴴ‖ ^ 2 = ‖A‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace]
  have hmul : (U * A * Uᴴ)ᴴ * (U * A * Uᴴ) = U * (Aᴴ * A) * Uᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
  rw [hmul, Matrix.trace_mul_comm (U * (Aᴴ * A)) Uᴴ, ← Matrix.mul_assoc, hU, Matrix.one_mul]

private lemma continuous_fin_sum {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : ∀ j : Fin n, Continuous (f j)) :
    Continuous (fun x ↦ ∑ j : Fin n, f j x) := by
  induction n with
  | zero => simp [continuous_const]
  | succ k ih =>
    simp_rw [Fin.sum_univ_succ]
    exact (hf 0).add (ih fun j ↦ hf j.succ)

end Helpers

/-! ### ADMM Reformulation (Section III-A) -/

section AdmmReformulation

/-- Global optimality predicate for the auxiliary-variable ADMM reformulation:
`\min_{\mathbf{G}, \boldsymbol{\theta}, \mathbf{Y}} -\log_2 \det(\mathbf{Y})` subject to
`\mathbf{Y} = \mathbf{I}_{M_r} + C \mathbf{H}(\boldsymbol{\theta}) \mathbf{G}
\mathbf{G}^{\mathrm{H}} \mathbf{H}(\boldsymbol{\theta})^{\mathrm{H}}`,
`\|\mathbf{G}\|_F^2 = M_s`, and `|\theta_n| = 1`. -/
def IsAdmmReformulationSol {Mr Mi Mt Ms : ℕ} (P σnSq : ℝ)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ)
    (θ : Fin Mi → ℂ) (Y : Matrix (Fin Mr) (Fin Mr) ℂ) : Prop :=
  Y = effectiveCovariance (snrFactor P σnSq Ms) (effectiveChannel H1 Hm H2 θ) G ∧
    IsTransmitPowerFeasible G ∧ IsUnitModulusPhase θ ∧
    ∀ (G' : Matrix (Fin Mt) (Fin Ms) ℂ) (θ' : Fin Mi → ℂ) (Y' : Matrix (Fin Mr) (Fin Mr) ℂ),
      Y' = effectiveCovariance (snrFactor P σnSq Ms) (effectiveChannel H1 Hm H2 θ') G' →
      IsTransmitPowerFeasible G' → IsUnitModulusPhase θ' →
      -Real.logb 2 Y.det.re ≤ -Real.logb 2 Y'.det.re

/-- Definitional characterization of `IsAdmmReformulationSol`. -/
theorem isAdmmReformulationSol_def {Mr Mi Mt Ms : ℕ} (P σnSq : ℝ)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ)
    (θ : Fin Mi → ℂ) (Y : Matrix (Fin Mr) (Fin Mr) ℂ) :
    IsAdmmReformulationSol P σnSq H1 Hm H2 G θ Y ↔
      Y = effectiveCovariance (snrFactor P σnSq Ms) (effectiveChannel H1 Hm H2 θ) G ∧
        IsTransmitPowerFeasible G ∧ IsUnitModulusPhase θ ∧
        ∀ (G' : Matrix (Fin Mt) (Fin Ms) ℂ) (θ' : Fin Mi → ℂ)
          (Y' : Matrix (Fin Mr) (Fin Mr) ℂ),
          Y' = effectiveCovariance (snrFactor P σnSq Ms) (effectiveChannel H1 Hm H2 θ') G' →
          IsTransmitPowerFeasible G' → IsUnitModulusPhase θ' →
          -Real.logb 2 Y.det.re ≤ -Real.logb 2 Y'.det.re :=
  Iff.rfl

/-- Exact equivalence between the original spectral efficiency maximization problem and its
auxiliary-variable ADMM reformulation for `0 < P`, `0 < \sigma_n^2`, and `0 < M_s`. -/
theorem spectralEfficiencyMax_iff_admmReformulationSol {Mr Mi Mt Ms : ℕ} {P σnSq : ℝ}
    (hP : 0 < P) (hσ : 0 < σnSq) (hMs : 0 < Ms)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ)
    (θ : Fin Mi → ℂ) :
    IsSpectralEfficiencyMax P σnSq H1 Hm H2 G θ ↔
      IsAdmmReformulationSol P σnSq H1 Hm H2 G θ
        (effectiveCovariance (snrFactor P σnSq Ms) (effectiveChannel H1 Hm H2 θ) G) := by
  have hC : 0 < snrFactor P σnSq Ms := snrFactor_pos hP hσ hMs
  set Y := effectiveCovariance (snrFactor P σnSq Ms) (effectiveChannel H1 Hm H2 θ) G
  have hYpos : 0 < Y.det.re := det_effectiveCovariance_pos hC.le _ _
  rw [isSpectralEfficiencyMax_def, isAdmmReformulationSol_def]
  constructor
  · rintro ⟨hG, hθ, hmax⟩
    refine ⟨rfl, hG, hθ, fun G' θ' Y' hY' hG' hθ' ↦ ?_⟩
    have hle : spectralEfficiency P σnSq H1 Hm H2 θ' G' ≤
        spectralEfficiency P σnSq H1 Hm H2 θ G := hmax G' θ' hG' hθ'
    rw [spectralEfficiency_def, spectralEfficiency_def, ← hY'] at hle
    exact neg_le_neg hle
  · rintro ⟨-, hG, hθ, hmin⟩
    refine ⟨hG, hθ, fun G' θ' hG' hθ' ↦ ?_⟩
    set Y' := effectiveCovariance (snrFactor P σnSq Ms) (effectiveChannel H1 Hm H2 θ') G'
    have hY'pos : 0 < Y'.det.re := det_effectiveCovariance_pos hC.le _ _
    have hle : -Real.logb 2 Y.det.re ≤ -Real.logb 2 Y'.det.re :=
      hmin G' θ' Y' rfl hG' hθ'
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog_le : Real.log Y'.det.re ≤ Real.log Y.det.re := by
      have h1 : Real.log Y'.det.re / Real.log 2 ≤ Real.log Y.det.re / Real.log 2 := by
        simpa only [Real.logb] using neg_le_neg_iff.mp hle
      exact (div_le_div_iff_of_pos_right hlog2).mp h1
    have hdet : Y'.det.re ≤ Y.det.re := (Real.log_le_log_iff hY'pos hYpos).mp hlog_le
    rw [spectralEfficiency_def, spectralEfficiency_def, Real.logb, Real.logb]
    exact div_le_div_of_nonneg_right ((Real.log_le_log_iff hY'pos hYpos).mpr hdet) hlog2.le

/-- Global existence of an optimal solution `(G, \theta, Y)` to the auxiliary-variable ADMM
reformulation Eq. (3) for `0 < P`, `0 < \sigma_n^2`, `0 < M_t`, and `0 < M_s`. -/
theorem exists_isAdmmReformulationSol {Mr Mi Mt Ms : ℕ} {P σnSq : ℝ}
    (hP : 0 < P) (hσ : 0 < σnSq) (hMt : 0 < Mt) (hMs : 0 < Ms)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) :
    ∃ (G : Matrix (Fin Mt) (Fin Ms) ℂ) (θ : Fin Mi → ℂ)
      (Y : Matrix (Fin Mr) (Fin Mr) ℂ),
      IsAdmmReformulationSol P σnSq H1 Hm H2 G θ Y := by
  obtain ⟨G, θ, hmax⟩ := exists_isSpectralEfficiencyMax hP.le hσ.le hMt hMs H1 Hm H2
  exact ⟨G, θ, effectiveCovariance (snrFactor P σnSq Ms) (effectiveChannel H1 Hm H2 θ) G,
    (spectralEfficiencyMax_iff_admmReformulationSol hP hσ hMs H1 Hm H2 G θ).mp hmax⟩

end AdmmReformulation

/-! ### Augmented Lagrangian and Scaled Dual Variable Update (Section III-A) -/

section AugmentedLagrangian

/-- Scaled augmented Lagrangian function for the ADMM reformulation:
`\mathcal{L}_\rho(\mathbf{G}, \mathbf{Y}, \boldsymbol{\theta}, \mathbf{Z}) =
-\ln \det(\mathbf{Y}) + \frac{\rho}{2} \|\mathbf{Y} - \mathbf{I}_{M_r} -
C \mathbf{H}(\boldsymbol{\theta}) \mathbf{G} \mathbf{G}^{\mathrm{H}}
\mathbf{H}(\boldsymbol{\theta})^{\mathrm{H}} + \mathbf{Z}\|_F^2`. -/
def augmentedLagrangian {Mr Mi Mt Ms : ℕ} (ρ C : ℝ)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ)
    (Y : Matrix (Fin Mr) (Fin Mr) ℂ) (θ : Fin Mi → ℂ)
    (Z : Matrix (Fin Mr) (Fin Mr) ℂ) : ℝ :=
  -Real.log Y.det.re +
    (ρ / 2) * ‖Y - effectiveCovariance C (effectiveChannel H1 Hm H2 θ) G + Z‖ ^ 2

/-- Definitional expansion of `augmentedLagrangian`. -/
theorem augmentedLagrangian_def {Mr Mi Mt Ms : ℕ} (ρ C : ℝ)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ)
    (Y : Matrix (Fin Mr) (Fin Mr) ℂ) (θ : Fin Mi → ℂ)
    (Z : Matrix (Fin Mr) (Fin Mr) ℂ) :
    augmentedLagrangian ρ C H1 Hm H2 G Y θ Z =
      -Real.log Y.det.re +
        (ρ / 2) * ‖Y - effectiveCovariance C (effectiveChannel H1 Hm H2 θ) G + Z‖ ^ 2 :=
  rfl

/-- Direct bridge showing that `augmentedLagrangian` agrees identically with `auxSubproblemObj`
evaluated at the effective channel `effectiveChannel H1 Hm H2 θ`. -/
theorem augmentedLagrangian_eq_auxSubproblemObj {Mr Mi Mt Ms : ℕ} (ρ C : ℝ)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ)
    (Y : Matrix (Fin Mr) (Fin Mr) ℂ) (θ : Fin Mi → ℂ)
    (Z : Matrix (Fin Mr) (Fin Mr) ℂ) :
    augmentedLagrangian ρ C H1 Hm H2 G Y θ Z =
      auxSubproblemObj ρ C (effectiveChannel H1 Hm H2 θ) G Z Y := by
  rw [augmentedLagrangian_def, auxSubproblemObj_def, effectiveCovariance_def]
  have hmat :
      Y - (1 + (C : ℂ) • (effectiveChannel H1 Hm H2 θ * G * Gᴴ *
        (effectiveChannel H1 Hm H2 θ)ᴴ)) + Z =
      Y - 1 - (C : ℂ) • (effectiveChannel H1 Hm H2 θ * G * Gᴴ *
        (effectiveChannel H1 Hm H2 θ)ᴴ) + Z := by
    abel
  rw [hmat]

/-- On the feasible manifold `Y = I_{M_r} + C H(\theta) G G^H H(\theta)^H` with zero scaled dual
variable `Z = 0`, the augmented Lagrangian reduces to `-\ln(2) R`. -/
theorem augmentedLagrangian_on_feasible_zero_dual {Mr Mi Mt Ms : ℕ} (ρ P σnSq : ℝ)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ)
    (Y : Matrix (Fin Mr) (Fin Mr) ℂ) (θ : Fin Mi → ℂ)
    (hY : Y = effectiveCovariance (snrFactor P σnSq Ms) (effectiveChannel H1 Hm H2 θ) G) :
    augmentedLagrangian ρ (snrFactor P σnSq Ms) H1 Hm H2 G Y θ 0 =
      -Real.log 2 * spectralEfficiency P σnSq H1 Hm H2 θ G := by
  rw [augmentedLagrangian_def, spectralEfficiency_def, Real.logb, ← hY, sub_self, add_zero,
    norm_zero, sq, mul_zero, mul_zero, add_zero]
  have hlog2 : Real.log 2 ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  field_simp

/-- For `0 < \rho`, comparing the augmented Lagrangian in `\theta` with `(G, Y, Z)` fixed is
equivalent to comparing the quadratic Frobenius penalty
`\|Y - I_{M_r} - C H(\theta) G G^H H(\theta)^H + Z\|_F^2` (matching Eq. (5c) and Eq. (11)). -/
theorem augmentedLagrangian_theta_le_iff {Mr Mi Mt Ms : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (C : ℝ)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ)
    (Y : Matrix (Fin Mr) (Fin Mr) ℂ) (θ1 θ2 : Fin Mi → ℂ)
    (Z : Matrix (Fin Mr) (Fin Mr) ℂ) :
    augmentedLagrangian ρ C H1 Hm H2 G Y θ1 Z ≤
      augmentedLagrangian ρ C H1 Hm H2 G Y θ2 Z ↔
      ‖Y - effectiveCovariance C (effectiveChannel H1 Hm H2 θ1) G + Z‖ ^ 2 ≤
        ‖Y - effectiveCovariance C (effectiveChannel H1 Hm H2 θ2) G + Z‖ ^ 2 := by
  rw [augmentedLagrangian_def, augmentedLagrangian_def, add_le_add_iff_left,
    mul_le_mul_iff_right₀ (half_pos hρ)]

/-- ADMM scaled dual variable update:
`\mathbf{Z}^{k+1} = \mathbf{Z}^k + \mathbf{Y}^{k+1} - \mathbf{I}_{M_r} -
C \mathbf{H} \mathbf{G} \mathbf{G}^{\mathrm{H}} \mathbf{H}^{\mathrm{H}}`. -/
def admmDualUpdate {Mr Mt Ms : ℕ} (C : ℝ) (H : Matrix (Fin Mr) (Fin Mt) ℂ)
    (G : Matrix (Fin Mt) (Fin Ms) ℂ) (Y Z : Matrix (Fin Mr) (Fin Mr) ℂ) :
    Matrix (Fin Mr) (Fin Mr) ℂ :=
  Z + Y - effectiveCovariance C H G

/-- Definitional expansion of `admmDualUpdate`. -/
theorem admmDualUpdate_def {Mr Mt Ms : ℕ} (C : ℝ) (H : Matrix (Fin Mr) (Fin Mt) ℂ)
    (G : Matrix (Fin Mt) (Fin Ms) ℂ) (Y Z : Matrix (Fin Mr) (Fin Mr) ℂ) :
    admmDualUpdate C H G Y Z = Z + Y - effectiveCovariance C H G :=
  rfl

/-- Expanded component form of `admmDualUpdate` matching `Z + Y - I_{M_r} - C H G G^H H^H`. -/
theorem admmDualUpdate_eq_sub_sub {Mr Mt Ms : ℕ} (C : ℝ) (H : Matrix (Fin Mr) (Fin Mt) ℂ)
    (G : Matrix (Fin Mt) (Fin Ms) ℂ) (Y Z : Matrix (Fin Mr) (Fin Mr) ℂ) :
    admmDualUpdate C H G Y Z = Z + Y - 1 - (C : ℂ) • (H * G * Gᴴ * Hᴴ) := by
  rw [admmDualUpdate_def, effectiveCovariance_def]
  abel

/-- The ADMM scaled dual variable update preserves Hermiticity whenever `Y` and `Z` are
Hermitian. -/
theorem isHermitian_admmDualUpdate {Mr Mt Ms : ℕ} (C : ℝ) (H : Matrix (Fin Mr) (Fin Mt) ℂ)
    (G : Matrix (Fin Mt) (Fin Ms) ℂ) {Y Z : Matrix (Fin Mr) (Fin Mr) ℂ}
    (hY : Y.IsHermitian) (hZ : Z.IsHermitian) :
    (admmDualUpdate C H G Y Z).IsHermitian := by
  rw [admmDualUpdate_def]
  exact (hZ.add hY).sub (isHermitian_effectiveCovariance C H G)

/-- Fixed-point characterization of the ADMM dual update: `Z^{k+1} = Z^k` if and only if
primal feasibility `Y = I_{M_r} + C H G G^H H^H` holds. -/
theorem admmDualUpdate_eq_self_iff {Mr Mt Ms : ℕ} (C : ℝ) (H : Matrix (Fin Mr) (Fin Mt) ℂ)
    (G : Matrix (Fin Mt) (Fin Ms) ℂ) (Y Z : Matrix (Fin Mr) (Fin Mr) ℂ) :
    admmDualUpdate C H G Y Z = Z ↔ Y = effectiveCovariance C H G := by
  rw [admmDualUpdate_def, sub_eq_iff_eq_add, add_comm Z Y,
    add_comm Z (effectiveCovariance C H G), add_right_cancel_iff]

end AugmentedLagrangian

/-! ### Precoder Subproblem and SVD Water-Filling Precoding (Section III-B) -/

section PrecoderSubproblem

/-- Quadratic Frobenius objective for the ADMM precoder subproblem:
`\|\mathbf{Y} - \mathbf{I}_{M_r} - C \mathbf{H} \mathbf{G} \mathbf{G}^{\mathrm{H}}
\mathbf{H}^{\mathrm{H}} + \mathbf{Z}\|_F^2`. -/
def precoderSubproblemObj {Mr Mt Ms : ℕ} (C : ℝ) (H : Matrix (Fin Mr) (Fin Mt) ℂ)
    (Y Z : Matrix (Fin Mr) (Fin Mr) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ) : ℝ :=
  ‖Y - effectiveCovariance C H G + Z‖ ^ 2

/-- Definitional expansion of `precoderSubproblemObj`. -/
theorem precoderSubproblemObj_def {Mr Mt Ms : ℕ} (C : ℝ) (H : Matrix (Fin Mr) (Fin Mt) ℂ)
    (Y Z : Matrix (Fin Mr) (Fin Mr) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ) :
    precoderSubproblemObj C H Y Z G = ‖Y - effectiveCovariance C H G + Z‖ ^ 2 :=
  rfl

/-- For `0 < \rho`, comparing the augmented Lagrangian in `G` with `(Y, \theta, Z)` fixed is
equivalent to comparing `precoderSubproblemObj`. -/
theorem augmentedLagrangian_G_le_iff {Mr Mi Mt Ms : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (C : ℝ)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (G1 G2 : Matrix (Fin Mt) (Fin Ms) ℂ)
    (Y : Matrix (Fin Mr) (Fin Mr) ℂ) (θ : Fin Mi → ℂ)
    (Z : Matrix (Fin Mr) (Fin Mr) ℂ) :
    augmentedLagrangian ρ C H1 Hm H2 G1 Y θ Z ≤
      augmentedLagrangian ρ C H1 Hm H2 G2 Y θ Z ↔
      precoderSubproblemObj C (effectiveChannel H1 Hm H2 θ) Y Z G1 ≤
        precoderSubproblemObj C (effectiveChannel H1 Hm H2 θ) Y Z G2 := by
  rw [augmentedLagrangian_def, augmentedLagrangian_def, precoderSubproblemObj_def,
    precoderSubproblemObj_def, add_le_add_iff_left, mul_le_mul_iff_right₀ (half_pos hρ)]

/-- Water-filling power allocation function for singular values `\sigma : \mathrm{Fin}\,M_s \to
\mathbb{R}`, SNR scaling factor `C`, and water level `\mu \in \mathbb{R}`, returning `0` on
vanishing singular values `\sigma_j = 0`. -/
def waterFillPowerFun {Ms : ℕ} (C : ℝ) (σ : Fin Ms → ℝ) (μ : ℝ) (j : Fin Ms) : ℝ :=
  if σ j = 0 then 0 else max 0 (μ - (C * (σ j) ^ 2)⁻¹)

/-- Definitional expansion of `waterFillPowerFun`. -/
theorem waterFillPowerFun_def {Ms : ℕ} (C : ℝ) (σ : Fin Ms → ℝ) (μ : ℝ) (j : Fin Ms) :
    waterFillPowerFun C σ μ j =
      if σ j = 0 then 0 else max 0 (μ - (C * (σ j) ^ 2)⁻¹) :=
  rfl

/-- Pointwise evaluation of `waterFillPowerFun`. -/
@[simp, grind =]
theorem waterFillPowerFun_apply {Ms : ℕ} (C : ℝ) (σ : Fin Ms → ℝ) (μ : ℝ) (j : Fin Ms) :
    waterFillPowerFun C σ μ j =
      if σ j = 0 then 0 else max 0 (μ - (C * (σ j) ^ 2)⁻¹) :=
  rfl

/-- Water-filling power allocation predicate: `p_j \ge 0` for all `j`,
`\sum_{j=1}^{M_s} p_j = M_s`, and `p_j = \mathrm{waterFillPowerFun}(C, \sigma, \mu, j)` for
some water level `\mu \in \mathbb{R}`. -/
def IsWaterFillingPower {Ms : ℕ} (C : ℝ) (σ : Fin Ms → ℝ) (p : Fin Ms → ℝ) : Prop :=
  (∀ j, 0 ≤ p j) ∧ (∑ j : Fin Ms, p j = (Ms : ℝ)) ∧
    ∃ μ : ℝ, ∀ j : Fin Ms, p j = waterFillPowerFun C σ μ j

/-- Definitional characterization of `IsWaterFillingPower`. -/
theorem isWaterFillingPower_def {Ms : ℕ} (C : ℝ) (σ : Fin Ms → ℝ) (p : Fin Ms → ℝ) :
    IsWaterFillingPower C σ p ↔
      (∀ j, 0 ≤ p j) ∧ (∑ j : Fin Ms, p j = (Ms : ℝ)) ∧
        ∃ μ : ℝ, ∀ j : Fin Ms, p j = waterFillPowerFun C σ μ j :=
  Iff.rfl

/-- Pointwise equivalence between `waterFillPowerFun` and the canonical water-filling power
allocation `InformationTheory.waterfillPower` at channel gain `C * \sigma_j^2`. -/
theorem waterFillPowerFun_eq_waterfillPower {Ms : ℕ} {C : ℝ} (hC : 0 < C)
    (σ : Fin Ms → ℝ) (μ : ℝ) (j : Fin Ms) (hσ : 0 ≤ σ j) :
    waterFillPowerFun C σ μ j = InformationTheory.waterfillPower μ (C * (σ j) ^ 2) := by
  rw [waterFillPowerFun_def, InformationTheory.waterfillPower_def]
  rcases eq_or_lt_of_le hσ with hj0 | hjpos
  · simp [← hj0]
  · have hgain : 0 < C * (σ j) ^ 2 := mul_pos hC (sq_pos_of_pos hjpos)
    simp [hjpos.ne', hgain, max_comm]

/-- Canonical characterization and uniqueness of `IsWaterFillingPower`: for `0 < C`, `0 < M_s`,
`\sigma_j \ge 0`, and at least one nonzero singular value, `p` is a water-filling power
allocation if and only if `p_j = \mathrm{waterfillPower}(\mathrm{waterfillLevel}(g, M_s), g_j)`
where `g_j = C \sigma_j^2`. -/
theorem isWaterFillingPower_iff_eq_waterfillPower {Ms : ℕ} {C : ℝ} (hC : 0 < C) (hMs : 0 < Ms)
    (σ p : Fin Ms → ℝ) (hσ : ∀ j, 0 ≤ σ j) (hnz : ∃ j : Fin Ms, σ j ≠ 0) :
    IsWaterFillingPower C σ p ↔
      p = fun j ↦
        InformationTheory.waterfillPower
          (InformationTheory.waterfillLevel (fun i ↦ C * (σ i) ^ 2) Ms)
          (C * (σ j) ^ 2) := by
  set g : Fin Ms → ℝ := fun i ↦ C * (σ i) ^ 2
  have hMs_pos : (0 : ℝ) < (Ms : ℝ) := Nat.cast_pos.mpr hMs
  obtain ⟨j0, hj0⟩ := hnz
  have hg_pos : ∃ i : Fin Ms, 0 < g i := ⟨j0, mul_pos hC (sq_pos_of_ne_zero hj0)⟩
  rw [isWaterFillingPower_def]
  constructor
  · rintro ⟨-, hsum, μ, hμ⟩
    have htot : InformationTheory.waterfillTotalPower g μ = (Ms : ℝ) := by
      rw [InformationTheory.waterfillTotalPower_def]
      calc ∑ j : Fin Ms, InformationTheory.waterfillPower μ (g j)
          = ∑ j : Fin Ms, p j := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hμ j, waterFillPowerFun_eq_waterfillPower hC σ μ j (hσ j)]
        _ = (Ms : ℝ) := hsum
    have hlevel : InformationTheory.waterfillLevel g (Ms : ℝ) = μ :=
      InformationTheory.waterfillLevel_unique g hMs_pos htot
    ext j
    rw [hlevel, hμ j, waterFillPowerFun_eq_waterfillPower hC σ μ j (hσ j)]
  · rintro rfl
    set ν : ℝ := InformationTheory.waterfillLevel g (Ms : ℝ)
    refine ⟨fun j ↦ InformationTheory.waterfillPower_nonneg ν (g j), ?_, ⟨ν, fun j ↦ ?_⟩⟩
    · rw [← InformationTheory.waterfillTotalPower_def]
      exact InformationTheory.waterfillTotalPower_waterfillLevel g hg_pos hMs_pos
    · exact (waterFillPowerFun_eq_waterfillPower hC σ ν j (hσ j)).symm

private lemma waterFillPowerFun_nonneg {Ms : ℕ} (C : ℝ) (σ : Fin Ms → ℝ) (μ : ℝ) (j : Fin Ms) :
    0 ≤ waterFillPowerFun C σ μ j := by
  rw [waterFillPowerFun_def]
  split_ifs
  · exact le_rfl
  · exact le_max_left _ _

/-- Existence of a valid water-filling power allocation via the Intermediate Value Theorem
whenever `0 < C`, `0 < M_s`, and at least one singular value is nonzero. -/
theorem exists_isWaterFillingPower {Ms : ℕ} {C : ℝ} (hC : 0 < C) (hMs : 0 < Ms)
    (σ : Fin Ms → ℝ) (hσ : ∃ j : Fin Ms, σ j ≠ 0) :
    ∃ p : Fin Ms → ℝ, IsWaterFillingPower C σ p := by
  obtain ⟨j0, hj0⟩ := hσ
  let S : ℝ → ℝ := fun μ ↦ ∑ j : Fin Ms, waterFillPowerFun C σ μ j
  have hS_cont : Continuous S := by
    refine continuous_fin_sum fun j ↦ ?_
    by_cases hj : σ j = 0
    · simp only [waterFillPowerFun_def, hj, ↓reduceIte]
      exact continuous_const
    · simp only [waterFillPowerFun_def, hj, ↓reduceIte]
      exact continuous_const.max (continuous_id.sub continuous_const)
  have hS0 : S 0 = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [waterFillPowerFun_def]
    split_ifs with hj
    · rfl
    · have hinv : 0 < (C * (σ j) ^ 2)⁻¹ := inv_pos.mpr (mul_pos hC (sq_pos_of_ne_zero hj))
      exact max_eq_left (by linarith)
  let μ1 : ℝ := (Ms : ℝ) + (C * (σ j0) ^ 2)⁻¹
  have hinv0 : 0 < (C * (σ j0) ^ 2)⁻¹ := inv_pos.mpr (mul_pos hC (sq_pos_of_ne_zero hj0))
  have hμ1_nonneg : 0 ≤ μ1 := by positivity
  have hS1 : (Ms : ℝ) ≤ S μ1 := by
    have hterm : (Ms : ℝ) ≤ waterFillPowerFun C σ μ1 j0 := by
      rw [waterFillPowerFun_def]
      split_ifs with h0
      · exact absurd h0 hj0
      · have hsub : μ1 - (C * (σ j0) ^ 2)⁻¹ = (Ms : ℝ) := by dsimp [μ1]; ring
        rw [hsub]
        exact le_max_right _ _
    exact hterm.trans (Finset.single_le_sum (fun j _ ↦ waterFillPowerFun_nonneg C σ μ1 j)
      (Finset.mem_univ j0))
  have hmem : (Ms : ℝ) ∈ Set.Icc (S 0) (S μ1) := by
    rw [hS0]
    exact ⟨Nat.cast_nonneg Ms, hS1⟩
  obtain ⟨μ, -, hSμ⟩ := intermediate_value_Icc hμ1_nonneg hS_cont.continuousOn hmem
  exact ⟨fun j ↦ waterFillPowerFun C σ μ j,
    fun j ↦ waterFillPowerFun_nonneg C σ μ j, hSμ, ⟨μ, fun _ ↦ rfl⟩⟩

/-- Truncated-SVD water-filling transmit precoding matrix
`\mathbf{G} = \mathbf{V} \boldsymbol{A}^{1/2}` with `\boldsymbol{A} = \mathrm{diag}(p)`. -/
def svdPrecoder {Mt Ms : ℕ} (V : Matrix (Fin Mt) (Fin Ms) ℂ) (p : Fin Ms → ℝ) :
    Matrix (Fin Mt) (Fin Ms) ℂ :=
  V * Matrix.diagonal (fun j ↦ ((Real.sqrt (p j) : ℝ) : ℂ))

/-- Definitional expansion of `svdPrecoder`. -/
theorem svdPrecoder_def {Mt Ms : ℕ} (V : Matrix (Fin Mt) (Fin Ms) ℂ) (p : Fin Ms → ℝ) :
    svdPrecoder V p = V * Matrix.diagonal (fun j ↦ ((Real.sqrt (p j) : ℝ) : ℂ)) :=
  rfl

/-- Entrywise evaluation of `svdPrecoder`. -/
@[simp, grind =]
theorem svdPrecoder_apply {Mt Ms : ℕ} (V : Matrix (Fin Mt) (Fin Ms) ℂ) (p : Fin Ms → ℝ)
    (i : Fin Mt) (j : Fin Ms) :
    svdPrecoder V p i j = V i j * ((Real.sqrt (p j) : ℝ) : ℂ) := by
  rw [svdPrecoder_def, Matrix.mul_diagonal]

/-- When `V^H V = I_{M_s}`, `p_j \ge 0`, and `\sum_{j=1}^{M_s} p_j = M_s`, the SVD precoder
`\mathbf{G} = \mathbf{V} \boldsymbol{A}^{1/2}` satisfies the transmit power constraint
`\|\mathbf{G}\|_F^2 = M_s`. -/
theorem isTransmitPowerFeasible_svdPrecoder {Mt Ms : ℕ}
    (V : Matrix (Fin Mt) (Fin Ms) ℂ) (p : Fin Ms → ℝ)
    (hV : Vᴴ * V = 1) (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j : Fin Ms, p j = (Ms : ℝ)) :
    IsTransmitPowerFeasible (svdPrecoder V p) := by
  rw [isTransmitPowerFeasible_def]
  apply Complex.ofReal_injective
  rw [frobenius_norm_sq_eq_trace, svdPrecoder_def]
  set Dsq : Matrix (Fin Ms) (Fin Ms) ℂ :=
    Matrix.diagonal (fun j ↦ ((Real.sqrt (p j) : ℝ) : ℂ))
  have hDsqH : Dsqᴴ = Dsq := (isHermitian_diagonal_ofReal (fun j ↦ Real.sqrt (p j))).eq
  have hDsq_mul : Dsq * Dsq = Matrix.diagonal (fun j ↦ (p j : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1 with j
    exact_mod_cast Real.mul_self_sqrt (hp j)
  have hprod : (V * Dsq)ᴴ * (V * Dsq) = Matrix.diagonal (fun j ↦ (p j : ℂ)) := by
    calc (V * Dsq)ᴴ * (V * Dsq)
        = Dsqᴴ * (Vᴴ * V) * Dsq := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Matrix.diagonal (fun j ↦ (p j : ℂ)) := by
            rw [hV, Matrix.mul_one, hDsqH, hDsq_mul]
  rw [hprod, Matrix.trace_diagonal, ← Complex.ofReal_sum, hsum]

/-- Outer-product identity under the truncated SVD `\mathbf{H} = \mathbf{U} \boldsymbol{\Lambda}
\mathbf{V}^{\mathrm{H}}` and precoder `\mathbf{G} = \mathbf{V} \boldsymbol{A}^{1/2}`:
`\mathbf{H}\mathbf{G}\mathbf{G}^{\mathrm{H}}\mathbf{H}^{\mathrm{H}} =
\mathbf{U}\boldsymbol{\Lambda}\boldsymbol{A}\boldsymbol{\Lambda}\mathbf{U}^{\mathrm{H}}`. -/
theorem effectiveChannel_mul_svdPrecoder_outer {Mr Mt Ms : ℕ}
    (H : Matrix (Fin Mr) (Fin Mt) ℂ)
    (U : Matrix (Fin Mr) (Fin Ms) ℂ) (V : Matrix (Fin Mt) (Fin Ms) ℂ)
    (σ p : Fin Ms → ℝ)
    (hH : H = U * Matrix.diagonal (fun j ↦ (σ j : ℂ)) * Vᴴ)
    (hV : Vᴴ * V = 1) (hp : ∀ j, 0 ≤ p j) :
    H * svdPrecoder V p * (svdPrecoder V p)ᴴ * Hᴴ =
      U * Matrix.diagonal (fun j ↦ (σ j : ℂ)) * Matrix.diagonal (fun j ↦ (p j : ℂ)) *
        Matrix.diagonal (fun j ↦ (σ j : ℂ)) * Uᴴ := by
  set Dσ : Matrix (Fin Ms) (Fin Ms) ℂ := Matrix.diagonal (fun j ↦ (σ j : ℂ))
  set Dsq : Matrix (Fin Ms) (Fin Ms) ℂ :=
    Matrix.diagonal (fun j ↦ ((Real.sqrt (p j) : ℝ) : ℂ))
  set Dp : Matrix (Fin Ms) (Fin Ms) ℂ := Matrix.diagonal (fun j ↦ (p j : ℂ))
  have hDσH : Dσᴴ = Dσ := (isHermitian_diagonal_ofReal σ).eq
  have hDsqH : Dsqᴴ = Dsq := (isHermitian_diagonal_ofReal (fun j ↦ Real.sqrt (p j))).eq
  have hDsq_mul : Dsq * Dsq = Dp := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1 with j
    exact_mod_cast Real.mul_self_sqrt (hp j)
  have hHH : Hᴴ = V * Dσ * Uᴴ := by
    rw [hH]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hDσH,
      Matrix.mul_assoc]
  have hGH : (svdPrecoder V p)ᴴ = Dsq * Vᴴ := by
    rw [svdPrecoder_def]
    simp only [Matrix.conjTranspose_mul]
    change Dsqᴴ * Vᴴ = Dsq * Vᴴ
    rw [hDsqH]
  rw [hGH, hHH, hH, svdPrecoder_def]
  calc (U * Dσ * Vᴴ) * (V * Dsq) * (Dsq * Vᴴ) * (V * Dσ * Uᴴ)
      = U * Dσ * (Vᴴ * V) * (Dsq * Dsq) * (Vᴴ * V) * Dσ * Uᴴ := by
          simp only [Matrix.mul_assoc]
    _ = U * Dσ * Dp * Dσ * Uᴴ := by
          rw [hV, hDsq_mul, Matrix.mul_one, Matrix.mul_one]

private lemma waterFill_waterLevel_pos {Ms : ℕ} {C : ℝ} (hC : 0 < C) (hMs : 0 < Ms)
    {σ p : Fin Ms → ℝ} (hp : IsWaterFillingPower C σ p) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ j : Fin Ms, p j = waterFillPowerFun C σ μ j := by
  obtain ⟨-, hsum, μ, hμ⟩ := hp
  refine ⟨μ, ?_, hμ⟩
  by_contra hle
  push Not at hle
  have hzero : ∀ j : Fin Ms, p j = 0 := by
    intro j
    rw [hμ j, waterFillPowerFun_def]
    split_ifs with hj
    · rfl
    · have hinv : 0 < (C * (σ j) ^ 2)⁻¹ := inv_pos.mpr (mul_pos hC (sq_pos_of_ne_zero hj))
      exact max_eq_left (by linarith)
  have hsum0 : (Ms : ℝ) = 0 := by
    rw [← hsum]
    exact Finset.sum_eq_zero fun j _ ↦ hzero j
  exact (Nat.cast_pos.mpr hMs).ne' hsum0

private lemma sum_log_one_add_le_waterFill {Ms : ℕ} {C : ℝ} (hC : 0 < C) (hMs : 0 < Ms)
    {σ p q : Fin Ms → ℝ} (hσ : ∀ j, 0 ≤ σ j) (hp : IsWaterFillingPower C σ p)
    (hq : ∀ j, 0 ≤ q j) (hq_sum : ∑ j : Fin Ms, q j ≤ (Ms : ℝ)) :
    ∑ j : Fin Ms, Real.log (1 + C * (σ j) ^ 2 * q j) ≤
      ∑ j : Fin Ms, Real.log (1 + C * (σ j) ^ 2 * p j) := by
  obtain ⟨μ, hμ_pos, hμ⟩ := waterFill_waterLevel_pos hC hMs hp
  obtain ⟨hp_nonneg, hp_sum, -⟩ := hp
  have hpt : ∀ j : Fin Ms,
      Real.log (1 + C * (σ j) ^ 2 * q j) - Real.log (1 + C * (σ j) ^ 2 * p j) ≤
        μ⁻¹ * (q j - p j) := by
    intro j
    set a : ℝ := C * (σ j) ^ 2
    have ha_nonneg : 0 ≤ a := mul_nonneg hC.le (sq_nonneg (σ j))
    have h1q : 0 < 1 + a * q j := by linarith [mul_nonneg ha_nonneg (hq j)]
    have h1p : 0 < 1 + a * p j := by linarith [mul_nonneg ha_nonneg (hp_nonneg j)]
    have hlog : Real.log (1 + a * q j) - Real.log (1 + a * p j) ≤
        a / (1 + a * p j) * (q j - p j) := by
      rw [← Real.log_div h1q.ne' h1p.ne']
      refine (Real.log_le_sub_one_of_pos (div_pos h1q h1p)).trans_eq ?_
      field_simp
      ring
    refine hlog.trans ?_
    by_cases hj : σ j = 0
    · have ha0 : a = 0 := by simp [a, hj]
      have hp0 : p j = 0 := by simp [hμ j, hj]
      rw [ha0, hp0, zero_div, zero_mul, sub_zero]
      exact mul_nonneg (inv_nonneg.mpr hμ_pos.le) (hq j)
    · have hσpos : 0 < σ j := lt_of_le_of_ne (hσ j) (Ne.symm hj)
      have ha_pos : 0 < a := mul_pos hC (sq_pos_of_pos hσpos)
      have hpj : p j = max 0 (μ - a⁻¹) := by
        simp only [hμ j, waterFillPowerFun_def, hj, ↓reduceIte, a]
      by_cases hcase : 0 ≤ μ - a⁻¹
      · have hp_eq : p j = μ - a⁻¹ := hpj.trans (max_eq_right hcase)
        have h1p_eq : 1 + a * p j = a * μ := by
          rw [hp_eq, mul_sub, mul_inv_cancel₀ ha_pos.ne']
          ring
        have hcoef : a / (1 + a * p j) = μ⁻¹ := by
          rw [h1p_eq]
          field_simp
        rw [hcoef]
      · push Not at hcase
        have hp_eq : p j = 0 := hpj.trans (max_eq_left hcase.le)
        have hle_inv : a ≤ μ⁻¹ := by
          rw [← inv_inv a]
          exact inv_anti₀ hμ_pos (by linarith)
        rw [hp_eq, mul_zero, add_zero, div_one, sub_zero]
        exact mul_le_mul_of_nonneg_right hle_inv (hq j)
  have hsum_le :
      (∑ j : Fin Ms, Real.log (1 + C * (σ j) ^ 2 * q j)) -
        (∑ j : Fin Ms, Real.log (1 + C * (σ j) ^ 2 * p j)) ≤
        μ⁻¹ * ((∑ j : Fin Ms, q j) - (∑ j : Fin Ms, p j)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ hpt j
  have hrhs : μ⁻¹ * ((∑ j : Fin Ms, q j) - (∑ j : Fin Ms, p j)) ≤ 0 := by
    rw [hp_sum]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hμ_pos.le) (sub_nonpos.mpr hq_sum)
  linarith

/-- **Global optimality of truncated-SVD water-filling precoding for fixed IRS phases**:
for `0 < P`, `0 < \sigma_n^2`, `0 < M_s`, and `\mathbf{H}(\boldsymbol{\theta}) =
\mathbf{U}\boldsymbol{\Lambda}\mathbf{V}^{\mathrm{H}}` with `\mathbf{U}^{\mathrm{H}}\mathbf{U} =
\mathbf{I}_{M_s}`, `\mathbf{V}^{\mathrm{H}}\mathbf{V} = \mathbf{I}_{M_s}`, `\sigma_j \ge 0`, and
water-filling power allocation `p`, the precoder `\mathbf{G}^* = \mathbf{V}\boldsymbol{A}^{1/2}`
is transmit-power feasible and globally maximizes the fixed-phase spectral efficiency over all
precoders `\mathbf{G}` with `\|\mathbf{G}\|_F^2 \le M_s`. -/
theorem svdPrecoder_maximizes_fixedPhase_spectralEfficiency {Mr Mi Mt Ms : ℕ}
    {P σnSq : ℝ} (hP : 0 < P) (hσn : 0 < σnSq) (hMs : 0 < Ms)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (θ : Fin Mi → ℂ)
    (U : Matrix (Fin Mr) (Fin Ms) ℂ) (V : Matrix (Fin Mt) (Fin Ms) ℂ)
    (σ p : Fin Ms → ℝ)
    (hH : effectiveChannel H1 Hm H2 θ = U * Matrix.diagonal (fun j ↦ (σ j : ℂ)) * Vᴴ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hσ : ∀ j, 0 ≤ σ j)
    (hp : IsWaterFillingPower (snrFactor P σnSq Ms) σ p) :
    let GStar := svdPrecoder V p
    IsTransmitPowerFeasible GStar ∧
      ∀ G : Matrix (Fin Mt) (Fin Ms) ℂ, ‖G‖ ^ 2 ≤ (Ms : ℝ) →
        spectralEfficiency P σnSq H1 Hm H2 θ G ≤
          spectralEfficiency P σnSq H1 Hm H2 θ GStar := by
  dsimp only
  set C : ℝ := snrFactor P σnSq Ms
  have hC : 0 < C := snrFactor_pos hP hσn hMs
  set H : Matrix (Fin Mr) (Fin Mt) ℂ := effectiveChannel H1 Hm H2 θ
  set GStar : Matrix (Fin Mt) (Fin Ms) ℂ := svdPrecoder V p
  refine ⟨isTransmitPowerFeasible_svdPrecoder V p hV hp.1 hp.2.1, fun G hG ↦ ?_⟩
  set Dσ : Matrix (Fin Ms) (Fin Ms) ℂ := Matrix.diagonal (fun j ↦ (σ j : ℂ))
  have hDσH : Dσᴴ = Dσ := (isHermitian_diagonal_ofReal σ).eq
  set B : Matrix (Fin Mt) (Fin Ms) ℂ → Matrix (Fin Ms) (Fin Ms) ℂ := fun X ↦ Vᴴ * X
  have hdet_red (X : Matrix (Fin Mt) (Fin Ms) ℂ) :
      (effectiveCovariance C H X).det =
        (1 + (C : ℂ) • ((Dσ * B X) * (Dσ * B X)ᴴ)).det := by
    rw [effectiveCovariance_def]
    have h1 : (C : ℂ) • (H * X * Xᴴ * Hᴴ) =
        U * ((C : ℂ) • ((Dσ * B X) * (Dσ * B X)ᴴ * Uᴴ)) := by
      rw [show H = U * Dσ * Vᴴ from hH]
      simp only [B, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hDσH,
        Matrix.mul_smul, Matrix.mul_assoc]
    have h2 : ((C : ℂ) • ((Dσ * B X) * (Dσ * B X)ᴴ * Uᴴ)) * U =
        (C : ℂ) • ((Dσ * B X) * (Dσ * B X)ᴴ) := by
      simp only [Matrix.smul_mul, Matrix.mul_assoc, hU, Matrix.mul_one]
    rw [h1, Matrix.det_one_add_mul_comm, h2]
  have hdet_star :
      (effectiveCovariance C H GStar).det.re =
        ∏ j : Fin Ms, (1 + C * (σ j) ^ 2 * p j) := by
    have houter : H * GStar * GStarᴴ * Hᴴ =
        U * Dσ * Matrix.diagonal (fun j ↦ (p j : ℂ)) * Dσ * Uᴴ :=
      effectiveChannel_mul_svdPrecoder_outer H U V σ p hH hV hp.1
    rw [effectiveCovariance_def, houter]
    have h1 : (C : ℂ) • (U * Dσ * Matrix.diagonal (fun j ↦ (p j : ℂ)) * Dσ * Uᴴ) =
        U * ((C : ℂ) • (Dσ * Matrix.diagonal (fun j ↦ (p j : ℂ)) * Dσ * Uᴴ)) := by
      simp only [Matrix.mul_smul, Matrix.mul_assoc]
    have h2 : ((C : ℂ) • (Dσ * Matrix.diagonal (fun j ↦ (p j : ℂ)) * Dσ * Uᴴ)) * U =
        (C : ℂ) • (Dσ * Matrix.diagonal (fun j ↦ (p j : ℂ)) * Dσ) := by
      simp only [Matrix.smul_mul, Matrix.mul_assoc, hU, Matrix.mul_one]
    rw [h1, Matrix.det_one_add_mul_comm, h2]
    have hdiag : (1 : Matrix (Fin Ms) (Fin Ms) ℂ) +
        (C : ℂ) • (Dσ * Matrix.diagonal (fun j ↦ (p j : ℂ)) * Dσ) =
        Matrix.diagonal (fun j ↦ ((1 + C * (σ j) ^ 2 * p j : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Dσ, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply,
          Matrix.mul_diagonal, Matrix.diagonal_apply_eq, smul_eq_mul]
        push_cast
        ring
      · simp [Dσ, hij]
    rw [hdiag, Matrix.det_diagonal]
    have hprod : (∏ j : Fin Ms, ((1 + C * (σ j) ^ 2 * p j : ℝ) : ℂ)) =
        ((∏ j : Fin Ms, (1 + C * (σ j) ^ 2 * p j) : ℝ) : ℂ) := by
      simp [Complex.ofReal_prod]
    exact (congrArg Complex.re hprod).trans (Complex.ofReal_re _)
  set M : Matrix (Fin Ms) (Fin Ms) ℂ := 1 + (C : ℂ) • ((Dσ * B G) * (Dσ * B G)ᴴ)
  have hM_posDef : M.PosDef :=
    Matrix.PosDef.one.add_posSemidef
      ((Matrix.posSemidef_self_mul_conjTranspose (Dσ * B G)).smul
        (RCLike.ofReal_nonneg.mpr hC.le))
  have hdiag_im (j : Fin Ms) : (M j j).im = 0 := (RCLike.pos_iff.mp hM_posDef.diag_pos).2
  have hdiag_eq (j : Fin Ms) : M j j = ((M j j).re : ℂ) :=
    Complex.ext rfl (by simp [hdiag_im j])
  let q : Fin Ms → ℝ := fun j ↦ ∑ k : Fin Ms, Complex.normSq (B G j k)
  have hM_diag_re (j : Fin Ms) : (M j j).re = 1 + C * (σ j) ^ 2 * q j := by
    have hentry : M j j = ((1 + C * (σ j) ^ 2 * q j : ℝ) : ℂ) := by
      have hdiag_mul : ((Dσ * B G) * (Dσ * B G)ᴴ) j j =
          ∑ k : Fin Ms, (Dσ * B G) j k * star ((Dσ * B G) j k) := by
        rw [Matrix.mul_apply]
        rfl
      have hM_eq : M j j = 1 + (C : ℂ) * ∑ k : Fin Ms, (Dσ * B G) j k * star ((Dσ * B G) j k) := by
        simp only [M, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul,
          hdiag_mul]
      have hterm (k : Fin Ms) : (Dσ * B G) j k * star ((Dσ * B G) j k) =
          (((σ j) ^ 2 * Complex.normSq (B G j k) : ℝ) : ℂ) := by
        have hjk : (Dσ * B G) j k = (σ j : ℂ) * B G j k := by simp [Dσ]
        have hconj : B G j k * star (B G j k) = ((Complex.normSq (B G j k) : ℝ) : ℂ) :=
          Complex.mul_conj (B G j k)
        rw [hjk, star_mul', RCLike.star_def, Complex.conj_ofReal]
        calc (σ j : ℂ) * B G j k * ((σ j : ℂ) * star (B G j k))
            = (σ j : ℂ) * (σ j : ℂ) * (B G j k * star (B G j k)) := by ring
          _ = (((σ j) ^ 2 * Complex.normSq (B G j k) : ℝ) : ℂ) := by
              rw [hconj]
              push_cast
              ring
      have hsum_eq : (∑ k : Fin Ms, (Dσ * B G) j k * star ((Dσ * B G) j k)) =
          (((σ j) ^ 2 * q j : ℝ) : ℂ) := by
        rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
        simp only [q, Complex.ofReal_mul, Complex.ofReal_sum, ← Finset.mul_sum]
      rw [hM_eq, hsum_eq]
      push_cast
      ring
    exact (congrArg Complex.re hentry).trans (Complex.ofReal_re _)
  have hHadamard : (effectiveCovariance C H G).det.re ≤
      ∏ j : Fin Ms, (1 + C * (σ j) ^ 2 * q j) := by
    have hle := Complex.re_le_re hM_posDef.posSemidef.det_le_prod_diag_of_fischer
    have hprod : (∏ j : Fin Ms, M j j) =
        ((∏ j : Fin Ms, (1 + C * (σ j) ^ 2 * q j) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [hdiag_eq j, hM_diag_re j]
    rw [hdet_red G]
    change M.det.re ≤ _
    rwa [hprod, Complex.ofReal_re] at hle
  have hq_nonneg : ∀ j, 0 ≤ q j := fun j ↦
    Finset.sum_nonneg fun k _ ↦ Complex.normSq_nonneg _
  have hq_sum : ∑ j : Fin Ms, q j ≤ (Ms : ℝ) := by
    have hnorm : ∑ j : Fin Ms, q j = ‖B G‖ ^ 2 :=
      (Matrix.frobenius_norm_sq_eq_sum_normSq (B G)).symm
    rw [hnorm]
    exact (norm_sq_conjTranspose_mul_le V hV G).trans hG
  have hdet_G_pos : 0 < (effectiveCovariance C H G).det.re :=
    det_effectiveCovariance_pos hC.le H G
  have hlog_G : Real.log (effectiveCovariance C H G).det.re ≤
      ∑ j : Fin Ms, Real.log (1 + C * (σ j) ^ 2 * q j) := by
    have hle := Real.log_le_log hdet_G_pos hHadamard
    have hpos : ∀ j ∈ (Finset.univ : Finset (Fin Ms)), 1 + C * (σ j) ^ 2 * q j ≠ 0 := by
      intro j _
      have hterm : 0 ≤ C * (σ j) ^ 2 * q j :=
        mul_nonneg (mul_nonneg hC.le (sq_nonneg (σ j))) (hq_nonneg j)
      linarith
    rwa [Real.log_prod hpos] at hle
  have hlog_star : Real.log (effectiveCovariance C H GStar).det.re =
      ∑ j : Fin Ms, Real.log (1 + C * (σ j) ^ 2 * p j) := by
    rw [hdet_star]
    have hpos : ∀ j ∈ (Finset.univ : Finset (Fin Ms)), 1 + C * (σ j) ^ 2 * p j ≠ 0 := by
      intro j _
      have hterm : 0 ≤ C * (σ j) ^ 2 * p j :=
        mul_nonneg (mul_nonneg hC.le (sq_nonneg (σ j))) (hp.1 j)
      linarith
    exact Real.log_prod hpos
  have hlog_le : Real.log (effectiveCovariance C H G).det.re ≤
      Real.log (effectiveCovariance C H GStar).det.re :=
    hlog_G.trans ((sum_log_one_add_le_waterFill hC hMs hσ hp hq_nonneg hq_sum).trans_eq
      hlog_star.symm)
  rw [spectralEfficiency_def, spectralEfficiency_def, Real.logb, Real.logb]
  exact div_le_div_of_nonneg_right hlog_le (Real.log_nonneg one_le_two)

private lemma det_re_effectiveCovariance_svdPrecoder {Mr Mt Ms : ℕ} (C : ℝ)
    (H : Matrix (Fin Mr) (Fin Mt) ℂ)
    (U : Matrix (Fin Mr) (Fin Ms) ℂ) (V : Matrix (Fin Mt) (Fin Ms) ℂ)
    (σ p : Fin Ms → ℝ)
    (hH : H = U * Matrix.diagonal (fun j ↦ (σ j : ℂ)) * Vᴴ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hp : ∀ j, 0 ≤ p j) :
    (effectiveCovariance C H (svdPrecoder V p)).det.re =
      ∏ j : Fin Ms, (1 + C * (σ j) ^ 2 * p j) := by
  set Dσ : Matrix (Fin Ms) (Fin Ms) ℂ := Matrix.diagonal (fun j ↦ (σ j : ℂ))
  have houter : H * svdPrecoder V p * (svdPrecoder V p)ᴴ * Hᴴ =
      U * Dσ * Matrix.diagonal (fun j ↦ (p j : ℂ)) * Dσ * Uᴴ :=
    effectiveChannel_mul_svdPrecoder_outer H U V σ p hH hV hp
  rw [effectiveCovariance_def, houter]
  have h1 : (C : ℂ) • (U * Dσ * Matrix.diagonal (fun j ↦ (p j : ℂ)) * Dσ * Uᴴ) =
      U * ((C : ℂ) • (Dσ * Matrix.diagonal (fun j ↦ (p j : ℂ)) * Dσ * Uᴴ)) := by
    simp only [Matrix.mul_smul, Matrix.mul_assoc]
  have h2 : ((C : ℂ) • (Dσ * Matrix.diagonal (fun j ↦ (p j : ℂ)) * Dσ * Uᴴ)) * U =
      (C : ℂ) • (Dσ * Matrix.diagonal (fun j ↦ (p j : ℂ)) * Dσ) := by
    simp only [Matrix.smul_mul, Matrix.mul_assoc, hU, Matrix.mul_one]
  rw [h1, Matrix.det_one_add_mul_comm, h2]
  have hdiag : (1 : Matrix (Fin Ms) (Fin Ms) ℂ) +
      (C : ℂ) • (Dσ * Matrix.diagonal (fun j ↦ (p j : ℂ)) * Dσ) =
      Matrix.diagonal (fun j ↦ ((1 + C * (σ j) ^ 2 * p j : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Dσ, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply,
        Matrix.mul_diagonal, Matrix.diagonal_apply_eq, smul_eq_mul]
      push_cast
      ring
    · simp [Dσ, hij]
  rw [hdiag, Matrix.det_diagonal]
  have hprod : (∏ j : Fin Ms, ((1 + C * (σ j) ^ 2 * p j : ℝ) : ℂ)) =
      ((∏ j : Fin Ms, (1 + C * (σ j) ^ 2 * p j) : ℝ) : ℂ) := by
    simp [Complex.ofReal_prod]
  exact (congrArg Complex.re hprod).trans (Complex.ofReal_re _)

/-- Exact equality between the achievable spectral efficiency of truncated-SVD water-filling
precoding and the canonical MIMO waterfilling capacity `InformationTheory.waterfillCapacity`. -/
theorem spectralEfficiency_svdPrecoder_eq_waterfillCapacity {Mr Mi Mt Ms : ℕ}
    {P σnSq : ℝ} (hP : 0 < P) (hσn : 0 < σnSq) (hMs : 0 < Ms)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (θ : Fin Mi → ℂ)
    (U : Matrix (Fin Mr) (Fin Ms) ℂ) (V : Matrix (Fin Mt) (Fin Ms) ℂ)
    (σ p : Fin Ms → ℝ)
    (hH : effectiveChannel H1 Hm H2 θ = U * Matrix.diagonal (fun j ↦ (σ j : ℂ)) * Vᴴ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hσ : ∀ j, 0 ≤ σ j)
    (hp : IsWaterFillingPower (snrFactor P σnSq Ms) σ p)
    (hnz : ∃ j : Fin Ms, σ j ≠ 0) :
    spectralEfficiency P σnSq H1 Hm H2 θ (svdPrecoder V p) =
      InformationTheory.waterfillCapacity (fun j ↦ snrFactor P σnSq Ms * (σ j) ^ 2) Ms := by
  set C : ℝ := snrFactor P σnSq Ms
  have hC : 0 < C := snrFactor_pos hP hσn hMs
  have hdet :
      (effectiveCovariance C (effectiveChannel H1 Hm H2 θ) (svdPrecoder V p)).det.re =
        ∏ j : Fin Ms, (1 + C * (σ j) ^ 2 * p j) :=
    det_re_effectiveCovariance_svdPrecoder C (effectiveChannel H1 Hm H2 θ) U V σ p hH hU hV hp.1
  have hpos : ∀ j ∈ (Finset.univ : Finset (Fin Ms)), 1 + C * (σ j) ^ 2 * p j ≠ 0 := by
    intro j _
    have hterm : 0 ≤ C * (σ j) ^ 2 * p j :=
      mul_nonneg (mul_nonneg hC.le (sq_nonneg (σ j))) (hp.1 j)
    linarith
  have hp_eq := (isWaterFillingPower_iff_eq_waterfillPower hC hMs σ p hσ hnz).mp hp
  rw [spectralEfficiency_def, hdet, Real.logb, Real.log_prod hpos, Finset.sum_div,
    InformationTheory.waterfillCapacity_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Real.logb, congrFun hp_eq j, mul_comm (C * (σ j) ^ 2)]

end PrecoderSubproblem

/-! ### Quadratic Frobenius Subproblem Analysis and Counterexample (Section III-B) -/

section DiscrepancyAnalysis

private lemma precoderSubproblemObj_svd_eq {Mr Mt Ms : ℕ} (C : ℝ)
    (H : Matrix (Fin Mr) (Fin Mt) ℂ)
    (U : Matrix (Fin Mr) (Fin Ms) ℂ) (V : Matrix (Fin Mt) (Fin Ms) ℂ)
    (σ μ p : Fin Ms → ℝ) (Y Z : Matrix (Fin Mr) (Fin Mr) ℂ)
    (hH : H = U * Matrix.diagonal (fun j ↦ (σ j : ℂ)) * Vᴴ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hTarget : Y - 1 + Z = U * Matrix.diagonal (fun j ↦ (μ j : ℂ)) * Uᴴ)
    (hp : ∀ j, 0 ≤ p j) :
    precoderSubproblemObj C H Y Z (svdPrecoder V p) =
      ∑ j : Fin Ms, (μ j - C * (σ j) ^ 2 * p j) ^ 2 := by
  rw [precoderSubproblemObj_def, effectiveCovariance_def,
    effectiveChannel_mul_svdPrecoder_outer H U V σ p hH hV hp]
  set Dμ : Matrix (Fin Ms) (Fin Ms) ℂ := Matrix.diagonal (fun j ↦ (μ j : ℂ))
  set Dσ : Matrix (Fin Ms) (Fin Ms) ℂ := Matrix.diagonal (fun j ↦ (σ j : ℂ))
  set Dp : Matrix (Fin Ms) (Fin Ms) ℂ := Matrix.diagonal (fun j ↦ (p j : ℂ))
  have hmat :
      Y - (1 + (C : ℂ) • (U * Dσ * Dp * Dσ * Uᴴ)) + Z =
        U * (Dμ - (C : ℂ) • (Dσ * Dp * Dσ)) * Uᴴ := by
    calc Y - (1 + (C : ℂ) • (U * Dσ * Dp * Dσ * Uᴴ)) + Z
        = (Y - 1 + Z) - (C : ℂ) • (U * Dσ * Dp * Dσ * Uᴴ) := by abel
      _ = U * Dμ * Uᴴ - U * ((C : ℂ) • (Dσ * Dp * Dσ)) * Uᴴ := by
          rw [hTarget]
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      _ = U * (Dμ - (C : ℂ) • (Dσ * Dp * Dσ)) * Uᴴ := by
          simp only [Matrix.mul_sub, Matrix.sub_mul]
  rw [hmat, frobenius_norm_sq_isometry_conj U hU, Matrix.frobenius_norm_sq_eq_sum_normSq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · have hentry : (Dμ - (C : ℂ) • (Dσ * Dp * Dσ)) j j =
        ((μ j - C * (σ j) ^ 2 * p j : ℝ) : ℂ) := by
      simp only [Dμ, Dσ, Dp, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_diagonal,
        Matrix.diagonal_apply_eq, smul_eq_mul]
      push_cast
      ring
    rw [hentry, Complex.normSq_ofReal]
    ring
  · intro k _ hkj
    simp [Dμ, Dσ, Dp, hkj.symm]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Exact KKT global optimality of the weighted Frobenius-matching power allocation
`p_{\mathrm{Frob}, j} = \max(0, \mu_j - \nu / (C \sigma_j^2)) / (C \sigma_j^2)` for the
quadratic Frobenius subproblem `\min_{p \ge 0,\, \sum_j p_j = M_s} \|\mathbf{Y} -
\mathbf{I}_{M_r} - C \mathbf{H} \mathbf{G} \mathbf{G}^{\mathrm{H}} \mathbf{H}^{\mathrm{H}} +
\mathbf{Z}\|_F^2` when `\mathbf{Y} - \mathbf{I}_{M_r} + \mathbf{Z} =
\mathbf{U}\mathrm{diag}(\mu)\mathbf{U}^{\mathrm{H}}`. -/
theorem frobeniusSubproblem_diagonal_minimizer {Mr Mt Ms : ℕ} {C : ℝ} (hC : 0 < C)
    (H : Matrix (Fin Mr) (Fin Mt) ℂ)
    (U : Matrix (Fin Mr) (Fin Ms) ℂ) (V : Matrix (Fin Mt) (Fin Ms) ℂ)
    (σ μ pFrob : Fin Ms → ℝ) (ν : ℝ)
    (Y Z : Matrix (Fin Mr) (Fin Mr) ℂ)
    (hH : H = U * Matrix.diagonal (fun j ↦ (σ j : ℂ)) * Vᴴ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hσ : ∀ j, σ j ≠ 0)
    (hTarget : Y - 1 + Z = U * Matrix.diagonal (fun j ↦ (μ j : ℂ)) * Uᴴ)
    (hpFrob : ∀ j,
      pFrob j = max 0 (μ j - ν / (C * (σ j) ^ 2)) / (C * (σ j) ^ 2))
    (hpFrob_sum : ∑ j : Fin Ms, pFrob j = (Ms : ℝ)) :
    ∀ p : Fin Ms → ℝ, (∀ j, 0 ≤ p j) → (∑ j : Fin Ms, p j = (Ms : ℝ)) →
      precoderSubproblemObj C H Y Z (svdPrecoder V pFrob) ≤
        precoderSubproblemObj C H Y Z (svdPrecoder V p) := by
  intro p hp_nonneg hp_sum
  have hw_pos : ∀ j : Fin Ms, 0 < C * (σ j) ^ 2 := fun j ↦
    mul_pos hC (sq_pos_of_ne_zero (hσ j))
  have hpFrob_nonneg : ∀ j : Fin Ms, 0 ≤ pFrob j := fun j ↦ by
    rw [hpFrob j]
    exact div_nonneg (le_max_left _ _) (hw_pos j).le
  rw [precoderSubproblemObj_svd_eq C H U V σ μ pFrob Y Z hH hU hV hTarget hpFrob_nonneg,
    precoderSubproblemObj_svd_eq C H U V σ μ p Y Z hH hU hV hTarget hp_nonneg]
  have hpt : ∀ j : Fin Ms,
      (μ j - C * (σ j) ^ 2 * p j) ^ 2 - (μ j - C * (σ j) ^ 2 * pFrob j) ^ 2 ≥
        -2 * ν * (p j - pFrob j) := by
    intro j
    set w : ℝ := C * (σ j) ^ 2
    have hw : 0 < w := hw_pos j
    have hxFrob : w * pFrob j = max 0 (μ j - ν / w) := by
      rw [hpFrob j, mul_div_cancel₀ _ hw.ne']
    have hquad : (μ j - w * p j) ^ 2 - (μ j - w * pFrob j) ^ 2 =
        (w * p j - w * pFrob j) ^ 2 + 2 * (w * p j - w * pFrob j) * (w * pFrob j - μ j) := by
      ring
    have hlin : -2 * ν * (p j - pFrob j) ≤
        2 * (w * p j - w * pFrob j) * (w * pFrob j - μ j) := by
      by_cases hcase : 0 ≤ μ j - ν / w
      · have hp_eq : pFrob j = (μ j - ν / w) / w := by
          rw [hpFrob j, max_eq_right hcase]
        have hx_eq : w * pFrob j = μ j - ν / w := hxFrob.trans (max_eq_right hcase)
        rw [hx_eq, hp_eq]
        have heq : 2 * (w * p j - (μ j - ν / w)) * (μ j - ν / w - μ j) =
            -2 * ν * (p j - (μ j - ν / w) / w) := by
          field_simp
          ring
        linarith
      · push Not at hcase
        have hpF0 : pFrob j = 0 := by rw [hpFrob j, max_eq_left hcase.le, zero_div]
        have hx0 : w * pFrob j = 0 := hxFrob.trans (max_eq_left hcase.le)
        rw [hx0, hpF0, sub_zero, zero_sub, sub_zero]
        have hdiv : μ j < ν / w := sub_neg.mp hcase
        have hprod : w * μ j < ν := (lt_div_iff₀' hw).mp hdiv
        have hlt : -ν ≤ w * (-μ j) := by linarith
        have hmul : 2 * p j * (-ν) ≤ 2 * p j * (w * (-μ j)) :=
          mul_le_mul_of_nonneg_left hlt (by linarith [hp_nonneg j])
        linarith
    linarith [sq_nonneg (w * p j - w * pFrob j)]
  have hsum_ge :
      (∑ j : Fin Ms, (μ j - C * (σ j) ^ 2 * p j) ^ 2) -
        (∑ j : Fin Ms, (μ j - C * (σ j) ^ 2 * pFrob j) ^ 2) ≥
        -2 * ν * ((∑ j : Fin Ms, p j) - (∑ j : Fin Ms, pFrob j)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ hpt j
  have hzero : -2 * ν * ((∑ j : Fin Ms, p j) - (∑ j : Fin Ms, pFrob j)) = 0 := by
    rw [hp_sum, hpFrob_sum, sub_self, mul_zero]
  linarith

/-- Existence of the Lagrange multiplier `\nu` and KKT-optimal power allocation `p_{\mathrm{Frob}}`
for the quadratic Frobenius subproblem whenever `0 < C`, `0 < M_s`, and `\sigma_j \ne 0` for all
`j`. -/
theorem exists_frobeniusSubproblem_minimizer {Ms : ℕ} {C : ℝ} (hC : 0 < C) (hMs : 0 < Ms)
    (σ μ : Fin Ms → ℝ) (hσ : ∀ j, σ j ≠ 0) :
    ∃ ν : ℝ, ∃ pFrob : Fin Ms → ℝ,
      (∀ j, 0 ≤ pFrob j) ∧
      (∀ j, pFrob j = max 0 (μ j - ν / (C * (σ j) ^ 2)) / (C * (σ j) ^ 2)) ∧
      (∑ j : Fin Ms, pFrob j = (Ms : ℝ)) := by
  let w : Fin Ms → ℝ := fun j ↦ C * (σ j) ^ 2
  have hw_pos : ∀ j, 0 < w j := fun j ↦ mul_pos hC (sq_pos_of_ne_zero (hσ j))
  let g : ℝ → ℝ := fun ν ↦ ∑ j : Fin Ms, max 0 (μ j - ν / w j) / w j
  have hg_cont : Continuous g := by
    refine continuous_fin_sum fun j ↦ ?_
    exact (continuous_const.max (continuous_const.sub (continuous_id.div_const (w j)))).div_const
      (w j)
  let j0 : Fin Ms := ⟨0, hMs⟩
  let supTerm : ℝ := Finset.univ.sup' ⟨j0, Finset.mem_univ j0⟩ (fun j ↦ w j * μ j)
  let ν1 : ℝ := max 0 supTerm
  have hg1 : g ν1 ≤ (Ms : ℝ) := by
    have hg1_zero : g ν1 = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hle_sup : w j * μ j ≤ supTerm :=
        Finset.le_sup' (fun k ↦ w k * μ k) (Finset.mem_univ j)
      have hle_ν1 : w j * μ j ≤ ν1 := hle_sup.trans (le_max_right _ _)
      have hdiv : μ j ≤ ν1 / w j := (le_div_iff₀' (hw_pos j)).mpr hle_ν1
      rw [max_eq_left (sub_nonpos.mpr hdiv), zero_div]
    rw [hg1_zero]
    exact Nat.cast_nonneg Ms
  let ν0 : ℝ := min ν1 (w j0 * (μ j0 - w j0 * (Ms : ℝ)))
  have hν_le : ν0 ≤ ν1 := min_le_left _ _
  have hg0 : (Ms : ℝ) ≤ g ν0 := by
    have hterm : (Ms : ℝ) ≤ max 0 (μ j0 - ν0 / w j0) / w j0 := by
      have hle_prod : ν0 ≤ w j0 * (μ j0 - w j0 * (Ms : ℝ)) := min_le_right _ _
      have hdiv : ν0 / w j0 ≤ μ j0 - w j0 * (Ms : ℝ) := (div_le_iff₀' (hw_pos j0)).mpr hle_prod
      have hsub : w j0 * (Ms : ℝ) ≤ μ j0 - ν0 / w j0 := by linarith
      have hnonneg : 0 ≤ w j0 * (Ms : ℝ) := mul_nonneg (hw_pos j0).le (Nat.cast_nonneg Ms)
      rw [max_eq_right (hnonneg.trans hsub)]
      exact (le_div_iff₀ (hw_pos j0)).mpr (by linarith)
    have hsum_ge : max 0 (μ j0 - ν0 / w j0) / w j0 ≤
        ∑ j : Fin Ms, max 0 (μ j - ν0 / w j) / w j :=
      Finset.single_le_sum (f := fun j ↦ max 0 (μ j - ν0 / w j) / w j)
        (fun j _ ↦ div_nonneg (le_max_left _ _) (hw_pos j).le) (Finset.mem_univ j0)
    exact hterm.trans hsum_ge
  obtain ⟨ν, -, hgν⟩ :=
    intermediate_value_Icc' hν_le hg_cont.continuousOn ⟨hg1, hg0⟩
  refine ⟨ν, fun j ↦ max 0 (μ j - ν / w j) / w j, fun j ↦ ?_, fun _ ↦ rfl, hgν⟩
  exact div_nonneg (le_max_left _ _) (hw_pos j).le

/-- Explicit $2 \times 2$ counterexample separating the quadratic Frobenius precoder subproblem
`\eqref{eq6}` from the capacity water-filling update `\eqref{eq7}`:
for `C = 1`, `H = \mathrm{diag}(2, 1)`, `Y = I_2`, and `Z = 0`:
1. `G_{wf} = \mathrm{diag}(\sqrt{11/8}, \sqrt{5/8})` satisfies `IsWaterFillingPower 1 ![2, 1]
   ![11 / 8, 5 / 8]` and `IsTransmitPowerFeasible G_{wf}`, with Eq. (6) objective `1961 / 64`;
2. `G_{alt} = \mathrm{diag}(\sqrt{1/8}, \sqrt{15/8})` is transmit-power feasible with strictly
   smaller Eq. (6) objective `241 / 64 < 1961 / 64`;
3. `G_{Frob} = \mathrm{diag}(\sqrt{2/17}, \sqrt{32/17})` attains the global Eq. (6) minimum
   `64 / 17 < 241 / 64`. -/
theorem eq6_vs_eq7_counterexample :
    let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2, 1]
    let Y : Matrix (Fin 2) (Fin 2) ℂ := 1
    let Z : Matrix (Fin 2) (Fin 2) ℂ := 0
    let p_wf : Fin 2 → ℝ := ![11 / 8, 5 / 8]
    let p_alt : Fin 2 → ℝ := ![1 / 8, 15 / 8]
    let p_frob : Fin 2 → ℝ := ![2 / 17, 32 / 17]
    let G_wf : Matrix (Fin 2) (Fin 2) ℂ := svdPrecoder 1 p_wf
    let G_alt : Matrix (Fin 2) (Fin 2) ℂ := svdPrecoder 1 p_alt
    let G_frob : Matrix (Fin 2) (Fin 2) ℂ := svdPrecoder 1 p_frob
    IsWaterFillingPower 1 ![2, 1] p_wf ∧
      IsTransmitPowerFeasible G_wf ∧
      IsTransmitPowerFeasible G_alt ∧
      precoderSubproblemObj 1 H Y Z G_alt = 241 / 64 ∧
      precoderSubproblemObj 1 H Y Z G_wf = 1961 / 64 ∧
      precoderSubproblemObj 1 H Y Z G_alt < precoderSubproblemObj 1 H Y Z G_wf ∧
      IsTransmitPowerFeasible G_frob ∧
      precoderSubproblemObj 1 H Y Z G_frob = 64 / 17 ∧
      precoderSubproblemObj 1 H Y Z G_frob < precoderSubproblemObj 1 H Y Z G_alt := by
  dsimp only
  set H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2, 1]
  set Y : Matrix (Fin 2) (Fin 2) ℂ := 1
  set Z : Matrix (Fin 2) (Fin 2) ℂ := 0
  set p_wf : Fin 2 → ℝ := ![11 / 8, 5 / 8]
  set p_alt : Fin 2 → ℝ := ![1 / 8, 15 / 8]
  set p_frob : Fin 2 → ℝ := ![2 / 17, 32 / 17]
  set G_wf : Matrix (Fin 2) (Fin 2) ℂ := svdPrecoder 1 p_wf
  set G_alt : Matrix (Fin 2) (Fin 2) ℂ := svdPrecoder 1 p_alt
  set G_frob : Matrix (Fin 2) (Fin 2) ℂ := svdPrecoder 1 p_frob
  have hwf_nonneg : ∀ j : Fin 2, 0 ≤ p_wf j := fun j ↦ by
    fin_cases j <;> dsimp [p_wf] <;> norm_num
  have hwf_sum : ∑ j : Fin 2, p_wf j = (2 : ℝ) := by
    simp [p_wf, Fin.sum_univ_two]; norm_num
  have hwf_spec : IsWaterFillingPower 1 ![2, 1] p_wf := by
    refine ⟨hwf_nonneg, hwf_sum, ⟨13 / 8, fun j ↦ ?_⟩⟩
    fin_cases j
    · simp [p_wf]; norm_num
    · simp [p_wf]; norm_num
  have halt_nonneg : ∀ j : Fin 2, 0 ≤ p_alt j := fun j ↦ by
    fin_cases j <;> dsimp [p_alt] <;> norm_num
  have halt_sum : ∑ j : Fin 2, p_alt j = (2 : ℝ) := by
    simp [p_alt, Fin.sum_univ_two]; norm_num
  have hfrob_nonneg : ∀ j : Fin 2, 0 ≤ p_frob j := fun j ↦ by
    fin_cases j <;> dsimp [p_frob] <;> norm_num
  have hfrob_sum : ∑ j : Fin 2, p_frob j = (2 : ℝ) := by
    simp [p_frob, Fin.sum_univ_two]; norm_num
  have hV1 : (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * 1 = 1 := by
    rw [Matrix.conjTranspose_one, Matrix.one_mul]
  have hH_eq : H = 1 * Matrix.diagonal (fun j ↦ ((![2, 1] : Fin 2 → ℝ) j : ℂ)) *
      (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
    rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H]
  have hTarget : Y - 1 + Z = 1 * Matrix.diagonal (fun j ↦ ((![0, 0] : Fin 2 → ℝ) j : ℂ)) *
      (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Y, Z]
  have hobj_wf : precoderSubproblemObj 1 H Y Z G_wf = 1961 / 64 := by
    rw [precoderSubproblemObj_svd_eq 1 H 1 1 ![2, 1] ![0, 0] p_wf Y Z hH_eq hV1 hV1 hTarget
      hwf_nonneg]
    simp [p_wf, Fin.sum_univ_two]
    norm_num
  have hobj_alt : precoderSubproblemObj 1 H Y Z G_alt = 241 / 64 := by
    rw [precoderSubproblemObj_svd_eq 1 H 1 1 ![2, 1] ![0, 0] p_alt Y Z hH_eq hV1 hV1 hTarget
      halt_nonneg]
    simp [p_alt, Fin.sum_univ_two]
    norm_num
  have hobj_frob : precoderSubproblemObj 1 H Y Z G_frob = 64 / 17 := by
    rw [precoderSubproblemObj_svd_eq 1 H 1 1 ![2, 1] ![0, 0] p_frob Y Z hH_eq hV1 hV1 hTarget
      hfrob_nonneg]
    simp [p_frob, Fin.sum_univ_two]
    norm_num
  refine ⟨hwf_spec,
    isTransmitPowerFeasible_svdPrecoder 1 p_wf hV1 hwf_nonneg hwf_sum,
    isTransmitPowerFeasible_svdPrecoder 1 p_alt hV1 halt_nonneg halt_sum,
    hobj_alt, hobj_wf, ?_,
    isTransmitPowerFeasible_svdPrecoder 1 p_frob hV1 hfrob_nonneg hfrob_sum,
    hobj_frob, ?_⟩
  · rw [hobj_alt, hobj_wf]; norm_num
  · rw [hobj_frob, hobj_alt]; norm_num

end DiscrepancyAnalysis

end Papers.arxiv_2510_26279

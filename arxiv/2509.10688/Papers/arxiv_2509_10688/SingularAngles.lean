module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao Shan Chen, Hongguo Xu, "Combined
   perturbation bounds for eigenstructure of Hermitian matrices and singular structure of
   general matrices", arXiv:2509.10688v1, https://arxiv.org/abs/2509.10688v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10688.SingularLocalBounds

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Canonical-Angle Singular Subspace Corollaries and Mean-Value Bounds

This module formalizes Corollary 3.1 (`\label{cor31}`), the combined initial-gap corollaries of
Remark 3.5 (`\label{rem351}`), and the mean-value bounds of Remark 3.6 (`\label{rem361}`) of
Xiao Shan Chen and Hongguo Xu (`arXiv:2509.10688`, Section 3 lines 1214–1255) in Lean with
standard axioms.

## Main declarations

- `Papers.«arxiv-2509.10688».svd_single_block_sinTheta_bound` and
  `Papers.«arxiv-2509.10688».svd_single_block_sinTheta_bound_square`: canonical-angle
  `sinThetaFrob` corollaries (`\label{cor31}`).
- `Papers.«arxiv-2509.10688».svd_single_block_combined_bound_of_lt_min` and
  `Papers.«arxiv-2509.10688».svd_single_block_combined_bound_square_of_lt_div_three`: combined
  perturbation bounds under the initial-gap conditions of Remark 3.5 (`\label{rem351}`).
- `Papers.«arxiv-2509.10688».exists_mem_Icc_svd_single_block_mvt` and
  `Papers.«arxiv-2509.10688».exists_mem_Icc_svd_single_block_mvt_square`: mean-value-theorem
  single-block bounds (`\label{rem361}`).

Counterexamples and the `3 × 2` intended-domain non-vacuity witness live in
`Papers.«arxiv-2509.10688».SingularWitness`.

## Source correspondence

- `combinedbounds-arXiv.tex`, Section 3 lines 1214–1255:
  Corollary 3.1, Remark 3.5, and Remark 3.6.

Note: In Remark 3.6 (`arXiv:2509.10688v1`, lines 1247 and 1250), the source displays
`‖\widetilde{W}_1 - \widetilde{W}_1‖_F^2 = 0` as a typographical slip for
`‖\widetilde{W}_1 - W_1‖_F^2`; we formalize the sharp non-degenerate inequality with
`tallSlice hle (W 1) j₀ - tallSlice hle (W 0) j₀`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix Topology

namespace Papers.arxiv_2509_10688

/-- **Corollary 3.1 (rectangular case, `\label{cor31}`)**: local single-block combined bound in
terms of canonical angles `sinThetaFrob`. -/
theorem svd_single_block_sinTheta_bound {m k : ℕ} {r : Fin k → ℕ}
    (hr : ∀ j : Fin k, 0 < r j) (hle : ∑ j : Fin k, r j ≤ m)
    {B ΔB : Matrix (Fin m) (Fin (∑ j : Fin k, r j)) ℂ}
    {W : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {V : ℝ → Matrix (Fin (∑ j : Fin k, r j)) (Fin (∑ j : Fin k, r j)) ℂ}
    {S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    (hW_ana : IsEntrywiseAnalytic W) (hV_ana : IsEntrywiseAnalytic V)
    (hS_ana : ∀ j, IsEntrywiseAnalytic (S j))
    (hW_unit : ∀ t, W t ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hV_unit : ∀ t, V t ∈ Matrix.unitaryGroup (Fin (∑ j : Fin k, r j)) ℂ)
    (hdecomp : ∀ t : ℝ, B + (t : ℂ) • ΔB = W t * tallBlockDiagPad hle (fun j ↦ S j t) * (V t)ᴴ)
    (hW_gauge :
      ∀ j t, (tallSlice hle (W t) j)ᴴ * matrixDeriv (fun s ↦ tallSlice hle (W s) j) t = 0)
    (hV_gauge : ∀ j t, (colSlice (V t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (V s) j) t = 0)
    {j₀ : Fin k} (hloc : opNorm ΔB < rhoHatBlockMin S j₀) :
    2 * frobNorm (singDown (S j₀ 1) - singDown (S j₀ 0)) ^ 2 +
      rhoHatBlockMin S j₀ ^ 2 *
        sinThetaFrob (tallSlice hle (W 0) j₀) (tallSlice hle (W 1) j₀) ^ 2 +
      rhoBlockMin S j₀ ^ 2 *
        sinThetaFrob (colSlice (V 0) j₀) (colSlice (V 1) j₀) ^ 2 ≤
      (rhoHatBlockMin S j₀ / (rhoHatBlockMin S j₀ - opNorm ΔB)) ^ 2 *
        (frobNorm (ΔB * colSlice (V 0) j₀) ^ 2 +
          frobNorm ((tallSlice hle (W 0) j₀)ᴴ * ΔB) ^ 2) := by
  have hsinW := sinThetaFrob_sq_le_frobNorm_sub_sq
    (tallSlice_orthonormalCols_of_mem_unitaryGroup hle (hW_unit 0) j₀)
    (tallSlice_orthonormalCols_of_mem_unitaryGroup hle (hW_unit 1) j₀)
  have hsinV := sinThetaFrob_sq_le_frobNorm_sub_sq
    (colSlice_orthonormalCols_of_mem_unitaryGroup (hV_unit 0) j₀)
    (colSlice_orthonormalCols_of_mem_unitaryGroup (hV_unit 1) j₀)
  have hmain := svd_single_block_combined_bound hr hle hW_ana hV_ana hS_ana hW_unit hV_unit
    hdecomp hW_gauge hV_gauge hloc
  have hle_sum : 2 * frobNorm (singDown (S j₀ 1) - singDown (S j₀ 0)) ^ 2 +
      rhoHatBlockMin S j₀ ^ 2 *
        sinThetaFrob (tallSlice hle (W 0) j₀) (tallSlice hle (W 1) j₀) ^ 2 +
      rhoBlockMin S j₀ ^ 2 * sinThetaFrob (colSlice (V 0) j₀) (colSlice (V 1) j₀) ^ 2 ≤
      2 * frobNorm (singDown (S j₀ 1) - singDown (S j₀ 0)) ^ 2 +
      rhoHatBlockMin S j₀ ^ 2 *
        frobNorm (tallSlice hle (W 1) j₀ - tallSlice hle (W 0) j₀) ^ 2 +
      rhoBlockMin S j₀ ^ 2 * frobNorm (colSlice (V 1) j₀ - colSlice (V 0) j₀) ^ 2 :=
    add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsinW (sq_nonneg _)))
      (mul_le_mul_of_nonneg_left hsinV (sq_nonneg _))
  exact hle_sum.trans hmain

/-- **Corollary 3.1 (square case `∑ j, r j = m`, `\label{cor31}`)**: local single-block
canonical-angle combined perturbation bound. -/
theorem svd_single_block_sinTheta_bound_square {m k : ℕ} {r : Fin k → ℕ}
    (hr : ∀ j : Fin k, 0 < r j) (hm : ∑ j : Fin k, r j = m)
    {B ΔB : Matrix (Fin m) (Fin (∑ j : Fin k, r j)) ℂ}
    {W : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {V : ℝ → Matrix (Fin (∑ j : Fin k, r j)) (Fin (∑ j : Fin k, r j)) ℂ}
    {S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    (hW_ana : IsEntrywiseAnalytic W) (hV_ana : IsEntrywiseAnalytic V)
    (hS_ana : ∀ j, IsEntrywiseAnalytic (S j))
    (hW_unit : ∀ t, W t ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hV_unit : ∀ t, V t ∈ Matrix.unitaryGroup (Fin (∑ j : Fin k, r j)) ℂ)
    (hdecomp : ∀ t : ℝ, B + (t : ℂ) • ΔB = W t * tallBlockDiagPad hm.le (fun j ↦ S j t) * (V t)ᴴ)
    (hW_gauge :
      ∀ j t, (tallSlice hm.le (W t) j)ᴴ * matrixDeriv (fun s ↦ tallSlice hm.le (W s) j) t = 0)
    (hV_gauge : ∀ j t, (colSlice (V t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (V s) j) t = 0)
    {j₀ : Fin k} (hloc : opNorm ΔB < rhoBlockMin S j₀) :
    2 * (1 - opNorm ΔB / rhoBlockMin S j₀) ^ 2 *
        frobNorm (singDown (S j₀ 1) - singDown (S j₀ 0)) ^ 2 +
      (rhoBlockMin S j₀ - opNorm ΔB) ^ 2 *
        (sinThetaFrob (tallSlice hm.le (W 0) j₀) (tallSlice hm.le (W 1) j₀) ^ 2 +
          sinThetaFrob (colSlice (V 0) j₀) (colSlice (V 1) j₀) ^ 2) ≤
      frobNorm (ΔB * colSlice (V 0) j₀) ^ 2 +
        frobNorm ((tallSlice hm.le (W 0) j₀)ᴴ * ΔB) ^ 2 := by
  have hsinW := sinThetaFrob_sq_le_frobNorm_sub_sq
    (tallSlice_orthonormalCols_of_mem_unitaryGroup hm.le (hW_unit 0) j₀)
    (tallSlice_orthonormalCols_of_mem_unitaryGroup hm.le (hW_unit 1) j₀)
  have hsinV := sinThetaFrob_sq_le_frobNorm_sub_sq
    (colSlice_orthonormalCols_of_mem_unitaryGroup (hV_unit 0) j₀)
    (colSlice_orthonormalCols_of_mem_unitaryGroup (hV_unit 1) j₀)
  have hmain := svd_single_block_combined_bound_square hr hm hW_ana hV_ana hS_ana hW_unit hV_unit
    hdecomp hW_gauge hV_gauge hloc
  have hle_sum : 2 * (1 - opNorm ΔB / rhoBlockMin S j₀) ^ 2 *
        frobNorm (singDown (S j₀ 1) - singDown (S j₀ 0)) ^ 2 +
      (rhoBlockMin S j₀ - opNorm ΔB) ^ 2 *
        (sinThetaFrob (tallSlice hm.le (W 0) j₀) (tallSlice hm.le (W 1) j₀) ^ 2 +
          sinThetaFrob (colSlice (V 0) j₀) (colSlice (V 1) j₀) ^ 2) ≤
      2 * (1 - opNorm ΔB / rhoBlockMin S j₀) ^ 2 *
        frobNorm (singDown (S j₀ 1) - singDown (S j₀ 0)) ^ 2 +
      (rhoBlockMin S j₀ - opNorm ΔB) ^ 2 *
        (frobNorm (tallSlice hm.le (W 1) j₀ - tallSlice hm.le (W 0) j₀) ^ 2 +
          frobNorm (colSlice (V 1) j₀ - colSlice (V 0) j₀) ^ 2) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hsinW hsinV) (sq_nonneg _))
  exact hle_sum.trans hmain

/-- **Remark 3.5 (rectangular case, `\label{rem351}`)**: local single-block combined bound under
the initial-gap condition `opNorm ΔB < min (rhoBlock S j₀ 0 / 3) (sigmaBlockMin S j₀ 0 / 2)`. -/
theorem svd_single_block_combined_bound_of_lt_min {m k : ℕ} {r : Fin k → ℕ}
    (hr : ∀ j : Fin k, 0 < r j) (hle : ∑ j : Fin k, r j ≤ m)
    {B ΔB : Matrix (Fin m) (Fin (∑ j : Fin k, r j)) ℂ}
    {W : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {V : ℝ → Matrix (Fin (∑ j : Fin k, r j)) (Fin (∑ j : Fin k, r j)) ℂ}
    {S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    (hW_ana : IsEntrywiseAnalytic W) (hV_ana : IsEntrywiseAnalytic V)
    (hS_ana : ∀ j, IsEntrywiseAnalytic (S j))
    (hW_unit : ∀ t, W t ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hV_unit : ∀ t, V t ∈ Matrix.unitaryGroup (Fin (∑ j : Fin k, r j)) ℂ)
    (hdecomp : ∀ t : ℝ, B + (t : ℂ) • ΔB = W t * tallBlockDiagPad hle (fun j ↦ S j t) * (V t)ᴴ)
    (hW_gauge :
      ∀ j t, (tallSlice hle (W t) j)ᴴ * matrixDeriv (fun s ↦ tallSlice hle (W s) j) t = 0)
    (hV_gauge : ∀ j t, (colSlice (V t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (V s) j) t = 0)
    {j₀ : Fin k} (hloc : opNorm ΔB < min (rhoBlock S j₀ 0 / 3) (sigmaBlockMin S j₀ 0 / 2)) :
    2 * frobNorm (singDown (S j₀ 1) - singDown (S j₀ 0)) ^ 2 +
      rhoHatBlockMin S j₀ ^ 2 *
        frobNorm (tallSlice hle (W 1) j₀ - tallSlice hle (W 0) j₀) ^ 2 +
      rhoBlockMin S j₀ ^ 2 * frobNorm (colSlice (V 1) j₀ - colSlice (V 0) j₀) ^ 2 ≤
      (rhoHatBlockMin S j₀ / (rhoHatBlockMin S j₀ - opNorm ΔB)) ^ 2 *
        (frobNorm (ΔB * colSlice (V 0) j₀) ^ 2 +
          frobNorm ((tallSlice hle (W 0) j₀)ᴴ * ΔB) ^ 2) :=
  svd_single_block_combined_bound hr hle hW_ana hV_ana hS_ana hW_unit hV_unit hdecomp hW_gauge
    hV_gauge (opNorm_lt_rhoHatBlockMin_of_lt_min hr hle (fun j ↦ (hS_ana j).continuous)
      hW_unit hV_unit hdecomp hloc)

/-- **Remark 3.5 (square case, `\label{rem351}`)**: local single-block combined bound under the
initial-gap condition `opNorm ΔB < rhoBlock S j₀ 0 / 3`. -/
theorem svd_single_block_combined_bound_square_of_lt_div_three {m k : ℕ} {r : Fin k → ℕ}
    (hr : ∀ j : Fin k, 0 < r j) (hm : ∑ j : Fin k, r j = m)
    {B ΔB : Matrix (Fin m) (Fin (∑ j : Fin k, r j)) ℂ}
    {W : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {V : ℝ → Matrix (Fin (∑ j : Fin k, r j)) (Fin (∑ j : Fin k, r j)) ℂ}
    {S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    (hW_ana : IsEntrywiseAnalytic W) (hV_ana : IsEntrywiseAnalytic V)
    (hS_ana : ∀ j, IsEntrywiseAnalytic (S j))
    (hW_unit : ∀ t, W t ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hV_unit : ∀ t, V t ∈ Matrix.unitaryGroup (Fin (∑ j : Fin k, r j)) ℂ)
    (hdecomp : ∀ t : ℝ, B + (t : ℂ) • ΔB = W t * tallBlockDiagPad hm.le (fun j ↦ S j t) * (V t)ᴴ)
    (hW_gauge :
      ∀ j t, (tallSlice hm.le (W t) j)ᴴ * matrixDeriv (fun s ↦ tallSlice hm.le (W s) j) t = 0)
    (hV_gauge : ∀ j t, (colSlice (V t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (V s) j) t = 0)
    {j₀ : Fin k} (hdiv : opNorm ΔB < rhoBlock S j₀ 0 / 3) :
    2 * (1 - opNorm ΔB / rhoBlockMin S j₀) ^ 2 *
        frobNorm (singDown (S j₀ 1) - singDown (S j₀ 0)) ^ 2 +
      (rhoBlockMin S j₀ - opNorm ΔB) ^ 2 *
        (frobNorm (tallSlice hm.le (W 1) j₀ - tallSlice hm.le (W 0) j₀) ^ 2 +
          frobNorm (colSlice (V 1) j₀ - colSlice (V 0) j₀) ^ 2) ≤
      frobNorm (ΔB * colSlice (V 0) j₀) ^ 2 +
        frobNorm ((tallSlice hm.le (W 0) j₀)ᴴ * ΔB) ^ 2 :=
  svd_single_block_combined_bound_square hr hm hW_ana hV_ana hS_ana hW_unit hV_unit hdecomp hW_gauge
    hV_gauge (opNorm_lt_rhoBlockMin_of_lt_div_three hr hm.le (fun j ↦ (hS_ana j).continuous)
      hW_unit hV_unit hdecomp hdiv)

private theorem continuous_sum_univ_real_local {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {f : ι → X → ℝ} (hf : ∀ i, Continuous (f i)) : Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  refine Finset.induction_on Finset.univ (by simp [continuous_const]) fun i s his ih ↦ ?_
  simp_rw [Finset.sum_insert his]; exact (hf i).add ih

private theorem continuous_svd_rhs_sq {m k : ℕ} {r : Fin k → ℕ} (hle : ∑ j : Fin k, r j ≤ m)
    (ΔB : Matrix (Fin m) (Fin (∑ j : Fin k, r j)) ℂ)
    {W : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {V : ℝ → Matrix (Fin (∑ j : Fin k, r j)) (Fin (∑ j : Fin k, r j)) ℂ}
    (hW_ana : IsEntrywiseAnalytic W) (hV_ana : IsEntrywiseAnalytic V) (j₀ : Fin k) :
    Continuous fun t ↦
      frobNorm (ΔB * colSlice (V t) j₀) ^ 2 + frobNorm ((tallSlice hle (W t) j₀)ᴴ * ΔB) ^ 2 := by
  have h1 : Continuous fun t ↦ ∑ a : Fin m, ∑ c : Fin (r j₀), ‖(ΔB * colSlice (V t) j₀) a c‖ ^ 2 :=
    continuous_sum_univ_real_local fun a ↦ continuous_sum_univ_real_local fun c ↦ by
      have hcd : ContDiff ℝ 1 (fun t ↦ (ΔB * colSlice (V t) j₀) a c) := by
        simp only [Matrix.mul_apply]
        exact ContDiff.sum fun l _ ↦ contDiff_const.mul
          (contDiff_of_analyticOnNhd_univ ((isEntrywiseAnalytic_def V).mp hV_ana) l _)
      exact (hcd.continuous.norm).pow 2
  have h2 : Continuous fun t ↦
      ∑ a : Fin (r j₀), ∑ c : Fin (∑ j : Fin k, r j), ‖((tallSlice hle (W t) j₀)ᴴ * ΔB) a c‖ ^ 2 :=
    continuous_sum_univ_real_local fun a ↦ continuous_sum_univ_real_local fun c ↦ by
      have hcd : ContDiff ℝ 1 (fun t ↦ ((tallSlice hle (W t) j₀)ᴴ * ΔB) a c) := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def]
        exact ContDiff.sum fun l _ ↦ (Complex.conjCLE.contDiff.comp
          (contDiff_of_analyticOnNhd_univ ((isEntrywiseAnalytic_def W).mp hW_ana) l _)).mul
          contDiff_const
      exact (hcd.continuous.norm).pow 2
  exact (h1.congr fun t ↦ (frobNorm_sq_eq_sum_norm_sq _).symm).add
    (h2.congr fun t ↦ (frobNorm_sq_eq_sum_norm_sq _).symm)

/-- **Remark 3.6 (rectangular case, `\label{rem361}`)**: unconditional mean-value single-block
bound with `‖W_{j₀}(1) - W_{j₀}(0)‖_F^2` (using the sharp non-degenerate difference rather than
the source typographical slip `‖\widetilde{W}_1 - \widetilde{W}_1‖_F^2`). -/
theorem exists_mem_Icc_svd_single_block_mvt {m k : ℕ} {r : Fin k → ℕ}
    (hr : ∀ j : Fin k, 0 < r j) (hle : ∑ j : Fin k, r j ≤ m)
    {B ΔB : Matrix (Fin m) (Fin (∑ j : Fin k, r j)) ℂ}
    {W : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {V : ℝ → Matrix (Fin (∑ j : Fin k, r j)) (Fin (∑ j : Fin k, r j)) ℂ}
    {S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    (hW_ana : IsEntrywiseAnalytic W) (hV_ana : IsEntrywiseAnalytic V)
    (hS_ana : ∀ j, IsEntrywiseAnalytic (S j))
    (hW_unit : ∀ t, W t ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hV_unit : ∀ t, V t ∈ Matrix.unitaryGroup (Fin (∑ j : Fin k, r j)) ℂ)
    (hdecomp : ∀ t : ℝ, B + (t : ℂ) • ΔB = W t * tallBlockDiagPad hle (fun j ↦ S j t) * (V t)ᴴ)
    (hW_gauge :
      ∀ j t, (tallSlice hle (W t) j)ᴴ * matrixDeriv (fun s ↦ tallSlice hle (W s) j) t = 0)
    (hV_gauge : ∀ j t, (colSlice (V t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (V s) j) t = 0)
    (j₀ : Fin k) :
    ∃ t₀ ∈ Set.Icc (0 : ℝ) 1,
      2 * frobNorm (singDown (S j₀ 1) - singDown (S j₀ 0)) ^ 2 +
        rhoHatBlockMin S j₀ ^ 2 *
          frobNorm (tallSlice hle (W 1) j₀ - tallSlice hle (W 0) j₀) ^ 2 +
        rhoBlockMin S j₀ ^ 2 * frobNorm (colSlice (V 1) j₀ - colSlice (V 0) j₀) ^ 2 ≤
        frobNorm (ΔB * colSlice (V t₀) j₀) ^ 2 +
          frobNorm ((tallSlice hle (W t₀) j₀)ᴴ * ΔB) ^ 2 := by
  have hg_cont := continuous_svd_rhs_sq hle ΔB hW_ana hV_ana j₀
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ hg_cont.continuousOn
  refine ⟨t₀, ht₀, ?_⟩
  have hint := svd_single_block_integral_bound hr hle hW_ana hV_ana hS_ana hW_unit hV_unit
    hdecomp hW_gauge hV_gauge j₀
  have hgi : IntervalIntegrable (fun t ↦
      frobNorm (ΔB * colSlice (V t) j₀) ^ 2 + frobNorm ((tallSlice hle (W t) j₀)ᴴ * ΔB) ^ 2)
      volume 0 1 := hg_cont.intervalIntegrable 0 1
  have hrhs : ∫ t in (0 : ℝ)..1,
      (frobNorm (ΔB * colSlice (V t) j₀) ^ 2 + frobNorm ((tallSlice hle (W t) j₀)ᴴ * ΔB) ^ 2) ≤
      frobNorm (ΔB * colSlice (V t₀) j₀) ^ 2 +
        frobNorm ((tallSlice hle (W t₀) j₀)ᴴ * ΔB) ^ 2 := by
    have h1 := intervalIntegral.integral_mono_on (zero_le_one' ℝ) hgi
      (intervalIntegrable_const (μ := volume)) fun t ht ↦ hmax ht
    simpa using h1
  exact hint.trans hrhs

/-- **Remark 3.6 (square case `∑ j, r j = m`, `\label{rem361}`)**: unconditional mean-value
single-block bound with `rhoBlockMin S j₀` weighting both `W_{j₀}(1) - W_{j₀}(0)` and
`V_{j₀}(1) - V_{j₀}(0)`. -/
theorem exists_mem_Icc_svd_single_block_mvt_square {m k : ℕ} {r : Fin k → ℕ}
    (hr : ∀ j : Fin k, 0 < r j) (hm : ∑ j : Fin k, r j = m)
    {B ΔB : Matrix (Fin m) (Fin (∑ j : Fin k, r j)) ℂ}
    {W : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {V : ℝ → Matrix (Fin (∑ j : Fin k, r j)) (Fin (∑ j : Fin k, r j)) ℂ}
    {S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    (hW_ana : IsEntrywiseAnalytic W) (hV_ana : IsEntrywiseAnalytic V)
    (hS_ana : ∀ j, IsEntrywiseAnalytic (S j))
    (hW_unit : ∀ t, W t ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hV_unit : ∀ t, V t ∈ Matrix.unitaryGroup (Fin (∑ j : Fin k, r j)) ℂ)
    (hdecomp : ∀ t : ℝ, B + (t : ℂ) • ΔB = W t * tallBlockDiagPad hm.le (fun j ↦ S j t) * (V t)ᴴ)
    (hW_gauge :
      ∀ j t, (tallSlice hm.le (W t) j)ᴴ * matrixDeriv (fun s ↦ tallSlice hm.le (W s) j) t = 0)
    (hV_gauge : ∀ j t, (colSlice (V t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (V s) j) t = 0)
    (j₀ : Fin k) :
    ∃ t₀ ∈ Set.Icc (0 : ℝ) 1,
      2 * frobNorm (singDown (S j₀ 1) - singDown (S j₀ 0)) ^ 2 +
        rhoBlockMin S j₀ ^ 2 *
          (frobNorm (tallSlice hm.le (W 1) j₀ - tallSlice hm.le (W 0) j₀) ^ 2 +
            frobNorm (colSlice (V 1) j₀ - colSlice (V 0) j₀) ^ 2) ≤
        frobNorm (ΔB * colSlice (V t₀) j₀) ^ 2 +
          frobNorm ((tallSlice hm.le (W t₀) j₀)ᴴ * ΔB) ^ 2 := by
  have hg_cont := continuous_svd_rhs_sq hm.le ΔB hW_ana hV_ana j₀
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ hg_cont.continuousOn
  refine ⟨t₀, ht₀, ?_⟩
  have hint := svd_single_block_integral_bound_square hr hm hW_ana hV_ana hS_ana hW_unit hV_unit
    hdecomp hW_gauge hV_gauge j₀
  have hgi : IntervalIntegrable (fun t ↦
      frobNorm (ΔB * colSlice (V t) j₀) ^ 2 + frobNorm ((tallSlice hm.le (W t) j₀)ᴴ * ΔB) ^ 2)
      volume 0 1 := hg_cont.intervalIntegrable 0 1
  have hrhs : ∫ t in (0 : ℝ)..1,
      (frobNorm (ΔB * colSlice (V t) j₀) ^ 2 + frobNorm ((tallSlice hm.le (W t) j₀)ᴴ * ΔB) ^ 2) ≤
      frobNorm (ΔB * colSlice (V t₀) j₀) ^ 2 +
        frobNorm ((tallSlice hm.le (W t₀) j₀)ᴴ * ΔB) ^ 2 := by
    have h1 := intervalIntegral.integral_mono_on (zero_le_one' ℝ) hgi
      (intervalIntegrable_const (μ := volume)) fun t ht ↦ hmax ht
    simpa using h1
  exact hint.trans hrhs

end Papers.arxiv_2509_10688
end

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

public import Papers.arxiv_2509_10688.SingularGaps

import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global Combined Perturbation Bounds for Singular Values and Singular Subspaces

This module formalizes the global combined singular-value and singular-subspace perturbation
bounds (`\label{them31}`), phase alignment for $1 \times 1$ blocks (`\label{lem321}`), global
unitary factor bounds, and $k = 1$ reductions of Xiao Shan Chen and Hongguo Xu
(`arXiv:2509.10688`, Section 3 lines 759–1077) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2509.10688».svd_combined_bound`: global rectangular combined bound
  (`\label{them31}`, `\label{c-3-4}`).
- `Papers.«arxiv-2509.10688».frobNorm_singDown_sub_sq_le_of_svd_combined`: sharpening of
  singular-value Hoffman–Wielandt (`\label{lem311}`).
- `Papers.«arxiv-2509.10688».svd_combined_bound_global`,
  `Papers.«arxiv-2509.10688».svd_combined_bound_square`,
  `Papers.«arxiv-2509.10688».svd_combined_bound_square_colSlice`,
  `Papers.«arxiv-2509.10688».svd_combined_bound_global_square`: square (`\label{c-3-4-1}`) and
  global unitary factor variants.
- `Papers.«arxiv-2509.10688».exists_diag_unitary_phase_align`: constant diagonal unitary phase
  alignment for `1 × 1` blocks (`\label{lem321}`).
- `Papers.«arxiv-2509.10688».svd_single_block_const_square`,
  `Papers.«arxiv-2509.10688».svd_single_block_null_bound`: single-block (`k = 1`) reductions.

## Source correspondence

- `combinedbounds-arXiv.tex`, Section 3: Theorem 3.1 (Eqs. (3.5)–(3.6)), Remark 3.1,
  Remark 3.2, and Remark 3.3.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix Topology

namespace Papers.arxiv_2509_10688

private theorem frobNorm_sq_eq_sum_colSlice_conjTranspose_mul {p : Type*} [Fintype p]
    {k : ℕ} {r : Fin k → ℕ}
    {V : Matrix (Fin (∑ j : Fin k, r j)) (Fin (∑ j : Fin k, r j)) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin (∑ j : Fin k, r j)) ℂ)
    (M : Matrix (Fin (∑ j : Fin k, r j)) p ℂ) :
    frobNorm M ^ 2 = ∑ i : Fin k, frobNorm ((colSlice V i)ᴴ * M) ^ 2 := by
  have hVs : Vᴴ ∈ Matrix.unitaryGroup (Fin (∑ j : Fin k, r j)) ℂ := Unitary.star_mem hV
  rw [← frobNorm_mem_unitaryGroup_mul hVs M, ← frobNorm_conjTranspose (Vᴴ * M),
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    frobNorm_sq_eq_sum_colSlice (Mᴴ * V)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [colSlice_mul_left, ← frobNorm_conjTranspose (Mᴴ * colSlice V i),
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

private theorem contDiff_of_isEntrywiseAnalytic {m n : Type*} {X : ℝ → Matrix m n ℂ}
    (hX : IsEntrywiseAnalytic X) (i : m) (j : n) : ContDiff ℝ 1 (fun t ↦ X t i j) :=
  contDiff_of_analyticOnNhd_univ ((isEntrywiseAnalytic_def X).mp hX) i j

private theorem continuous_sum_univ_real {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {f : ι → X → ℝ} (hf : ∀ i, Continuous (f i)) : Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  refine Finset.induction_on Finset.univ (by simp [continuous_const]) fun i s his ih ↦ ?_
  simp_rw [Finset.sum_insert his]; exact (hf i).add ih

private theorem intervalIntegrable_frobNorm_matrixDeriv_sq {m n : Type*} [Fintype m] [Fintype n]
    {X : ℝ → Matrix m n ℂ} (hX : ∀ i j, ContDiff ℝ 1 (fun t ↦ X t i j)) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ frobNorm (matrixDeriv X t) ^ 2) volume a b := by
  have hsum : Continuous fun t ↦ ∑ i : m, ∑ j : n, ‖matrixDeriv X t i j‖ ^ 2 :=
    continuous_sum_univ_real fun i ↦ continuous_sum_univ_real fun j ↦
      ((hX i j).continuous_deriv le_rfl).norm.pow 2
  exact (hsum.congr fun t ↦ (frobNorm_sq_eq_sum_norm_sq _).symm).intervalIntegrable a b

private theorem intervalIntegrable_sum_univ_real {ι : Type*} [Fintype ι]
    {f : ι → ℝ → ℝ} {a b : ℝ} (hf : ∀ i, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i : ι, f i t) volume a b := by
  classical
  refine Finset.induction_on Finset.univ (by simp [intervalIntegrable_const]) fun i s his ih ↦ ?_
  have heq : (fun t ↦ ∑ j ∈ insert i s, f j t) = fun t ↦ f i t + ∑ j ∈ s, f j t := by
    funext t; exact Finset.sum_insert his
  rw [heq]; exact (hf i).add ih

section GlobalSVD

variable {m k : ℕ} {r : Fin k → ℕ}
  {B ΔB : Matrix (Fin m) (Fin (∑ j : Fin k, r j)) ℂ}
  {W : ℝ → Matrix (Fin m) (Fin m) ℂ}
  {V : ℝ → Matrix (Fin (∑ j : Fin k, r j)) (Fin (∑ j : Fin k, r j)) ℂ}
  {S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}

private theorem svd_block_deriv_lower_bound (hr : ∀ j : Fin k, 0 < r j)
    (hle : ∑ j : Fin k, r j ≤ m)
    (hW_ana : IsEntrywiseAnalytic W) (hV_ana : IsEntrywiseAnalytic V)
    (hS_ana : ∀ j, IsEntrywiseAnalytic (S j))
    (hW_unit : ∀ s, W s ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hV_unit : ∀ s, V s ∈ Matrix.unitaryGroup (Fin (∑ j : Fin k, r j)) ℂ)
    (hdecomp : ∀ s : ℝ, B + (s : ℂ) • ΔB = W s * tallBlockDiagPad hle (fun j ↦ S j s) * (V s)ᴴ)
    (hW_gauge :
      ∀ j s, (tallSlice hle (W s) j)ᴴ * matrixDeriv (fun u ↦ tallSlice hle (W u) j) s = 0)
    (hV_gauge : ∀ j s, (colSlice (V s) j)ᴴ * matrixDeriv (fun u ↦ colSlice (V u) j) s = 0)
    (t : ℝ) :
    2 * (∑ j : Fin k, frobNorm (matrixDeriv (S j) t) ^ 2) +
      (∑ j : Fin k, ((∑ i : Fin k, singGap (S j t) (S i t) ^ 2 *
          frobNorm ((tallSlice hle (W t) i)ᴴ *
            matrixDeriv (fun s ↦ tallSlice hle (W s) j) t) ^ 2) +
        sigmaBlockMin S j t ^ 2 *
          frobNorm ((tallNullSlice hle (W t))ᴴ *
            matrixDeriv (fun s ↦ tallSlice hle (W s) j) t) ^ 2)) +
      (∑ j : Fin k, ∑ i : Fin k, singGap (S j t) (S i t) ^ 2 *
        frobNorm ((colSlice (V t) i)ᴴ * matrixDeriv (fun s ↦ colSlice (V s) j) t) ^ 2) +
      (∑ j : Fin k, sigmaBlockMin S j t ^ 2 *
        frobNorm ((tallNullSlice hle (W t))ᴴ *
          matrixDeriv (fun s ↦ tallSlice hle (W s) j) t) ^ 2) ≤
      2 * frobNorm ΔB ^ 2 := by
  have hblocks := frobNorm_sq_eq_sum_tallBlocks hle (hW_unit t) (hV_unit t) ΔB
  let dB : Fin k → Fin k → ℝ := fun i j ↦
    frobNorm ((tallSlice hle (W t) i)ᴴ * ΔB * colSlice (V t) j) ^ 2
  have hpair : ∀ j i : Fin k,
      (if i = j then 2 * frobNorm (matrixDeriv (S j) t) ^ 2 else 0) +
        singGap (S j t) (S i t) ^ 2 *
          (frobNorm ((tallSlice hle (W t) i)ᴴ *
              matrixDeriv (fun s ↦ tallSlice hle (W s) j) t) ^ 2 +
            frobNorm ((colSlice (V t) i)ᴴ *
              matrixDeriv (fun s ↦ colSlice (V s) j) t) ^ 2) ≤
        dB i j + dB j i := by
    intro j i; obtain rfl | hij := eq_or_ne i j
    · simp only [ite_true, hW_gauge i t, hV_gauge i t, frobNorm_zero]
      have hdiag := matrixDeriv_svd_diag hle hW_ana hV_ana hS_ana hW_unit hV_unit
        hdecomp hW_gauge hV_gauge i t
      dsimp only [dB]; rw [← hdiag]; ring_nf; exact le_rfl
    · rw [ite_eq_right hij, zero_add, singGap_comm (S j t) (S i t)]
      obtain ⟨hc1, hc2⟩ := svd_offdiag_coupled hle hW_ana hV_ana hS_ana hW_unit hV_unit
        hdecomp hij t
      have hsylv := singGap_sq_mul_frobNorm_sq_add_le (hr i) (hr j) (S i t) (S j t)
        ((tallSlice hle (W t) i)ᴴ * matrixDeriv (fun s ↦ tallSlice hle (W s) j) t)
        ((colSlice (V t) i)ᴴ * matrixDeriv (fun s ↦ colSlice (V s) j) t)
      rw [hc1, hc2, frobNorm_neg, frobNorm_conjTranspose] at hsylv; exact hsylv
  have hnull : ∀ j : Fin k,
      sigmaBlockMin S j t ^ 2 *
        frobNorm ((tallNullSlice hle (W t))ᴴ *
          matrixDeriv (fun s ↦ tallSlice hle (W s) j) t) ^ 2 ≤
        frobNorm ((tallNullSlice hle (W t))ᴴ * ΔB * colSlice (V t) j) ^ 2 := fun j ↦ by
    rw [← svd_null_offdiag hle hW_ana hV_ana hS_ana hW_unit hV_unit hdecomp j t, sigmaBlockMin_def]
    exact sigma_min_sq_mul_frobNorm_sq_le (hr j) (S j t) _
  have hsum_pair := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
    Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpair j i
  have hsum_null := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hnull j
  have hdiag_sum : ∀ j : Fin k,
      ∑ i : Fin k, (if i = j then 2 * frobNorm (matrixDeriv (S j) t) ^ 2 else 0) =
        2 * frobNorm (matrixDeriv (S j) t) ^ 2 := fun _ ↦ by simp
  simp only [Finset.sum_add_distrib, hdiag_sum, mul_add] at hsum_pair ⊢
  have hpair_eq : (∑ x : Fin k, ∑ x_1 : Fin k, dB x_1 x) + (∑ x : Fin k, ∑ x_1 : Fin k, dB x x_1) =
      2 * (∑ i : Fin k, ∑ j : Fin k, dB i j) := by
    have hsw : ∑ x : Fin k, ∑ x_1 : Fin k, dB x_1 x = ∑ i : Fin k, ∑ j : Fin k, dB i j :=
      Finset.sum_comm
    rw [hsw]; ring
  rw [hpair_eq] at hsum_pair
  have h2sum : 2 * (∑ j : Fin k, frobNorm (matrixDeriv (S j) t) ^ 2) +
      ((∑ j : Fin k, ∑ i : Fin k, singGap (S j t) (S i t) ^ 2 *
          frobNorm ((tallSlice hle (W t) i)ᴴ *
            matrixDeriv (fun s ↦ tallSlice hle (W s) j) t) ^ 2) +
        ∑ j : Fin k, ∑ i : Fin k, singGap (S j t) (S i t) ^ 2 *
          frobNorm ((colSlice (V t) i)ᴴ * matrixDeriv (fun s ↦ colSlice (V s) j) t) ^ 2) ≤
      2 * ∑ i : Fin k, ∑ j : Fin k, dB i j := by
    rw [Finset.mul_sum]; exact hsum_pair
  have hnull2 : 2 * ∑ j : Fin k, sigmaBlockMin S j t ^ 2 *
        frobNorm ((tallNullSlice hle (W t))ᴴ *
          matrixDeriv (fun s ↦ tallSlice hle (W s) j) t) ^ 2 ≤
      2 * ∑ j : Fin k, frobNorm ((tallNullSlice hle (W t))ᴴ * ΔB * colSlice (V t) j) ^ 2 := by
    linarith
  rw [hblocks, mul_add]
  dsimp only [dB] at h2sum
  linarith

private theorem frobNorm_singDown_svd_endpoints_le (hle : ∑ j : Fin k, r j ≤ m)
    (hS_ana : ∀ j, IsEntrywiseAnalytic (S j))
    (hW_unit : ∀ s, W s ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hV_unit : ∀ s, V s ∈ Matrix.unitaryGroup (Fin (∑ j : Fin k, r j)) ℂ)
    (hdecomp : ∀ s : ℝ, B + (s : ℂ) • ΔB = W s * tallBlockDiagPad hle (fun j ↦ S j s) * (V s)ᴴ) :
    frobNorm (singDown (B + ΔB) - singDown B) ^ 2 ≤
      ∑ j : Fin k, ∫ t in (0 : ℝ)..1, frobNorm (matrixDeriv (S j) t) ^ 2 := by
  have hB0 : B = W 0 * tallBlockDiagPad hle (fun j ↦ S j 0) * (V 0)ᴴ := by simpa using hdecomp 0
  have hB1 : B + ΔB = W 1 * tallBlockDiagPad hle (fun j ↦ S j 1) * (V 1)ᴴ := by
    simpa using hdecomp 1
  have hs0 : singDown B = singDown (blockDiagMat (fun j ↦ S j 0)) := by
    rw [hB0]; exact singDown_unitary_mul_tallBlockDiagPad_mul_conjTranspose
      hle (hW_unit 0) (hV_unit 0) _
  have hs1 : singDown (B + ΔB) = singDown (blockDiagMat (fun j ↦ S j 1)) := by
    rw [hB1]; exact singDown_unitary_mul_tallBlockDiagPad_mul_conjTranspose
      hle (hW_unit 1) (hV_unit 1) _
  calc frobNorm (singDown (B + ΔB) - singDown B) ^ 2
      = frobNorm (singDown (blockDiagMat (fun j ↦ S j 1)) -
          singDown (blockDiagMat (fun j ↦ S j 0))) ^ 2 := by rw [hs0, hs1]
    _ ≤ frobNorm (blockDiagMat (fun j ↦ S j 1) - blockDiagMat (fun j ↦ S j 0)) ^ 2 :=
        frobNorm_singDown_sub_sq_le le_rfl _ _
    _ = ∑ j : Fin k, frobNorm (S j 1 - S j 0) ^ 2 := by
        rw [← blockDiagMat_sub, frobNorm_blockDiagMat_sq]
    _ ≤ ∑ j : Fin k, ∫ t in (0 : ℝ)..1, frobNorm (matrixDeriv (S j) t) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦
          frobNorm_sub_sq_le_integral_frobNorm_matrixDeriv_sq_unit (X := S j)
            (contDiff_of_isEntrywiseAnalytic (hS_ana j))

private theorem svd_weighted_combined_bound (hle : ∑ j : Fin k, r j ≤ m)
    (hW_ana : IsEntrywiseAnalytic W) (hV_ana : IsEntrywiseAnalytic V)
    (hS_ana : ∀ j, IsEntrywiseAnalytic (S j))
    (hW_unit : ∀ t, W t ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hV_unit : ∀ t, V t ∈ Matrix.unitaryGroup (Fin (∑ j : Fin k, r j)) ℂ)
    (hdecomp : ∀ t : ℝ, B + (t : ℂ) • ΔB = W t * tallBlockDiagPad hle (fun j ↦ S j t) * (V t)ᴴ)
    {cW cV : Fin k → ℝ} (hcW : ∀ j, 0 ≤ cW j) (hcV : ∀ j, 0 ≤ cV j)
    {cWn : ℝ} (hcWn : 0 ≤ cWn)
    (hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      2 * (∑ j : Fin k, frobNorm (matrixDeriv (S j) t) ^ 2) +
        (∑ j : Fin k, cW j * frobNorm (matrixDeriv (fun s ↦ tallSlice hle (W s) j) t) ^ 2) +
        cWn * frobNorm (matrixDeriv (fun s ↦ tallNullSlice hle (W s)) t) ^ 2 +
        (∑ j : Fin k, cV j * frobNorm (matrixDeriv (fun s ↦ colSlice (V s) j) t) ^ 2) ≤
        2 * frobNorm ΔB ^ 2) :
    2 * frobNorm (singDown (B + ΔB) - singDown B) ^ 2 +
      (∑ j : Fin k, cW j * frobNorm (tallSlice hle (W 1) j - tallSlice hle (W 0) j) ^ 2) +
      cWn * frobNorm (tallNullSlice hle (W 1) - tallNullSlice hle (W 0)) ^ 2 +
      (∑ j : Fin k, cV j * frobNorm (colSlice (V 1) j - colSlice (V 0) j) ^ 2) ≤
      2 * frobNorm ΔB ^ 2 := by
  have hS_int : ∀ j : Fin k,
      IntervalIntegrable (fun t ↦ frobNorm (matrixDeriv (S j) t) ^ 2) volume 0 1 :=
    fun j ↦ intervalIntegrable_frobNorm_matrixDeriv_sq
      (contDiff_of_isEntrywiseAnalytic (hS_ana j)) 0 1
  have hWj_cd : ∀ j : Fin k, ∀ a b, ContDiff ℝ 1 (fun t ↦ tallSlice hle (W t) j a b) :=
    fun _ a _ ↦ contDiff_of_isEntrywiseAnalytic hW_ana a _
  have hWn_cd : ∀ a b, ContDiff ℝ 1 (fun t ↦ tallNullSlice hle (W t) a b) :=
    fun a _ ↦ contDiff_of_isEntrywiseAnalytic hW_ana a _
  have hVj_cd : ∀ j : Fin k, ∀ a b, ContDiff ℝ 1 (fun t ↦ colSlice (V t) j a b) :=
    fun _ a _ ↦ contDiff_of_isEntrywiseAnalytic hV_ana a _
  have hWj_int : ∀ j : Fin k, IntervalIntegrable
      (fun t ↦ cW j * frobNorm (matrixDeriv (fun s ↦ tallSlice hle (W s) j) t) ^ 2) volume 0 1 :=
    fun j ↦ (intervalIntegrable_frobNorm_matrixDeriv_sq (hWj_cd j) 0 1).const_mul _
  have hWn_int : IntervalIntegrable
      (fun t ↦ cWn * frobNorm (matrixDeriv (fun s ↦ tallNullSlice hle (W s)) t) ^ 2) volume 0 1 :=
    (intervalIntegrable_frobNorm_matrixDeriv_sq hWn_cd 0 1).const_mul _
  have hVj_int : ∀ j : Fin k, IntervalIntegrable
      (fun t ↦ cV j * frobNorm (matrixDeriv (fun s ↦ colSlice (V s) j) t) ^ 2) volume 0 1 :=
    fun j ↦ (intervalIntegrable_frobNorm_matrixDeriv_sq (hVj_cd j) 0 1).const_mul _
  let fS : ℝ → ℝ := fun t ↦ 2 * ∑ j : Fin k, frobNorm (matrixDeriv (S j) t) ^ 2
  let fW : ℝ → ℝ := fun t ↦
    ∑ j : Fin k, cW j * frobNorm (matrixDeriv (fun s ↦ tallSlice hle (W s) j) t) ^ 2
  let fWn : ℝ → ℝ := fun t ↦ cWn * frobNorm (matrixDeriv (fun s ↦ tallNullSlice hle (W s)) t) ^ 2
  let fV : ℝ → ℝ := fun t ↦
    ∑ j : Fin k, cV j * frobNorm (matrixDeriv (fun s ↦ colSlice (V s) j) t) ^ 2
  have hsumS_int : IntervalIntegrable fS volume 0 1 :=
    (intervalIntegrable_sum_univ_real hS_int).const_mul 2
  have hsumW_int : IntervalIntegrable fW volume 0 1 :=
    intervalIntegrable_sum_univ_real hWj_int
  have hsumV_int : IntervalIntegrable fV volume 0 1 :=
    intervalIntegrable_sum_univ_real hVj_int
  have hint_le : (∫ t in (0 : ℝ)..1, (fS t + fW t + fWn t + fV t)) ≤
      ∫ _ in (0 : ℝ)..1, (2 * frobNorm ΔB ^ 2) :=
    intervalIntegral.integral_mono_on (zero_le_one' ℝ)
      (((hsumS_int.add hsumW_int).add hWn_int).add hsumV_int) intervalIntegrable_const hpt
  rw [intervalIntegral.integral_add ((hsumS_int.add hsumW_int).add hWn_int) hsumV_int,
    intervalIntegral.integral_add (hsumS_int.add hsumW_int) hWn_int,
    intervalIntegral.integral_add hsumS_int hsumW_int,
    intervalIntegral.integral_const] at hint_le
  have hIS : (∫ t in (0 : ℝ)..1, fS t) =
      2 * ∑ j : Fin k, ∫ t in (0 : ℝ)..1, frobNorm (matrixDeriv (S j) t) ^ 2 := by
    simp only [fS, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_finsetSum fun j _ ↦ hS_int j]
  have hIW : (∫ t in (0 : ℝ)..1, fW t) =
      ∑ j : Fin k, ∫ t in (0 : ℝ)..1,
        cW j * frobNorm (matrixDeriv (fun s ↦ tallSlice hle (W s) j) t) ^ 2 :=
    intervalIntegral.integral_finsetSum fun j _ ↦ hWj_int j
  have hIV : (∫ t in (0 : ℝ)..1, fV t) =
      ∑ j : Fin k, ∫ t in (0 : ℝ)..1,
        cV j * frobNorm (matrixDeriv (fun s ↦ colSlice (V s) j) t) ^ 2 :=
    intervalIntegral.integral_finsetSum fun j _ ↦ hVj_int j
  rw [hIS, hIW, hIV] at hint_le
  simp only [sub_zero, one_smul] at hint_le
  have hS_bd := frobNorm_singDown_svd_endpoints_le hle hS_ana hW_unit hV_unit hdecomp
  have hW_bd : ∑ j : Fin k, cW j * frobNorm (tallSlice hle (W 1) j - tallSlice hle (W 0) j) ^ 2 ≤
      ∑ j : Fin k, ∫ t in (0 : ℝ)..1,
        cW j * frobNorm (matrixDeriv (fun s ↦ tallSlice hle (W s) j) t) ^ 2 :=
    Finset.sum_le_sum fun j _ ↦ by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (frobNorm_sub_sq_le_integral_frobNorm_matrixDeriv_sq_unit
          (X := fun s ↦ tallSlice hle (W s) j) (hWj_cd j)) (hcW j)
  have hWn_bd : cWn * frobNorm (tallNullSlice hle (W 1) - tallNullSlice hle (W 0)) ^ 2 ≤
      ∫ t in (0 : ℝ)..1, fWn t := by
    dsimp only [fWn]; rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (frobNorm_sub_sq_le_integral_frobNorm_matrixDeriv_sq_unit
        (X := fun s ↦ tallNullSlice hle (W s)) hWn_cd) hcWn
  have hV_bd : ∑ j : Fin k, cV j * frobNorm (colSlice (V 1) j - colSlice (V 0) j) ^ 2 ≤
      ∑ j : Fin k, ∫ t in (0 : ℝ)..1,
        cV j * frobNorm (matrixDeriv (fun s ↦ colSlice (V s) j) t) ^ 2 :=
    Finset.sum_le_sum fun j _ ↦ by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (frobNorm_sub_sq_le_integral_frobNorm_matrixDeriv_sq_unit
          (X := fun s ↦ colSlice (V s) j) (hVj_cd j)) (hcV j)
  linarith

/-- **Global combined singular-value and singular-subspace perturbation bound** (rectangular case
`∑ j, r j ≤ m`): along an entrywise real-analytic block-SVD factorization
`B + t • ΔB = W(t) [diag(S_j(t)); 0] V(t)ᴴ` satisfying `W_j(t)ᴴ W_j'(t) = 0`,
`W_{k+1}(t)ᴴ W_{k+1}'(t) = 0`, and `V_j(t)ᴴ V_j'(t) = 0`, the squared Frobenius perturbations of
ordered singular values, leading left blocks, left null block, and right blocks are jointly bounded
by `frobNorm ΔB ^ 2`. -/
theorem svd_combined_bound (hr : ∀ j : Fin k, 0 < r j) (hle : ∑ j : Fin k, r j ≤ m)
    (hW_ana : IsEntrywiseAnalytic W) (hV_ana : IsEntrywiseAnalytic V)
    (hS_ana : ∀ j, IsEntrywiseAnalytic (S j))
    (hW_unit : ∀ t, W t ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hV_unit : ∀ t, V t ∈ Matrix.unitaryGroup (Fin (∑ j : Fin k, r j)) ℂ)
    (hdecomp : ∀ t : ℝ, B + (t : ℂ) • ΔB = W t * tallBlockDiagPad hle (fun j ↦ S j t) * (V t)ᴴ)
    (hW_gauge :
      ∀ j t, (tallSlice hle (W t) j)ᴴ * matrixDeriv (fun s ↦ tallSlice hle (W s) j) t = 0)
    (hW_null_gauge :
      ∀ t, (tallNullSlice hle (W t))ᴴ * matrixDeriv (fun s ↦ tallNullSlice hle (W s)) t = 0)
    (hV_gauge : ∀ j t, (colSlice (V t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (V s) j) t = 0) :
    frobNorm (singDown (B + ΔB) - singDown B) ^ 2 +
      (∑ j : Fin k, (rhoHatBlockMin S j ^ 2 / 2) *
        frobNorm (tallSlice hle (W 1) j - tallSlice hle (W 0) j) ^ 2) +
      (sigmaGlobalMin S ^ 2 / 2) *
        frobNorm (tallNullSlice hle (W 1) - tallNullSlice hle (W 0)) ^ 2 +
      (∑ j : Fin k, (rhoBlockMin S j ^ 2 / 2) *
        frobNorm (colSlice (V 1) j - colSlice (V 0) j) ^ 2) ≤
      frobNorm ΔB ^ 2 := by
  have h2 := svd_weighted_combined_bound hle hW_ana hV_ana hS_ana hW_unit hV_unit hdecomp
    (cW := fun j ↦ rhoHatBlockMin S j ^ 2) (fun _ ↦ sq_nonneg _)
    (cV := fun j ↦ rhoBlockMin S j ^ 2) (fun _ ↦ sq_nonneg _)
    (cWn := sigmaGlobalMin S ^ 2) (sq_nonneg _) fun t ht ↦ by
      have hbase := svd_block_deriv_lower_bound hr hle hW_ana hV_ana hS_ana hW_unit hV_unit
        hdecomp hW_gauge hV_gauge t
      have hW_j : ∀ j : Fin k,
          rhoHatBlockMin S j ^ 2 *
            frobNorm (matrixDeriv (fun s ↦ tallSlice hle (W s) j) t) ^ 2 ≤
            (∑ i : Fin k, singGap (S j t) (S i t) ^ 2 *
              frobNorm ((tallSlice hle (W t) i)ᴴ *
                matrixDeriv (fun s ↦ tallSlice hle (W s) j) t) ^ 2) +
            sigmaBlockMin S j t ^ 2 *
              frobNorm ((tallNullSlice hle (W t))ᴴ *
                matrixDeriv (fun s ↦ tallSlice hle (W s) j) t) ^ 2 := fun j ↦ by
        rw [frobNorm_sq_eq_sum_tallSlice_conjTranspose_mul hle (hW_unit t), mul_add, Finset.mul_sum]
        refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) ?_
        · obtain rfl | hij := eq_or_ne i j
          · rw [hW_gauge i t, frobNorm_zero]; simp
          · exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (rhoHatBlockMin_nonneg S j)
                ((rhoHatBlockMin_le_rhoHatBlock S j ht).trans
                  ((min_le_left _ _).trans (rhoBlock_le_singGap S hij t))) 2) (sq_nonneg _)
        · exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (rhoHatBlockMin_nonneg S j)
              ((rhoHatBlockMin_le_rhoHatBlock S j ht).trans (min_le_right _ _)) 2) (sq_nonneg _)
      have hV_j : ∀ j : Fin k,
          rhoBlockMin S j ^ 2 *
            frobNorm (matrixDeriv (fun s ↦ colSlice (V s) j) t) ^ 2 ≤
            ∑ i : Fin k, singGap (S j t) (S i t) ^ 2 *
              frobNorm ((colSlice (V t) i)ᴴ *
                matrixDeriv (fun s ↦ colSlice (V s) j) t) ^ 2 := fun j ↦ by
        rw [frobNorm_sq_eq_sum_colSlice_conjTranspose_mul (hV_unit t), Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        obtain rfl | hij := eq_or_ne i j
        · rw [hV_gauge i t, frobNorm_zero]; simp
        · exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (rhoBlockMin_nonneg S j)
              ((rhoBlockMin_le_rhoBlock S j ht).trans (rhoBlock_le_singGap S hij t)) 2)
            (sq_nonneg _)
      have hW_null :
          sigmaGlobalMin S ^ 2 *
            frobNorm (matrixDeriv (fun s ↦ tallNullSlice hle (W s)) t) ^ 2 ≤
            ∑ j : Fin k, sigmaBlockMin S j t ^ 2 *
              frobNorm ((tallNullSlice hle (W t))ᴴ *
                matrixDeriv (fun s ↦ tallSlice hle (W s) j) t) ^ 2 := by
        rw [frobNorm_sq_eq_sum_tallSlice_conjTranspose_mul hle (hW_unit t),
          hW_null_gauge t, frobNorm_zero, zero_pow two_ne_zero, add_zero, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [tallSlice_tallNullSlice_deriv_skew hle hW_ana hW_unit j t,
          frobNorm_neg, frobNorm_conjTranspose]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (sigmaGlobalMin_nonneg S) (sigmaGlobalMin_le_sigmaBlockMin S j ht) 2)
          (sq_nonneg _)
      linarith [Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hW_j j,
        Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hV_j j, hW_null]
  have hsumW : ∑ j : Fin k, (rhoHatBlockMin S j ^ 2 / 2) *
      frobNorm (tallSlice hle (W 1) j - tallSlice hle (W 0) j) ^ 2 =
      (∑ j : Fin k, rhoHatBlockMin S j ^ 2 *
        frobNorm (tallSlice hle (W 1) j - tallSlice hle (W 0) j) ^ 2) / 2 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsumV : ∑ j : Fin k, (rhoBlockMin S j ^ 2 / 2) *
      frobNorm (colSlice (V 1) j - colSlice (V 0) j) ^ 2 =
      (∑ j : Fin k, rhoBlockMin S j ^ 2 *
        frobNorm (colSlice (V 1) j - colSlice (V 0) j) ^ 2) / 2 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsumW, hsumV]; linarith

/-- The combined bound of `svd_combined_bound` sharpens the classical singular-value
Hoffman–Wielandt inequality `frobNorm (singDown (B + ΔB) - singDown B) ^ 2 ≤ frobNorm ΔB ^ 2`. -/
theorem frobNorm_singDown_sub_sq_le_of_svd_combined
    (hr : ∀ j : Fin k, 0 < r j) (hle : ∑ j : Fin k, r j ≤ m)
    (hW_ana : IsEntrywiseAnalytic W) (hV_ana : IsEntrywiseAnalytic V)
    (hS_ana : ∀ j, IsEntrywiseAnalytic (S j))
    (hW_unit : ∀ t, W t ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hV_unit : ∀ t, V t ∈ Matrix.unitaryGroup (Fin (∑ j : Fin k, r j)) ℂ)
    (hdecomp : ∀ t : ℝ, B + (t : ℂ) • ΔB = W t * tallBlockDiagPad hle (fun j ↦ S j t) * (V t)ᴴ)
    (hW_gauge :
      ∀ j t, (tallSlice hle (W t) j)ᴴ * matrixDeriv (fun s ↦ tallSlice hle (W s) j) t = 0)
    (hW_null_gauge :
      ∀ t, (tallNullSlice hle (W t))ᴴ * matrixDeriv (fun s ↦ tallNullSlice hle (W s)) t = 0)
    (hV_gauge : ∀ j t, (colSlice (V t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (V s) j) t = 0) :
    frobNorm (singDown (B + ΔB) - singDown B) ^ 2 ≤ frobNorm ΔB ^ 2 := by
  have hmain := svd_combined_bound hr hle hW_ana hV_ana hS_ana hW_unit hV_unit
    hdecomp hW_gauge hW_null_gauge hV_gauge
  have h1 : 0 ≤ ∑ j : Fin k, (rhoHatBlockMin S j ^ 2 / 2) *
      frobNorm (tallSlice hle (W 1) j - tallSlice hle (W 0) j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (sq_nonneg _)
  have h2 : 0 ≤ (sigmaGlobalMin S ^ 2 / 2) *
      frobNorm (tallNullSlice hle (W 1) - tallNullSlice hle (W 0)) ^ 2 :=
    mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (sq_nonneg _)
  have h3 : 0 ≤ ∑ j : Fin k, (rhoBlockMin S j ^ 2 / 2) *
      frobNorm (colSlice (V 1) j - colSlice (V 0) j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (sq_nonneg _)
  linarith

/-- **Global unitary factor bound** (rectangular case): bounding all left and right singular blocks
uniformly by `rhoHatGlobalMin S` and `rhoGlobalMin S` bounds `W 1 - W 0` and `V 1 - V 0`. -/
theorem svd_combined_bound_global (hr : ∀ j : Fin k, 0 < r j) (hle : ∑ j : Fin k, r j ≤ m)
    (hW_ana : IsEntrywiseAnalytic W) (hV_ana : IsEntrywiseAnalytic V)
    (hS_ana : ∀ j, IsEntrywiseAnalytic (S j))
    (hW_unit : ∀ t, W t ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hV_unit : ∀ t, V t ∈ Matrix.unitaryGroup (Fin (∑ j : Fin k, r j)) ℂ)
    (hdecomp : ∀ t : ℝ, B + (t : ℂ) • ΔB = W t * tallBlockDiagPad hle (fun j ↦ S j t) * (V t)ᴴ)
    (hW_gauge :
      ∀ j t, (tallSlice hle (W t) j)ᴴ * matrixDeriv (fun s ↦ tallSlice hle (W s) j) t = 0)
    (hW_null_gauge :
      ∀ t, (tallNullSlice hle (W t))ᴴ * matrixDeriv (fun s ↦ tallNullSlice hle (W s)) t = 0)
    (hV_gauge : ∀ j t, (colSlice (V t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (V s) j) t = 0) :
    frobNorm (singDown (B + ΔB) - singDown B) ^ 2 +
      (rhoHatGlobalMin S ^ 2 / 2) * frobNorm (W 1 - W 0) ^ 2 +
      (rhoGlobalMin S ^ 2 / 2) * frobNorm (V 1 - V 0) ^ 2 ≤
      frobNorm ΔB ^ 2 := by
  have hmain := svd_combined_bound hr hle hW_ana hV_ana hS_ana hW_unit hV_unit
    hdecomp hW_gauge hW_null_gauge hV_gauge
  have hW_split := frobNorm_sq_eq_sum_tallSlice_add_tallNullSlice hle (W 1 - W 0)
  simp only [tallSlice_sub, tallNullSlice_sub] at hW_split
  have hV_split := frobNorm_sq_eq_sum_colSlice (V 1 - V 0)
  simp only [colSlice_sub] at hV_split
  have hW_le : (rhoHatGlobalMin S ^ 2 / 2) * frobNorm (W 1 - W 0) ^ 2 ≤
      (∑ j : Fin k, (rhoHatBlockMin S j ^ 2 / 2) *
        frobNorm (tallSlice hle (W 1) j - tallSlice hle (W 0) j) ^ 2) +
      (sigmaGlobalMin S ^ 2 / 2) *
        frobNorm (tallNullSlice hle (W 1) - tallNullSlice hle (W 0)) ^ 2 := by
    rw [hW_split, mul_add, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_) ?_
    · exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (rhoHatGlobalMin_nonneg S) (rhoHatGlobalMin_le_rhoHatBlockMin S j) 2)
          (by norm_num)) (sq_nonneg _)
    · exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (rhoHatGlobalMin_nonneg S) (rhoHatGlobalMin_le_sigmaGlobalMin S) 2)
          (by norm_num)) (sq_nonneg _)
  have hV_le : (rhoGlobalMin S ^ 2 / 2) * frobNorm (V 1 - V 0) ^ 2 ≤
      ∑ j : Fin k, (rhoBlockMin S j ^ 2 / 2) *
        frobNorm (colSlice (V 1) j - colSlice (V 0) j) ^ 2 := by
    rw [hV_split, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (rhoGlobalMin_nonneg S) (rhoGlobalMin_le_rhoBlockMin S j) 2)
        (by norm_num)) (sq_nonneg _)
  linarith

/-- **Global combined singular-value and singular-subspace perturbation bound** (square case
`hm : ∑ j, r j = m`): when `B` and `ΔB` are square, both left and right singular subspace blocks
carry the pure inter-block gap weights `rhoBlockMin S j ^ 2 / 2`. -/
theorem svd_combined_bound_square (hr : ∀ j : Fin k, 0 < r j) (hm : ∑ j : Fin k, r j = m)
    (hW_ana : IsEntrywiseAnalytic W) (hV_ana : IsEntrywiseAnalytic V)
    (hS_ana : ∀ j, IsEntrywiseAnalytic (S j))
    (hW_unit : ∀ t, W t ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hV_unit : ∀ t, V t ∈ Matrix.unitaryGroup (Fin (∑ j : Fin k, r j)) ℂ)
    (hdecomp : ∀ t : ℝ, B + (t : ℂ) • ΔB = W t * tallBlockDiagPad hm.le (fun j ↦ S j t) * (V t)ᴴ)
    (hW_gauge :
      ∀ j t, (tallSlice hm.le (W t) j)ᴴ * matrixDeriv (fun s ↦ tallSlice hm.le (W s) j) t = 0)
    (hV_gauge : ∀ j t, (colSlice (V t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (V s) j) t = 0) :
    frobNorm (singDown (B + ΔB) - singDown B) ^ 2 +
      ∑ j : Fin k, (rhoBlockMin S j ^ 2 / 2) *
        (frobNorm (tallSlice hm.le (W 1) j - tallSlice hm.le (W 0) j) ^ 2 +
          frobNorm (colSlice (V 1) j - colSlice (V 0) j) ^ 2) ≤
      frobNorm ΔB ^ 2 := by
  have hnull_zero : ∀ {q : Type} [Fintype q] (X : Matrix (Fin (m - ∑ j : Fin k, r j)) q ℂ),
      frobNorm X = 0 := fun X ↦ by
    rw [frobNorm_eq_zero_iff]; ext a _; exact absurd a.2 (by omega)
  have h2 := svd_weighted_combined_bound hm.le hW_ana hV_ana hS_ana hW_unit hV_unit hdecomp
    (cW := fun j ↦ rhoBlockMin S j ^ 2) (fun _ ↦ sq_nonneg _)
    (cV := fun j ↦ rhoBlockMin S j ^ 2) (fun _ ↦ sq_nonneg _)
    (cWn := 0) le_rfl fun t ht ↦ by
      have hbase := svd_block_deriv_lower_bound hr hm.le hW_ana hV_ana hS_ana hW_unit hV_unit
        hdecomp hW_gauge hV_gauge t
      have hW_j : ∀ j : Fin k,
          rhoBlockMin S j ^ 2 *
            frobNorm (matrixDeriv (fun s ↦ tallSlice hm.le (W s) j) t) ^ 2 ≤
            (∑ i : Fin k, singGap (S j t) (S i t) ^ 2 *
              frobNorm ((tallSlice hm.le (W t) i)ᴴ *
                matrixDeriv (fun s ↦ tallSlice hm.le (W s) j) t) ^ 2) +
            sigmaBlockMin S j t ^ 2 *
              frobNorm ((tallNullSlice hm.le (W t))ᴴ *
                matrixDeriv (fun s ↦ tallSlice hm.le (W s) j) t) ^ 2 := fun j ↦ by
        rw [frobNorm_sq_eq_sum_tallSlice_conjTranspose_mul hm.le (hW_unit t),
          hnull_zero _, zero_pow two_ne_zero, add_zero, Finset.mul_sum, mul_zero, add_zero]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        obtain rfl | hij := eq_or_ne i j
        · rw [hW_gauge i t, frobNorm_zero]; simp
        · exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (rhoBlockMin_nonneg S j)
              ((rhoBlockMin_le_rhoBlock S j ht).trans (rhoBlock_le_singGap S hij t)) 2)
            (sq_nonneg _)
      have hV_j : ∀ j : Fin k,
          rhoBlockMin S j ^ 2 *
            frobNorm (matrixDeriv (fun s ↦ colSlice (V s) j) t) ^ 2 ≤
            ∑ i : Fin k, singGap (S j t) (S i t) ^ 2 *
              frobNorm ((colSlice (V t) i)ᴴ *
                matrixDeriv (fun s ↦ colSlice (V s) j) t) ^ 2 := fun j ↦ by
        rw [frobNorm_sq_eq_sum_colSlice_conjTranspose_mul (hV_unit t), Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        obtain rfl | hij := eq_or_ne i j
        · rw [hV_gauge i t, frobNorm_zero]; simp
        · exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (rhoBlockMin_nonneg S j)
              ((rhoBlockMin_le_rhoBlock S j ht).trans (rhoBlock_le_singGap S hij t)) 2)
            (sq_nonneg _)
      have hnn : 0 ≤ ∑ j : Fin k, sigmaBlockMin S j t ^ 2 *
          frobNorm ((tallNullSlice hm.le (W t))ᴴ *
            matrixDeriv (fun s ↦ tallSlice hm.le (W s) j) t) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
      linarith [Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hW_j j,
        Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hV_j j]
  rw [zero_mul, add_zero] at h2
  have hcomb : ∑ j : Fin k, (rhoBlockMin S j ^ 2 / 2) *
      (frobNorm (tallSlice hm.le (W 1) j - tallSlice hm.le (W 0) j) ^ 2 +
        frobNorm (colSlice (V 1) j - colSlice (V 0) j) ^ 2) =
      ((∑ j : Fin k, rhoBlockMin S j ^ 2 *
        frobNorm (tallSlice hm.le (W 1) j - tallSlice hm.le (W 0) j) ^ 2) +
        ∑ j : Fin k, rhoBlockMin S j ^ 2 *
          frobNorm (colSlice (V 1) j - colSlice (V 0) j) ^ 2) / 2 := by
    have hsplit : ∑ j : Fin k, (rhoBlockMin S j ^ 2 / 2) *
        (frobNorm (tallSlice hm.le (W 1) j - tallSlice hm.le (W 0) j) ^ 2 +
          frobNorm (colSlice (V 1) j - colSlice (V 0) j) ^ 2) =
        ∑ j : Fin k, ((rhoBlockMin S j ^ 2 *
          frobNorm (tallSlice hm.le (W 1) j - tallSlice hm.le (W 0) j) ^ 2) +
          rhoBlockMin S j ^ 2 *
            frobNorm (colSlice (V 1) j - colSlice (V 0) j) ^ 2) / 2 :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [hcomb]; linarith

/-- **Global unitary factor bound** (square case `hm : ∑ j, r j = m`):
`frobNorm (singDown (B + ΔB) - singDown B) ^ 2 +
  (rhoGlobalMin S ^ 2 / 2) * (frobNorm (W 1 - W 0) ^ 2 + frobNorm (V 1 - V 0) ^ 2) ≤
  frobNorm ΔB ^ 2`. -/
theorem svd_combined_bound_global_square (hr : ∀ j : Fin k, 0 < r j) (hm : ∑ j : Fin k, r j = m)
    (hW_ana : IsEntrywiseAnalytic W) (hV_ana : IsEntrywiseAnalytic V)
    (hS_ana : ∀ j, IsEntrywiseAnalytic (S j))
    (hW_unit : ∀ t, W t ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hV_unit : ∀ t, V t ∈ Matrix.unitaryGroup (Fin (∑ j : Fin k, r j)) ℂ)
    (hdecomp : ∀ t : ℝ, B + (t : ℂ) • ΔB = W t * tallBlockDiagPad hm.le (fun j ↦ S j t) * (V t)ᴴ)
    (hW_gauge :
      ∀ j t, (tallSlice hm.le (W t) j)ᴴ * matrixDeriv (fun s ↦ tallSlice hm.le (W s) j) t = 0)
    (hV_gauge : ∀ j t, (colSlice (V t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (V s) j) t = 0) :
    frobNorm (singDown (B + ΔB) - singDown B) ^ 2 +
      (rhoGlobalMin S ^ 2 / 2) * (frobNorm (W 1 - W 0) ^ 2 + frobNorm (V 1 - V 0) ^ 2) ≤
      frobNorm ΔB ^ 2 := by
  have hmain := svd_combined_bound_square hr hm hW_ana hV_ana hS_ana hW_unit hV_unit
    hdecomp hW_gauge hV_gauge
  have hW_split := frobNorm_sq_eq_sum_tallSlice_add_tallNullSlice hm.le (W 1 - W 0)
  have hWn0 : frobNorm (tallNullSlice hm.le (W 1 - W 0)) = 0 := by
    rw [frobNorm_eq_zero_iff]; ext _ c; exact absurd c.2 (by omega)
  rw [hWn0, zero_pow two_ne_zero, add_zero] at hW_split
  simp only [tallSlice_sub] at hW_split
  have hV_split := frobNorm_sq_eq_sum_colSlice (V 1 - V 0)
  simp only [colSlice_sub] at hV_split
  have hle : (rhoGlobalMin S ^ 2 / 2) * (frobNorm (W 1 - W 0) ^ 2 + frobNorm (V 1 - V 0) ^ 2) ≤
      ∑ j : Fin k, (rhoBlockMin S j ^ 2 / 2) *
        (frobNorm (tallSlice hm.le (W 1) j - tallSlice hm.le (W 0) j) ^ 2 +
          frobNorm (colSlice (V 1) j - colSlice (V 0) j) ^ 2) := by
    rw [hW_split, hV_split, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (rhoGlobalMin_nonneg S) (rhoGlobalMin_le_rhoBlockMin S j) 2)
        (by norm_num)) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  linarith

end GlobalSVD

/-- Cast-free square global combined singular-value and singular-subspace bound directly on
`Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ` with `colSlice` on both `W` and `V`. -/
theorem svd_combined_bound_square_colSlice {k : ℕ} {r : Fin k → ℕ} (hr : ∀ j : Fin k, 0 < r j)
    {B ΔB : Matrix (Fin (∑ j : Fin k, r j)) (Fin (∑ j : Fin k, r j)) ℂ}
    {W V : ℝ → Matrix (Fin (∑ j : Fin k, r j)) (Fin (∑ j : Fin k, r j)) ℂ}
    {S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    (hW_ana : IsEntrywiseAnalytic W) (hV_ana : IsEntrywiseAnalytic V)
    (hS_ana : ∀ j, IsEntrywiseAnalytic (S j))
    (hW_unit : ∀ t, W t ∈ Matrix.unitaryGroup (Fin (∑ j : Fin k, r j)) ℂ)
    (hV_unit : ∀ t, V t ∈ Matrix.unitaryGroup (Fin (∑ j : Fin k, r j)) ℂ)
    (hdecomp : ∀ t : ℝ, B + (t : ℂ) • ΔB = W t * blockDiagMat (fun j ↦ S j t) * (V t)ᴴ)
    (hW_gauge : ∀ j t, (colSlice (W t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (W s) j) t = 0)
    (hV_gauge : ∀ j t, (colSlice (V t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (V s) j) t = 0) :
    frobNorm (singDown (B + ΔB) - singDown B) ^ 2 +
      ∑ j : Fin k, (rhoBlockMin S j ^ 2 / 2) *
        (frobNorm (colSlice (W 1) j - colSlice (W 0) j) ^ 2 +
          frobNorm (colSlice (V 1) j - colSlice (V 0) j) ^ 2) ≤
      frobNorm ΔB ^ 2 := by
  have hpad : ∀ t : ℝ,
      tallBlockDiagPad (le_rfl : ∑ j : Fin k, r j ≤ ∑ j : Fin k, r j) (fun j ↦ S j t) =
        blockDiagMat (fun j ↦ S j t) := fun t ↦ by
    ext a b; simp [tallBlockDiagPad_def, tallDiagPad_apply, a.2]
  have hdecomp' : ∀ t : ℝ,
      B + (t : ℂ) • ΔB =
        W t * tallBlockDiagPad (le_rfl : ∑ j : Fin k, r j ≤ ∑ j : Fin k, r j)
          (fun j ↦ S j t) * (V t)ᴴ := fun t ↦ by rw [hpad, hdecomp t]
  simpa only [tallSlice_self] using
    svd_combined_bound_square hr rfl hW_ana hV_ana hS_ana hW_unit hV_unit hdecomp'
      (fun j t ↦ by simpa only [tallSlice_self] using hW_gauge j t) hV_gauge

/-- **Constant diagonal unitary phase alignment for `1 × 1` blocks**: when `r = fun _ : Fin n ↦ 1`,
there exists a constant diagonal unitary matrix `P` aligning every `1 × 1` scalar block at `t = 0`
to be real and nonnegative while preserving entrywise real-analyticity, the block-SVD factorization,
and the right-factor gauge `colSlice (V t * P) j`. -/
theorem exists_diag_unitary_phase_align {m n : ℕ} (hle : (∑ _ : Fin n, 1) ≤ m)
    {B ΔB : Matrix (Fin m) (Fin (∑ _ : Fin n, 1)) ℂ}
    {W : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {V : ℝ → Matrix (Fin (∑ _ : Fin n, 1)) (Fin (∑ _ : Fin n, 1)) ℂ}
    {S : ∀ _ : Fin n, ℝ → Matrix (Fin 1) (Fin 1) ℂ}
    (hV_ana : IsEntrywiseAnalytic V) (hS_ana : ∀ j, IsEntrywiseAnalytic (S j))
    (hV_unit : ∀ t, V t ∈ Matrix.unitaryGroup (Fin (∑ _ : Fin n, 1)) ℂ)
    (hdecomp : ∀ t : ℝ, B + (t : ℂ) • ΔB = W t * tallBlockDiagPad hle (fun j ↦ S j t) * (V t)ᴴ)
    (hV_gauge : ∀ j t, (colSlice (V t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (V s) j) t = 0) :
    ∃ (P : Matrix (Fin (∑ _ : Fin n, 1)) (Fin (∑ _ : Fin n, 1)) ℂ)
      (S' : ∀ _ : Fin n, ℝ → Matrix (Fin 1) (Fin 1) ℂ),
      P ∈ Matrix.unitaryGroup (Fin (∑ _ : Fin n, 1)) ℂ ∧ P.IsDiag ∧
      (∀ j : Fin n, IsEntrywiseAnalytic (S' j)) ∧
      (∀ j : Fin n, ∀ t : ℝ,
        S' j t 0 0 =
          S j t 0 0 *
            P ((blockEquiv (fun _ : Fin n ↦ 1)).symm ⟨j, 0⟩)
              ((blockEquiv (fun _ : Fin n ↦ 1)).symm ⟨j, 0⟩)) ∧
      (∀ j : Fin n, (S' j 0 0 0).im = 0 ∧ 0 ≤ (S' j 0 0 0).re) ∧
      (∀ t : ℝ, V t * P ∈ Matrix.unitaryGroup (Fin (∑ _ : Fin n, 1)) ℂ) ∧
      IsEntrywiseAnalytic (fun t ↦ V t * P) ∧
      (∀ t : ℝ, B + (t : ℂ) • ΔB = W t * tallBlockDiagPad hle (fun j ↦ S' j t) * (V t * P)ᴴ) ∧
      (∀ j t, (colSlice (V t * P) j)ᴴ * matrixDeriv (fun s ↦ colSlice (V s * P) j) t = 0) := by
  let r1 : Fin n → ℕ := fun _ ↦ 1
  let ph : Fin n → ℂ := fun j ↦
    if S j 0 0 0 = 0 then 1 else star (S j 0 0 0) / (‖S j 0 0 0‖ : ℂ)
  have hph_norm : ∀ j : Fin n, ph j * star (ph j) = 1 := fun j ↦ by
    dsimp only [ph]; split_ifs with hz; · simp
    have hnorm_ne : (‖S j 0 0 0‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    have hmul : S j 0 0 0 * star (S j 0 0 0) = ((‖S j 0 0 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [star_div₀, star_star, RCLike.star_def, Complex.conj_ofReal]
    calc (star (S j 0 0 0) / (‖S j 0 0 0‖ : ℂ)) * (S j 0 0 0 / (‖S j 0 0 0‖ : ℂ))
        = (S j 0 0 0 * star (S j 0 0 0)) / ((‖S j 0 0 0‖ : ℂ) ^ 2) := by ring
      _ = 1 := by rw [hmul]; push_cast; exact div_self (pow_ne_zero 2 hnorm_ne)
  let Pb : ∀ _ : Fin n, Matrix (Fin 1) (Fin 1) ℂ := fun j ↦ Matrix.of fun _ _ ↦ ph j
  have hPb_unit : ∀ j : Fin n, Pb j ∈ Matrix.unitaryGroup (Fin 1) ℂ := fun j ↦ by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]; ext a b
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0]; simpa [Pb, Matrix.mul_apply] using hph_norm j
  let P : Matrix (Fin (∑ _ : Fin n, 1)) (Fin (∑ _ : Fin n, 1)) ℂ := blockDiagMat (s := r1) Pb
  have hP_unit : P ∈ Matrix.unitaryGroup (Fin (∑ _ : Fin n, 1)) ℂ :=
    mem_unitaryGroup_blockDiagMat hPb_unit
  have hPP : P * Pᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hP_unit
  have hP_diag : P.IsDiag := fun a b hab ↦ by
    simp only [P, blockDiagMat_def, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    exact Matrix.blockDiagonal'_apply_ne Pb _ _ fun heq ↦ hab <|
      (blockEquiv r1).injective <| Sigma.ext heq <| heq_of_eq (Subsingleton.elim _ _)
  have hP_entry : ∀ j : Fin n,
      P ((blockEquiv (fun _ : Fin n ↦ 1)).symm ⟨j, 0⟩)
        ((blockEquiv (fun _ : Fin n ↦ 1)).symm ⟨j, 0⟩) = ph j := fun j ↦ by
    simp [P, Pb, r1, blockDiagMat_def, Matrix.blockDiagonal'_apply_eq]
  let S' : ∀ _ : Fin n, ℝ → Matrix (Fin 1) (Fin 1) ℂ := fun j t ↦ S j t * Pb j
  have hS'_align : ∀ j : Fin n, (S' j 0 0 0).im = 0 ∧ 0 ≤ (S' j 0 0 0).re := fun j ↦ by
    have hent : S' j 0 0 0 = S j 0 0 0 * ph j := by simp [S', Pb, Matrix.mul_apply]
    rw [hent]; dsimp only [ph]; split_ifs with hz; · simp [hz]
    have hnorm_ne : (‖S j 0 0 0‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    have heq : S j 0 0 0 * (star (S j 0 0 0) / (‖S j 0 0 0‖ : ℂ)) = (‖S j 0 0 0‖ : ℂ) := by
      calc S j 0 0 0 * (star (S j 0 0 0) / (‖S j 0 0 0‖ : ℂ))
          = (S j 0 0 0 * star (S j 0 0 0)) / (‖S j 0 0 0‖ : ℂ) := by ring
        _ = (((‖S j 0 0 0‖ : ℂ) ^ 2) / (‖S j 0 0 0‖ : ℂ)) := by
            rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
        _ = (‖S j 0 0 0‖ : ℂ) := by rw [sq, mul_div_cancel_right₀ _ hnorm_ne]
    rw [heq]; exact ⟨Complex.ofReal_im _, by simp [norm_nonneg]⟩
  have hpad_mul : ∀ t : ℝ,
      tallBlockDiagPad hle (fun j ↦ S' j t) = tallBlockDiagPad hle (fun j ↦ S j t) * P := fun t ↦ by
    rw [tallBlockDiagPad_def, tallBlockDiagPad_def]
    rw [tallDiagPad_eq_mul hle (blockDiagMat (s := r1) (fun j ↦ S' j t))]
    rw [tallDiagPad_eq_mul hle (blockDiagMat (s := r1) (fun j ↦ S j t))]
    rw [Matrix.mul_assoc]
    congr 1
    exact (blockDiagMat_mul (fun j ↦ S j t) Pb).symm
  refine ⟨P, S', hP_unit, hP_diag,
    fun j ↦ isEntrywiseAnalytic_mul (hS_ana j) (isEntrywiseAnalytic_const (Pb j)),
    fun j t ↦ by rw [hP_entry j]; simp [S', Pb, Matrix.mul_apply],
    hS'_align,
    fun t ↦ (Matrix.unitaryGroup _ ℂ).mul_mem (hV_unit t) hP_unit,
    isEntrywiseAnalytic_mul hV_ana (isEntrywiseAnalytic_const P),
    fun t ↦ ?_, fun j t ↦ ?_⟩
  · rw [hpad_mul t, Matrix.conjTranspose_mul, Matrix.mul_assoc (W t),
      Matrix.mul_assoc _ P (Pᴴ * (V t)ᴴ), ← Matrix.mul_assoc P Pᴴ (V t)ᴴ,
      hPP, Matrix.one_mul, ← Matrix.mul_assoc, hdecomp t]
  · have hslice : ∀ s : ℝ, colSlice (V s * P) j = colSlice (V s) j * Pb j :=
      fun s ↦ colSlice_mul_blockDiagMat (V s) Pb j
    rw [hslice t, show (fun s ↦ colSlice (V s * P) j) = fun s ↦ colSlice (V s) j * Pb j from
      funext hslice]
    have hd_mul := matrixDeriv_mul (X := fun s ↦ colSlice (V s) j) (Y := fun _ ↦ Pb j)
      (fun a _ ↦ hV_ana.differentiableAt a _ t) (fun _ _ ↦ differentiableAt_const _)
    rw [hd_mul, matrixDeriv_const, Matrix.mul_zero, add_zero, Matrix.conjTranspose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc (colSlice (V t) j)ᴴ _ (Pb j), hV_gauge j t,
      Matrix.zero_mul, Matrix.mul_zero]

private theorem single_block_right_const {r : Fin 1 → ℕ}
    {V : ℝ → Matrix (Fin (∑ j : Fin 1, r j)) (Fin (∑ j : Fin 1, r j)) ℂ}
    (hV_ana : IsEntrywiseAnalytic V)
    (hV_unit : ∀ t, V t ∈ Matrix.unitaryGroup (Fin (∑ j : Fin 1, r j)) ℂ)
    (hV_gauge : ∀ j t, (colSlice (V t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (V s) j) t = 0) :
    V 1 = V 0 := by
  have hd0 : ∀ t : ℝ, matrixDeriv V t = 0 := fun t ↦ by
    have hid0 : colSlice (V t) 0 * (colSlice (V t) 0)ᴴ =
        (1 : Matrix (Fin (∑ j : Fin 1, r j)) (Fin (∑ j : Fin 1, r j)) ℂ) := by
      have hid := sum_colSlice_mul_conjTranspose_of_mem_unitaryGroup (hV_unit t)
      conv at hid => lhs; rw [Fin.sum_univ_one]
      exact hid
    have hslice0 : colSlice (matrixDeriv V t) 0 = 0 := by
      have h1 : (1 : Matrix (Fin (∑ j : Fin 1, r j)) (Fin (∑ j : Fin 1, r j)) ℂ) *
            matrixDeriv (fun s ↦ colSlice (V s) 0) t =
          matrixDeriv (fun s ↦ colSlice (V s) 0) t := Matrix.one_mul _
      rw [← matrixDeriv_colSlice V 0 t, ← h1, ← hid0, Matrix.mul_assoc, hV_gauge 0 t,
        Matrix.mul_zero]
    ext a b
    rcases hb : blockEquiv r b with ⟨j, c⟩
    have hj0 : j = 0 := Subsingleton.elim j 0
    subst hj0
    have heq : (blockEquiv r).symm ⟨0, c⟩ = b := (blockEquiv r).symm_apply_eq.mpr hb.symm
    have h0 := congrFun (congrFun hslice0 a) c
    rw [colSlice_apply, heq] at h0
    exact h0
  ext a b
  have hsub := sub_apply_eq_intervalIntegral_matrixDeriv (zero_le_one' ℝ)
    (fun i j ↦ (contDiff_of_isEntrywiseAnalytic hV_ana i j).contDiffOn) a b
  simp only [hd0, Matrix.zero_apply, intervalIntegral.integral_zero] at hsub
  exact sub_eq_zero.mp hsub

/-- **Single-block square reduction (`k = 1`, `∑ j, r j = m`)**: the gauge conditions force both
unitary factors to be constant (`W 1 = W 0` and `V 1 = V 0`). -/
theorem svd_single_block_const_square {m : ℕ} {r : Fin 1 → ℕ} (hm : ∑ j : Fin 1, r j = m)
    {W : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {V : ℝ → Matrix (Fin (∑ j : Fin 1, r j)) (Fin (∑ j : Fin 1, r j)) ℂ}
    (hW_ana : IsEntrywiseAnalytic W) (hV_ana : IsEntrywiseAnalytic V)
    (hW_unit : ∀ t, W t ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hV_unit : ∀ t, V t ∈ Matrix.unitaryGroup (Fin (∑ j : Fin 1, r j)) ℂ)
    (hW_gauge :
      ∀ j t, (tallSlice hm.le (W t) j)ᴴ * matrixDeriv (fun s ↦ tallSlice hm.le (W s) j) t = 0)
    (hV_gauge : ∀ j t, (colSlice (V t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (V s) j) t = 0) :
    W 1 = W 0 ∧ V 1 = V 0 := by
  refine ⟨?_, single_block_right_const hV_ana hV_unit hV_gauge⟩
  let W' : ℝ → Matrix (Fin (∑ j : Fin 1, r j)) (Fin (∑ j : Fin 1, r j)) ℂ :=
    fun t ↦ (W t).submatrix (finCongr hm) (finCongr hm)
  have hW'_ana : IsEntrywiseAnalytic W' :=
    (isEntrywiseAnalytic_def W').mpr fun a b ↦
      (isEntrywiseAnalytic_def W).mp hW_ana (finCongr hm a) (finCongr hm b)
  have hW'_unit : ∀ t, W' t ∈ Matrix.unitaryGroup (Fin (∑ j : Fin 1, r j)) ℂ := fun t ↦ by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]; ext a b
    have hent := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp (hW_unit t))
      (finCongr hm a)) (finCongr hm b)
    simpa only [W', Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      Matrix.one_apply, (finCongr hm).injective.eq_iff] using
      ((Equiv.sum_comp (finCongr hm) fun c ↦
        star (W t c (finCongr hm a)) * W t c (finCongr hm b)).trans hent)
  have hslice_eq : ∀ s : ℝ, ∀ j : Fin 1,
      colSlice (W' s) j = (tallSlice hm.le (W s) j).submatrix (finCongr hm) id := fun s j ↦ by
    ext a c; simp only [W', colSlice_apply, tallSlice_apply, Matrix.submatrix_apply, id_eq]
    exact congrArg (W s (finCongr hm a)) (Fin.ext rfl)
  have hW'_gauge : ∀ j t,
      (colSlice (W' t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (W' s) j) t = 0 := fun j t ↦ by
    ext c₁ c₂
    have hent := congrFun (congrFun (hW_gauge j t) c₁) c₂
    simp only [hslice_eq, Matrix.mul_apply, Matrix.conjTranspose_apply, matrixDeriv_apply,
      Matrix.submatrix_apply, id_eq, Matrix.zero_apply] at hent ⊢
    exact (Equiv.sum_comp (finCongr hm) _).trans hent
  have hW'10 := single_block_right_const hW'_ana hW'_unit hW'_gauge
  ext a b
  simpa [W'] using congrFun (congrFun hW'10 ((finCongr hm).symm a)) ((finCongr hm).symm b)

/-- **Single-block rectangular reduction (`k = 1`, `∑ j, r j ≤ m`)**: `V 1 = V 0`, and the global
combined bound retains the sharpening null-space perturbation term
`(sigmaGlobalMin S ^ 2 / 2) * frobNorm (tallNullSlice hle (W 1) - tallNullSlice hle (W 0)) ^ 2`. -/
theorem svd_single_block_null_bound {m : ℕ} {r : Fin 1 → ℕ}
    (hr : ∀ j : Fin 1, 0 < r j) (hle : ∑ j : Fin 1, r j ≤ m)
    {B ΔB : Matrix (Fin m) (Fin (∑ j : Fin 1, r j)) ℂ}
    {W : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {V : ℝ → Matrix (Fin (∑ j : Fin 1, r j)) (Fin (∑ j : Fin 1, r j)) ℂ}
    {S : ∀ j : Fin 1, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    (hW_ana : IsEntrywiseAnalytic W) (hV_ana : IsEntrywiseAnalytic V)
    (hS_ana : ∀ j, IsEntrywiseAnalytic (S j))
    (hW_unit : ∀ t, W t ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hV_unit : ∀ t, V t ∈ Matrix.unitaryGroup (Fin (∑ j : Fin 1, r j)) ℂ)
    (hdecomp : ∀ t : ℝ, B + (t : ℂ) • ΔB = W t * tallBlockDiagPad hle (fun j ↦ S j t) * (V t)ᴴ)
    (hW_gauge :
      ∀ j t, (tallSlice hle (W t) j)ᴴ * matrixDeriv (fun s ↦ tallSlice hle (W s) j) t = 0)
    (hW_null_gauge :
      ∀ t, (tallNullSlice hle (W t))ᴴ * matrixDeriv (fun s ↦ tallNullSlice hle (W s)) t = 0)
    (hV_gauge : ∀ j t, (colSlice (V t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (V s) j) t = 0) :
    V 1 = V 0 ∧
      frobNorm (singDown (B + ΔB) - singDown B) ^ 2 +
        (sigmaGlobalMin S ^ 2 / 2) *
          frobNorm (tallNullSlice hle (W 1) - tallNullSlice hle (W 0)) ^ 2 ≤
        frobNorm ΔB ^ 2 := by
  refine ⟨single_block_right_const hV_ana hV_unit hV_gauge, ?_⟩
  have hmain := svd_combined_bound hr hle hW_ana hV_ana hS_ana hW_unit hV_unit
    hdecomp hW_gauge hW_null_gauge hV_gauge
  have h1 : 0 ≤ ∑ j : Fin 1, (rhoHatBlockMin S j ^ 2 / 2) *
      frobNorm (tallSlice hle (W 1) j - tallSlice hle (W 0) j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (sq_nonneg _)
  have h2 : 0 ≤ ∑ j : Fin 1, (rhoBlockMin S j ^ 2 / 2) *
      frobNorm (colSlice (V 1) j - colSlice (V 0) j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (sq_nonneg _)
  linarith

end Papers.arxiv_2509_10688
end

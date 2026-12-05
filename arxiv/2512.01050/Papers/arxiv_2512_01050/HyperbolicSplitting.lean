module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamanth Sreekanth, "Contraction Mapping:
   Case Studies", arXiv:2512.01050 (v1), https://arxiv.org/abs/2512.01050v1. Dedicated to the
   public domain (2025) under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see Section 4(b) of
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_2512_01050.DynamicalPrelims

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Lyapunov-Adapted Hyperbolic Splitting and Exponential Intertwining

This module formalizes the adapted linear block-diagonalization and exponential intertwining
setup from Section 2 of Shamanth Sreekanth, *"Contraction Mapping: Case Studies"*
(`arXiv:2512.01050v1`), constructing a Lyapunov-adapted basis on each invariant block so that
the discrete-time exponentials `exp P` and `exp (-Q)` have Euclidean operator norm strictly
less than `1`.

## Main declarations

* **Lyapunov-adapted block-diagonal similarity**:
  `exists_adapted_basis_of_isHurwitzStable`, `exists_adapted_blockDiagonal_similarity`.
* **Exponential automorphisms and split-coordinate intertwining**:
  `expMatrixCLE`, `expMatrixCLE_def`, `coe_expMatrixCLE`, `expMatrixCLE_apply`,
  `symm_expMatrixCLE`, `splitBasisCLE`, `splitBasisCLE_def`, `splitBasisCLE_apply`,
  `splitBasisCLE_symm_apply`, `toEuclideanCLM_apply_splitBasisCLE`,
  `toEuclideanCLM_exp_smul_apply_splitBasisCLE`, `linearMatrixFlow_apply_splitBasisCLE`,
  `expMatrixCLE_apply_splitBasisCLE`.

## Source correspondence

- Source file: `ContractionMapping-2.tex` (`arXiv:2512.01050v1`),
  Section 2 (*The Hartman Grobman Theorem*), lines 542–556 and 598–607, eq. (8):
  - Stable/unstable block-diagonalization and strict one-step operator-norm bounds `‖e^P‖ < 1`,
    `‖(e^Q)⁻¹‖ < 1`: `exists_adapted_basis_of_isHurwitzStable`,
    `exists_adapted_blockDiagonal_similarity`, `expMatrixCLE`, `splitBasisCLE`,
    `toEuclideanCLM_apply_splitBasisCLE`, `toEuclideanCLM_exp_smul_apply_splitBasisCLE`,
    `linearMatrixFlow_apply_splitBasisCLE`, `expMatrixCLE_apply_splitBasisCLE`.

## Formalization Notes

- In `arXiv:2512.01050v1`, Section 2 (lines 542–548 and 598–607, eq. (8)), after block
  diagonalizing `A` into Hurwitz-stable `P` and anti-Hurwitz `Q`, the proof sets `B = e^P` and
  `C = e^Q` and asserts `b = ‖B‖ < 1` and `c = ‖C⁻¹‖ < 1`. In the standard Euclidean operator norm
  for an arbitrary real block-diagonalization (or unscaled real Jordan form with unit off-diagonal
  entries), `‖e^P‖` can exceed `1` due to transient non-normal growth even when every eigenvalue of
  `P` has negative real part. Following Perko (1991, §2.7), a further invertible change of basis on
  each invariant block (constructed here via a finite-horizon discrete Lyapunov Gram factorization
  in `exists_adapted_basis_of_isHurwitzStable` and `exists_adapted_blockDiagonal_similarity`)
  ensures `‖e^P‖ < 1` and `‖e^{-Q}‖ < 1` in the Euclidean operator norm of the adapted coordinates.
-/

@[expose] public section

namespace Papers.arxiv_2512_01050

open NormedSpace Polynomial
open scoped InnerProductSpace Matrix

/-! ### Lyapunov-Adapted Block-Diagonal Similarity and Strict One-Step Contractions -/

section AdaptedBlockDiagonal

private lemma norm_sq_toEuclideanCLM_eq_inner_conjTranspose_mul {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ ^ 2 =
      ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᴴ * A) x⟫_ℝ := by
  rw [map_mul, mul_apply_eq_comp, ← Matrix.adjoint_toEuclideanCLM,
    ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]

/-- **Lyapunov-adapted basis for Hurwitz-stable matrices.** Every real Hurwitz-stable `d × d`
matrix `M` is similar via an invertible matrix `U` (`U.det ≠ 0`) to a Hurwitz-stable matrix
`P = U⁻¹ * M * U` whose time-`1` exponential satisfies the strict Euclidean operator-norm
contraction bound `‖Matrix.toEuclideanCLM (NormedSpace.exp P)‖ < 1`. -/
theorem exists_adapted_basis_of_isHurwitzStable {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHurwitzStable) :
    ∃ U : Matrix (Fin d) (Fin d) ℝ,
      U.det ≠ 0 ∧ (U⁻¹ * M * U).IsHurwitzStable ∧
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (U⁻¹ * M * U))‖ < 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, by simp, by simpa using hM, ?_⟩
    have hsub : Subsingleton (EuclideanSpace ℝ (Fin 0) →L[ℝ] EuclideanSpace ℝ (Fin 0)) :=
      inferInstance
    rw [Subsingleton.elim
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp ((1 : Matrix (Fin 0) (Fin 0) ℝ)⁻¹ * M * 1)))
      0, norm_zero]
    exact zero_lt_one
  · have : NeZero d := ⟨hd.ne'⟩
    let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      Matrix.toEuclideanCLM (𝕜 := ℝ) M
    obtain ⟨K, α, hK, hα, hdecay⟩ :=
      ((Matrix.isHurwitzStable_toEuclideanCLM_iff M).2 hM).exists_exp_decay
    let N : ℕ := Nat.ceil ((2 * K) / α) + 1
    have hN_pos : 1 ≤ N := Nat.le_add_left 1 _
    have hKN_half : ‖NormedSpace.exp ((N : ℝ) • L)‖ ≤ 1 / 2 := by
      have hceil : (2 * K) / α ≤ (N : ℝ) := by
        calc (2 * K) / α ≤ (Nat.ceil ((2 * K) / α) : ℝ) := Nat.le_ceil _
          _ ≤ (N : ℝ) := by exact_mod_cast Nat.le_succ _
      have hαN : 2 * K ≤ α * (N : ℝ) := (div_le_iff₀' hα).1 hceil
      have hexp_ge : 2 * K ≤ Real.exp (α * (N : ℝ)) := by
        linarith [Real.add_one_le_exp (α * (N : ℝ))]
      have hprod : (2 * K) * Real.exp (-α * (N : ℝ)) ≤ 1 := by
        have hmul := mul_le_mul_of_nonneg_right hexp_ge (Real.exp_pos (-α * (N : ℝ))).le
        rwa [← Real.exp_add, show α * (N : ℝ) + -α * (N : ℝ) = 0 by ring, Real.exp_zero] at hmul
      exact (hdecay (N : ℝ) (Nat.cast_nonneg N)).trans (by linarith)
    let E : ℕ → Matrix (Fin d) (Fin d) ℝ := fun j ↦ NormedSpace.exp ((j : ℝ) • M)
    let G : Matrix (Fin d) (Fin d) ℝ := ∑ j ∈ Finset.range N, (E j)ᴴ * E j
    obtain ⟨W, hGW⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp
      (Matrix.posSemidef_sum (Finset.range N) fun j _ ↦
        Matrix.posSemidef_conjTranspose_mul_self (E j))
    have hW_norm_sq (x : EuclideanSpace ℝ (Fin d)) :
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W x‖ ^ 2 =
          ∑ j ∈ Finset.range N, ‖NormedSpace.exp ((j : ℝ) • L) x‖ ^ 2 := by
      rw [norm_sq_toEuclideanCLM_eq_inner_conjTranspose_mul, ← hGW, map_sum,
        sum_apply, inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← norm_sq_toEuclideanCLM_eq_inner_conjTranspose_mul, toEuclideanCLM_exp_smul]
    have hW_coercive (x : EuclideanSpace ℝ (Fin d)) :
        ‖x‖ ^ 2 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W x‖ ^ 2 := by
      let term : ℕ → ℝ := fun j ↦ ‖NormedSpace.exp ((j : ℝ) • L) x‖ ^ 2
      have h0_mem : 0 ∈ Finset.range N := Finset.mem_range.2 hN_pos
      have hterm0 : term 0 = ‖x‖ ^ 2 := by
        simp [term]
      rw [hW_norm_sq, ← hterm0]
      exact Finset.single_le_sum (f := term) (fun j _ ↦ sq_nonneg _) h0_mem
    have hW_inj : Function.Injective (Matrix.toEuclideanCLM (𝕜 := ℝ) W) := by
      intro x₁ x₂ h12
      have hsub : Matrix.toEuclideanCLM (𝕜 := ℝ) W (x₁ - x₂) = 0 := by
        rw [map_sub, h12, sub_self]
      have h0 : ‖x₁ - x₂‖ ^ 2 ≤ 0 := by
        simpa [hsub] using hW_coercive (x₁ - x₂)
      exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm h0 (sq_nonneg _))))
    have hW_det : W.det ≠ 0 := by
      intro hdet0
      obtain ⟨v, hv, hWv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
      have hv_eq : WithLp.toLp 2 v = (0 : EuclideanSpace ℝ (Fin d)) :=
        hW_inj (by
          rw [map_zero]
          exact PiLp.ext fun i ↦ by simpa [Matrix.toEuclideanCLM_apply] using congrFun hWv i)
      exact hv (funext fun i ↦ congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u.ofLp i) hv_eq)
    let U : Matrix (Fin d) (Fin d) ℝ := W⁻¹
    have hW_unit : IsUnit W.det := isUnit_iff_ne_zero.2 hW_det
    have hWU : W * U = 1 := Matrix.mul_nonsing_inv W hW_unit
    have hU_det : U.det ≠ 0 := fun h0 ↦
      zero_ne_one (by simpa [Matrix.det_mul, h0] using congrArg Matrix.det hWU : (0 : ℝ) = 1)
    have hU_inv : U⁻¹ = W := Matrix.inv_eq_left_inv hWU
    let opTerm : ℕ → ℝ := fun j ↦ ‖NormedSpace.exp ((j : ℝ) • L)‖ ^ 2
    let CN : ℝ := ∑ j ∈ Finset.range N, opTerm j
    have hCN_ge_one : 1 ≤ CN := by
      have h0_mem : 0 ∈ Finset.range N := Finset.mem_range.2 hN_pos
      have hop0 : opTerm 0 = 1 := by
        simp [opTerm]
      rw [← hop0]
      exact Finset.single_le_sum (f := opTerm) (fun j _ ↦ sq_nonneg _) h0_mem
    have hCN_pos : 0 < 2 * CN := by linarith
    have hW_upper (x : EuclideanSpace ℝ (Fin d)) :
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W x‖ ^ 2 ≤ CN * ‖x‖ ^ 2 := by
      rw [hW_norm_sq, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      dsimp only [opTerm]
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ _) 2
    have hshift (x : EuclideanSpace ℝ (Fin d)) :
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W (NormedSpace.exp L x)‖ ^ 2 =
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W x‖ ^ 2 - ‖x‖ ^ 2 +
            ‖NormedSpace.exp ((N : ℝ) • L) x‖ ^ 2 := by
      rw [hW_norm_sq, hW_norm_sq]
      have hstep (j : ℕ) :
          NormedSpace.exp ((j : ℝ) • L) (NormedSpace.exp L x) =
            NormedSpace.exp (((j + 1 : ℕ) : ℝ) • L) x := by
        rw [Nat.cast_add, Nat.cast_one, ContinuousLinearMap.exp_add_smul_apply, one_smul]
      simp_rw [hstep]
      have hsum1 := Finset.sum_range_succ (fun j ↦ ‖NormedSpace.exp ((j : ℝ) • L) x‖ ^ 2) N
      have hsum2 := Finset.sum_range_succ' (fun j ↦ ‖NormedSpace.exp ((j : ℝ) • L) x‖ ^ 2) N
      simp only [Nat.cast_zero, zero_smul, NormedSpace.exp_zero,
        one_apply_eq_self] at hsum2
      linarith
    have hexp_conj :
        NormedSpace.exp (U⁻¹ * M * U) = W * NormedSpace.exp M * W⁻¹ := by
      rw [Matrix.exp_conj' U M ((Matrix.isUnit_iff_isUnit_det U).2 (isUnit_iff_ne_zero.2 hU_det)),
        hU_inv]
    let q : ℝ := Real.sqrt (1 - 1 / (2 * CN))
    have h1_sub_nonneg : 0 ≤ 1 - 1 / (2 * CN) := by
      have hle : 1 / (2 * CN) ≤ 1 := (div_le_one hCN_pos).2 (by linarith)
      linarith
    have hq_nonneg : 0 ≤ q := Real.sqrt_nonneg _
    have hq_lt_one : q < 1 := by
      have hlt : 1 - 1 / (2 * CN) < 1 := sub_lt_self 1 (div_pos one_pos hCN_pos)
      exact (Real.sqrt_lt' one_pos).2 (by simpa using hlt)
    have hop_bound :
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (U⁻¹ * M * U))‖ ≤ q := by
      refine ContinuousLinearMap.opNorm_le_bound _ hq_nonneg fun y ↦ ?_
      let x : EuclideanSpace ℝ (Fin d) := Matrix.toEuclideanCLM (𝕜 := ℝ) W⁻¹ y
      have hWx : Matrix.toEuclideanCLM (𝕜 := ℝ) W x = y :=
        Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hW_det y
      have happly :
          Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (U⁻¹ * M * U)) y =
            Matrix.toEuclideanCLM (𝕜 := ℝ) W (NormedSpace.exp L x) := by
        rw [hexp_conj, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, toEuclideanCLM_exp]
      have hN_sq : ‖NormedSpace.exp ((N : ℝ) • L) x‖ ^ 2 ≤ (1 / 2) * ‖x‖ ^ 2 := by
        have h1 : ‖NormedSpace.exp ((N : ℝ) • L) x‖ ≤ (1 / 2) * ‖x‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right hKN_half (norm_nonneg x))
        have h2 : ‖NormedSpace.exp ((N : ℝ) • L) x‖ ^ 2 ≤ ((1 / 2) * ‖x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith [sq_nonneg ‖x‖]
      have hx_lower : (1 / (2 * CN)) * ‖y‖ ^ 2 ≤ (1 / 2) * ‖x‖ ^ 2 := by
        rw [← hWx]
        have hup := hW_upper x
        exact (div_le_iff₀' (show (0 : ℝ) < 2 * CN from hCN_pos)).2
          (by linarith : 1 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W x‖ ^ 2 ≤
            2 * CN * ((1 / 2) * ‖x‖ ^ 2)) |>.trans_eq' (by ring)
      have hsq_le :
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (U⁻¹ * M * U)) y‖ ^ 2 ≤
            (1 - 1 / (2 * CN)) * ‖y‖ ^ 2 := by
        rw [happly, hshift, hWx]
        linarith
      calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (U⁻¹ * M * U)) y‖
          = Real.sqrt
              (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (U⁻¹ * M * U)) y‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt ((1 - 1 / (2 * CN)) * ‖y‖ ^ 2) := Real.sqrt_le_sqrt hsq_le
        _ = q * ‖y‖ := by rw [Real.sqrt_mul h1_sub_nonneg, Real.sqrt_sq (norm_nonneg y)]
    exact ⟨U, hU_det, (Matrix.isHurwitzStable_conj_iff hU_det).2 hM,
      hop_bound.trans_lt hq_lt_one⟩

/-- **Lyapunov-adapted block-diagonal similarity for spectrally hyperbolic matrices.** Every real
spectrally hyperbolic `n × n` matrix `A` is similar over `ℝ` via an invertible matrix `S`
(`S.det ≠ 0`) to a reindexed block-diagonal matrix `(Matrix.fromBlocks P 0 0 Q).reindex e.symm
e.symm` where `P` and `-Q` are Hurwitz stable and satisfy the strict one-step operator-norm bounds
`‖Matrix.toEuclideanCLM (NormedSpace.exp P)‖ < 1` and
`‖Matrix.toEuclideanCLM (NormedSpace.exp (-Q))‖ < 1`. -/
theorem exists_adapted_blockDiagonal_similarity {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSpectrallyHyperbolic) :
    ∃ (k : ℕ) (e : Fin n ≃ Fin k ⊕ Fin (n - k)) (S : Matrix (Fin n) (Fin n) ℝ)
      (P : Matrix (Fin k) (Fin k) ℝ) (Q : Matrix (Fin (n - k)) (Fin (n - k)) ℝ),
      k ≤ n ∧ S.det ≠ 0 ∧
      S⁻¹ * A * S = (Matrix.fromBlocks P 0 0 Q).reindex e.symm e.symm ∧
      P.IsHurwitzStable ∧ (-Q).IsHurwitzStable ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp P)‖ < 1 ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (-Q))‖ < 1 := by
  obtain ⟨k, e, B, B₁, B₂, hk, hB_det, hB_sim, hB₁, hB₂⟩ :=
    hA.exists_blockDiagonal_similarity
  obtain ⟨U₁, hU₁_det, hP_hurw, hP_norm⟩ := exists_adapted_basis_of_isHurwitzStable hB₁
  obtain ⟨U₂, hU₂_det, hQ_hurw, hQ_norm⟩ := exists_adapted_basis_of_isHurwitzStable hB₂
  let P : Matrix (Fin k) (Fin k) ℝ := U₁⁻¹ * B₁ * U₁
  let Q : Matrix (Fin (n - k)) (Fin (n - k)) ℝ := U₂⁻¹ * B₂ * U₂
  have hnegQ : -Q = U₂⁻¹ * (-B₂) * U₂ := by
    simp only [Q, Matrix.mul_neg, Matrix.neg_mul]
  let D : Matrix (Fin n) (Fin n) ℝ := (Matrix.fromBlocks U₁ 0 0 U₂).reindex e.symm e.symm
  let Dinv : Matrix (Fin n) (Fin n) ℝ := (Matrix.fromBlocks U₁⁻¹ 0 0 U₂⁻¹).reindex e.symm e.symm
  have hDinv_mul_D : Dinv * D = 1 := by
    change Matrix.submatrix (Matrix.fromBlocks U₁⁻¹ 0 0 U₂⁻¹) e e *
      Matrix.submatrix (Matrix.fromBlocks U₁ 0 0 U₂) e e = 1
    rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.nonsing_inv_mul U₁ (isUnit_iff_ne_zero.2 hU₁_det),
      Matrix.nonsing_inv_mul U₂ (isUnit_iff_ne_zero.2 hU₂_det),
      Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]
  have hD_det : D.det ≠ 0 := fun h0 ↦
    zero_ne_one (by simpa [Matrix.det_mul, h0] using congrArg Matrix.det hDinv_mul_D : (0 : ℝ) = 1)
  let S : Matrix (Fin n) (Fin n) ℝ := B * D
  have hS_det : S.det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero hB_det hD_det
  have hSinv : S⁻¹ = Dinv * B⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    calc (Dinv * B⁻¹) * (B * D) = Dinv * (B⁻¹ * B) * D := by simp only [Matrix.mul_assoc]
      _ = Dinv * 1 * D := by rw [Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.2 hB_det)]
      _ = 1 := by rw [Matrix.mul_one, hDinv_mul_D]
  have hS_sim : S⁻¹ * A * S = (Matrix.fromBlocks P 0 0 Q).reindex e.symm e.symm := by
    have hmid : Dinv * (B⁻¹ * A * B) * D = (Matrix.fromBlocks P 0 0 Q).reindex e.symm e.symm := by
      rw [hB_sim]
      change Matrix.submatrix (Matrix.fromBlocks U₁⁻¹ 0 0 U₂⁻¹) e e *
        Matrix.submatrix (Matrix.fromBlocks B₁ 0 0 B₂) e e *
        Matrix.submatrix (Matrix.fromBlocks U₁ 0 0 U₂) e e =
        Matrix.submatrix (Matrix.fromBlocks P 0 0 Q) e e
      rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
      simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        P, Q]
    calc S⁻¹ * A * S = (Dinv * B⁻¹) * A * (B * D) := by rw [hSinv]
      _ = Dinv * (B⁻¹ * A * B) * D := by simp only [Matrix.mul_assoc]
      _ = (Matrix.fromBlocks P 0 0 Q).reindex e.symm e.symm := hmid
  refine ⟨k, e, S, P, Q, hk, hS_det, hS_sim, hP_hurw, ?_, hP_norm, ?_⟩
  · rwa [hnegQ]
  · rwa [hnegQ]

/-! ### Exponential Automorphisms and Stable/Unstable Coordinate Intertwining -/

/-- The time-`1` matrix exponential `exp M` viewed as a continuous linear automorphism of
`EuclideanSpace ℝ (Fin d)` with inverse `exp (-M)`. -/
noncomputable def expMatrixCLE {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ContinuousLinearMap.expEquiv ((1 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) M)

/-- Definitional unfolding of `expMatrixCLE`. -/
theorem expMatrixCLE_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    expMatrixCLE M =
      ContinuousLinearMap.expEquiv ((1 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) M) := rfl

@[simp]
theorem coe_expMatrixCLE {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    (expMatrixCLE M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp M) := by
  rw [expMatrixCLE_def, one_smul, ContinuousLinearMap.coe_expEquiv, toEuclideanCLM_exp]

@[grind =]
theorem expMatrixCLE_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    expMatrixCLE M x = Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp M) x := by
  rw [← ContinuousLinearEquiv.coe_coe, coe_expMatrixCLE]

@[simp]
theorem symm_expMatrixCLE {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    (expMatrixCLE M).symm = expMatrixCLE (-M) :=
  ContinuousLinearEquiv.ext (funext fun x ↦ by simp [expMatrixCLE_def])

/-- Continuous linear equivalence identifying split stable/unstable coordinates
`(y, z) ∈ ℝᵏ × ℝⁿ⁻ᵏ` with ambient state vectors `x ∈ ℝⁿ` via the index equivalence `e` and
invertible change-of-basis matrix `S`. -/
noncomputable def splitBasisCLE {n k : ℕ} (e : Fin n ≃ Fin k ⊕ Fin (n - k))
    (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.det ≠ 0) :
    (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k))) ≃L[ℝ]
      EuclideanSpace ℝ (Fin n) :=
  (LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ WithLp.toLp 2 (Sum.elim p.1.ofLp p.2.ofLp ∘ e)
      invFun := fun x ↦
        (WithLp.toLp 2 (fun i ↦ x.ofLp (e.symm (Sum.inl i))),
         WithLp.toLp 2 (fun j ↦ x.ofLp (e.symm (Sum.inr j))))
      map_add' := fun p q ↦ PiLp.ext fun i ↦ by
        rcases h : e i with a | b <;> simp [h]
      map_smul' := fun c p ↦ PiLp.ext fun i ↦ by
        rcases h : e i with a | b <;> simp [h]
      left_inv := fun p ↦ Prod.ext (PiLp.ext fun i ↦ by simp) (PiLp.ext fun j ↦ by simp)
      right_inv := fun x ↦ PiLp.ext fun i ↦ by
        rcases h : e i with a | b <;>
        · simp only [Function.comp_apply, h, Sum.elim_inl, Sum.elim_inr]
          rw [← h, e.symm_apply_apply] }).trans (S.toEuclideanCLE hS)

/-- Definitional unfolding of `splitBasisCLE`. -/
theorem splitBasisCLE_def {n k : ℕ} (e : Fin n ≃ Fin k ⊕ Fin (n - k))
    (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.det ≠ 0) :
    splitBasisCLE e S hS =
      (LinearEquiv.toContinuousLinearEquiv
        { toFun := fun p ↦ WithLp.toLp 2 (Sum.elim p.1.ofLp p.2.ofLp ∘ e)
          invFun := fun x ↦
            (WithLp.toLp 2 (fun i ↦ x.ofLp (e.symm (Sum.inl i))),
             WithLp.toLp 2 (fun j ↦ x.ofLp (e.symm (Sum.inr j))))
          map_add' := fun p q ↦ PiLp.ext fun i ↦ by
            rcases h : e i with a | b <;> simp [h]
          map_smul' := fun c p ↦ PiLp.ext fun i ↦ by
            rcases h : e i with a | b <;> simp [h]
          left_inv := fun p ↦ Prod.ext (PiLp.ext fun i ↦ by simp) (PiLp.ext fun j ↦ by simp)
          right_inv := fun x ↦ PiLp.ext fun i ↦ by
            rcases h : e i with a | b <;>
            · simp only [Function.comp_apply, h, Sum.elim_inl, Sum.elim_inr]
              rw [← h, e.symm_apply_apply] }).trans (S.toEuclideanCLE hS) := rfl

@[simp, grind =]
theorem splitBasisCLE_apply {n k : ℕ} (e : Fin n ≃ Fin k ⊕ Fin (n - k))
    (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.det ≠ 0)
    (p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k))) :
    splitBasisCLE e S hS p =
      Matrix.toEuclideanCLM (𝕜 := ℝ) S (WithLp.toLp 2 (Sum.elim p.1.ofLp p.2.ofLp ∘ e)) := by
  rw [splitBasisCLE_def, ContinuousLinearEquiv.trans_apply, Matrix.toEuclideanCLE_apply,
    Matrix.toEuclideanCLM_apply]
  rfl

@[simp, grind =]
theorem splitBasisCLE_symm_apply {n k : ℕ} (e : Fin n ≃ Fin k ⊕ Fin (n - k))
    (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.det ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    (splitBasisCLE e S hS).symm x =
      (WithLp.toLp 2 (fun i ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹ x).ofLp (e.symm (Sum.inl i))),
       WithLp.toLp 2
         (fun j ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹ x).ofLp (e.symm (Sum.inr j)))) := by
  rw [splitBasisCLE_def, ContinuousLinearEquiv.symm_trans_apply, Matrix.toEuclideanCLE_symm_apply,
    ← Matrix.toEuclideanCLM_apply]
  rfl

/-- Generator intertwining: when `S⁻¹ * A * S = (Matrix.fromBlocks P 0 0 Q).reindex e.symm e.symm`,
`splitBasisCLE e S hS` intertwines the decoupled action `(P y, Q z)` with `A`. -/
theorem toEuclideanCLM_apply_splitBasisCLE {n k : ℕ} {e : Fin n ≃ Fin k ⊕ Fin (n - k)}
    {A S : Matrix (Fin n) (Fin n) ℝ} {P : Matrix (Fin k) (Fin k) ℝ}
    {Q : Matrix (Fin (n - k)) (Fin (n - k)) ℝ} (hS : S.det ≠ 0)
    (hsim : S⁻¹ * A * S = (Matrix.fromBlocks P 0 0 Q).reindex e.symm e.symm)
    (y : EuclideanSpace ℝ (Fin k)) (z : EuclideanSpace ℝ (Fin (n - k))) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) A (splitBasisCLE e S hS (y, z)) =
      splitBasisCLE e S hS
        (Matrix.toEuclideanCLM (𝕜 := ℝ) P y, Matrix.toEuclideanCLM (𝕜 := ℝ) Q z) := by
  let B : Matrix (Fin k ⊕ Fin (n - k)) (Fin k ⊕ Fin (n - k)) ℝ := Matrix.fromBlocks P 0 0 Q
  have hAS : A * S = S * B.reindex e.symm e.symm := by
    change A * S = S * (Matrix.fromBlocks P 0 0 Q).reindex e.symm e.symm
    rw [← hsim, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.2 hS), Matrix.one_mul]
  let w : Fin n → ℝ := Sum.elim y.ofLp z.ofLp ∘ e
  have hblock_vec :
      (B.reindex e.symm e.symm) *ᵥ w = Sum.elim (P *ᵥ y.ofLp) (Q *ᵥ z.ofLp) ∘ e := by
    ext i
    change (∑ j : Fin n, B (e i) (e j) * Sum.elim y.ofLp z.ofLp (e j)) =
      Sum.elim (P *ᵥ y.ofLp) (Q *ᵥ z.ofLp) (e i)
    rw [e.sum_comp (fun s ↦ B (e i) s * Sum.elim y.ofLp z.ofLp s)]
    change (Matrix.fromBlocks P 0 0 Q *ᵥ Sum.elim y.ofLp z.ofLp) (e i) = _
    rw [Matrix.fromBlocks_mulVec]
    simp
  rw [splitBasisCLE_apply, splitBasisCLE_apply, ← mul_apply_eq_comp, ← map_mul, hAS]
  apply PiLp.ext
  intro i
  change ((S * B.reindex e.symm e.symm) *ᵥ w) i =
    (S *ᵥ (Sum.elim (P *ᵥ y.ofLp) (Q *ᵥ z.ofLp) ∘ e)) i
  rw [← Matrix.mulVec_mulVec, hblock_vec]

/-- Exponential flow intertwining: `splitBasisCLE e S hS` intertwines the decoupled block flows
`(exp (t • P) y, exp (t • Q) z)` on `ℝᵏ × ℝⁿ⁻ᵏ` with `exp (t • A)` on `ℝⁿ` for all `t : ℝ`. -/
theorem toEuclideanCLM_exp_smul_apply_splitBasisCLE {n k : ℕ} {e : Fin n ≃ Fin k ⊕ Fin (n - k)}
    {A S : Matrix (Fin n) (Fin n) ℝ} {P : Matrix (Fin k) (Fin k) ℝ}
    {Q : Matrix (Fin (n - k)) (Fin (n - k)) ℝ} (hS : S.det ≠ 0)
    (hsim : S⁻¹ * A * S = (Matrix.fromBlocks P 0 0 Q).reindex e.symm e.symm)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin k)) (z : EuclideanSpace ℝ (Fin (n - k))) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (t • A)) (splitBasisCLE e S hS (y, z)) =
      splitBasisCLE e S hS
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (t • P)) y,
         Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (t • Q)) z) := by
  let γ : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun s ↦ splitBasisCLE e S hS (linearMatrixFlow P s y, linearMatrixFlow Q s z)
  have hsol : ODE.IsLinearSol (Matrix.toEuclideanCLM (𝕜 := ℝ) A) 0 γ := by
    rw [ODE.isLinearSol_iff]
    intro s
    have hP := isODEFlow_iff.1 (isODEFlow_linearMatrixFlow P) y s
    have hQ := isODEFlow_iff.1 (isODEFlow_linearMatrixFlow Q) z s
    have hprod := hP.prodMk hQ
    have hcomp :=
      (splitBasisCLE e S hS).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hprod
    refine hcomp.congr_deriv ?_
    simp only [ContinuousLinearEquiv.coe_coe, Pi.zero_apply, add_zero, γ]
    exact (toEuclideanCLM_apply_splitBasisCLE hS hsim
      (linearMatrixFlow P s y) (linearMatrixFlow Q s z)).symm
  have heq := ODE.eq_exp_smul_of_isLinearSol_zero hsol t 0
  have hγ0 : γ 0 = splitBasisCLE e S hS (y, z) := by
    dsimp only [γ]
    rw [Flow.map_zero_apply, Flow.map_zero_apply]
  rw [sub_zero, hγ0] at heq
  simpa only [γ, linearMatrixFlow_apply_eq_toEuclideanCLM, toEuclideanCLM_exp_smul] using heq.symm

/-- `linearMatrixFlow` intertwining across `splitBasisCLE`. -/
theorem linearMatrixFlow_apply_splitBasisCLE {n k : ℕ} {e : Fin n ≃ Fin k ⊕ Fin (n - k)}
    {A S : Matrix (Fin n) (Fin n) ℝ} {P : Matrix (Fin k) (Fin k) ℝ}
    {Q : Matrix (Fin (n - k)) (Fin (n - k)) ℝ} (hS : S.det ≠ 0)
    (hsim : S⁻¹ * A * S = (Matrix.fromBlocks P 0 0 Q).reindex e.symm e.symm)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin k)) (z : EuclideanSpace ℝ (Fin (n - k))) :
    linearMatrixFlow A t (splitBasisCLE e S hS (y, z)) =
      splitBasisCLE e S hS (linearMatrixFlow P t y, linearMatrixFlow Q t z) := by
  simp only [linearMatrixFlow_apply_eq_toEuclideanCLM]
  exact toEuclideanCLM_exp_smul_apply_splitBasisCLE hS hsim t y z

/-- Time-`1` exponential automorphism `expMatrixCLE` intertwining across `splitBasisCLE`. -/
theorem expMatrixCLE_apply_splitBasisCLE {n k : ℕ} {e : Fin n ≃ Fin k ⊕ Fin (n - k)}
    {A S : Matrix (Fin n) (Fin n) ℝ} {P : Matrix (Fin k) (Fin k) ℝ}
    {Q : Matrix (Fin (n - k)) (Fin (n - k)) ℝ} (hS : S.det ≠ 0)
    (hsim : S⁻¹ * A * S = (Matrix.fromBlocks P 0 0 Q).reindex e.symm e.symm)
    (y : EuclideanSpace ℝ (Fin k)) (z : EuclideanSpace ℝ (Fin (n - k))) :
    expMatrixCLE A (splitBasisCLE e S hS (y, z)) =
      splitBasisCLE e S hS (expMatrixCLE P y, expMatrixCLE Q z) := by
  simpa only [expMatrixCLE_apply, one_smul] using
    toEuclideanCLM_exp_smul_apply_splitBasisCLE hS hsim 1 y z

end AdaptedBlockDiagonal

end Papers.arxiv_2512_01050

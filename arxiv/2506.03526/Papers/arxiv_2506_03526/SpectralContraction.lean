module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dakang Cen, Wenlong Zhang, Junbin Zhong, "A randomized progressive iterative regularization method
for data fitting problems", arXiv:2506.03526 (2025), https://arxiv.org/abs/2506.03526. Original
paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2506_03526.Foundations

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Gram Positivity and Spectral Contraction Limits

This module establishes the positive-definiteness and spectral-contraction matrix limits needed
for the convergence theorems and Tikhonov well-posedness results of Cen, Zhang, and Zhong,
*A randomized progressive iterative regularization method for data fitting problems*
(`arXiv:2506.03526`):

1. **Gram positive definiteness**: `posDef_transpose_mul_self_of_injective`,
   `posDef_transpose_mul_self_add_smul_gram`, and `posDef_one_add_smul_gram`.
2. **Matrix and Kronecker spectral contraction limits**:
   `tendsto_one_sub_inv_frobSq_smul_gram_pow` and
   `tendsto_one_sub_inv_frobSq_smul_kronecker_pow`.

## Main declarations

- `Papers.arxiv_2506_03526.posDef_transpose_mul_self_of_injective`
- `Papers.arxiv_2506_03526.posDef_transpose_mul_self_add_smul_gram`
- `Papers.arxiv_2506_03526.posDef_one_add_smul_gram`
- `Papers.arxiv_2506_03526.tendsto_one_sub_inv_frobSq_smul_gram_pow`
- `Papers.arxiv_2506_03526.tendsto_one_sub_inv_frobSq_smul_kronecker_pow`

## Source correspondence

- `2025_data_fitting_01.tex`, Section 4 (lines 335–342, 418–425), Section 5 (lines 437, 441),
  and Section 6.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_03526

open Filter
open scoped Kronecker Matrix Matrix.Norms.Frobenius Topology

private lemma eigenvalues_pos_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℝ} (hG : G.PosDef) (i : n) : 0 < hG.isHermitian.eigenvalues i := by
  have hex := hG.isHermitian.eigenvalues_eq i
  have hnorm : ‖(hG.isHermitian.eigenvectorBasis i : EuclideanSpace ℝ n)‖ = 1 :=
    hG.isHermitian.eigenvectorBasis.orthonormal.1 i
  have hne : (hG.isHermitian.eigenvectorBasis i : EuclideanSpace ℝ n) ≠ 0 := by
    intro h0; simp [h0] at hnorm
  have hv_ne : (hG.isHermitian.eigenvectorBasis i).ofLp ≠ 0 := fun h0 ↦
    hne (WithLp.equiv 2 (n → ℝ) |>.injective (by simpa using h0))
  have hpos := hG.dotProduct_mulVec_pos hv_ne
  rw [star_trivial] at hex
  have hid : RCLike.re ((hG.isHermitian.eigenvectorBasis i).ofLp ⬝ᵥ
      G *ᵥ (hG.isHermitian.eigenvectorBasis i).ofLp) =
      (hG.isHermitian.eigenvectorBasis i).ofLp ⬝ᵥ
        G *ᵥ (hG.isHermitian.eigenvectorBasis i).ofLp := rfl
  rw [hid] at hex
  rw [hex]
  simpa [star_trivial] using hpos

private lemma sum_eigenvalues_eq_trace {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℝ} (hG : G.IsHermitian) :
    ∑ i : n, hG.eigenvalues i = G.trace := by
  have hsp : G = (hG.eigenvectorUnitary : Matrix n n ℝ) * Matrix.diagonal hG.eigenvalues *
      star (hG.eigenvectorUnitary : Matrix n n ℝ) := by
    have hst := hG.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hst
    simpa [Function.comp_def, RCLike.ofReal_real_eq_id] using hst
  conv_rhs => rw [hsp]
  rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal]

private lemma eigenvalues_le_trace_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℝ} (hG : G.PosSemidef) (i : n) : hG.isHermitian.eigenvalues i ≤ G.trace := by
  rw [← sum_eigenvalues_eq_trace hG.isHermitian]
  exact Finset.single_le_sum (fun j _ ↦ hG.eigenvalues_nonneg j) (Finset.mem_univ i)

/-- If `M : Matrix m n ℝ` has full column rank (`Function.Injective M.mulVec`), then its Gram
matrix `Mᵀ * M` is positive definite (`PosDef`). -/
theorem posDef_transpose_mul_self_of_injective {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (hM : Function.Injective M.mulVec) : (Mᵀ * M).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  · have hMx : M *ᵥ x ≠ 0 := fun h0 ↦ hx (hM (by simpa using h0))
    have hsum : star x ⬝ᵥ ((Mᵀ * M) *ᵥ x) = ∑ i : m, (M *ᵥ x) i ^ 2 := by
      rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp only [dotProduct, sq]
    rw [hsum]
    have hex : ∃ i, (M *ᵥ x) i ≠ 0 := by
      by_contra h
      push Not at h
      exact hMx (funext h)
    obtain ⟨i, hi⟩ := hex
    exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

/-- For `0 < lam` and injective `Γ`, the damped normal matrix `Aᵀ * A + lam • (Γᵀ * Γ)`
is positive definite. -/
theorem posDef_transpose_mul_self_add_smul_gram {m k n : Type*} [Fintype m] [Fintype k]
    [Fintype n] (A : Matrix m n ℝ) {lam : ℝ} (hlam : 0 < lam)
    {Γ : Matrix k n ℝ} (hΓ : Function.Injective Γ.mulVec) :
    (Aᵀ * A + lam • (Γᵀ * Γ)).PosDef := by
  have hG : (Γᵀ * Γ).PosDef := posDef_transpose_mul_self_of_injective Γ hΓ
  have hA : (Aᵀ * A).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A
  exact Matrix.PosDef.posSemidef_add hA (hG.smul hlam)

/-- For `0 ≤ lam` and any matrix `L : Matrix k m ℝ`, `1 + lam • (Lᵀ * L)` is positive definite.
-/
theorem posDef_one_add_smul_gram {k m : Type*} [Fintype k] [Finite m] [DecidableEq m]
    (L : Matrix k m ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    (1 + lam • (Lᵀ * L)).PosDef := by
  have hL : (Lᵀ * L).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self L
  have h1 : (1 : Matrix m m ℝ).PosDef := Matrix.PosDef.one
  exact h1.add_posSemidef (hL.smul hlam)

private lemma tendsto_matrix_mul_const_zero {l m n : Type*} [Fintype m]
    (W : Matrix l m ℝ) (Wt : Matrix m n ℝ) {F : ℕ → Matrix m m ℝ}
    (hF : Tendsto F atTop (nhds 0)) :
    Tendsto (fun k : ℕ ↦ W * F k * Wt) atTop (nhds 0) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hF_ij : ∀ a b, Tendsto (fun k ↦ F k a b) atTop (nhds 0) :=
    fun a b ↦ (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hF) a)) b
  have hsum : (fun k : ℕ ↦ (W * F k * Wt) i j) =
      fun k ↦ ∑ b : m, ∑ a : m, W i a * F k a b * Wt b j := by
    ext k
    simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
  change Tendsto (fun k : ℕ ↦ (W * F k * Wt) i j) atTop (nhds 0)
  rw [hsum]
  have hsum_zero : ∀ (s : Finset m) (g : m → ℕ → ℝ),
      (∀ x ∈ s, Tendsto (g x) atTop (nhds 0)) →
      Tendsto (fun k ↦ ∑ x ∈ s, g x k) atTop (nhds 0) := by
    intro s g hg
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hxs ih =>
      simp_rw [Finset.sum_insert hxs]
      simpa using (hg x (Finset.mem_insert_self x s)).add
        (ih fun y hy ↦ hg y (Finset.mem_insert_of_mem hy))
  refine hsum_zero Finset.univ (fun b k ↦ ∑ a : m, W i a * F k a b * Wt b j) fun b _ ↦ ?_
  refine hsum_zero Finset.univ (fun a k ↦ W i a * F k a b * Wt b j) fun a _ ↦ ?_
  simpa using (tendsto_const_nhds.mul (hF_ij a b)).mul tendsto_const_nhds

private lemma diagonal_sub_smul_diagonal {n : Type*} [DecidableEq n] (c : ℝ) (f : n → ℝ) :
    (1 : Matrix n n ℝ) - c • Matrix.diagonal f = Matrix.diagonal (fun i ↦ 1 - c * f i) := by
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [hij]

/-- Spectral contraction limit for full-column-rank matrices: if `M : Matrix m n ℝ` has
injective `M.mulVec` and `Nonempty n`, then `(1 - (‖M‖ ^ 2)⁻¹ • (Mᵀ * M)) ^ k → 0` as `k → ∞`.
-/
theorem tendsto_one_sub_inv_frobSq_smul_gram_pow {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Nonempty n] (M : Matrix m n ℝ) (hM : Function.Injective M.mulVec) :
    Tendsto (fun k : ℕ ↦ (1 - (‖M‖ ^ 2)⁻¹ • (Mᵀ * M)) ^ k) atTop (nhds 0) := by
  have hPD : (Mᵀ * M).PosDef := posDef_transpose_mul_self_of_injective M hM
  have hG : (Mᵀ * M).IsHermitian := hPD.isHermitian
  have hMne : M ≠ 0 := by
    intro h0
    have hinj : (0 : n → ℝ) = fun _ ↦ 1 := hM (by simp [h0])
    exact one_ne_zero (congr_fun hinj (Classical.arbitrary n)).symm
  have hnorm_pos : 0 < ‖M‖ ^ 2 := (frobenius_norm_sq_pos_iff M).mpr hMne
  have htr : (Mᵀ * M).trace = ‖M‖ ^ 2 := (frobenius_norm_sq_eq_trace_transpose_mul M).symm
  let U : Matrix.unitaryGroup n ℝ := hG.eigenvectorUnitary
  let d : n → ℝ := fun i ↦ 1 - (‖M‖ ^ 2)⁻¹ * hG.eigenvalues i
  have hconj : 1 - (‖M‖ ^ 2)⁻¹ • (Mᵀ * M) =
      (U : Matrix n n ℝ) * Matrix.diagonal d * star (U : Matrix n n ℝ) := by
    have hspec : Mᵀ * M = (U : Matrix n n ℝ) * Matrix.diagonal hG.eigenvalues *
        star (U : Matrix n n ℝ) := by
      have hst := hG.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hst
      simpa [Function.comp_def, RCLike.ofReal_real_eq_id, U] using hst
    have hUU : (U : Matrix n n ℝ) * star (U : Matrix n n ℝ) = 1 := Unitary.coe_mul_star_self U
    have hscale : (‖M‖ ^ 2)⁻¹ • (Mᵀ * M) =
        (U : Matrix n n ℝ) * ((‖M‖ ^ 2)⁻¹ • Matrix.diagonal hG.eigenvalues) *
          star (U : Matrix n n ℝ) := by
      calc (‖M‖ ^ 2)⁻¹ • (Mᵀ * M)
          = (‖M‖ ^ 2)⁻¹ • ((U : Matrix n n ℝ) * Matrix.diagonal hG.eigenvalues *
              star (U : Matrix n n ℝ)) := congrArg ((‖M‖ ^ 2)⁻¹ • ·) hspec
        _ = (U : Matrix n n ℝ) * ((‖M‖ ^ 2)⁻¹ • Matrix.diagonal hG.eigenvalues) *
              star (U : Matrix n n ℝ) := by
              rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    calc 1 - (‖M‖ ^ 2)⁻¹ • (Mᵀ * M)
        = (U : Matrix n n ℝ) * (1 : Matrix n n ℝ) * star (U : Matrix n n ℝ) -
            (U : Matrix n n ℝ) * ((‖M‖ ^ 2)⁻¹ • Matrix.diagonal hG.eigenvalues) *
              star (U : Matrix n n ℝ) := by rw [Matrix.mul_one, hUU, hscale]
      _ = (U : Matrix n n ℝ) * ((1 : Matrix n n ℝ) - (‖M‖ ^ 2)⁻¹ • Matrix.diagonal hG.eigenvalues) *
            star (U : Matrix n n ℝ) := by rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      _ = (U : Matrix n n ℝ) * Matrix.diagonal d * star (U : Matrix n n ℝ) := by
            rw [diagonal_sub_smul_diagonal]
  have hpow : ∀ k : ℕ, (1 - (‖M‖ ^ 2)⁻¹ • (Mᵀ * M)) ^ k =
      (U : Matrix n n ℝ) * Matrix.diagonal (fun i ↦ d i ^ k) * star (U : Matrix n n ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, hconj]
      have hUU : star (U : Matrix n n ℝ) * (U : Matrix n n ℝ) = 1 := Unitary.coe_star_mul_self U
      calc ((U : Matrix n n ℝ) * Matrix.diagonal (fun i ↦ d i ^ k) * star (U : Matrix n n ℝ)) *
            ((U : Matrix n n ℝ) * Matrix.diagonal d * star (U : Matrix n n ℝ))
          = (U : Matrix n n ℝ) * Matrix.diagonal (fun i ↦ d i ^ k) *
              (star (U : Matrix n n ℝ) * (U : Matrix n n ℝ)) *
              Matrix.diagonal d * star (U : Matrix n n ℝ) := by simp only [Matrix.mul_assoc]
        _ = (U : Matrix n n ℝ) * (Matrix.diagonal (fun i ↦ d i ^ k) * Matrix.diagonal d) *
              star (U : Matrix n n ℝ) := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (U : Matrix n n ℝ) * Matrix.diagonal (fun i ↦ d i ^ (k + 1)) *
              star (U : Matrix n n ℝ) := by
            rw [Matrix.diagonal_mul_diagonal]
            simp only [pow_succ]
  simp_rw [hpow]
  have hdiag : Tendsto (fun k : ℕ ↦ Matrix.diagonal (fun i : n ↦ d i ^ k)) atTop (nhds 0) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    rcases eq_or_ne i j with rfl | hij
    · have h0 : 0 ≤ d i := by
        dsimp only [d]
        have hle : hG.eigenvalues i ≤ ‖M‖ ^ 2 := by
          rw [← htr]
          exact eigenvalues_le_trace_of_posSemidef hPD.posSemidef i
        have hinv : (‖M‖ ^ 2)⁻¹ * hG.eigenvalues i ≤ 1 := by
          rw [← div_eq_inv_mul]
          exact (div_le_one hnorm_pos).mpr hle
        linarith
      have h1 : d i < 1 := by
        dsimp only [d]
        have hpos_eig : 0 < hG.eigenvalues i := eigenvalues_pos_of_posDef hPD i
        have hprod : 0 < (‖M‖ ^ 2)⁻¹ * hG.eigenvalues i :=
          mul_pos (inv_pos.mpr hnorm_pos) hpos_eig
        linarith
      simpa using tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1
    · simp [hij]
  exact tendsto_matrix_mul_const_zero (U : Matrix n n ℝ) (star (U : Matrix n n ℝ)) hdiag

/-- Spectral contraction limit for Kronecker tensor products: if both
`A : Matrix m₁ n₁ ℝ` and `B : Matrix m₂ n₂ ℝ` have full column rank with `Nonempty n₁`,
`Nonempty n₂`, then
`(1 - (‖B‖ ^ 2 * ‖A‖ ^ 2)⁻¹ • ((Bᵀ * B) ⊗ₖ (Aᵀ * A))) ^ k → 0` as `k → ∞`. -/
theorem tendsto_one_sub_inv_frobSq_smul_kronecker_pow {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    [Nonempty n₁] [Nonempty n₂] (A : Matrix m₁ n₁ ℝ) (B : Matrix m₂ n₂ ℝ)
    (hA : Function.Injective A.mulVec) (hB : Function.Injective B.mulVec) :
    Tendsto (fun k : ℕ ↦ (1 - (‖B‖ ^ 2 * ‖A‖ ^ 2)⁻¹ • ((Bᵀ * B) ⊗ₖ (Aᵀ * A))) ^ k)
      atTop (nhds 0) := by
  have hPDA : (Aᵀ * A).PosDef := posDef_transpose_mul_self_of_injective A hA
  have hPDB : (Bᵀ * B).PosDef := posDef_transpose_mul_self_of_injective B hB
  have hGA : (Aᵀ * A).IsHermitian := hPDA.isHermitian
  have hGB : (Bᵀ * B).IsHermitian := hPDB.isHermitian
  have hAne : A ≠ 0 := by
    intro h0
    have hinj : (0 : n₁ → ℝ) = fun _ ↦ 1 := hA (by simp [h0])
    exact one_ne_zero (congr_fun hinj (Classical.arbitrary n₁)).symm
  have hBne : B ≠ 0 := by
    intro h0
    have hinj : (0 : n₂ → ℝ) = fun _ ↦ 1 := hB (by simp [h0])
    exact one_ne_zero (congr_fun hinj (Classical.arbitrary n₂)).symm
  have hAnorm : 0 < ‖A‖ ^ 2 := (frobenius_norm_sq_pos_iff A).mpr hAne
  have hBnorm : 0 < ‖B‖ ^ 2 := (frobenius_norm_sq_pos_iff B).mpr hBne
  have hABnorm : 0 < ‖B‖ ^ 2 * ‖A‖ ^ 2 := mul_pos hBnorm hAnorm
  have htrA : (Aᵀ * A).trace = ‖A‖ ^ 2 := (frobenius_norm_sq_eq_trace_transpose_mul A).symm
  have htrB : (Bᵀ * B).trace = ‖B‖ ^ 2 := (frobenius_norm_sq_eq_trace_transpose_mul B).symm
  let UA : Matrix n₁ n₁ ℝ := (hGA.eigenvectorUnitary : Matrix n₁ n₁ ℝ)
  let UB : Matrix n₂ n₂ ℝ := (hGB.eigenvectorUnitary : Matrix n₂ n₂ ℝ)
  let W : Matrix (n₂ × n₁) (n₂ × n₁) ℝ := UB ⊗ₖ UA
  let Wt : Matrix (n₂ × n₁) (n₂ × n₁) ℝ := star UB ⊗ₖ star UA
  have hUA_mul : UA * star UA = 1 := Unitary.coe_mul_star_self hGA.eigenvectorUnitary
  have hUB_mul : UB * star UB = 1 := Unitary.coe_mul_star_self hGB.eigenvectorUnitary
  have hUA_mul' : star UA * UA = 1 := Unitary.coe_star_mul_self hGA.eigenvectorUnitary
  have hUB_mul' : star UB * UB = 1 := Unitary.coe_star_mul_self hGB.eigenvectorUnitary
  have hWWt : W * Wt = 1 := by
    dsimp only [W, Wt]
    rw [← Matrix.mul_kronecker_mul, hUB_mul, hUA_mul, Matrix.one_kronecker_one]
  have hWtW : Wt * W = 1 := by
    dsimp only [W, Wt]
    rw [← Matrix.mul_kronecker_mul, hUB_mul', hUA_mul', Matrix.one_kronecker_one]
  let lam : n₂ × n₁ → ℝ := fun ji ↦ hGB.eigenvalues ji.1 * hGA.eigenvalues ji.2
  let d : n₂ × n₁ → ℝ := fun ji ↦ 1 - (‖B‖ ^ 2 * ‖A‖ ^ 2)⁻¹ * lam ji
  have hspecA : Aᵀ * A = UA * Matrix.diagonal hGA.eigenvalues * star UA := by
    have hst := hGA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hst
    simpa [Function.comp_def, RCLike.ofReal_real_eq_id, UA] using hst
  have hspecB : Bᵀ * B = UB * Matrix.diagonal hGB.eigenvalues * star UB := by
    have hst := hGB.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hst
    simpa [Function.comp_def, RCLike.ofReal_real_eq_id, UB] using hst
  have hdiagK : Matrix.diagonal hGB.eigenvalues ⊗ₖ Matrix.diagonal hGA.eigenvalues =
      Matrix.diagonal lam := by
    ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
    simp only [Matrix.kronecker_apply, Matrix.diagonal_apply, Prod.ext_iff, lam]
    split_ifs <;> simp_all
  have hspecK : (Bᵀ * B) ⊗ₖ (Aᵀ * A) = W * Matrix.diagonal lam * Wt := by
    have hprod : (Bᵀ * B) ⊗ₖ (Aᵀ * A) =
        (UB * Matrix.diagonal hGB.eigenvalues * star UB) ⊗ₖ
          (UA * Matrix.diagonal hGA.eigenvalues * star UA) :=
      congrArg₂ (· ⊗ₖ ·) hspecB hspecA
    rw [hprod]
    simp only [Matrix.mul_kronecker_mul]
    rw [hdiagK]
  have hconj : 1 - (‖B‖ ^ 2 * ‖A‖ ^ 2)⁻¹ • ((Bᵀ * B) ⊗ₖ (Aᵀ * A)) =
      W * Matrix.diagonal d * Wt := by
    have hscale : (‖B‖ ^ 2 * ‖A‖ ^ 2)⁻¹ • ((Bᵀ * B) ⊗ₖ (Aᵀ * A)) =
        W * ((‖B‖ ^ 2 * ‖A‖ ^ 2)⁻¹ • Matrix.diagonal lam) * Wt := by
      calc (‖B‖ ^ 2 * ‖A‖ ^ 2)⁻¹ • ((Bᵀ * B) ⊗ₖ (Aᵀ * A))
          = (‖B‖ ^ 2 * ‖A‖ ^ 2)⁻¹ • (W * Matrix.diagonal lam * Wt) :=
              congrArg ((‖B‖ ^ 2 * ‖A‖ ^ 2)⁻¹ • ·) hspecK
        _ = W * ((‖B‖ ^ 2 * ‖A‖ ^ 2)⁻¹ • Matrix.diagonal lam) * Wt := by
              rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    calc 1 - (‖B‖ ^ 2 * ‖A‖ ^ 2)⁻¹ • ((Bᵀ * B) ⊗ₖ (Aᵀ * A))
        = W * (1 : Matrix (n₂ × n₁) (n₂ × n₁) ℝ) * Wt -
            W * ((‖B‖ ^ 2 * ‖A‖ ^ 2)⁻¹ • Matrix.diagonal lam) * Wt := by
            rw [Matrix.mul_one, hWWt, hscale]
      _ = W * ((1 : Matrix (n₂ × n₁) (n₂ × n₁) ℝ) -
            (‖B‖ ^ 2 * ‖A‖ ^ 2)⁻¹ • Matrix.diagonal lam) * Wt := by
            rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      _ = W * Matrix.diagonal d * Wt := by
            rw [diagonal_sub_smul_diagonal]
  have hpow : ∀ k : ℕ, (1 - (‖B‖ ^ 2 * ‖A‖ ^ 2)⁻¹ • ((Bᵀ * B) ⊗ₖ (Aᵀ * A))) ^ k =
      W * Matrix.diagonal (fun ji ↦ d ji ^ k) * Wt := by
    intro k
    induction k with
    | zero => simp [hWWt]
    | succ k ih =>
      rw [pow_succ, ih, hconj]
      calc (W * Matrix.diagonal (fun ji ↦ d ji ^ k) * Wt) * (W * Matrix.diagonal d * Wt)
          = W * Matrix.diagonal (fun ji ↦ d ji ^ k) * (Wt * W) * Matrix.diagonal d * Wt := by
              simp only [Matrix.mul_assoc]
        _ = W * (Matrix.diagonal (fun ji ↦ d ji ^ k) * Matrix.diagonal d) * Wt := by
              rw [hWtW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = W * Matrix.diagonal (fun ji ↦ d ji ^ (k + 1)) * Wt := by
              rw [Matrix.diagonal_mul_diagonal]
              simp only [pow_succ]
  simp_rw [hpow]
  have hdiag : Tendsto (fun k : ℕ ↦ Matrix.diagonal (fun ji : n₂ × n₁ ↦ d ji ^ k))
      atTop (nhds 0) := by
    refine tendsto_pi_nhds.mpr fun ji₁ ↦ tendsto_pi_nhds.mpr fun ji₂ ↦ ?_
    rcases eq_or_ne ji₁ ji₂ with rfl | hij
    · have hlam_pos : 0 < lam ji₁ :=
        mul_pos (eigenvalues_pos_of_posDef hPDB ji₁.1) (eigenvalues_pos_of_posDef hPDA ji₁.2)
      have hlam_le : lam ji₁ ≤ ‖B‖ ^ 2 * ‖A‖ ^ 2 := by
        have h1 : hGB.eigenvalues ji₁.1 ≤ ‖B‖ ^ 2 := by
          rw [← htrB]; exact eigenvalues_le_trace_of_posSemidef hPDB.posSemidef ji₁.1
        have h2 : hGA.eigenvalues ji₁.2 ≤ ‖A‖ ^ 2 := by
          rw [← htrA]; exact eigenvalues_le_trace_of_posSemidef hPDA.posSemidef ji₁.2
        exact mul_le_mul h1 h2 (hPDA.posSemidef.eigenvalues_nonneg _) hBnorm.le
      have h0 : 0 ≤ d ji₁ := by
        dsimp only [d]
        have hinv : (‖B‖ ^ 2 * ‖A‖ ^ 2)⁻¹ * lam ji₁ ≤ 1 := by
          rw [← div_eq_inv_mul]
          exact (div_le_one hABnorm).mpr hlam_le
        linarith
      have h1 : d ji₁ < 1 := by
        dsimp only [d]
        have hprod : 0 < (‖B‖ ^ 2 * ‖A‖ ^ 2)⁻¹ * lam ji₁ :=
          mul_pos (inv_pos.mpr hABnorm) hlam_pos
        linarith
      simpa using tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1
    · simp [hij]
  exact tendsto_matrix_mul_const_zero W Wt hdiag

end Papers.arxiv_2506_03526

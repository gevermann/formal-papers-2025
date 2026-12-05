module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Berkowitz Determinant, Truncated Polynomial Toeplitz Algebra, Binomial Square Root, and Primes

Pure algebraic and number-theoretic foundations supporting `UniformTC1` evaluation of univariate
polynomial determinants and Pfaffian coefficients modulo small primes:

1. **Berkowitz Toeplitz Determinant Identity**: over any commutative ring `R`, the characteristic
   polynomial coefficients (and in particular `(-1)^n * A.det`) equal the first column of a product
   of `n` lower-triangular Toeplitz matrices whose entries are `-(R_k * M_k^t * C_k) 0 0`.
2. **Truncated Polynomial Toeplitz Embedding**: `R[X] →+* Matrix (Fin (D + 1)) (Fin (D + 1)) R`
   lifts matrix products and powers over `R[X] / (X^(D+1))` to plain `R`-matrix products.
3. **Truncated Binomial Square Root over `ZMod p` (`2 * D < p`)**: computes the square root of
   `1 + Q(y)` modulo `y^(D+1)` via powers of `polyToeplitz D Q`, yielding an exact zero-test for
   individual coefficients of `f(y)` from `f(y)^2`.
4. **Chebyshev Small-Prime Nonzero Witness**: for `0 < v < 2^m` and any `D`, there is a prime
   `2 * D < p ≤ (25 + 2 * m + 8 * D)^4` not dividing `v`.
-/

public section

namespace Papers.arxiv_2512_09374

open Polynomial Matrix

/-! ### 1. Berkowitz Toeplitz Determinant Identity -/

section Berkowitz

variable {R : Type*} [CommRing R]

/-- Trailing principal `n × n` submatrix of an `(n + 1) × (n + 1)` matrix. -/
@[expose] def tailSubmatrix {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    Matrix (Fin n) (Fin n) R :=
  fun i j => A i.succ j.succ

omit [CommRing R] in
theorem tailSubmatrix_apply {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i j : Fin n) :
    tailSubmatrix A i j = A i.succ j.succ := rfl

/-- Top-right `1 × n` row slice of an `(n + 1) × (n + 1)` matrix. -/
@[expose] def headRow {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    Matrix (Fin 1) (Fin n) R :=
  fun _ j => A 0 j.succ

omit [CommRing R] in
theorem headRow_apply {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i : Fin 1) (j : Fin n) :
    headRow A i j = A 0 j.succ := rfl

/-- Bottom-left `n × 1` column slice of an `(n + 1) × (n + 1)` matrix. -/
@[expose] def headCol {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    Matrix (Fin n) (Fin 1) R :=
  fun i _ => A i.succ 0

omit [CommRing R] in
theorem headCol_apply {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i : Fin n) (j : Fin 1) :
    headCol A i j = A i.succ 0 := rfl

/-- Berkowitz scalar sequence `(1, -a, -(R * C), -(R * M * C), -(R * M^2 * C), ...)`. -/
@[expose] def berkScalar {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : ℕ → R
  | 0 => 1
  | 1 => -A 0 0
  | k + 2 => -((headRow A * (tailSubmatrix A) ^ k * headCol A) 0 0)

@[simp]
theorem berkScalar_zero {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    berkScalar A 0 = 1 := rfl

@[simp]
theorem berkScalar_one {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    berkScalar A 1 = -A 0 0 := rfl

theorem berkScalar_succ_succ {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (k : ℕ) :
    berkScalar A (k + 2) = -((headRow A * (tailSubmatrix A) ^ k * headCol A) 0 0) := rfl

/-- The `(n + 2) × (n + 1)` lower-triangular Berkowitz Toeplitz matrix of `A`. -/
@[expose] def berkToeplitz {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    Matrix (Fin (n + 2)) (Fin (n + 1)) R :=
  fun i j => if j.val ≤ i.val then berkScalar A (i.val - j.val) else 0

/-- Recursive Berkowitz vector `berkVec A : Fin (n + 1) → R`. -/
@[expose] def berkVec : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) R → (Fin (n + 1) → R)
  | 0, _ => fun _ => 1
  | _ + 1, A => berkToeplitz A *ᵥ berkVec (tailSubmatrix A)

/-- Trailing `(n - k) × (n - k)` submatrix of `A : Matrix (Fin n) (Fin n) R`. -/
@[expose] def suffixSubmatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    Matrix (Fin (n - k)) (Fin (n - k)) R :=
  fun i j => A ⟨k + i.val, by omega⟩ ⟨k + j.val, by omega⟩

/-- Padded `(n + 1) × (n + 1)` Berkowitz Toeplitz factor for step `k < n`. -/
@[expose] def berkStepMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (k : Fin n) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  let m := n - k.val - 1
  let Ak : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    fun i j => A ⟨k.val + i.val, by omega⟩ ⟨k.val + j.val, by omega⟩
  fun i j => if j.val ≤ i.val ∧ i.val ≤ m + 1 ∧ j.val ≤ m then berkScalar Ak (i.val - j.val) else 0

theorem berkStepMatrix_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (k : Fin n)
    (i j : Fin (n + 1)) :
    let m := n - k.val - 1
    let Ak : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
      fun a b => A ⟨k.val + a.val, by omega⟩ ⟨k.val + b.val, by omega⟩
    berkStepMatrix A k i j =
      if j.val ≤ i.val ∧ i.val ≤ m + 1 ∧ j.val ≤ m then berkScalar Ak (i.val - j.val) else 0 :=
  rfl

/-- Iterated square matrix product `T_0 * T_1 * ... * T_{n-1}` of the `n` Berkowitz Toeplitz
factors of `A`. -/
@[expose] def berkProdSquare {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  (List.ofFn (berkStepMatrix A)).prod

/-- The standard equivalence `Fin (n + 1) ≃ Fin 1 ⊕ Fin n` splitting index `0` from `succ`. -/
private def finSuccEquivSum (n : ℕ) : Fin (n + 1) ≃ Fin 1 ⊕ Fin n where
  toFun := Fin.cases (Sum.inl 0) Sum.inr
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv i := Fin.cases rfl (fun _ => rfl) i
  right_inv x := by
    rcases x with i | j
    · exact congrArg Sum.inl (Fin.eq_zero i).symm
    · rfl

private theorem charmatrix_reindex_split {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    reindex (finSuccEquivSum n) (finSuccEquivSum n) (charmatrix A) =
      fromBlocks (charmatrix (fun _ _ : Fin 1 => A 0 0)) (-(headRow A).map C)
        (-(headCol A).map C) (charmatrix (tailSubmatrix A)) := by
  refine Matrix.ext fun i j => ?_
  rcases i with i | i <;> rcases j with j | j
  · have hi : i = 0 := Fin.eq_zero i
    have hj : j = 0 := Fin.eq_zero j
    subst hi hj
    simp only [reindex_apply, submatrix_apply, fromBlocks_apply₁₁, finSuccEquivSum,
      Equiv.coe_fn_symm_mk, Sum.elim_inl]
    have hL : charmatrix A 0 0 = X - C (A 0 0) := Matrix.charmatrix_apply_eq A 0
    have hR : charmatrix (fun _ _ : Fin 1 => A 0 0) 0 0 = X - C (A 0 0) :=
      Matrix.charmatrix_apply_eq (fun _ _ : Fin 1 => A 0 0) 0
    rw [hL, hR]
  · simp [finSuccEquivSum, headRow, (Fin.succ_ne_zero j).symm]
  · simp [finSuccEquivSum, headCol, Fin.succ_ne_zero]
  · simp only [reindex_apply, submatrix_apply, fromBlocks_apply₂₂, finSuccEquivSum,
      Equiv.coe_fn_symm_mk, Sum.elim_inr, tailSubmatrix, charmatrix_apply]
    simp [Matrix.diagonal_apply]

/-- Block-elimination recurrence for characteristic polynomials over any commutative ring `R`:
`p_A(X) = (X - a) * p_M(X) - (R * adjugate (X*I - M) * C) 0 0`. -/
private theorem charpoly_block_recurrence {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    A.charpoly = (X - C (A 0 0)) * (tailSubmatrix A).charpoly -
      ((headRow A).map C * adjugate (charmatrix (tailSubmatrix A)) * (headCol A).map C) 0 0 := by
  let M := tailSubmatrix A
  let pM : R[X] := M.charpoly
  let Rrow : Matrix (Fin 1) (Fin n) R[X] := (headRow A).map C
  let Ccol : Matrix (Fin n) (Fin 1) R[X] := (headCol A).map C
  let B : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) R[X] :=
    fromBlocks (Matrix.of fun _ _ => X - C (A 0 0)) (-Rrow) (-Ccol) (charmatrix M)
  have hBdet : B.det = A.charpoly := by
    have h1 : B = reindex (finSuccEquivSum n) (finSuccEquivSum n) (charmatrix A) := by
      rw [charmatrix_reindex_split]
      refine congrArg (fun X11 => fromBlocks X11 (-Rrow) (-Ccol) (charmatrix M)) ?_
      refine Matrix.ext fun i j => ?_
      have hi : i = 0 := Fin.eq_zero i; have hj : j = 0 := Fin.eq_zero j; subst hi hj
      exact (Matrix.charmatrix_apply_eq (fun _ _ : Fin 1 => A 0 0) 0).symm
    rw [h1, det_reindex_self]; rfl
  let L : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) R[X] :=
    fromBlocks (Matrix.of fun _ _ => pM) (Rrow * adjugate (charmatrix M)) 0 1
  have hLdet : L.det = pM := by
    rw [det_fromBlocks_zero₂₁, det_one, mul_one, det_fin_one]; rfl
  have hLB : L * B = fromBlocks
      (Matrix.of fun _ _ => pM * (X - C (A 0 0)) - (Rrow * adjugate (charmatrix M) * Ccol) 0 0)
      0 (-Ccol) (charmatrix M) := by
    rw [fromBlocks_multiply]
    congr 1
    · refine Matrix.ext fun i j => ?_
      have hi : i = 0 := Fin.eq_zero i; have hj : j = 0 := Fin.eq_zero j; subst hi hj
      simp [Matrix.mul_apply, sub_eq_add_neg]
    · have hadj : adjugate (charmatrix M) * charmatrix M = pM • (1 : Matrix (Fin n) (Fin n) R[X]) :=
        adjugate_mul (charmatrix M)
      rw [Matrix.mul_assoc, hadj, Matrix.mul_smul, Matrix.mul_one]
      refine Matrix.ext fun i j => ?_
      have hi : i = 0 := Fin.eq_zero i; subst hi
      simp [Matrix.mul_apply, add_comm]
    · simp
    · simp
  have hdetEq : pM * A.charpoly =
      (pM * (X - C (A 0 0)) - (Rrow * adjugate (charmatrix M) * Ccol) 0 0) * pM := by
    calc pM * A.charpoly = L.det * B.det := by rw [hLdet, hBdet]
      _ = (L * B).det := (det_mul L B).symm
      _ = (pM * (X - C (A 0 0)) - (Rrow * adjugate (charmatrix M) * Ccol) 0 0) * pM := by
          rw [hLB, det_fromBlocks_zero₁₂, det_fin_one]; rfl
  have hreg : IsRegular pM := (Matrix.charpoly_monic M).isRegular
  apply hreg.right
  calc A.charpoly * pM = pM * A.charpoly := mul_comm _ _
    _ = (pM * (X - C (A 0 0)) - (Rrow * adjugate (charmatrix M) * Ccol) 0 0) * pM := hdetEq
    _ = ((X - C (A 0 0)) * pM - (Rrow * adjugate (charmatrix M) * Ccol) 0 0) * pM := by
        rw [mul_comm pM (X - C (A 0 0))]

/-- Explicit Leverrier–Faddeev formula for `adjugate (charmatrix M)` via powers of `M`:
`adjugate (X*I - M) = ∑_{t < n} (∑_{j ≤ t} d_j * M^(t - j)) * X^(n - 1 - t)` where
`d_j = M.charpoly.coeff (n - j)`. -/
private theorem adjugate_charmatrix_eq_sum {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    adjugate (charmatrix M) =
      ∑ t : Fin n, (∑ j : Fin (t.val + 1),
        (M.charpoly.coeff (n - j.val) • M ^ (t.val - j.val)).map C) *
        ((X ^ (n - 1 - t.val) : R[X]) • (1 : Matrix (Fin n) (Fin n) R[X])) := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Subsingleton.elim _ _
  let d : ℕ → R := fun j => M.charpoly.coeff (n - j)
  let B : ℕ → Matrix (Fin n) (Fin n) R :=
    fun t => ∑ j ∈ Finset.range (t + 1), d j • M ^ (t - j)
  let Q : Matrix (Fin n) (Fin n) R[X] :=
    ∑ t ∈ Finset.range n, (B t).map C *
      ((X ^ (n - 1 - t) : R[X]) • (1 : Matrix (Fin n) (Fin n) R[X]))
  have hQeq : Q = ∑ t : Fin n, (∑ j : Fin (t.val + 1),
      (M.charpoly.coeff (n - j.val) • M ^ (t.val - j.val)).map C) *
      ((X ^ (n - 1 - t.val) : R[X]) • (1 : Matrix (Fin n) (Fin n) R[X])) := by
    dsimp only [Q]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1
    refine Matrix.ext fun a b => ?_
    simp only [B, Matrix.map_apply, Matrix.sum_apply, map_sum]
    rw [← Fin.sum_univ_eq_sum_range]
  rw [← hQeq]
  have hMdeg : M.charpoly.natDegree = n := by
    simp [Fintype.card_fin]
  have hQmul : Q * charmatrix M = M.charpoly • (1 : Matrix (Fin n) (Fin n) R[X]) := by
    have hch : charmatrix M = (X : R[X]) • (1 : Matrix (Fin n) (Fin n) R[X]) - M.map C := by
      ext i j; simp [charmatrix_apply, Matrix.diagonal_apply, Matrix.one_apply]
    have hBrec : ∀ t, B (t + 1) = d (t + 1) • (1 : Matrix (Fin n) (Fin n) R) + B t * M :=
      fun t => by
      conv_lhs => unfold B
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, add_comm]
      congr 1
      unfold B; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Matrix.smul_mul, ← pow_succ, show t - j + 1 = t + 1 - j by omega]
    have hCH : B n = 0 := by
      have h1 := Matrix.aeval_self_charpoly M
      rw [Polynomial.aeval_eq_sum_range' (lt_of_eq_of_lt hMdeg (Nat.lt_succ_self n))] at h1
      have hsum : B n = ∑ k ∈ Finset.range (n + 1), M.charpoly.coeff k • M ^ k := by
        unfold B
        rw [← Finset.sum_range_reflect (fun k => M.charpoly.coeff k • M ^ k) (n + 1)]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        simp only [d, show n + 1 - 1 - j = n - j by omega]
      rw [hsum]
      simpa [Algebra.smul_def] using h1
    cases n with
    | zero => ext i; exact Fin.elim0 i
    | succ m =>
      rw [hch, mul_sub]
      -- Expand `Q * (X • 1)` and `Q * M.map C` entrywise or via range sums
      have hQX : Q * ((X : R[X]) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R[X])) =
          ∑ t ∈ Finset.range (m + 1), (B t).map C *
            ((X : R[X]) ^ (m + 1 - t) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R[X])) := by
        simp only [Q, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t ht => ?_
        have htm : t ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        rw [Matrix.mul_assoc, Matrix.smul_mul, Matrix.one_mul, smul_smul,
          ← pow_succ, show m + 1 - 1 - t + 1 = m + 1 - t by omega]
      have hQM : Q * M.map C =
          ∑ t ∈ Finset.range (m + 1), (B t * M).map C *
            ((X : R[X]) ^ (m - t) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R[X])) := by
        simp only [Q, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hbm : (B t * M).map C = (B t).map C * M.map C := by
          ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
        rw [Matrix.mul_assoc, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, ← hbm]
        simp only [Matrix.mul_smul, Matrix.mul_one, Nat.add_sub_cancel]
      rw [hQX, hQM]
      -- Split off `t = 0` from `hQX` and `t = m` from `hQM`, then combine `t = 0 .. m - 1`
      have hsplit1 : ∑ t ∈ Finset.range (m + 1), (B t).map C *
            ((X : R[X]) ^ (m + 1 - t) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R[X])) =
          (B 0).map C * ((X : R[X]) ^ (m + 1) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R[X])) +
          ∑ t ∈ Finset.range m, (B (t + 1)).map C *
            ((X : R[X]) ^ (m - t) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R[X])) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [show m + 1 - (t + 1) = m - t by omega]
      have hsplit2 : ∑ t ∈ Finset.range (m + 1), (B t * M).map C *
            ((X : R[X]) ^ (m - t) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R[X])) =
          (∑ t ∈ Finset.range m, (B t * M).map C *
            ((X : R[X]) ^ (m - t) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R[X]))) +
          (B m * M).map C * (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R[X]) := by
        rw [Finset.sum_range_succ]
        simp
      rw [hsplit1, hsplit2]
      have hmid : (∑ t ∈ Finset.range m, (B (t + 1)).map C *
            ((X : R[X]) ^ (m - t) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R[X]))) -
          (∑ t ∈ Finset.range m, (B t * M).map C *
            ((X : R[X]) ^ (m - t) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R[X]))) =
          ∑ t ∈ Finset.range m,
            (C (d (t + 1)) * (X : R[X]) ^ (m - t)) •
              (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R[X]) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← sub_mul, hBrec t, Matrix.map_add _ (map_add C), add_sub_cancel_right]
        ext i j
        simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply,
          smul_eq_mul, mul_ite, mul_zero, mul_one]
        split_ifs with hij <;> simp [hij]
      have htop : (B 0).map C *
            ((X : R[X]) ^ (m + 1) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R[X])) =
          (C (d 0) * (X : R[X]) ^ (m + 1)) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R[X]) := by
        have hB0 : B 0 = d 0 • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) := by simp [B]
        rw [hB0]; ext i j
        simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply,
          smul_eq_mul, mul_ite, mul_zero, mul_one]
        split_ifs with hij <;> simp [hij]
      have hbot : -((B m * M).map C * (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R[X])) =
          C (d (m + 1)) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R[X]) := by
        have hBm : B m * M = -(d (m + 1) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R)) := by
          have := hBrec m; rw [hCH] at this; exact eq_neg_of_add_eq_zero_right this.symm
        rw [hBm, Matrix.mul_one, Matrix.map_neg _ (map_neg C), neg_neg]
        ext i j
        simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> simp
      calc (B 0).map C * (X ^ (m + 1) • 1) +
            (∑ t ∈ Finset.range m, (B (t + 1)).map C * (X ^ (m - t) • 1)) -
            ((∑ t ∈ Finset.range m, (B t * M).map C * (X ^ (m - t) • 1)) +
              (B m * M).map C * 1)
          = (B 0).map C * (X ^ (m + 1) • 1) +
            ((∑ t ∈ Finset.range m, (B (t + 1)).map C * (X ^ (m - t) • 1)) -
              (∑ t ∈ Finset.range m, (B t * M).map C * (X ^ (m - t) • 1))) +
            -((B m * M).map C * 1) := by abel
        _ = (C (d 0) * X ^ (m + 1)) • 1 +
            (∑ t ∈ Finset.range m, (C (d (t + 1)) * X ^ (m - t)) • 1) +
            C (d (m + 1)) • 1 := by rw [htop, hmid, hbot]
        _ = (C (d 0) * X ^ (m + 1) +
            (∑ t ∈ Finset.range m, C (d (t + 1)) * X ^ (m - t)) +
            C (d (m + 1))) • 1 := by
            rw [← Finset.sum_smul, ← add_smul, ← add_smul]
        _ = M.charpoly • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R[X]) := by
            congr 1
            rw [Polynomial.as_sum_range_C_mul_X_pow M.charpoly, hMdeg,
              ← Finset.sum_range_reflect (fun k => C (M.charpoly.coeff k) * X ^ k) (m + 2)]
            rw [Finset.sum_range_succ', Finset.sum_range_succ]
            simp only [d, show m + 2 - 1 - 0 = m + 1 by omega,
              show m + 2 - 1 - (m + 1) = 0 by omega, pow_zero, mul_one, Nat.sub_self,
              Nat.sub_zero]
            have hinner : ∑ k ∈ Finset.range m,
                C (M.charpoly.coeff (m + 2 - 1 - (k + 1))) * X ^ (m + 2 - 1 - (k + 1)) =
                ∑ t ∈ Finset.range m, C (M.charpoly.coeff (m + 1 - (t + 1))) * X ^ (m - t) := by
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [show m + 2 - 1 - (t + 1) = m - t by omega,
                show m + 1 - (t + 1) = m - t by omega]
            rw [hinner]; abel
  have hEq : Q * (M.charpoly • (1 : Matrix (Fin n) (Fin n) R[X])) =
      adjugate (charmatrix M) * (M.charpoly • (1 : Matrix (Fin n) (Fin n) R[X])) := by
    calc Q * (M.charpoly • (1 : Matrix (Fin n) (Fin n) R[X]))
        = Q * (charmatrix M * adjugate (charmatrix M)) := by rw [mul_adjugate]; rfl
      _ = (Q * charmatrix M) * adjugate (charmatrix M) := (Matrix.mul_assoc _ _ _).symm
      _ = (M.charpoly • (1 : Matrix (Fin n) (Fin n) R[X])) * adjugate (charmatrix M) := by
          rw [hQmul]
      _ = adjugate (charmatrix M) * (M.charpoly • (1 : Matrix (Fin n) (Fin n) R[X])) := by
          simp
  have hreg : IsRegular M.charpoly := (Matrix.charpoly_monic M).isRegular
  refine Matrix.ext fun i j => ?_
  apply hreg.right
  have hij := congrFun (congrFun hEq i) j
  simpa [Matrix.mul_smul, Matrix.mul_one, smul_eq_mul, mul_comm] using hij.symm

/-- **Berkowitz's Theorem**: `berkVec A i` equals the `(n - i)`-th coefficient of `A.charpoly`. -/
theorem berkVec_eq_charpoly_coeff :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (i : Fin (n + 1)),
      berkVec A i = A.charpoly.coeff (n - i.val)
  | 0, A, i => by
    simp [berkVec, Matrix.charpoly_isEmpty]
  | n + 1, A, i => by
    rcases subsingleton_or_nontrivial R with hsub | hnt
    · exact Subsingleton.elim _ _
    have ih := fun j => berkVec_eq_charpoly_coeff (tailSubmatrix A) j
    let M := tailSubmatrix A
    let d : ℕ → R := fun j => M.charpoly.coeff (n - j)
    have hMdeg : M.charpoly.natDegree = n := by
      simp [Fintype.card_fin]
    -- Expand `A.charpoly` using `charpoly_block_recurrence` + `adjugate_charmatrix_eq_sum`.
    rw [charpoly_block_recurrence A, adjugate_charmatrix_eq_sum M]
    have hquad : (((headRow A).map C *
        (∑ t : Fin n, (∑ j : Fin (t.val + 1),
          (d j • M ^ (t.val - j.val)).map C) *
          ((X ^ (n - 1 - t.val) : R[X]) • (1 : Matrix (Fin n) (Fin n) R[X]))) *
        (headCol A).map C) 0 0) =
        ∑ t : Fin n, C (∑ j : Fin (t.val + 1),
          d j * (headRow A * M ^ (t.val - j.val) * headCol A) 0 0) * X ^ (n - 1 - t.val) := by
      rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
        Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, mul_comm (X ^ (n - 1 - t.val))]
      congr 1
      rw [Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hmap_mul : ∀ {p q r : ℕ} (X : Matrix (Fin p) (Fin q) R) (Y : Matrix (Fin q) (Fin r) R),
          X.map C * Y.map C = (X * Y).map C := fun X Y =>
        Matrix.ext fun a b => by simp [Matrix.mul_apply, map_sum, map_mul]
      have hmap : ((headRow A).map C * ((d j • M ^ (t.val - j.val)).map C * (headCol A).map C)) =
          (headRow A * ((d j • M ^ (t.val - j.val)) * headCol A)).map C := by
        rw [hmap_mul, hmap_mul]
      change ((headRow A).map C * ((d j • M ^ (t.val - j.val)).map C * (headCol A).map C)) 0 0 = _
      rw [hmap, Matrix.map_apply, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_assoc, map_mul]
    rw [hquad]
    -- Compute coefficient `n + 1 - i.val` on both sides!
    simp only [berkVec, Matrix.mulVec, dotProduct, berkToeplitz, ih]
    rw [coeff_sub, sub_mul, coeff_sub, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    have hcoeff_sum : ∀ m : ℕ,
        (∑ t : Fin n, (C (∑ j : Fin (t.val + 1),
          d j * (headRow A * M ^ (t.val - j.val) * headCol A) 0 0) *
            X ^ (n - 1 - t.val)).coeff m) =
        if hm : m < n then
          ∑ j : Fin (n - m), d j * (headRow A * M ^ (n - 1 - m - j.val) * headCol A) 0 0
        else 0 := fun m => by
      have hterm : ∀ t : Fin n,
          (C (∑ j : Fin (t.val + 1),
            d j * (headRow A * M ^ (t.val - j.val) * headCol A) 0 0) *
              X ^ (n - 1 - t.val)).coeff m =
          if m = n - 1 - t.val then
            ∑ j : Fin (t.val + 1), d j * (headRow A * M ^ (t.val - j.val) * headCol A) 0 0
          else 0 := fun t => by
        rw [Polynomial.coeff_C_mul_X_pow]
      simp_rw [hterm]
      split_ifs with hm
      · let t0 : Fin n := ⟨n - 1 - m, by omega⟩
        rw [Finset.sum_eq_single t0]
        · simp only [t0, show n - 1 - (n - 1 - m) = m by omega, ↓reduceIte]
          refine Finset.sum_bij (fun j _ => ⟨j.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
        · intro t _ hne
          have : m ≠ n - 1 - t.val := by
            intro heq; exact hne (Fin.ext (by dsimp only [t0]; omega))
          simp [this]
        · intro h; exact absurd (Finset.mem_univ t0) h
      · exact Finset.sum_eq_zero fun t _ => by
          have : m ≠ n - 1 - t.val := by omega
          simp [this]
    rw [hcoeff_sum]
    rcases i with ⟨iv, hiv⟩
    dsimp only
    rcases iv with _ | _ | k
    · -- `iv = 0`: coeff `n + 1`
      have hM0 : (tailSubmatrix A).charpoly.coeff (n + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by dsimp only [M] at hMdeg; omega)
      simp only [Nat.sub_zero, Polynomial.coeff_X_mul, hM0, mul_zero, sub_zero,
        show ¬ (n + 1 < n) by omega, ↓reduceDIte]
      rw [Finset.sum_eq_single (0 : Fin (n + 1))]
      · simp [berkScalar]
      · intro j _ hj
        have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
        have : ¬ j.val ≤ 0 := by omega
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · -- `iv = 1`: coeff `n`
      simp only [Nat.add_sub_cancel, show ¬ (n < n) by omega, ↓reduceDIte, sub_zero]
      cases n with
      | zero =>
        simp [berkScalar]
      | succ n' =>
        rw [Polynomial.coeff_X_mul]
        have hsum2 : (∑ j : Fin (n' + 2),
            (if j.val ≤ 1 then berkScalar A (1 - j.val) else 0) *
              M.charpoly.coeff (n' + 1 - j.val)) =
            berkScalar A 1 * M.charpoly.coeff (n' + 1) +
            berkScalar A 0 * M.charpoly.coeff n' := by
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
          have hrest : ∑ j : Fin n',
              (if j.succ.succ.val ≤ 1 then berkScalar A (1 - j.succ.succ.val) else 0) *
                M.charpoly.coeff (n' + 1 - j.succ.succ.val) = 0 :=
            Finset.sum_eq_zero fun j _ => by simp
          rw [hrest, add_zero]
          simp
        rw [hsum2]; simp [berkScalar]; ring
    · -- `iv = k + 2` (`k + 2 ≤ n + 1`, so `k < n` and `n + 1 - (k + 2) = n - 1 - k < n`)
      have hkn : k < n := by omega
      have hm_eq : n + 1 - (k + 2) = n - 1 - k := by omega
      have hmlt : n - 1 - k < n := by omega
      rw [hm_eq]
      simp only [hmlt, ↓reduceDIte]
      have hlen : n - (n - 1 - k) = k + 1 := by omega
      have hsumRHS : (∑ j : Fin (n - (n - 1 - k)),
            d j * (headRow A * M ^ (n - 1 - (n - 1 - k) - j.val) * headCol A) 0 0) =
          ∑ j : Fin (k + 1), d j * (headRow A * M ^ (k - j.val) * headCol A) 0 0 := by
        refine Finset.sum_bij (fun j _ => ⟨j.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun j _ => ?_)
        dsimp only
        rw [show n - 1 - (n - 1 - k) - j.val = k - j.val by omega]
      rw [hsumRHS]
      -- Split LHS sum over `j : Fin (n + 1)` into `j ≤ k`, `j = k + 1`, and (if `k + 2 ≤ n`) `j = k
      -- + 2`.
      have hsplitLHS : (∑ j : Fin (n + 1),
            (if j.val ≤ k + 2 then berkScalar A (k + 2 - j.val) else 0) *
              M.charpoly.coeff (n - j.val)) =
          (∑ j : Fin (k + 1),
            -(headRow A * M ^ (k - j.val) * headCol A) 0 0 * d j) +
          (-A 0 0) * M.charpoly.coeff (n - 1 - k) +
          (X * M.charpoly).coeff (n - 1 - k) := by
        let f : Fin (n + 1) → R := fun j =>
          (if j.val ≤ k + 2 then berkScalar A (k + 2 - j.val) else 0) *
            M.charpoly.coeff (n - j.val)
        have hpart : ∑ j : Fin (n + 1), f j =
            (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => j.val ≤ k), f j) +
            f ⟨k + 1, by omega⟩ +
            (if h2 : k + 2 ≤ n then f ⟨k + 2, by omega⟩ else 0) := by
          have hdisj1 : ∀ j : Fin (n + 1), j.val ≤ k ∨ j.val = k + 1 ∨ j.val = k + 2 ∨
            k + 2 < j.val :=
            fun j => by omega
          have hzero : ∀ j : Fin (n + 1), k + 2 < j.val → f j = 0 := fun j hj => by
            simp [f, show ¬ j.val ≤ k + 2 by omega]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (n + 1) => j.val ≤ k),
            add_assoc]
          congr 1
          rw [← Finset.sum_filter_add_sum_filter_not
            (Finset.univ.filter (fun j : Fin (n + 1) => ¬ j.val ≤ k))
            (fun j : Fin (n + 1) => j.val = k + 1)]
          have h1 : ∑ j ∈ (Finset.univ.filter (fun j : Fin (n + 1) => ¬ j.val ≤ k)).filter
              (fun j : Fin (n + 1) => j.val = k + 1), f j = f ⟨k + 1, by omega⟩ := by
            rw [Finset.sum_eq_single ⟨k + 1, by omega⟩]
            · intro j hj hne
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              exact absurd (Fin.ext hj.2) hne
            · intro h; simp at h
          rw [h1]
          congr 1
          split_ifs with h2
          · rw [Finset.sum_eq_single ⟨k + 2, by omega⟩]
            · intro j hj hne
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              exact hzero j (by have : j.val ≠ k + 2 := fun he => hne (Fin.ext he); omega)
            · intro h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h; omega
          · exact Finset.sum_eq_zero fun j hj => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              exact hzero j (by omega)
        rw [show (∑ j : Fin (n + 1), _) = ∑ j : Fin (n + 1), f j from rfl, hpart]
        have hlt_part : (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => j.val ≤ k), f j) =
            ∑ j : Fin (k + 1), -(headRow A * M ^ (k - j.val) * headCol A) 0 0 * d j := by
          refine Finset.sum_bij (fun j hj => ⟨j.val, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun j _ => ⟨⟨j.val, by omega⟩, by simp; omega, Fin.ext rfl⟩)
            (fun j hj => ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp only [f, d, show j.val ≤ k + 2 by omega, ↓reduceIte,
            show k + 2 - j.val = (k - j.val) + 2 by omega, berkScalar, M]
        have hk1 : f ⟨k + 1, by omega⟩ = (-A 0 0) * M.charpoly.coeff (n - 1 - k) := by
          simp only [f, show k + 1 ≤ k + 2 by omega, ↓reduceIte,
            show k + 2 - (k + 1) = 1 by omega, berkScalar,
            show n - (k + 1) = n - 1 - k by omega]
        have hk2 : (if h2 : k + 2 ≤ n then f ⟨k + 2, by omega⟩ else 0) =
            (X * M.charpoly).coeff (n - 1 - k) := by
          split_ifs with h2
          · simp only [f, le_rfl, ↓reduceIte, Nat.sub_self, berkScalar, one_mul]
            rw [show n - 1 - k = (n - (k + 2)) + 1 by omega, Polynomial.coeff_X_mul]
          · rw [show n - 1 - k = 0 by omega, Polynomial.coeff_X_mul_zero]
        rw [hlt_part, hk1, hk2]
      rw [hsplitLHS]
      have hcomm : (∑ j : Fin (k + 1), -(headRow A * M ^ (k - j.val) * headCol A) 0 0 * d j) =
          -(∑ j : Fin (k + 1), d j * (headRow A * M ^ (k - j.val) * headCol A) 0 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hcomm]; ring

/-- The last entry of `berkVec A` is `(-1)^n * A.det`. -/
theorem berkVec_last_eq_det {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    berkVec A (Fin.last n) = (-1) ^ n * A.det := by
  have hev0 : A.charpoly.coeff 0 = A.charpoly.eval 0 :=
    Polynomial.coeff_zero_eq_eval_zero A.charpoly
  rw [berkVec_eq_charpoly_coeff, Fin.val_last, Nat.sub_self, hev0, Matrix.eval_charpoly]
  have h0 : Matrix.scalar (Fin n) (0 : R) - A = (-1 : R) • A := by
    ext i j; simp
  rw [h0, Matrix.det_smul, Fintype.card_fin]

/-- Entry `(i, 0)` of the iterated Toeplitz product `berkProdSquare A` equals `berkVec A i`. -/
theorem berkProdSquare_apply_zero :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (i : Fin (n + 1)),
      berkProdSquare A i 0 = berkVec A i
  | 0, A, i => by
    have hi : i = 0 := Fin.eq_zero i
    subst hi; simp [berkProdSquare, berkVec]
  | n + 1, A, i => by
    have ih := berkProdSquare_apply_zero (tailSubmatrix A)
    unfold berkProdSquare
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    have hstep0 : ∀ (i j : Fin (n + 2)),
        berkStepMatrix A 0 i j =
          if hj : j.val ≤ n then berkToeplitz A i ⟨j.val, by omega⟩ else 0 := by
      intro i j
      unfold berkStepMatrix berkToeplitz
      change (if j.val ≤ i.val ∧ i.val ≤ n + 1 ∧ j.val ≤ n then
          berkScalar (fun a b : Fin (n + 1) => A ⟨0 + a.val, by omega⟩ ⟨0 + b.val, by omega⟩)
            (i.val - j.val) else 0) = _
      have hAk : (fun a b : Fin (n + 1) => A ⟨0 + a.val, by omega⟩ ⟨0 + b.val, by omega⟩) = A := by
        ext a b; simp
      rw [hAk]
      by_cases hj : j.val ≤ n <;> by_cases hji : j.val ≤ i.val <;>
        simp [hj, hji, Nat.lt_succ_iff.mp i.isLt]
    have hrest : ∀ (j : Fin (n + 1)),
        (List.ofFn (fun k : Fin n => berkStepMatrix A k.succ)).prod j.castSucc 0 =
          berkProdSquare (tailSubmatrix A) j 0 := by
      have hblk : ∀ (l : List (Matrix (Fin (n + 1)) (Fin (n + 1)) R)),
          let pad (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
              Matrix (Fin (n + 2)) (Fin (n + 2)) R :=
            fun a b => if ha : a.val ≤ n then if hb : b.val ≤ n then
              B ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ else 0 else 0
          ∀ (a b : Fin (n + 1)), (l.map pad).prod a.castSucc b.castSucc = l.prod a b := by
        intro l pad
        induction l with
        | nil =>
          intro a b; simp [Matrix.one_apply, Fin.ext_iff]
        | cons B tl ihtl =>
          intro a b
          simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
          rw [Fin.sum_univ_castSucc]
          have hlast : pad B a.castSucc (Fin.last (n + 1)) = 0 := by
            simp [pad, show ¬ (n + 1 ≤ n) by omega]
          rw [hlast, zero_mul, add_zero]
          refine Finset.sum_congr rfl fun c _ => ?_
          have hac : pad B a.castSucc c.castSucc = B a c := by
            simp [pad, Nat.lt_succ_iff.mp a.isLt, Nat.lt_succ_iff.mp c.isLt]
          rw [hac, ihtl c b]
      have hberk_congr : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂)
          (A₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) R)
          (A₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) R),
          (∀ p q, A₁ p q = A₂ (p.cast (by omega)) (q.cast (by omega))) →
          ∀ t, berkScalar A₁ t = berkScalar A₂ t := by
        intro m₁ m₂ hm A₁ A₂ hA t
        subst hm
        congr 1
        exact Matrix.ext fun p q => hA p q
      have hlist : List.ofFn (fun k : Fin n => berkStepMatrix A k.succ) =
          (List.ofFn (berkStepMatrix (tailSubmatrix A))).map
            (fun B (a b : Fin (n + 2)) => if ha : a.val ≤ n then if hb : b.val ≤ n then
              B ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ else 0 else 0) := by
        rw [List.map_ofFn]
        refine congrArg List.ofFn (funext fun k => ?_)
        refine Matrix.ext fun a b => ?_
        dsimp only [Function.comp_def]
        unfold berkStepMatrix
        simp only [Fin.val_succ, tailSubmatrix]
        have hmEq : n + 1 - (k.val + 1) - 1 = n - k.val - 1 := by omega
        by_cases ha : a.val ≤ n
        · by_cases hb : b.val ≤ n
          · simp only [ha, hb, ↓reduceDIte]
            by_cases hc : b.val ≤ a.val ∧ a.val ≤ n - k.val - 1 + 1 ∧ b.val ≤ n - k.val - 1
            · have hc' : b.val ≤ a.val ∧ a.val ≤ n + 1 - (k.val + 1) - 1 + 1 ∧
                  b.val ≤ n + 1 - (k.val + 1) - 1 := by omega
              simp only [hc'.1, hc'.2.1, hc'.2.2, hc.2.1, hc.2.2, and_self, ↓reduceIte]
              exact hberk_congr hmEq _ _ (fun p q => by
                congr 1 <;> exact Fin.ext (by simp [Fin.succ]; omega)) _
            · have hc' : ¬ (b.val ≤ a.val ∧ a.val ≤ n + 1 - (k.val + 1) - 1 + 1 ∧
                  b.val ≤ n + 1 - (k.val + 1) - 1) := by omega
              simp only [hc', hc, ↓reduceIte]
          · simp only [ha, hb, ↓reduceDIte]
            have hc' : ¬ (b.val ≤ a.val ∧ a.val ≤ n + 1 - (k.val + 1) - 1 + 1 ∧
                b.val ≤ n + 1 - (k.val + 1) - 1) := by omega
            simp only [hc', ↓reduceIte]
        · simp only [ha, ↓reduceDIte]
          have hc' : ¬ (b.val ≤ a.val ∧ a.val ≤ n + 1 - (k.val + 1) - 1 + 1 ∧
              b.val ≤ n + 1 - (k.val + 1) - 1) := by omega
          simp only [hc', ↓reduceIte]
      intro j
      rw [hlist]
      exact hblk (List.ofFn (berkStepMatrix (tailSubmatrix A))) j 0
    rw [Fin.sum_univ_castSucc]
    have hlast : berkStepMatrix A 0 i (Fin.last (n + 1)) = 0 := by
      rw [hstep0]; simp
    rw [hlast, zero_mul, add_zero]
    simp only [berkVec, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hstep0, hrest j, ih j]
    simp only [Fin.val_castSucc, Nat.lt_succ_iff.mp j.isLt, ↓reduceDIte]

/-- **Berkowitz Iterated Matrix Product Determinant Identity**: the `(n, 0)` entry of the product
of `n` padded `(n + 1) × (n + 1)` Berkowitz Toeplitz matrices equals `(-1)^n * A.det`. -/
theorem berkProdSquare_apply_last_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    berkProdSquare A (Fin.last n) 0 = (-1) ^ n * A.det :=
  (berkProdSquare_apply_zero A (Fin.last n)).trans (berkVec_last_eq_det A)

end Berkowitz

/-! ### 2. Truncated Polynomial Ring Representation via Lower-Triangular Toeplitz Matrices -/

section PolyToeplitz

variable {R : Type*} [CommRing R]

/-- Lower-triangular `(D + 1) × (D + 1)` Toeplitz matrix representing `P mod X^(D + 1)`. -/
@[expose] def polyToeplitz (D : ℕ) (P : R[X]) : Matrix (Fin (D + 1)) (Fin (D + 1)) R :=
  fun i j => if j.val ≤ i.val then P.coeff (i.val - j.val) else 0

theorem polyToeplitz_apply (D : ℕ) (P : R[X]) (i j : Fin (D + 1)) :
    polyToeplitz D P i j = if j.val ≤ i.val then P.coeff (i.val - j.val) else 0 := rfl

theorem polyToeplitz_apply_zero (D : ℕ) (P : R[X]) (k : Fin (D + 1)) :
    polyToeplitz D P k 0 = P.coeff k.val := by
  simp [polyToeplitz]

theorem polyToeplitz_zero (D : ℕ) : polyToeplitz D (0 : R[X]) = 0 := by
  ext i j; simp [polyToeplitz]

theorem polyToeplitz_one (D : ℕ) : polyToeplitz D (1 : R[X]) = 1 := by
  ext i j
  simp only [polyToeplitz, Polynomial.coeff_one, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    by_cases hle : j.val ≤ i.val
    · simp [hij, hle, show i.val - j.val ≠ 0 by omega]
    · simp [hij, hle]

theorem polyToeplitz_add (D : ℕ) (P Q : R[X]) :
    polyToeplitz D (P + Q) = polyToeplitz D P + polyToeplitz D Q := by
  ext i j; simp only [polyToeplitz, Matrix.add_apply, Polynomial.coeff_add]
  split_ifs <;> simp

theorem polyToeplitz_mul (D : ℕ) (P Q : R[X]) :
    polyToeplitz D (P * Q) = polyToeplitz D P * polyToeplitz D Q := by
  ext i j
  simp only [polyToeplitz, Matrix.mul_apply]
  by_cases hji : j.val ≤ i.val
  · simp only [hji, ↓reduceIte, Polynomial.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => P.coeff a * Q.coeff b)]
    symm
    have hfilt : (∑ k : Fin (D + 1),
        (if k.val ≤ i.val then P.coeff (i.val - k.val) else 0) *
        (if j.val ≤ k.val then Q.coeff (k.val - j.val) else 0)) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (D + 1) => j.val ≤ k.val ∧ k.val ≤ i.val),
          P.coeff (i.val - k.val) * Q.coeff (k.val - j.val) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun k : Fin (D + 1) => j.val ≤ k.val ∧ k.val ≤ i.val)]
      have h0 : ∑ k ∈ Finset.univ.filter
            (fun k : Fin (D + 1) => ¬ (j.val ≤ k.val ∧ k.val ≤ i.val)),
          (if k.val ≤ i.val then P.coeff (i.val - k.val) else 0) *
          (if j.val ≤ k.val then Q.coeff (k.val - j.val) else 0) = 0 :=
        Finset.sum_eq_zero fun k hk => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          by_cases h1 : k.val ≤ i.val
          · have h2 : ¬ j.val ≤ k.val := fun h => hk ⟨h, h1⟩
            simp [h1, h2]
          · simp [h1]
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp [hk.1, hk.2]
    rw [hfilt]
    refine Finset.sum_bij (fun k _ => i.val - k.val)
      (fun k hk => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact Finset.mem_range.mpr (by omega))
      (fun k₁ hk₁ k₂ hk₂ heq => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
        exact Fin.ext (by omega))
      (fun a ha => by
        have hale : a ≤ i.val - j.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        refine ⟨⟨i.val - a, by omega⟩, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨by omega, by omega⟩,
          by dsimp only; omega⟩)
      (fun k hk => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        congr 1; congr 1; omega)
  · simp only [hji, ↓reduceIte]
    symm
    exact Finset.sum_eq_zero fun k _ => by
      by_cases h1 : k.val ≤ i.val
      · have h2 : ¬ j.val ≤ k.val := by omega
        simp [h1, h2]
      · simp [h1]

/-- Ring homomorphism `R[X] →+* Matrix (Fin (D + 1)) (Fin (D + 1)) R` sending `P` to its truncated
Toeplitz matrix `polyToeplitz D P`. -/
@[expose] def polyToeplitzHom (D : ℕ) : R[X] →+* Matrix (Fin (D + 1)) (Fin (D + 1)) R where
  toFun := polyToeplitz D
  map_one' := polyToeplitz_one D
  map_mul' := polyToeplitz_mul D
  map_zero' := polyToeplitz_zero D
  map_add' := polyToeplitz_add D

/-- Block-Toeplitz flattening of an `n × n` polynomial matrix into an
`(n * (D + 1)) × (n * (D + 1))` scalar matrix over `R`. -/
@[expose] def blockPolyToeplitz {n : ℕ} (D : ℕ) (A : Matrix (Fin n) (Fin n) R[X]) :
    Matrix (Fin n × Fin (D + 1)) (Fin n × Fin (D + 1)) R :=
  fun p q => polyToeplitz D (A p.1 q.1) p.2 q.2

theorem blockPolyToeplitz_apply {n : ℕ} (D : ℕ) (A : Matrix (Fin n) (Fin n) R[X])
    (p q : Fin n × Fin (D + 1)) :
    blockPolyToeplitz D A p q = polyToeplitz D (A p.1 q.1) p.2 q.2 := rfl

theorem blockPolyToeplitz_one {n : ℕ} (D : ℕ) :
    blockPolyToeplitz D (1 : Matrix (Fin n) (Fin n) R[X]) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [blockPolyToeplitz, Matrix.one_apply, Prod.mk.injEq]
  by_cases hij : i = j
  · subst hij; simp [polyToeplitz_one, Matrix.one_apply]
  · simp [hij, polyToeplitz_zero]

theorem blockPolyToeplitz_mul {n : ℕ} (D : ℕ) (A B : Matrix (Fin n) (Fin n) R[X]) :
    blockPolyToeplitz D (A * B) = blockPolyToeplitz D A * blockPolyToeplitz D B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [blockPolyToeplitz, Matrix.mul_apply, Fintype.sum_prod_type]
  have hms : polyToeplitz D (∑ k : Fin n, A i k * B k j) =
      ∑ k : Fin n, polyToeplitz D (A i k) * polyToeplitz D (B k j) := by
    change polyToeplitzHom D (∑ k : Fin n, A i k * B k j) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => map_mul (polyToeplitzHom D) _ _
  rw [hms]
  simp [Matrix.sum_apply, Matrix.mul_apply]

theorem blockPolyToeplitz_pow {n : ℕ} (D : ℕ) (A : Matrix (Fin n) (Fin n) R[X]) (k : ℕ) :
    blockPolyToeplitz D (A ^ k) = (blockPolyToeplitz D A) ^ k := by
  induction k with
  | zero => exact blockPolyToeplitz_one D
  | succ k ih => rw [pow_succ, pow_succ, blockPolyToeplitz_mul, ih]

theorem blockPolyToeplitz_listProd {n : ℕ} (D : ℕ) (L : List (Matrix (Fin n) (Fin n) R[X])) :
    blockPolyToeplitz D L.prod = (L.map (blockPolyToeplitz D)).prod := by
  induction L with
  | nil => exact blockPolyToeplitz_one D
  | cons A tl ih => rw [List.prod_cons, List.map_cons, List.prod_cons, blockPolyToeplitz_mul, ih]

/-- Coefficient `k ≤ D` of `(-1)^n * A.det` equals entry `((Fin.last n, k), (0, 0))` of the scalar
iterated product `(List.ofFn (fun t => blockPolyToeplitz D (berkStepMatrix A t))).prod`! -/
theorem blockPolyToeplitz_berkProdSquare_eq_det_coeff {n D : ℕ}
    (A : Matrix (Fin n) (Fin n) R[X]) (k : Fin (D + 1)) :
    (List.ofFn (fun t : Fin n => blockPolyToeplitz D (berkStepMatrix A t))).prod
      (Fin.last n, k) (0, 0) = ((-1) ^ n * A.det).coeff k.val := by
  have hl : List.ofFn (fun t : Fin n => blockPolyToeplitz D (berkStepMatrix A t)) =
      (List.ofFn (berkStepMatrix A)).map (blockPolyToeplitz D) := by rw [List.map_ofFn]; rfl
  rw [hl, ← blockPolyToeplitz_listProd]
  change polyToeplitz D (berkProdSquare A (Fin.last n) 0) k 0 = _
  rw [polyToeplitz_apply_zero, berkProdSquare_apply_last_zero]

end PolyToeplitz

/-! ### 3. Truncated Binomial Square Root over `ZMod p` (`2 * D < p`) -/

section BinomSqrt

/-- Recursive generalized binomial coefficient `C(1/2, j)` in `ZMod p` for odd `p > 2 * j`:
`b_0 = 1`, `b_{j+1} = b_j * (1 - 2 * j) * (2 * (j + 1))⁻¹`. -/
@[expose] def binomHalfCoeff (p : ℕ) : ℕ → ZMod p
  | 0 => 1
  | j + 1 => binomHalfCoeff p j * (1 - 2 * (j : ZMod p)) * ((2 * (j + 1) : ℕ) : ZMod p)⁻¹

theorem binomHalfCoeff_zero (p : ℕ) : binomHalfCoeff p 0 = 1 := rfl

theorem binomHalfCoeff_succ (p j : ℕ) :
    binomHalfCoeff p (j + 1) =
      binomHalfCoeff p j * (1 - 2 * (j : ZMod p)) * ((2 * (j + 1) : ℕ) : ZMod p)⁻¹ := rfl

/-- Truncated degree-`D` polynomial `∑_{j=0}^D C(1/2, j) X^j` over `ZMod p`. -/
@[expose] noncomputable def binomSqrtStd (p D : ℕ) : (ZMod p)[X] :=
  ∑ j ∈ Finset.range (D + 1), C (binomHalfCoeff p j) * X ^ j

/-- Truncated binomial square root `∑_{j=0}^D C(1/2, j) Q^j` of `1 + Q` over `ZMod p`. -/
@[expose] noncomputable def binomSqrtPoly (p D : ℕ) (Q : (ZMod p)[X]) : (ZMod p)[X] :=
  ∑ j ∈ Finset.range (D + 1), C (binomHalfCoeff p j) * Q ^ j

private theorem zmod_natCast_ne_zero_of_lt {p k : ℕ} [Fact p.Prime] (hk0 : 0 < k) (hkp : k < p) :
    (k : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp h
  have := Nat.le_of_dvd hk0 hdvd
  omega

/-- Key recurrence `2*(j+1) * b_{j+1} = (1 - 2*j) * b_j` in `ZMod p` when `2*(j+1) < p`. -/
private theorem binomHalfCoeff_recurrence {p : ℕ} [Fact p.Prime] {j : ℕ} (hj : 2 * (j + 1) < p) :
    ((2 * (j + 1) : ℕ) : ZMod p) * binomHalfCoeff p (j + 1) =
      (1 - 2 * (j : ZMod p)) * binomHalfCoeff p j := by
  have hne : ((2 * (j + 1) : ℕ) : ZMod p) ≠ 0 :=
    zmod_natCast_ne_zero_of_lt (by omega) hj
  change ((2 * (j + 1) : ℕ) : ZMod p) *
    (binomHalfCoeff p j * (1 - 2 * (j : ZMod p)) * ((2 * (j + 1) : ℕ) : ZMod p)⁻¹) = _
  calc ((2 * (j + 1) : ℕ) : ZMod p) *
        (binomHalfCoeff p j * (1 - 2 * (j : ZMod p)) * ((2 * (j + 1) : ℕ) : ZMod p)⁻¹)
      = (((2 * (j + 1) : ℕ) : ZMod p) * ((2 * (j + 1) : ℕ) : ZMod p)⁻¹) *
        ((1 - 2 * (j : ZMod p)) * binomHalfCoeff p j) := by ring
    _ = (1 - 2 * (j : ZMod p)) * binomHalfCoeff p j := by rw [mul_inv_cancel₀ hne, one_mul]

/-- The square of `binomSqrtStd p D` agrees with `1 + X` on all coefficients `k ≤ D`. -/
theorem binomSqrtStd_sq_coeff {p D : ℕ} [Fact p.Prime] (hp : 2 * D < p) :
    ∀ k ≤ D, ((binomSqrtStd p D) ^ 2).coeff k = ((1 + X : (ZMod p)[X])).coeff k := by
  let F := binomSqrtStd p D
  have hFcoeff : ∀ j, F.coeff j = if j ≤ D then binomHalfCoeff p j else 0 := fun j => by
    simp only [F, binomSqrtStd, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    by_cases hj : j ≤ D
    · rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro m _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · simp only [hj, ↓reduceIte]
      exact Finset.sum_eq_zero fun m hm => by
        have := Finset.mem_range.mp hm; simp [show j ≠ m by omega]
  -- Differential equation: `2 * (1 + X) * F' - F` vanishes on all degrees `< D`!
  have hODE_F : ∀ j < D, (2 * (1 + X) * derivative F - F).coeff j = 0 := fun j hj => by
    have hexp : 2 * (1 + X) * derivative F - F =
        2 * derivative F + 2 * (X * derivative F) - F := by ring
    rw [hexp, coeff_sub, coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_ofNat_mul,
      Polynomial.coeff_derivative, hFcoeff (j + 1), hFcoeff j]
    simp only [show j + 1 ≤ D by omega, show j ≤ D by omega, ↓reduceIte]
    have hrec := binomHalfCoeff_recurrence (p := p) (j := j) (by omega)
    cases j with
    | zero =>
      rw [Polynomial.coeff_X_mul_zero, mul_zero, add_zero]
      push_cast at hrec ⊢
      linear_combination hrec
    | succ j' =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, hFcoeff (j' + 1)]
      simp only [show j' + 1 ≤ D by omega, ↓reduceIte]
      push_cast at hrec ⊢
      linear_combination hrec
  -- Multiply by `F`: `H = F^2` satisfies `((1 + X) * H' - H).coeff j = 0` for all `j < D`!
  let H := F ^ 2
  have hODE_H : ∀ j < D, ((1 + X) * derivative H - H).coeff j = 0 := fun j hj => by
    have hHder : derivative H = 2 * F * derivative F := by
      simp only [H, sq, derivative_mul]; ring
    have hfac : (1 + X) * derivative H - H = F * (2 * (1 + X) * derivative F - F) := by
      rw [hHder]; simp only [H, sq]; ring
    rw [hfac, Polynomial.coeff_mul]
    exact Finset.sum_eq_zero fun x hx => by
      have hxsum : x.1 + x.2 = j := Finset.mem_antidiagonal.mp hx
      rw [hODE_F x.2 (by omega), mul_zero]
  -- Extract `H.coeff k` by strong induction on `k ≤ D`!
  have hH0 : H.coeff 0 = 1 := by
    simp [H, sq, Polynomial.mul_coeff_zero, hFcoeff 0, binomHalfCoeff]
  intro k hk
  induction k with
  | zero =>
    change H.coeff 0 = _
    rw [hH0, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
    simp
  | succ k' ih =>
    have hode := hODE_H k' (by omega)
    have hexp : (1 + X) * derivative H - H = derivative H + X * derivative H - H := by ring
    rw [hexp, coeff_sub, coeff_add, Polynomial.coeff_derivative] at hode
    cases k' with
    | zero =>
      rw [Polynomial.coeff_X_mul_zero, add_zero, hH0] at hode
      have hH1 : H.coeff 1 = 1 := by push_cast at hode; linear_combination hode
      change H.coeff 1 = _
      rw [hH1, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
      simp
    | succ k'' =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative] at hode
      have hprev : H.coeff (k'' + 1) = ((1 + X : (ZMod p)[X])).coeff (k'' + 1) := ih (by omega)
      have hne : ((k'' + 2 : ℕ) : ZMod p) ≠ 0 := zmod_natCast_ne_zero_of_lt (by omega) (by omega)
      have hterm0 : ((k'' + 2 : ℕ) : ZMod p) * H.coeff (k'' + 2) = 0 := by
        cases k'' with
        | zero =>
          push_cast at hode ⊢; linear_combination hode
        | succ m =>
          have hzero : H.coeff (m + 2) = 0 := by
            rw [hprev, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]; simp
          rw [hzero] at hode
          push_cast at hode ⊢; linear_combination hode
      have hcoeff0 : H.coeff (k'' + 2) = 0 := (mul_eq_zero.mp hterm0).resolve_left hne
      change H.coeff (k'' + 2) = _
      rw [hcoeff0, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
      simp

/-- For `Q` with `Q.coeff 0 = 0`, `(binomSqrtPoly p D Q)^2` agrees with `1 + Q` on all degrees
`≤ D`. -/
theorem binomSqrtPoly_sq_coeff {p D : ℕ} [Fact p.Prime] (hp : 2 * D < p)
    {Q : (ZMod p)[X]} (hQ0 : Q.coeff 0 = 0) :
    ∀ k ≤ D, ((binomSqrtPoly p D Q) ^ 2).coeff k = (1 + Q).coeff k := by
  by_cases hD0 : D = 0
  · subst hD0
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp [binomSqrtPoly, binomHalfCoeff, hQ0]
  have hcomp : binomSqrtPoly p D Q = (binomSqrtStd p D).comp Q := by
    simp only [binomSqrtPoly, binomSqrtStd, Polynomial.sum_comp, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.X_pow_comp]
  have hQpow : ∀ j k, k < j → (Q ^ j).coeff k = 0 := by
    intro j
    induction j with
    | zero => intro k hk; omega
    | succ j ih =>
      intro k hk
      rw [pow_succ, Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (Q ^ j).coeff a * Q.coeff b)]
      exact Finset.sum_eq_zero fun m hm => by
        have hmle : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        by_cases hmk : m = k
        · rw [hmk, Nat.sub_self, hQ0, mul_zero]
        · rw [ih m (by omega), zero_mul]
  intro k hk
  rw [hcomp, ← Polynomial.pow_comp]
  let H := (binomSqrtStd p D) ^ 2
  have hH_decomp : H =
    1 + X + ∑ m ∈ Finset.Ico (D + 1) (H.natDegree + 1), C (H.coeff m) * X ^ m := by
    ext m
    rw [Polynomial.coeff_add, Polynomial.finsetSum_coeff]
    by_cases hm : m ≤ D
    · have h0 : ∑ j ∈ Finset.Ico (D + 1) (H.natDegree + 1), (C (H.coeff j) * X ^ j).coeff m = 0 :=
        Finset.sum_eq_zero fun j hj => by
          rw [Polynomial.coeff_C_mul_X_pow]
          simp [show m ≠ j by have := (Finset.mem_Ico.mp hj).1; omega]
      rw [h0, add_zero]; exact binomSqrtStd_sq_coeff hp m hm
    · have h1X : ((1 + X : (ZMod p)[X])).coeff m = 0 := by
        cases m with
        | zero => omega
        | succ m' =>
          cases m' with
          | zero => omega
          | succ m'' => rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]; simp
      rw [h1X, zero_add]
      by_cases hdeg : m ≤ H.natDegree
      · rw [Finset.sum_eq_single m]
        · simp
        · intro j _ hne; rw [Polynomial.coeff_C_mul_X_pow]; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        symm
        exact Finset.sum_eq_zero fun j hj => by
          rw [Polynomial.coeff_C_mul_X_pow]
          simp [show m ≠ j by have := (Finset.mem_Ico.mp hj).2; omega]
  change (H.comp Q).coeff k = (1 + Q).coeff k
  rw [hH_decomp, Polynomial.add_comp, Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp,
    Polynomial.sum_comp, Polynomial.coeff_add, Polynomial.finsetSum_coeff]
  have hhi : ∑ m ∈ Finset.Ico (D + 1) (H.natDegree + 1),
      ((C (H.coeff m) * X ^ m).comp Q).coeff k = 0 :=
    Finset.sum_eq_zero fun m hm => by
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp, Polynomial.coeff_C_mul,
        hQpow m k (by have := (Finset.mem_Ico.mp hm).1; omega), mul_zero]
  rw [hhi, add_zero]

/-- Uniqueness of polynomial square roots with constant term `1` modulo `X^(D + 1)` over `ZMod p`
(`p` odd). -/
theorem poly_sqrt_unique_mod {p D : ℕ} [Fact p.Prime] (hp : 2 < p)
    {A B : (ZMod p)[X]} (hA0 : A.coeff 0 = 1) (hB0 : B.coeff 0 = 1)
    (hsq : ∀ k ≤ D, (A ^ 2).coeff k = (B ^ 2).coeff k) :
    ∀ k ≤ D, A.coeff k = B.coeff k := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    simpa using zmod_natCast_ne_zero_of_lt (p := p) (k := 2) (by omega) hp
  have hprod : ∀ k ≤ D, ((A - B) * (A + B)).coeff k = 0 := fun k hk => by
    rw [show (A - B) * (A + B) = A ^ 2 - B ^ 2 by ring, coeff_sub, hsq k hk, sub_self]
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    have h0 := hprod k hk
    rw [Polynomial.coeff_mul] at h0
    have hsing : ∑ x ∈ Finset.antidiagonal k, (A - B).coeff x.1 * (A + B).coeff x.2 =
        (A - B).coeff k * (A + B).coeff 0 := by
      rw [Finset.sum_eq_single (k, 0)]
      · intro x hx hne
        have hxsum : x.1 + x.2 = k := Finset.mem_antidiagonal.mp hx
        have hlt : x.1 < k := by
          rcases lt_or_eq_of_le (by omega : x.1 ≤ k) with hlt | heq
          · exact hlt
          · exact absurd (Prod.ext heq (by omega)) hne
        rw [coeff_sub, ih x.1 hlt (by omega), sub_self, zero_mul]
      · intro h; exact absurd (Finset.mem_antidiagonal.mpr (Nat.add_zero k)) h
    rw [hsing, coeff_sub, Polynomial.coeff_add, hA0, hB0] at h0
    have h2eq : (1 : ZMod p) + 1 = 2 := by ring
    rw [h2eq] at h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right h2ne)

/-- **Exact Pfaffian-square coefficient zero-test via `binomSqrtPoly`**:
if `f^2 = P` in `(ZMod p)[X]` (`2 * D < p`), and `2 * d0` is the minimum nonzero degree of `P`
with `c = P.coeff (2 * d0) ≠ 0`, then setting `Q = ∑_{j=1}^D (c⁻¹ * P.coeff (2*d0 + j)) X^j`,
`f.coeff k = 0` for all `k < d0`, and for every `d0 ≤ k ≤ D`,
`f.coeff k ≠ 0 ↔ (binomSqrtPoly p D Q).coeff (k - d0) ≠ 0`! -/
theorem pfaffian_coeff_ne_zero_iff_binomSqrt {p D d0 : ℕ} [Fact p.Prime] (hp : 2 * D < p)
    {f P : (ZMod p)[X]} (hsq : f ^ 2 = P)
    (hmin : ∀ m < 2 * d0, P.coeff m = 0) (hc : P.coeff (2 * d0) ≠ 0) :
    let c := P.coeff (2 * d0)
    let Q : (ZMod p)[X] :=
      ∑ j ∈ Finset.Ico 1 (D + 1), C (c⁻¹ * P.coeff (2 * d0 + j)) * X ^ j
    (∀ k < d0, f.coeff k = 0) ∧
    (∀ k ≤ D, d0 ≤ k → (f.coeff k ≠ 0 ↔ (binomSqrtPoly p D Q).coeff (k - d0) ≠ 0)) := by
  dsimp only
  set c := P.coeff (2 * d0)
  set Q : (ZMod p)[X] := ∑ j ∈ Finset.Ico 1 (D + 1), C (c⁻¹ * P.coeff (2 * d0 + j)) * X ^ j
  -- First show `f.coeff k = 0` for all `k < d0` by strong induction.
  have hf_low : ∀ k < d0, f.coeff k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have hP2k : (f ^ 2).coeff (2 * k) = 0 := by rw [hsq]; exact hmin (2 * k) (by omega)
      rw [sq, Polynomial.coeff_mul] at hP2k
      have hsingle : ∑ x ∈ Finset.antidiagonal (2 * k), f.coeff x.1 * f.coeff x.2 =
          f.coeff k * f.coeff k := by
        rw [Finset.sum_eq_single (k, k)]
        · intro x hx hne
          have hxsum : x.1 + x.2 = 2 * k := Finset.mem_antidiagonal.mp hx
          by_cases h1 : x.1 < k
          · rw [ih x.1 h1 (by omega), zero_mul]
          · have h2 : x.2 < k := by
              by_contra hge
              exact hne (Prod.ext (by omega) (by omega))
            rw [ih x.2 h2 (by omega), mul_zero]
        · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h
      rw [hsingle] at hP2k
      exact mul_self_eq_zero.mp hP2k
  -- Factor `f = X^d0 * g` where `g.coeff j = f.coeff (d0 + j)` and `g.coeff 0 ^ 2 = c ≠ 0`.
  let g : (ZMod p)[X] := ∑ j ∈ Finset.range (f.natDegree + 1), C (f.coeff (d0 + j)) * X ^ j
  have hg_coeff : ∀ j, g.coeff j = f.coeff (d0 + j) := fun j => by
    simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    by_cases hj : j ≤ f.natDegree
    · rw [Finset.sum_eq_single j]
      · simp
      · intro m _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      exact Finset.sum_eq_zero fun m hm => by
        have := Finset.mem_range.mp hm; simp [show j ≠ m by omega]
  have hf_eq : f = X ^ d0 * g := by
    ext m
    rw [Polynomial.coeff_X_pow_mul']
    split_ifs with h
    · rw [hg_coeff, show d0 + (m - d0) = m by omega]
    · exact hf_low m (by omega)
  have hg2_coeff : ∀ j, (g ^ 2).coeff j = P.coeff (2 * d0 + j) := fun j => by
    have h1 : P = X ^ (2 * d0) * g ^ 2 := by
      rw [← hsq, hf_eq]; ring
    rw [h1, Polynomial.coeff_X_pow_mul']
    simp
  have hg0_sq : g.coeff 0 * g.coeff 0 = c := by
    have := hg2_coeff 0
    simpa [sq, Polynomial.mul_coeff_zero, c] using this
  have hg0_ne : g.coeff 0 ≠ 0 := fun h => hc (by rw [← hg0_sq, h, zero_mul])
  let A : (ZMod p)[X] := C (g.coeff 0)⁻¹ * g
  have hA0 : A.coeff 0 = 1 := by
    simp [A, inv_mul_cancel₀ hg0_ne]
  have hQ0 : Q.coeff 0 = 0 := by
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    exact Finset.sum_eq_zero fun j hj => by
      have := (Finset.mem_Ico.mp hj).1; simp [show 0 ≠ j by omega]
  have hQ_coeff : ∀ j, 1 ≤ j → j ≤ D → Q.coeff j = c⁻¹ * P.coeff (2 * d0 + j) := fun j h1 h2 => by
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j]
    · simp
    · intro m _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_Ico.mpr ⟨h1, by omega⟩) h
  have hAsq : ∀ j ≤ D, (A ^ 2).coeff j = ((binomSqrtPoly p D Q) ^ 2).coeff j := fun j hj => by
    rw [binomSqrtPoly_sq_coeff hp hQ0 j hj]
    have hA2 : A ^ 2 = C c⁻¹ * g ^ 2 := by
      simp only [A, mul_pow, ← map_pow]
      have hinv : ((g.coeff 0)⁻¹) ^ 2 = c⁻¹ := by
        rw [sq, ← mul_inv, hg0_sq]
      rw [hinv]
    rw [hA2, Polynomial.coeff_C_mul, hg2_coeff j, Polynomial.coeff_add, Polynomial.coeff_one]
    cases j with
    | zero => simp [hQ0, inv_mul_cancel₀ hc, c]
    | succ j' => simp [hQ_coeff (j' + 1) (by omega) hj]
  have hB0 : (binomSqrtPoly p D Q).coeff 0 = 1 := by
    simp only [binomSqrtPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    rw [Finset.sum_eq_single 0]
    · simp [binomHalfCoeff]
    · intro m _ hm
      have hQm0 : (Q ^ m).coeff 0 = 0 := by
        cases m with
        | zero => exact absurd rfl hm
        | succ m' => rw [pow_succ, Polynomial.mul_coeff_zero, hQ0, mul_zero]
      rw [hQm0, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos D)) h
  refine ⟨hf_low, fun k hk hdk => ?_⟩
  by_cases hD0 : D = 0
  · have hk0 : k = 0 := by omega
    have hd0' : d0 = 0 := by omega
    subst hk0 hd0'
    simp only [Nat.sub_zero, hB0, ne_eq, one_ne_zero, not_false_eq_true, iff_true]
    simpa [hg_coeff 0] using hg0_ne
  · have hp2 : 2 < p := by omega
    have heq := poly_sqrt_unique_mod hp2 hA0 hB0 hAsq (k - d0) (by omega)
    have hAk : A.coeff (k - d0) = (g.coeff 0)⁻¹ * f.coeff k := by
      simp only [A, Polynomial.coeff_C_mul, hg_coeff, show d0 + (k - d0) = k by omega]
    rw [← heq, hAk]
    simp [hg0_ne]

/-- Coefficient `m ≤ D` of `binomSqrtPoly p D Q` equals entry `(m, 0)` of the scalar matrix sum
`∑ j : Fin (D + 1), binomHalfCoeff p j • (polyToeplitz D Q) ^ j.val`. -/
theorem binomSqrtPoly_coeff_eq_toeplitz (p D : ℕ) (Q : (ZMod p)[X]) (m : Fin (D + 1)) :
    (binomSqrtPoly p D Q).coeff m.val =
      (∑ j : Fin (D + 1), binomHalfCoeff p j.val • (polyToeplitz D Q) ^ j.val) m 0 := by
  rw [← polyToeplitz_apply_zero D (binomSqrtPoly p D Q) m]
  unfold binomSqrtPoly
  rw [← Fin.sum_univ_eq_sum_range]
  have hhom : polyToeplitz D (∑ j : Fin (D + 1), C (binomHalfCoeff p j.val) * Q ^ j.val) =
      ∑ j : Fin (D + 1), polyToeplitz D (C (binomHalfCoeff p j.val)) *
        (polyToeplitz D Q) ^ j.val := by
    change polyToeplitzHom D _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow]; rfl
  rw [hhom]
  have hC : ∀ a : ZMod p, ∀ M : Matrix (Fin (D + 1)) (Fin (D + 1)) (ZMod p),
      polyToeplitz D (C a) * M = a • M := fun a M => by
    have : polyToeplitz D (C a) = a • (1 : Matrix (Fin (D + 1)) (Fin (D + 1)) (ZMod p)) := by
      ext i j; simp only [polyToeplitz, Polynomial.coeff_C, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero]
      split_ifs <;> first | rfl | omega
    rw [this, Matrix.smul_mul, Matrix.one_mul]
  simp_rw [hC]

end BinomSqrt

/-! ### 4. Chebyshev Small-Prime Nonzero Witness -/

section ChebyshevPrime

/-- Explicit polynomial prime bound `B(m, D) = 2 * (m + D + 30)^4` guaranteed (by Erdős's
central-binomial factorization bound) to contain a prime `2 * D < p ≤ B(m, D)` not dividing any
nonzero `0 < v < 2^m`. -/
@[expose] def chebyshevPrimeBound (m D : ℕ) : ℕ :=
  2 * (m + D + 30) ^ 4

private theorem two_mul_pow4_add_one_le_two_pow : ∀ s : ℕ, 30 ≤ s → 2 * s ^ 4 + 1 ≤ 2 ^ s := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hstep : 2 * (n + 1) ^ 4 + 1 ≤ 2 * (2 * n ^ 4 + 1) := by
      have h1 : (n + 1) ^ 4 = n ^ 4 + 4 * n ^ 3 + 6 * n ^ 2 + 4 * n + 1 := by ring
      rw [h1]
      have hn2 : 30 * n ≤ n ^ 2 := by nlinarith
      have hn3 : 30 * n ^ 2 ≤ n ^ 3 := by nlinarith
      have hn4 : 30 * n ^ 3 ≤ n ^ 4 := by nlinarith
      nlinarith
    calc 2 * (n + 1) ^ 4 + 1 ≤ 2 * (2 * n ^ 4 + 1) := hstep
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (n + 1) := (pow_succ' 2 n).symm

/-- **Erdős–Chebyshev Small-Prime Witness**: for every `0 < v < 2^m` and threshold `D : ℕ`, there
exists a prime `p` with `2 * D < p ≤ chebyshevPrimeBound m D` that does not divide `v`. -/
theorem exists_prime_not_dvd_of_lt_two_pow {m D v : ℕ} (hv0 : 0 < v) (hvm : v < 2 ^ m) :
    ∃ p : ℕ, p.Prime ∧ 2 * D < p ∧ p ≤ chebyshevPrimeBound m D ∧ ¬ p ∣ v := by
  set s : ℕ := m + D + 30
  set k : ℕ := s ^ 4
  set B : ℕ := 2 * k
  have hs30 : 30 ≤ s := by omega
  have hBpos : 0 < B := by
    have : 0 < k := by positivity
    omega
  have h2k_le : B + 1 ≤ 2 ^ s := two_mul_pow4_add_one_le_two_pow s hs30
  -- Split `centralBinom k = ∏ p ∈ range (B + 1), p ^ v_p` at cutoff `L = 2 * s^2`.
  set L : ℕ := 2 * s ^ 2
  let S : Finset ℕ := (Finset.range (B + 1)).filter (fun p => p.Prime ∧ 2 * D < p)
  have hfact := Nat.prod_pow_factorization_centralBinom k
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range (B + 1)) (fun p => p ≤ L)] at hfact
  have hlo : (∏ p ∈ (Finset.range (B + 1)).filter (fun p => p ≤ L),
      p ^ (Nat.centralBinom k).factorization p) ≤ (2 ^ s) ^ (L + 1) := by
    have hcard : ((Finset.range (B + 1)).filter (fun p => p ≤ L)).card ≤ L + 1 := by
      have hsub : (Finset.range (B + 1)).filter (fun p => p ≤ L) ⊆ Finset.range (L + 1) :=
        fun p hp => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hp).2; omega)
      exact (Finset.card_le_card hsub).trans (by simp)
    calc (∏ p ∈ (Finset.range (B + 1)).filter (fun p => p ≤ L),
            p ^ (Nat.centralBinom k).factorization p)
        ≤ ∏ _p ∈ (Finset.range (B + 1)).filter (fun p => p ≤ L), 2 ^ s := by
          refine Finset.prod_le_prod fun p _ => ?_
          rw [Nat.centralBinom_eq_two_mul_choose]
          exact (Nat.pow_factorization_choose_le hBpos).trans (by omega)
      _ = (2 ^ s) ^ ((Finset.range (B + 1)).filter (fun p => p ≤ L)).card := by
          simp [Finset.prod_const]
      _ ≤ (2 ^ s) ^ (L + 1) := Nat.pow_le_pow_right (by positivity) hcard
  have hhi : (∏ p ∈ (Finset.range (B + 1)).filter (fun p => ¬ p ≤ L),
      p ^ (Nat.centralBinom k).factorization p) ≤ ∏ p ∈ S, p := by
    have hsub : (Finset.range (B + 1)).filter
        (fun p => ¬ p ≤ L ∧ (Nat.centralBinom k).factorization p ≠ 0) ⊆ S := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_range, S] at hp ⊢
      refine ⟨hp.1, ?_, ?_⟩
      · exact Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hp.2.2)
      · have hsD : D ≤ s := by omega
        have hs2 : s ≤ s ^ 2 := by nlinarith
        have hL : 2 * D ≤ L := by dsimp only [L]; omega
        omega
    have hfilt : (∏ p ∈ (Finset.range (B + 1)).filter (fun p => ¬ p ≤ L),
          p ^ (Nat.centralBinom k).factorization p) =
        ∏ p ∈ (Finset.range (B + 1)).filter
          (fun p => ¬ p ≤ L ∧ (Nat.centralBinom k).factorization p ≠ 0),
          p ^ (Nat.centralBinom k).factorization p := by
      symm
      refine Finset.prod_subset (fun p hp => by
        simp only [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩) fun p hp hnot => ?_
      simp only [Finset.mem_filter] at hp hnot
      have h0 : (Nat.centralBinom k).factorization p = 0 := by
        by_contra hne; exact hnot ⟨hp.1, hp.2, hne⟩
      rw [h0, pow_zero]
    rw [hfilt]
    calc (∏ p ∈ (Finset.range (B + 1)).filter
            (fun p => ¬ p ≤ L ∧ (Nat.centralBinom k).factorization p ≠ 0),
            p ^ (Nat.centralBinom k).factorization p)
        ≤ ∏ p ∈ (Finset.range (B + 1)).filter
            (fun p => ¬ p ≤ L ∧ (Nat.centralBinom k).factorization p ≠ 0), p := by
          refine Finset.prod_le_prod fun p hp => ?_
          simp only [Finset.mem_filter] at hp
          have hsq : B < p ^ 2 := by
            have hLsq : L ^ 2 = 4 * s ^ 4 := by dsimp only [L]; ring
            have hB_lt : B < L ^ 2 := by
              have hpos : 0 < s ^ 4 := by positivity
              dsimp only [B, k]; omega
            exact lt_of_lt_of_le hB_lt (Nat.pow_le_pow_left (by omega) 2)
          have hle1 : (Nat.centralBinom k).factorization p ≤ 1 := by
            rw [Nat.centralBinom_eq_two_mul_choose]
            exact Nat.factorization_choose_le_one hsq
          have heq1 : (Nat.centralBinom k).factorization p = 1 := by omega
          rw [heq1, pow_one]
      _ ≤ ∏ p ∈ S, p := by
          refine Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ => ?_
          exact (Finset.mem_filter.mp hp).2.1.one_le
  -- Combine `4^k ≤ (B + 1) * centralBinom k ≤ 2^s * (2^s)^(L + 1) * (∏ p ∈ S, p)`!
  have h4k := Nat.four_pow_le_two_mul_add_one_mul_centralBinom k
  have hprod_gt : 2 ^ m < ∏ p ∈ S, p := by
    have hpow : 2 ^ (2 * k) ≤ 2 ^ (s * (L + 2)) * ∏ p ∈ S, p := by
      have h4 : 4 ^ k = 2 ^ (2 * k) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      have hexp_eq : s + s * (L + 1) = s * (L + 2) := by ring
      calc 2 ^ (2 * k) = 4 ^ k := h4.symm
        _ ≤ (B + 1) * Nat.centralBinom k := h4k
        _ ≤ 2 ^ s * ((2 ^ s) ^ (L + 1) * ∏ p ∈ S, p) := by
            rw [← hfact]
            exact Nat.mul_le_mul h2k_le (Nat.mul_le_mul hlo hhi)
        _ = 2 ^ (s * (L + 2)) * ∏ p ∈ S, p := by
            rw [← mul_assoc, ← pow_mul, ← pow_add, hexp_eq]
    have hexp : m + s * (L + 2) < 2 * k := by
      have hs2 : 30 * s ≤ s ^ 2 := by nlinarith
      have hs3 : 30 * s ^ 2 ≤ s ^ 3 := by nlinarith
      have hs4 : 30 * s ^ 3 ≤ s ^ 4 := by nlinarith
      have hL2 : s * (L + 2) = 2 * s ^ 3 + 2 * s := by dsimp only [L]; ring
      have hms : m ≤ s := by omega
      dsimp only [k]
      nlinarith
    have hlt : 2 ^ (m + s * (L + 2)) < 2 ^ (2 * k) :=
      Nat.pow_lt_pow_right (by norm_num : 1 < 2) hexp
    have hmul_lt : 2 ^ (s * (L + 2)) * 2 ^ m < 2 ^ (s * (L + 2)) * ∏ p ∈ S, p := by
      rw [← pow_add, Nat.add_comm]
      exact lt_of_lt_of_le hlt hpow
    exact Nat.lt_of_mul_lt_mul_left hmul_lt
  -- Since `0 < v < 2^m < ∏ p ∈ S, p`, some `p ∈ S` fails to divide `v`!
  by_contra hall
  push Not at hall
  have hdvd_all : ∀ p ∈ S, p ∣ v := fun p hp => by
    have h1 := Finset.mem_filter.mp hp
    exact hall p h1.2.1 h1.2.2 (Nat.lt_succ_iff.mp (Finset.mem_range.mp h1.1))
  have hprod_dvd : (∏ p ∈ S, p) ∣ v := by
    have haux : ∀ (T : Finset ℕ), (∀ p ∈ T, p.Prime) → (∀ p ∈ T, p ∣ v) → (∏ p ∈ T, p) ∣ v := by
      intro T
      induction T using Finset.cons_induction with
      | empty => intro _ _; simp
      | cons a s ha ih =>
        intro hpr hd
        rw [Finset.prod_cons]
        have hapr : a.Prime := hpr a (Finset.mem_cons_self a s)
        have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
          Nat.Coprime.prod_right fun q hq =>
            (Nat.coprime_primes hapr (hpr q (Finset.mem_cons_of_mem hq))).mpr
              (fun heq => ha (heq ▸ hq))
        exact hcop.mul_dvd_of_dvd_of_dvd (hd a (Finset.mem_cons_self a s))
          (ih (fun p hp => hpr p (Finset.mem_cons_of_mem hp))
            (fun p hp => hd p (Finset.mem_cons_of_mem hp)))
    exact haux S (fun p hp => (Finset.mem_filter.mp hp).2.1) hdvd_all
  have hle := Nat.le_of_dvd hv0 hprod_dvd
  omega

end ChebyshevPrime

end Papers.arxiv_2512_09374


module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Mao, Anqi Dong, Ziqin He, Yidan Mei,
   Shenghan Mei, Can Chen, "Tensor-based homogeneous polynomial dynamical system analysis from
   data", arXiv:2503.17774 (arXiv:2503.17774v1), https://arxiv.org/abs/2503.17774. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.UnitarySVD
public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.Rank

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Tensor Algebra Preliminaries, TTD Representations, and HPDS Drift Maps

This module develops the ordered Kronecker and Khatri–Rao matrix products, symmetric and almost
symmetric real tensors, mode-vector contractions and homogeneous polynomial dynamical system (HPDS)
multilinear/drift maps, tensor vectorization and matricization, and tensor train decomposition (TTD)
representations with optimal TT-rank existence and storage complexity estimates, formalized under
standard Lean axioms. Hierarchical Tucker decompositions (HTD) and HTD-based HPDS representations
live in `Papers/arxiv_2503_17774/PreliminariesHTD.lean`.

## Main declarations

* `Papers.arxiv_2503_17774.finMulEquiv`, `Papers.arxiv_2503_17774.kroneckerMat`,
  `Papers.arxiv_2503_17774.kroneckerVec`, `Papers.arxiv_2503_17774.kroneckerVecPow`,
  `Papers.arxiv_2503_17774.kroneckerVecList`, `Papers.arxiv_2503_17774.khatriRao`,
  `Papers.arxiv_2503_17774.khatriRaoPow`: lexicographic Kronecker and Khatri–Rao products.
* `Papers.arxiv_2503_17774.OrderTensor`, `Papers.arxiv_2503_17774.CubicOrderTensor`,
  `Papers.arxiv_2503_17774.IsSymmetricTensor`, `Papers.arxiv_2503_17774.IsAlmostSymmetric`,
  `Papers.arxiv_2503_17774.tensorModeVecProd`, `Papers.arxiv_2503_17774.tensorAllModeVecProd`,
  `Papers.arxiv_2503_17774.tensorHomogeneousPoly`, `Papers.arxiv_2503_17774.hpdsMultilinear`,
  `Papers.arxiv_2503_17774.hpdsDrift`: multiway tensors, symmetry, and HPDS drift evaluations.
* `Papers.arxiv_2503_17774.psiIndex`, `Papers.arxiv_2503_17774.psiEquiv`,
  `Papers.arxiv_2503_17774.cubicPsiEquiv`, `Papers.arxiv_2503_17774.tensorVec`,
  `Papers.arxiv_2503_17774.tensorMatricize`, `Papers.arxiv_2503_17774.modeMatricize`,
  `Papers.arxiv_2503_17774.lastModeMatricize`,
  `Papers.arxiv_2503_17774.lastModeMatricizeEquiv`: tensor vectorization and matricization.
* `Papers.arxiv_2503_17774.ExactTTD`, `Papers.arxiv_2503_17774.optimalTTRanks`,
  `Papers.arxiv_2503_17774.exists_exactTTD_optimalRanks`,
  `Papers.arxiv_2503_17774.ttdMultilinearEval`, `Papers.arxiv_2503_17774.ttdHpdsDrift`,
  `Papers.arxiv_2503_17774.ttdStorageCount_le`: TTD existence, HPDS drift equivalence, and
  storage bounds.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2503.17774v1`), Section 2 and Section 3.2
(`\label{eq:ttdhpds}`, Remark 3.3).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_17774

open scoped Kronecker Matrix

/-! ### 1. Ordered Kronecker and Khatri–Rao products -/

/-- Row-major (lexicographic) bijection `Fin n × Fin s ≃ Fin (n * s)` sending `(i, p)` to
`i * s + p`, so the left index varies slowest and the right index varies fastest. -/
def finMulEquiv (n s : ℕ) : Fin n × Fin s ≃ Fin (n * s) :=
  finProdFinEquiv

/-- Definitional expansion of `finMulEquiv`. -/
theorem finMulEquiv_def (n s : ℕ) : finMulEquiv n s = finProdFinEquiv := rfl

@[simp, grind =]
theorem val_finMulEquiv (n s : ℕ) (i : Fin n) (p : Fin s) :
    (finMulEquiv n s (i, p) : ℕ) = i.1 * s + p.1 := by
  simp [finMulEquiv, finProdFinEquiv]; ring

/-- Inverse coordinate formula `(x / s, x % s)` for `finMulEquiv`. -/
theorem finMulEquiv_symm_apply (n s : ℕ) (x : Fin (n * s)) :
    (finMulEquiv n s).symm x = (x.divNat, x.modNat) := rfl

/-- Ordered Kronecker product `A ⊗ B` of sizes `(n * s) × (m * r)` whose `(i, j)`-th `s × r`
block is `A i j • B`. -/
def kroneckerMat {n m s r : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (B : Matrix (Fin s) (Fin r) ℝ) :
    Matrix (Fin (n * s)) (Fin (m * r)) ℝ :=
  (A ⊗ₖ B).submatrix (finMulEquiv n s).symm (finMulEquiv m r).symm

/-- Definitional expansion of `kroneckerMat`. -/
theorem kroneckerMat_def {n m s r : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (B : Matrix (Fin s) (Fin r) ℝ) :
    kroneckerMat A B = (A ⊗ₖ B).submatrix (finMulEquiv n s).symm (finMulEquiv m r).symm := rfl

@[simp, grind =]
theorem kroneckerMat_finMulEquiv {n m s r : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (B : Matrix (Fin s) (Fin r) ℝ) (i : Fin n) (p : Fin s) (j : Fin m) (q : Fin r) :
    kroneckerMat A B (finMulEquiv n s (i, p)) (finMulEquiv m r (j, q)) = A i j * B p q := by
  simp [kroneckerMat]

theorem kroneckerMat_apply {n m s r : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (B : Matrix (Fin s) (Fin r) ℝ) (u : Fin (n * s)) (v : Fin (m * r)) :
    kroneckerMat A B u v =
      A ((finMulEquiv n s).symm u).1 ((finMulEquiv m r).symm v).1 *
        B ((finMulEquiv n s).symm u).2 ((finMulEquiv m r).symm v).2 := rfl

/-- Mixed-product property `(A ⊗ B) * (C ⊗ D) = (A * C) ⊗ (B * D)` for `kroneckerMat`. -/
theorem kroneckerMat_mul {n m k s r l : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (B : Matrix (Fin s) (Fin r) ℝ) (C : Matrix (Fin m) (Fin k) ℝ)
    (D : Matrix (Fin r) (Fin l) ℝ) :
    kroneckerMat A B * kroneckerMat C D = kroneckerMat (A * C) (B * D) := by
  simp only [kroneckerMat, Matrix.submatrix_mul_equiv, Matrix.mul_kronecker_mul]

/-- Transpose compatibility `(A ⊗ B)ᵀ = Aᵀ ⊗ Bᵀ` for `kroneckerMat`. -/
@[simp, grind =]
theorem transpose_kroneckerMat {n m s r : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (B : Matrix (Fin s) (Fin r) ℝ) :
    (kroneckerMat A B)ᵀ = kroneckerMat Aᵀ Bᵀ := by
  ext u v; simp [kroneckerMat]

/-- Identity preservation `1 ⊗ 1 = 1` for `kroneckerMat`. -/
@[simp, grind =]
theorem kroneckerMat_one (n s : ℕ) :
    kroneckerMat (1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin s) (Fin s) ℝ) = 1 := by
  ext u v; simp [kroneckerMat, Matrix.one_apply]

/-- Rank multiplicativity `(kroneckerMat A B).rank = A.rank * B.rank`. -/
@[simp, grind =]
theorem rank_kroneckerMat {n m s r : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (B : Matrix (Fin s) (Fin r) ℝ) :
    (kroneckerMat A B).rank = A.rank * B.rank := by
  rw [kroneckerMat, Matrix.rank_submatrix, Matrix.rank_kronecker]

/-- Orthonormal columns are preserved under `kroneckerMat`. -/
theorem isOrthonormalCols_kroneckerMat {n m s r : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {B : Matrix (Fin s) (Fin r) ℝ} (hA : A.IsOrthonormalCols) (hB : B.IsOrthonormalCols) :
    (kroneckerMat A B).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff, transpose_kroneckerMat, kroneckerMat_mul,
    Matrix.isOrthonormalCols_iff.mp hA, Matrix.isOrthonormalCols_iff.mp hB, kroneckerMat_one]

/-- Binary Kronecker product of vectors `x : Fin n → ℝ` and `y : Fin s → ℝ` via `finMulEquiv`. -/
def kroneckerVec {n s : ℕ} (x : Fin n → ℝ) (y : Fin s → ℝ) : Fin (n * s) → ℝ :=
  fun u ↦ x ((finMulEquiv n s).symm u).1 * y ((finMulEquiv n s).symm u).2

/-- Definitional expansion of `kroneckerVec`. -/
theorem kroneckerVec_def {n s : ℕ} (x : Fin n → ℝ) (y : Fin s → ℝ) :
    kroneckerVec x y =
      fun u ↦ x ((finMulEquiv n s).symm u).1 * y ((finMulEquiv n s).symm u).2 := rfl

@[simp, grind =]
theorem kroneckerVec_finMulEquiv {n s : ℕ} (x : Fin n → ℝ) (y : Fin s → ℝ)
    (i : Fin n) (p : Fin s) :
    kroneckerVec x y (finMulEquiv n s (i, p)) = x i * y p := by
  simp [kroneckerVec]

/-- Viewing `x : Fin n → ℝ` as an `n × 1` column matrix `Matrix.of fun i _ ↦ x i` agrees with
`kroneckerMat` under `kroneckerVec`. -/
theorem colMat_kroneckerMat_eq_kroneckerVec {n s : ℕ} (x : Fin n → ℝ) (y : Fin s → ℝ) :
    kroneckerMat (Matrix.of fun i (_ : Fin 1) ↦ x i) (Matrix.of fun p (_ : Fin 1) ↦ y p) =
      (Matrix.of fun u (_ : Fin 1) ↦ kroneckerVec x y u).submatrix id
        (fun _ : Fin (1 * 1) ↦ (0 : Fin 1)) := by
  ext u j
  obtain ⟨⟨i, p⟩, rfl⟩ := (finMulEquiv n s).surjective u
  obtain ⟨⟨a, b⟩, rfl⟩ := (finMulEquiv 1 1).surjective j
  fin_cases a; fin_cases b
  rw [kroneckerMat_finMulEquiv]
  simp

/-- Viewing `x : Fin n → ℝ` as a `1 × n` row matrix `xᵀ` satisfies
`kroneckerMat (xᵀ * A) (yᵀ * B) = (x ⊗ y)ᵀ * kroneckerMat A B`. -/
theorem rowMat_mul_kroneckerMat {n r₁ s r₂ : ℕ} (x : Fin n → ℝ) (A : Matrix (Fin n) (Fin r₁) ℝ)
    (y : Fin s → ℝ) (B : Matrix (Fin s) (Fin r₂) ℝ) :
    (kroneckerMat ((Matrix.of fun (_ : Fin 1) i ↦ x i) * A)
        ((Matrix.of fun (_ : Fin 1) p ↦ y p) * B)).submatrix
        (finCongr (Nat.one_mul 1).symm) id =
      (Matrix.of fun (_ : Fin 1) u ↦ kroneckerVec x y u) * kroneckerMat A B := by
  ext a v
  have ha : a = 0 := Subsingleton.elim a 0
  subst ha
  obtain ⟨⟨c₁, c₂⟩, rfl⟩ := (finMulEquiv r₁ r₂).surjective v
  have h00 : finCongr (Nat.one_mul 1).symm (0 : Fin 1) = finMulEquiv 1 1 (0, 0) := by ext; simp
  rw [Matrix.submatrix_apply, id_eq, h00, kroneckerMat_finMulEquiv, Matrix.mul_apply,
    Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul_sum, ← (finMulEquiv n s).sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Matrix.of_apply, kroneckerVec_finMulEquiv, kroneckerMat_finMulEquiv]
  ring

/-- Mixed matrix-vector product `(A ⊗ B) *ᵥ (x ⊗ y) = (A *ᵥ x) ⊗ (B *ᵥ y)`. -/
theorem kroneckerMat_mulVec_kroneckerVec {n m s r : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (B : Matrix (Fin s) (Fin r) ℝ) (x : Fin m → ℝ) (y : Fin r → ℝ) :
    kroneckerMat A B *ᵥ kroneckerVec x y = kroneckerVec (A *ᵥ x) (B *ᵥ y) := by
  ext u
  obtain ⟨⟨i, p⟩, rfl⟩ := (finMulEquiv n s).surjective u
  rw [kroneckerVec_finMulEquiv]
  simp only [Matrix.mulVec, dotProduct]
  rw [← (finMulEquiv m r).sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [kroneckerMat_finMulEquiv, kroneckerVec_finMulEquiv]
  ring

/-- Iterated Kronecker vector power `x^{[p]} = x ⊗ ⋯ ⊗ x` in `ℝ^{n^p}`. -/
def kroneckerVecPow {n : ℕ} (x : Fin n → ℝ) : (p : ℕ) → Fin (n ^ p) → ℝ
  | 0 => fun _ ↦ 1
  | p + 1 => fun u ↦
      kroneckerVec x (kroneckerVecPow x p)
        (Fin.cast ((Nat.pow_succ n p).trans (Nat.mul_comm (n ^ p) n)) u)

@[simp, grind =]
theorem kroneckerVecPow_zero {n : ℕ} (x : Fin n → ℝ) (u : Fin (n ^ 0)) :
    kroneckerVecPow x 0 u = 1 := rfl

@[simp, grind =]
theorem kroneckerVecPow_succ {n : ℕ} (x : Fin n → ℝ) (p : ℕ) (u : Fin (n ^ (p + 1))) :
    kroneckerVecPow x (p + 1) u =
      kroneckerVec x (kroneckerVecPow x p)
        (Fin.cast ((Nat.pow_succ n p).trans (Nat.mul_comm (n ^ p) n)) u) := rfl

/-- Reverse-ordered Kronecker product `v (d - 1) ⊗ ⋯ ⊗ v 0` of a `d`-tuple of vectors in `ℝ^n`,
aligned so `v 0` varies fastest (stride `1`) and `v (d - 1)` varies slowest. -/
def kroneckerVecList {n : ℕ} : {d : ℕ} → (Fin d → Fin n → ℝ) → Fin (n ^ d) → ℝ
  | 0, _ => fun _ ↦ 1
  | d + 1, v => fun u ↦
      kroneckerVec (v (Fin.last d)) (kroneckerVecList (fun p : Fin d ↦ v p.castSucc))
        (Fin.cast ((Nat.pow_succ n d).trans (Nat.mul_comm (n ^ d) n)) u)

@[simp, grind =]
theorem kroneckerVecList_zero {n : ℕ} (v : Fin 0 → Fin n → ℝ) (u : Fin (n ^ 0)) :
    kroneckerVecList v u = 1 := rfl

@[simp, grind =]
theorem kroneckerVecList_succ {n d : ℕ} (v : Fin (d + 1) → Fin n → ℝ) (u : Fin (n ^ (d + 1))) :
    kroneckerVecList v u =
      kroneckerVec (v (Fin.last d)) (kroneckerVecList (fun p : Fin d ↦ v p.castSucc))
        (Fin.cast ((Nat.pow_succ n d).trans (Nat.mul_comm (n ^ d) n)) u) := rfl

/-- For a constant vector family `fun _ ↦ x`, `kroneckerVecList` equals `kroneckerVecPow x d`. -/
theorem kroneckerVecList_const {n d : ℕ} (x : Fin n → ℝ) :
    kroneckerVecList (fun _ : Fin d ↦ x) = kroneckerVecPow x d := by
  induction d with
  | zero => rfl
  | succ d ih => ext u; simp [ih]

/-- Khatri–Rao (columnwise Kronecker) product `A ⊙ B` of matrices with a common column index. -/
def khatriRao {n m s : ℕ} (A : Matrix (Fin n) (Fin s) ℝ) (B : Matrix (Fin m) (Fin s) ℝ) :
    Matrix (Fin (n * m)) (Fin s) ℝ :=
  Matrix.of fun u j ↦ kroneckerVec (fun i ↦ A i j) (fun k ↦ B k j) u

/-- Definitional expansion of `khatriRao`. -/
theorem khatriRao_def {n m s : ℕ} (A : Matrix (Fin n) (Fin s) ℝ)
    (B : Matrix (Fin m) (Fin s) ℝ) :
    khatriRao A B = Matrix.of fun u j ↦ kroneckerVec (fun i ↦ A i j) (fun k ↦ B k j) u := rfl

@[simp, grind =]
theorem khatriRao_apply {n m s : ℕ} (A : Matrix (Fin n) (Fin s) ℝ)
    (B : Matrix (Fin m) (Fin s) ℝ) (u : Fin (n * m)) (j : Fin s) :
    khatriRao A B u j = kroneckerVec (fun i ↦ A i j) (fun k ↦ B k j) u := rfl

@[grind =]
theorem khatriRao_finMulEquiv {n m s : ℕ} (A : Matrix (Fin n) (Fin s) ℝ)
    (B : Matrix (Fin m) (Fin s) ℝ) (i : Fin n) (k : Fin m) (j : Fin s) :
    khatriRao A B (finMulEquiv n m (i, k)) j = A i j * B k j := by
  simp [khatriRao]

/-- Iterated Khatri–Rao power `X₀ ⊙ ⋯ ⊙ X₀` (`p` factors), whose `t`-th column is the `p`-th
Kronecker power `(X₀ · t)^{[p]}`. -/
def khatriRaoPow {n T : ℕ} (X₀ : Matrix (Fin n) (Fin T) ℝ) (p : ℕ) :
    Matrix (Fin (n ^ p)) (Fin T) ℝ :=
  Matrix.of fun u t ↦ kroneckerVecPow (fun i ↦ X₀ i t) p u

/-- Definitional expansion of `khatriRaoPow`. -/
theorem khatriRaoPow_def {n T : ℕ} (X₀ : Matrix (Fin n) (Fin T) ℝ) (p : ℕ) :
    khatriRaoPow X₀ p = Matrix.of fun u t ↦ kroneckerVecPow (fun i ↦ X₀ i t) p u := rfl

@[simp, grind =]
theorem khatriRaoPow_apply {n T : ℕ} (X₀ : Matrix (Fin n) (Fin T) ℝ) (p : ℕ)
    (u : Fin (n ^ p)) (t : Fin T) :
    khatriRaoPow X₀ p u t = kroneckerVecPow (fun i ↦ X₀ i t) p u := rfl

/-- Step recurrence relating `khatriRaoPow X₀ (p + 1)` to `khatriRao X₀ (khatriRaoPow X₀ p)`. -/
theorem khatriRaoPow_succ_eq_khatriRao {n T : ℕ} (X₀ : Matrix (Fin n) (Fin T) ℝ) (p : ℕ) :
    khatriRaoPow X₀ (p + 1) =
      (khatriRao X₀ (khatriRaoPow X₀ p)).submatrix
        (finCongr ((Nat.pow_succ n p).trans (Nat.mul_comm (n ^ p) n))) id := by
  ext u t; rfl

/-! ### 2. Tensors, symmetry, almost symmetry, and mode products -/

/-- Heterogeneous `k`-th order real tensor with mode dimensions `n : Fin k → ℕ`. -/
abbrev OrderTensor (k : ℕ) (n : Fin k → ℕ) : Type := ((p : Fin k) → Fin (n p)) → ℝ

/-- Cubical `k`-th order real tensor with uniform mode dimension `n`. -/
abbrev CubicOrderTensor (k n : ℕ) : Type := (Fin k → Fin n) → ℝ

/-- A cubical `k`-th order tensor is symmetric if its entries are invariant under every
permutation of its `k` mode indices. -/
def IsSymmetricTensor {k n : ℕ} (𝒜 : CubicOrderTensor k n) : Prop :=
  ∀ (σ : Equiv.Perm (Fin k)) (idx : Fin k → Fin n), 𝒜 (idx ∘ σ) = 𝒜 idx

/-- Definitional expansion of `IsSymmetricTensor`. -/
theorem isSymmetricTensor_def {k n : ℕ} (𝒜 : CubicOrderTensor k n) :
    IsSymmetricTensor 𝒜 ↔
      ∀ (σ : Equiv.Perm (Fin k)) (idx : Fin k → Fin n), 𝒜 (idx ∘ σ) = 𝒜 idx := Iff.rfl

@[simp, grind =]
theorem isSymmetricTensor_iff {k n : ℕ} {𝒜 : CubicOrderTensor k n} :
    IsSymmetricTensor 𝒜 ↔
      ∀ (σ : Equiv.Perm (Fin k)) (idx : Fin k → Fin n), 𝒜 (idx ∘ σ) = 𝒜 idx := Iff.rfl

/-- A `(d + 1)`-th order cubical tensor is almost symmetric if its entries are invariant under
every permutation of the first `d` mode indices while holding the last mode index fixed. -/
def IsAlmostSymmetric {d n : ℕ} (𝒜 : CubicOrderTensor (d + 1) n) : Prop :=
  ∀ (σ : Equiv.Perm (Fin d)) (idx : Fin d → Fin n) (i : Fin n),
    𝒜 (Fin.snoc (idx ∘ σ) i) = 𝒜 (Fin.snoc idx i)

/-- Definitional expansion of `IsAlmostSymmetric`. -/
theorem isAlmostSymmetric_def {d n : ℕ} (𝒜 : CubicOrderTensor (d + 1) n) :
    IsAlmostSymmetric 𝒜 ↔
      ∀ (σ : Equiv.Perm (Fin d)) (idx : Fin d → Fin n) (i : Fin n),
        𝒜 (Fin.snoc (idx ∘ σ) i) = 𝒜 (Fin.snoc idx i) := Iff.rfl

@[simp, grind =]
theorem isAlmostSymmetric_iff {d n : ℕ} {𝒜 : CubicOrderTensor (d + 1) n} :
    IsAlmostSymmetric 𝒜 ↔
      ∀ (σ : Equiv.Perm (Fin d)) (idx : Fin d → Fin n) (i : Fin n),
        𝒜 (Fin.snoc (idx ∘ σ) i) = 𝒜 (Fin.snoc idx i) := Iff.rfl

/-- Every symmetric `(d + 1)`-th order cubical tensor is almost symmetric. -/
theorem IsSymmetricTensor.isAlmostSymmetric {d n : ℕ} {𝒜 : CubicOrderTensor (d + 1) n}
    (h𝒜 : IsSymmetricTensor 𝒜) : IsAlmostSymmetric 𝒜 := by
  intro σ idx i
  let τ : Equiv.Perm (Fin (d + 1)) :=
    { toFun := Fin.lastCases (Fin.last d) (fun p ↦ (σ p).castSucc)
      invFun := Fin.lastCases (Fin.last d) (fun p ↦ (σ.symm p).castSucc)
      left_inv := Fin.lastCases (by simp) (fun p ↦ by simp)
      right_inv := Fin.lastCases (by simp) (fun p ↦ by simp) }
  have hcomp : Fin.snoc (idx ∘ σ) i = Fin.snoc idx i ∘ τ := by
    funext q
    refine Fin.lastCases ?_ (fun p ↦ ?_) q <;> simp [τ]
  rw [hcomp, h𝒜 τ (Fin.snoc idx i)]

/-- Explicit six-permutation `S_3` characterization of almost symmetry for fourth-order cubical
tensors `𝒜 : CubicOrderTensor 4 n`. -/
theorem isAlmostSymmetric_four_iff {n : ℕ} (𝒜 : CubicOrderTensor 4 n) :
    IsAlmostSymmetric 𝒜 ↔
      ∀ j₁ j₂ j₃ j₄ : Fin n,
        𝒜 ![j₁, j₃, j₂, j₄] = 𝒜 ![j₁, j₂, j₃, j₄] ∧
        𝒜 ![j₂, j₁, j₃, j₄] = 𝒜 ![j₁, j₂, j₃, j₄] ∧
        𝒜 ![j₂, j₃, j₁, j₄] = 𝒜 ![j₁, j₂, j₃, j₄] ∧
        𝒜 ![j₃, j₁, j₂, j₄] = 𝒜 ![j₁, j₂, j₃, j₄] ∧
        𝒜 ![j₃, j₂, j₁, j₄] = 𝒜 ![j₁, j₂, j₃, j₄] := by
  have hsnoc : ∀ a b c d : Fin n, Fin.snoc ![a, b, c] d = (![a, b, c, d] : Fin 4 → Fin n) := by
    intro a b c d; funext q; fin_cases q <;> rfl
  refine ⟨fun h j₁ j₂ j₃ j₄ ↦ ?_, fun h σ idx i ↦ ?_⟩
  · have happ : ∀ σ : Equiv.Perm (Fin 3),
        𝒜 ![![j₁, j₂, j₃] (σ 0), ![j₁, j₂, j₃] (σ 1), ![j₁, j₂, j₃] (σ 2), j₄] =
          𝒜 ![j₁, j₂, j₃, j₄] := fun σ ↦ by
      have heq : (![![j₁, j₂, j₃] (σ 0), ![j₁, j₂, j₃] (σ 1), ![j₁, j₂, j₃] (σ 2)] :
          Fin 3 → Fin n) = ![j₁, j₂, j₃] ∘ σ := by funext p; fin_cases p <;> rfl
      rw [← hsnoc, ← hsnoc j₁ j₂ j₃ j₄, heq]
      exact h σ ![j₁, j₂, j₃] j₄
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · convert happ (Equiv.swap 1 2) using 2
      funext q; fin_cases q <;>
        simp [Equiv.swap_apply_def]
    · convert happ (Equiv.swap 0 1) using 2
      funext q; fin_cases q <;>
        simp [Equiv.swap_apply_def]
    · convert happ (Equiv.swap 0 1 * Equiv.swap 1 2) using 2
      funext q; fin_cases q <;>
        simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    · convert happ (Equiv.swap 1 2 * Equiv.swap 0 1) using 2
      funext q; fin_cases q <;>
        simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    · convert happ (Equiv.swap 0 2) using 2
      funext q; fin_cases q <;>
        simp [Equiv.swap_apply_def]
  · obtain ⟨h132, h213, h231, h312, h321⟩ := h (idx 0) (idx 1) (idx 2) i
    have hidx : idx = ![idx 0, idx 1, idx 2] := by funext p; fin_cases p <;> rfl
    have hperm : idx ∘ σ = ![idx (σ 0), idx (σ 1), idx (σ 2)] := by funext p; fin_cases p <;> rfl
    rw [hperm, hsnoc, hidx, hsnoc]
    have hinj := σ.injective
    rcases h0 : σ 0 with ⟨v0, hv0⟩
    rcases h1 : σ 1 with ⟨v1, hv1⟩
    rcases h2 : σ 2 with ⟨v2, hv2⟩
    have hne01 : v0 ≠ v1 := fun heq ↦ by
      have : σ 0 = σ 1 := by rw [h0, h1]; exact Fin.ext heq
      exact absurd (hinj this) (by decide)
    have hne02 : v0 ≠ v2 := fun heq ↦ by
      have : σ 0 = σ 2 := by rw [h0, h2]; exact Fin.ext heq
      exact absurd (hinj this) (by decide)
    have hne12 : v1 ≠ v2 := fun heq ↦ by
      have : σ 1 = σ 2 := by rw [h1, h2]; exact Fin.ext heq
      exact absurd (hinj this) (by decide)
    interval_cases v0 <;> interval_cases v1 <;> interval_cases v2
    all_goals try contradiction
    · exact rfl
    · exact h132
    · exact h213
    · exact h231
    · exact h312
    · exact h321

/-- Mode-`p` tensor-vector contraction `𝒜 ×_p v`, summing along mode `p` to yield a `k`-th order
tensor on the remaining modes `n ∘ p.succAbove`. -/
def tensorModeVecProd {k : ℕ} {n : Fin (k + 1) → ℕ} (𝒜 : OrderTensor (k + 1) n)
    (p : Fin (k + 1)) (v : Fin (n p) → ℝ) : OrderTensor k (n ∘ p.succAbove) :=
  fun idx ↦ ∑ jp : Fin (n p), 𝒜 (p.insertNth jp idx) * v jp

/-- Definitional expansion of `tensorModeVecProd`. -/
theorem tensorModeVecProd_def {k : ℕ} {n : Fin (k + 1) → ℕ} (𝒜 : OrderTensor (k + 1) n)
    (p : Fin (k + 1)) (v : Fin (n p) → ℝ) :
    tensorModeVecProd 𝒜 p v = fun idx ↦ ∑ jp : Fin (n p), 𝒜 (p.insertNth jp idx) * v jp := rfl

@[simp, grind =]
theorem tensorModeVecProd_apply {k : ℕ} {n : Fin (k + 1) → ℕ} (𝒜 : OrderTensor (k + 1) n)
    (p : Fin (k + 1)) (v : Fin (n p) → ℝ) (idx : (q : Fin k) → Fin ((n ∘ p.succAbove) q)) :
    tensorModeVecProd 𝒜 p v idx = ∑ jp : Fin (n p), 𝒜 (p.insertNth jp idx) * v jp := rfl

/-- All-mode multilinear scalar contraction `𝒜 ×_1 v_1 ×_2 ⋯ ×_k v_k ∈ ℝ`. -/
def tensorAllModeVecProd {k : ℕ} {n : Fin k → ℕ} (𝒜 : OrderTensor k n)
    (v : (p : Fin k) → Fin (n p) → ℝ) : ℝ :=
  ∑ idx : (p : Fin k) → Fin (n p), 𝒜 idx * ∏ p : Fin k, v p (idx p)

/-- Definitional expansion of `tensorAllModeVecProd`. -/
theorem tensorAllModeVecProd_def {k : ℕ} {n : Fin k → ℕ} (𝒜 : OrderTensor k n)
    (v : (p : Fin k) → Fin (n p) → ℝ) :
    tensorAllModeVecProd 𝒜 v =
      ∑ idx : (p : Fin k) → Fin (n p), 𝒜 idx * ∏ p : Fin k, v p (idx p) := rfl

/-- Sequential mode-0 contraction peels off the first mode of `tensorAllModeVecProd`. -/
theorem tensorAllModeVecProd_succ_eq_tensorModeVecProd {k : ℕ} {n : Fin (k + 1) → ℕ}
    (𝒜 : OrderTensor (k + 1) n) (v : (p : Fin (k + 1)) → Fin (n p) → ℝ) :
    tensorAllModeVecProd 𝒜 v =
      tensorAllModeVecProd (tensorModeVecProd 𝒜 0 (v 0)) (fun q ↦ v q.succ) := by
  simp only [tensorAllModeVecProd, tensorModeVecProd_apply, Finset.sum_mul]
  rw [Finset.sum_comm, ← (Fin.insertNthEquiv (fun p ↦ Fin (n p)) 0).sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j₀ _ ↦ Finset.sum_congr rfl fun idx _ ↦ ?_
  let f : (p : Fin (k + 1)) → Fin (n p) :=
    Fin.insertNth (α := fun p ↦ Fin (n p)) 0 j₀ idx
  have hin : Fin.insertNthEquiv (fun p ↦ Fin (n p)) 0 (j₀, idx) = f := rfl
  have hf0 : f 0 = j₀ := Fin.insertNth_apply_same (α := fun p ↦ Fin (n p)) 0 j₀ idx
  have hfs : ∀ q : Fin k, f q.succ = idx q := fun q ↦ by
    change Fin.insertNth (α := fun p ↦ Fin (n p)) 0 j₀ idx ((0 : Fin (k + 1)).succAbove q) = idx q
    exact Fin.insertNth_apply_succAbove (α := fun p ↦ Fin (n p)) 0 j₀ idx q
  rw [hin, Fin.prod_univ_succ, hf0]
  simp_rw [hfs]
  ring

/-- Homogeneous scalar polynomial `𝒜 v^k = 𝒜 ×_1 v ×_2 ⋯ ×_k v` associated with a cubical tensor
`𝒜 : CubicOrderTensor k n`. -/
def tensorHomogeneousPoly {k n : ℕ} (𝒜 : CubicOrderTensor k n) (v : Fin n → ℝ) : ℝ :=
  tensorAllModeVecProd 𝒜 (fun _ ↦ v)

/-- Definitional expansion of `tensorHomogeneousPoly`. -/
theorem tensorHomogeneousPoly_def {k n : ℕ} (𝒜 : CubicOrderTensor k n) (v : Fin n → ℝ) :
    tensorHomogeneousPoly 𝒜 v = tensorAllModeVecProd 𝒜 (fun _ ↦ v) := rfl

/-- Multilinear HPDS evaluation `(𝒜 v_1 ⋯ v_d)_i = ∑_{idx} 𝒜(idx_1, …, idx_d, i) ∏_p v_p(idx_p)`
for a `(d + 1)`-th order cubical tensor (`k = d + 1`). -/
def hpdsMultilinear {d n : ℕ} (𝒜 : CubicOrderTensor (d + 1) n)
    (v : Fin d → Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ ∑ idx : Fin d → Fin n, 𝒜 (Fin.snoc idx i) * ∏ p : Fin d, v p (idx p)

/-- Definitional expansion of `hpdsMultilinear`. -/
theorem hpdsMultilinear_def {d n : ℕ} (𝒜 : CubicOrderTensor (d + 1) n)
    (v : Fin d → Fin n → ℝ) :
    hpdsMultilinear 𝒜 v =
      fun i ↦ ∑ idx : Fin d → Fin n, 𝒜 (Fin.snoc idx i) * ∏ p : Fin d, v p (idx p) := rfl

@[simp, grind =]
theorem hpdsMultilinear_apply {d n : ℕ} (𝒜 : CubicOrderTensor (d + 1) n)
    (v : Fin d → Fin n → ℝ) (i : Fin n) :
    hpdsMultilinear 𝒜 v i =
      ∑ idx : Fin d → Fin n, 𝒜 (Fin.snoc idx i) * ∏ p : Fin d, v p (idx p) := rfl

/-- If `𝒜` is almost symmetric, `hpdsMultilinear 𝒜` is symmetric in its `d` vector arguments. -/
theorem hpdsMultilinear_comp_perm {d n : ℕ} {𝒜 : CubicOrderTensor (d + 1) n}
    (h𝒜 : IsAlmostSymmetric 𝒜) (v : Fin d → Fin n → ℝ) (σ : Equiv.Perm (Fin d)) :
    hpdsMultilinear 𝒜 (v ∘ σ) = hpdsMultilinear 𝒜 v := by
  ext i
  simp only [hpdsMultilinear_apply, Function.comp_apply]
  rw [← (Equiv.arrowCongr σ.symm (Equiv.refl (Fin n))).sum_comp]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  have hcomp : Equiv.arrowCongr σ.symm (Equiv.refl (Fin n)) idx = idx ∘ σ := rfl
  rw [hcomp, h𝒜 σ idx i]
  congr 1
  exact Fintype.prod_equiv σ _ _ fun p ↦ rfl

/-- Homogeneous polynomial dynamical system (HPDS) drift map `𝒜 x^d = hpdsMultilinear 𝒜 (fun _ ↦ x)`
for a `(d + 1)`-th order cubical tensor (`k = d + 1`, degree `k - 1 = d`). -/
def hpdsDrift {d n : ℕ} (𝒜 : CubicOrderTensor (d + 1) n) (x : Fin n → ℝ) : Fin n → ℝ :=
  hpdsMultilinear 𝒜 (fun _ ↦ x)

/-- Definitional expansion of `hpdsDrift`. -/
theorem hpdsDrift_def {d n : ℕ} (𝒜 : CubicOrderTensor (d + 1) n) (x : Fin n → ℝ) :
    hpdsDrift 𝒜 x = hpdsMultilinear 𝒜 (fun _ ↦ x) := rfl

@[simp, grind =]
theorem hpdsDrift_apply {d n : ℕ} (𝒜 : CubicOrderTensor (d + 1) n) (x : Fin n → ℝ) (i : Fin n) :
    hpdsDrift 𝒜 x i = ∑ idx : Fin d → Fin n, 𝒜 (Fin.snoc idx i) * ∏ p : Fin d, x (idx p) := rfl

/-! ### 3. Tensor vectorization and matricization -/

/-- Zero-based column-major flattening index
`ψ(j, n) = ∑_{i : Fin k} j_i * ∏_{l < i} n_l` making mode `0` fastest-varying (stride `1`) and
mode `k - 1` slowest-varying. -/
def psiIndex {k : ℕ} (n : Fin k → ℕ) (j : (p : Fin k) → Fin (n p)) : ℕ :=
  ∑ i : Fin k, (j i : ℕ) * ∏ l : Fin i, n (Fin.castLE i.2.le l)

/-- Definitional expansion of `psiIndex`. -/
theorem psiIndex_def {k : ℕ} (n : Fin k → ℕ) (j : (p : Fin k) → Fin (n p)) :
    psiIndex n j = ∑ i : Fin k, (j i : ℕ) * ∏ l : Fin i, n (Fin.castLE i.2.le l) := rfl

/-- Column-major index bijection `((p : Fin k) → Fin (n p)) ≃ Fin (∏ p, n p)` whose `ℕ`-value is
`psiIndex n j`. -/
def psiEquiv {k : ℕ} (n : Fin k → ℕ) : ((p : Fin k) → Fin (n p)) ≃ Fin (∏ p, n p) :=
  Matrix.colMajorEquiv n

/-- Definitional expansion of `psiEquiv`. -/
theorem psiEquiv_def {k : ℕ} (n : Fin k → ℕ) : psiEquiv n = Matrix.colMajorEquiv n := rfl

@[simp, grind =]
theorem val_psiEquiv {k : ℕ} (n : Fin k → ℕ) (j : (p : Fin k) → Fin (n p)) :
    (psiEquiv n j : ℕ) = psiIndex n j := by
  rw [psiEquiv_def, Matrix.val_colMajorEquiv, psiIndex_def]

/-- Step recurrence for `psiEquiv` on `k + 1` modes: the last mode `Fin.last k` is the left
(slow-varying) factor of `finMulEquiv` and the prefix modes `0, …, k - 1` form the right
(fast-varying) factor. -/
theorem psiEquiv_succ {k : ℕ} (n : Fin (k + 1) → ℕ) (j : (p : Fin (k + 1)) → Fin (n p)) :
    Fin.cast ((Fin.prod_univ_castSucc n).trans (Nat.mul_comm _ _)) (psiEquiv n j) =
      finMulEquiv (n (Fin.last k)) (∏ p : Fin k, n p.castSucc)
        (j (Fin.last k), psiEquiv (fun p : Fin k ↦ n p.castSucc) (fun p ↦ j p.castSucc)) := by
  ext
  simp only [Fin.val_cast, val_finMulEquiv, val_psiEquiv, psiIndex, Fin.sum_univ_castSucc]
  have hcast : ∀ i : Fin k,
      (∏ l : Fin i.castSucc, n (Fin.castLE i.castSucc.2.le l)) =
        ∏ l : Fin i, n (Fin.castSucc (Fin.castLE i.2.le l)) := fun _ ↦ rfl
  have hlast :
      (∏ l : Fin (Fin.last k), n (Fin.castLE (Fin.last k).2.le l)) =
        ∏ l : Fin k, n l.castSucc :=
    Fintype.prod_equiv (finCongr (Fin.val_last k)) _ _ fun _ ↦ rfl
  simp_rw [hcast, hlast]
  ring

/-- Cubical specialization `(Fin k → Fin n) ≃ Fin (n ^ k)` of `psiEquiv`. -/
def cubicPsiEquiv (k n : ℕ) : (Fin k → Fin n) ≃ Fin (n ^ k) :=
  (psiEquiv (fun _ : Fin k ↦ n)).trans (finCongr (by simp))

/-- Definitional expansion of `cubicPsiEquiv`. -/
theorem cubicPsiEquiv_def (k n : ℕ) :
    cubicPsiEquiv k n = (psiEquiv (fun _ : Fin k ↦ n)).trans (finCongr (by simp)) := rfl

@[simp, grind =]
theorem val_cubicPsiEquiv (k n : ℕ) (j : Fin k → Fin n) :
    (cubicPsiEquiv k n j : ℕ) = ∑ i : Fin k, (j i : ℕ) * n ^ (i : ℕ) := by
  simp [cubicPsiEquiv, psiIndex]

/-- Step compatibility between `cubicPsiEquiv (d + 1) n` and `finMulEquiv n (n ^ d)` via
`Fin.snoc`. -/
theorem cubicPsiEquiv_snoc {d n : ℕ} (idx : Fin d → Fin n) (i : Fin n) :
    Fin.cast ((Nat.pow_succ n d).trans (Nat.mul_comm (n ^ d) n))
      (cubicPsiEquiv (d + 1) n (Fin.snoc idx i)) =
      finMulEquiv n (n ^ d) (i, cubicPsiEquiv d n idx) := by
  ext
  simp only [Fin.val_cast, val_finMulEquiv, val_cubicPsiEquiv, Fin.sum_univ_castSucc,
    Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
  ring

/-- Exact compatibility between `cubicPsiEquiv` and `kroneckerVecList`: evaluating
`kroneckerVecList v` at `cubicPsiEquiv d n idx` returns `∏ p, v p (idx p)`. -/
@[simp, grind =]
theorem kroneckerVecList_cubicPsiEquiv {d n : ℕ} (v : Fin d → Fin n → ℝ) (idx : Fin d → Fin n) :
    kroneckerVecList v (cubicPsiEquiv d n idx) = ∏ p : Fin d, v p (idx p) := by
  induction d with
  | zero => rw [kroneckerVecList_zero]; simp
  | succ d ih =>
    have hidx : idx = Fin.snoc (fun p : Fin d ↦ idx p.castSucc) (idx (Fin.last d)) := by
      funext q; refine Fin.lastCases (by simp) (fun p ↦ by simp) q
    conv_lhs => rw [hidx]
    rw [kroneckerVecList_succ, cubicPsiEquiv_snoc, kroneckerVec_finMulEquiv, ih,
      Fin.prod_univ_castSucc, mul_comm]

/-- Evaluating `kroneckerVecPow x d` at `cubicPsiEquiv d n idx` returns `∏ p, x (idx p)`. -/
@[simp, grind =]
theorem kroneckerVecPow_cubicPsiEquiv {d n : ℕ} (x : Fin n → ℝ) (idx : Fin d → Fin n) :
    kroneckerVecPow x d (cubicPsiEquiv d n idx) = ∏ p : Fin d, x (idx p) := by
  rw [← kroneckerVecList_const, kroneckerVecList_cubicPsiEquiv]

/-- Permuting the multi-index `idx : Fin d → Fin n` by `σ` leaves the corresponding coordinate of
`kroneckerVecPow x d` invariant. -/
theorem kroneckerVecPow_cubicPsiEquiv_comp_perm {d n : ℕ} (x : Fin n → ℝ)
    (idx : Fin d → Fin n) (σ : Equiv.Perm (Fin d)) :
    kroneckerVecPow x d (cubicPsiEquiv d n (idx ∘ σ)) =
      kroneckerVecPow x d (cubicPsiEquiv d n idx) := by
  rw [kroneckerVecPow_cubicPsiEquiv, kroneckerVecPow_cubicPsiEquiv]
  exact Equiv.prod_comp σ (fun p ↦ x (idx p))

/-- Tensor vectorization `vec(𝒜) ∈ ℝ^{∏ p, n p}` via `psiEquiv`. -/
def tensorVec {k : ℕ} {n : Fin k → ℕ} (𝒜 : OrderTensor k n) : Fin (∏ p, n p) → ℝ :=
  fun u ↦ 𝒜 ((psiEquiv n).symm u)

/-- Definitional expansion of `tensorVec`. -/
theorem tensorVec_def {k : ℕ} {n : Fin k → ℕ} (𝒜 : OrderTensor k n) :
    tensorVec 𝒜 = fun u ↦ 𝒜 ((psiEquiv n).symm u) := rfl

@[simp, grind =]
theorem tensorVec_psiEquiv {k : ℕ} {n : Fin k → ℕ} (𝒜 : OrderTensor k n)
    (j : (p : Fin k) → Fin (n p)) :
    tensorVec 𝒜 (psiEquiv n j) = 𝒜 j := by
  simp [tensorVec]

/-- Vectorizing a rank-one outer product `u_1 ∘ ⋯ ∘ u_k` produces `u_k ⊗ u_{k-1} ⊗ ⋯ ⊗ u_1`. -/
theorem tensorVec_outerProd_eq_kroneckerVecList {k n : ℕ} (u : Fin k → Fin n → ℝ) :
    (tensorVec (n := fun _ : Fin k ↦ n) (Matrix.outerProd u)) ∘
        (finCongr (by simp : n ^ k = ∏ _ : Fin k, n)) =
      kroneckerVecList u := by
  ext x
  obtain ⟨idx, rfl⟩ := (cubicPsiEquiv k n).surjective x
  have hcast : finCongr (by simp : n ^ k = ∏ _ : Fin k, n) (cubicPsiEquiv k n idx) =
      psiEquiv (fun _ : Fin k ↦ n) idx := by
    ext; simp [cubicPsiEquiv]
  simp only [Function.comp_apply, hcast, tensorVec_psiEquiv, Matrix.outerProd_apply,
    kroneckerVecList_cubicPsiEquiv]

private lemma fin_cast_dep_apply {α : Type*} {n : α → ℕ} {a b : α} (hab : a = b)
    (f : (x : α) → Fin (n x)) : Fin.cast (congr_arg n hab) (f a) = f b := by
  subst hab; rfl

/-- Bijection assembling row-mode coordinates on `rModes` and column-mode coordinates on `cModes`
into a full multi-index on `Fin k` whenever `rModes` and `cModes` partition `Fin k`. -/
noncomputable def modeSplitEquiv {k d c : ℕ} (n : Fin k → ℕ)
    (rModes : Fin d ↪o Fin k) (cModes : Fin c ↪o Fin k)
    (hdisj : Disjoint (Set.range rModes) (Set.range cModes))
    (hcov : Set.range rModes ∪ Set.range cModes = Set.univ) :
    (((p : Fin d) → Fin (n (rModes p))) × ((q : Fin c) → Fin (n (cModes q)))) ≃
      ((m : Fin k) → Fin (n m)) where
  toFun rc m := by
    classical
    exact if hm : m ∈ Set.range rModes then
      Fin.cast (congr_arg n hm.choose_spec) (rc.1 hm.choose)
    else
      have hmc : m ∈ Set.range cModes :=
        (hcov.symm ▸ Set.mem_univ m : m ∈ Set.range rModes ∪ Set.range cModes).resolve_left hm
      Fin.cast (congr_arg n hmc.choose_spec) (rc.2 hmc.choose)
  invFun j := (fun p ↦ j (rModes p), fun q ↦ j (cModes q))
  left_inv := fun ⟨jr, jc⟩ ↦ by
    classical
    refine Prod.ext (funext fun p ↦ ?_) (funext fun q ↦ ?_)
    · have hm : rModes p ∈ Set.range rModes := ⟨p, rfl⟩
      dsimp only
      rw [dite_eq_left hm]
      have hp : hm.choose = p := rModes.injective hm.choose_spec
      exact fin_cast_dep_apply (a := hm.choose) (b := p) (n := n ∘ rModes) hp jr
    · have hnot : cModes q ∉ Set.range rModes := Set.disjoint_right.mp hdisj ⟨q, rfl⟩
      dsimp only
      rw [dite_eq_right hnot]
      have hmc : cModes q ∈ Set.range cModes :=
        (hcov.symm ▸ Set.mem_univ (cModes q) :
          cModes q ∈ Set.range rModes ∪ Set.range cModes).resolve_left hnot
      have hq : hmc.choose = q := cModes.injective hmc.choose_spec
      exact fin_cast_dep_apply (a := hmc.choose) (b := q) (n := n ∘ cModes) hq jc
  right_inv j := by
    classical
    funext m
    dsimp only
    by_cases hm : m ∈ Set.range rModes
    · rw [dite_eq_left hm]
      exact fin_cast_dep_apply hm.choose_spec j
    · rw [dite_eq_right hm]
      have hmc : m ∈ Set.range cModes :=
        (hcov.symm ▸ Set.mem_univ m : m ∈ Set.range rModes ∪ Set.range cModes).resolve_left hm
      exact fin_cast_dep_apply hmc.choose_spec j

/-- General `R`-mode tensor matricization `A_{(R)}` for complementary strictly increasing mode
embeddings `rModes : Fin d ↪o Fin k` and `cModes : Fin c ↪o Fin k` whose ranges partition `Fin k`,
flattening row modes via `psiEquiv (n ∘ rModes)` and column modes via `psiEquiv (n ∘ cModes)`. -/
noncomputable def tensorMatricize {k d c : ℕ} {n : Fin k → ℕ} (𝒜 : OrderTensor k n)
    (rModes : Fin d ↪o Fin k) (cModes : Fin c ↪o Fin k)
    (hdisj : Disjoint (Set.range rModes) (Set.range cModes))
    (hcov : Set.range rModes ∪ Set.range cModes = Set.univ) :
    Matrix (Fin (∏ p : Fin d, n (rModes p))) (Fin (∏ q : Fin c, n (cModes q))) ℝ :=
  Matrix.of fun rIdx cIdx ↦
    𝒜 (modeSplitEquiv n rModes cModes hdisj hcov
      ((psiEquiv (n ∘ rModes)).symm rIdx, (psiEquiv (n ∘ cModes)).symm cIdx))

/-- Entrywise evaluation `(A_{(R)})_{ψ(jr), ψ(jc)} = 𝒜(j)` for `tensorMatricize`. -/
theorem tensorMatricize_psiEquiv {k d c : ℕ} {n : Fin k → ℕ} (𝒜 : OrderTensor k n)
    (rModes : Fin d ↪o Fin k) (cModes : Fin c ↪o Fin k)
    (hdisj : Disjoint (Set.range rModes) (Set.range cModes))
    (hcov : Set.range rModes ∪ Set.range cModes = Set.univ)
    (j : (p : Fin k) → Fin (n p)) :
    tensorMatricize 𝒜 rModes cModes hdisj hcov
      (psiEquiv (n ∘ rModes) (fun p ↦ j (rModes p)))
      (psiEquiv (n ∘ cModes) (fun q ↦ j (cModes q))) = 𝒜 j := by
  simp only [tensorMatricize, Matrix.of_apply, Equiv.symm_apply_apply]
  exact congr_arg 𝒜 ((modeSplitEquiv n rModes cModes hdisj hcov).apply_symm_apply j)

/-- Mode-`p` matricization `A_{(p)} ∈ ℝ^{n_p × ∏_{q ≠ p} n_q}` of a `(k + 1)`-th order tensor,
flattening the remaining modes `p.succAbove` in increasing order via `psiEquiv`. -/
def modeMatricize {k : ℕ} {n : Fin (k + 1) → ℕ} (𝒜 : OrderTensor (k + 1) n)
    (p : Fin (k + 1)) : Matrix (Fin (n p)) (Fin (∏ q : Fin k, n (p.succAbove q))) ℝ :=
  Matrix.of fun ip col ↦
    𝒜 (p.insertNth ip ((psiEquiv (fun q ↦ n (p.succAbove q))).symm col))

/-- Definitional expansion of `modeMatricize`. -/
theorem modeMatricize_def {k : ℕ} {n : Fin (k + 1) → ℕ} (𝒜 : OrderTensor (k + 1) n)
    (p : Fin (k + 1)) :
    modeMatricize 𝒜 p =
      Matrix.of fun ip col ↦
        𝒜 (p.insertNth ip ((psiEquiv (fun q ↦ n (p.succAbove q))).symm col)) := rfl

@[simp, grind =]
theorem modeMatricize_psiEquiv {k : ℕ} {n : Fin (k + 1) → ℕ} (𝒜 : OrderTensor (k + 1) n)
    (p : Fin (k + 1)) (ip : Fin (n p)) (idx : (q : Fin k) → Fin (n (p.succAbove q))) :
    modeMatricize 𝒜 p ip (psiEquiv (fun q ↦ n (p.succAbove q)) idx) =
      𝒜 (p.insertNth ip idx) := by
  simp [modeMatricize]

/-- For any symmetric cubical tensor, all `p`-mode matricizations are identical. -/
theorem modeMatricize_eq_of_isSymmetric {k n : ℕ} {𝒜 : CubicOrderTensor (k + 1) n}
    (h𝒜 : IsSymmetricTensor 𝒜) (p q : Fin (k + 1)) :
    modeMatricize (n := fun _ ↦ n) 𝒜 p = modeMatricize (n := fun _ ↦ n) 𝒜 q := by
  ext ip col
  obtain ⟨idx, rfl⟩ := (psiEquiv (fun _ : Fin k ↦ n)).surjective col
  simp only [modeMatricize_def, Matrix.of_apply, Equiv.symm_apply_apply]
  let σ : Equiv.Perm (Fin (k + 1)) := (finSuccEquiv' p).trans (finSuccEquiv' q).symm
  have hcomp : p.insertNth (α := fun _ ↦ Fin n) ip idx =
      q.insertNth (α := fun _ ↦ Fin n) ip idx ∘ σ := by
    funext s
    refine Fin.succAboveCases p ?_ (fun r ↦ ?_) s
    · simp [σ]
    · simp [σ]
  rw [hcomp, h𝒜 σ (q.insertNth (α := fun _ ↦ Fin n) ip idx)]

/-- Last-mode (`k`-mode, where `k = d + 1`) matricization `A_{(k)} ∈ ℝ^{n × n^d}` of a
`(d + 1)`-th order cubical tensor `𝒜 : CubicOrderTensor (d + 1) n`. -/
def lastModeMatricize {d n : ℕ} (𝒜 : CubicOrderTensor (d + 1) n) :
    Matrix (Fin n) (Fin (n ^ d)) ℝ :=
  Matrix.of fun i col ↦ 𝒜 (Fin.snoc ((cubicPsiEquiv d n).symm col) i)

/-- Definitional expansion of `lastModeMatricize`. -/
theorem lastModeMatricize_def {d n : ℕ} (𝒜 : CubicOrderTensor (d + 1) n) :
    lastModeMatricize 𝒜 =
      Matrix.of fun i col ↦ 𝒜 (Fin.snoc ((cubicPsiEquiv d n).symm col) i) := rfl

@[simp, grind =]
theorem lastModeMatricize_apply {d n : ℕ} (𝒜 : CubicOrderTensor (d + 1) n)
    (i : Fin n) (col : Fin (n ^ d)) :
    lastModeMatricize 𝒜 i col = 𝒜 (Fin.snoc ((cubicPsiEquiv d n).symm col) i) := rfl

@[grind =]
theorem lastModeMatricize_cubicPsiEquiv {d n : ℕ} (𝒜 : CubicOrderTensor (d + 1) n)
    (i : Fin n) (idx : Fin d → Fin n) :
    lastModeMatricize 𝒜 i (cubicPsiEquiv d n idx) = 𝒜 (Fin.snoc idx i) := by
  simp [lastModeMatricize]

/-- Compatibility between `lastModeMatricize` and `modeMatricize` at `Fin.last d`. -/
theorem lastModeMatricize_eq_modeMatricize_last {d n : ℕ} (𝒜 : CubicOrderTensor (d + 1) n) :
    lastModeMatricize 𝒜 =
      (modeMatricize (n := fun _ ↦ n) 𝒜 (Fin.last d)).submatrix id
        (finCongr (by simp : n ^ d = ∏ _ : Fin d, n)) := by
  ext i col
  obtain ⟨idx, rfl⟩ := (cubicPsiEquiv d n).surjective col
  have hcast : finCongr (by simp : n ^ d = ∏ _ : Fin d, n) (cubicPsiEquiv d n idx) =
      psiEquiv (fun _ : Fin d ↦ n) idx := by
    ext; simp [cubicPsiEquiv]
  have hsnoc : (Fin.last d).insertNth (α := fun _ ↦ Fin n) i idx = Fin.snoc idx i := by
    funext q; refine Fin.lastCases (by simp) (fun p ↦ by simp) q
  rw [lastModeMatricize_cubicPsiEquiv, Matrix.submatrix_apply, id_eq, hcast]
  simp only [modeMatricize_def, Matrix.of_apply, Equiv.symm_apply_apply, hsnoc]

/-- Linear equivalence `CubicOrderTensor (d + 1) n ≃ₗ[ℝ] Matrix (Fin n) (Fin (n ^ d)) ℝ` induced
by `lastModeMatricize` and reverse last-mode matricization. -/
def lastModeMatricizeEquiv (d n : ℕ) :
    CubicOrderTensor (d + 1) n ≃ₗ[ℝ] Matrix (Fin n) (Fin (n ^ d)) ℝ where
  toFun := lastModeMatricize
  invFun M j := M (j (Fin.last d)) (cubicPsiEquiv d n (fun p ↦ j p.castSucc))
  map_add' _ _ := by ext i col; simp
  map_smul' _ _ := by ext i col; simp
  left_inv 𝒜 := by
    funext j
    simp only [lastModeMatricize_cubicPsiEquiv]
    congr 1; funext q; refine Fin.lastCases (by simp) (fun p ↦ by simp) q
  right_inv M := by
    ext i col
    obtain ⟨idx, rfl⟩ := (cubicPsiEquiv d n).surjective col
    simp

@[simp, grind =]
theorem lastModeMatricizeEquiv_apply {d n : ℕ} (𝒜 : CubicOrderTensor (d + 1) n) :
    lastModeMatricizeEquiv d n 𝒜 = lastModeMatricize 𝒜 := rfl

@[simp, grind =]
theorem lastModeMatricizeEquiv_symm_apply {d n : ℕ} (M : Matrix (Fin n) (Fin (n ^ d)) ℝ)
    (j : Fin (d + 1) → Fin n) :
    (lastModeMatricizeEquiv d n).symm M j =
      M (j (Fin.last d)) (cubicPsiEquiv d n (fun p ↦ j p.castSucc)) := rfl

/-- Unfolded multilinear HPDS evaluation: `A_{(k)} (v_d ⊗ ⋯ ⊗ v_1) = 𝒜 v_1 ⋯ v_d`. -/
theorem lastModeMatricize_mulVec_kroneckerVecList {d n : ℕ} (𝒜 : CubicOrderTensor (d + 1) n)
    (v : Fin d → Fin n → ℝ) :
    lastModeMatricize 𝒜 *ᵥ kroneckerVecList v = hpdsMultilinear 𝒜 v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, hpdsMultilinear_apply]
  rw [← (cubicPsiEquiv d n).sum_comp]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [lastModeMatricize_cubicPsiEquiv, kroneckerVecList_cubicPsiEquiv]

/-- Unfolded HPDS drift identity: `A_{(k)} x^{[k-1]} = 𝒜 x^{k-1}`. -/
theorem lastModeMatricize_mulVec_kroneckerVecPow {d n : ℕ} (𝒜 : CubicOrderTensor (d + 1) n)
    (x : Fin n → ℝ) :
    lastModeMatricize 𝒜 *ᵥ kroneckerVecPow x d = hpdsDrift 𝒜 x := by
  rw [← kroneckerVecList_const, lastModeMatricize_mulVec_kroneckerVecList, hpdsDrift]

/-! ### 4. Tensor train decomposition (TTD) and TTD-based HPDS representation -/

/-- Exact tensor-train (TTD) representation of a `k`-th order tensor `𝒜` with bond-rank profile
`r : Fin (k + 1) → ℕ` and unit boundary ranks `r 0 = 1` and `r (Fin.last k) = 1`, bridging directly
to `TensorTrain.TTDecomposition`. -/
structure ExactTTD {k : ℕ} {n : Fin k → ℕ} (𝒜 : OrderTensor k n) where
  /-- TT-rank profile `r_0, r_1, …, r_k`. -/
  ranks : Fin (k + 1) → ℕ
  /-- Left boundary rank condition `r_0 = 1`. -/
  rank_zero : ranks 0 = 1
  /-- Right boundary rank condition `r_k = 1`. -/
  rank_last : ranks (Fin.last k) = 1
  /-- Underlying `TensorTrain.TTDecomposition` core train. -/
  tt : TensorTrain.TTDecomposition k n ranks ℝ
  /-- Exact reconstruction of `𝒜` across all multi-indices. -/
  eval_eq : by
    have : NeZero (ranks 0) := ⟨by omega⟩
    have : NeZero (ranks (Fin.last k)) := ⟨by omega⟩
    exact tt.eval = 𝒜

/-- Optimal prefix-unfolding TT-rank profile `r_p = rank(A_{({1,…,p})})` with unit boundary ranks
`r_0 = r_k = 1`, agreeing with `(TensorTrain.prefixUnfolding 𝒜 p).rank` on all interior bonds
`1 ≤ p ≤ k - 1` (and on boundaries as well whenever `𝒜 ≠ 0`). -/
noncomputable def optimalTTRanks {k : ℕ} {n : Fin k → ℕ} (𝒜 : OrderTensor k n)
    (p : Fin (k + 1)) : ℕ :=
  if p.1 = 0 ∨ p.1 = k then 1 else (TensorTrain.prefixUnfolding 𝒜 p.1).rank

/-- Definitional expansion of `optimalTTRanks`. -/
theorem optimalTTRanks_def {k : ℕ} {n : Fin k → ℕ} (𝒜 : OrderTensor k n) (p : Fin (k + 1)) :
    optimalTTRanks 𝒜 p =
      if p.1 = 0 ∨ p.1 = k then 1 else (TensorTrain.prefixUnfolding 𝒜 p.1).rank := rfl

@[simp, grind =]
theorem optimalTTRanks_zero {k : ℕ} {n : Fin k → ℕ} (𝒜 : OrderTensor k n) :
    optimalTTRanks 𝒜 0 = 1 := by simp [optimalTTRanks]

@[simp, grind =]
theorem optimalTTRanks_last {k : ℕ} {n : Fin k → ℕ} (𝒜 : OrderTensor k n) :
    optimalTTRanks 𝒜 (Fin.last k) = 1 := by simp [optimalTTRanks]

/-- On every interior bond `0 < p < k`, `optimalTTRanks 𝒜 p` equals the prefix-unfolding matrix
rank `(TensorTrain.prefixUnfolding 𝒜 p.1).rank`. -/
theorem optimalTTRanks_interior {k : ℕ} {n : Fin k → ℕ} (𝒜 : OrderTensor k n)
    {p : Fin (k + 1)} (hp0 : 0 < p.1) (hpk : p.1 < k) :
    optimalTTRanks 𝒜 p = (TensorTrain.prefixUnfolding 𝒜 p.1).rank := by
  simp [optimalTTRanks, Nat.ne_of_gt hp0, Nat.ne_of_lt hpk]

/-- For every nonzero tensor `𝒜`, `optimalTTRanks 𝒜 p` equals `(prefixUnfolding 𝒜 p.1).rank` at
every bond `p : Fin (k + 1)`, including `p = 0` and `p = k`. -/
theorem optimalTTRanks_eq_rank_prefixUnfolding {k : ℕ} {n : Fin k → ℕ} {𝒜 : OrderTensor k n}
    (h𝒜 : 𝒜 ≠ 0) (p : Fin (k + 1)) :
    optimalTTRanks 𝒜 p = (TensorTrain.prefixUnfolding 𝒜 p.1).rank := by
  by_cases hp0 : p.1 = 0
  · have hp : p = 0 := Fin.ext hp0
    rw [hp, optimalTTRanks_zero, Fin.val_zero,
      TensorTrain.rank_prefixUnfolding_zero_of_ne_zero h𝒜]
  · by_cases hpk : p.1 = k
    · have hp : p = Fin.last k := Fin.ext hpk
      rw [hp, optimalTTRanks_last, Fin.val_last,
        TensorTrain.rank_prefixUnfolding_last_of_ne_zero h𝒜]
    · exact optimalTTRanks_interior 𝒜 (Nat.pos_of_ne_zero hp0) (by have := p.2; omega)

/-- `NeZero` instance for the left boundary rank `optimalTTRanks 𝒜 0 = 1`. -/
instance instNeZeroOptimalTTRanksZero {k : ℕ} {n : Fin k → ℕ} (𝒜 : OrderTensor k n) :
    NeZero (optimalTTRanks 𝒜 0) := ⟨by simp⟩

/-- `NeZero` instance for the right boundary rank `optimalTTRanks 𝒜 (Fin.last k) = 1`. -/
instance instNeZeroOptimalTTRanksLast {k : ℕ} {n : Fin k → ℕ} (𝒜 : OrderTensor k n) :
    NeZero (optimalTTRanks 𝒜 (Fin.last k)) := ⟨by simp⟩

private def prefixStepSplit {k : ℕ} {n : Fin k → ℕ} {m : ℕ} (hm : m + 1 ≤ k) :
    ((q : {q : Fin k // q.1 < m + 1}) → Fin (n q.1)) ≃
      ((q : {q : Fin k // q.1 < m}) → Fin (n q.1)) × Fin (n ⟨m, hm⟩) where
  toFun u := (fun q ↦ u ⟨q.1, Nat.lt_succ_of_lt q.2⟩, u ⟨⟨m, hm⟩, Nat.lt_succ_self m⟩)
  invFun ux q :=
    if h : q.1.1 < m then ux.1 ⟨q.1, h⟩
    else Fin.cast (congr_arg n (Fin.ext (by have hq := q.2; dsimp at hq ⊢; omega))) ux.2
  left_inv u := by
    funext ⟨q, hq⟩
    by_cases h : q.1 < m
    · simp [h]
    · simp only [h, ↓reduceDIte]
      have hqm : q = ⟨m, hm⟩ := Fin.ext (by dsimp; omega)
      subst hqm; rfl
  right_inv := fun ⟨u₀, s⟩ ↦ by
    refine Prod.ext (funext fun ⟨q, hq⟩ ↦ by simp [hq]) ?_
    simp

private def suffixStepSplit {k : ℕ} {n : Fin k → ℕ} {m : ℕ} (hm : m + 1 ≤ k) :
    Fin (n ⟨m, hm⟩) × ((q : {q : Fin k // m + 1 ≤ q.1}) → Fin (n q.1)) ≃
      ((q : {q : Fin k // m ≤ q.1}) → Fin (n q.1)) where
  toFun sv q :=
    if h : m + 1 ≤ q.1.1 then sv.2 ⟨q.1, h⟩
    else Fin.cast (congr_arg n (Fin.ext (by have hq := q.2; dsimp at hq ⊢; omega))) sv.1
  invFun v := (v ⟨⟨m, hm⟩, le_rfl⟩, fun q ↦ v ⟨q.1, Nat.le_of_succ_le q.2⟩)
  left_inv := fun ⟨s, v₁⟩ ↦ by
    refine Prod.ext (by simp) (funext fun ⟨q, hq⟩ ↦ by simp [hq])
  right_inv v := by
    funext ⟨q, hq⟩
    by_cases h : m + 1 ≤ q.1
    · simp [h]
    · simp only [h, ↓reduceDIte]
      have hqm : q = ⟨m, hm⟩ := Fin.ext (by dsimp; omega)
      subst hqm; rfl

private lemma spliceIdx_step {k : ℕ} {n : Fin k → ℕ} {m : ℕ} (hm : m + 1 ≤ k)
    (u₀ : (q : {q : Fin k // q.1 < m}) → Fin (n q.1)) (s : Fin (n ⟨m, hm⟩))
    (v₁ : (q : {q : Fin k // m + 1 ≤ q.1}) → Fin (n q.1)) :
    TensorTrain.spliceIdx (m + 1) ((prefixStepSplit hm).symm (u₀, s)) v₁ =
      TensorTrain.spliceIdx m u₀ (suffixStepSplit hm (s, v₁)) := by
  funext q
  by_cases hlt : q.1 < m
  · have hlt1 : q.1 < m + 1 := Nat.lt_succ_of_lt hlt
    rw [TensorTrain.spliceIdx_of_lt _ _ hlt1, TensorTrain.spliceIdx_of_lt _ _ hlt]
    simp [prefixStepSplit, hlt]
  · by_cases heq : q.1 = m
    · have hqm : q = ⟨m, hm⟩ := Fin.ext heq
      subst hqm
      have hlt1 : (⟨m, hm⟩ : Fin k).1 < m + 1 := Nat.lt_succ_self m
      have hge : m ≤ (⟨m, hm⟩ : Fin k).1 := le_rfl
      rw [TensorTrain.spliceIdx_of_lt _ _ hlt1, TensorTrain.spliceIdx_of_ge _ _ hge]
      simp [prefixStepSplit, suffixStepSplit]
    · have hge1 : m + 1 ≤ q.1 := by omega
      have hge : m ≤ q.1 := by omega
      rw [TensorTrain.spliceIdx_of_ge _ _ hge1, TensorTrain.spliceIdx_of_ge _ _ hge]
      dsimp [suffixStepSplit]
      rw [dite_eq_left hge1]

private lemma exists_optimal_ttd_chain {k : ℕ} {n : Fin k → ℕ} {𝒜 : OrderTensor k n}
    (h𝒜 : 𝒜 ≠ 0) (i₀ : (q : Fin k) → Fin (n q)) :
    ∀ (m : ℕ) (hm : m ≤ k),
      ∃ (T : TensorTrain.TTDecomposition k n (optimalTTRanks 𝒜) ℝ)
        (R : Matrix (Fin (optimalTTRanks 𝒜 ⟨m, Nat.lt_succ_of_le hm⟩))
            ((q : {q : Fin k // m ≤ q.1}) → Fin (n q.1)) ℝ),
        (Matrix.of fun (u : (q : {q : Fin k // q.1 < m}) → Fin (n q.1)) β ↦
            T.prefixMat m hm (TensorTrain.spliceIdx m u (fun q ↦ i₀ q.1))
              ⟨0, NeZero.pos (optimalTTRanks 𝒜 0)⟩ β) * R =
          TensorTrain.prefixUnfolding 𝒜 m := by
  let zeroIdx : Fin (optimalTTRanks 𝒜 ⟨0, Nat.zero_lt_succ k⟩) :=
    ⟨0, NeZero.pos (optimalTTRanks 𝒜 0)⟩
  intro m hm
  induction m with
  | zero =>
    let T₀ : TensorTrain.TTDecomposition k n (optimalTTRanks 𝒜) ℝ := ⟨fun _ _ _ _ ↦ 0⟩
    let u₀ : (q : {q : Fin k // q.1 < 0}) → Fin (n q.1) :=
      fun ⟨_, h⟩ ↦ absurd h (Nat.not_lt_zero _)
    let R₀ : Matrix (Fin (optimalTTRanks 𝒜 ⟨0, Nat.lt_succ_of_le hm⟩))
        ((q : {q : Fin k // 0 ≤ q.1}) → Fin (n q.1)) ℝ :=
      Matrix.of fun _ v ↦ TensorTrain.prefixUnfolding 𝒜 0 u₀ v
    refine ⟨T₀, R₀, ?_⟩
    ext u v
    have hu : u = u₀ := funext fun ⟨_, h⟩ ↦ absurd h (Nat.not_lt_zero _)
    subst hu
    rw [Matrix.mul_apply]
    have hcard : optimalTTRanks 𝒜 ⟨0, Nat.lt_succ_of_le hm⟩ = 1 := optimalTTRanks_zero 𝒜
    rw [Finset.sum_eq_single zeroIdx]
    · simp only [Matrix.of_apply, TensorTrain.TTDecomposition.prefixMat_zero, zeroIdx,
        Matrix.one_apply_eq, one_mul, R₀]
    · intro b _ hb
      have hb0 : b = zeroIdx := Fin.ext (by have := b.2; omega)
      exact absurd hb0 hb
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ m ih =>
    obtain ⟨T, R, hTR⟩ := ih (Nat.le_of_succ_le hm)
    let r_m := optimalTTRanks 𝒜 ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩
    let r_m1 := optimalTTRanks 𝒜 ⟨m + 1, Nat.lt_succ_of_le hm⟩
    let P : Matrix ((q : {q : Fin k // q.1 < m}) → Fin (n q.1)) (Fin r_m) ℝ :=
      Matrix.of fun u α ↦
        T.prefixMat m (Nat.le_of_succ_le hm)
          (TensorTrain.spliceIdx m u (fun q ↦ i₀ q.1)) zeroIdx α
    have hPR : P * R = TensorTrain.prefixUnfolding 𝒜 m := hTR
    have hPm_rank : (TensorTrain.prefixUnfolding 𝒜 m).rank = r_m :=
      (optimalTTRanks_eq_rank_prefixUnfolding h𝒜
        ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩).symm
    have hP_rank : P.rank = Fintype.card (Fin r_m) :=
      Matrix.rank_left_factor_eq (by rw [Fintype.card_fin]; exact hPm_rank) hPR.symm
    let M : Matrix (Fin r_m × Fin (n ⟨m, hm⟩))
        ((q : {q : Fin k // m + 1 ≤ q.1}) → Fin (n q.1)) ℝ :=
      Matrix.of fun ⟨α, s⟩ v₁ ↦ R α (suffixStepSplit hm (s, v₁))
    let P_ext : Matrix (((q : {q : Fin k // q.1 < m}) → Fin (n q.1)) × Fin (n ⟨m, hm⟩))
        (Fin r_m × Fin (n ⟨m, hm⟩)) ℝ :=
      P ⊗ₖ (1 : Matrix (Fin (n ⟨m, hm⟩)) (Fin (n ⟨m, hm⟩)) ℝ)
    have hP_ext_mul : (P_ext * M).submatrix (prefixStepSplit hm) id =
        TensorTrain.prefixUnfolding 𝒜 (m + 1) := by
      ext u₁ v₁
      obtain ⟨⟨u₀, s⟩, rfl⟩ := (prefixStepSplit hm).symm.surjective u₁
      simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply, id_eq, Matrix.mul_apply,
        Fintype.sum_prod_type, P_ext, Matrix.kroneckerMap_apply, Matrix.one_apply, M,
        Matrix.of_apply, TensorTrain.prefixUnfolding_apply, spliceIdx_step hm u₀ s v₁]
      have hsum : (∑ α : Fin r_m, ∑ t : Fin (n ⟨m, hm⟩),
          P u₀ α * (if s = t then 1 else 0) * R α (suffixStepSplit hm (t, v₁))) =
          ∑ α : Fin r_m, P u₀ α * R α (suffixStepSplit hm (s, v₁)) := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Finset.sum_eq_single s (fun t _ hts ↦ by simp [Ne.symm hts])
          (fun hs ↦ absurd (Finset.mem_univ s) hs)]
        simp
      rw [hsum, ← Matrix.mul_apply, hPR, TensorTrain.prefixUnfolding_apply]
    have hP_ext_rank : P_ext.rank = Fintype.card (Fin r_m × Fin (n ⟨m, hm⟩)) := by
      rw [Matrix.rank_kronecker, hP_rank, Matrix.rank_one, Fintype.card_prod]
    have hM_rank : M.rank = r_m1 := by
      have hmul_rank : (P_ext * M).rank = M.rank :=
        Matrix.rank_mul_eq_right_of_rank_eq_card P_ext M hP_ext_rank
      have hsub_rank : ((P_ext * M).submatrix (prefixStepSplit hm) id).rank = (P_ext * M).rank :=
        Matrix.rank_submatrix (P_ext * M) (prefixStepSplit hm) (Equiv.refl _)
      rw [← hmul_rank, ← hsub_rank, hP_ext_mul]
      exact (optimalTTRanks_eq_rank_prefixUnfolding h𝒜 ⟨m + 1, Nat.lt_succ_of_le hm⟩).symm
    obtain ⟨L_M, R_M, hM_fac⟩ := Matrix.exists_eq_mul_of_rank_le M hM_rank.le
    let T' : TensorTrain.TTDecomposition k n (optimalTTRanks 𝒜) ℝ :=
      { cores := fun p α s β ↦
          if hp : p.1 = m then
            L_M (Fin.cast (congr_arg (optimalTTRanks 𝒜) (Fin.ext hp)) α,
                 Fin.cast (congr_arg n (Fin.ext hp)) s)
                (Fin.cast (congr_arg (optimalTTRanks 𝒜) (Fin.ext (by dsimp; omega))) β)
          else T.cores p α s β }
    have hT'_prefix : ∀ (u₀ : (q : {q : Fin k // q.1 < m}) → Fin (n q.1))
        (s : Fin (n ⟨m, hm⟩)) (v₁ : (q : {q : Fin k // m + 1 ≤ q.1}) → Fin (n q.1)),
        T'.prefixMat m (Nat.le_of_succ_le hm)
          (TensorTrain.spliceIdx (m + 1) ((prefixStepSplit hm).symm (u₀, s)) v₁) =
        T.prefixMat m (Nat.le_of_succ_le hm)
          (TensorTrain.spliceIdx m u₀ (fun q ↦ i₀ q.1)) := by
      intro u₀ s v₁
      have heq_cores : ∀ (w : (q : Fin k) → Fin (n q)) (l : ℕ) (hl : l ≤ m),
          T'.prefixMat l (hl.trans (Nat.le_of_succ_le hm)) w =
            T.prefixMat l (hl.trans (Nat.le_of_succ_le hm)) w := by
        intro w l hl
        induction l with
        | zero =>
          rw [TensorTrain.TTDecomposition.prefixMat_zero,
            TensorTrain.TTDecomposition.prefixMat_zero]
        | succ l ihl =>
          rw [TensorTrain.TTDecomposition.prefixMat_succ,
            TensorTrain.TTDecomposition.prefixMat_succ, ihl (Nat.le_of_succ_le hl)]
          congr 1; ext α β
          have hlm : l ≠ m := by omega
          simp [T', TensorTrain.TTDecomposition.slice_apply, hlm]
      rw [heq_cores _ m le_rfl]
      refine T.prefixMat_eq_of_eq_lt m (Nat.le_of_succ_le hm) fun q hq ↦ ?_
      rw [spliceIdx_step hm u₀ s v₁, TensorTrain.spliceIdx_of_lt _ _ hq,
        TensorTrain.spliceIdx_of_lt _ _ hq]
    refine ⟨T', R_M, ?_⟩
    ext u₁ v₁
    obtain ⟨⟨u₀, s⟩, rfl⟩ := (prefixStepSplit hm).symm.surjective u₁
    rw [Matrix.mul_apply]
    let v_def : (q : {q : Fin k // m + 1 ≤ q.1}) → Fin (n q.1) := fun q ↦ i₀ q.1
    have hstep_mat : ∀ β : Fin r_m1,
        (Matrix.of fun (u : (q : {q : Fin k // q.1 < m + 1}) → Fin (n q.1)) γ ↦
          T'.prefixMat (m + 1) hm (TensorTrain.spliceIdx (m + 1) u v_def) zeroIdx γ)
          ((prefixStepSplit hm).symm (u₀, s)) β =
        ∑ α : Fin r_m, P u₀ α * L_M (α, s) β := by
      intro β
      rw [Matrix.of_apply, TensorTrain.TTDecomposition.prefixMat_succ,
        hT'_prefix u₀ s v_def, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      congr 1
      have hs_eq : TensorTrain.spliceIdx (m + 1) ((prefixStepSplit hm).symm (u₀, s)) v_def
          ⟨m, hm⟩ = s := by
        rw [TensorTrain.spliceIdx_of_lt _ _ (Nat.lt_succ_self m)]
        simp [prefixStepSplit]
      rw [hs_eq, TensorTrain.TTDecomposition.slice_apply]
      dsimp only [T']
      rw [dite_eq_left rfl]
      rfl
    have hsum_eq :
        (∑ β : Fin r_m1,
          (Matrix.of fun (u : (q : {q : Fin k // q.1 < m + 1}) → Fin (n q.1)) γ ↦
            T'.prefixMat (m + 1) hm (TensorTrain.spliceIdx (m + 1) u v_def) zeroIdx γ)
            ((prefixStepSplit hm).symm (u₀, s)) β * R_M β v₁) =
        ∑ β : Fin r_m1, (∑ α : Fin r_m, P u₀ α * L_M (α, s) β) * R_M β v₁ :=
      Finset.sum_congr rfl fun β _ ↦ by rw [hstep_mat β]
    rw [hsum_eq]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hLM_RM : ∀ α : Fin r_m,
        (∑ β : Fin r_m1, P u₀ α * L_M (α, s) β * R_M β v₁) =
          P u₀ α * R α (suffixStepSplit hm (s, v₁)) := by
      intro α
      have hmul_entry : ∑ β : Fin r_m1, L_M (α, s) β * R_M β v₁ = M (α, s) v₁ := by
        rw [← Matrix.mul_apply, ← hM_fac]
      calc (∑ β : Fin r_m1, P u₀ α * L_M (α, s) β * R_M β v₁)
          = P u₀ α * ∑ β : Fin r_m1, L_M (α, s) β * R_M β v₁ := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ ↦ by ring
        _ = P u₀ α * R α (suffixStepSplit hm (s, v₁)) := by rw [hmul_entry]; rfl
    simp_rw [hLM_RM]
    rw [← Matrix.mul_apply, hPR, TensorTrain.prefixUnfolding_apply,
      ← spliceIdx_step hm u₀ s v₁, TensorTrain.prefixUnfolding_apply]

/-- Every `k`-th order real tensor `𝒜` with `1 ≤ k` admits an exact TT decomposition with optimal
TT-ranks `optimalTTRanks 𝒜` (`r_p = rank(A_{({1,…,p})})` for `1 ≤ p ≤ k - 1` and `r_0 = r_k = 1`).
-/
theorem exists_exactTTD_optimalRanks {k : ℕ} (hk : 1 ≤ k) {n : Fin k → ℕ}
    (𝒜 : OrderTensor k n) :
    ∃ T : TensorTrain.TTDecomposition k n (optimalTTRanks 𝒜) ℝ, T.eval = 𝒜 := by
  by_cases h𝒜 : 𝒜 = 0
  · subst h𝒜
    let T₀ : TensorTrain.TTDecomposition k n (optimalTTRanks (0 : OrderTensor k n)) ℝ :=
      ⟨fun _ _ _ _ ↦ 0⟩
    refine ⟨T₀, funext fun i ↦ ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [T₀.eval_eq_last_core i]
    simp [T₀]
  · have hne_all : Nonempty ((q : Fin k) → Fin (n q)) := by
      by_contra hemp
      apply h𝒜; funext i; exact False.elim (hemp ⟨i⟩)
    obtain ⟨i₀⟩ := hne_all
    obtain ⟨T, R, hTR⟩ := exists_optimal_ttd_chain h𝒜 i₀ k le_rfl
    let v_empty : (q : {q : Fin k // k ≤ q.1}) → Fin (n q.1) :=
      fun ⟨q, hq⟩ ↦ absurd q.2 (Nat.not_lt_of_ge hq)
    have hlast_one : optimalTTRanks 𝒜 ⟨k, Nat.lt_succ_self k⟩ = 1 := optimalTTRanks_last 𝒜
    let c : ℝ := R ⟨0, by omega⟩ v_empty
    refine ⟨T.smul c, funext fun i ↦ ?_⟩
    rw [T.eval_smul c (by omega), Pi.smul_apply, smul_eq_mul,
      TensorTrain.TTDecomposition.eval_def]
    let u_full : (q : {q : Fin k // q.1 < k}) → Fin (n q.1) := fun q ↦ i q.1
    have hsplice : TensorTrain.spliceIdx k u_full (fun q ↦ i₀ q.1) = i :=
      funext fun q ↦ TensorTrain.spliceIdx_of_lt u_full _ q.2
    have hsplice' : TensorTrain.spliceIdx k u_full v_empty = i :=
      funext fun q ↦ TensorTrain.spliceIdx_of_lt u_full _ q.2
    have hentry := congr_fun (congr_fun hTR u_full) v_empty
    simp only [Matrix.mul_apply, Matrix.of_apply, TensorTrain.prefixUnfolding_apply, hsplice,
      hsplice'] at hentry
    rw [Finset.sum_eq_single ⟨0, by omega⟩] at hentry
    · rw [← hentry, mul_comm]
    · intro β _ hβ
      exact absurd (Fin.ext (by have := β.2; omega) : β = ⟨0, by omega⟩) hβ
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Packaged `ExactTTD` constructor witnessing the optimal TT-rank decomposition of any tensor
`𝒜` of order `k ≥ 1`. -/
noncomputable def optimalExactTTD {k : ℕ} (hk : 1 ≤ k) {n : Fin k → ℕ}
    (𝒜 : OrderTensor k n) : ExactTTD 𝒜 where
  ranks := optimalTTRanks 𝒜
  rank_zero := optimalTTRanks_zero 𝒜
  rank_last := optimalTTRanks_last 𝒜
  tt := (exists_exactTTD_optimalRanks hk 𝒜).choose
  eval_eq := (exists_exactTTD_optimalRanks hk 𝒜).choose_spec

/-- Mode-2 contraction `V^{(p)} ×_2 v ∈ ℝ^{r_{p-1} × r_p}` of the `p`-th third-order TTD core
tensor with a vector `v ∈ ℝ^{n_p}`. -/
def ttCoreMode2Vec {k : ℕ} {n : Fin k → ℕ} {r : Fin (k + 1) → ℕ}
    (T : TensorTrain.TTDecomposition k n r ℝ) (p : Fin k) (v : Fin (n p) → ℝ) :
    Matrix (Fin (r ⟨p.1, Nat.lt_succ_of_le p.2.le⟩))
      (Fin (r ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩)) ℝ :=
  Matrix.of fun α β ↦ ∑ s : Fin (n p), T.cores p α s β * v s

/-- Definitional expansion of `ttCoreMode2Vec`. -/
theorem ttCoreMode2Vec_def {k : ℕ} {n : Fin k → ℕ} {r : Fin (k + 1) → ℕ}
    (T : TensorTrain.TTDecomposition k n r ℝ) (p : Fin k) (v : Fin (n p) → ℝ) :
    ttCoreMode2Vec T p v = Matrix.of fun α β ↦ ∑ s : Fin (n p), T.cores p α s β * v s := rfl

@[simp, grind =]
theorem ttCoreMode2Vec_apply {k : ℕ} {n : Fin k → ℕ} {r : Fin (k + 1) → ℕ}
    (T : TensorTrain.TTDecomposition k n r ℝ) (p : Fin k) (v : Fin (n p) → ℝ)
    (α : Fin (r ⟨p.1, Nat.lt_succ_of_le p.2.le⟩))
    (β : Fin (r ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩)) :
    ttCoreMode2Vec T p v α β = ∑ s : Fin (n p), T.cores p α s β * v s := rfl

/-- Left-to-right product `∏_{p < m} (V^{(p)} ×_2 v_p)` of contracted TTD core matrices across the
first `m ≤ d` modes of a `(d + 1)`-th order cubical tensor. -/
def ttContractPrefix {d n : ℕ} {r : Fin (d + 2) → ℕ}
    (T : TensorTrain.TTDecomposition (d + 1) (fun _ ↦ n) r ℝ)
    (v : Fin d → Fin n → ℝ) :
    (m : ℕ) → (hm : m ≤ d) →
      Matrix (Fin (r ⟨0, Nat.zero_lt_succ (d + 1)⟩))
        (Fin (r ⟨m, Nat.lt_succ_of_le (hm.trans (Nat.le_succ d))⟩)) ℝ
  | 0, _ => 1
  | m + 1, hm =>
      ttContractPrefix T v m (Nat.le_of_succ_le hm) *
        ttCoreMode2Vec T ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ (v ⟨m, hm⟩)

@[simp, grind =]
theorem ttContractPrefix_zero {d n : ℕ} {r : Fin (d + 2) → ℕ}
    (T : TensorTrain.TTDecomposition (d + 1) (fun _ ↦ n) r ℝ)
    (v : Fin d → Fin n → ℝ) (h0 : 0 ≤ d) :
    ttContractPrefix T v 0 h0 = 1 := rfl

@[simp, grind =]
theorem ttContractPrefix_succ {d n : ℕ} {r : Fin (d + 2) → ℕ}
    (T : TensorTrain.TTDecomposition (d + 1) (fun _ ↦ n) r ℝ)
    (v : Fin d → Fin n → ℝ) (m : ℕ) (hm : m + 1 ≤ d) :
    ttContractPrefix T v (m + 1) hm =
      ttContractPrefix T v m (Nat.le_of_succ_le hm) *
        ttCoreMode2Vec T ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ (v ⟨m, hm⟩) := rfl

private lemma ttContractPrefix_eq_sum_prefixMat {d n : ℕ} {r : Fin (d + 2) → ℕ}
    [NeZero (r 0)] (T : TensorTrain.TTDecomposition (d + 1) (fun _ ↦ n) r ℝ)
    (v : Fin d → Fin n → ℝ) (i : Fin n) (m : ℕ) (hm : m ≤ d)
    (β : Fin (r ⟨m, Nat.lt_succ_of_le (hm.trans (Nat.le_succ d))⟩)) :
    ttContractPrefix T v m hm ⟨0, NeZero.pos (r 0)⟩ β =
      ∑ idx : Fin m → Fin n,
        T.prefixMat m (hm.trans (Nat.le_succ d))
          (fun q : Fin (d + 1) ↦ if hq : q.1 < m then idx ⟨q.1, hq⟩ else i)
          ⟨0, NeZero.pos (r 0)⟩ β *
          ∏ p : Fin m, v ⟨p.1, Nat.lt_of_lt_of_le p.2 hm⟩ (idx p) := by
  induction m with
  | zero =>
    simp only [ttContractPrefix_zero, TensorTrain.TTDecomposition.prefixMat_zero,
      Fin.prod_univ_zero, mul_one]
    let u : Unique (Fin 0 → Fin n) :=
      { default := finZeroElim, uniq := fun f ↦ funext fun p ↦ p.elim0 }
    rw [@Finset.univ_unique _ _ u, Finset.sum_singleton]
  | succ m ih =>
    let snocEquiv : (Fin m → Fin n) × Fin n ≃ (Fin (m + 1) → Fin n) :=
      { toFun := fun ⟨idx₀, s⟩ ↦ Fin.snoc idx₀ s
        invFun := fun idx ↦ (fun p ↦ idx p.castSucc, idx (Fin.last m))
        left_inv := fun ⟨idx₀, s⟩ ↦ Prod.ext (funext fun p ↦ by simp) (by simp)
        right_inv := fun idx ↦ funext fun q ↦ Fin.lastCases (by simp) (fun p ↦ by simp) q }
    rw [ttContractPrefix_succ, Matrix.mul_apply, ← snocEquiv.sum_comp, Fintype.sum_prod_type]
    simp_rw [ih (Nat.le_of_succ_le hm), ttCoreMode2Vec_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun idx₀ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hsnoc_app : snocEquiv (idx₀, s) = Fin.snoc idx₀ s := rfl
    have hpref_eq :
        T.prefixMat m (Nat.le_of_succ_le hm |>.trans (Nat.le_succ d))
          (fun q : Fin (d + 1) ↦ if hq : q.1 < m then idx₀ ⟨q.1, hq⟩ else i) =
        T.prefixMat m (Nat.le_of_succ_le hm |>.trans (Nat.le_succ d))
          (fun q : Fin (d + 1) ↦
            if hq : q.1 < m + 1 then snocEquiv (idx₀, s) ⟨q.1, hq⟩ else i) := by
      refine T.prefixMat_eq_of_eq_lt m _ fun q hq ↦ ?_
      have hq1 : q.1 < m + 1 := Nat.lt_succ_of_lt hq
      rw [dite_eq_left hq, dite_eq_left hq1, hsnoc_app]
      exact (Fin.snoc_castSucc (α := fun _ ↦ Fin n) s idx₀ ⟨q.1, hq⟩).symm
    have hprod_eq :
        (∏ p : Fin (m + 1), v ⟨p.1, Nat.lt_of_lt_of_le p.2 hm⟩ (snocEquiv (idx₀, s) p)) =
          (∏ p : Fin m, v ⟨p.1, Nat.lt_of_lt_of_le p.2 (Nat.le_of_succ_le hm)⟩ (idx₀ p)) *
            v ⟨m, hm⟩ s := by
      rw [hsnoc_app, Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
    rw [TensorTrain.TTDecomposition.prefixMat_succ, Matrix.mul_apply, Finset.sum_mul, hprod_eq]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [hpref_eq, TensorTrain.TTDecomposition.slice_apply]
    have hs_at_m :
        (if hq : (⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ : Fin (d + 1)).1 < m + 1 then
          snocEquiv (idx₀, s) ⟨m, hq⟩ else i) = s := by
      have hm1 : (⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ : Fin (d + 1)).1 < m + 1 :=
        Nat.lt_succ_self m
      rw [dite_eq_left hm1, hsnoc_app]
      exact Fin.snoc_last (α := fun _ ↦ Fin n) s idx₀
    rw [hs_at_m]
    ring

/-- TTD-based multilinear HPDS evaluation across distinct input vectors:
`[(∏_{p=1}^{k-1} (V^{(p)} ×_2 v_p)) V^{(k)}]ᵀ` where `k = d + 1`. -/
def ttdMultilinearEval {d n : ℕ} {r : Fin (d + 2) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last (d + 1)))]
    (T : TensorTrain.TTDecomposition (d + 1) (fun _ ↦ n) r ℝ)
    (v : Fin d → Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ ∑ α : Fin (r ⟨d, Nat.lt_succ_of_le (Nat.le_succ d)⟩),
    ttContractPrefix T v d le_rfl ⟨0, NeZero.pos (r 0)⟩ α *
      T.cores (Fin.last d) α i ⟨0, NeZero.pos (r (Fin.last (d + 1)))⟩

/-- Definitional expansion of `ttdMultilinearEval`. -/
theorem ttdMultilinearEval_def {d n : ℕ} {r : Fin (d + 2) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last (d + 1)))]
    (T : TensorTrain.TTDecomposition (d + 1) (fun _ ↦ n) r ℝ)
    (v : Fin d → Fin n → ℝ) :
    ttdMultilinearEval T v = fun i ↦ ∑ α : Fin (r ⟨d, Nat.lt_succ_of_le (Nat.le_succ d)⟩),
      ttContractPrefix T v d le_rfl ⟨0, NeZero.pos (r 0)⟩ α *
        T.cores (Fin.last d) α i ⟨0, NeZero.pos (r (Fin.last (d + 1)))⟩ := rfl

/-- TTD-based multilinear evaluation agrees identically with `hpdsMultilinear T.eval v`. -/
theorem ttdMultilinearEval_eq_hpdsMultilinear {d n : ℕ} {r : Fin (d + 2) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last (d + 1)))]
    (T : TensorTrain.TTDecomposition (d + 1) (fun _ ↦ n) r ℝ)
    (v : Fin d → Fin n → ℝ) :
    ttdMultilinearEval T v = hpdsMultilinear T.eval v := by
  ext i
  rw [ttdMultilinearEval_def, hpdsMultilinear_apply]
  simp_rw [ttContractPrefix_eq_sum_prefixMat T v i d le_rfl, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [T.eval_eq_last_core (Fin.snoc idx i), Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hsnoc_eq : (fun q : Fin (d + 1) ↦ if hq : q.1 < d then idx ⟨q.1, hq⟩ else i) =
      Fin.snoc idx i := by
    funext q
    refine Fin.lastCases ?_ (fun p ↦ ?_) q
    · simp
    · simp [p.2]
  rw [hsnoc_eq, Fin.snoc_last]
  ring

/-- TTD-based HPDS drift representation:
`[(∏_{p=1}^{k-1} (V^{(p)} ×_2 x)) V^{(k)}]ᵀ` where `k = d + 1`. -/
def ttdHpdsDrift {d n : ℕ} {r : Fin (d + 2) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last (d + 1)))]
    (T : TensorTrain.TTDecomposition (d + 1) (fun _ ↦ n) r ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ :=
  ttdMultilinearEval T (fun _ ↦ x)

/-- Definitional expansion of `ttdHpdsDrift`. -/
theorem ttdHpdsDrift_def {d n : ℕ} {r : Fin (d + 2) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last (d + 1)))]
    (T : TensorTrain.TTDecomposition (d + 1) (fun _ ↦ n) r ℝ) (x : Fin n → ℝ) :
    ttdHpdsDrift T x = ttdMultilinearEval T (fun _ ↦ x) := rfl

/-- Equivalence of the TTD-based HPDS drift representation with the full tensor HPDS drift. -/
theorem ttdHpdsDrift_eq_hpdsDrift {d n : ℕ} {r : Fin (d + 2) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last (d + 1)))]
    (T : TensorTrain.TTDecomposition (d + 1) (fun _ ↦ n) r ℝ) (x : Fin n → ℝ) :
    ttdHpdsDrift T x = hpdsDrift T.eval x := by
  rw [ttdHpdsDrift_def, ttdMultilinearEval_eq_hpdsMultilinear, hpdsDrift_def]

/-- Total scalar parameter count `∑ p : Fin k, r p.castSucc * n * r p.succ` of a cubical TTD-based
HPDS representation. -/
def ttdStorageCount (k n : ℕ) (r : Fin (k + 1) → ℕ) : ℕ :=
  TensorTrain.storageCount k (fun _ ↦ n) r

/-- Definitional expansion of `ttdStorageCount`. -/
theorem ttdStorageCount_def (k n : ℕ) (r : Fin (k + 1) → ℕ) :
    ttdStorageCount k n r = ∑ p : Fin k, r p.castSucc * n * r p.succ :=
  TensorTrain.storageCount_def k (fun _ ↦ n) r

/-- Storage complexity bound for TTD-based HPDSs (`\mathcal{O}(k n r_{\max}^2)`): when
`r_0 = r_k = 1`, `1 ≤ rMax`, and every interior TT-rank `r_p` (`1 ≤ p ≤ k - 1`) is at most `rMax`,
the total parameter count satisfies `ttdStorageCount k n r ≤ k * n * rMax ^ 2`. -/
theorem ttdStorageCount_le {k n : ℕ} {r : Fin (k + 1) → ℕ} {rMax : ℕ}
    (hr0 : r 0 = 1) (hrk : r (Fin.last k) = 1) (h1 : 1 ≤ rMax)
    (hint : ∀ p : Fin (k + 1), 0 < p.1 → p.1 < k → r p ≤ rMax) :
    ttdStorageCount k n r ≤ k * n * rMax ^ 2 := by
  rw [ttdStorageCount]
  refine TensorTrain.storageCount_le_mul_sq (fun _ ↦ le_rfl) fun p ↦ ?_
  by_cases hp0 : p.1 = 0
  · have hp : p = 0 := Fin.ext hp0; rw [hp, hr0]; exact h1
  · by_cases hpk : p.1 = k
    · have hp : p = Fin.last k := Fin.ext hpk; rw [hp, hrk]; exact h1
    · exact hint p (Nat.pos_of_ne_zero hp0) (by have := p.2; omega)

/-! ### 5. Intended-domain witnesses and negative sharpness checks -/

/-- Non-degenerate intended-domain witness: explicit almost symmetric (and non-fully-symmetric)
third-order tensor `𝒜` on `Fin 2` (cubic HPDS in 2D), verifying `IsAlmostSymmetric 𝒜`,
`¬ IsSymmetricTensor 𝒜`, and exact reconstruction of `hpdsDrift` via `lastModeMatricize` and
`ttdHpdsDrift`. -/
theorem exists_nonSymmetric_almostSymmetric_witness_fin_two :
    ∃ (𝒜 : CubicOrderTensor 3 2),
      IsAlmostSymmetric 𝒜 ∧ ¬ IsSymmetricTensor 𝒜 ∧
      (∀ x : Fin 2 → ℝ, lastModeMatricize 𝒜 *ᵥ kroneckerVecPow x 2 = hpdsDrift 𝒜 x) ∧
      ∃ T : TensorTrain.TTDecomposition 3 (fun _ ↦ 2) (optimalTTRanks 𝒜) ℝ,
        T.eval = 𝒜 ∧ (∀ x : Fin 2 → ℝ, ttdHpdsDrift T x = hpdsDrift 𝒜 x) := by
  let 𝒜 : CubicOrderTensor 3 2 := fun j ↦
    if j 2 = 0 then (if j 0 = 0 ∧ j 1 = 0 then 1 else 0)
    else (if j 0 = j 1 then 1 else 0)
  have halm : IsAlmostSymmetric 𝒜 := by
    intro σ idx i
    have hσ : σ = 1 ∨ σ = Equiv.swap 0 1 := by
      rcases h0 : σ 0 with ⟨v0, hv0⟩
      rcases h1 : σ 1 with ⟨v1, hv1⟩
      have hne : v0 ≠ v1 := fun heq ↦ by
        have : σ 0 = σ 1 := by rw [h0, h1]; exact Fin.ext heq
        exact absurd (σ.injective this) (by decide)
      interval_cases v0 <;> interval_cases v1
      · exact absurd rfl hne
      · left; ext q; fin_cases q <;> simp [h0, h1]
      · right; ext q; fin_cases q <;> simp [h0, h1]
      · exact absurd rfl hne
    rcases hσ with rfl | rfl
    · simp
    · rcases hi : i with ⟨vi, hvi⟩
      rcases h0 : idx 0 with ⟨v0, hv0⟩
      rcases h1 : idx 1 with ⟨v1, hv1⟩
      have h𝒜01 : ∀ a b c : Fin 2, 𝒜 (Fin.snoc (![a, b] : Fin 2 → Fin 2) c) =
          if c = 0 then (if a = 0 ∧ b = 0 then 1 else 0) else (if a = b then 1 else 0) :=
        fun a b c ↦ rfl
      have hidx : idx = ![idx 0, idx 1] := by funext q; fin_cases q <;> rfl
      have hidx' : idx ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = ![idx 1, idx 0] := by
        funext q; fin_cases q <;> simp
      rw [hidx', h𝒜01, hidx, h𝒜01]
      interval_cases vi <;> interval_cases v0 <;> interval_cases v1 <;>
        simp [h0, h1]
  have hnot : ¬ IsSymmetricTensor 𝒜 := by
    intro hsym
    have h0 := hsym (Equiv.swap 0 2) ![0, 0, 1]
    simp [𝒜, Equiv.swap_apply_def] at h0
  obtain ⟨T, hT⟩ := exists_exactTTD_optimalRanks (by decide : 1 ≤ 3) 𝒜
  refine ⟨𝒜, halm, hnot, fun x ↦ lastModeMatricize_mulVec_kroneckerVecPow 𝒜 x,
    T, hT, fun x ↦ by rw [ttdHpdsDrift_eq_hpdsDrift, hT]⟩

/-- Negative sharpness witness: `IsAlmostSymmetric` fails for a bilinear tensor whose first two
modes are not symmetric. -/
theorem exists_not_isAlmostSymmetric_fin_two :
    ∃ 𝒜 : CubicOrderTensor 3 2, ¬ IsAlmostSymmetric 𝒜 := by
  let 𝒜 : CubicOrderTensor 3 2 := fun j ↦ if j 0 = 0 ∧ j 1 = 1 then 1 else 0
  refine ⟨𝒜, fun h ↦ ?_⟩
  have h1 := h (Equiv.swap 0 1) ![0, 1] 0
  simp [𝒜] at h1

end Papers.arxiv_2503_17774

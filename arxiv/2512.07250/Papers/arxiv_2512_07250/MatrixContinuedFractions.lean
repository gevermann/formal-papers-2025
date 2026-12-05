module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloslav Znojil, "Non-Hermitian
   Bose-Hubbard-like quantum models", arXiv:2512.07250 (v1), https://arxiv.org/abs/2512.07250,
   DOI: https://doi.org/10.1088/1742-6596/3152/1/012023. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (CC-BY-4.0, https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Matrix Continued Fractions for Block-Tridiagonal Hamiltonians

This module formalizes block-tridiagonal matrix factorizations, upward and downward matrix
continued fractions, secular determinant reductions, and boundary resolvent blocks for finite
block-tridiagonal Hamiltonians (Section 5.1 of `arXiv:2512.07250v1`). Doubly-infinite and
bidirectional `[-M, N]` models (Section 5.2) are formalized in `DoublyInfiniteModels.lean`.

## Main declarations

- `blockFlatten`, `blockTridiag`, `blockUpperBidiag`, `blockLowerBidiag`,
  `det_blockFlatten_blockUpperBidiag`, `det_blockFlatten_blockLowerBidiag`: flattening of block
  matrices, finite block-tridiagonal matrices, and unit block-bidiagonal matrices of determinant
  one.
- `mcfUpwardDenom`, `mcfUpward`, `blockTridiag_sub_scalar_eq_ufl`,
  `blockFlatten_blockTridiag_sub_scalar_eq_ufl`, `det_blockFlatten_blockTridiag_sub_scalar`,
  `secular_blockTridiag_iff`, `blockGreensFunction_zero_zero_eq_mcfUpward`: backward matrix
  continued-fraction recurrence, block $\mathbb{U}\mathcal{F}\mathbb{L}$ factorization, secular
  determinant reduction, and the $(0,0)$ resolvent block.
- `mcfDownwardDenom`, `mcfDownward`, `blockTridiag_sub_scalar_eq_ldu`,
  `blockGreensFunction_last_last_eq_mcfDownward`: forward matrix continued-fraction recurrence,
  block $\mathbb{L}\mathcal{F}\mathbb{U}$ factorization, and the bottom-right resolvent block.

## Source correspondence

- Block-tridiagonal factorization ansatz and unit block-bidiagonal factors: `\label{alfinkit}`,
  `\label{blowkit}` (Section 5.1).
- Upward matrix continued-fraction recurrence and secular equation: `\label{macf}` (Section 5.1).
- Downward matrix continued-fraction recurrence on finite left truncations: `\label{biucf}`
  (Section 5.2).
-/

@[expose] public section

namespace Papers.arxiv_2512_07250

open scoped Matrix

/-! ### Block Matrices and Flattening -/

/-- Flatten an `ι × ι` block matrix whose entries are `d × d` matrices into an
`(ι × Fin d) × (ι × Fin d)` scalar matrix. -/
def blockFlatten {ι : Type*} {d : ℕ} {R : Type*}
    (M : Matrix ι ι (Matrix (Fin d) (Fin d) R)) :
    Matrix (ι × Fin d) (ι × Fin d) R :=
  Matrix.of fun p q ↦ M p.1 q.1 p.2 q.2

@[simp]
theorem blockFlatten_apply {ι : Type*} {d : ℕ} {R : Type*}
    (M : Matrix ι ι (Matrix (Fin d) (Fin d) R)) (p q : ι × Fin d) :
    blockFlatten M p q = M p.1 q.1 p.2 q.2 :=
  rfl

theorem blockFlatten_injective {ι : Type*} {d : ℕ} {R : Type*} :
    Function.Injective (@blockFlatten ι d R) := by
  intro M N h
  ext i j α β
  exact congrFun (congrFun h (i, α)) (j, β)

@[simp]
theorem blockFlatten_zero {ι : Type*} {d : ℕ} {R : Type*} [Zero R] :
    blockFlatten (0 : Matrix ι ι (Matrix (Fin d) (Fin d) R)) = 0 := by
  ext p q
  rfl

@[simp]
theorem blockFlatten_one {ι : Type*} [DecidableEq ι] {d : ℕ} {R : Type*} [Zero R] [One R] :
    blockFlatten (1 : Matrix ι ι (Matrix (Fin d) (Fin d) R)) = 1 := by
  ext ⟨i, α⟩ ⟨j, β⟩
  by_cases hij : i = j
  · subst hij
    by_cases hαβ : α = β
    · subst hαβ; simp [blockFlatten]
    · simp [blockFlatten, hαβ]
  · have hne : (i, α) ≠ (j, β) := fun h ↦ hij (congrArg Prod.fst h)
    simp [blockFlatten, hij, hne]

@[simp]
theorem blockFlatten_add {ι : Type*} {d : ℕ} {R : Type*} [Add R]
    (M N : Matrix ι ι (Matrix (Fin d) (Fin d) R)) :
    blockFlatten (M + N) = blockFlatten M + blockFlatten N := by
  ext p q
  rfl

@[simp]
theorem blockFlatten_sub {ι : Type*} {d : ℕ} {R : Type*} [Sub R]
    (M N : Matrix ι ι (Matrix (Fin d) (Fin d) R)) :
    blockFlatten (M - N) = blockFlatten M - blockFlatten N := by
  ext p q
  rfl

@[simp]
theorem blockFlatten_smul_one {ι : Type*} [DecidableEq ι] {d : ℕ} {R : Type*}
    [Semiring R] (σ : R) :
    blockFlatten (σ • (1 : Matrix ι ι (Matrix (Fin d) (Fin d) R))) =
      σ • (1 : Matrix (ι × Fin d) (ι × Fin d) R) := by
  ext ⟨i, α⟩ ⟨j, β⟩
  by_cases hij : i = j
  · subst hij
    by_cases hαβ : α = β
    · subst hαβ; simp [blockFlatten]
    · simp [blockFlatten, hαβ]
  · have hne : (i, α) ≠ (j, β) := fun h ↦ hij (congrArg Prod.fst h)
    simp [blockFlatten, hij, hne]

@[simp]
theorem blockFlatten_mul {ι : Type*} [Fintype ι] {d : ℕ} {R : Type*}
    [NonUnitalNonAssocSemiring R]
    (M N : Matrix ι ι (Matrix (Fin d) (Fin d) R)) :
    blockFlatten (M * N) = blockFlatten M * blockFlatten N := by
  ext ⟨i, α⟩ ⟨j, β⟩
  simp only [blockFlatten, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.sum_apply]

/-- Determinant of a flattened block-diagonal matrix equals the product of the determinants of
its diagonal blocks. -/
theorem det_blockFlatten_diagonal {d : ℕ} {R : Type*} [CommRing R] :
    ∀ {n : ℕ} (D : Fin n → Matrix (Fin d) (Fin d) R),
      (blockFlatten (Matrix.diagonal D)).det = ∏ i : Fin n, (D i).det
  | 0, D => by
    have hempty : IsEmpty (Fin 0 × Fin d) := inferInstance
    rw [Matrix.det_isEmpty, Finset.univ_eq_empty, Finset.prod_empty]
  | n + 1, D => by
    let e : Fin (n + 1) × Fin d ≃ Fin d ⊕ (Fin n × Fin d) :=
      { toFun := fun ⟨i, α⟩ ↦ Fin.cases (Sum.inl α) (fun k ↦ Sum.inr (k, α)) i
        invFun := fun s ↦ match s with
          | Sum.inl α => (0, α)
          | Sum.inr (k, α) => (k.succ, α)
        left_inv := fun ⟨i, α⟩ ↦ by cases i using Fin.cases <;> rfl
        right_inv := fun s ↦ by rcases s with α | ⟨k, α⟩ <;> rfl }
    have hblock :
        (blockFlatten (Matrix.diagonal D)).reindex e e =
          Matrix.fromBlocks (D 0) 0 0
            (blockFlatten (Matrix.diagonal fun k : Fin n ↦ D k.succ)) := by
      ext x y
      rcases x with α | ⟨i, α⟩ <;> rcases y with β | ⟨j, β⟩
      · simp [e, blockFlatten]
      · simp [e, blockFlatten, (Fin.succ_ne_zero j).symm]
      · simp [e, blockFlatten]
      · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, blockFlatten_apply,
          Matrix.fromBlocks_apply₂₂, e, Equiv.coe_fn_symm_mk]
        by_cases hij : i = j
        · subst hij; simp [Matrix.diagonal]
        · have hsucc : i.succ ≠ j.succ := fun h ↦ hij (Fin.succ_inj.mp h)
          simp [Matrix.diagonal, hij, hsucc]
    rw [← Matrix.det_reindex_self e, hblock, Matrix.det_fromBlocks_zero₁₂,
      det_blockFlatten_diagonal (fun k : Fin n ↦ D k.succ), Fin.prod_univ_succ]

/-- Construct an `N × N` block-tridiagonal matrix with diagonal blocks `A`, superdiagonal blocks
`B`, and subdiagonal blocks `C`. -/
def blockTridiag {R : Type*} [Zero R] (N d : ℕ)
    (A : Fin N → Matrix (Fin d) (Fin d) R)
    (B C : Fin (N - 1) → Matrix (Fin d) (Fin d) R) :
    Matrix (Fin N) (Fin N) (Matrix (Fin d) (Fin d) R) :=
  Matrix.of fun i j ↦
    if _h0 : i = j then A i
    else if h1 : j.val = i.val + 1 then B ⟨i.val, by omega⟩
    else if h2 : i.val = j.val + 1 then C ⟨j.val, by omega⟩
    else 0

@[simp]
theorem blockTridiag_apply_diag {R : Type*} [Zero R] (N d : ℕ)
    (A : Fin N → Matrix (Fin d) (Fin d) R)
    (B C : Fin (N - 1) → Matrix (Fin d) (Fin d) R) (i : Fin N) :
    blockTridiag N d A B C i i = A i := by
  simp [blockTridiag]

theorem blockTridiag_apply_superdiag {R : Type*} [Zero R] (N d : ℕ)
    (A : Fin N → Matrix (Fin d) (Fin d) R)
    (B C : Fin (N - 1) → Matrix (Fin d) (Fin d) R) (i j : Fin N) (h : j.val = i.val + 1) :
    blockTridiag N d A B C i j = B ⟨i.val, by omega⟩ := by
  have hij : i ≠ j := fun heq ↦ by subst heq; omega
  simp [blockTridiag, hij, h]

theorem blockTridiag_apply_subdiag {R : Type*} [Zero R] (N d : ℕ)
    (A : Fin N → Matrix (Fin d) (Fin d) R)
    (B C : Fin (N - 1) → Matrix (Fin d) (Fin d) R) (i j : Fin N) (h : i.val = j.val + 1) :
    blockTridiag N d A B C i j = C ⟨j.val, by omega⟩ := by
  have hij : i ≠ j := fun heq ↦ by subst heq; omega
  have h1 : ¬ j.val = i.val + 1 := by omega
  rw [blockTridiag, Matrix.of_apply, dite_eq_right hij, dite_eq_right h1, dite_eq_left h]

theorem blockTridiag_apply_of_one_lt {R : Type*} [Zero R] (N d : ℕ)
    (A : Fin N → Matrix (Fin d) (Fin d) R)
    (B C : Fin (N - 1) → Matrix (Fin d) (Fin d) R) (i j : Fin N)
    (h : 1 < Int.natAbs ((i.val : ℤ) - (j.val : ℤ))) :
    blockTridiag N d A B C i j = 0 := by
  have hij : i ≠ j := fun heq ↦ by subst heq; simp at h
  have h1 : ¬ j.val = i.val + 1 := by omega
  have h2 : ¬ i.val = j.val + 1 := by omega
  simp [blockTridiag, hij, h1, h2]

/-- Unit block-upper-bidiagonal `N × N` matrix with identity blocks on the main diagonal and
`-U idx` on the superdiagonal `(idx, idx + 1)`. -/
def blockUpperBidiag {R : Type*} [Zero R] [One R] [Neg R] (N d : ℕ)
    (U : Fin (N - 1) → Matrix (Fin d) (Fin d) R) :
    Matrix (Fin N) (Fin N) (Matrix (Fin d) (Fin d) R) :=
  Matrix.of fun i j ↦
    if _h0 : i = j then 1
    else if h1 : j.val = i.val + 1 then -U ⟨i.val, by omega⟩
    else 0

/-- Unit block-lower-bidiagonal `N × N` matrix with identity blocks on the main diagonal and
`-V idx` on the subdiagonal `(idx + 1, idx)`. -/
def blockLowerBidiag {R : Type*} [Zero R] [One R] [Neg R] (N d : ℕ)
    (V : Fin (N - 1) → Matrix (Fin d) (Fin d) R) :
    Matrix (Fin N) (Fin N) (Matrix (Fin d) (Fin d) R) :=
  Matrix.of fun i j ↦
    if _h0 : i = j then 1
    else if h1 : i.val = j.val + 1 then -V ⟨j.val, by omega⟩
    else 0

/-- The flattened determinant of a unit block-upper-bidiagonal matrix is `1`. -/
theorem det_blockFlatten_blockUpperBidiag {R : Type*} [CommRing R] (N d : ℕ)
    (U : Fin (N - 1) → Matrix (Fin d) (Fin d) R) :
    (blockFlatten (blockUpperBidiag N d U)).det = 1 := by
  let M' : Matrix (Fin (N * d)) (Fin (N * d)) R :=
    (blockFlatten (blockUpperBidiag N d U)).submatrix
      finProdFinEquiv.symm finProdFinEquiv.symm
  have htri : M'.IsUpperTriangular := by
    intro a b hab
    have hab_val : b.val < a.val := hab
    let p := finProdFinEquiv.symm a
    let q := finProdFinEquiv.symm b
    have hp : p.1.val * d + p.2.val = a.val := by
      have h : (finProdFinEquiv p).val = a.val :=
        congrArg Fin.val (finProdFinEquiv.apply_symm_apply a)
      dsimp only [finProdFinEquiv, Equiv.coe_fn_mk] at h
      rw [Nat.add_comm, Nat.mul_comm d] at h
      exact h
    have hq : q.1.val * d + q.2.val = b.val := by
      have h : (finProdFinEquiv q).val = b.val :=
        congrArg Fin.val (finProdFinEquiv.apply_symm_apply b)
      dsimp only [finProdFinEquiv, Equiv.coe_fn_mk] at h
      rw [Nat.add_comm, Nat.mul_comm d] at h
      exact h
    have hq_le_p : q.1.val ≤ p.1.val := by
      by_contra hlt
      have h1 : (p.1.val + 1) * d ≤ q.1.val * d := Nat.mul_le_mul_right d (by omega)
      have h2 : p.2.val < d := p.2.isLt
      nlinarith
    dsimp only [M', Matrix.submatrix_apply, blockFlatten_apply]
    change blockUpperBidiag N d U p.1 q.1 p.2 q.2 = 0
    rcases lt_or_eq_of_le hq_le_p with hlt | heq
    · have hne : p.1 ≠ q.1 := fun h ↦ by have := congrArg Fin.val h; omega
      have hnot : ¬ q.1.val = p.1.val + 1 := by omega
      simp [blockUpperBidiag, hne, hnot]
    · have hp1 : p.1 = q.1 := Fin.ext heq.symm
      have hne2 : p.2 ≠ q.2 := fun h ↦ by
        have h2 := congrArg Fin.val h
        have hab_eq : a.val = b.val := by rw [← hp, ← hq, heq, h2]
        omega
      rw [blockUpperBidiag, Matrix.of_apply, dite_eq_left hp1, Matrix.one_apply_ne hne2]
  have hdet : M'.det = 1 := by
    refine (Matrix.det_of_isUpperTriangular htri).trans ?_
    exact Finset.prod_eq_one fun a _ ↦ by simp [M', blockFlatten, blockUpperBidiag]
  rw [← Matrix.det_submatrix_equiv_self finProdFinEquiv.symm, ← hdet]

/-- The flattened determinant of a unit block-lower-bidiagonal matrix is `1`. -/
theorem det_blockFlatten_blockLowerBidiag {R : Type*} [CommRing R] (N d : ℕ)
    (V : Fin (N - 1) → Matrix (Fin d) (Fin d) R) :
    (blockFlatten (blockLowerBidiag N d V)).det = 1 := by
  let M' : Matrix (Fin (N * d)) (Fin (N * d)) R :=
    (blockFlatten (blockLowerBidiag N d V)).submatrix
      finProdFinEquiv.symm finProdFinEquiv.symm
  have htri : M'.IsLowerTriangular := by
    intro a b hab
    have hab_val : a.val < b.val := hab
    let p := finProdFinEquiv.symm a
    let q := finProdFinEquiv.symm b
    have hp : p.1.val * d + p.2.val = a.val := by
      have h : (finProdFinEquiv p).val = a.val :=
        congrArg Fin.val (finProdFinEquiv.apply_symm_apply a)
      dsimp only [finProdFinEquiv, Equiv.coe_fn_mk] at h
      rw [Nat.add_comm, Nat.mul_comm d] at h
      exact h
    have hq : q.1.val * d + q.2.val = b.val := by
      have h : (finProdFinEquiv q).val = b.val :=
        congrArg Fin.val (finProdFinEquiv.apply_symm_apply b)
      dsimp only [finProdFinEquiv, Equiv.coe_fn_mk] at h
      rw [Nat.add_comm, Nat.mul_comm d] at h
      exact h
    have hp_le_q : p.1.val ≤ q.1.val := by
      by_contra hlt
      have h1 : (q.1.val + 1) * d ≤ p.1.val * d := Nat.mul_le_mul_right d (by omega)
      have h2 : q.2.val < d := q.2.isLt
      nlinarith
    dsimp only [M', Matrix.submatrix_apply, blockFlatten_apply]
    change blockLowerBidiag N d V p.1 q.1 p.2 q.2 = 0
    rcases lt_or_eq_of_le hp_le_q with hlt | heq
    · have hne : p.1 ≠ q.1 := fun h ↦ by have := congrArg Fin.val h; omega
      have hnot : ¬ p.1.val = q.1.val + 1 := by omega
      simp [blockLowerBidiag, hne, hnot]
    · have hp1 : p.1 = q.1 := Fin.ext heq
      have hne2 : p.2 ≠ q.2 := fun h ↦ by
        have h2 := congrArg Fin.val h
        have hab_eq : a.val = b.val := by rw [← hp, ← hq, heq, h2]
        omega
      rw [blockLowerBidiag, Matrix.of_apply, dite_eq_left hp1, Matrix.one_apply_ne hne2]
  have hdet : M'.det = 1 := by
    refine (Matrix.det_of_isLowerTriangular M' htri).trans ?_
    exact Finset.prod_eq_one fun a _ ↦ by simp [M', blockFlatten, blockLowerBidiag]
  rw [← Matrix.det_submatrix_equiv_self finProdFinEquiv.symm, ← hdet]

/-! ### Upward Matrix Continued Fractions and Block UFL Factorization -/

/-- Backward (upward) matrix continued-fraction denominator $F_k^{-1}$ computed from
$k = N - 1$ down to $0$. -/
noncomputable def mcfUpwardDenom {𝔽 : Type*} [Field 𝔽] {N d : ℕ}
    (A : Fin N → Matrix (Fin d) (Fin d) 𝔽)
    (B C : Fin (N - 1) → Matrix (Fin d) (Fin d) 𝔽)
    (σ : 𝔽) (k : Fin N) : Matrix (Fin d) (Fin d) 𝔽 :=
  if hk : k.val + 1 < N then
    let k' : Fin N := ⟨k.val + 1, hk⟩
    let idx : Fin (N - 1) := ⟨k.val, by omega⟩
    A k - σ • 1 - B idx * (mcfUpwardDenom A B C σ k')⁻¹ * C idx
  else
    A k - σ • 1
termination_by N - 1 - k.val
decreasing_by
  omega

/-- Backward (upward) matrix continued-fraction iterate $F_k = (F_k^{-1})^{-1}$ computed from
$k = N - 1$ down to $0$. -/
noncomputable def mcfUpward {𝔽 : Type*} [Field 𝔽] {N d : ℕ}
    (A : Fin N → Matrix (Fin d) (Fin d) 𝔽)
    (B C : Fin (N - 1) → Matrix (Fin d) (Fin d) 𝔽)
    (σ : 𝔽) (k : Fin N) : Matrix (Fin d) (Fin d) 𝔽 :=
  (mcfUpwardDenom A B C σ k)⁻¹

theorem mcfUpward_def {𝔽 : Type*} [Field 𝔽] {N d : ℕ}
    (A : Fin N → Matrix (Fin d) (Fin d) 𝔽)
    (B C : Fin (N - 1) → Matrix (Fin d) (Fin d) 𝔽)
    (σ : 𝔽) (k : Fin N) :
    mcfUpward A B C σ k = (mcfUpwardDenom A B C σ k)⁻¹ :=
  rfl

theorem mcfUpwardDenom_last {𝔽 : Type*} [Field 𝔽] {N d : ℕ}
    (A : Fin N → Matrix (Fin d) (Fin d) 𝔽)
    (B C : Fin (N - 1) → Matrix (Fin d) (Fin d) 𝔽)
    (σ : 𝔽) (k : Fin N) (hk : k.val + 1 = N) :
    mcfUpwardDenom A B C σ k = A k - σ • 1 := by
  rw [mcfUpwardDenom, dite_eq_right]
  intro h
  omega

theorem mcfUpwardDenom_step {𝔽 : Type*} [Field 𝔽] {N d : ℕ}
    (A : Fin N → Matrix (Fin d) (Fin d) 𝔽)
    (B C : Fin (N - 1) → Matrix (Fin d) (Fin d) 𝔽)
    (σ : 𝔽) (k : Fin N) (hk : k.val + 1 < N) :
    mcfUpwardDenom A B C σ k =
      A k - σ • 1 -
        B ⟨k.val, by omega⟩ * mcfUpward A B C σ ⟨k.val + 1, hk⟩ * C ⟨k.val, by omega⟩ := by
  rw [mcfUpwardDenom, dite_eq_left hk]
  rfl

@[local simp]
private lemma mul_diagonal_mul_apply {R : Type*} [Semiring R] {N : ℕ}
    (U L : Matrix (Fin N) (Fin N) R) (D : Fin N → R) (i j : Fin N) :
    (U * Matrix.diagonal D * L) i j = ∑ m : Fin N, U i m * D m * L m j := by
  simp [Matrix.mul_apply, Matrix.diagonal]

private lemma inv_mul_cancel_of_isUnit_matrix {𝔽 : Type*} [Field 𝔽] {d : ℕ}
    {M : Matrix (Fin d) (Fin d) 𝔽} (hM : IsUnit M) :
    M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM)

private lemma mul_inv_cancel_of_isUnit_matrix {𝔽 : Type*} [Field 𝔽] {d : ℕ}
    {M : Matrix (Fin d) (Fin d) 𝔽} (hM : IsUnit M) :
    M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)

/-- Exact block $\mathbb{U}\mathbb{F}\mathbb{L}$ bidiagonal factorization of the shifted
block-tridiagonal matrix $\mathbb{H} - \sigma \mathbb{I}$ whenever all tail matrix
continued-fraction denominators $F_k^{-1}$ ($k \ge 1$) are invertible. -/
theorem blockTridiag_sub_scalar_eq_ufl {𝔽 : Type*} [Field 𝔽] (N d : ℕ)
    (A : Fin N → Matrix (Fin d) (Fin d) 𝔽)
    (B C : Fin (N - 1) → Matrix (Fin d) (Fin d) 𝔽) (σ : 𝔽)
    (hden : ∀ k : Fin N, 0 < k.val → IsUnit (mcfUpwardDenom A B C σ k)) :
    let U : Fin (N - 1) → Matrix (Fin d) (Fin d) 𝔽 :=
      fun idx ↦ -B idx * mcfUpward A B C σ ⟨idx.val + 1, by omega⟩
    let V : Fin (N - 1) → Matrix (Fin d) (Fin d) 𝔽 :=
      fun idx ↦ -mcfUpward A B C σ ⟨idx.val + 1, by omega⟩ * C idx
    let D : Matrix (Fin N) (Fin N) (Matrix (Fin d) (Fin d) 𝔽) :=
      Matrix.diagonal (mcfUpwardDenom A B C σ)
    blockTridiag N d A B C - σ • 1 = blockUpperBidiag N d U * D * blockLowerBidiag N d V := by
  intro U V D
  refine Matrix.ext fun i j ↦ ?_
  dsimp only [D]
  rw [mul_diagonal_mul_apply]
  have hU_supp : ∀ m : Fin N, m.val ≠ i.val → m.val ≠ i.val + 1 →
      blockUpperBidiag N d U i m = 0 := by
    intro m hm0 hm1
    have hne : i ≠ m := fun h ↦ hm0 (congrArg Fin.val h).symm
    simp [blockUpperBidiag, hne, hm1]
  have hL_supp : ∀ m : Fin N, m.val ≠ j.val → m.val ≠ j.val + 1 →
      blockLowerBidiag N d V m j = 0 := by
    intro m hm0 hm1
    have hne : m ≠ j := fun h ↦ hm0 (congrArg Fin.val h)
    simp [blockLowerBidiag, hne, hm1]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i.val + 1 < N
    · let i' : Fin N := ⟨i.val + 1, hi⟩
      have hne_ii' : i ≠ i' := fun h ↦ by have := congrArg Fin.val h; dsimp [i'] at this; omega
      rw [Finset.sum_eq_add i i' hne_ii']
      · have hUi : blockUpperBidiag N d U i i = 1 := by simp [blockUpperBidiag]
        have hLi : blockLowerBidiag N d V i i = 1 := by simp [blockLowerBidiag]
        have hUi' : blockUpperBidiag N d U i i' =
            B ⟨i.val, by omega⟩ * mcfUpward A B C σ i' := by
          simp [blockUpperBidiag, hne_ii', i', U]
        have hLi' : blockLowerBidiag N d V i' i =
            mcfUpward A B C σ i' * C ⟨i.val, by omega⟩ := by
          simp [blockLowerBidiag, hne_ii'.symm, i', V]
        have hvd : mcfUpward A B C σ i' * mcfUpwardDenom A B C σ i' = 1 :=
          inv_mul_cancel_of_isUnit_matrix (hden i' (by dsimp [i']; omega))
        rw [hUi, hLi, hUi', hLi', one_mul, mul_one]
        simp only [Matrix.sub_apply, blockTridiag_apply_diag, Matrix.smul_apply,
          Matrix.one_apply_eq]
        have hd_i := mcfUpwardDenom_step A B C σ i hi
        have hterm :
            (B ⟨i.val, by omega⟩ * mcfUpward A B C σ i') * mcfUpwardDenom A B C σ i' *
              (mcfUpward A B C σ i' * C ⟨i.val, by omega⟩) =
              B ⟨i.val, by omega⟩ * mcfUpward A B C σ i' * C ⟨i.val, by omega⟩ := by
          calc
            _ = B ⟨i.val, by omega⟩ *
                  (mcfUpward A B C σ i' * mcfUpwardDenom A B C σ i') *
                  (mcfUpward A B C σ i' * C ⟨i.val, by omega⟩) := by
                simp only [Matrix.mul_assoc]
            _ = B ⟨i.val, by omega⟩ * 1 *
                  (mcfUpward A B C σ i' * C ⟨i.val, by omega⟩) := by rw [hvd]
            _ = _ := by simp only [Matrix.mul_one, Matrix.mul_assoc]
        rw [hterm, hd_i]
        noncomm_ring
      · intro m _ hm
        rw [hU_supp m (fun h ↦ hm.1 (Fin.ext h)) (fun h ↦ hm.2 (Fin.ext h)), zero_mul, zero_mul]
      · simp
      · simp
    · rw [Finset.sum_eq_single i]
      · have hUi : blockUpperBidiag N d U i i = 1 := by simp [blockUpperBidiag]
        have hLi : blockLowerBidiag N d V i i = 1 := by simp [blockLowerBidiag]
        rw [hUi, hLi, one_mul, mul_one]
        simp only [Matrix.sub_apply, blockTridiag_apply_diag, Matrix.smul_apply,
          Matrix.one_apply_eq]
        exact (mcfUpwardDenom_last A B C σ i (by omega)).symm
      · intro m _ hm_i
        rw [hU_supp m (fun h ↦ hm_i (Fin.ext h)) (by omega), zero_mul, zero_mul]
      · intro hi_mem
        exact False.elim (hi_mem (Finset.mem_univ i))
  · by_cases h1 : j.val = i.val + 1
    · rw [Finset.sum_eq_single j]
      · have hUj : blockUpperBidiag N d U i j =
            B ⟨i.val, by omega⟩ * mcfUpward A B C σ j := by
          have hj_eq : j = ⟨i.val + 1, by omega⟩ := Fin.ext h1
          simp [blockUpperBidiag, hij, h1, U, ← hj_eq]
        have hLj : blockLowerBidiag N d V j j = 1 := by simp [blockLowerBidiag]
        have hvd : mcfUpward A B C σ j * mcfUpwardDenom A B C σ j = 1 :=
          inv_mul_cancel_of_isUnit_matrix (hden j (by omega))
        rw [hUj, hLj, mul_one]
        simp only [Matrix.sub_apply, blockTridiag_apply_superdiag N d A B C i j h1,
          Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero, sub_zero]
        calc
          B ⟨i.val, by omega⟩ =
              B ⟨i.val, by omega⟩ * (mcfUpward A B C σ j * mcfUpwardDenom A B C σ j) := by
            rw [hvd, Matrix.mul_one]
          _ = B ⟨i.val, by omega⟩ * mcfUpward A B C σ j * mcfUpwardDenom A B C σ j := by
            simp only [Matrix.mul_assoc]
      · intro m _ hmj
        by_cases hmi : m = i
        · subst hmi; rw [hL_supp m (by omega) (by omega), mul_zero]
        · rw [hU_supp m (fun h ↦ hmi (Fin.ext h)) (fun h ↦ hmj (Fin.ext (by omega))),
            zero_mul, zero_mul]
      · intro hj_mem
        exact False.elim (hj_mem (Finset.mem_univ j))
    · by_cases h2 : i.val = j.val + 1
      · rw [Finset.sum_eq_single i]
        · have hUi : blockUpperBidiag N d U i i = 1 := by simp [blockUpperBidiag]
          have hLi : blockLowerBidiag N d V i j =
              mcfUpward A B C σ i * C ⟨j.val, by omega⟩ := by
            have hi_eq : i = ⟨j.val + 1, by omega⟩ := Fin.ext h2
            simp [blockLowerBidiag, hij, h2, V, ← hi_eq]
          have hdv : mcfUpwardDenom A B C σ i * mcfUpward A B C σ i = 1 :=
            mul_inv_cancel_of_isUnit_matrix (hden i (by omega))
          rw [hUi, hLi, one_mul]
          simp only [Matrix.sub_apply, blockTridiag_apply_subdiag N d A B C i j h2,
            Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero, sub_zero]
          calc
            C ⟨j.val, by omega⟩ =
                (mcfUpwardDenom A B C σ i * mcfUpward A B C σ i) * C ⟨j.val, by omega⟩ := by
              rw [hdv, Matrix.one_mul]
            _ = mcfUpwardDenom A B C σ i *
                  (mcfUpward A B C σ i * C ⟨j.val, by omega⟩) := by
              simp only [Matrix.mul_assoc]
        · intro m _ hmi
          by_cases hm1 : m.val = i.val + 1
          · rw [hL_supp m (by omega) (by omega), mul_zero]
          · rw [hU_supp m (fun h ↦ hmi (Fin.ext h)) hm1, zero_mul, zero_mul]
        · intro hi_mem
          exact False.elim (hi_mem (Finset.mem_univ i))
      · have habs : 1 < Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) := by
          have : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
          omega
        simp only [Matrix.sub_apply, blockTridiag_apply_of_one_lt N d A B C i j habs,
          Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero, sub_zero]
        refine (Finset.sum_eq_zero fun m _ ↦ ?_).symm
        by_cases hmi : m.val = i.val ∨ m.val = i.val + 1
        · rw [hL_supp m (by omega) (by omega), mul_zero]
        · push Not at hmi
          rw [hU_supp m hmi.1 hmi.2, zero_mul, zero_mul]

/-- Flattened scalar-matrix form of `blockTridiag_sub_scalar_eq_ufl`. -/
theorem blockFlatten_blockTridiag_sub_scalar_eq_ufl {𝔽 : Type*} [Field 𝔽] (N d : ℕ)
    (A : Fin N → Matrix (Fin d) (Fin d) 𝔽)
    (B C : Fin (N - 1) → Matrix (Fin d) (Fin d) 𝔽) (σ : 𝔽)
    (hden : ∀ k : Fin N, 0 < k.val → IsUnit (mcfUpwardDenom A B C σ k)) :
    let U : Fin (N - 1) → Matrix (Fin d) (Fin d) 𝔽 :=
      fun idx ↦ -B idx * mcfUpward A B C σ ⟨idx.val + 1, by omega⟩
    let V : Fin (N - 1) → Matrix (Fin d) (Fin d) 𝔽 :=
      fun idx ↦ -mcfUpward A B C σ ⟨idx.val + 1, by omega⟩ * C idx
    let D : Matrix (Fin N) (Fin N) (Matrix (Fin d) (Fin d) 𝔽) :=
      Matrix.diagonal (mcfUpwardDenom A B C σ)
    blockFlatten (blockTridiag N d A B C) - σ • 1 =
      blockFlatten (blockUpperBidiag N d U) * blockFlatten D *
        blockFlatten (blockLowerBidiag N d V) := by
  intro U V D
  have h := congrArg blockFlatten (blockTridiag_sub_scalar_eq_ufl N d A B C σ hden)
  simpa only [blockFlatten_sub, blockFlatten_smul_one, blockFlatten_mul] using h

/-- Determinant of the flattened shifted block-tridiagonal matrix as the product of the
determinants of all upward matrix continued-fraction denominators. -/
theorem det_blockFlatten_blockTridiag_sub_scalar {𝔽 : Type*} [Field 𝔽] (N d : ℕ)
    (A : Fin N → Matrix (Fin d) (Fin d) 𝔽)
    (B C : Fin (N - 1) → Matrix (Fin d) (Fin d) 𝔽) (σ : 𝔽)
    (hden : ∀ k : Fin N, 0 < k.val → IsUnit (mcfUpwardDenom A B C σ k)) :
    (blockFlatten (blockTridiag N d A B C) - σ • 1).det =
      ∏ k : Fin N, (mcfUpwardDenom A B C σ k).det := by
  rw [blockFlatten_blockTridiag_sub_scalar_eq_ufl N d A B C σ hden]
  rw [Matrix.det_mul, Matrix.det_mul, det_blockFlatten_blockUpperBidiag,
    det_blockFlatten_blockLowerBidiag, det_blockFlatten_diagonal]
  ring

/-- Secular determinant reduction for block-tridiagonal Hamiltonians: when all tail denominators
$F_k^{-1}$ ($k \ge 1$) are invertible, $\det(\mathbb{H} - \sigma \mathbb{I}) = 0$ if and only
if $\det F_0^{-1}(\sigma) = 0$. -/
theorem secular_blockTridiag_iff {𝔽 : Type*} [Field 𝔽] (N d : ℕ) (hN : 1 ≤ N)
    (A : Fin N → Matrix (Fin d) (Fin d) 𝔽)
    (B C : Fin (N - 1) → Matrix (Fin d) (Fin d) 𝔽) (σ : 𝔽)
    (hden : ∀ k : Fin N, 0 < k.val → IsUnit (mcfUpwardDenom A B C σ k)) :
    (blockFlatten (blockTridiag N d A B C) - σ • 1).det = 0 ↔
      (mcfUpwardDenom A B C σ ⟨0, hN⟩).det = 0 := by
  rw [det_blockFlatten_blockTridiag_sub_scalar N d A B C σ hden, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨k, -, hk⟩
    by_cases hk0 : k.val = 0
    · have : k = ⟨0, hN⟩ := Fin.ext hk0
      rwa [← this]
    · have hunit_det : IsUnit (mcfUpwardDenom A B C σ k).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp (hden k (by omega))
      exact False.elim (hunit_det.ne_zero hk)
  · intro h0
    exact ⟨⟨0, hN⟩, Finset.mem_univ _, h0⟩

private lemma blockUpperBidiag_mul_col_zero_eq_one {R : Type*} [Ring R] {N d : ℕ} (hN : 1 ≤ N)
    (U : Fin (N - 1) → Matrix (Fin d) (Fin d) R)
    (Y : Matrix (Fin N) (Fin N) (Matrix (Fin d) (Fin d) R))
    (hUY : blockUpperBidiag N d U * Y = 1) :
    (∀ k : Fin N, 0 < k.val → Y k ⟨0, hN⟩ = 0) ∧ Y ⟨0, hN⟩ ⟨0, hN⟩ = 1 := by
  have hcol : ∀ (dist : ℕ) (k : Fin N), N - 1 - k.val = dist → 0 < k.val →
      Y k ⟨0, hN⟩ = 0 := by
    intro dist
    induction dist with
    | zero =>
      intro k hd hkpos
      have hk_last : ¬ k.val + 1 < N := by omega
      have h1 : (blockUpperBidiag N d U * Y) k ⟨0, hN⟩ = 0 := by
        rw [hUY]
        have hne : k ≠ ⟨0, hN⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
        simp [Matrix.one_apply_ne hne]
      rw [Matrix.mul_apply, Finset.sum_eq_single k] at h1
      · have hUk : blockUpperBidiag N d U k k = 1 := by simp [blockUpperBidiag]
        rwa [hUk, one_mul] at h1
      · intro m _ hmk
        have hne : k ≠ m := fun h ↦ hmk (Fin.ext (congrArg Fin.val h).symm)
        have hm1 : ¬ m.val = k.val + 1 := by omega
        have hUm : blockUpperBidiag N d U k m = 0 := by simp [blockUpperBidiag, hne, hm1]
        rw [hUm, zero_mul]
      · intro hk_mem
        exact False.elim (hk_mem (Finset.mem_univ k))
    | succ dist ih =>
      intro k hd hkpos
      have hk_lt : k.val + 1 < N := by omega
      let k' : Fin N := ⟨k.val + 1, hk_lt⟩
      have hk'_zero : Y k' ⟨0, hN⟩ = 0 := ih k' (by dsimp [k']; omega) (by dsimp [k']; omega)
      have hne_kk' : k ≠ k' := fun h ↦ by have := congrArg Fin.val h; dsimp [k'] at this; omega
      have h1 : (blockUpperBidiag N d U * Y) k ⟨0, hN⟩ = 0 := by
        rw [hUY]
        have hne : k ≠ ⟨0, hN⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
        simp [Matrix.one_apply_ne hne]
      rw [Matrix.mul_apply, Finset.sum_eq_add k k' hne_kk'] at h1
      · have hUk : blockUpperBidiag N d U k k = 1 := by simp [blockUpperBidiag]
        rw [hUk, one_mul, hk'_zero, mul_zero, add_zero] at h1
        exact h1
      · intro m _ hm
        have hne : k ≠ m := fun h ↦ hm.1 (Fin.ext (congrArg Fin.val h).symm)
        have hm1 : m.val ≠ k.val + 1 := fun h ↦ hm.2 (Fin.ext h)
        have hUm : blockUpperBidiag N d U k m = 0 := by simp [blockUpperBidiag, hne, hm1]
        rw [hUm, zero_mul]
      · simp
      · simp
  have hpos : ∀ k : Fin N, 0 < k.val → Y k ⟨0, hN⟩ = 0 :=
    fun k hk ↦ hcol (N - 1 - k.val) k rfl hk
  refine ⟨hpos, ?_⟩
  let k0 : Fin N := ⟨0, hN⟩
  have h1 : (blockUpperBidiag N d U * Y) k0 k0 = 1 := by rw [hUY]; simp
  rw [Matrix.mul_apply, Finset.sum_eq_single k0] at h1
  · have hUk0 : blockUpperBidiag N d U k0 k0 = 1 := by simp [blockUpperBidiag]
    rwa [hUk0, one_mul] at h1
  · intro m _ hmk0
    have hmpos : 0 < m.val := by have : m.val ≠ 0 := fun h ↦ hmk0 (Fin.ext h); omega
    rw [hpos m hmpos, mul_zero]
  · intro hk0_mem
    exact False.elim (hk0_mem (Finset.mem_univ k0))

/-- When all upward matrix continued-fraction denominators $F_k^{-1}$ ($0 \le k < N$) are
invertible, $\mathbb{H} - z \mathbb{I}$ is invertible and the $(0,0)$ $d \times d$ block of
$(\mathbb{H} - z \mathbb{I})^{-1}$ equals $F_0(z)$. -/
theorem blockGreensFunction_zero_zero_eq_mcfUpward {𝔽 : Type*} [Field 𝔽] (N d : ℕ) (hN : 1 ≤ N)
    (A : Fin N → Matrix (Fin d) (Fin d) 𝔽)
    (B C : Fin (N - 1) → Matrix (Fin d) (Fin d) 𝔽) (z : 𝔽)
    (hden : ∀ k : Fin N, IsUnit (mcfUpwardDenom A B C z k)) :
    IsUnit (blockFlatten (blockTridiag N d A B C) - z • 1) ∧
      ∀ α β : Fin d,
        ((blockFlatten (blockTridiag N d A B C) - z • 1)⁻¹) (⟨0, hN⟩, α) (⟨0, hN⟩, β) =
          mcfUpward A B C z ⟨0, hN⟩ α β := by
  have htail : ∀ k : Fin N, 0 < k.val → IsUnit (mcfUpwardDenom A B C z k) := fun k _ ↦ hden k
  have hdet_unit : IsUnit (blockFlatten (blockTridiag N d A B C) - z • 1).det := by
    rw [det_blockFlatten_blockTridiag_sub_scalar N d A B C z htail]
    exact Finset.prod_induction _ (fun x ↦ IsUnit x) (fun _ _ ha hb ↦ ha.mul hb) isUnit_one
      (fun k _ ↦ (Matrix.isUnit_iff_isUnit_det _).mp (hden k))
  have hunit : IsUnit (blockFlatten (blockTridiag N d A B C) - z • 1) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hdet_unit
  refine ⟨hunit, ?_⟩
  let U : Fin (N - 1) → Matrix (Fin d) (Fin d) 𝔽 :=
    fun idx ↦ -B idx * mcfUpward A B C z ⟨idx.val + 1, by omega⟩
  let V : Fin (N - 1) → Matrix (Fin d) (Fin d) 𝔽 :=
    fun idx ↦ -mcfUpward A B C z ⟨idx.val + 1, by omega⟩ * C idx
  let D : Matrix (Fin N) (Fin N) (Matrix (Fin d) (Fin d) 𝔽) :=
    Matrix.diagonal (mcfUpwardDenom A B C z)
  let X : Matrix (Fin N × Fin d) (Fin N × Fin d) 𝔽 :=
    (blockFlatten (blockTridiag N d A B C) - z • 1)⁻¹
  let X_blk : Matrix (Fin N) (Fin N) (Matrix (Fin d) (Fin d) 𝔽) :=
    Matrix.of fun i j ↦ Matrix.of fun α β ↦ X (i, α) (j, β)
  have hX_flat : blockFlatten X_blk = X := by ext ⟨i, α⟩ ⟨j, β⟩; rfl
  have hmul_inv :
      blockFlatten ((blockUpperBidiag N d U * D * blockLowerBidiag N d V) * X_blk) =
        blockFlatten (1 : Matrix (Fin N) (Fin N) (Matrix (Fin d) (Fin d) 𝔽)) := by
    rw [blockFlatten_mul, blockFlatten_mul, blockFlatten_mul]
    have hfl := blockFlatten_blockTridiag_sub_scalar_eq_ufl N d A B C z htail
    dsimp only at hfl
    rw [← hfl, hX_flat, blockFlatten_one]
    exact Matrix.mul_nonsing_inv _ hdet_unit
  have hassoc : blockUpperBidiag N d U * (D * (blockLowerBidiag N d V * X_blk)) = 1 := by
    simpa only [Matrix.mul_assoc] using blockFlatten_injective hmul_inv
  let k0 : Fin N := ⟨0, hN⟩
  have hY00 : (D * (blockLowerBidiag N d V * X_blk)) k0 k0 = 1 :=
    (blockUpperBidiag_mul_col_zero_eq_one hN U (D * (blockLowerBidiag N d V * X_blk)) hassoc).2
  have hLX00 : (blockLowerBidiag N d V * X_blk) k0 k0 = X_blk k0 k0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single k0]
    · have hLk0 : blockLowerBidiag N d V k0 k0 = 1 := by simp [blockLowerBidiag]
      rw [hLk0, one_mul]
    · intro m _ hmk0
      have hLm : blockLowerBidiag N d V k0 m = 0 := by
        simp [blockLowerBidiag, hmk0.symm, (by dsimp [k0]; omega : ¬ k0.val = m.val + 1)]
      rw [hLm, zero_mul]
    · intro hk0_mem
      exact False.elim (hk0_mem (Finset.mem_univ k0))
  rw [Matrix.mul_apply, Finset.sum_eq_single k0] at hY00
  · have hD0 : D k0 k0 = mcfUpwardDenom A B C z k0 := Matrix.diagonal_apply_eq _ k0
    rw [hD0, hLX00] at hY00
    have hX00 : X_blk k0 k0 = mcfUpward A B C z k0 := by
      rw [mcfUpward_def]
      exact (Matrix.inv_eq_right_inv hY00).symm
    intro α β
    exact congrFun (congrFun hX00 α) β
  · intro m _ hmk0
    have hDm : D k0 m = 0 := Matrix.diagonal_apply_ne _ hmk0.symm
    rw [hDm, zero_mul]
  · intro hk0_mem
    exact False.elim (hk0_mem (Finset.mem_univ k0))

/-! ### Downward Matrix Continued Fraction -/

/-- Forward (downward) matrix continued-fraction denominator $F_{-M+j}^{-1}$ computed from
$j = 0$ up to $M - 1$. -/
noncomputable def mcfDownwardDenom {𝔽 : Type*} [Field 𝔽] {M d : ℕ}
    (A : Fin M → Matrix (Fin d) (Fin d) 𝔽)
    (B C : Fin (M - 1) → Matrix (Fin d) (Fin d) 𝔽)
    (z : 𝔽) (j : Fin M) : Matrix (Fin d) (Fin d) 𝔽 :=
  match hj : j.val with
  | 0 => A j - z • 1
  | k + 1 =>
    let j' : Fin M := ⟨k, by omega⟩
    let idx : Fin (M - 1) := ⟨k, by omega⟩
    A j - z • 1 - C idx * (mcfDownwardDenom A B C z j')⁻¹ * B idx
termination_by j.val
decreasing_by
  omega

/-- Forward (downward) matrix continued-fraction iterate $F_{-M+j} = (F_{-M+j}^{-1})^{-1}$
computed from $j = 0$ up to $M - 1$. -/
noncomputable def mcfDownward {𝔽 : Type*} [Field 𝔽] {M d : ℕ}
    (A : Fin M → Matrix (Fin d) (Fin d) 𝔽)
    (B C : Fin (M - 1) → Matrix (Fin d) (Fin d) 𝔽)
    (z : 𝔽) (j : Fin M) : Matrix (Fin d) (Fin d) 𝔽 :=
  (mcfDownwardDenom A B C z j)⁻¹

theorem mcfDownward_def {𝔽 : Type*} [Field 𝔽] {M d : ℕ}
    (A : Fin M → Matrix (Fin d) (Fin d) 𝔽)
    (B C : Fin (M - 1) → Matrix (Fin d) (Fin d) 𝔽)
    (z : 𝔽) (j : Fin M) :
    mcfDownward A B C z j = (mcfDownwardDenom A B C z j)⁻¹ :=
  rfl

theorem mcfDownwardDenom_zero {𝔽 : Type*} [Field 𝔽] {M d : ℕ}
    (A : Fin M → Matrix (Fin d) (Fin d) 𝔽)
    (B C : Fin (M - 1) → Matrix (Fin d) (Fin d) 𝔽)
    (z : 𝔽) (j : Fin M) (hj : j.val = 0) :
    mcfDownwardDenom A B C z j = A j - z • 1 := by
  rw [mcfDownwardDenom]
  split
  · rfl
  · omega

theorem mcfDownwardDenom_succ {𝔽 : Type*} [Field 𝔽] {M d : ℕ}
    (A : Fin M → Matrix (Fin d) (Fin d) 𝔽)
    (B C : Fin (M - 1) → Matrix (Fin d) (Fin d) 𝔽)
    (z : 𝔽) (k : ℕ) (hk : k + 1 < M) :
    mcfDownwardDenom A B C z ⟨k + 1, hk⟩ =
      A ⟨k + 1, hk⟩ - z • 1 -
        C ⟨k, by omega⟩ * mcfDownward A B C z ⟨k, by omega⟩ * B ⟨k, by omega⟩ := by
  rw [mcfDownwardDenom]
  rfl

/-- Exact block $\mathbb{L}\mathbb{F}\mathbb{U}$ bidiagonal factorization of the shifted
block-tridiagonal matrix $\mathbb{H} - z \mathbb{I}$ whenever all non-final downward matrix
continued-fraction denominators $F_{-M+j}^{-1}$ ($j + 1 < M$) are invertible. -/
theorem blockTridiag_sub_scalar_eq_ldu {𝔽 : Type*} [Field 𝔽] (M d : ℕ)
    (A : Fin M → Matrix (Fin d) (Fin d) 𝔽)
    (B C : Fin (M - 1) → Matrix (Fin d) (Fin d) 𝔽) (z : 𝔽)
    (hden : ∀ j : Fin M, j.val + 1 < M → IsUnit (mcfDownwardDenom A B C z j)) :
    let V : Fin (M - 1) → Matrix (Fin d) (Fin d) 𝔽 :=
      fun idx ↦ -C idx * mcfDownward A B C z ⟨idx.val, by omega⟩
    let U : Fin (M - 1) → Matrix (Fin d) (Fin d) 𝔽 :=
      fun idx ↦ -mcfDownward A B C z ⟨idx.val, by omega⟩ * B idx
    let D : Matrix (Fin M) (Fin M) (Matrix (Fin d) (Fin d) 𝔽) :=
      Matrix.diagonal (mcfDownwardDenom A B C z)
    blockTridiag M d A B C - z • 1 = blockLowerBidiag M d V * D * blockUpperBidiag M d U := by
  intro V U D
  refine Matrix.ext fun i j ↦ ?_
  dsimp only [D]
  rw [mul_diagonal_mul_apply]
  have hL_supp : ∀ m : Fin M, m.val ≠ i.val → i.val ≠ m.val + 1 →
      blockLowerBidiag M d V i m = 0 := by
    intro m hm0 hm1
    have hne : i ≠ m := fun h ↦ hm0 (congrArg Fin.val h).symm
    simp [blockLowerBidiag, hne, hm1]
  have hU_supp : ∀ m : Fin M, m.val ≠ j.val → j.val ≠ m.val + 1 →
      blockUpperBidiag M d U m j = 0 := by
    intro m hm0 hm1
    have hne : m ≠ j := fun h ↦ hm0 (congrArg Fin.val h)
    simp [blockUpperBidiag, hne, hm1]
  by_cases hij : i = j
  · subst hij
    cases hi : i.val with
    | zero =>
      rw [Finset.sum_eq_single i]
      · have hLi : blockLowerBidiag M d V i i = 1 := by simp [blockLowerBidiag]
        have hUi : blockUpperBidiag M d U i i = 1 := by simp [blockUpperBidiag]
        rw [hLi, hUi, one_mul, mul_one]
        simp only [Matrix.sub_apply, blockTridiag_apply_diag, Matrix.smul_apply,
          Matrix.one_apply_eq]
        exact (mcfDownwardDenom_zero A B C z i hi).symm
      · intro m _ hm_i
        rw [hL_supp m (fun h ↦ hm_i (Fin.ext h)) (by omega), zero_mul, zero_mul]
      · intro hi_mem
        exact False.elim (hi_mem (Finset.mem_univ i))
    | succ k =>
      let i' : Fin M := ⟨k, by omega⟩
      have hne_ii' : i ≠ i' := fun h ↦ by have := congrArg Fin.val h; dsimp [i'] at this; omega
      rw [Finset.sum_eq_add i i' hne_ii']
      · have hLi : blockLowerBidiag M d V i i = 1 := by simp [blockLowerBidiag]
        have hUi : blockUpperBidiag M d U i i = 1 := by simp [blockUpperBidiag]
        have hLi' : blockLowerBidiag M d V i i' =
            C ⟨k, by omega⟩ * mcfDownward A B C z i' := by
          simp [blockLowerBidiag, hne_ii', hi, i', V]
        have hUi' : blockUpperBidiag M d U i' i =
            mcfDownward A B C z i' * B ⟨k, by omega⟩ := by
          simp [blockUpperBidiag, hne_ii'.symm, hi, i', U]
        have hvd : mcfDownward A B C z i' * mcfDownwardDenom A B C z i' = 1 :=
          inv_mul_cancel_of_isUnit_matrix (hden i' (by dsimp [i']; omega))
        rw [hLi, hUi, hLi', hUi', one_mul, mul_one]
        simp only [Matrix.sub_apply, blockTridiag_apply_diag, Matrix.smul_apply,
          Matrix.one_apply_eq]
        have hi_eq : i = ⟨k + 1, by omega⟩ := Fin.ext hi
        have hd_i := mcfDownwardDenom_succ A B C z k (by omega)
        rw [← hi_eq] at hd_i
        have hterm :
            (C ⟨k, by omega⟩ * mcfDownward A B C z i') * mcfDownwardDenom A B C z i' *
              (mcfDownward A B C z i' * B ⟨k, by omega⟩) =
              C ⟨k, by omega⟩ * mcfDownward A B C z i' * B ⟨k, by omega⟩ := by
          calc
            _ = C ⟨k, by omega⟩ *
                  (mcfDownward A B C z i' * mcfDownwardDenom A B C z i') *
                  (mcfDownward A B C z i' * B ⟨k, by omega⟩) := by
                simp only [Matrix.mul_assoc]
            _ = C ⟨k, by omega⟩ * 1 *
                  (mcfDownward A B C z i' * B ⟨k, by omega⟩) := by rw [hvd]
            _ = _ := by simp only [Matrix.mul_one, Matrix.mul_assoc]
        rw [hterm, hd_i]
        noncomm_ring
      · intro m _ hm
        have hm0 : m.val ≠ i.val := fun h ↦ hm.1 (Fin.ext h)
        have hm1 : i.val ≠ m.val + 1 := fun h ↦ hm.2 (Fin.ext (by dsimp [i']; omega))
        rw [hL_supp m hm0 hm1, zero_mul, zero_mul]
      · simp
      · simp
  · by_cases h1 : j.val = i.val + 1
    · rw [Finset.sum_eq_single i]
      · have hLi : blockLowerBidiag M d V i i = 1 := by simp [blockLowerBidiag]
        have hUi : blockUpperBidiag M d U i j =
            mcfDownward A B C z i * B ⟨i.val, by omega⟩ := by
          simp [blockUpperBidiag, hij, h1, U]
        have hdv : mcfDownwardDenom A B C z i * mcfDownward A B C z i = 1 :=
          mul_inv_cancel_of_isUnit_matrix (hden i (by omega))
        rw [hLi, hUi, one_mul]
        simp only [Matrix.sub_apply, blockTridiag_apply_superdiag M d A B C i j h1,
          Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero, sub_zero]
        calc
          B ⟨i.val, by omega⟩ =
              (mcfDownwardDenom A B C z i * mcfDownward A B C z i) * B ⟨i.val, by omega⟩ := by
            rw [hdv, Matrix.one_mul]
          _ = mcfDownwardDenom A B C z i *
                (mcfDownward A B C z i * B ⟨i.val, by omega⟩) := by
            simp only [Matrix.mul_assoc]
      · intro m _ hmi
        by_cases hm1 : i.val = m.val + 1
        · rw [hU_supp m (by omega) (by omega), mul_zero]
        · rw [hL_supp m (fun h ↦ hmi (Fin.ext h)) hm1, zero_mul, zero_mul]
      · intro hi_mem
        exact False.elim (hi_mem (Finset.mem_univ i))
    · by_cases h2 : i.val = j.val + 1
      · rw [Finset.sum_eq_single j]
        · have hLj : blockLowerBidiag M d V i j =
              C ⟨j.val, by omega⟩ * mcfDownward A B C z j := by
            simp [blockLowerBidiag, hij, h2, V]
          have hUj : blockUpperBidiag M d U j j = 1 := by simp [blockUpperBidiag]
          have hvd : mcfDownward A B C z j * mcfDownwardDenom A B C z j = 1 :=
            inv_mul_cancel_of_isUnit_matrix (hden j (by omega))
          rw [hLj, hUj, mul_one]
          simp only [Matrix.sub_apply, blockTridiag_apply_subdiag M d A B C i j h2,
            Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero, sub_zero]
          calc
            C ⟨j.val, by omega⟩ =
                C ⟨j.val, by omega⟩ * (mcfDownward A B C z j * mcfDownwardDenom A B C z j) := by
              rw [hvd, Matrix.mul_one]
            _ = C ⟨j.val, by omega⟩ * mcfDownward A B C z j * mcfDownwardDenom A B C z j := by
              simp only [Matrix.mul_assoc]
        · intro m _ hmj
          by_cases hmi : m = i
          · subst hmi; rw [hU_supp m (by omega) (by omega), mul_zero]
          · rw [hL_supp m (fun h ↦ hmi (Fin.ext h)) (fun h ↦ hmj (Fin.ext (by omega))),
              zero_mul, zero_mul]
        · intro hj_mem
          exact False.elim (hj_mem (Finset.mem_univ j))
      · have habs : 1 < Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) := by
          have : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
          omega
        simp only [Matrix.sub_apply, blockTridiag_apply_of_one_lt M d A B C i j habs,
          Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero, sub_zero]
        refine (Finset.sum_eq_zero fun m _ ↦ ?_).symm
        by_cases hmi : m.val = i.val ∨ i.val = m.val + 1
        · rw [hU_supp m (by omega) (by omega), mul_zero]
        · push Not at hmi
          rw [hL_supp m hmi.1 hmi.2, zero_mul, zero_mul]

private lemma blockLowerBidiag_mul_col_last_eq_one {R : Type*} [Ring R] {M d : ℕ} (hM : 1 ≤ M)
    (V : Fin (M - 1) → Matrix (Fin d) (Fin d) R)
    (Y : Matrix (Fin M) (Fin M) (Matrix (Fin d) (Fin d) R))
    (hLY : blockLowerBidiag M d V * Y = 1) :
    (∀ j : Fin M, j.val + 1 < M → Y j ⟨M - 1, by omega⟩ = 0) ∧
      Y ⟨M - 1, by omega⟩ ⟨M - 1, by omega⟩ = 1 := by
  let last : Fin M := ⟨M - 1, by omega⟩
  have hcol : ∀ (idx : ℕ) (hidx : idx < M), idx + 1 < M → Y ⟨idx, hidx⟩ last = 0 := by
    intro idx
    induction idx with
    | zero =>
      intro h0 hlt
      let j0 : Fin M := ⟨0, h0⟩
      have h1 : (blockLowerBidiag M d V * Y) j0 last = 0 := by
        rw [hLY]
        have hne : j0 ≠ last := fun h ↦ by
          have := congrArg Fin.val h; dsimp [j0, last] at this; omega
        simp [Matrix.one_apply_ne hne]
      rw [Matrix.mul_apply, Finset.sum_eq_single j0] at h1
      · have hLj0 : blockLowerBidiag M d V j0 j0 = 1 := by simp [blockLowerBidiag]
        rwa [hLj0, one_mul] at h1
      · intro m _ hmj0
        have hne : j0 ≠ m := fun h ↦ hmj0 (Fin.ext (congrArg Fin.val h).symm)
        have hm1 : ¬ j0.val = m.val + 1 := by dsimp [j0]; omega
        have hLm : blockLowerBidiag M d V j0 m = 0 := by simp [blockLowerBidiag, hne, hm1]
        rw [hLm, zero_mul]
      · intro hj0_mem
        exact False.elim (hj0_mem (Finset.mem_univ j0))
    | succ k ih =>
      intro hk1 hlt
      let j : Fin M := ⟨k + 1, hk1⟩
      let j' : Fin M := ⟨k, by omega⟩
      have hj'_zero : Y j' last = 0 := ih (by omega) (by omega)
      have hne_jj' : j ≠ j' := fun h ↦ by
        have := congrArg Fin.val h; dsimp [j, j'] at this; omega
      have h1 : (blockLowerBidiag M d V * Y) j last = 0 := by
        rw [hLY]
        have hne : j ≠ last := fun h ↦ by
          have := congrArg Fin.val h; dsimp [j, last] at this; omega
        simp [Matrix.one_apply_ne hne]
      rw [Matrix.mul_apply, Finset.sum_eq_add j j' hne_jj'] at h1
      · have hLj : blockLowerBidiag M d V j j = 1 := by simp [blockLowerBidiag]
        rw [hLj, one_mul, hj'_zero, mul_zero, add_zero] at h1
        exact h1
      · intro m _ hm
        have hne : j ≠ m := fun h ↦ hm.1 (Fin.ext (congrArg Fin.val h).symm)
        have hm1 : j.val ≠ m.val + 1 := fun h ↦ hm.2 (Fin.ext (by
          have hj_val : j.val = k + 1 := rfl
          have hj'_val : j'.val = k := rfl
          omega))
        have hLm : blockLowerBidiag M d V j m = 0 := by simp [blockLowerBidiag, hne, hm1]
        rw [hLm, zero_mul]
      · simp
      · simp
  have hlt_all : ∀ j : Fin M, j.val + 1 < M → Y j last = 0 :=
    fun j hlt ↦ hcol j.val j.isLt hlt
  refine ⟨hlt_all, ?_⟩
  have h1 : (blockLowerBidiag M d V * Y) last last = 1 := by rw [hLY]; simp
  rw [Matrix.mul_apply, Finset.sum_eq_single last] at h1
  · have hLlast : blockLowerBidiag M d V last last = 1 := by simp [blockLowerBidiag]
    rwa [hLlast, one_mul] at h1
  · intro m _ hmlast
    have hmlt : m.val + 1 < M := by have : m.val ≠ M - 1 := fun h ↦ hmlast (Fin.ext h); omega
    rw [hlt_all m hmlt, mul_zero]
  · intro hlast_mem
    exact False.elim (hlast_mem (Finset.mem_univ last))

/-- When all downward matrix continued-fraction denominators $F_{-M+j}^{-1}$ ($0 \le j < M$)
are invertible, $\mathbb{H} - z \mathbb{I}$ is invertible and the $(M - 1, M - 1)$ $d \times d$
block of $(\mathbb{H} - z \mathbb{I})^{-1}$ equals $F_{-1}(z)$. -/
theorem blockGreensFunction_last_last_eq_mcfDownward {𝔽 : Type*} [Field 𝔽] (M d : ℕ) (hM : 1 ≤ M)
    (A : Fin M → Matrix (Fin d) (Fin d) 𝔽)
    (B C : Fin (M - 1) → Matrix (Fin d) (Fin d) 𝔽) (z : 𝔽)
    (hden : ∀ j : Fin M, IsUnit (mcfDownwardDenom A B C z j)) :
    IsUnit (blockFlatten (blockTridiag M d A B C) - z • 1) ∧
      ∀ α β : Fin d,
        ((blockFlatten (blockTridiag M d A B C) - z • 1)⁻¹)
            (⟨M - 1, by omega⟩, α) (⟨M - 1, by omega⟩, β) =
          mcfDownward A B C z ⟨M - 1, by omega⟩ α β := by
  have hinit : ∀ j : Fin M, j.val + 1 < M → IsUnit (mcfDownwardDenom A B C z j) :=
    fun j _ ↦ hden j
  let V : Fin (M - 1) → Matrix (Fin d) (Fin d) 𝔽 :=
    fun idx ↦ -C idx * mcfDownward A B C z ⟨idx.val, by omega⟩
  let U : Fin (M - 1) → Matrix (Fin d) (Fin d) 𝔽 :=
    fun idx ↦ -mcfDownward A B C z ⟨idx.val, by omega⟩ * B idx
  let D : Matrix (Fin M) (Fin M) (Matrix (Fin d) (Fin d) 𝔽) :=
    Matrix.diagonal (mcfDownwardDenom A B C z)
  have hldu_flat :
      blockFlatten (blockTridiag M d A B C) - z • 1 =
        blockFlatten (blockLowerBidiag M d V) * blockFlatten D *
          blockFlatten (blockUpperBidiag M d U) := by
    have h := congrArg blockFlatten (blockTridiag_sub_scalar_eq_ldu M d A B C z hinit)
    simpa only [blockFlatten_sub, blockFlatten_smul_one, blockFlatten_mul] using h
  have hdet_unit : IsUnit (blockFlatten (blockTridiag M d A B C) - z • 1).det := by
    rw [hldu_flat, Matrix.det_mul, Matrix.det_mul, det_blockFlatten_blockLowerBidiag,
      det_blockFlatten_blockUpperBidiag, det_blockFlatten_diagonal]
    have hprod : IsUnit (∏ j : Fin M, (mcfDownwardDenom A B C z j).det) :=
      Finset.prod_induction _ (fun x ↦ IsUnit x) (fun _ _ ha hb ↦ ha.mul hb) isUnit_one
        (fun j _ ↦ (Matrix.isUnit_iff_isUnit_det _).mp (hden j))
    simpa [one_mul, mul_one] using hprod
  have hunit : IsUnit (blockFlatten (blockTridiag M d A B C) - z • 1) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hdet_unit
  refine ⟨hunit, ?_⟩
  let X : Matrix (Fin M × Fin d) (Fin M × Fin d) 𝔽 :=
    (blockFlatten (blockTridiag M d A B C) - z • 1)⁻¹
  let X_blk : Matrix (Fin M) (Fin M) (Matrix (Fin d) (Fin d) 𝔽) :=
    Matrix.of fun i j ↦ Matrix.of fun α β ↦ X (i, α) (j, β)
  have hX_flat : blockFlatten X_blk = X := by ext ⟨i, α⟩ ⟨j, β⟩; rfl
  have hmul_inv :
      blockFlatten ((blockLowerBidiag M d V * D * blockUpperBidiag M d U) * X_blk) =
        blockFlatten (1 : Matrix (Fin M) (Fin M) (Matrix (Fin d) (Fin d) 𝔽)) := by
    rw [blockFlatten_mul, blockFlatten_mul, blockFlatten_mul, ← hldu_flat, hX_flat,
      blockFlatten_one]
    exact Matrix.mul_nonsing_inv _ hdet_unit
  have hassoc : blockLowerBidiag M d V * (D * (blockUpperBidiag M d U * X_blk)) = 1 := by
    simpa only [Matrix.mul_assoc] using blockFlatten_injective hmul_inv
  let last : Fin M := ⟨M - 1, by omega⟩
  have hYlast : (D * (blockUpperBidiag M d U * X_blk)) last last = 1 :=
    (blockLowerBidiag_mul_col_last_eq_one hM V (D * (blockUpperBidiag M d U * X_blk)) hassoc).2
  have hUXlast : (blockUpperBidiag M d U * X_blk) last last = X_blk last last := by
    rw [Matrix.mul_apply, Finset.sum_eq_single last]
    · have hUlast : blockUpperBidiag M d U last last = 1 := by simp [blockUpperBidiag]
      rw [hUlast, one_mul]
    · intro m _ hmlast
      have hUm : blockUpperBidiag M d U last m = 0 := by
        simp [blockUpperBidiag, hmlast.symm, (by dsimp [last]; omega : ¬ m.val = last.val + 1)]
      rw [hUm, zero_mul]
    · intro hlast_mem
      exact False.elim (hlast_mem (Finset.mem_univ last))
  rw [Matrix.mul_apply, Finset.sum_eq_single last] at hYlast
  · have hDlast : D last last = mcfDownwardDenom A B C z last := Matrix.diagonal_apply_eq _ last
    rw [hDlast, hUXlast] at hYlast
    have hXlast : X_blk last last = mcfDownward A B C z last := by
      rw [mcfDownward_def]
      exact (Matrix.inv_eq_right_inv hYlast).symm
    intro α β
    exact congrFun (congrFun hXlast α) β
  · intro m _ hmlast
    have hDm : D last m = 0 := Matrix.diagonal_apply_ne _ hmlast.symm
    rw [hDm, zero_mul]
  · intro hlast_mem
    exact False.elim (hlast_mem (Finset.mem_univ last))

end Papers.arxiv_2512_07250

end

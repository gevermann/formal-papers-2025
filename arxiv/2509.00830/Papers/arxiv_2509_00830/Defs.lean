module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunghyun Lee, "Multispecies totally
   asymmetric simple exclusion process with long-range swap", arXiv:2509.00830 (v1),
   https://arxiv.org/abs/2509.00830v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic

/-!
# Core Configurations and Two-Particle Interaction Matrices

This module formalizes the foundational configuration carriers and two-particle interaction
matrices of Eunghyun Lee, *Multispecies totally asymmetric simple exclusion process with long-range
swap* (`arXiv:2509.00830v1`), including ordered $n$-particle position vectors, species words, the
$N^2 \times N^2$ interaction matrices $\mathbf{B}$ and $\mathbf{B}'$, their Kronecker embeddings
$\mathbf{B}_i$ and $\mathbf{B}'_i$ into $N^n \times N^n$ word matrices, ket basis action lemmas,
and two-particle reducibility.

## Main declarations

* `Papers.arxiv_2509_00830.OrderedPos`, `Papers.arxiv_2509_00830.Word`,
  `Papers.arxiv_2509_00830.Config`, `Papers.arxiv_2509_00830.PosVec`: ordered $n$-particle
  position vectors on $\mathbb{Z}$, length-$n$ species words in `Fin N`, physical configurations,
  and unconstrained lattice vectors.
* `Papers.arxiv_2509_00830.matB`, `Papers.arxiv_2509_00830.matB'`: the $N^2 \times N^2$
  forward-jump and backward-push interaction matrices $\mathbf{B}$ and $\mathbf{B}'$.
* `Papers.arxiv_2509_00830.wordSplitEquiv`, `Papers.arxiv_2509_00830.twoSiteOp`,
  `Papers.arxiv_2509_00830.matBOp`, `Papers.arxiv_2509_00830.matB'Op`,
  `Papers.arxiv_2509_00830.matBNat`, `Papers.arxiv_2509_00830.matB'Nat`: Kronecker product
  embeddings $\mathbf{I}^{\otimes (i-1)} \otimes \mathbf{M} \otimes \mathbf{I}^{\otimes (n-i-1)}$
  into $N^n \times N^n$ matrices and their algebraic and commutation laws.
* `Papers.arxiv_2509_00830.ket`, `Papers.arxiv_2509_00830.matBOp_mulVec_ket`,
  `Papers.arxiv_2509_00830.matB'Op_mulVec_ket`, `Papers.arxiv_2509_00830.matrix_ext_ket`:
  ket basis vectors $\ket{\nu}$ and explicit swap/vanishing action of $\mathbf{B}_i, \mathbf{B}'_i$.
* `Papers.arxiv_2509_00830.twoParticle_reducibility_adjacent`: two-particle adjacent master
  equation reduction from free evolution and boundary condition.

## Source correspondence

* Section 2.1
  (`Multispecies_totally_asymmetric_exclusion_process_with_long_range_swap.tex:431-443`):
  `OrderedPos`, `Word`, `Config`, `PosVec`.
* Definition `\label{1200pm812}`
  (`Multispecies_totally_asymmetric_exclusion_process_with_long_range_swap.tex:825-843`):
  `matB`, `matB'`.
* Equations `\eqref{931pm810}`, `\eqref{350pm811}`, `\eqref{4201000pm726}`
  (`Multispecies_totally_asymmetric_exclusion_process_with_long_range_swap.tex:775-823`):
  `twoParticle_reducibility_adjacent`, `matB_fin2_entries`, `matB'_fin2_entries`.
* Equations `\eqref{453pm812}` and `\eqref{628pm815}`
  (`Multispecies_totally_asymmetric_exclusion_process_with_long_range_swap.tex:1089-1228`):
  `twoSiteOp`, `matBOp`, `matB'Op`, `matBNat`, `matB'Nat`, `matBOp_mulVec_ket`,
  `matB'Op_mulVec_ket`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2509_00830

open Matrix BigOperators Finset TauCeti.BraidGroup
open scoped Kronecker

/-! ### Physical configurations and coordinate shifts -/

/-- Strictly increasing $n$-particle position vectors $x_1 < \dots < x_n$ in $\mathbb{Z}^n$. -/
abbrev OrderedPos (n : ℕ) : Type := { X : Fin n → ℤ // StrictMono X }

/-- Species words $\pi = \pi_1 \dots \pi_n$ of length $n$ with entries in `Fin N`
(order-isomorphic to $\{1, \dots, N\}$). -/
abbrev Word (n N : ℕ) : Type := Fin n → Fin N

/-- Physical state $(X, \pi)$ of the $n$-particle system with up to $N$ species on $\mathbb{Z}$. -/
abbrev Config (n N : ℕ) : Type := OrderedPos n × Word n N

/-- Unconstrained position vectors $(x_1, \dots, x_n) \in \mathbb{Z}^n$ for Bethe-ansatz functions
$\mathbf{U}(x_1, \dots, x_n; t)$. -/
abbrev PosVec (n : ℕ) : Type := Fin n → ℤ

/-- Decrementing the $i$-th coordinate of a position vector $X \in \mathbb{Z}^n$:
$X_{i-} = (x_1, \dots, x_i - 1, \dots, x_n)$. -/
def shiftLeftAt {n : ℕ} (X : PosVec n) (i : Fin n) : PosVec n :=
  Function.update X i (X i - 1)

theorem shiftLeftAt_def {n : ℕ} (X : PosVec n) (i : Fin n) :
    shiftLeftAt X i = Function.update X i (X i - 1) := by
  rfl

@[simp]
theorem shiftLeftAt_same {n : ℕ} (X : PosVec n) (i : Fin n) :
    shiftLeftAt X i i = X i - 1 := by
  simp [shiftLeftAt]

@[simp]
theorem shiftLeftAt_of_ne {n : ℕ} (X : PosVec n) {i j : Fin n} (h : j ≠ i) :
    shiftLeftAt X i j = X j := by
  simp [shiftLeftAt, h]

/-! ### Two-particle interaction matrices $\mathbf{B}$ and $\mathbf{B}'$ -/

/-- The $N^2 \times N^2$ forward-jump interaction matrix $\mathbf{B} = (b_{\pi,\nu})$ of
Definition `\label{1200pm812}`. -/
def matB (N : ℕ) (R : Type*) [Zero R] [One R] : Matrix (Fin N × Fin N) (Fin N × Fin N) R :=
  Matrix.of fun π ν ↦
    if (π = ν ∧ ν.1 = ν.2) ∨ (π.1 = ν.2 ∧ π.2 = ν.1 ∧ ν.1 < ν.2) then 1 else 0

/-- The $N^2 \times N^2$ backward-push swap matrix $\mathbf{B}' = (b'_{\pi,\nu})$ of
Definition `\label{1200pm812}`. -/
def matB' (N : ℕ) (R : Type*) [Zero R] [One R] : Matrix (Fin N × Fin N) (Fin N × Fin N) R :=
  Matrix.of fun π ν ↦
    if π.1 = ν.2 ∧ π.2 = ν.1 ∧ ν.2 < ν.1 then 1 else 0

theorem matB_def (N : ℕ) (R : Type*) [Zero R] [One R] :
    matB N R = Matrix.of fun π ν ↦
      if (π = ν ∧ ν.1 = ν.2) ∨ (π.1 = ν.2 ∧ π.2 = ν.1 ∧ ν.1 < ν.2) then 1 else 0 := by
  rfl

theorem matB'_def (N : ℕ) (R : Type*) [Zero R] [One R] :
    matB' N R = Matrix.of fun π ν ↦
      if π.1 = ν.2 ∧ π.2 = ν.1 ∧ ν.2 < ν.1 then 1 else 0 := by
  rfl

@[simp]
theorem matB_apply {N : ℕ} {R : Type*} [Zero R] [One R] (π ν : Fin N × Fin N) :
    matB N R π ν = if π.1 = ν.2 ∧ π.2 = ν.1 ∧ ν.1 ≤ ν.2 then 1 else 0 := by
  dsimp [matB]
  congr 1
  apply propext
  rcases π with ⟨π₁, π₂⟩
  rcases ν with ⟨ν₁, ν₂⟩
  simp only [Prod.mk.injEq]
  constructor
  · rintro (⟨⟨rfl, rfl⟩, h⟩ | ⟨rfl, rfl, h⟩)
    · exact ⟨h, h.symm, le_of_eq h⟩
    · exact ⟨rfl, rfl, le_of_lt h⟩
  · rintro ⟨rfl, rfl, hle⟩
    rcases eq_or_lt_of_le hle with h | h
    · left; exact ⟨⟨h.symm, h⟩, h⟩
    · right; exact ⟨rfl, rfl, h⟩

@[simp]
theorem matB'_apply {N : ℕ} {R : Type*} [Zero R] [One R] (π ν : Fin N × Fin N) :
    matB' N R π ν = if π.1 = ν.2 ∧ π.2 = ν.1 ∧ ν.2 < ν.1 then 1 else 0 := by
  rfl

/-- Verification that for $N = 2$, `matB 2 R` has nonzero entries $(11, 11)$, $(21, 12)$, and
$(22, 22)$, matching the first $4 \times 4$ matrix in `\eqref{4201000pm726}`. -/
theorem matB_fin2_entries {R : Type*} [Zero R] [One R] :
    matB 2 R (0, 0) (0, 0) = 1 ∧
      matB 2 R (1, 0) (0, 1) = 1 ∧
      matB 2 R (1, 1) (1, 1) = 1 ∧
      matB 2 R (0, 1) (1, 0) = 0 ∧
      matB 2 R (0, 1) (0, 1) = 0 := by
  simp

/-- Verification that for $N = 2$, `matB' 2 R` has sole nonzero entry $(12, 21)$, matching the
second $4 \times 4$ matrix in `\eqref{4201000pm726}`. -/
theorem matB'_fin2_entries {R : Type*} [Zero R] [One R] :
    matB' 2 R (0, 1) (1, 0) = 1 ∧
      matB' 2 R (0, 0) (0, 0) = 0 ∧
      matB' 2 R (1, 0) (0, 1) = 0 ∧
      matB' 2 R (1, 1) (1, 1) = 0 := by
  simp

/-! ### Kronecker embeddings $\mathbf{B}_i$ and $\mathbf{B}'_i$ on $N^n \times N^n$ matrices -/

/-- Equivalence splitting a word `Fin n → α` at adjacent positions `(strand i, strandSucc i)` into
`(prefix of length i) × (pair at i, i+1) × (suffix of length n - i - 2)` for Kronecker products. -/
def wordSplitEquiv {n : ℕ} (i : Fin (n - 1)) (α : Type*) :
    ((Fin i.1 → α) × (α × α)) × (Fin (n - (i.1 + 2)) → α) ≃ (Fin n → α) where
  toFun p k :=
    if hk1 : k.1 < i.1 then p.1.1 ⟨k.1, hk1⟩
    else if _hk0 : k.1 = i.1 then p.1.2.1
    else if _hk2 : k.1 = i.1 + 1 then p.1.2.2
    else p.2 ⟨k.1 - (i.1 + 2), by have := i.2; have := k.2; omega⟩
  invFun w :=
    ((fun k ↦ w ⟨k.1, by have := i.2; have := k.2; omega⟩, (w (strand i), w (strandSucc i))),
     fun k ↦ w ⟨i.1 + 2 + k.1, by have := i.2; have := k.2; omega⟩)
  left_inv p := by
    rcases p with ⟨⟨pre, a, b⟩, suf⟩
    ext k
    · dsimp
      simp only [k.2, ↓reduceDIte]
    · dsimp
      have h1 : ¬ (strand i : ℕ) < i.1 := by rw [val_strand]; omega
      have h2 : (strand i : ℕ) = i.1 := val_strand i
      split_ifs; rfl
    · dsimp
      have h1 : ¬ (strandSucc i : ℕ) < i.1 := by rw [val_strandSucc]; omega
      have h2 : (strandSucc i : ℕ) ≠ i.1 := by rw [val_strandSucc]; omega
      have h3 : (strandSucc i : ℕ) = i.1 + 1 := val_strandSucc i
      split_ifs; rfl
    · dsimp
      split_ifs with h1 h2 h3
      · omega
      · omega
      · omega
      · congr 1; ext; dsimp; omega
  right_inv w := by
    funext k
    dsimp
    split_ifs with h1 h2 h3
    · rfl
    · congr 1; ext; rw [val_strand]; exact h2.symm
    · congr 1; ext; rw [val_strandSucc]; exact h3.symm
    · congr 1; ext; dsimp; omega

/-- Kronecker embedding $\mathbf{I}^{\otimes i} \otimes \mathbf{M} \otimes \mathbf{I}^{\otimes
(n - i - 2)}$ of a two-particle matrix $\mathbf{M}$ at adjacent positions `(strand i, strandSucc i)`
into $N^n \times N^n$ matrices indexed by `Word n N`. -/
def twoSiteOp {N : ℕ} {R : Type*} [Mul R] [Zero R] [One R] (n : ℕ) (i : Fin (n - 1))
    (M : Matrix (Fin N × Fin N) (Fin N × Fin N) R) : Matrix (Word n N) (Word n N) R :=
  Matrix.reindex (wordSplitEquiv i (Fin N)) (wordSplitEquiv i (Fin N))
    (((1 : Matrix (Fin i.1 → Fin N) (Fin i.1 → Fin N) R) ⊗ₖ M) ⊗ₖ
      (1 : Matrix (Fin (n - (i.1 + 2)) → Fin N) (Fin (n - (i.1 + 2)) → Fin N) R))

theorem twoSiteOp_def {N : ℕ} {R : Type*} [Mul R] [Zero R] [One R] (n : ℕ) (i : Fin (n - 1))
    (M : Matrix (Fin N × Fin N) (Fin N × Fin N) R) :
    twoSiteOp n i M =
      Matrix.reindex (wordSplitEquiv i (Fin N)) (wordSplitEquiv i (Fin N))
        (((1 : Matrix (Fin i.1 → Fin N) (Fin i.1 → Fin N) R) ⊗ₖ M) ⊗ₖ
          (1 : Matrix (Fin (n - (i.1 + 2)) → Fin N) (Fin (n - (i.1 + 2)) → Fin N) R)) := by
  rfl

@[simp]
theorem twoSiteOp_apply {N : ℕ} {R : Type*} [MulZeroOneClass R] {n : ℕ} (i : Fin (n - 1))
    (M : Matrix (Fin N × Fin N) (Fin N × Fin N) R) (π ν : Word n N) :
    twoSiteOp n i M π ν =
      if ∀ k : Fin n, k ≠ strand i → k ≠ strandSucc i → π k = ν k then
        M (π (strand i), π (strandSucc i)) (ν (strand i), ν (strandSucc i))
      else 0 := by
  rw [twoSiteOp_def, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kronecker_apply,
    Matrix.kronecker_apply]
  simp only [Matrix.one_apply]
  have hpair_π : ((wordSplitEquiv i (Fin N)).symm π).1.2 = (π (strand i), π (strandSucc i)) := rfl
  have hpair_ν : ((wordSplitEquiv i (Fin N)).symm ν).1.2 = (ν (strand i), ν (strandSucc i)) := rfl
  rw [hpair_π, hpair_ν]
  have hiff : (((wordSplitEquiv i (Fin N)).symm π).1.1 = ((wordSplitEquiv i (Fin N)).symm ν).1.1 ∧
      ((wordSplitEquiv i (Fin N)).symm π).2 = ((wordSplitEquiv i (Fin N)).symm ν).2) ↔
      (∀ k : Fin n, k ≠ strand i → k ≠ strandSucc i → π k = ν k) := by
    constructor
    · rintro ⟨hpre, hsuf⟩ k hk1 hk2
      by_cases hlt : k.1 < i.1
      · exact congrFun hpre ⟨k.1, hlt⟩
      · have hgt : i.1 + 2 ≤ k.1 := by
          have hv1 : k.1 ≠ i.1 := fun h ↦ hk1 (Fin.ext (h.trans (val_strand i).symm))
          have hv2 : k.1 ≠ i.1 + 1 := fun h ↦ hk2 (Fin.ext (h.trans (val_strandSucc i).symm))
          omega
        have h := congrFun hsuf ⟨k.1 - (i.1 + 2), by have := i.2; have := k.2; omega⟩
        dsimp [wordSplitEquiv] at h
        have hk_eq : (⟨i.1 + 2 + (k.1 - (i.1 + 2)), by have := i.2; have := k.2; omega⟩ : Fin n) =
            k := by
          ext; dsimp; omega
        simpa [hk_eq] using h
    · intro hall
      refine ⟨funext fun k ↦ hall _ ?_ ?_, funext fun k ↦ hall _ ?_ ?_⟩
      · intro he; have := congrArg Fin.val he; rw [val_strand] at this; dsimp at this; omega
      · intro he; have := congrArg Fin.val he; rw [val_strandSucc] at this; dsimp at this; omega
      · intro he; have := congrArg Fin.val he; rw [val_strand] at this; dsimp at this; omega
      · intro he; have := congrArg Fin.val he; rw [val_strandSucc] at this; dsimp at this; omega
  have hlhs :
      (if ((wordSplitEquiv i (Fin N)).symm π).1.1 = ((wordSplitEquiv i (Fin N)).symm ν).1.1 then
        (1 : R) else 0) *
      M (π (strand i), π (strandSucc i)) (ν (strand i), ν (strandSucc i)) *
      (if ((wordSplitEquiv i (Fin N)).symm π).2 = ((wordSplitEquiv i (Fin N)).symm ν).2 then
        1 else 0) =
      if ((wordSplitEquiv i (Fin N)).symm π).1.1 = ((wordSplitEquiv i (Fin N)).symm ν).1.1 ∧
          ((wordSplitEquiv i (Fin N)).symm π).2 = ((wordSplitEquiv i (Fin N)).symm ν).2 then
        M (π (strand i), π (strandSucc i)) (ν (strand i), ν (strandSucc i))
      else 0 := by
    split_ifs <;> simp_all
  rw [hlhs]
  simp only [hiff]

@[simp]
theorem twoSiteOp_one {N : ℕ} {R : Type*} [MulZeroOneClass R] {n : ℕ} (i : Fin (n - 1)) :
    twoSiteOp n i (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) R) = 1 := by
  rw [twoSiteOp_def, Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.reindex_apply,
    Matrix.submatrix_one_equiv]

@[simp]
theorem twoSiteOp_zero {N : ℕ} {R : Type*} [MulZeroOneClass R] {n : ℕ} (i : Fin (n - 1)) :
    twoSiteOp n i (0 : Matrix (Fin N × Fin N) (Fin N × Fin N) R) = 0 := by
  ext π ν
  simp

theorem twoSiteOp_add {N : ℕ} {R : Type*} [Semiring R] {n : ℕ} (i : Fin (n - 1))
    (M₁ M₂ : Matrix (Fin N × Fin N) (Fin N × Fin N) R) :
    twoSiteOp n i (M₁ + M₂) = twoSiteOp n i M₁ + twoSiteOp n i M₂ := by
  ext π ν
  simp only [twoSiteOp_apply, Matrix.add_apply]
  split_ifs <;> simp

theorem twoSiteOp_sub {N : ℕ} {R : Type*} [Ring R] {n : ℕ} (i : Fin (n - 1))
    (M₁ M₂ : Matrix (Fin N × Fin N) (Fin N × Fin N) R) :
    twoSiteOp n i (M₁ - M₂) = twoSiteOp n i M₁ - twoSiteOp n i M₂ := by
  ext π ν
  simp only [twoSiteOp_apply, Matrix.sub_apply]
  split_ifs <;> simp

theorem twoSiteOp_neg {N : ℕ} {R : Type*} [Ring R] {n : ℕ} (i : Fin (n - 1))
    (M : Matrix (Fin N × Fin N) (Fin N × Fin N) R) :
    twoSiteOp n i (-M) = -twoSiteOp n i M := by
  ext π ν
  simp only [twoSiteOp_apply, Matrix.neg_apply]
  split_ifs <;> simp

theorem twoSiteOp_smul {N : ℕ} {R : Type*} [CommSemiring R] {n : ℕ} (i : Fin (n - 1))
    (c : R) (M : Matrix (Fin N × Fin N) (Fin N × Fin N) R) :
    twoSiteOp n i (c • M) = c • twoSiteOp n i M := by
  ext π ν
  simp only [twoSiteOp_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem twoSiteOp_mul {N : ℕ} {R : Type*} [CommSemiring R] {n : ℕ} (i : Fin (n - 1))
    (M₁ M₂ : Matrix (Fin N × Fin N) (Fin N × Fin N) R) :
    twoSiteOp n i (M₁ * M₂) = twoSiteOp n i M₁ * twoSiteOp n i M₂ := by
  rw [twoSiteOp_def, twoSiteOp_def, twoSiteOp_def, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.reindex_apply, Matrix.submatrix_mul_equiv _ _ _ (wordSplitEquiv i (Fin N)).symm _,
    ← Matrix.mul_kronecker_mul, one_mul, ← Matrix.mul_kronecker_mul, one_mul]

/-- Commutativity of two-site operators acting on disjoint adjacent pairs (`|i - j| > 1`). -/
theorem twoSiteOp_comm_of_disjoint {N : ℕ} {R : Type*} [CommSemiring R] {n : ℕ}
    {i j : Fin (n - 1)} (h : i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1)
    (M₁ M₂ : Matrix (Fin N × Fin N) (Fin N × Fin N) R) :
    twoSiteOp n i M₁ * twoSiteOp n j M₂ = twoSiteOp n j M₂ * twoSiteOp n i M₁ := by
  have hdisj := nodup_strand_strandSucc_strand_strandSucc h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hdisj
  rcases hdisj with ⟨⟨_hi1, hi2, hi3⟩, ⟨hj1, hj2⟩, _hj3⟩
  apply Matrix.ext
  intro π ν
  simp only [Matrix.mul_apply, twoSiteOp_apply]
  let μL : Word n N := fun k ↦ if k = strand i ∨ k = strandSucc i then ν k else π k
  let μR : Word n N := fun k ↦ if k = strand j ∨ k = strandSucc j then ν k else π k
  by_cases hout : ∀ k : Fin n,
      k ≠ strand i → k ≠ strandSucc i → k ≠ strand j → k ≠ strandSucc j → π k = ν k
  · rw [Finset.sum_eq_single μL, Finset.sum_eq_single μR]
    · have hL1 : ∀ k : Fin n, k ≠ strand i → k ≠ strandSucc i → π k = μL k := by
        intro k h1 h2; simp [μL, h1, h2]
      have hL2 : ∀ k : Fin n, k ≠ strand j → k ≠ strandSucc j → μL k = ν k := by
        intro k h1 h2
        dsimp [μL]
        split_ifs with h3
        · rfl
        · push Not at h3; exact hout k h3.1 h3.2 h1 h2
      have hR1 : ∀ k : Fin n, k ≠ strand j → k ≠ strandSucc j → π k = μR k := by
        intro k h1 h2; simp [μR, h1, h2]
      have hR2 : ∀ k : Fin n, k ≠ strand i → k ≠ strandSucc i → μR k = ν k := by
        intro k h1 h2
        dsimp [μR]
        split_ifs with h3
        · rfl
        · push Not at h3; exact hout k h1 h2 h3.1 h3.2
      have hμLi : μL (strand i) = ν (strand i) := by simp [μL]
      have hμLi' : μL (strandSucc i) = ν (strandSucc i) := by simp [μL]
      have hμLj : μL (strand j) = π (strand j) := by simp [μL, Ne.symm hi2, Ne.symm hj1]
      have hμLj' : μL (strandSucc j) = π (strandSucc j) := by simp [μL, Ne.symm hi3, Ne.symm hj2]
      have hμRi : μR (strand i) = π (strand i) := by simp [μR, hi2, hi3]
      have hμRi' : μR (strandSucc i) = π (strandSucc i) := by simp [μR, hj1, hj2]
      have hμRj : μR (strand j) = ν (strand j) := by simp [μR]
      have hμRj' : μR (strandSucc j) = ν (strandSucc j) := by simp [μR]
      split_ifs
      rw [hμLi, hμLi', hμLj, hμLj', hμRi, hμRi', hμRj, hμRj', mul_comm]
    · intro μ _ hμ
      split_ifs with h1 h2
      · exfalso
        apply hμ
        funext k
        dsimp [μR]
        split_ifs with hk
        · rcases hk with rfl | rfl
          · exact h2 _ (Ne.symm hi2) (Ne.symm hj1)
          · exact h2 _ (Ne.symm hi3) (Ne.symm hj2)
        · push Not at hk
          exact (h1 k hk.1 hk.2).symm
      · exact mul_zero _
      · exact zero_mul _
      · exact zero_mul _
    · intro h; exact absurd (Finset.mem_univ μR) h
    · intro μ _ hμ
      split_ifs with h1 h2
      · exfalso
        apply hμ
        funext k
        dsimp [μL]
        split_ifs with hk
        · rcases hk with rfl | rfl
          · exact h2 _ hi2 hi3
          · exact h2 _ hj1 hj2
        · push Not at hk
          exact (h1 k hk.1 hk.2).symm
      · exact mul_zero _
      · exact zero_mul _
      · exact zero_mul _
    · intro h; exact absurd (Finset.mem_univ μL) h
  · push Not at hout
    rcases hout with ⟨k, hk1, hk2, hk3, hk4, hne⟩
    have hzeroL : ∀ μ : Word n N,
        (if ∀ m : Fin n, m ≠ strand i → m ≠ strandSucc i → π m = μ m then
          M₁ (π (strand i), π (strandSucc i)) (μ (strand i), μ (strandSucc i)) else 0) *
        (if ∀ m : Fin n, m ≠ strand j → m ≠ strandSucc j → μ m = ν m then
          M₂ (μ (strand j), μ (strandSucc j)) (ν (strand j), ν (strandSucc j)) else 0) = 0 := by
      intro μ
      split_ifs with h1 h2
      · exact absurd ((h1 k hk1 hk2).trans (h2 k hk3 hk4)) hne
      · exact mul_zero _
      · exact zero_mul _
      · exact zero_mul _
    have hzeroR : ∀ μ : Word n N,
        (if ∀ m : Fin n, m ≠ strand j → m ≠ strandSucc j → π m = μ m then
          M₂ (π (strand j), π (strandSucc j)) (μ (strand j), μ (strandSucc j)) else 0) *
        (if ∀ m : Fin n, m ≠ strand i → m ≠ strandSucc i → μ m = ν m then
          M₁ (μ (strand i), μ (strandSucc i)) (ν (strand i), ν (strandSucc i)) else 0) = 0 := by
      intro μ
      split_ifs with h1 h2
      · exact absurd ((h1 k hk3 hk4).trans (h2 k hk1 hk2)) hne
      · exact mul_zero _
      · exact zero_mul _
      · exact zero_mul _
    rw [Finset.sum_eq_zero fun μ _ ↦ hzeroL μ, Finset.sum_eq_zero fun μ _ ↦ hzeroR μ]

/-- Adjacent forward-jump operator $\mathbf{B}_i$ (indexed by `i : Fin (n - 1)`, acting on
positions `strand i` and `strandSucc i`) from `\eqref{628pm815}`. -/
def matBOp (n N : ℕ) (R : Type*) [Mul R] [Zero R] [One R] (i : Fin (n - 1)) :
    Matrix (Word n N) (Word n N) R :=
  twoSiteOp n i (matB N R)

/-- Adjacent backward-push operator $\mathbf{B}'_i$ (indexed by `i : Fin (n - 1)`, acting on
positions `strand i` and `strandSucc i`) from `\eqref{628pm815}`. -/
def matB'Op (n N : ℕ) (R : Type*) [Mul R] [Zero R] [One R] (i : Fin (n - 1)) :
    Matrix (Word n N) (Word n N) R :=
  twoSiteOp n i (matB' N R)

theorem matBOp_def (n N : ℕ) (R : Type*) [Mul R] [Zero R] [One R] (i : Fin (n - 1)) :
    matBOp n N R i = twoSiteOp n i (matB N R) := by
  rfl

theorem matB'Op_def (n N : ℕ) (R : Type*) [Mul R] [Zero R] [One R] (i : Fin (n - 1)) :
    matB'Op n N R i = twoSiteOp n i (matB' N R) := by
  rfl

/-- 1-indexed operator $\mathbf{B}_j$ matching the `.tex` convention (`j = 0 ↦ 1` per line 1228,
`1 ≤ j ≤ n - 1 ↦ matBOp n N R ⟨j - 1, _⟩`). -/
def matBNat (n N : ℕ) (R : Type*) [Mul R] [Zero R] [One R] (j : ℕ) :
    Matrix (Word n N) (Word n N) R :=
  if hj : 1 ≤ j ∧ j ≤ n - 1 then matBOp n N R ⟨j - 1, by omega⟩ else 1

/-- 1-indexed operator $\mathbf{B}'_j$ matching the `.tex` convention (`j = 0 ↦ 1` per line 1228,
`1 ≤ j ≤ n - 1 ↦ matB'Op n N R ⟨j - 1, _⟩`). -/
def matB'Nat (n N : ℕ) (R : Type*) [Mul R] [Zero R] [One R] (j : ℕ) :
    Matrix (Word n N) (Word n N) R :=
  if hj : 1 ≤ j ∧ j ≤ n - 1 then matB'Op n N R ⟨j - 1, by omega⟩ else 1

@[simp]
theorem matBNat_zero (n N : ℕ) (R : Type*) [Mul R] [Zero R] [One R] :
    matBNat n N R 0 = 1 := by
  simp [matBNat]

@[simp]
theorem matB'Nat_zero (n N : ℕ) (R : Type*) [Mul R] [Zero R] [One R] :
    matB'Nat n N R 0 = 1 := by
  simp [matB'Nat]

theorem matBNat_eq_matBOp {n N : ℕ} (R : Type*) [Mul R] [Zero R] [One R] {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ n - 1) :
    matBNat n N R j = matBOp n N R ⟨j - 1, by omega⟩ := by
  simp [matBNat, hj1, hj2]

theorem matB'Nat_eq_matB'Op {n N : ℕ} (R : Type*) [Mul R] [Zero R] [One R] {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ n - 1) :
    matB'Nat n N R j = matB'Op n N R ⟨j - 1, by omega⟩ := by
  simp [matB'Nat, hj1, hj2]

/-! ### Ket basis action of $\mathbf{B}_i$ and $\mathbf{B}'_i$ -/

/-- Standard basis ket $\ket{\nu}$ in `Word n N → R`. -/
def ket {n N : ℕ} (R : Type*) [Zero R] [One R] (ν : Word n N) : Word n N → R :=
  Pi.single ν 1

@[simp]
theorem ket_apply {n N : ℕ} (R : Type*) [Zero R] [One R] (ν π : Word n N) :
    ket R ν π = if π = ν then 1 else 0 := by
  simp [ket, Pi.single_apply, eq_comm]

private theorem word_eq_comp_transposition_iff {n N : ℕ} (i : Fin (n - 1)) (π ν : Word n N) :
    ((∀ k : Fin n, k ≠ strand i → k ≠ strandSucc i → π k = ν k) ∧
      (π (strand i) = ν (strandSucc i) ∧ π (strandSucc i) = ν (strand i))) ↔
      π = ν ∘ transposition i := by
  constructor
  · rintro ⟨hout, h1, h2⟩
    funext k
    by_cases hk1 : k = strand i
    · subst hk1; simp [transposition_apply_strand, h1]
    · by_cases hk2 : k = strandSucc i
      · subst hk2; simp [transposition_apply_strandSucc, h2]
      · simp [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hk1 hk2, hout k hk1 hk2]
  · rintro rfl
    refine ⟨fun k hk1 hk2 ↦ ?_, ?_, ?_⟩
    · simp [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hk1 hk2]
    · simp [transposition_apply_strand]
    · simp [transposition_apply_strandSucc]

private theorem ite_ite_zero {P Q : Prop} [Decidable P] [Decidable Q] {R : Type*} [Zero R]
    (a : R) : (if P then if Q then a else 0 else 0) = if P ∧ Q then a else 0 := by
  split_ifs <;> tauto

/-- Action of $\mathbf{B}_i$ on a basis ket $\ket{\nu}$: swaps `strand i` and `strandSucc i` when
`ν (strand i) ≤ ν (strandSucc i)`, and vanishes otherwise (`\eqref{453pm812}`). -/
@[simp]
theorem matBOp_mulVec_ket {n N : ℕ} (R : Type*) [Semiring R] (i : Fin (n - 1)) (ν : Word n N) :
    (matBOp n N R i) *ᵥ ket R ν =
      if ν (strand i) ≤ ν (strandSucc i) then ket R (ν ∘ transposition i) else 0 := by
  funext π
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ν]
  · simp only [matBOp, twoSiteOp_apply, matB_apply, ket_apply, ↓reduceIte, mul_one]
    have hiff := word_eq_comp_transposition_iff i π ν
    by_cases hle : ν (strand i) ≤ ν (strandSucc i)
    · simp only [hle, ↓reduceIte, ket_apply, and_true, ite_ite_zero, hiff]
    · simp only [hle, ↓reduceIte, Pi.zero_apply, and_false]
      split_ifs <;> rfl
  · intro μ _ hμ
    simp [ket_apply, hμ]
  · intro h; exact absurd (Finset.mem_univ ν) h

/-- Action of $\mathbf{B}'_i$ on a basis ket $\ket{\nu}$: swaps `strand i` and `strandSucc i` when
`ν (strandSucc i) < ν (strand i)`, and vanishes otherwise (`\eqref{453pm812}`). -/
@[simp]
theorem matB'Op_mulVec_ket {n N : ℕ} (R : Type*) [Semiring R] (i : Fin (n - 1)) (ν : Word n N) :
    (matB'Op n N R i) *ᵥ ket R ν =
      if ν (strandSucc i) < ν (strand i) then ket R (ν ∘ transposition i) else 0 := by
  funext π
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ν]
  · simp only [matB'Op, twoSiteOp_apply, matB'_apply, ket_apply, ↓reduceIte, mul_one]
    have hiff := word_eq_comp_transposition_iff i π ν
    by_cases hlt : ν (strandSucc i) < ν (strand i)
    · simp only [hlt, ↓reduceIte, ket_apply, and_true, ite_ite_zero, hiff]
    · simp only [hlt, ↓reduceIte, Pi.zero_apply, and_false]
      split_ifs <;> rfl
  · intro μ _ hμ
    simp [ket_apply, hμ]
  · intro h; exact absurd (Finset.mem_univ ν) h

/-- Extensionality of word matrices via their action on standard basis kets $\ket{\nu}$. -/
theorem matrix_ext_ket {n N : ℕ} {R : Type*} [Semiring R]
    {M₁ M₂ : Matrix (Word n N) (Word n N) R}
    (h : ∀ ν : Word n N, M₁ *ᵥ ket R ν = M₂ *ᵥ ket R ν) : M₁ = M₂ := by
  ext π ν
  have hν := congrFun (h ν) π
  simpa [Matrix.mulVec, dotProduct, ket_apply, Finset.sum_ite_eq'] using hν

/-! ### Two-particle adjacent reducibility (Section 2.3) -/

/-- Two-particle reducibility at adjacent positions `(x, x + 1)` (`\eqref{931pm810}` from
`\eqref{350pm811}` and `\eqref{4201000pm726}`). -/
theorem twoParticle_reducibility_adjacent {N : ℕ}
    (U : ℤ → ℤ → ℝ → Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ)
    (U' : ℤ → ℤ → ℝ → Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ)
    (hfree : ∀ x₁ x₂ t, U' x₁ x₂ t = U (x₁ - 1) x₂ t + U x₁ (x₂ - 1) t - (2 : ℂ) • U x₁ x₂ t)
    (hbc : ∀ x t, U x x t = matB N ℂ * U (x - 1) x t + matB' N ℂ * U x (x + 1) t)
    (x : ℤ) (t : ℝ) :
    U' x (x + 1) t =
      U (x - 1) (x + 1) t + matB N ℂ * U (x - 1) x t + matB' N ℂ * U x (x + 1) t -
        (2 : ℂ) • U x (x + 1) t := by
  rw [hfree x (x + 1) t, add_sub_cancel_right, hbc x t, add_assoc]

end Papers.arxiv_2509_00830

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. M. Fedin, A. A. Morozov, "Mathematical
   aspects of the decomposition of diagonal U(N) operators", arXiv:2510.11735 (v1),
   https://arxiv.org/abs/2510.11735. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.UnitaryGroup
public import PaperLib.LinearAlgebra.Matrix.WalshHadamard
public import TauCeti.LinearAlgebra.Matrix.Pauli

/-!
# Foundational Carriers and Single-Qubit Gates for Diagonal $\mathbf{U}(2^n)$ Operators

This module formalizes the foundational tensor-product indexing, diagonal unitary matrices
$D_n(\alpha) \in \mathbf{U}(2^n)$ and $D_1(\varphi) \in \mathbf{SU}(2)$, and the involutive
off-diagonal unitary gate $X \in \mathbf{U}(2)$ from Section 2 of M. M. Fedin and A. A. Morozov,
*"Mathematical aspects of the decomposition of diagonal U(N) operators"*, `arXiv:2510.11735v1`,
reusing canonical qubit-indexing and Kronecker carriers
(`PaperLib.LinearAlgebra.Matrix.WalshHadamard`) and Pauli matrices
(`TauCeti.LinearAlgebra.Matrix.Pauli`).

## Main declarations

- `Papers.«arxiv-2510.11735».bitsEquiv`: big-endian bijection `(Fin n → Fin 2) ≃ Fin (2 ^ n)`.
- `Papers.«arxiv-2510.11735».finKronecker`: row-major Kronecker product on `Fin` matrices.
- `Papers.«arxiv-2510.11735».qubitKronecker`: qubit tensor step on `Fin (2 ^ m)` and `Fin 2`.
- `Papers.«arxiv-2510.11735».qubitTensor`: iterated $n$-qubit Kronecker product.
- `Papers.«arxiv-2510.11735».diagUnitary`: diagonal unitary matrix $D_n(\alpha)$.
- `Papers.«arxiv-2510.11735».diagSU2`: single-qubit diagonal gate $D_1(\varphi) \in \mathbf{SU}(2)$.
- `Papers.«arxiv-2510.11735».IsXMatrix`: gate predicate for $X \in \mathbf{U}(2)$.
- `Papers.«arxiv-2510.11735».conj_diagSU2_of_isXMatrix`: sign-flip identity
  $X D_1(\varphi) X = D_1(-\varphi)$.

## Source correspondence

- `def:D_n` (`parts/Chapter0.tex:50-61`): `diagUnitary`, `diagSU2`, `diagUnitary_zero_apply`.
- `def:X` (`parts/Chapter0.tex:63-72`): `IsXMatrix`, `pauliZ`, `pauliX`, `phaseX`.
- `eq:D_prop` (`parts/Chapter5.tex:90-93`): `diagSU2_mul`, `conj_diagSU2_of_isXMatrix`.

## Formalization notes

In `parts/Chapter5.tex:522` (intermediate proof step), $X$ is referred to as lying in
$\mathbf{SU}(2)$, whereas under `def:X` every admissible gate $X$ has $\det(X) = -1$ and lies in
$\mathbf{U}(2) \setminus \mathbf{SU}(2)$ (`det_of_isXMatrix`,
`not_mem_specialUnitaryGroup_of_isXMatrix`).
-/

public section

namespace Papers.arxiv_2510_11735

open Matrix Complex
open scoped Kronecker BigOperators

/-! ### Big-endian bit indexing and iterated Kronecker products -/

/-- Row-major split equivalence `Fin (2 ^ m) × Fin 2 ≃ Fin (2 ^ (m + 1))` sending `(j, b)` to
`2 * j + b`. -/
abbrev qubitSplitEquiv (m : ℕ) : Fin (2 ^ m) × Fin 2 ≃ Fin (2 ^ (m + 1)) :=
  Matrix.qubitSplitEquiv m
theorem qubitSplitEquiv_val {m : ℕ} (j : Fin (2 ^ m)) (b : Fin 2) :
    (qubitSplitEquiv m (j, b)).1 = b.1 + 2 * j.1 := by
  rw [Matrix.qubitSplitEquiv_val, Nat.add_comm]
theorem qubitSplitEquiv_symm_fst_val {m : ℕ} (p : Fin (2 ^ (m + 1))) :
    ((qubitSplitEquiv m).symm p).1.1 = p.1 / 2 := by
  have h := Matrix.qubitSplitEquiv_val m ((Matrix.qubitSplitEquiv m).symm p)
  rw [Equiv.apply_symm_apply] at h
  have hb : ((Matrix.qubitSplitEquiv m).symm p).2.val < 2 :=
    ((Matrix.qubitSplitEquiv m).symm p).2.isLt
  change ((Matrix.qubitSplitEquiv m).symm p).1.val = (p : ℕ) / 2; omega
theorem qubitSplitEquiv_symm_snd_val {m : ℕ} (p : Fin (2 ^ (m + 1))) :
    ((qubitSplitEquiv m).symm p).2.1 = p.1 % 2 := by
  have h := Matrix.qubitSplitEquiv_val m ((Matrix.qubitSplitEquiv m).symm p)
  rw [Equiv.apply_symm_apply] at h
  have hb : ((Matrix.qubitSplitEquiv m).symm p).2.val < 2 :=
    ((Matrix.qubitSplitEquiv m).symm p).2.isLt
  change ((Matrix.qubitSplitEquiv m).symm p).2.val = (p : ℕ) % 2; omega

/-- Big-endian equivalence between $n$-bit tuples `Fin n → Fin 2` and `Fin (2 ^ n)`, ordering
basis states lexicographically with qubit `0` most significant and qubit `n - 1` least
significant. -/
abbrev bitsEquiv : (n : ℕ) → (Fin n → Fin 2) ≃ Fin (2 ^ n) := Matrix.bitsEquiv
theorem bitsEquiv_zero_val (ρ : Fin 0 → Fin 2) : (bitsEquiv 0 ρ).1 = 0 := by
  rw [Matrix.bitsEquiv_zero]; rfl
theorem bitsEquiv_succ_val {m : ℕ} (ρ : Fin (m + 1) → Fin 2) :
    (bitsEquiv (m + 1) ρ).1 = (ρ (Fin.last m)).1 + 2 * (bitsEquiv m (Fin.init ρ)).1 := by
  rw [Matrix.bitsEquiv_succ, qubitSplitEquiv_val]
theorem bitsEquiv_succ_snoc {m : ℕ} (ρ : Fin m → Fin 2) (b : Fin 2) :
    bitsEquiv (m + 1) (Fin.snoc ρ b) = qubitSplitEquiv m (bitsEquiv m ρ, b) := by
  rw [Matrix.bitsEquiv_succ, Fin.init_snoc, Fin.snoc_last]
theorem bitsEquiv_symm_qubitSplitEquiv {m : ℕ} (j : Fin (2 ^ m)) (b : Fin 2) :
    (bitsEquiv (m + 1)).symm (qubitSplitEquiv m (j, b)) = Fin.snoc ((bitsEquiv m).symm j) b :=
  Matrix.bitsEquiv_symm_qubitSplitEquiv m j b

/-- Explicit integer value of a bit tuple in big-endian binary representation
$\sum_{i=0}^{n-1} 2^{n - 1 - i} \rho_i$. -/
abbrev bitIndex (n : ℕ) (ρ : Fin n → Fin 2) : ℕ := Matrix.bitIndex n ρ
theorem bitIndex_def (n : ℕ) (ρ : Fin n → Fin 2) :
    bitIndex n ρ = ∑ i : Fin n, 2 ^ (n - 1 - i.1) * (ρ i).1 :=
  (Matrix.bitIndex_def n ρ).trans (Finset.sum_congr rfl fun _ _ ↦ Nat.mul_comm _ _)
theorem bitIndex_zero (ρ : Fin 0 → Fin 2) : bitIndex 0 ρ = 0 := Matrix.bitIndex_zero ρ
theorem bitsEquiv_val_eq_bitIndex : ∀ (n : ℕ) (ρ : Fin n → Fin 2),
    (bitsEquiv n ρ).1 = bitIndex n ρ := Matrix.bitsEquiv_val_eq_bitIndex

/-- Row-major Kronecker product of square matrices indexed by `Fin a` and `Fin b`, reindexed to
`Fin (a * b)` along `finProdFinEquiv`. -/
abbrev finKronecker {R : Type*} [Mul R] {a b : ℕ}
    (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin b) (Fin b) R) :
    Matrix (Fin (a * b)) (Fin (a * b)) R := Matrix.finKronecker A B
theorem finKronecker_def {R : Type*} [Mul R] {a b : ℕ}
    (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin b) (Fin b) R) :
    finKronecker A B = (A ⊗ₖ B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm :=
  Matrix.finKronecker_def A B
theorem finKronecker_apply {R : Type*} [Mul R] {a b : ℕ}
    (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin b) (Fin b) R) (p q : Fin (a * b)) :
    finKronecker A B p q =
      A (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1 *
        B (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2 :=
  Matrix.finKronecker_apply A B p q
theorem finKronecker_apply_finProdFinEquiv {R : Type*} [Mul R] {a b : ℕ}
    (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin b) (Fin b) R)
    (i₁ i₂ : Fin a) (j₁ j₂ : Fin b) :
    finKronecker A B (finProdFinEquiv (i₁, j₁)) (finProdFinEquiv (i₂, j₂)) = A i₁ i₂ * B j₁ j₂ :=
  Matrix.finKronecker_apply_finProdFinEquiv A B (i₁, j₁) (i₂, j₂)
theorem finKronecker_one {R : Type*} [MulZeroOneClass R] {a b : ℕ} :
    finKronecker (1 : Matrix (Fin a) (Fin a) R) (1 : Matrix (Fin b) (Fin b) R) = 1 :=
  Matrix.finKronecker_one
theorem finKronecker_mul {R : Type*} [CommSemiring R] {a b : ℕ}
    (A₁ A₂ : Matrix (Fin a) (Fin a) R) (B₁ B₂ : Matrix (Fin b) (Fin b) R) :
    finKronecker A₁ B₁ * finKronecker A₂ B₂ = finKronecker (A₁ * A₂) (B₁ * B₂) :=
  (Matrix.finKronecker_mul A₁ A₂ B₁ B₂).symm

/-- Qubit tensor step $A \otimes B$ on `Fin (2 ^ (m + 1))` for $A$ on $m$ qubits and $B$ on $1$
qubit. -/
abbrev qubitKronecker {R : Type*} [Mul R] {m : ℕ}
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) R) (B : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) R := Matrix.qubitKronecker A B
theorem qubitKronecker_def {R : Type*} [Mul R] {m : ℕ}
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) R) (B : Matrix (Fin 2) (Fin 2) R) :
    qubitKronecker A B = (A ⊗ₖ B).submatrix (qubitSplitEquiv m).symm (qubitSplitEquiv m).symm :=
  Matrix.qubitKronecker_def A B
theorem qubitKronecker_apply_split {R : Type*} [Mul R] {m : ℕ}
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) R) (B : Matrix (Fin 2) (Fin 2) R)
    (j₁ j₂ : Fin (2 ^ m)) (b₁ b₂ : Fin 2) :
    qubitKronecker A B (qubitSplitEquiv m (j₁, b₁)) (qubitSplitEquiv m (j₂, b₂)) =
      A j₁ j₂ * B b₁ b₂ := Matrix.qubitKronecker_apply_split A B (j₁, b₁) (j₂, b₂)
theorem qubitKronecker_apply {R : Type*} [Mul R] {m : ℕ}
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) R) (B : Matrix (Fin 2) (Fin 2) R)
    (p q : Fin (2 ^ (m + 1))) :
    qubitKronecker A B p q =
      A ((qubitSplitEquiv m).symm p).1 ((qubitSplitEquiv m).symm q).1 *
        B ((qubitSplitEquiv m).symm p).2 ((qubitSplitEquiv m).symm q).2 :=
  Matrix.qubitKronecker_apply A B p q
theorem qubitKronecker_one {R : Type*} [MulZeroOneClass R] {m : ℕ} :
    qubitKronecker (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) R) (1 : Matrix (Fin 2) (Fin 2) R) = 1 :=
  Matrix.qubitKronecker_one
theorem qubitKronecker_mul {R : Type*} [CommSemiring R] {m : ℕ}
    (A₁ A₂ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) R) (B₁ B₂ : Matrix (Fin 2) (Fin 2) R) :
    qubitKronecker A₁ B₁ * qubitKronecker A₂ B₂ = qubitKronecker (A₁ * A₂) (B₁ * B₂) :=
  (Matrix.qubitKronecker_mul A₁ A₂ B₁ B₂).symm
theorem qubitKronecker_transpose {R : Type*} [Mul R] {m : ℕ}
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) R) (B : Matrix (Fin 2) (Fin 2) R) :
    (qubitKronecker A B)ᵀ = qubitKronecker Aᵀ Bᵀ := Matrix.qubitKronecker_transpose A B
theorem qubitKronecker_conjTranspose {R : Type*} [CommSemiring R] [StarRing R] {m : ℕ}
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) R) (B : Matrix (Fin 2) (Fin 2) R) :
    (qubitKronecker A B)ᴴ = qubitKronecker Aᴴ Bᴴ := Matrix.qubitKronecker_conjTranspose A B
theorem qubitKronecker_smul_right {R : Type*} [CommSemiring R] {m : ℕ} (c : R)
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) R) (B : Matrix (Fin 2) (Fin 2) R) :
    qubitKronecker A (c • B) = c • qubitKronecker A B := Matrix.qubitKronecker_smul_right c A B
theorem qubitKronecker_smul_left {R : Type*} [CommSemiring R] {m : ℕ} (c : R)
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) R) (B : Matrix (Fin 2) (Fin 2) R) :
    qubitKronecker (c • A) B = c • qubitKronecker A B := Matrix.qubitKronecker_smul_left c A B
theorem qubitKronecker_add_right {R : Type*} [NonUnitalNonAssocSemiring R] {m : ℕ}
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) R) (B₁ B₂ : Matrix (Fin 2) (Fin 2) R) :
    qubitKronecker A (B₁ + B₂) = qubitKronecker A B₁ + qubitKronecker A B₂ :=
  Matrix.qubitKronecker_add_right A B₁ B₂
theorem qubitKronecker_add_left {R : Type*} [NonUnitalNonAssocSemiring R] {m : ℕ}
    (A₁ A₂ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) R) (B : Matrix (Fin 2) (Fin 2) R) :
    qubitKronecker (A₁ + A₂) B = qubitKronecker A₁ B + qubitKronecker A₂ B :=
  Matrix.qubitKronecker_add_left A₁ A₂ B
theorem qubitKronecker_diagonal {R : Type*} [MulZeroClass R] {m : ℕ}
    (d₁ : Fin (2 ^ m) → R) (d₂ : Fin 2 → R) :
    qubitKronecker (diagonal d₁) (diagonal d₂) =
      diagonal (fun p ↦ d₁ ((qubitSplitEquiv m).symm p).1 * d₂ ((qubitSplitEquiv m).symm p).2) :=
  Matrix.qubitKronecker_diagonal d₁ d₂
theorem qubitKronecker_det {R : Type*} [CommRing R] {m : ℕ}
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) R) (B : Matrix (Fin 2) (Fin 2) R) :
    (qubitKronecker A B).det = A.det ^ 2 * B.det ^ (2 ^ m) := Matrix.qubitKronecker_det A B
theorem qubitKronecker_mem_unitaryGroup {m : ℕ}
    {A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ} {B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (Fin (2 ^ m)) ℂ) (hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    qubitKronecker A B ∈ Matrix.unitaryGroup (Fin (2 ^ (m + 1))) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hA hB ⊢
  rw [qubitKronecker_conjTranspose, qubitKronecker_mul, hA, hB, qubitKronecker_one]

/-- Iterated $n$-qubit Kronecker product $\bigotimes_{q=0}^{n-1} F(q)$ in
`Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R`. -/
abbrev qubitTensor {R : Type*} [MulZeroOneClass R] :
    (n : ℕ) → (Fin n → Matrix (Fin 2) (Fin 2) R) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R :=
  Matrix.qubitTensor
theorem qubitTensor_zero {R : Type*} [MulZeroOneClass R]
    (F : Fin 0 → Matrix (Fin 2) (Fin 2) R) : qubitTensor 0 F = 1 := Matrix.qubitTensor_zero F
theorem qubitTensor_succ {R : Type*} [MulZeroOneClass R] {m : ℕ}
    (F : Fin (m + 1) → Matrix (Fin 2) (Fin 2) R) :
    qubitTensor (m + 1) F = qubitKronecker (qubitTensor m (F ∘ Fin.castSucc)) (F (Fin.last m)) :=
  Matrix.qubitTensor_succ m F
theorem qubitTensor_one {R : Type*} [MulZeroOneClass R] :
    ∀ n : ℕ, qubitTensor n (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) R)) = 1 := Matrix.qubitTensor_one
theorem qubitTensor_bitsEquiv_apply {R : Type*} [CommSemiring R] :
    ∀ (n : ℕ) (F : Fin n → Matrix (Fin 2) (Fin 2) R) (ρ σ : Fin n → Fin 2),
      qubitTensor n F (bitsEquiv n ρ) (bitsEquiv n σ) = ∏ q : Fin n, F q (ρ q) (σ q) :=
  Matrix.qubitTensor_bitsEquiv_apply
theorem qubitTensor_mul {R : Type*} [CommSemiring R] :
    ∀ (n : ℕ) (F₁ F₂ : Fin n → Matrix (Fin 2) (Fin 2) R),
      qubitTensor n F₁ * qubitTensor n F₂ = qubitTensor n (fun q ↦ F₁ q * F₂ q) :=
  fun n F₁ F₂ ↦ (Matrix.qubitTensor_mul n F₁ F₂).symm
theorem qubitTensor_transpose {R : Type*} [MulZeroOneClass R] :
    ∀ (n : ℕ) (F : Fin n → Matrix (Fin 2) (Fin 2) R),
      (qubitTensor n F)ᵀ = qubitTensor n (fun q ↦ (F q)ᵀ) := Matrix.qubitTensor_transpose
theorem qubitTensor_conjTranspose {R : Type*} [CommSemiring R] [StarRing R] :
    ∀ (n : ℕ) (F : Fin n → Matrix (Fin 2) (Fin 2) R),
      (qubitTensor n F)ᴴ = qubitTensor n (fun q ↦ (F q)ᴴ) := Matrix.qubitTensor_conjTranspose

/-! ### Diagonal unitary operators $D_n$ and $D_1$ (`def:D_n`) -/

/-- Diagonal unitary matrix $D_n(\alpha_1, \dots, \alpha_{2^n}) =
\mathrm{diag}(e^{i\alpha_1}, \dots, e^{i\alpha_{2^n}}) \in \mathbf{U}(2^n)$. -/
noncomputable def diagUnitary (n : ℕ) (α : Fin (2 ^ n) → ℝ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  diagonal (fun j ↦ Complex.exp (Complex.I * (α j : ℂ)))

theorem diagUnitary_def (n : ℕ) (α : Fin (2 ^ n) → ℝ) :
    diagUnitary n α = diagonal (fun j ↦ Complex.exp (Complex.I * (α j : ℂ))) := by rfl
@[simp] theorem diagUnitary_apply_self (n : ℕ) (α : Fin (2 ^ n) → ℝ) (j : Fin (2 ^ n)) :
    diagUnitary n α j j = Complex.exp (Complex.I * (α j : ℂ)) := diagonal_apply_eq _ j
theorem diagUnitary_apply_ne (n : ℕ) (α : Fin (2 ^ n) → ℝ) {j k : Fin (2 ^ n)} (h : j ≠ k) :
    diagUnitary n α j k = 0 := diagonal_apply_ne _ h
theorem diagUnitary_isDiag (n : ℕ) (α : Fin (2 ^ n) → ℝ) : (diagUnitary n α).IsDiag :=
  isDiag_diagonal _
/-- Base-level relation $D_0(\alpha_1) = e^{i\alpha_1}$ on the $1 \times 1$ index `0 : Fin 1`. -/
theorem diagUnitary_zero_apply (α : Fin (2 ^ 0) → ℝ) :
    diagUnitary 0 α 0 0 = Complex.exp (Complex.I * (α 0 : ℂ)) := by rfl

@[simp] theorem diagUnitary_zero_param (n : ℕ) : diagUnitary n (fun _ ↦ 0) = 1 := by
  ext j k
  by_cases h : j = k
  · subst h; simp [diagUnitary]
  · simp [diagUnitary, diagonal_apply_ne _ h, Matrix.one_apply_ne h]

theorem diagUnitary_mul (n : ℕ) (α₁ α₂ : Fin (2 ^ n) → ℝ) :
    diagUnitary n α₁ * diagUnitary n α₂ = diagUnitary n (fun j ↦ α₁ j + α₂ j) := by
  rw [diagUnitary, diagUnitary, diagUnitary, diagonal_mul_diagonal]
  congr 1; ext j; rw [← Complex.exp_add]; push_cast; ring_nf

@[simp] theorem diagUnitary_conjTranspose (n : ℕ) (α : Fin (2 ^ n) → ℝ) :
    (diagUnitary n α)ᴴ = diagUnitary n (fun j ↦ -α j) := by
  ext j k
  by_cases h : j = k
  · subst h
    simp only [conjTranspose_apply, diagUnitary_apply_self, star_def, ← Complex.exp_conj]
    congr 1; simp
  · rw [conjTranspose_apply, diagUnitary_apply_ne n α (Ne.symm h), diagUnitary_apply_ne n _ h,
      star_zero]

theorem diagUnitary_mem_unitaryGroup (n : ℕ) (α : Fin (2 ^ n) → ℝ) :
    diagUnitary n α ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, diagUnitary_conjTranspose,
    diagUnitary_mul]
  simp

theorem diagUnitary_qubitKronecker_one (m : ℕ) (α : Fin (2 ^ m) → ℝ) :
    qubitKronecker (diagUnitary m α) (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      diagUnitary (m + 1) (fun p ↦ α ((qubitSplitEquiv m).symm p).1) := by
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) = diagonal (fun _ ↦ 1) := diagonal_one.symm
  rw [h1, diagUnitary, qubitKronecker_diagonal, diagUnitary]
  congr 1; ext p; simp

/-- Single-qubit diagonal $\mathbf{SU}(2)$ gate $D_1(\varphi) = D_1(\varphi, -\varphi) =
\mathrm{diag}(e^{i\varphi}, e^{-i\varphi})$. -/
noncomputable def diagSU2 (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal (fun b ↦ if b = 0 then Complex.exp (Complex.I * (φ : ℂ))
    else Complex.exp (-Complex.I * (φ : ℂ)))

theorem diagSU2_eq_diagUnitary (φ : ℝ) :
    diagSU2 φ = diagUnitary 1 (fun b ↦ if b = 0 then φ else -φ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diagSU2, diagUnitary, neg_mul]

@[simp] theorem diagSU2_apply_zero_zero (φ : ℝ) :
    diagSU2 φ 0 0 = Complex.exp (Complex.I * (φ : ℂ)) := by simp [diagSU2]
@[simp] theorem diagSU2_apply_one_one (φ : ℝ) :
    diagSU2 φ 1 1 = Complex.exp (-Complex.I * (φ : ℂ)) := by simp [diagSU2]
@[simp] theorem diagSU2_apply_zero_one (φ : ℝ) : diagSU2 φ 0 1 = 0 := by simp [diagSU2]
@[simp] theorem diagSU2_apply_one_zero (φ : ℝ) : diagSU2 φ 1 0 = 0 := by simp [diagSU2]
theorem diagSU2_isDiag (φ : ℝ) : (diagSU2 φ).IsDiag := isDiag_diagonal _

@[simp] theorem diagSU2_zero : diagSU2 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diagSU2]

theorem diagSU2_mul (φ₁ φ₂ : ℝ) : diagSU2 φ₁ * diagSU2 φ₂ = diagSU2 (φ₁ + φ₂) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [diagSU2, Matrix.mul_apply, ← Complex.exp_add] <;> ring_nf

@[simp] theorem diagSU2_det (φ : ℝ) : (diagSU2 φ).det = 1 := by
  rw [Matrix.det_fin_two]; simp [← Complex.exp_add]

@[simp] theorem diagSU2_conjTranspose (φ : ℝ) : (diagSU2 φ)ᴴ = diagSU2 (-φ) := by
  rw [diagSU2_eq_diagUnitary, diagUnitary_conjTranspose, diagSU2_eq_diagUnitary]
  congr 1; ext b; fin_cases b <;> simp

theorem diagSU2_mem_unitaryGroup (φ : ℝ) : diagSU2 φ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [diagSU2_eq_diagUnitary]; exact diagUnitary_mem_unitaryGroup 1 _

theorem diagSU2_mem_specialUnitaryGroup (φ : ℝ) :
    diagSU2 φ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]; exact ⟨diagSU2_mem_unitaryGroup φ, diagSU2_det φ⟩

/-! ### Off-diagonal involutive unitary gate $X$ (`def:X`) -/

/-- Single-qubit Pauli-$Z$ matrix $\mathrm{diag}(1, -1)$ via `TauCeti.pauli`. -/
noncomputable def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 0, 1]
theorem pauliZ_eq_tauCeti_pauli : pauliZ = TauCeti.pauli ![0, 0, 1] := by rfl
@[simp] theorem pauliZ_zero_zero : pauliZ 0 0 = 1 := by simp [pauliZ, TauCeti.pauli_apply]
@[simp] theorem pauliZ_one_one : pauliZ 1 1 = -1 := by simp [pauliZ, TauCeti.pauli_apply]
@[simp] theorem pauliZ_zero_one : pauliZ 0 1 = 0 := by simp [pauliZ, TauCeti.pauli_apply]
@[simp] theorem pauliZ_one_zero : pauliZ 1 0 = 0 := by simp [pauliZ, TauCeti.pauli_apply]

/-- Standard single-qubit Pauli-$X$ matrix $\begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix}$ via
`TauCeti.pauli`. -/
noncomputable def pauliX : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![1, 0, 0]
theorem pauliX_eq_tauCeti_pauli : pauliX = TauCeti.pauli ![1, 0, 0] := by rfl
@[simp] theorem pauliX_zero_zero : pauliX 0 0 = 0 := by simp [pauliX, TauCeti.pauli_apply]
@[simp] theorem pauliX_one_one : pauliX 1 1 = 0 := by simp [pauliX, TauCeti.pauli_apply]
@[simp] theorem pauliX_zero_one : pauliX 0 1 = 1 := by simp [pauliX, TauCeti.pauli_apply]
@[simp] theorem pauliX_one_zero : pauliX 1 0 = 1 := by simp [pauliX, TauCeti.pauli_apply]

/-- Off-diagonal phase family $X(\theta) =
\begin{bmatrix} 0 & e^{i\theta} \\ e^{-i\theta} & 0 \end{bmatrix} \in \mathbf{U}(2)$ parametrizing
all solutions of Definition `def:X`. -/
noncomputable def phaseX (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then Complex.exp (Complex.I * (θ : ℂ))
    else if i = 1 ∧ j = 0 then Complex.exp (-Complex.I * (θ : ℂ))
    else 0

theorem phaseX_eq_tauCeti_pauli (θ : ℝ) :
    phaseX θ = TauCeti.pauli ![Real.cos θ, -Real.sin θ, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [phaseX, TauCeti.pauli_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · simp
  · rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]; simp [sub_eq_add_neg, neg_mul]
  · rw [show (-Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [Complex.exp_mul_I]; simp [neg_mul]
  · simp

@[simp] theorem phaseX_zero : phaseX 0 = pauliX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [phaseX]

/-- Defining conditions for the matrix $X \in \mathbf{U}(2)$ from Definition `def:X`:
$X \in \mathbf{U}(2)$, $X^2 = I$, $\mathrm{Tr}(IX) = 0$, and $\mathrm{Tr}(ZX) = 0$. -/
def IsXMatrix (X : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  X ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ X ^ 2 = 1 ∧
    Matrix.trace ((1 : Matrix (Fin 2) (Fin 2) ℂ) * X) = 0 ∧ Matrix.trace (pauliZ * X) = 0

theorem isXMatrix_iff (X : Matrix (Fin 2) (Fin 2) ℂ) :
    IsXMatrix X ↔
      X ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ X ^ 2 = 1 ∧
        Matrix.trace ((1 : Matrix (Fin 2) (Fin 2) ℂ) * X) = 0 ∧ Matrix.trace (pauliZ * X) = 0 :=
  Iff.rfl

theorem IsXMatrix.mem_unitaryGroup {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsXMatrix X) :
    X ∈ Matrix.unitaryGroup (Fin 2) ℂ := hX.1
theorem IsXMatrix.sq_eq_one {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsXMatrix X) : X ^ 2 = 1 := hX.2.1
theorem IsXMatrix.mul_self {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsXMatrix X) : X * X = 1 := by
  simpa [sq] using hX.2.1

theorem IsXMatrix.conjTranspose_eq_self {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsXMatrix X) :
    Xᴴ = X := by
  have hu : X * Xᴴ = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using hX.1
  calc Xᴴ = (X * X) * Xᴴ := by rw [hX.mul_self, one_mul]
    _ = X * (X * Xᴴ) := by rw [mul_assoc]
    _ = X := by rw [hu, mul_one]

theorem isXMatrix_entries {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsXMatrix X) :
    X 0 0 = 0 ∧ X 1 1 = 0 ∧ X 0 1 * X 1 0 = 1 ∧ X 0 1 ≠ 0 ∧ X 1 0 ≠ 0 := by
  rcases hX with ⟨_, hsq, htr1, htrZ⟩
  rw [one_mul, Matrix.trace_fin_two] at htr1
  have htrZ' : X 0 0 - X 1 1 = 0 := by
    simpa [Matrix.trace_fin_two, Matrix.mul_apply, sub_eq_add_neg] using htrZ
  have h00 : X 0 0 = 0 := by
    have h2 : (2 : ℂ) * X 0 0 = 0 := by linear_combination htr1 + htrZ'
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have h11 : X 1 1 = 0 := by linear_combination htr1 - h00
  have hbc : X 0 1 * X 1 0 = 1 := by
    have hentry := congr_fun (congr_fun hsq 0) 0
    simpa [sq, Matrix.mul_apply, h00, h11] using hentry
  exact ⟨h00, h11, hbc, left_ne_zero_of_mul_eq_one hbc, right_ne_zero_of_mul_eq_one hbc⟩

private theorem isXMatrix_tauCeti_pauli {x : Fin 3 → ℝ} (hx2 : x 2 = 0) (hxnorm : x ⬝ᵥ x = 1) :
    IsXMatrix (TauCeti.pauli x) := by
  have hsq : TauCeti.pauli x * TauCeti.pauli x = 1 := by
    rw [TauCeti.pauli_mul_self, hxnorm]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      (TauCeti.isHermitian_pauli x).eq]
    exact hsq
  · simpa [sq] using hsq
  · rw [one_mul, TauCeti.trace_pauli]
  · rw [pauliZ_eq_tauCeti_pauli, TauCeti.trace_pauli_mul_pauli]
    have hdot : (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ x = 0 := by
      simp [dotProduct, Fin.sum_univ_three, hx2]
    rw [hdot]; simp

theorem phaseX_isXMatrix (θ : ℝ) : IsXMatrix (phaseX θ) := by
  rw [phaseX_eq_tauCeti_pauli]
  refine isXMatrix_tauCeti_pauli rfl ?_
  simp [dotProduct, Fin.sum_univ_three]
  linear_combination Real.cos_sq_add_sin_sq θ

/-- Non-trivial complex phase witness for `IsXMatrix` at $\theta = \pi / 4$. -/
theorem phaseX_quarter_pi_isXMatrix : IsXMatrix (phaseX (Real.pi / 4)) :=
  phaseX_isXMatrix (Real.pi / 4)

/-- Complete classification of Definition `def:X`: a $2 \times 2$ matrix satisfies `IsXMatrix X`
if and only if $X = X(\theta)$ (`phaseX θ`) for some real phase $\theta \in \mathbb{R}$. -/
theorem isXMatrix_iff_exists_phaseX (X : Matrix (Fin 2) (Fin 2) ℂ) :
    IsXMatrix X ↔ ∃ θ : ℝ, X = phaseX θ := by
  constructor
  · intro hX
    rcases isXMatrix_entries hX with ⟨h00, h11, hbc, _, _⟩
    have h10_conj : star (X 0 1) = X 1 0 := by
      simpa [conjTranspose_apply] using congr_fun (congr_fun hX.conjTranspose_eq_self 1) 0
    have hnorm : X 0 1 ∈ Submonoid.unitSphere ℂ := by
      refine mem_sphere_zero_iff_norm.mpr ?_
      have hmul : X 0 1 * star (X 0 1) = 1 := by rw [h10_conj]; exact hbc
      have hn2 : ‖X 0 1‖ * ‖X 0 1‖ = 1 := by
        simpa [norm_mul, norm_star] using congr_arg norm hmul
      nlinarith [norm_nonneg (X 0 1)]
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective ⟨X 0 1, hnorm⟩
    refine ⟨θ, ?_⟩
    have h01 : X 0 1 = Complex.exp (Complex.I * (θ : ℂ)) := by
      simpa [Circle.coe_exp, mul_comm] using congr_arg Subtype.val hθ.symm
    have h10 : X 1 0 = Complex.exp (-Complex.I * (θ : ℂ)) := by
      rw [← h10_conj, h01, star_def, ← Complex.exp_conj]; congr 1; simp
    ext i j; fin_cases i <;> fin_cases j <;> simp [phaseX, h00, h11, h01, h10]
  · rintro ⟨θ, rfl⟩; exact phaseX_isXMatrix θ

/-- Bloch-vector classification of Definition `def:X`: `IsXMatrix X` holds if and only if
$X = \mathrm{pauli}(x)$ for a unit equatorial Bloch vector $x \in \mathbb{R}^3$ ($x_2 = 0$,
$x \cdot x = 1$). -/
theorem isXMatrix_iff_exists_tauCeti_pauli (X : Matrix (Fin 2) (Fin 2) ℂ) :
    IsXMatrix X ↔ ∃ x : Fin 3 → ℝ, x 2 = 0 ∧ x ⬝ᵥ x = 1 ∧ X = TauCeti.pauli x := by
  constructor
  · intro hX
    rcases (isXMatrix_iff_exists_phaseX X).mp hX with ⟨θ, rfl⟩
    refine ⟨![Real.cos θ, -Real.sin θ, 0], rfl, ?_, phaseX_eq_tauCeti_pauli θ⟩
    simp [dotProduct, Fin.sum_univ_three]
    linear_combination Real.cos_sq_add_sin_sq θ
  · rintro ⟨x, hx2, hxnorm, rfl⟩; exact isXMatrix_tauCeti_pauli hx2 hxnorm

theorem pauliX_isXMatrix : IsXMatrix pauliX := by
  rw [← phaseX_zero]; exact phaseX_isXMatrix 0

theorem not_isDiag_of_isXMatrix {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsXMatrix X) : ¬ X.IsDiag :=
  fun hdiag ↦ (isXMatrix_entries hX).2.2.2.1 (hdiag (by decide : (0 : Fin 2) ≠ 1))

/-- Every gate $X$ satisfying Definition `def:X` has determinant $-1$, hence lies in
$\mathbf{U}(2) \setminus \mathbf{SU}(2)$. -/
theorem det_of_isXMatrix {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsXMatrix X) : X.det = -1 := by
  rcases isXMatrix_entries hX with ⟨h00, h11, hbc, _, _⟩
  rw [Matrix.det_fin_two, h00, h11, mul_zero, zero_sub, hbc]

theorem not_mem_specialUnitaryGroup_of_isXMatrix {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : IsXMatrix X) : X ∉ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, det_of_isXMatrix hX]; intro h; norm_num at h

/-- Sign-flipping conjugation property $X D_1(\varphi) X = D_1(-\varphi)$ (`eq:D_prop`). -/
theorem conj_diagSU2_of_isXMatrix {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsXMatrix X) (φ : ℝ) :
    X * diagSU2 φ * X = diagSU2 (-φ) := by
  rcases isXMatrix_entries hX with ⟨h00, h11, hbc, _, _⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, h00, h11, mul_comm (X 1 0) (X 0 1), mul_left_comm, mul_assoc, hbc]

theorem mul_diagSU2_comm_of_isXMatrix {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsXMatrix X) (φ : ℝ) :
    X * diagSU2 φ = diagSU2 (-φ) * X := by
  calc X * diagSU2 φ = (X * diagSU2 φ * X) * X := by rw [mul_assoc, hX.mul_self, mul_one]
    _ = diagSU2 (-φ) * X := by rw [conj_diagSU2_of_isXMatrix hX φ]

end Papers.arxiv_2510_11735

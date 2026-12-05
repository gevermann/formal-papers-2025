module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Wang, Lasha Ephremidze, Ronaldo
   García Reyes, Pedro Valdes-Sosa, "Exponential Speedup of the Janashia-Lagvilava Matrix
   Spectral Factorization Algorithm", arXiv:2503.02553v1, https://arxiv.org/abs/2503.02553.
   Original paper copyright © 2025 Ying Wang, Lasha Ephremidze, Ronaldo García Reyes,
   Pedro Valdes-Sosa, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5; https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Definitions and Block / Laurent Matrix Polynomial API (`arXiv:2503.02553`)

This module formalizes the foundational notation from Section 2 of `arXiv:2503.02553`:
- The entrywise matrix maximum norm $|A|_\infty$ (`main.tex:69-71`).
- Block matrix transpose $A^{T_b}$ and block Hermitian conjugate $A^{H_b}$ (`main.tex:80-99`,
  Eq. `\label{S0}`).
- Laurent matrix polynomials $\mathcal{P}_{\{-n_1,n_2\}}(M)$, $\mathcal{P}^+_N(M)$,
  $\mathcal{P}^-_N(M)$, $\mathcal{P}^+(M)$, and $\mathcal{P}^-(M)$ (`main.tex:100-108`) and
  their algebraic closure and convolution properties.
-/

public section

namespace Papers.arxiv_2503_02553

open Matrix LaurentPolynomial Complex

/-! ## Section 2: Matrix Entrywise Maximum Norm and Block Matrix Operations -/

/-- The entrywise maximum magnitude $|A|_\infty = \max_{1 \le i,j \le r} |a_{ij}|$ for a complex
matrix $A$ (`main.tex:69-71`). -/
noncomputable def matrixMaxNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : ℝ :=
  (Finset.univ : Finset (m × n)).fold max 0 (fun p => ‖A p.1 p.2‖)

@[simp]
theorem matrixMaxNorm_zero {m n : Type*} [Fintype m] [Fintype n] :
    matrixMaxNorm (0 : Matrix m n ℂ) = 0 := by
  dsimp [matrixMaxNorm]
  simp only [norm_zero]
  generalize (Finset.univ : Finset (m × n)) = s
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.fold_cons ha, ih, max_self]

theorem matrixMaxNorm_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : 0 ≤ matrixMaxNorm A := by
  dsimp [matrixMaxNorm]
  generalize (Finset.univ : Finset (m × n)) = s
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.fold_cons ha]
    exact le_max_of_le_left (norm_nonneg _)

/-- The block transpose $A^{T_b}$ of a block matrix $A = [B_{ij}]$, which transposes the outer
block indices $(i, j) \mapsto (j, i)$ while keeping each inner block $B_{ji}$ un-transposed
(`main.tex:80-86`, Eq. `\label{S0}`). -/
def blockTranspose {m n p q R : Type*} (A : Matrix m n (Matrix p q R)) :
    Matrix n m (Matrix p q R) :=
  Matrix.of fun i j => A j i

@[simp]
theorem blockTranspose_apply {m n p q R : Type*} (A : Matrix m n (Matrix p q R))
    (i : n) (j : m) :
    blockTranspose A i j = A j i := by
  rfl

@[simp]
theorem blockTranspose_blockTranspose {m n p q R : Type*}
    (A : Matrix m n (Matrix p q R)) :
    blockTranspose (blockTranspose A) = A := by
  rfl

/-- The block Hermitian conjugate $A^{H_b}$ of a block matrix $A = [B_{ij}]$, which transposes
the outer block indices $(i, j) \mapsto (j, i)$ and takes the entrywise complex conjugate
$\overline{B_{ji}}$ of each block without transposing the inner block
(`main.tex:88-93`, Eq. `\label{S0}`). -/
def blockConjTranspose {m n p q R : Type*} [Star R] (A : Matrix m n (Matrix p q R)) :
    Matrix n m (Matrix p q R) :=
  Matrix.of fun i j => (A j i).map star

@[simp]
theorem blockConjTranspose_apply {m n p q R : Type*} [Star R]
    (A : Matrix m n (Matrix p q R)) (i : n) (j : m) (a : p) (b : q) :
    blockConjTranspose A i j a b = star (A j i a b) := by
  rfl

@[simp]
theorem blockConjTranspose_blockConjTranspose {m n p q R : Type*} [InvolutiveStar R]
    (A : Matrix m n (Matrix p q R)) :
    blockConjTranspose (blockConjTranspose A) = A := by
  ext i j a b
  simp

/-- Flattens a block matrix `Matrix m n (Matrix p q R)` into a matrix indexed by product types
`Matrix (m × p) (n × q) R`. -/
def flattenBlock {m n p q R : Type*} (A : Matrix m n (Matrix p q R)) :
    Matrix (m × p) (n × q) R :=
  Matrix.of fun ia jb => A ia.1 jb.1 ia.2 jb.2

/-- Unflattens a product-indexed matrix `Matrix (m × p) (n × q) R` into a block matrix
`Matrix m n (Matrix p q R)`. -/
def unflattenBlock {m n p q R : Type*} (A : Matrix (m × p) (n × q) R) :
    Matrix m n (Matrix p q R) :=
  Matrix.of fun i j => Matrix.of fun a b => A (i, a) (j, b)

@[simp]
theorem flattenBlock_apply {m n p q R : Type*} (A : Matrix m n (Matrix p q R))
    (ia : m × p) (jb : n × q) :
    flattenBlock A ia jb = A ia.1 jb.1 ia.2 jb.2 := by
  rfl

@[simp]
theorem unflattenBlock_apply {m n p q R : Type*} (A : Matrix (m × p) (n × q) R)
    (i : m) (j : n) (a : p) (b : q) :
    unflattenBlock A i j a b = A (i, a) (j, b) := by
  rfl

@[simp]
theorem unflattenBlock_flattenBlock {m n p q R : Type*}
    (A : Matrix m n (Matrix p q R)) :
    unflattenBlock (flattenBlock A) = A := by
  rfl

@[simp]
theorem flattenBlock_unflattenBlock {m n p q R : Type*}
    (A : Matrix (m × p) (n × q) R) :
    flattenBlock (unflattenBlock A) = A := by
  rfl

@[simp]
theorem flattenBlock_zero {m n p q R : Type*} [Zero R] :
    flattenBlock (0 : Matrix m n (Matrix p q R)) = 0 := by
  rfl

@[simp]
theorem flattenBlock_add {m n p q R : Type*} [Add R]
    (A B : Matrix m n (Matrix p q R)) :
    flattenBlock (A + B) = flattenBlock A + flattenBlock B := by
  rfl

@[simp]
theorem flattenBlock_sub {m n p q R : Type*} [Sub R]
    (A B : Matrix m n (Matrix p q R)) :
    flattenBlock (A - B) = flattenBlock A - flattenBlock B := by
  rfl

@[simp]
theorem flattenBlock_one {m p R : Type*} [DecidableEq m] [DecidableEq p] [Zero R] [One R] :
    flattenBlock (1 : Matrix m m (Matrix p p R)) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [flattenBlock_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hij : i = j
  · subst hij
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  · simp [hij]

@[simp]
theorem flattenBlock_mul {m l n p R : Type*} [Fintype l] [Fintype p]
    [NonUnitalNonAssocSemiring R]
    (A : Matrix m l (Matrix p p R)) (B : Matrix l n (Matrix p p R)) :
    flattenBlock (A * B) = flattenBlock A * flattenBlock B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [flattenBlock_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply]

/-- Taking the transpose of each block entry of $A^{T_b}$ yields the full matrix transpose
$A^T = [B_{ji}^T]$ (`main.tex:96-99`). -/
theorem transpose_flattenBlock {m n p q R : Type*} (A : Matrix m n (Matrix p q R)) :
    (flattenBlock A)ᵀ = flattenBlock ((blockTranspose A).map Matrix.transpose) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rfl

/-- Taking the transpose of each block entry of $A^{H_b}$ yields the full Hermitian conjugate
$A^H = [B_{ji}^H]$ (`main.tex:96-99`). -/
theorem conjTranspose_flattenBlock {m n p q R : Type*} [Star R]
    (A : Matrix m n (Matrix p q R)) :
    (flattenBlock A)ᴴ = flattenBlock ((blockConjTranspose A).map Matrix.transpose) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rfl

/-- For a block row $X = (a_0, \dots, a_N)$, $(X^{H_b})^{T_b}$ with inner blocks transposed
matches the entrywise Hermitian conjugate $(a_0^H, \dots, a_N^H) = (X^{T_b})^H$
(`main.tex:364-366`). -/
theorem blockTranspose_blockConjTranspose_eq_map_conjTranspose
    {m n p q R : Type*} [Star R] (X : Matrix m n (Matrix p q R)) :
    ((blockTranspose (blockConjTranspose X)).map Matrix.transpose) =
      X.map Matrix.conjTranspose := by
  ext i j a b
  rfl

/-! ## Section 2: Laurent Matrix Polynomials $\mathcal{P}_{\{-n_1,n_2\}}(M)$ -/

/-- The type of $M \times M$ Laurent matrix polynomials over $\mathbb{C}$ (`main.tex:100-103`). -/
abbrev LaurentMatrix (M : ℕ) : Type :=
  Matrix (Fin M) (Fin M) (LaurentPolynomial ℂ)

/-- Extracts the $n$-th matrix Fourier/Laurent coefficient $C_n\{P\} \in \mathbb{C}^{m \times k}$
of a Laurent polynomial matrix $P(z) = \sum_n A_n z^n$ (`main.tex:102, 148`). -/
def laurentCoeff {m k : Type*} (n : ℤ) (P : Matrix m k (LaurentPolynomial ℂ)) :
    Matrix m k ℂ :=
  Matrix.of fun i j => (P i j).coeff n

@[simp]
theorem laurentCoeff_apply {m k : Type*} (n : ℤ) (P : Matrix m k (LaurentPolynomial ℂ))
    (i : m) (j : k) :
    laurentCoeff n P i j = (P i j).coeff n := by
  rfl

theorem laurentMatrix_ext {m k : Type*} {P Q : Matrix m k (LaurentPolynomial ℂ)}
    (h : ∀ n : ℤ, laurentCoeff n P = laurentCoeff n Q) : P = Q := by
  ext i j n
  exact congr_fun (congr_fun (h n) i) j

@[simp]
theorem laurentCoeff_zero {m k : Type*} (n : ℤ) :
    laurentCoeff n (0 : Matrix m k (LaurentPolynomial ℂ)) = 0 := by
  ext i j
  simp [laurentCoeff]

@[simp]
theorem laurentCoeff_add {m k : Type*} (n : ℤ)
    (P Q : Matrix m k (LaurentPolynomial ℂ)) :
    laurentCoeff n (P + Q) = laurentCoeff n P + laurentCoeff n Q := by
  ext i j
  simp [laurentCoeff]

@[simp]
theorem laurentCoeff_sub {m k : Type*} (n : ℤ)
    (P Q : Matrix m k (LaurentPolynomial ℂ)) :
    laurentCoeff n (P - Q) = laurentCoeff n P - laurentCoeff n Q := by
  ext i j
  simp [laurentCoeff]

@[simp]
theorem laurentCoeff_neg {m k : Type*} (n : ℤ)
    (P : Matrix m k (LaurentPolynomial ℂ)) :
    laurentCoeff n (-P) = -laurentCoeff n P := by
  ext i j
  simp [laurentCoeff]

@[simp]
theorem laurentCoeff_sum {ι m k : Type*} (s : Finset ι) (n : ℤ)
    (f : ι → Matrix m k (LaurentPolynomial ℂ)) :
    laurentCoeff n (∑ x ∈ s, f x) = ∑ x ∈ s, laurentCoeff n (f x) := by
  ext i j
  simp [laurentCoeff, Matrix.sum_apply]

/-- Forms the Laurent matrix monomial $A z^n$ from a constant matrix $A \in \mathbb{C}^{m \times k}$
and an integer exponent $n \in \mathbb{Z}$ (`main.tex:102`). -/
noncomputable def laurentMonomial {m k : Type*} (n : ℤ) (A : Matrix m k ℂ) :
    Matrix m k (LaurentPolynomial ℂ) :=
  Matrix.of fun i j => LaurentPolynomial.C (A i j) * LaurentPolynomial.T n

@[simp]
theorem laurentMonomial_apply {m k : Type*} (n : ℤ) (A : Matrix m k ℂ) (i : m) (j : k) :
    laurentMonomial n A i j = LaurentPolynomial.C (A i j) * LaurentPolynomial.T n := by
  rfl

@[simp]
theorem laurentCoeff_laurentMonomial {m k : Type*} (l n : ℤ) (A : Matrix m k ℂ) :
    laurentCoeff l (laurentMonomial n A) = if n = l then A else 0 := by
  ext i j
  rw [laurentCoeff_apply, laurentMonomial_apply, ← LaurentPolynomial.single_eq_C_mul_T]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> rfl

@[simp]
theorem laurentMonomial_zero_matrix {m k : Type*} (n : ℤ) :
    laurentMonomial n (0 : Matrix m k ℂ) = 0 := by
  ext i j
  simp

@[simp]
theorem laurentMonomial_add {m k : Type*} (n : ℤ) (A B : Matrix m k ℂ) :
    laurentMonomial n (A + B) = laurentMonomial n A + laurentMonomial n B := by
  ext i j
  simp [add_mul]

@[simp]
theorem laurentMonomial_mul {m l k : Type*} [Fintype l] (n₁ n₂ : ℤ)
    (A : Matrix m l ℂ) (B : Matrix l k ℂ) :
    laurentMonomial n₁ A * laurentMonomial n₂ B = laurentMonomial (n₁ + n₂) (A * B) := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.mul_apply, laurentMonomial_apply]
  rw [map_sum (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ), Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, LaurentPolynomial.T_add]
  ring

private theorem coeff_C_mul_T_mul (c : ℂ) (a : ℤ) (q : LaurentPolynomial ℂ) (n : ℤ) :
    (LaurentPolynomial.C c * LaurentPolynomial.T a * q).coeff n = c * q.coeff (n - a) := by
  induction q using LaurentPolynomial.induction_on' with
  | add p q ihp ihq =>
    simp [mul_add, ihp, ihq]
  | C_mul_T b d =>
    have hmul :
        LaurentPolynomial.C c * LaurentPolynomial.T a *
            (LaurentPolynomial.C d * LaurentPolynomial.T b) =
          LaurentPolynomial.C (c * d) * LaurentPolynomial.T (a + b) := by
      rw [map_mul, LaurentPolynomial.T_add]
      ring
    rw [hmul, ← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : a + b = n
    · have hb : b = n - a := by omega
      simp [hb]
    · have hb : b ≠ n - a := by omega
      simp [h, hb]

private theorem coeff_mul_C_mul_T (p : LaurentPolynomial ℂ) (c : ℂ) (b : ℤ) (n : ℤ) :
    (p * (LaurentPolynomial.C c * LaurentPolynomial.T b)).coeff n = p.coeff (n - b) * c := by
  rw [mul_comm, coeff_C_mul_T_mul, mul_comm]

@[simp]
theorem laurentCoeff_laurentMonomial_mul {m l k : Type*} [Fintype l]
    (n a : ℤ) (A : Matrix m l ℂ) (Q : Matrix l k (LaurentPolynomial ℂ)) :
    laurentCoeff n (laurentMonomial a A * Q) = A * laurentCoeff (n - a) Q := by
  ext i j
  simp [laurentCoeff, Matrix.mul_apply, coeff_C_mul_T_mul]

@[simp]
theorem laurentCoeff_mul_laurentMonomial {m l k : Type*} [Fintype l]
    (n b : ℤ) (P : Matrix m l (LaurentPolynomial ℂ)) (B : Matrix l k ℂ) :
    laurentCoeff n (P * laurentMonomial b B) = laurentCoeff (n - b) P * B := by
  ext i j
  simp [laurentCoeff, Matrix.mul_apply, coeff_mul_C_mul_T]

/-- Embeds a constant matrix $A \in \mathbb{C}^{m \times k}$ as the degree-0 Laurent matrix
polynomial $A z^0$ (`main.tex:122`). -/
noncomputable def laurentConst {m k : Type*} (A : Matrix m k ℂ) :
    Matrix m k (LaurentPolynomial ℂ) :=
  laurentMonomial 0 A

@[simp]
theorem laurentConst_apply {m k : Type*} (A : Matrix m k ℂ) (i : m) (j : k) :
    laurentConst A i j = LaurentPolynomial.C (A i j) := by
  simp [laurentConst]

@[simp]
theorem laurentCoeff_laurentConst {m k : Type*} (n : ℤ) (A : Matrix m k ℂ) :
    laurentCoeff n (laurentConst A) = if n = 0 then A else 0 := by
  rw [laurentConst, laurentCoeff_laurentMonomial]
  by_cases hn : n = 0
  · subst hn; simp
  · have h0n : 0 ≠ n := fun h => hn h.symm
    simp [hn, h0n]

@[simp]
theorem laurentConst_zero {m k : Type*} :
    laurentConst (0 : Matrix m k ℂ) = 0 :=
  laurentMonomial_zero_matrix 0

@[simp]
theorem laurentConst_one {m : Type*} [DecidableEq m] :
    laurentConst (1 : Matrix m m ℂ) = 1 := by
  ext i j
  simp only [laurentConst_apply, Matrix.one_apply]
  split_ifs <;> simp

@[simp]
theorem laurentConst_add {m k : Type*} (A B : Matrix m k ℂ) :
    laurentConst (A + B) = laurentConst A + laurentConst B :=
  laurentMonomial_add 0 A B

@[simp]
theorem laurentConst_mul {m l k : Type*} [Fintype l]
    (A : Matrix m l ℂ) (B : Matrix l k ℂ) :
    laurentConst (A * B) = laurentConst A * laurentConst B := by
  rw [laurentConst, laurentConst, laurentConst, laurentMonomial_mul, zero_add]

@[simp]
theorem laurentCoeff_laurentConst_mul {m l k : Type*} [Fintype l]
    (n : ℤ) (A : Matrix m l ℂ) (Q : Matrix l k (LaurentPolynomial ℂ)) :
    laurentCoeff n (laurentConst A * Q) = A * laurentCoeff n Q := by
  simp [laurentConst]

@[simp]
theorem laurentCoeff_mul_laurentConst {m l k : Type*} [Fintype l]
    (n : ℤ) (P : Matrix m l (LaurentPolynomial ℂ)) (B : Matrix l k ℂ) :
    laurentCoeff n (P * laurentConst B) = laurentCoeff n P * B := by
  simp [laurentConst]

@[simp]
theorem laurentCoeff_one {m : Type*} [DecidableEq m] (n : ℤ) :
    laurentCoeff n (1 : Matrix m m (LaurentPolynomial ℂ)) = if n = 0 then 1 else 0 := by
  rw [← laurentConst_one, laurentCoeff_laurentConst]

/-! ## Section 2: Spaces $\mathcal{P}_{\{-n_1,n_2\}}(M)$, $\mathcal{P}^+_N(M)$,
$\mathcal{P}^-_N(M)$, $\mathcal{P}^+(M)$, and $\mathcal{P}^-(M)$ -/

/-- The set $\mathcal{P}_{\{-n_1,n_2\}}(M)$ of $M \times M$ Laurent matrix polynomials
$\sum_{n=-n_1}^{n_2} A_n z^n$ whose coefficients vanish outside $[-n_1, n_2]$
(`main.tex:100-103`). -/
def laurentPolySet (M : ℕ) (n₁ n₂ : ℕ) : Set (LaurentMatrix M) :=
  {P | ∀ n : ℤ, (n < -(n₁ : ℤ) ∨ (n₂ : ℤ) < n) → laurentCoeff n P = 0}

/-- The set $\mathcal{P}^+_N(M) := \mathcal{P}_{\{0,N\}}(M)$ of $M \times M$ causal matrix
polynomials of degree at most $N$ (`main.tex:104`). -/
def laurentPlusN (M N : ℕ) : Set (LaurentMatrix M) :=
  laurentPolySet M 0 N

/-- The set $\mathcal{P}^-_N(M) := \mathcal{P}_{\{-N,0\}}(M)$ of $M \times M$ anti-causal matrix
polynomials of degree at most $N$ in $z^{-1}$ (`main.tex:105`). -/
def laurentMinusN (M N : ℕ) : Set (LaurentMatrix M) :=
  laurentPolySet M N 0

/-- The set $\mathcal{P}^+(M) := \bigcup_{N=0}^\infty \mathcal{P}^+_N(M)$ of $M \times M$ matrix
polynomials in $z$ (`main.tex:105-106`). -/
def laurentPlus (M : ℕ) : Set (LaurentMatrix M) :=
  {P | ∀ n : ℤ, n < 0 → laurentCoeff n P = 0}

/-- The set $\mathcal{P}^-(M) := \bigcup_{N=0}^\infty \mathcal{P}^-_N(M)$ of $M \times M$ matrix
polynomials in $z^{-1}$ (`main.tex:106-107`). -/
def laurentMinus (M : ℕ) : Set (LaurentMatrix M) :=
  {P | ∀ n : ℤ, 0 < n → laurentCoeff n P = 0}

@[simp]
theorem mem_laurentPolySet_iff {M n₁ n₂ : ℕ} {P : LaurentMatrix M} :
    P ∈ laurentPolySet M n₁ n₂ ↔
      ∀ n : ℤ, (n < -(n₁ : ℤ) ∨ (n₂ : ℤ) < n) → laurentCoeff n P = 0 := by
  rfl

@[simp]
theorem mem_laurentPlusN_iff {M N : ℕ} {P : LaurentMatrix M} :
    P ∈ laurentPlusN M N ↔ ∀ n : ℤ, (n < 0 ∨ (N : ℤ) < n) → laurentCoeff n P = 0 := by
  simp [laurentPlusN]

@[simp]
theorem mem_laurentMinusN_iff {M N : ℕ} {P : LaurentMatrix M} :
    P ∈ laurentMinusN M N ↔ ∀ n : ℤ, (n < -(N : ℤ) ∨ 0 < n) → laurentCoeff n P = 0 := by
  simp [laurentMinusN]

@[simp]
theorem mem_laurentPlus_iff {M : ℕ} {P : LaurentMatrix M} :
    P ∈ laurentPlus M ↔ ∀ n : ℤ, n < 0 → laurentCoeff n P = 0 := by
  rfl

@[simp]
theorem mem_laurentMinus_iff {M : ℕ} {P : LaurentMatrix M} :
    P ∈ laurentMinus M ↔ ∀ n : ℤ, 0 < n → laurentCoeff n P = 0 := by
  rfl

theorem laurentPlusN_subset_laurentPlus (M N : ℕ) :
    laurentPlusN M N ⊆ laurentPlus M := by
  intro P hP n hn
  exact hP n (Or.inl hn)

theorem laurentMinusN_subset_laurentMinus (M N : ℕ) :
    laurentMinusN M N ⊆ laurentMinus M := by
  intro P hP n hn
  exact hP n (Or.inr hn)

/-- Any element $P \in \mathcal{P}_{\{-n_1,n_2\}}(M)$ equals the finite Laurent sum
$\sum_{n=-n_1}^{n_2} C_n\{P\} z^n$ (`main.tex:102`). -/
theorem eq_sum_Icc_of_mem_laurentPolySet {M n₁ n₂ : ℕ} {P : LaurentMatrix M}
    (hP : P ∈ laurentPolySet M n₁ n₂) :
    P = ∑ n ∈ Finset.Icc (-(n₁ : ℤ)) (n₂ : ℤ), laurentMonomial n (laurentCoeff n P) := by
  apply laurentMatrix_ext
  intro n
  rw [laurentCoeff_sum]
  by_cases hn : n ∈ Finset.Icc (-(n₁ : ℤ)) (n₂ : ℤ)
  · rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hbn
      simp [hbn]
    · intro hnot
      exact False.elim (hnot hn)
  · rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
    rw [hP n hn, Finset.sum_eq_zero]
    intro b hb
    rw [laurentCoeff_laurentMonomial]
    split_ifs with hbn
    · subst hbn
      rcases hn with hlt | hgt
      · exact False.elim (not_le_of_gt hlt (Finset.mem_Icc.mp hb).1)
      · exact False.elim (not_le_of_gt hgt (Finset.mem_Icc.mp hb).2)
    · rfl

/-- Characterization of $\mathcal{P}_{\{-n_1,n_2\}}(M)$ matching Section 2 (`main.tex:102`). -/
theorem mem_laurentPolySet_iff_exists_sum {M n₁ n₂ : ℕ} {P : LaurentMatrix M} :
    P ∈ laurentPolySet M n₁ n₂ ↔
      ∃ A : ℤ → Matrix (Fin M) (Fin M) ℂ,
        P = ∑ n ∈ Finset.Icc (-(n₁ : ℤ)) (n₂ : ℤ), laurentMonomial n (A n) := by
  constructor
  · intro hP
    exact ⟨fun n => laurentCoeff n P, eq_sum_Icc_of_mem_laurentPolySet hP⟩
  · rintro ⟨A, rfl⟩ n hn
    rw [laurentCoeff_sum, Finset.sum_eq_zero]
    intro b hb
    rw [laurentCoeff_laurentMonomial]
    split_ifs with hbn
    · subst hbn
      rcases hn with hlt | hgt
      · exact False.elim (not_le_of_gt hlt (Finset.mem_Icc.mp hb).1)
      · exact False.elim (not_le_of_gt hgt (Finset.mem_Icc.mp hb).2)
    · rfl

/-- Convolution formula for `laurentCoeff n (P * Q)` when $P \in \mathcal{P}_{\{-n_1,n_2\}}(M)$. -/
theorem laurentCoeff_mul_of_mem_laurentPolySet_left {M n₁ n₂ : ℕ}
    {P : LaurentMatrix M} (hP : P ∈ laurentPolySet M n₁ n₂)
    (Q : LaurentMatrix M) (n : ℤ) :
    laurentCoeff n (P * Q) =
      ∑ a ∈ Finset.Icc (-(n₁ : ℤ)) (n₂ : ℤ),
        laurentCoeff a P * laurentCoeff (n - a) Q := by
  conv_lhs => rw [eq_sum_Icc_of_mem_laurentPolySet hP]
  rw [Finset.sum_mul, laurentCoeff_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [laurentCoeff_laurentMonomial_mul]

/-- Convolution formula for `laurentCoeff n (P * Q)` when $Q \in \mathcal{P}_{\{-m_1,m_2\}}(M)$. -/
theorem laurentCoeff_mul_of_mem_laurentPolySet_right {M m₁ m₂ : ℕ}
    (P : LaurentMatrix M) {Q : LaurentMatrix M} (hQ : Q ∈ laurentPolySet M m₁ m₂)
    (n : ℤ) :
    laurentCoeff n (P * Q) =
      ∑ b ∈ Finset.Icc (-(m₁ : ℤ)) (m₂ : ℤ),
        laurentCoeff (n - b) P * laurentCoeff b Q := by
  conv_lhs => rw [eq_sum_Icc_of_mem_laurentPolySet hQ]
  rw [Finset.mul_sum, laurentCoeff_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [laurentCoeff_mul_laurentMonomial]

theorem zero_mem_laurentPolySet (M n₁ n₂ : ℕ) :
    (0 : LaurentMatrix M) ∈ laurentPolySet M n₁ n₂ := by
  intro n _
  simp

theorem one_mem_laurentPolySet (M n₁ n₂ : ℕ) :
    (1 : LaurentMatrix M) ∈ laurentPolySet M n₁ n₂ := by
  intro n hn
  rw [laurentCoeff_one]
  have hne : n ≠ 0 := by
    rcases hn with hlt | hgt <;> omega
  simp [hne]

theorem laurentConst_mem_laurentPolySet (M n₁ n₂ : ℕ) (A : Matrix (Fin M) (Fin M) ℂ) :
    laurentConst A ∈ laurentPolySet M n₁ n₂ := by
  intro n hn
  rw [laurentCoeff_laurentConst]
  have hne : n ≠ 0 := by
    rcases hn with hlt | hgt <;> omega
  simp [hne]

theorem add_mem_laurentPolySet {M n₁ n₂ : ℕ} {P Q : LaurentMatrix M}
    (hP : P ∈ laurentPolySet M n₁ n₂) (hQ : Q ∈ laurentPolySet M n₁ n₂) :
    P + Q ∈ laurentPolySet M n₁ n₂ := by
  intro n hn
  simp [hP n hn, hQ n hn]

theorem sub_mem_laurentPolySet {M n₁ n₂ : ℕ} {P Q : LaurentMatrix M}
    (hP : P ∈ laurentPolySet M n₁ n₂) (hQ : Q ∈ laurentPolySet M n₁ n₂) :
    P - Q ∈ laurentPolySet M n₁ n₂ := by
  intro n hn
  simp [hP n hn, hQ n hn]

theorem sum_mem_laurentPolySet {ι : Type*} {M n₁ n₂ : ℕ} (s : Finset ι)
    {f : ι → LaurentMatrix M} (hf : ∀ i ∈ s, f i ∈ laurentPolySet M n₁ n₂) :
    (∑ i ∈ s, f i) ∈ laurentPolySet M n₁ n₂ := by
  intro n hn
  rw [laurentCoeff_sum, Finset.sum_eq_zero]
  intro i hi
  exact hf i hi n hn

theorem mul_mem_laurentPolySet {M n₁ n₂ m₁ m₂ : ℕ} {P Q : LaurentMatrix M}
    (hP : P ∈ laurentPolySet M n₁ n₂) (hQ : Q ∈ laurentPolySet M m₁ m₂) :
    P * Q ∈ laurentPolySet M (n₁ + m₁) (n₂ + m₂) := by
  intro n hn
  rw [laurentCoeff_mul_of_mem_laurentPolySet_left hP Q n, Finset.sum_eq_zero]
  intro a ha
  rw [Finset.mem_Icc] at ha
  have hQa : laurentCoeff (n - a) Q = 0 := by
    apply hQ (n - a)
    rcases hn with hlt | hgt
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  simp [hQa]

theorem zero_mem_laurentPlus (M : ℕ) : (0 : LaurentMatrix M) ∈ laurentPlus M := by
  intro n _; simp

theorem one_mem_laurentPlus (M : ℕ) : (1 : LaurentMatrix M) ∈ laurentPlus M := by
  intro n hn
  have hne : n ≠ 0 := ne_of_lt hn
  simp [hne]

theorem laurentConst_mem_laurentPlus (M : ℕ) (A : Matrix (Fin M) (Fin M) ℂ) :
    laurentConst A ∈ laurentPlus M := by
  intro n hn
  have hne : n ≠ 0 := ne_of_lt hn
  simp [hne]

theorem add_mem_laurentPlus {M : ℕ} {P Q : LaurentMatrix M}
    (hP : P ∈ laurentPlus M) (hQ : Q ∈ laurentPlus M) :
    P + Q ∈ laurentPlus M := by
  intro n hn
  simp [hP n hn, hQ n hn]

theorem sub_mem_laurentPlus {M : ℕ} {P Q : LaurentMatrix M}
    (hP : P ∈ laurentPlus M) (hQ : Q ∈ laurentPlus M) :
    P - Q ∈ laurentPlus M := by
  intro n hn
  simp [hP n hn, hQ n hn]

theorem sum_mem_laurentPlus {ι : Type*} {M : ℕ} (s : Finset ι)
    {f : ι → LaurentMatrix M} (hf : ∀ i ∈ s, f i ∈ laurentPlus M) :
    (∑ i ∈ s, f i) ∈ laurentPlus M := by
  intro n hn
  rw [laurentCoeff_sum, Finset.sum_eq_zero]
  intro i hi
  exact hf i hi n hn

theorem coeff_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → LaurentPolynomial ℂ) (n : ℤ) :
    (∑ x ∈ s, f x).coeff n = ∑ x ∈ s, (f x).coeff n := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha _ => simp

theorem scalar_coeff_mul_eq_zero_of_neg {p q : LaurentPolynomial ℂ}
    (hp : ∀ a : ℤ, a < 0 → p.coeff a = 0)
    (hq : ∀ b : ℤ, b < 0 → q.coeff b = 0)
    {n : ℤ} (hn : n < 0) :
    (p * q).coeff n = 0 := by
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  refine Finset.sum_eq_zero fun m₁ _ => ?_
  rw [Finsupp.sum]
  refine Finset.sum_eq_zero fun m₂ _ => ?_
  split_ifs with hsum
  · by_cases hm₁_neg : m₁ < 0
    · rw [hp m₁ hm₁_neg, zero_mul]
    · have hm₂_neg : m₂ < 0 := by omega
      rw [hq m₂ hm₂_neg, mul_zero]
  · rfl

theorem scalar_coeff_zero_mul_of_nonneg {p q : LaurentPolynomial ℂ}
    (hp : ∀ a : ℤ, a < 0 → p.coeff a = 0)
    (hq : ∀ b : ℤ, b < 0 → q.coeff b = 0) :
    (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  rw [Finset.sum_eq_single 0]
  · rw [Finsupp.sum, Finset.sum_eq_single 0]
    · simp
    · intro m₂ _ hm₂0
      simp [hm₂0]
    · intro h0
      simp [Finsupp.notMem_support_iff.mp h0]
  · intro m₁ _ hm₁0
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun m₂ _ => ?_
    split_ifs with hsum
    · by_cases hm₁_neg : m₁ < 0
      · rw [hp m₁ hm₁_neg, zero_mul]
      · have hm₂_neg : m₂ < 0 := by omega
        rw [hq m₂ hm₂_neg, mul_zero]
    · rfl
  · intro h0
    simp [Finsupp.notMem_support_iff.mp h0, Finsupp.sum]

theorem mul_mem_laurentPlus {M : ℕ} {P Q : LaurentMatrix M}
    (hP : P ∈ laurentPlus M) (hQ : Q ∈ laurentPlus M) :
    P * Q ∈ laurentPlus M := by
  intro n hn
  ext i j
  simp only [laurentCoeff_apply, Matrix.mul_apply, Matrix.zero_apply, coeff_finset_sum]
  refine Finset.sum_eq_zero fun r _ => ?_
  refine scalar_coeff_mul_eq_zero_of_neg (fun a ha => ?_) (fun b hb => ?_) hn
  · exact congr_fun (congr_fun (hP a ha) i) r
  · exact congr_fun (congr_fun (hQ b hb) r) j

theorem laurentCoeff_zero_mul_of_mem_laurentPlus {M : ℕ} {P Q : LaurentMatrix M}
    (hP : P ∈ laurentPlus M) (hQ : Q ∈ laurentPlus M) :
    laurentCoeff 0 (P * Q) = laurentCoeff 0 P * laurentCoeff 0 Q := by
  ext i j
  simp only [laurentCoeff_apply, Matrix.mul_apply, coeff_finset_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  refine scalar_coeff_zero_mul_of_nonneg (fun a ha => ?_) (fun b hb => ?_)
  · exact congr_fun (congr_fun (hP a ha) i) r
  · exact congr_fun (congr_fun (hQ b hb) r) j

theorem mem_laurentPlusN_of_mem_laurentPolySet_of_mem_laurentPlus {M n₁ N : ℕ}
    {P : LaurentMatrix M} (hpoly : P ∈ laurentPolySet M n₁ N) (hplus : P ∈ laurentPlus M) :
    P ∈ laurentPlusN M N := by
  rw [mem_laurentPlusN_iff]
  intro n hn
  rcases hn with hneg | hgt
  · exact hplus n hneg
  · exact hpoly n (Or.inr hgt)

/-- Equivalence $\mathcal{P}^+(M) = \bigcup_{N=0}^\infty \mathcal{P}^+_N(M)$
(`main.tex:105-106`). -/
theorem laurentPlus_eq_iUnion (M : ℕ) :
    laurentPlus M = ⋃ N : ℕ, laurentPlusN M N := by
  ext P
  simp only [Set.mem_iUnion, mem_laurentPlus_iff, mem_laurentPlusN_iff]
  constructor
  · intro hP
    let supp := (Finset.univ : Finset (Fin M × Fin M)).biUnion
      fun ij => (P ij.1 ij.2).coeff.support
    let N : ℕ := supp.fold max 0 Int.toNat
    refine ⟨N, fun n hn => ?_⟩
    rcases hn with hneg | hgt
    · exact hP n hneg
    · ext i j
      simp only [laurentCoeff_apply, Matrix.zero_apply]
      by_contra hne
      have hmem : n ∈ supp := Finset.mem_biUnion.mpr
        ⟨(i, j), Finset.mem_univ _, Finsupp.mem_support_iff.mpr hne⟩
      have hle : n.toNat ≤ N := by
        dsimp [N]
        have hfold : ∀ (s : Finset ℤ), n ∈ s → n.toNat ≤ s.fold max 0 Int.toNat := by
          intro s
          induction s using Finset.cons_induction with
          | empty => intro h; exact False.elim (Finset.notMem_empty _ h)
          | cons a s ha ih =>
            intro h
            rw [Finset.fold_cons ha]
            rcases Finset.mem_cons.mp h with rfl | hmem'
            · exact le_max_left _ _
            · exact le_trans (ih hmem') (le_max_right _ _)
        exact hfold supp hmem
      omega
  · rintro ⟨N, hN⟩ n hn
    exact hN n (Or.inl hn)

/-- Equivalence $\mathcal{P}^-(M) = \bigcup_{N=0}^\infty \mathcal{P}^-_N(M)$
(`main.tex:106-107`). -/
theorem laurentMinus_eq_iUnion (M : ℕ) :
    laurentMinus M = ⋃ N : ℕ, laurentMinusN M N := by
  ext P
  simp only [Set.mem_iUnion, mem_laurentMinus_iff, mem_laurentMinusN_iff]
  constructor
  · intro hP
    let supp := (Finset.univ : Finset (Fin M × Fin M)).biUnion
      fun ij => (P ij.1 ij.2).coeff.support
    let N : ℕ := supp.fold max 0 fun k => (-k).toNat
    refine ⟨N, fun n hn => ?_⟩
    rcases hn with hlt | hpos
    · ext i j
      simp only [laurentCoeff_apply, Matrix.zero_apply]
      by_contra hne
      have hmem : n ∈ supp := Finset.mem_biUnion.mpr
        ⟨(i, j), Finset.mem_univ _, Finsupp.mem_support_iff.mpr hne⟩
      have hle : (-n).toNat ≤ N := by
        dsimp [N]
        have hfold :
            ∀ (s : Finset ℤ), n ∈ s → (-n).toNat ≤ s.fold max 0 (fun k => (-k).toNat) := by
          intro s
          induction s using Finset.cons_induction with
          | empty => intro h; exact False.elim (Finset.notMem_empty _ h)
          | cons a s ha ih =>
            intro h
            rw [Finset.fold_cons ha]
            rcases Finset.mem_cons.mp h with rfl | hmem'
            · exact le_max_left _ _
            · exact le_trans (ih hmem') (le_max_right _ _)
        exact hfold supp hmem
      omega
    · exact hP n hpos
  · rintro ⟨N, hN⟩ n hn
    exact hN n (Or.inr hn)

end Papers.arxiv_2503_02553

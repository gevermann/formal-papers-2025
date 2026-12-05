module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naoki Takeshita, Masaaki Imaizumi,
   "Approximation of Permutation Invariant Polynomials by Transformers: Efficient Construction
   in Column-Size", arXiv:2502.11467 (v1), https://arxiv.org/abs/2502.11467. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Data.Finset.Pi
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Tactic

/-!
# Notation and Combinatorial Bounds

This module formalizes the foundational notation and combinatorial lemmas from `arXiv:2502.11467v1`
(*Approximation of Permutation Invariant Polynomials by Transformers: Efficient Construction in
Column-Size* by Naoki Takeshita and Masaaki Imaizumi), in Lean with standard axioms.

## Main declarations

- Section 1.3 notation:
  - `zeroMatrix`, `onesMatrix`, `matrixCol`, `InUnitCube`, `VecInUnitCube`, `VecNonneg`
  - `vecMonomial`, `vecL1Norm`, `multiIndexDeg`, `vecLexLt`
  - `permuteCols`, `padMatrix`, `padVec`
- Appendix A combinatorial lemmas and degree-bounded multi-index estimates:
  - `sum_choose_eq_two_pow`, `choose_le_two_pow` (Lemma 1, `\label{lm1}`)
  - `weakCompositions`, `weakCompositionsLe`, `card_weakCompositions_eq_choose`,
    `card_weakCompositionsLe_eq_choose` (Lemma 2, `\label{lm2}`, and post-proof remark)
  - `choose_add_le_add_one_pow`, `choose_add_sub_one_le_pow`, `add_add_one_le_mul`,
    `add_add_one_lt_mul`, `prod_add_one_le_two_pow`, `descFactorial_add_sub_one_le`,
    `descFactorial_add_sub_one_le_two_pow`

## Source correspondence

- Section 1.3 (`\label{sec1.3}`), lines 111–129 of `main.tex`.
- Appendix A Lemma 1 (`\label{lm1}`, lines 867–876) and Lemma 2 (`\label{lm2}`, lines 878–895)
  of `main.tex`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_11467

open scoped BigOperators

/-! ## Section 1.3: Matrix and Vector Notation -/

/-- The $d \times n$ zero matrix $\boldsymbol{O}_{d \times n} \in \mathbb{R}^{d \times n}$. -/
def zeroMatrix (d n : ℕ) : Matrix (Fin d) (Fin n) ℝ := 0

/-- The $d \times n$ all-ones matrix $\boldsymbol{1}_{d \times n} \in \mathbb{R}^{d \times n}$. -/
def onesMatrix (d n : ℕ) : Matrix (Fin d) (Fin n) ℝ := Matrix.of (fun _ _ ↦ 1)

/-- The $j$-th column $[\boldsymbol{A}]_j \in \mathbb{R}^d$ of a matrix
$\boldsymbol{A} \in \mathbb{R}^{d \times n}$. -/
def matrixCol {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) (j : Fin n) : Fin d → ℝ :=
  fun i ↦ A i j

/-- Predicate stating that a matrix $\boldsymbol{X} \in \mathbb{R}^{d \times n}$ lies in the unit
hypercube $[0, 1]^{d \times n}$. -/
def InUnitCube {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) : Prop :=
  ∀ i j, 0 ≤ X i j ∧ X i j ≤ 1

/-- Predicate stating that a vector $\boldsymbol{x} \in \mathbb{R}^d$ lies in the unit cube
$[0, 1]^d$. -/
def VecInUnitCube {d : ℕ} (x : Fin d → ℝ) : Prop :=
  ∀ i, 0 ≤ x i ∧ x i ≤ 1

/-- Predicate stating that all coordinates of a vector $\boldsymbol{x} \in \mathbb{R}^d$ are
non-negative. -/
def VecNonneg {d : ℕ} (x : Fin d → ℝ) : Prop :=
  ∀ i, 0 ≤ x i

/-- The vector monomial $\boldsymbol{x}^{\boldsymbol{\alpha}} = \prod_{i=1}^d x_i^{\alpha_i}$ for
$\boldsymbol{x} \in \mathbb{R}^d$ and $\boldsymbol{\alpha} \in \mathbb{N}^d$. -/
def vecMonomial {d : ℕ} (x : Fin d → ℝ) (α : Fin d → ℕ) : ℝ :=
  ∏ i : Fin d, (x i) ^ (α i)

/-- The $\ell_1$-norm $|\boldsymbol{x}| = \sum_{i=1}^d |x_i|$ of a vector
$\boldsymbol{x} \in \mathbb{R}^d$. -/
def vecL1Norm {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, |x i|

/-- The total degree $|\boldsymbol{\alpha}| = \sum_{i=1}^d \alpha_i$ of a multi-index
$\boldsymbol{\alpha} \in \mathbb{N}^d$. -/
def multiIndexDeg {d : ℕ} (α : Fin d → ℕ) : ℕ :=
  ∑ i : Fin d, α i

/-- Lexicographical strict order $\boldsymbol{x} < \boldsymbol{y}$ on $n$-tuples. -/
def vecLexLt {n : ℕ} {α : Type*} [LT α] (x y : Fin n → α) : Prop :=
  Pi.Lex (· < ·) (· < ·) x y

/-- Column permutation of a matrix $\boldsymbol{X} \in \mathbb{R}^{d \times n}$ by
$\sigma \in S_n$, sending column $j$ to column $\sigma(j)$. -/
def permuteCols {d n : ℕ} (σ : Equiv.Perm (Fin n))
    (X : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin d) (Fin n) ℝ :=
  fun i j ↦ X i (σ j)

/-- Zero-padding of a matrix $\boldsymbol{X} \in \mathbb{R}^{d \times n}$ to a
$D \times (n + 1)$ matrix by embedding $\boldsymbol{X}$ in the top-left $d \times n$ block and
filling the remaining rows and the $(n + 1)$-st column with zeros. -/
def padMatrix {d n : ℕ} (D : ℕ) (X : Matrix (Fin d) (Fin n) ℝ) :
    Matrix (Fin D) (Fin (n + 1)) ℝ :=
  fun i j ↦
    if h₁ : i.1 < d then
      if h₂ : j.1 < n then X ⟨i.1, h₁⟩ ⟨j.1, h₂⟩ else 0
    else 0

/-- Zero-padding of a vector $\boldsymbol{x} \in \mathbb{R}^d$ to $\mathbb{R}^D$ by placing
$\boldsymbol{x}$ in the first $d$ coordinates and zeros below. -/
def padVec {d : ℕ} (D : ℕ) (x : Fin d → ℝ) : Fin D → ℝ :=
  fun i ↦ if h : i.1 < d then x ⟨i.1, h⟩ else 0

@[simp]
theorem zeroMatrix_apply (d n : ℕ) (i : Fin d) (j : Fin n) : zeroMatrix d n i j = 0 := by rfl

@[simp]
theorem onesMatrix_apply (d n : ℕ) (i : Fin d) (j : Fin n) : onesMatrix d n i j = 1 := by rfl

@[simp]
theorem matrixCol_apply {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) (j : Fin n) (i : Fin d) :
    matrixCol A j i = A i j := by rfl

theorem inUnitCube_def {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    InUnitCube X ↔ ∀ i j, 0 ≤ X i j ∧ X i j ≤ 1 := by rfl

theorem vecInUnitCube_def {d : ℕ} (x : Fin d → ℝ) :
    VecInUnitCube x ↔ ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by rfl

theorem vecNonneg_def {d : ℕ} (x : Fin d → ℝ) : VecNonneg x ↔ ∀ i, 0 ≤ x i := by rfl

theorem vecMonomial_def {d : ℕ} (x : Fin d → ℝ) (α : Fin d → ℕ) :
    vecMonomial x α = ∏ i : Fin d, (x i) ^ (α i) := by rfl

theorem vecL1Norm_def {d : ℕ} (x : Fin d → ℝ) : vecL1Norm x = ∑ i : Fin d, |x i| := by rfl

theorem multiIndexDeg_def {d : ℕ} (α : Fin d → ℕ) :
    multiIndexDeg α = ∑ i : Fin d, α i := by rfl

theorem vecLexLt_def {n : ℕ} {α : Type*} [LT α] (x y : Fin n → α) :
    vecLexLt x y ↔ Pi.Lex (· < ·) (· < ·) x y := by rfl

@[simp]
theorem onesMatrix_inUnitCube (d n : ℕ) : InUnitCube (onesMatrix d n) :=
  fun _ _ ↦ ⟨zero_le_one, le_rfl⟩

@[simp]
theorem zeroMatrix_inUnitCube (d n : ℕ) : InUnitCube (zeroMatrix d n) :=
  fun _ _ ↦ ⟨le_rfl, zero_le_one⟩

@[simp]
theorem matrixCol_inUnitCube {d n : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    (hX : InUnitCube X) (j : Fin n) : VecInUnitCube (matrixCol X j) :=
  fun i ↦ hX i j

theorem VecInUnitCube.vecNonneg {d : ℕ} {x : Fin d → ℝ} (hx : VecInUnitCube x) : VecNonneg x :=
  fun i ↦ (hx i).1

@[simp]
theorem vecMonomial_zero {d : ℕ} (x : Fin d → ℝ) : vecMonomial x 0 = 1 := by
  simp [vecMonomial]

@[simp]
theorem vecMonomial_const_one {d : ℕ} (α : Fin d → ℕ) :
    vecMonomial (fun _ : Fin d ↦ (1 : ℝ)) α = 1 := by
  simp [vecMonomial]

@[simp]
theorem vecMonomial_ones {d n : ℕ} (j : Fin n) (α : Fin d → ℕ) :
    vecMonomial (matrixCol (onesMatrix d n) j) α = 1 := by
  simp [vecMonomial]

theorem vecMonomial_nonneg_of_vecNonneg {d : ℕ} {x : Fin d → ℝ}
    (hx : VecNonneg x) (α : Fin d → ℕ) : 0 ≤ vecMonomial x α :=
  Finset.prod_nonneg (fun i _ ↦ pow_nonneg (hx i) (α i))

theorem vecMonomial_nonneg {d : ℕ} {x : Fin d → ℝ}
    (hx : VecInUnitCube x) (α : Fin d → ℕ) : 0 ≤ vecMonomial x α :=
  vecMonomial_nonneg_of_vecNonneg hx.vecNonneg α

theorem vecMonomial_le_one {d : ℕ} {x : Fin d → ℝ}
    (hx : VecInUnitCube x) (α : Fin d → ℕ) : vecMonomial x α ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ ↦ pow_nonneg (hx i).1 (α i))
    (fun i _ ↦ pow_le_one₀ (hx i).1 (hx i).2)

@[simp]
theorem vecMonomial_add {d : ℕ} (x : Fin d → ℝ) (α β : Fin d → ℕ) :
    vecMonomial x (α + β) = vecMonomial x α * vecMonomial x β := by
  simp [vecMonomial, pow_add, Finset.prod_mul_distrib]

@[simp]
theorem multiIndexDeg_zero {d : ℕ} : multiIndexDeg (0 : Fin d → ℕ) = 0 := by
  simp [multiIndexDeg]

@[simp]
theorem multiIndexDeg_add {d : ℕ} (α β : Fin d → ℕ) :
    multiIndexDeg (α + β) = multiIndexDeg α + multiIndexDeg β := by
  simp [multiIndexDeg, Finset.sum_add_distrib]

@[simp]
theorem multiIndexDeg_eq_zero_iff {d : ℕ} {α : Fin d → ℕ} :
    multiIndexDeg α = 0 ↔ α = 0 := by
  simp [multiIndexDeg, funext_iff]

theorem multiIndexDeg_pos_iff {d : ℕ} {α : Fin d → ℕ} :
    0 < multiIndexDeg α ↔ α ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, multiIndexDeg_eq_zero_iff]

@[simp]
theorem permuteCols_apply {d n : ℕ} (σ : Equiv.Perm (Fin n))
    (X : Matrix (Fin d) (Fin n) ℝ) (i : Fin d) (j : Fin n) :
    permuteCols σ X i j = X i (σ j) := by rfl

@[simp]
theorem matrixCol_permuteCols {d n : ℕ} (σ : Equiv.Perm (Fin n))
    (X : Matrix (Fin d) (Fin n) ℝ) (j : Fin n) :
    matrixCol (permuteCols σ X) j = matrixCol X (σ j) := by rfl

@[simp]
theorem permuteCols_refl {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    permuteCols (Equiv.refl (Fin n)) X = X := by rfl

@[simp]
theorem permuteCols_one {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    permuteCols 1 X = X := by rfl

@[simp]
theorem permuteCols_trans {d n : ℕ} (σ τ : Equiv.Perm (Fin n))
    (X : Matrix (Fin d) (Fin n) ℝ) :
    permuteCols (σ.trans τ) X = permuteCols σ (permuteCols τ X) := by rfl

@[simp]
theorem permuteCols_inUnitCube {d n : ℕ} (σ : Equiv.Perm (Fin n))
    {X : Matrix (Fin d) (Fin n) ℝ} (hX : InUnitCube X) :
    InUnitCube (permuteCols σ X) :=
  fun i j ↦ hX i (σ j)

@[simp]
theorem padMatrix_apply_lt {d n : ℕ} (D : ℕ) (X : Matrix (Fin d) (Fin n) ℝ)
    (i : Fin D) (j : Fin (n + 1)) (hi : i.1 < d) (hj : j.1 < n) :
    padMatrix D X i j = X ⟨i.1, hi⟩ ⟨j.1, hj⟩ := by
  simp [padMatrix, hi, hj]

@[simp]
theorem padMatrix_last_col {d n : ℕ} (D : ℕ) (X : Matrix (Fin d) (Fin n) ℝ) (i : Fin D) :
    padMatrix D X i (Fin.last n) = 0 := by
  simp [padMatrix]

@[simp]
theorem padMatrix_inUnitCube {d n : ℕ} (D : ℕ) {X : Matrix (Fin d) (Fin n) ℝ}
    (hX : InUnitCube X) : InUnitCube (padMatrix D X) := by
  intro i j
  by_cases hi : i.1 < d
  · by_cases hj : j.1 < n
    · simp [padMatrix, hi, hj, (hX ⟨i.1, hi⟩ ⟨j.1, hj⟩).1, (hX ⟨i.1, hi⟩ ⟨j.1, hj⟩).2]
    · simp [padMatrix, hi, hj, zero_le_one]
  · simp [padMatrix, hi, zero_le_one]

@[simp]
theorem matrixCol_padMatrix_last {d n : ℕ} (D : ℕ) (X : Matrix (Fin d) (Fin n) ℝ) :
    matrixCol (padMatrix D X) (Fin.last n) = 0 := by
  ext i; simp [matrixCol]

@[simp]
theorem matrixCol_padMatrix_castSucc {d n : ℕ} (D : ℕ) (X : Matrix (Fin d) (Fin n) ℝ)
    (j : Fin n) :
    matrixCol (padMatrix D X) j.castSucc = padVec D (matrixCol X j) := by
  ext i; simp [matrixCol, padMatrix, padVec, j.is_lt]

@[simp]
theorem padVec_apply_lt {d : ℕ} (D : ℕ) (x : Fin d → ℝ) (i : Fin D) (h : i.1 < d) :
    padVec D x i = x ⟨i.1, h⟩ := by
  simp [padVec, h]

@[simp]
theorem padVec_apply_ge {d : ℕ} (D : ℕ) (x : Fin d → ℝ) (i : Fin D) (h : d ≤ i.1) :
    padVec D x i = 0 := by
  have hnot : ¬ (i.1 < d) := Nat.not_lt.mpr h
  simp [padVec, hnot]

@[simp]
theorem padVec_zero (d D : ℕ) : padVec D (0 : Fin d → ℝ) = 0 := by
  ext i; by_cases h : i.1 < d <;> simp [padVec, h]

@[simp]
theorem padVec_nonneg {d : ℕ} (D : ℕ) {x : Fin d → ℝ} (hx : VecNonneg x) :
    VecNonneg (padVec D x) := by
  intro i
  by_cases h : i.1 < d
  · simp [padVec, h, hx ⟨i.1, h⟩]
  · simp [padVec, h]

@[simp]
theorem padVec_inUnitCube {d : ℕ} (D : ℕ) {x : Fin d → ℝ} (hx : VecInUnitCube x) :
    VecInUnitCube (padVec D x) := by
  intro i
  by_cases h : i.1 < d
  · simp [padVec, h, (hx ⟨i.1, h⟩).1, (hx ⟨i.1, h⟩).2]
  · simp [padVec, h, zero_le_one]

/-! ## Appendix A: Combinatorial Lemmas and Binomial Bounds -/

/-- The sum of binomial coefficients $\sum_{k=0}^n \binom{n}{k}$ equals $2^n$. -/
theorem sum_choose_eq_two_pow (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), Nat.choose n k) = 2 ^ n :=
  Nat.sum_range_choose n

/-- Every binomial coefficient $\binom{n}{k}$ is at most $2^n$. -/
theorem choose_le_two_pow (n k : ℕ) : Nat.choose n k ≤ 2 ^ n := by
  by_cases hk : k < n + 1
  · rw [← sum_choose_eq_two_pow n]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hk)
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

/-- The finite set of weak compositions of $k$ into $n$ non-negative integer parts:
tuples $(p_1, \dots, p_n) \in \mathbb{N}^n$ satisfying $p_1 + \dots + p_n = k$. -/
def weakCompositions (n k : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset (fun _ : Fin n ↦ Finset.range (k + 1))).filter
    (fun p ↦ (∑ i : Fin n, p i) = k)

/-- The finite set of bounded weak compositions into $n$ non-negative integer parts summing to at
most $k$: tuples $(p_1, \dots, p_n) \in \mathbb{N}^n$ satisfying $p_1 + \dots + p_n \le k$. -/
def weakCompositionsLe (n k : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset (fun _ : Fin n ↦ Finset.range (k + 1))).filter
    (fun p ↦ (∑ i : Fin n, p i) ≤ k)

@[simp]
theorem mem_weakCompositions_iff {n k : ℕ} {p : Fin n → ℕ} :
    p ∈ weakCompositions n k ↔ (∑ i : Fin n, p i) = k := by
  simp only [weakCompositions, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hsum i
  have hi : p i ≤ ∑ j : Fin n, p j :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

@[simp]
theorem mem_weakCompositionsLe_iff {n k : ℕ} {p : Fin n → ℕ} :
    p ∈ weakCompositionsLe n k ↔ (∑ i : Fin n, p i) ≤ k := by
  simp only [weakCompositionsLe, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hsum i
  have hi : p i ≤ ∑ j : Fin n, p j :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Bijection between `weakCompositionsLe n k` and `weakCompositions (n + 1) k` by introducing slack
variable $p_0 = k - \sum_{i=1}^n p_i$. -/
private theorem card_weakCompositions_succ_eq_card_weakCompositionsLe (n k : ℕ) :
    (weakCompositions (n + 1) k).card = (weakCompositionsLe n k).card := by
  symm
  refine Finset.card_bij (fun (p : Fin n → ℕ) _ ↦ Fin.cons (k - ∑ i : Fin n, p i) p) ?_ ?_ ?_
  · intro p hp
    rw [mem_weakCompositionsLe_iff] at hp
    rw [mem_weakCompositions_iff, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]; omega
  · intro p₁ _ p₂ _ hEq
    ext i
    simpa using congr_fun hEq i.succ
  · intro q hq
    rw [mem_weakCompositions_iff, Fin.sum_univ_succ] at hq
    refine ⟨Fin.tail q, ?_, ?_⟩
    · rw [mem_weakCompositionsLe_iff]; simp only [Fin.tail]; omega
    · ext i
      refine Fin.cases ?_ ?_ i
      · simp only [Fin.cons_zero, Fin.tail]; omega
      · intro j; simp [Fin.tail]

/-- Partition of `weakCompositionsLe n k` by total degree $j \in \{0, \dots, k\}$. -/
private theorem card_weakCompositionsLe_eq_sum (n k : ℕ) :
    (weakCompositionsLe n k).card =
      ∑ j ∈ Finset.range (k + 1), (weakCompositions n j).card := by
  have hEq : weakCompositionsLe n k =
      (Finset.range (k + 1)).biUnion (fun j ↦ weakCompositions n j) := by
    ext p
    simp only [mem_weakCompositionsLe_iff, Finset.mem_biUnion, Finset.mem_range,
      mem_weakCompositions_iff]
    exact ⟨fun h ↦ ⟨∑ i, p i, by omega, rfl⟩, fun ⟨j, hj, hsum⟩ ↦ by omega⟩
  rw [hEq, Finset.card_biUnion]
  intro j₁ _ j₂ _ hjne
  simp only [Function.onFun, Finset.disjoint_left]
  intro p hp₁ hp₂
  rw [mem_weakCompositions_iff] at hp₁ hp₂
  exact hjne (hp₁.symm.trans hp₂)

/-- Hockey-stick identity $\sum_{j=0}^k \binom{j + n}{n} = \binom{k + n + 1}{n + 1}$. -/
private theorem sum_choose_add_eq (n k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), Nat.choose (j + n) n) = Nat.choose (k + (n + 1)) (n + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : k + (n + 1) = k + 1 + n := by omega
    have h2 : k + 1 + (n + 1) = (k + 1 + n) + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ (k + 1 + n) n, add_comm]

/-- The number of non-negative integer solutions to $p_1 + \dots + p_n \le k$ is
$\binom{k + n}{n}$. -/
theorem card_weakCompositionsLe_eq_choose (n k : ℕ) :
    (weakCompositionsLe n k).card = Nat.choose (k + n) n := by
  induction n generalizing k with
  | zero =>
    have hEq : weakCompositionsLe 0 k = {0} := by
      ext p; simp [Subsingleton.elim p 0]
    rw [hEq, Finset.card_singleton, Nat.choose_zero_right]
  | succ n ih =>
    rw [card_weakCompositionsLe_eq_sum]
    have hsum : (∑ j ∈ Finset.range (k + 1), (weakCompositions (n + 1) j).card) =
        ∑ j ∈ Finset.range (k + 1), Nat.choose (j + n) n := by
      refine Finset.sum_congr rfl (fun j _ ↦ ?_)
      rw [card_weakCompositions_succ_eq_card_weakCompositionsLe, ih j]
    rw [hsum, sum_choose_add_eq]

/-- The number of non-negative integer solutions to $p_1 + \dots + p_n = k$ for $n \ge 1$ is
$\binom{k + n - 1}{n - 1}$. -/
theorem card_weakCompositions_eq_choose {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (weakCompositions n k).card = Nat.choose (k + n - 1) (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [card_weakCompositions_succ_eq_card_weakCompositionsLe, card_weakCompositionsLe_eq_choose]
  simp

/-- Upper bound $\binom{m + s}{s} \le (m + 1)^s$ on binomial coefficients. -/
theorem choose_add_le_add_one_pow (m s : ℕ) : Nat.choose (m + s) s ≤ (m + 1) ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hid := Nat.add_one_mul_choose_eq (m + s) s
    have hle : m + s + 1 ≤ (s + 1) * (m + 1) := by nlinarith
    have hmul :
        Nat.choose (m + (s + 1)) (s + 1) * (s + 1) ≤ (m + 1) ^ (s + 1) * (s + 1) := by
      calc
        Nat.choose (m + (s + 1)) (s + 1) * (s + 1)
            = (m + s + 1) * Nat.choose (m + s) s := by simpa [Nat.add_assoc] using hid.symm
        _ ≤ ((s + 1) * (m + 1)) * (m + 1) ^ s := Nat.mul_le_mul hle ih
        _ = (m + 1) ^ (s + 1) * (s + 1) := by ring
    exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos s)

/-- Upper bound $\binom{i + d - 1}{d - 1} \le d^i$ on the number of degree-$i$ monomials in
$d \ge 1$ variables. -/
theorem choose_add_sub_one_le_pow {d : ℕ} (hd : 0 < d) (i : ℕ) :
    Nat.choose (i + d - 1) (d - 1) ≤ d ^ i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  have h1 : i + (m + 1) - 1 = m + i := by omega
  have h2 : m + 1 - 1 = m := by omega
  rw [h1, h2, Nat.choose_symm_add]
  exact choose_add_le_add_one_pow m i

/-- For all $a, b \in \mathbb{N}$, $a + b + 1 \le (a + 1)(b + 1)$. -/
theorem add_add_one_le_mul {a b : ℕ} : a + b + 1 ≤ (a + 1) * (b + 1) := by nlinarith

/-- For all positive integers $a, b \ge 1$, $a + b + 1 < (a + 1)(b + 1)$. -/
theorem add_add_one_lt_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    a + b + 1 < (a + 1) * (b + 1) := by nlinarith

private theorem add_one_le_two_pow (m : ℕ) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    calc
      m + 1 + 1 ≤ 2 ^ m + 2 ^ m := by omega
      _ = 2 ^ (m + 1) := by ring

/-- If $\sum_{j=1}^r p_j \le s$, then $\prod_{j=1}^r (p_j + 1) \le 2^s$. -/
theorem prod_add_one_le_two_pow {r s : ℕ} (p : Fin r → ℕ) (hp : (∑ j : Fin r, p j) ≤ s) :
    (∏ j : Fin r, (p j + 1)) ≤ 2 ^ s := by
  calc
    (∏ j : Fin r, (p j + 1))
        ≤ ∏ j : Fin r, 2 ^ (p j) := Finset.prod_le_prod (fun j _ ↦ add_one_le_two_pow (p j))
    _ = 2 ^ (∑ j : Fin r, p j) := by rw [← Finset.prod_pow_eq_pow_sum]
    _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hp

private theorem descFactorial_add_sub_one_le_aux {n r : ℕ} (hr : 0 < r) (hn : r ≤ n) :
    ∀ k ≤ r,
      Nat.descFactorial (n + r - 1) k * Nat.descFactorial r k ≤
        Nat.descFactorial (2 * r - 1) k * Nat.descFactorial n k := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have ihk := ih (Nat.le_of_succ_le hk)
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_succ, Nat.descFactorial_succ]
    have hfactor : (n + r - 1 - k) * (r - k) ≤ (2 * r - 1 - k) * (n - k) := by
      have h1 : n + r - 1 - k = (n - r) + (r - 1) + (r - k) := by omega
      have h2 : 2 * r - 1 - k = (r - 1) + (r - k) := by omega
      have h3 : n - k = (n - r) + (r - k) := by omega
      rw [h1, h2, h3]; nlinarith
    calc
      ((n + r - 1 - k) * Nat.descFactorial (n + r - 1) k) * ((r - k) * Nat.descFactorial r k)
          = ((n + r - 1 - k) * (r - k)) *
              (Nat.descFactorial (n + r - 1) k * Nat.descFactorial r k) := by ring
      _ ≤ ((2 * r - 1 - k) * (n - k)) *
            (Nat.descFactorial (2 * r - 1) k * Nat.descFactorial n k) :=
          Nat.mul_le_mul hfactor ihk
      _ = ((2 * r - 1 - k) * Nat.descFactorial (2 * r - 1) k) *
            ((n - k) * Nat.descFactorial n k) := by ring

/-- Monotonicity of falling factorials: for $1 \le r \le n$,
$P(n + r - 1, r) P(r, r) \le P(2r - 1, r) P(n, r)$. -/
theorem descFactorial_add_sub_one_le {n r : ℕ} (hr : 0 < r) (hn : r ≤ n) :
    Nat.descFactorial (n + r - 1) r * Nat.descFactorial r r ≤
      Nat.descFactorial (2 * r - 1) r * Nat.descFactorial n r :=
  descFactorial_add_sub_one_le_aux hr hn r le_rfl

/-- Upper bound $P(n + r - 1, r) \le 2^{2r - 1} P(n, r)$ for $1 \le r \le n$. -/
theorem descFactorial_add_sub_one_le_two_pow {n r : ℕ} (hr : 0 < r) (hn : r ≤ n) :
    Nat.descFactorial (n + r - 1) r ≤ 2 ^ (2 * r - 1) * Nat.descFactorial n r := by
  have h1 := descFactorial_add_sub_one_le hr hn
  have h2 : Nat.descFactorial (2 * r - 1) r =
      Nat.choose (2 * r - 1) r * Nat.descFactorial r r := by
    rw [Nat.descFactorial_self, Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
  have h3 : Nat.choose (2 * r - 1) r ≤ 2 ^ (2 * r - 1) := choose_le_two_pow (2 * r - 1) r
  have hmul :
      Nat.descFactorial (n + r - 1) r * Nat.descFactorial r r ≤
        (2 ^ (2 * r - 1) * Nat.descFactorial n r) * Nat.descFactorial r r := by
    calc
      Nat.descFactorial (n + r - 1) r * Nat.descFactorial r r
          ≤ Nat.descFactorial (2 * r - 1) r * Nat.descFactorial n r := h1
      _ = (Nat.choose (2 * r - 1) r * Nat.descFactorial n r) * Nat.descFactorial r r := by
          rw [h2]; ring
      _ ≤ (2 ^ (2 * r - 1) * Nat.descFactorial n r) * Nat.descFactorial r r :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3)
  have hpos : 0 < Nat.descFactorial r r := by
    rw [Nat.descFactorial_self]; exact Nat.factorial_pos r
  exact Nat.le_of_mul_le_mul_right hmul hpos

end Papers.arxiv_2502_11467

end

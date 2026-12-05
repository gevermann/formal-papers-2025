module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xingyu Cheng, Reese Lance, Nikhil
   Nagabandi, Andrey Smirnov, "Quantum Difference Equations for Grassmannians", arXiv:2510.21653
   (v1), https://arxiv.org/abs/2510.21653. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Attracting Sets, 5-Vertex $R$-Matrices, Yang-Baxter Equations, and Transfer Matrices

Formalization of the cohomological and K-theoretic attracting matrices on $\mathbb{P}^1$,
transition matrices, rational and trigonometric 5-vertex $R$-matrices, Yang-Baxter equations,
$n$-site XXZ monodromy matrix $L(x)$, RTT relation, and commutativity of twisted transfer matrices
$T(x) = z A(x) + D(x)$ from Xingyu Cheng, Reese Lance, Nikhil Nagabandi, and Andrey Smirnov,
*Quantum Difference Equations for Grassmannians* (`arXiv:2510.21653v1`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `cohAttractPlus`, `cohAttractMinus`, `cohTransition`, `cohAttractMinus_mul_cohTransition`,
  `cohAttractMinus_inv_mul_cohAttractPlus`: cohomological attracting matrices $T^+, T^-$ and
  transition matrix $(T^-)^{-1} T^+$ on $\mathbb{P}^1$.
* `cohRMatrix`, `embedR12`, `embedR13`, `embedR23`, `cohRMatrix_yangBaxter`: rational 5-vertex
  $R$-matrix and rational Yang-Baxter equation on $V_a \otimes V_1 \otimes V_2$.
* `kAttractPlus`, `kAttractMinus`, `kTransition`, `kAttractMinus_mul_kTransition`,
  `kAttractMinus_inv_mul_kAttractPlus`: K-theoretic attracting matrices $T^+, T^-$ and transition
  matrix $(T^-)^{-1} T^+$ on $\mathbb{P}^1$.
* `kRMatrix`, `kRMatrix_yangBaxter`: trigonometric 5-vertex XXZ $R$-matrix and trigonometric
  Yang-Baxter equation.
* `embedAuxSite`, `kMonodromyMatrix`, `monodromyA`, `monodromyB`, `monodromyC`, `monodromyD`,
  `twistedTransferMatrix`, `kMonodromyMatrix_rtt`, `twistedTransferMatrix_comm`: $n$-site
  monodromy matrix $L(x) = R_{a1}(x/u_1)\cdots R_{an}(x/u_n)$, auxiliary blocks, RTT relation
  $R_{ab}(x/y) L_a(x) L_b(y) = L_b(y) L_a(x) R_{ab}(x/y)$, and $[T(x), T(y)] = 0$.

## Source correspondence

* Section 1 (`maindraft.tex`, lines 141--146): monodromy matrix $L(x)$ and $T(x) = z A(x) + D(x)$.
* Section 3.2 (`maindraft.tex`, lines 435--505): cohomological attracting matrices, rational
  $R$-matrix, and Yang-Baxter.
* Section 4.2 (`maindraft.tex`, lines 807--879): K-theoretic attracting matrices, trigonometric
  $R$-matrix, and
  Yang-Baxter.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_21653

open Matrix

/-! ### Section 3.2: Cohomological Attracting Matrices & Rational 5-Vertex $R$-Matrix -/

/-- Positive attracting restriction matrix $T^+ = \begin{pmatrix} 1 & 0 \\ 1 & u \end{pmatrix}$
on $\mathbb{P}^1$ in equivariant cohomology. -/
def cohAttractPlus {R : Type*} [CommRing R] (u : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 1 | 1, 1 => u

/-- Negative attracting restriction matrix $T^- = \begin{pmatrix} -u & 1 \\ 0 & 1 \end{pmatrix}$
on $\mathbb{P}^1$ in equivariant cohomology. -/
def cohAttractMinus {R : Type*} [CommRing R] (u : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => -u | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1

/-- Cohomological transition matrix $(T^-)^{-1} T^+ = \begin{pmatrix} 0 & 1 \\ 1 & u \end{pmatrix}$
forming the middle $2 \times 2$ block of the rational $R$-matrix. -/
def cohTransition {R : Type*} [CommRing R] (u : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => u

@[simp] lemma cohAttractPlus_apply {R : Type*} [CommRing R] (u : R) (i j : Fin 2) :
    cohAttractPlus u i j = match i, j with | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 1 | 1, 1 => u := rfl
@[simp] lemma cohAttractMinus_apply {R : Type*} [CommRing R] (u : R) (i j : Fin 2) :
    cohAttractMinus u i j = match i, j with | 0, 0 => -u | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1 := rfl
@[simp] lemma cohTransition_apply {R : Type*} [CommRing R] (u : R) (i j : Fin 2) :
    cohTransition u i j = match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => u := rfl

/-- Factorization $T^- \cdot \begin{pmatrix} 0 & 1 \\ 1 & u \end{pmatrix} = T^+$ over any
commutative ring. -/
theorem cohAttractMinus_mul_cohTransition {R : Type*} [CommRing R] (u : R) :
    cohAttractMinus u * cohTransition u = cohAttractPlus u := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, cohAttractMinus_apply, cohTransition_apply,
    cohAttractPlus_apply]
  fin_cases i <;> fin_cases j <;> dsimp only <;> ring

/-- Over a field with $u \ne 0$, $(T^-)^{-1} T^+ = \begin{pmatrix} 0 & 1 \\ 1 & u \end{pmatrix}$. -/
theorem cohAttractMinus_inv_mul_cohAttractPlus {K : Type*} [Field K] (u : K) (hu : u ≠ 0) :
    (cohAttractMinus u)⁻¹ * cohAttractPlus u = cohTransition u := by
  have hdet : IsUnit (cohAttractMinus u).det := by rw [Matrix.det_fin_two]; simp [hu]
  rw [← cohAttractMinus_mul_cohTransition u, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- Rational 5-vertex $R$-matrix $R(u) \in \mathrm{End}(V \otimes V)$ in basis order
$(0,0), (0,1), (1,0), (1,1)$. -/
def cohRMatrix {R : Type*} [CommRing R] (u : R) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R :=
  Matrix.of fun p q ↦ match p, q with
    | (0, 0), (0, 0) => 1 | (0, 1), (1, 0) => 1 | (1, 0), (0, 1) => 1
    | (1, 0), (1, 0) => u | (1, 1), (1, 1) => 1 | _, _ => 0

@[simp] lemma cohRMatrix_apply {R : Type*} [CommRing R] (u : R) (p q : Fin 2 × Fin 2) :
    cohRMatrix u p q = match p, q with
      | (0, 0), (0, 0) => 1 | (0, 1), (1, 0) => 1 | (1, 0), (0, 1) => 1
      | (1, 0), (1, 0) => u | (1, 1), (1, 1) => 1 | _, _ => 0 := rfl

/-- Embedding $R_{12} = R \otimes I$ into $V_a \otimes V_1 \otimes V_2$. -/
def embedR12 {R : Type*} [Zero R] (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R) :
    Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) R :=
  Matrix.of fun p q ↦ if p.2.2 = q.2.2 then M (p.1, p.2.1) (q.1, q.2.1) else 0

/-- Embedding $R_{13}$ acting on the first and third factors of $V_a \otimes V_1 \otimes V_2$. -/
def embedR13 {R : Type*} [Zero R] (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R) :
    Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) R :=
  Matrix.of fun p q ↦ if p.2.1 = q.2.1 then M (p.1, p.2.2) (q.1, q.2.2) else 0

/-- Embedding $R_{23} = I \otimes R$ into $V_a \otimes V_1 \otimes V_2$. -/
def embedR23 {R : Type*} [Zero R] (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R) :
    Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) R :=
  Matrix.of fun p q ↦ if p.1 = q.1 then M (p.2.1, p.2.2) (q.2.1, q.2.2) else 0

@[simp] lemma embedR12_apply {R : Type*} [Zero R] (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R)
    (p q : _) : embedR12 M p q = if p.2.2 = q.2.2 then M (p.1, p.2.1) (q.1, q.2.1) else 0 := rfl
@[simp] lemma embedR13_apply {R : Type*} [Zero R] (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R)
    (p q : _) : embedR13 M p q = if p.2.1 = q.2.1 then M (p.1, p.2.2) (q.1, q.2.2) else 0 := rfl
@[simp] lemma embedR23_apply {R : Type*} [Zero R] (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R)
    (p q : _) : embedR23 M p q = if p.1 = q.1 then M (p.2.1, p.2.2) (q.2.1, q.2.2) else 0 := rfl

private lemma embedR12_mul_vec {R : Type*} [Semiring R]
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R) (f : Fin 2 × Fin 2 × Fin 2 → R) (a i j : Fin 2) :
    (∑ q, embedR12 M (a, i, j) q * f q) = ∑ p : Fin 2 × Fin 2, M (a, i) p * f (p.1, p.2, j) := by
  simp only [Fintype.sum_prod_type, embedR12_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
private lemma embedR13_mul_vec {R : Type*} [Semiring R]
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R) (f : Fin 2 × Fin 2 × Fin 2 → R) (a i j : Fin 2) :
    (∑ q, embedR13 M (a, i, j) q * f q) = ∑ p : Fin 2 × Fin 2, M (a, j) p * f (p.1, i, p.2) := by
  fin_cases i <;> simp [Fintype.sum_prod_type, Fin.sum_univ_two, embedR13_apply, add_assoc]
private lemma embedR23_mul_vec {R : Type*} [Semiring R]
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R) (f : Fin 2 × Fin 2 × Fin 2 → R) (a i j : Fin 2) :
    (∑ q, embedR23 M (a, i, j) q * f q) = ∑ p : Fin 2 × Fin 2, M (i, j) p * f (a, p.1, p.2) := by
  fin_cases a <;> simp [Fintype.sum_prod_type, Fin.sum_univ_two, embedR23_apply, add_assoc]

private lemma cohRMatrix_row_00 {R : Type*} [CommRing R] (u : R) (f : Fin 2 × Fin 2 → R) :
    ∑ q, cohRMatrix u (0, 0) q * f q = f (0, 0) := by simp [Fintype.sum_prod_type, Fin.sum_univ_two]
private lemma cohRMatrix_row_01 {R : Type*} [CommRing R] (u : R) (f : Fin 2 × Fin 2 → R) :
    ∑ q, cohRMatrix u (0, 1) q * f q = f (1, 0) := by simp [Fintype.sum_prod_type, Fin.sum_univ_two]
private lemma cohRMatrix_row_10 {R : Type*} [CommRing R] (u : R) (f : Fin 2 × Fin 2 → R) :
    ∑ q, cohRMatrix u (1, 0) q * f q = f (0, 1) + u * f (1, 0) := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_two]
private lemma cohRMatrix_row_11 {R : Type*} [CommRing R] (u : R) (f : Fin 2 × Fin 2 → R) :
    ∑ q, cohRMatrix u (1, 1) q * f q = f (1, 1) := by simp [Fintype.sum_prod_type, Fin.sum_univ_two]

/-- The rational Yang-Baxter equation
$R_{a1}(u_1 - x) R_{a2}(u_2 - x) R_{12}(u_2 - u_1) =
 R_{12}(u_2 - u_1) R_{a2}(u_2 - x) R_{a1}(u_1 - x)$
over any commutative ring (`maindraft.tex`, line 504). -/
theorem cohRMatrix_yangBaxter {R : Type*} [CommRing R] (x u₁ u₂ : R) :
    embedR12 (cohRMatrix (u₁ - x)) * embedR13 (cohRMatrix (u₂ - x)) *
        embedR23 (cohRMatrix (u₂ - u₁)) =
      embedR23 (cohRMatrix (u₂ - u₁)) * embedR13 (cohRMatrix (u₂ - x)) *
        embedR12 (cohRMatrix (u₁ - x)) := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  ext ⟨a, i, j⟩ ⟨a', i', j'⟩
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, embedR12_mul_vec, embedR13_mul_vec,
       embedR23_mul_vec]
     simp only [cohRMatrix_row_00, cohRMatrix_row_01, cohRMatrix_row_10, cohRMatrix_row_11]
     fin_cases a' <;> fin_cases i' <;> fin_cases j' <;> simp); all_goals ring

/-! ### Section 4.2: K-Theoretic Attracting Matrices & Trigonometric XXZ $R$-Matrix -/

/-- Positive K-theoretic attracting restriction matrix
$T^+ = \begin{pmatrix} 1 & 0 \\ 1 & 1 - t \end{pmatrix}$ on $\mathbb{P}^1$. -/
def kAttractPlus {K : Type*} [Field K] (t : K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 1 | 1, 1 => 1 - t

/-- Negative K-theoretic attracting restriction matrix
$T^- = \begin{pmatrix} 1 - t^{-1} & 1 \\ 0 & 1 \end{pmatrix}$ on $\mathbb{P}^1$. -/
def kAttractMinus {K : Type*} [Field K] (t : K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 - t⁻¹ | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1

/-- K-theoretic transition matrix
$(T^-)^{-1} T^+ = \begin{pmatrix} 0 & t \\ 1 & 1 - t \end{pmatrix}$ forming the middle
$2 \times 2$ block of the trigonometric XXZ $R$-matrix. -/
def kTransition {K : Type*} [CommRing K] (t : K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 0 | 0, 1 => t | 1, 0 => 1 | 1, 1 => 1 - t

@[simp] lemma kAttractPlus_apply {K : Type*} [Field K] (t : K) (i j : Fin 2) :
    kAttractPlus t i j = match i, j with | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 1 | 1, 1 => 1 - t := rfl
@[simp] lemma kAttractMinus_apply {K : Type*} [Field K] (t : K) (i j : Fin 2) :
    kAttractMinus t i j =
      match i, j with | 0, 0 => 1 - t⁻¹ | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1 := rfl
@[simp] lemma kTransition_apply {K : Type*} [CommRing K] (t : K) (i j : Fin 2) :
    kTransition t i j = match i, j with | 0, 0 => 0 | 0, 1 => t | 1, 0 => 1 | 1, 1 => 1 - t := rfl

/-- Factorization $T^- \cdot \begin{pmatrix} 0 & t \\ 1 & 1 - t \end{pmatrix} = T^+$ for
$t \ne 0$. -/
theorem kAttractMinus_mul_kTransition {K : Type*} [Field K] (t : K) (ht : t ≠ 0) :
    kAttractMinus t * kTransition t = kAttractPlus t := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, kAttractMinus_apply, kTransition_apply,
    kAttractPlus_apply]
  fin_cases i <;> fin_cases j <;> dsimp only <;> ring_nf
  simp only [mul_inv_cancel₀ ht, sub_self]

/-- When $t \ne 0$ and $1 - t^{-1} \ne 0$,
$(T^-)^{-1} T^+ = \begin{pmatrix} 0 & t \\ 1 & 1 - t \end{pmatrix}$. -/
theorem kAttractMinus_inv_mul_kAttractPlus {K : Type*} [Field K] (t : K)
    (ht : t ≠ 0) (ht1 : 1 - t⁻¹ ≠ 0) :
    (kAttractMinus t)⁻¹ * kAttractPlus t = kTransition t := by
  have hdet : IsUnit (kAttractMinus t).det := by rw [Matrix.det_fin_two]; simp [ht1]
  rw [← kAttractMinus_mul_kTransition t ht, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- Trigonometric 5-vertex XXZ $R$-matrix $R(t) \in \mathrm{End}(V \otimes V)$ in basis order
$(0,0), (0,1), (1,0), (1,1)$. -/
def kRMatrix {R : Type*} [CommRing R] (t : R) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R :=
  Matrix.of fun p q ↦ match p, q with
    | (0, 0), (0, 0) => 1 | (0, 1), (1, 0) => t | (1, 0), (0, 1) => 1
    | (1, 0), (1, 0) => 1 - t | (1, 1), (1, 1) => 1 | _, _ => 0

@[simp] lemma kRMatrix_apply {R : Type*} [CommRing R] (t : R) (p q : Fin 2 × Fin 2) :
    kRMatrix t p q = match p, q with
      | (0, 0), (0, 0) => 1 | (0, 1), (1, 0) => t | (1, 0), (0, 1) => 1
      | (1, 0), (1, 0) => 1 - t | (1, 1), (1, 1) => 1 | _, _ => 0 := rfl

private lemma kRMatrix_row_00 {R : Type*} [CommRing R] (t : R) (f : Fin 2 × Fin 2 → R) :
    ∑ q, kRMatrix t (0, 0) q * f q = f (0, 0) := by simp [Fintype.sum_prod_type, Fin.sum_univ_two]
private lemma kRMatrix_row_01 {R : Type*} [CommRing R] (t : R) (f : Fin 2 × Fin 2 → R) :
    ∑ q, kRMatrix t (0, 1) q * f q = t * f (1, 0) := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_two]
private lemma kRMatrix_row_10 {R : Type*} [CommRing R] (t : R) (f : Fin 2 × Fin 2 → R) :
    ∑ q, kRMatrix t (1, 0) q * f q = f (0, 1) + (1 - t) * f (1, 0) := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_two]
private lemma kRMatrix_row_11 {R : Type*} [CommRing R] (t : R) (f : Fin 2 × Fin 2 → R) :
    ∑ q, kRMatrix t (1, 1) q * f q = f (1, 1) := by simp [Fintype.sum_prod_type, Fin.sum_univ_two]

/-- Multiplicative Yang-Baxter identity $R_{12}(a) R_{13}(ac) R_{23}(c) =
R_{23}(c) R_{13}(ac) R_{12}(a)$ for the trigonometric 5-vertex $R$-matrix over any `CommRing`. -/
theorem kRMatrix_yangBaxter_mul {R : Type*} [CommRing R] (a c : R) :
    embedR12 (kRMatrix a) * embedR13 (kRMatrix (a * c)) * embedR23 (kRMatrix c) =
      embedR23 (kRMatrix c) * embedR13 (kRMatrix (a * c)) * embedR12 (kRMatrix a) := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  ext ⟨a₀, i, j⟩ ⟨a', i', j'⟩
  fin_cases a₀ <;> fin_cases i <;> fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, embedR12_mul_vec, embedR13_mul_vec,
       embedR23_mul_vec]
     simp only [kRMatrix_row_00, kRMatrix_row_01, kRMatrix_row_10, kRMatrix_row_11]
     fin_cases a' <;> fin_cases i' <;> fin_cases j' <;> simp <;> ring)

/-- The trigonometric Yang-Baxter equation
$R_{a1}(u_1/x) R_{a2}(u_2/x) R_{12}(u_2/u_1) =
 R_{12}(u_2/u_1) R_{a2}(u_2/x) R_{a1}(u_1/x)$
(`maindraft.tex`, line 878). -/
theorem kRMatrix_yangBaxter {K : Type*} [Field K] (x u₁ u₂ : K) (hu₁ : u₁ ≠ 0) :
    embedR12 (kRMatrix (u₁ / x)) * embedR13 (kRMatrix (u₂ / x)) *
        embedR23 (kRMatrix (u₂ / u₁)) =
      embedR23 (kRMatrix (u₂ / u₁)) * embedR13 (kRMatrix (u₂ / x)) *
        embedR12 (kRMatrix (u₁ / x)) := by
  have hmul : (u₁ / x) * (u₂ / u₁) = u₂ / x := by
    rw [div_mul_div_comm, mul_comm u₁ u₂, mul_div_mul_right _ _ hu₁]
  simpa only [hmul] using kRMatrix_yangBaxter_mul (u₁ / x) (u₂ / u₁)

/-! ### Section 1: Monodromy Matrix $L(x)$, RTT Relation & Twisted Transfer Matrix $T(x)$ -/

/-- Embedding of a two-space operator on $V_a \otimes V_i$ into $V_a \otimes V^{\otimes n}$,
acting as the identity on all physical sites $j \ne i$. -/
def embedAuxSite {R : Type*} [Zero R] (n : ℕ) (i : Fin n)
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R) :
    Matrix (Fin 2 × (Fin n → Fin 2)) (Fin 2 × (Fin n → Fin 2)) R :=
  Matrix.of fun p q ↦ if ∀ j : Fin n, j ≠ i → p.2 j = q.2 j then M (p.1, p.2 i) (q.1, q.2 i) else 0

@[simp] lemma embedAuxSite_apply {R : Type*} [Zero R] (n : ℕ) (i : Fin n)
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R) (p q : _) : embedAuxSite n i M p q =
      if ∀ j : Fin n, j ≠ i → p.2 j = q.2 j then M (p.1, p.2 i) (q.1, q.2 i) else 0 := rfl

/-- The $n$-site XXZ monodromy matrix $L(x) = R_{a1}(x/u_1)\cdots R_{an}(x/u_n)$ on
$V_a \otimes (\mathbb{C}^2)^{\otimes n}$ (`maindraft.tex`, line 141). -/
def kMonodromyMatrix {K : Type*} [Field K] (n : ℕ) (x : K) (u : Fin n → K) :
    Matrix (Fin 2 × (Fin n → Fin 2)) (Fin 2 × (Fin n → Fin 2)) K :=
  ((List.finRange n).map fun i ↦ embedAuxSite n i (kRMatrix (x / u i))).prod

/-- Top-left auxiliary block $A(x)$ of $L(x)$ (`maindraft.tex`, line 142). -/
def monodromyA {K : Type*} [Field K] (n : ℕ) (x : K) (u : Fin n → K) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) K :=
  Matrix.of fun s s' ↦ kMonodromyMatrix n x u (0, s) (0, s')
/-- Top-right auxiliary block $B(x)$ of $L(x)$ (`maindraft.tex`, line 142). -/
def monodromyB {K : Type*} [Field K] (n : ℕ) (x : K) (u : Fin n → K) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) K :=
  Matrix.of fun s s' ↦ kMonodromyMatrix n x u (0, s) (1, s')
/-- Bottom-left auxiliary block $C(x)$ of $L(x)$ (`maindraft.tex`, line 142). -/
def monodromyC {K : Type*} [Field K] (n : ℕ) (x : K) (u : Fin n → K) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) K :=
  Matrix.of fun s s' ↦ kMonodromyMatrix n x u (1, s) (0, s')
/-- Bottom-right auxiliary block $D(x)$ of $L(x)$ (`maindraft.tex`, line 142). -/
def monodromyD {K : Type*} [Field K] (n : ℕ) (x : K) (u : Fin n → K) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) K :=
  Matrix.of fun s s' ↦ kMonodromyMatrix n x u (1, s) (1, s')

/-- Twisted transfer matrix $T(x) = z A(x) + D(x)$ on $(\mathbb{C}^2)^{\otimes n}$
(`maindraft.tex`, line 146). -/
def twistedTransferMatrix {K : Type*} [Field K] (n : ℕ) (z x : K) (u : Fin n → K) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) K :=
  z • monodromyA n x u + monodromyD n x u

@[simp] lemma monodromyA_apply {K : Type*} [Field K] (n : ℕ) (x : K) (u : Fin n → K) (s s' : _) :
    monodromyA n x u s s' = kMonodromyMatrix n x u (0, s) (0, s') := rfl
@[simp] lemma monodromyD_apply {K : Type*} [Field K] (n : ℕ) (x : K) (u : Fin n → K) (s s' : _) :
    monodromyD n x u s s' = kMonodromyMatrix n x u (1, s) (1, s') := rfl
@[simp] lemma twistedTransferMatrix_apply {K : Type*} [Field K] (n : ℕ) (z x : K) (u : Fin n → K)
    (s s' : _) : twistedTransferMatrix n z x u s s' =
      z * kMonodromyMatrix n x u (0, s) (0, s') + kMonodromyMatrix n x u (1, s) (1, s') := rfl

/-- Embedding of an operator on $V_a \otimes V_b$ into $V_a \otimes V_b \otimes V^{\otimes n}$. -/
def embedAB {R : Type*} [Zero R] {n : ℕ} (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R) :
    Matrix (Fin 2 × Fin 2 × (Fin n → Fin 2)) (Fin 2 × Fin 2 × (Fin n → Fin 2)) R :=
  Matrix.of fun p q ↦ if p.2.2 = q.2.2 then M (p.1, p.2.1) (q.1, q.2.1) else 0
/-- Embedding $L_a$ acting on $V_a \otimes V^{\otimes n}$ and as identity on $V_b$. -/
def embedA {R : Type*} [Zero R] {n : ℕ}
    (L : Matrix (Fin 2 × (Fin n → Fin 2)) (Fin 2 × (Fin n → Fin 2)) R) :
    Matrix (Fin 2 × Fin 2 × (Fin n → Fin 2)) (Fin 2 × Fin 2 × (Fin n → Fin 2)) R :=
  Matrix.of fun p q ↦ if p.2.1 = q.2.1 then L (p.1, p.2.2) (q.1, q.2.2) else 0
/-- Embedding $L_b$ acting on $V_b \otimes V^{\otimes n}$ and as identity on $V_a$. -/
def embedB {R : Type*} [Zero R] {n : ℕ}
    (L : Matrix (Fin 2 × (Fin n → Fin 2)) (Fin 2 × (Fin n → Fin 2)) R) :
    Matrix (Fin 2 × Fin 2 × (Fin n → Fin 2)) (Fin 2 × Fin 2 × (Fin n → Fin 2)) R :=
  Matrix.of fun p q ↦ if p.1 = q.1 then L (p.2.1, p.2.2) (q.2.1, q.2.2) else 0

private lemma embedA_one {R : Type*} [Zero R] [One R] {n : ℕ} :
    embedA (1 : Matrix (Fin 2 × (Fin n → Fin 2)) (Fin 2 × (Fin n → Fin 2)) R) = 1 := by
  ext ⟨a, b, s⟩ ⟨a', b', s'⟩
  simp only [embedA, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]; split_ifs <;> simp_all
private lemma embedB_one {R : Type*} [Zero R] [One R] {n : ℕ} :
    embedB (1 : Matrix (Fin 2 × (Fin n → Fin 2)) (Fin 2 × (Fin n → Fin 2)) R) = 1 := by
  ext ⟨a, b, s⟩ ⟨a', b', s'⟩
  simp only [embedB, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]; split_ifs <;> simp_all
private lemma embedA_mul {R : Type*} [Semiring R] {n : ℕ}
    (L₁ L₂ : Matrix (Fin 2 × (Fin n → Fin 2)) (Fin 2 × (Fin n → Fin 2)) R) :
    embedA (L₁ * L₂) = embedA L₁ * embedA L₂ := by
  ext ⟨a, b, s⟩ ⟨a', b', s'⟩
  simp only [embedA, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hb : b = b'
  · subst hb; simp only [↓reduceIte, ite_mul, zero_mul, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ]
  · simp [hb]
private lemma embedB_mul {R : Type*} [Semiring R] {n : ℕ}
    (L₁ L₂ : Matrix (Fin 2 × (Fin n → Fin 2)) (Fin 2 × (Fin n → Fin 2)) R) :
    embedB (L₁ * L₂) = embedB L₁ * embedB L₂ := by
  ext ⟨a, b, s⟩ ⟨a', b', s'⟩
  simp only [embedB, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases ha : a = a'
  · subst ha; simp only [↓reduceIte, ite_mul, zero_mul, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ]
  · simp only [ha, ↓reduceIte, ite_mul, zero_mul]
    exact (Finset.sum_eq_zero fun a'' _ ↦ by split_ifs <;> simp_all).symm

private lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp
private lemma sum_site_eq {R : Type*} [AddCommMonoid R] {n : ℕ} (i : Fin n)
    (s : Fin n → Fin 2) (f : (Fin n → Fin 2) → R) :
    (∑ s'' : Fin n → Fin 2, if ∀ k : Fin n, k ≠ i → s k = s'' k then f s'' else 0) =
      f (Function.update s i 0) + f (Function.update s i 1) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_eq_add (Function.update s i 0) (Function.update s i 1)
    (fun h ↦ by simpa using congrFun h i) (fun s'' hs'' ⟨h0, h1⟩ ↦ ?_)
    (fun h ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk ↦ by simp [hk]⟩) h)
    (fun h ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk ↦ by simp [hk]⟩) h)
  rw [Finset.mem_filter] at hs''
  have hupd : ∀ c, s'' i = c → s'' = Function.update s i c := fun c hc ↦ funext fun k ↦
    if hki : k = i then by rw [hki, Function.update_self, hc]
    else by simp [hki, (hs''.2 k hki).symm]
  rcases fin2_eq_zero_or_one (s'' i) with h | h
  · exact absurd (hupd 0 h) h0
  · exact absurd (hupd 1 h) h1
private lemma sum_site_and_eq {R : Type*} [AddCommMonoid R] {n : ℕ} (i j : Fin n)
    (s s' : Fin n → Fin 2) (f : (Fin n → Fin 2) → R) :
    (∑ x : Fin n → Fin 2, if ∀ k : Fin n, k ≠ j → x k = s' k then
      if ∀ k : Fin n, k ≠ i → s k = x k then f x else 0 else 0) =
    (if ∀ k : Fin n, k ≠ j → Function.update s i 0 k = s' k then f (Function.update s i 0) else 0) +
    (if ∀ k : Fin n, k ≠ j → Function.update s i 1 k = s' k then
      f (Function.update s i 1) else 0) := by
  have hswap : ∀ x : Fin n → Fin 2,
      (if ∀ k : Fin n, k ≠ j → x k = s' k then
        if ∀ k : Fin n, k ≠ i → s k = x k then f x else 0 else 0) =
      (if ∀ k : Fin n, k ≠ i → s k = x k then
        if ∀ k : Fin n, k ≠ j → x k = s' k then f x else 0 else 0) := fun x ↦ by split_ifs <;> rfl
  simp only [hswap, sum_site_eq i s]
private lemma update_agree_iff {n : ℕ} {i j : Fin n} (hij : i ≠ j) {s s' : Fin n → Fin 2}
    (hrest : ∀ k : Fin n, k ≠ i → k ≠ j → s k = s' k) (c : Fin 2) :
    (∀ k : Fin n, k ≠ j → Function.update s i c k = s' k) ↔ c = s' i :=
  ⟨fun h ↦ by simpa using h i hij, fun h k hk ↦ if hki : k = i then by
    rw [hki, Function.update_self]; exact h
  else by rw [Function.update_of_ne hki]; exact hrest k hki hk⟩
private lemma embedA_embedAuxSite_comm_embedB_embedAuxSite {R : Type*} [CommRing R] {n : ℕ}
    {i j : Fin n} (hij : i ≠ j) (M₁ M₂ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R) :
    embedA (embedAuxSite n i M₁) * embedB (embedAuxSite n j M₂) =
      embedB (embedAuxSite n j M₂) * embedA (embedAuxSite n i M₁) := by
  ext ⟨a, b, s⟩ ⟨a', b', s'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, embedA, embedB, embedAuxSite,
    Matrix.of_apply, ite_mul, zero_mul, mul_ite, mul_zero]
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.sum_univ_two, ↓reduceIte, ite_self,
       show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
       Finset.sum_const_zero, add_zero, zero_add]
     rw [sum_site_and_eq, sum_site_and_eq]
     simp only [Function.update_self, Function.update_of_ne hij.symm, Function.update_of_ne hij]
     by_cases hrest : ∀ k : Fin n, k ≠ i → k ≠ j → s k = s' k
     · simp only [update_agree_iff hij hrest,
         update_agree_iff hij.symm (fun k hkj hki ↦ hrest k hki hkj)]
       rcases fin2_eq_zero_or_one (s' i) with hsi | hsi <;>
         rcases fin2_eq_zero_or_one (s' j) with hsj | hsj <;>
         (rw [hsi, hsj]; simp only [↓reduceIte, show (0 : Fin 2) ≠ 1 by decide,
            show (1 : Fin 2) ≠ 0 by decide, add_zero, zero_add]; ring)
     · have hnot : ∀ (c d : Fin 2), ¬(∀ k, k ≠ j → Function.update s i c k = s' k) ∧
           ¬(∀ k, k ≠ i → Function.update s j d k = s' k) := fun c d ↦
         ⟨fun h ↦ hrest fun k hki hkj ↦ by simpa [hki] using h k hkj,
          fun h ↦ hrest fun k hki hkj ↦ by simpa [hkj] using h k hki⟩
       simp only [(hnot 0 0).1, (hnot 1 0).1, (hnot 0 0).2, (hnot 0 1).2, ↓reduceIte, add_zero])

private def embedTriSite {R : Type*} [Zero R] {n : ℕ} (i : Fin n)
    (M : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) R) :
    Matrix (Fin 2 × Fin 2 × (Fin n → Fin 2)) (Fin 2 × Fin 2 × (Fin n → Fin 2)) R :=
  Matrix.of fun p q ↦ if ∀ k : Fin n, k ≠ i → p.2.2 k = q.2.2 k then
    M (p.1, p.2.1, p.2.2 i) (q.1, q.2.1, q.2.2 i) else 0
private lemma embedTriSite_embedR12 {R : Type*} [Zero R] {n : ℕ} (i : Fin n)
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R) : embedTriSite i (embedR12 M) = embedAB M := by
  ext ⟨a, b, s⟩ ⟨a', b', s'⟩; simp only [embedTriSite, embedR12, embedAB, Matrix.of_apply]
  by_cases hsi : s i = s' i
  · have heq : (∀ k : Fin n, k ≠ i → s k = s' k) ↔ s = s' :=
      ⟨fun h ↦ funext fun k ↦ if hki : k = i then hki ▸ hsi else h k hki, fun h _ _ ↦ congrFun h _⟩
    simp [hsi, heq]
  · simp [hsi, show s ≠ s' from fun h ↦ hsi (congrFun h i)]
private lemma embedTriSite_embedR13 {R : Type*} [Zero R] {n : ℕ} (i : Fin n)
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R) :
    embedTriSite i (embedR13 M) = embedA (embedAuxSite n i M) := by
  ext ⟨a, b, s⟩ ⟨a', b', s'⟩; simp only [embedTriSite, embedR13, embedA, embedAuxSite,
    Matrix.of_apply]; split_ifs <;> rfl
private lemma embedTriSite_embedR23 {R : Type*} [Zero R] {n : ℕ} (i : Fin n)
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R) :
    embedTriSite i (embedR23 M) = embedB (embedAuxSite n i M) := by
  ext ⟨a, b, s⟩ ⟨a', b', s'⟩; simp only [embedTriSite, embedR23, embedB, embedAuxSite,
    Matrix.of_apply]; split_ifs <;> rfl
private lemma embedTriSite_mul {R : Type*} [Semiring R] {n : ℕ} (i : Fin n)
    (M₁ M₂ : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) R) :
    embedTriSite i (M₁ * M₂) = embedTriSite i M₁ * embedTriSite i M₂ := by
  ext ⟨a, b, s⟩ ⟨a', b', s'⟩
  simp only [embedTriSite, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    ite_mul, zero_mul]
  by_cases hrest : ∀ k : Fin n, k ≠ i → s k = s' k
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hrest h)]
    refine Finset.sum_congr rfl fun a'' _ ↦ Finset.sum_congr rfl fun b'' _ ↦ ?_
    have hupd : ∀ c : Fin 2, ∀ k, k ≠ i → Function.update s i c k = s' k :=
      fun c k hk ↦ (Function.update_of_ne hk _ _).trans (hrest k hk)
    rw [sum_site_eq i s, Fin.sum_univ_two, ite_eq_left_iff.mpr (fun h ↦ absurd (hupd 0) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (hupd 1) h)]; simp only [Function.update_self]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrest)]
    symm; apply Finset.sum_eq_zero; intro a'' _; apply Finset.sum_eq_zero; intro b'' _
    apply Finset.sum_eq_zero; intro s'' _; split_ifs with h₁ h₂
    · exact absurd (fun k hk ↦ (h₁ k hk).trans (h₂ k hk)) hrest
    all_goals simp
private lemma embedAB_rtt_site {R : Type*} [CommRing R] {n : ℕ} (i : Fin n) (a c : R) :
    embedAB (kRMatrix a) * embedA (embedAuxSite n i (kRMatrix (a * c))) *
        embedB (embedAuxSite n i (kRMatrix c)) =
      embedB (embedAuxSite n i (kRMatrix c)) *
        embedA (embedAuxSite n i (kRMatrix (a * c))) * embedAB (kRMatrix a) := by
  rw [← embedTriSite_embedR12 i, ← embedTriSite_embedR13 i, ← embedTriSite_embedR23 i,
    ← embedTriSite_mul, ← embedTriSite_mul, ← embedTriSite_mul, ← embedTriSite_mul,
    kRMatrix_yangBaxter_mul]
private lemma kMonodromy_list_rtt {K : Type*} [Field K] {n : ℕ} (l : List (Fin n)) (hl : l.Nodup)
    (x y : K) (hy : y ≠ 0) (u : Fin n → K) :
    let L := fun z ↦ (l.map fun i ↦ embedAuxSite n i (kRMatrix (z / u i))).prod
    embedAB (kRMatrix (x / y)) * embedA (L x) * embedB (L y) =
      embedB (L y) * embedA (L x) * embedAB (kRMatrix (x / y)) := by
  induction l with
  | nil => simp [embedA_one, embedB_one]
  | cons i tail ih =>
    rw [List.nodup_cons] at hl; obtain ⟨hi, htail⟩ := hl; dsimp only
    let La := fun z ↦ (tail.map fun j ↦ embedAuxSite n j (kRMatrix (z / u j))).prod
    let Ri := fun z ↦ embedAuxSite n i (kRMatrix (z / u i))
    have hcomm₁ : embedA (La x) * embedB (Ri y) = embedB (Ri y) * embedA (La x) := by
      dsimp only [La, Ri]; clear ih htail
      induction tail with
      | nil => simp [embedA_one]
      | cons j rest ih' =>
        simp only [List.mem_cons, not_or, List.map_cons, List.prod_cons, embedA_mul] at hi ⊢
        rw [Matrix.mul_assoc, ih' hi.2, ← Matrix.mul_assoc,
          embedA_embedAuxSite_comm_embedB_embedAuxSite (Ne.symm hi.1), Matrix.mul_assoc]
    have hcomm₂ : embedA (Ri x) * embedB (La y) = embedB (La y) * embedA (Ri x) := by
      dsimp only [La, Ri]; clear ih htail hcomm₁
      induction tail with
      | nil => simp [embedB_one]
      | cons j rest ih' =>
        simp only [List.mem_cons, not_or, List.map_cons, List.prod_cons, embedB_mul] at hi ⊢
        rw [← Matrix.mul_assoc, embedA_embedAuxSite_comm_embedB_embedAuxSite hi.1,
          Matrix.mul_assoc, ih' hi.2, ← Matrix.mul_assoc]
    have hsite : embedAB (kRMatrix (x / y)) * embedA (Ri x) * embedB (Ri y) =
        embedB (Ri y) * embedA (Ri x) * embedAB (kRMatrix (x / y)) := by
      have hdiv : (x / y) * (y / u i) = x / u i := by
        rw [div_mul_div_comm, mul_comm y (u i), mul_div_mul_right _ _ hy]
      simpa only [Ri, hdiv] using embedAB_rtt_site (n := n) i (x / y) (y / u i)
    simp only [List.map_cons, List.prod_cons, embedA_mul, embedB_mul]
    have h₁ : embedAB (kRMatrix (x / y)) * (embedA (Ri x) * embedA (La x)) *
          (embedB (Ri y) * embedB (La y)) =
        embedB (Ri y) * (embedA (Ri x) * embedB (La y)) * embedA (La x) *
          embedAB (kRMatrix (x / y)) := by
      calc _ = (embedAB (kRMatrix (x / y)) * embedA (Ri x)) * (embedA (La x) * embedB (Ri y)) *
              embedB (La y) := by simp only [Matrix.mul_assoc]
        _ = (embedAB (kRMatrix (x / y)) * embedA (Ri x) * embedB (Ri y)) * embedA (La x) *
              embedB (La y) := by rw [hcomm₁]; simp only [Matrix.mul_assoc]
        _ = embedB (Ri y) * embedA (Ri x) * (embedAB (kRMatrix (x / y)) * embedA (La x) *
              embedB (La y)) := by rw [hsite]; simp only [Matrix.mul_assoc]
        _ = _ := by dsimp only [La]; rw [ih htail]; simp [Matrix.mul_assoc]
    rw [h₁, hcomm₂]; simp only [Matrix.mul_assoc]; rfl

/-- The $n$-site RTT commutation relation
$R_{ab}(x/y) L_a(x) L_b(y) = L_b(y) L_a(x) R_{ab}(x/y)$. -/
theorem kMonodromyMatrix_rtt {K : Type*} [Field K] (n : ℕ) (x y : K) (hy : y ≠ 0) (u : Fin n → K) :
    embedAB (kRMatrix (x / y)) * embedA (kMonodromyMatrix n x u) *
        embedB (kMonodromyMatrix n y u) =
      embedB (kMonodromyMatrix n y u) * embedA (kMonodromyMatrix n x u) *
        embedAB (kRMatrix (x / y)) :=
  kMonodromy_list_rtt (List.finRange n) (List.nodup_finRange n) x y hy u

private def kRMatrixInv {K : Type*} [Field K] (t : K) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K :=
  Matrix.of fun p q ↦ match p, q with
    | (0, 0), (0, 0) => 1 | (0, 1), (0, 1) => 1 - t⁻¹ | (0, 1), (1, 0) => 1
    | (1, 0), (0, 1) => t⁻¹ | (1, 1), (1, 1) => 1 | _, _ => 0
private lemma kRMatrix_mul_kRMatrixInv {K : Type*} [Field K] (t : K) (ht : t ≠ 0) :
    kRMatrix t * kRMatrixInv t = 1 := by
  ext p q; have h01 : (0 : Fin 2) ≠ 1 := (by decide); have h10 : (1 : Fin 2) ≠ 0 := (by decide)
  simp only [kRMatrix, kRMatrixInv, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, Matrix.one_apply]
  fin_cases p <;> fin_cases q <;> (simp only [Fin.zero_eta, Fin.mk_one, Prod.mk.injEq, h01, h10,
    and_self, and_true, and_false, ↓reduceIte]; ring_nf)
  all_goals simp only [mul_inv_cancel₀ ht, sub_self]
private def twistedPartialTrace {K : Type*} [CommRing K] {n : ℕ} (z : K)
    (M : Matrix (Fin 2 × Fin 2 × (Fin n → Fin 2)) (Fin 2 × Fin 2 × (Fin n → Fin 2)) K) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) K :=
  Matrix.of fun s s' ↦ z * z * M (0, 0, s) (0, 0, s') + z * M (0, 1, s) (0, 1, s') +
    z * M (1, 0, s) (1, 0, s') + M (1, 1, s) (1, 1, s')
private lemma twistedPartialTrace_embed_mul {K : Type*} [Field K] (n : ℕ)
    (z x y : K) (u : Fin n → K) :
    twistedPartialTrace z (embedA (kMonodromyMatrix n x u) * embedB (kMonodromyMatrix n y u)) =
      twistedTransferMatrix n z x u * twistedTransferMatrix n z y u ∧
    twistedPartialTrace z (embedB (kMonodromyMatrix n y u) * embedA (kMonodromyMatrix n x u)) =
      twistedTransferMatrix n z y u * twistedTransferMatrix n z x u := by
  refine ⟨?_, ?_⟩ <;>
  · ext s s'; have h01 : (0 : Fin 2) ≠ 1 := (by decide); have h10 : (1 : Fin 2) ≠ 0 := (by decide)
    simp only [twistedPartialTrace, twistedTransferMatrix, monodromyA, monodromyD, embedA, embedB,
      Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, ite_mul, zero_mul, mul_ite, mul_zero, ↓reduceIte,
      h01, h10, Finset.sum_const_zero, add_zero, zero_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s'' _ ↦ by ring
private lemma twistedPartialTrace_conj_kRMatrix {K : Type*} [Field K] {n : ℕ} (z t : K) (ht : t ≠ 0)
    (M : Matrix (Fin 2 × Fin 2 × (Fin n → Fin 2)) (Fin 2 × Fin 2 × (Fin n → Fin 2)) K) :
    twistedPartialTrace z (embedAB (kRMatrix t) * M * embedAB (kRMatrixInv t)) =
      twistedPartialTrace z M := by
  ext s s'
  simp only [twistedPartialTrace, embedAB, kRMatrix, kRMatrixInv, Matrix.of_apply,
    Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, ite_mul, zero_mul, mul_ite, mul_zero,
    ↓reduceIte, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, add_zero, zero_add,
    one_mul, mul_one]; field_simp [ht]; ring

/-- Commutativity of twisted transfer matrices $[T(x), T(y)] = 0$ for nonzero spectral parameters
$x, y \ne 0$ (`maindraft.tex`, line 146). -/
theorem twistedTransferMatrix_comm {K : Type*} [Field K] (n : ℕ) (z x y : K)
    (hx : x ≠ 0) (hy : y ≠ 0) (u : Fin n → K) :
    twistedTransferMatrix n z x u * twistedTransferMatrix n z y u =
      twistedTransferMatrix n z y u * twistedTransferMatrix n z x u := by
  have hxy : x / y ≠ 0 := div_ne_zero hx hy
  have hconj := congrArg (fun M ↦ M * embedAB (kRMatrixInv (x / y)))
    (kMonodromyMatrix_rtt n x y hy u)
  have hid : embedAB (n := n) (kRMatrix (x / y)) * embedAB (n := n) (kRMatrixInv (x / y)) = 1 := by
    ext ⟨a, b, s⟩ ⟨a', b', s'⟩; by_cases hss : s = s'
    · subst hss
      have hp := congrFun (congrFun (kRMatrix_mul_kRMatrixInv (x / y) hxy) (a, b)) (a', b')
      simp only [embedAB, Matrix.of_apply, ↓reduceIte, Matrix.mul_apply, Fintype.sum_prod_type,
        Matrix.one_apply, Prod.mk.injEq, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ] at hp ⊢; simpa only [and_true] using hp
    · simp [embedAB, hss, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Matrix.mul_assoc (embedB _ * embedA _), hid, Matrix.mul_one,
    Matrix.mul_assoc (embedAB _)] at hconj
  have htr := congrArg (twistedPartialTrace z) hconj
  rwa [twistedPartialTrace_conj_kRMatrix z (x / y) hxy,
    (twistedPartialTrace_embed_mul n z x y u).1, (twistedPartialTrace_embed_mul n z x y u).2] at htr

end Papers.arxiv_2510_21653

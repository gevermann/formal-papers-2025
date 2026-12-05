module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mihai Prunescu, "Proof verification by polynomial fingerprinting", arXiv:2506.21114v5
(preliminary version published in EPTCS 427, 2025, pp. 33-43, DOI: 10.4204/EPTCS.427.3),
https://arxiv.org/abs/2506.21114.
Original paper copyright (c) 2025 Mihai Prunescu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Upper-Triangular Elementary Matrices over Multivariate Polynomials

This module formalizes Section 4 (*Matrices of multivariate polynomials*) of Mihai Prunescu,
*Proof verification by polynomial fingerprinting* (`arXiv:2506.21114v5`, `fingerprinting2.tex`),
defining the elementary $2 \times 2$ upper-triangular matrices
$$A(r) = \begin{pmatrix} r & 1 \\ 0 & 1 \end{pmatrix}$$
over any commutative ring $R$ (and in particular over multivariate polynomial rings
$R[X_i : i \in \iota]$, including $\mathbb{Z}[x_1, x_2, \dots]$), together with the generic
four-variable matrices
$$M(k) = \begin{pmatrix} x_{4k+1} & x_{4k+2} \\ x_{4k+3} & x_{4k+4} \end{pmatrix},$$
and proving the unique factorization (free monoid) property for products of elementary matrices
associated to distinct indeterminates.

## Main declarations

- `Papers.arxiv_2506_21114.elemMatrix`: the elementary matrix
  $\begin{pmatrix} r & 1 \\ 0 & 1 \end{pmatrix} \in M_{2 \times 2}(R)$.
- `Papers.arxiv_2506_21114.elemMatrixVar`: the polynomial elementary matrix
  $A(X_i) \in M_{2 \times 2}(\mathrm{MvPolynomial}\,\iota\,R)$ (Definition 4.1).
- `Papers.arxiv_2506_21114.elemMatrixInv`, `Papers.arxiv_2506_21114.elemMatrixInvOf`: explicit
  inverse $\begin{pmatrix} r^{-1} & -r^{-1} \\ 0 & 1 \end{pmatrix}$ over a field or whenever $r$
  has a multiplicative inverse.
- `Papers.arxiv_2506_21114.elemMatrixProd`, `Papers.arxiv_2506_21114.elemMatrixUpperRight`:
  product $A(r_1) \cdots A(r_n)$ of a list of elementary matrices and its upper-right polynomial
  entry $P(r_1, \dots, r_n)$.
- `Papers.arxiv_2506_21114.elemMatrixVarProd_injective`,
  `Papers.arxiv_2506_21114.elemMatrixVarProd_injective_fin`,
  `Papers.arxiv_2506_21114.elemMatrixVarProd_length_eq`: Lemma 4.1,
  proving that $A(X_{i_1}) \cdots A(X_{i_n}) = A(X_{j_1}) \cdots A(X_{j_m})$ in
  $M_{2 \times 2}(R[X_i])$ implies $n = m$ and $i_t = j_t$ for all $t$ over any nontrivial
  commutative ring $R$ (including $\mathbb{Z}$).
- `Papers.arxiv_2506_21114.commutator_elemMatrix_mul`: exact commutator identity
  $(A(r)A(s) - A(s)A(r)) M =
    \begin{pmatrix} (r - s) M_{1,0} & (r - s) M_{1,1} \\ 0 & 0 \end{pmatrix}$
  for any $2 \times 2$ matrix $M$.
- `Papers.arxiv_2506_21114.fourVarMatrix`,
  `Papers.arxiv_2506_21114.fourVarMatrixProd_injective`:
  the motivating four-variable matrix family $M(k)$ and its unique product factorization.

## Source correspondence

- `fingerprinting2.tex`, Section 4 (*Matrices of multivariate polynomials*):
  - Motivating four-variable matrix property: `fourVarMatrix`,
    `fourVarMatrixProd_injective`.
  - Definition 4.1: `elemMatrix`, `elemMatrixVar`, `elemMatrixInv`.
  - Lemma 4.1: `elemMatrixVarProd_injective`, `elemMatrixVarProd_injective_fin`,
    `elemMatrixVarProd_length_eq`, `not_X_dvd_elemMatrixUpperRight_map_X`.
-/

@[expose] public section

namespace Papers.arxiv_2506_21114

open Matrix MvPolynomial

/-! ### 1. Elementary $2 \times 2$ Upper-Triangular Matrices -/

section ElementaryMatrix

variable {R : Type*} [CommRing R]

/-- The elementary $2 \times 2$ upper-triangular matrix
$\begin{pmatrix} r & 1 \\ 0 & 1 \end{pmatrix}$ over a commutative ring $R$. -/
def elemMatrix (r : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => r
    | ⟨0, _⟩, ⟨1, _⟩ => 1
    | ⟨1, _⟩, ⟨0, _⟩ => 0
    | ⟨1, _⟩, ⟨1, _⟩ => 1

/-- Definitional expansion of `elemMatrix`. -/
lemma elemMatrix_def (r : R) :
    elemMatrix r = Matrix.of fun i j ↦
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => r
      | ⟨0, _⟩, ⟨1, _⟩ => 1
      | ⟨1, _⟩, ⟨0, _⟩ => 0
      | ⟨1, _⟩, ⟨1, _⟩ => 1 := rfl

@[simp, grind =] lemma elemMatrix_zero_zero (r : R) : elemMatrix r 0 0 = r := rfl
@[simp, grind =] lemma elemMatrix_zero_one (r : R) : elemMatrix r 0 1 = 1 := rfl
@[simp, grind =] lemma elemMatrix_one_zero (r : R) : elemMatrix r 1 0 = 0 := rfl
@[simp, grind =] lemma elemMatrix_one_one (r : R) : elemMatrix r 1 1 = 1 := rfl

/-- The determinant of `elemMatrix r` is `r`. -/
@[simp, grind =] lemma det_elemMatrix (r : R) : (elemMatrix r).det = r := by
  simp [Matrix.det_fin_two]

/-- The map `r ↦ elemMatrix r` is injective. -/
lemma elemMatrix_injective : Function.Injective (elemMatrix (R := R)) := by
  intro r s h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 0 0) h
  simpa using h00

/-- Ring homomorphisms commute entrywise with `elemMatrix`. -/
@[simp, grind =] lemma map_elemMatrix {S : Type*} [CommRing S] (f : R →+* S) (r : R) :
    (elemMatrix r).map f = elemMatrix (f r) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Exact commutator identity for upper-triangular elementary matrices:
$$(A(r) A(s) - A(s) A(r)) M =
  \begin{pmatrix} (r - s) M_{1,0} & (r - s) M_{1,1} \\ 0 & 0 \end{pmatrix}.$$
In particular, $(A(r) A(s) - A(s) A(r))(M - N) = 0$ whenever $M_{1,0} = N_{1,0}$ and
$M_{1,1} = N_{1,1}$. -/
theorem commutator_elemMatrix_mul (r s : R) (M : Matrix (Fin 2) (Fin 2) R) :
    (elemMatrix r * elemMatrix s - elemMatrix s * elemMatrix r) * M =
      Matrix.of fun i j ↦
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => (r - s) * M 1 0
        | ⟨0, _⟩, ⟨1, _⟩ => (r - s) * M 1 1
        | ⟨1, _⟩, ⟨0, _⟩ => 0
        | ⟨1, _⟩, ⟨1, _⟩ => 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The explicit inverse matrix $\begin{pmatrix} u & -u \\ 0 & 1 \end{pmatrix}$ of `elemMatrix r`
whenever `u` is a multiplicative inverse of `r`. -/
def elemMatrixInvOf (u : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => u
    | ⟨0, _⟩, ⟨1, _⟩ => -u
    | ⟨1, _⟩, ⟨0, _⟩ => 0
    | ⟨1, _⟩, ⟨1, _⟩ => 1

/-- Definitional expansion of `elemMatrixInvOf`. -/
lemma elemMatrixInvOf_def (u : R) :
    elemMatrixInvOf u = Matrix.of fun i j ↦
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => u
      | ⟨0, _⟩, ⟨1, _⟩ => -u
      | ⟨1, _⟩, ⟨0, _⟩ => 0
      | ⟨1, _⟩, ⟨1, _⟩ => 1 := rfl

@[simp, grind =] lemma elemMatrixInvOf_zero_zero (u : R) : elemMatrixInvOf u 0 0 = u := rfl
@[simp, grind =] lemma elemMatrixInvOf_zero_one (u : R) : elemMatrixInvOf u 0 1 = -u := rfl
@[simp, grind =] lemma elemMatrixInvOf_one_zero (u : R) : elemMatrixInvOf u 1 0 = 0 := rfl
@[simp, grind =] lemma elemMatrixInvOf_one_one (u : R) : elemMatrixInvOf u 1 1 = 1 := rfl

/-- Left inverse identity: `elemMatrixInvOf u * elemMatrix r = 1` whenever `u * r = 1`. -/
lemma elemMatrixInvOf_mul_elemMatrix {r u : R} (h : u * r = 1) :
    elemMatrixInvOf u * elemMatrix r = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h]

/-- Right inverse identity: `elemMatrix r * elemMatrixInvOf u = 1` whenever `r * u = 1`. -/
lemma elemMatrix_mul_elemMatrixInvOf {r u : R} (h : r * u = 1) :
    elemMatrix r * elemMatrixInvOf u = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h]

/-- Product of a list of elementary matrices $A(r_1) \cdots A(r_n)$. -/
def elemMatrixProd (rs : List R) : Matrix (Fin 2) (Fin 2) R :=
  (rs.map elemMatrix).prod

/-- Definitional expansion of `elemMatrixProd`. -/
lemma elemMatrixProd_def (rs : List R) :
    elemMatrixProd rs = (rs.map elemMatrix).prod := rfl

@[simp, grind =] lemma elemMatrixProd_nil : elemMatrixProd ([] : List R) = 1 := rfl

@[simp, grind =] lemma elemMatrixProd_cons (r : R) (rs : List R) :
    elemMatrixProd (r :: rs) = elemMatrix r * elemMatrixProd rs := rfl

@[grind =] lemma elemMatrixProd_singleton (r : R) :
    elemMatrixProd [r] = elemMatrix r := by
  simp [elemMatrixProd_def]

@[simp, grind =] lemma elemMatrixProd_append (rs ss : List R) :
    elemMatrixProd (rs ++ ss) = elemMatrixProd rs * elemMatrixProd ss := by
  simp [elemMatrixProd_def]

/-- Ring homomorphisms commute entrywise with `elemMatrixProd`. -/
lemma map_elemMatrixProd {S : Type*} [CommRing S] (f : R →+* S) (rs : List R) :
    (elemMatrixProd rs).map f = elemMatrixProd (rs.map f) := by
  induction rs with
  | nil =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | cons r rs ih =>
    rw [elemMatrixProd_cons, List.map_cons, elemMatrixProd_cons,
      ← RingHom.mapMatrix_apply, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
      map_elemMatrix, ih]

/-- The upper-right entry polynomial $P(r_1, \dots, r_n)$ of the product $A(r_1) \cdots A(r_n)$,
defined recursively by $P([]) = 0$ and $P(r :: rs) = 1 + r \cdot P(rs)$ (so for
$rs = [r_1, \dots, r_n]$, $P(rs) = 1 + r_1 + r_1 r_2 + \dots + r_1 \cdots r_{n-1}$ when $n \ge 1$).
-/
def elemMatrixUpperRight : List R → R
  | [] => 0
  | r :: rs => 1 + r * elemMatrixUpperRight rs

/-- Definitional expansion of `elemMatrixUpperRight`. -/
lemma elemMatrixUpperRight_def (rs : List R) :
    elemMatrixUpperRight rs =
      match rs with
      | [] => 0
      | r :: rest => 1 + r * elemMatrixUpperRight rest := by
  cases rs <;> rfl

@[simp, grind =] lemma elemMatrixUpperRight_nil :
    elemMatrixUpperRight ([] : List R) = 0 := rfl

@[simp, grind =] lemma elemMatrixUpperRight_cons (r : R) (rs : List R) :
    elemMatrixUpperRight (r :: rs) = 1 + r * elemMatrixUpperRight rs := rfl

@[grind =] lemma elemMatrixUpperRight_singleton (r : R) :
    elemMatrixUpperRight [r] = 1 := by
  simp

/-- Closed-form matrix description of `elemMatrixProd rs`:
$$A(r_1) \cdots A(r_n) =
  \begin{pmatrix} r_1 \cdots r_n & P(r_1, \dots, r_n) \\ 0 & 1 \end{pmatrix}.$$ -/
theorem elemMatrixProd_eq (rs : List R) :
    elemMatrixProd rs = Matrix.of fun i j ↦
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => rs.prod
      | ⟨0, _⟩, ⟨1, _⟩ => elemMatrixUpperRight rs
      | ⟨1, _⟩, ⟨0, _⟩ => 0
      | ⟨1, _⟩, ⟨1, _⟩ => 1 := by
  induction rs with
  | nil =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | cons r rs ih =>
    rw [elemMatrixProd_cons, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

@[simp, grind =] lemma elemMatrixProd_zero_zero (rs : List R) :
    elemMatrixProd rs 0 0 = rs.prod := by
  rw [elemMatrixProd_eq]; rfl

@[simp, grind =] lemma elemMatrixProd_zero_one (rs : List R) :
    elemMatrixProd rs 0 1 = elemMatrixUpperRight rs := by
  rw [elemMatrixProd_eq]; rfl

@[simp, grind =] lemma elemMatrixProd_one_zero (rs : List R) :
    elemMatrixProd rs 1 0 = 0 := by
  rw [elemMatrixProd_eq]; rfl

@[simp, grind =] lemma elemMatrixProd_one_one (rs : List R) :
    elemMatrixProd rs 1 1 = 1 := by
  rw [elemMatrixProd_eq]; rfl

/-- Evaluating all entries at $1$ yields the upper-right entry equal to the list length $n$:
$$A(1)^n = \begin{pmatrix} 1 & n \\ 0 & 1 \end{pmatrix}.$$ -/
lemma elemMatrixUpperRight_replicate_one (n : ℕ) :
    elemMatrixUpperRight (List.replicate n (1 : R)) = (n : R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, elemMatrixUpperRight_cons, one_mul, ih, Nat.cast_succ, add_comm]

/-- Left cancellation of `elemMatrix r` for any non-zero-divisor `r` in a commutative ring `R`. -/
lemma elemMatrix_mul_left_cancel {r : R} (hr : ∀ a : R, r * a = 0 → a = 0)
    {M N : Matrix (Fin 2) (Fin 2) R} (h : elemMatrix r * M = elemMatrix r * N) : M = N := by
  have h10 : M 1 0 = N 1 0 := by
    have := congrArg (fun X : Matrix (Fin 2) (Fin 2) R ↦ X 1 0) h
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h11 : M 1 1 = N 1 1 := by
    have := congrArg (fun X : Matrix (Fin 2) (Fin 2) R ↦ X 1 1) h
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h00 : M 0 0 = N 0 0 := by
    have := congrArg (fun X : Matrix (Fin 2) (Fin 2) R ↦ X 0 0) h
    simp only [Matrix.mul_apply, Fin.sum_univ_two, elemMatrix_zero_zero, elemMatrix_zero_one,
      one_mul, h10] at this
    have hsub : r * (M 0 0 - N 0 0) = 0 := by
      rw [mul_sub, sub_eq_zero]
      exact add_right_cancel this
    exact sub_eq_zero.mp (hr _ hsub)
  have h01 : M 0 1 = N 0 1 := by
    have := congrArg (fun X : Matrix (Fin 2) (Fin 2) R ↦ X 0 1) h
    simp only [Matrix.mul_apply, Fin.sum_univ_two, elemMatrix_zero_zero, elemMatrix_zero_one,
      one_mul, h11] at this
    have hsub : r * (M 0 1 - N 0 1) = 0 := by
      rw [mul_sub, sub_eq_zero]
      exact add_right_cancel this
    exact sub_eq_zero.mp (hr _ hsub)
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

end ElementaryMatrix

section FieldInverse

variable {K : Type*} [Field K]

/-- The explicit inverse matrix
$A(r)^{-1} = \begin{pmatrix} r^{-1} & -r^{-1} \\ 0 & 1 \end{pmatrix}$ over a field $K$. -/
def elemMatrixInv (r : K) : Matrix (Fin 2) (Fin 2) K :=
  elemMatrixInvOf r⁻¹

/-- Definitional expansion of `elemMatrixInv`. -/
lemma elemMatrixInv_def (r : K) : elemMatrixInv r = elemMatrixInvOf r⁻¹ := rfl

@[simp, grind =] lemma elemMatrixInv_zero_zero (r : K) : elemMatrixInv r 0 0 = r⁻¹ := rfl
@[simp, grind =] lemma elemMatrixInv_zero_one (r : K) : elemMatrixInv r 0 1 = -r⁻¹ := rfl
@[simp, grind =] lemma elemMatrixInv_one_zero (r : K) : elemMatrixInv r 1 0 = 0 := rfl
@[simp, grind =] lemma elemMatrixInv_one_one (r : K) : elemMatrixInv r 1 1 = 1 := rfl

/-- Over a field $K$, `elemMatrixInv r * elemMatrix r = 1` for every `r ≠ 0`. -/
@[simp, grind =] lemma elemMatrixInv_mul_elemMatrix {r : K} (hr : r ≠ 0) :
    elemMatrixInv r * elemMatrix r = 1 :=
  elemMatrixInvOf_mul_elemMatrix (inv_mul_cancel₀ hr)

/-- Over a field $K$, `elemMatrix r * elemMatrixInv r = 1` for every `r ≠ 0`. -/
@[simp, grind =] lemma elemMatrix_mul_elemMatrixInv {r : K} (hr : r ≠ 0) :
    elemMatrix r * elemMatrixInv r = 1 :=
  elemMatrix_mul_elemMatrixInvOf (mul_inv_cancel₀ hr)

/-- Over a field $K$, `(elemMatrix r)⁻¹ = elemMatrixInv r` for every `r ≠ 0`. -/
lemma inv_elemMatrix {r : K} (hr : r ≠ 0) :
    (elemMatrix r)⁻¹ = elemMatrixInv r := by
  apply Matrix.inv_eq_left_inv
  exact elemMatrixInv_mul_elemMatrix hr

end FieldInverse

/-! ### 2. Polynomial Elementary Matrices and Unique Factorization (Lemma 4.1) -/

section PolynomialElementaryMatrix

variable {ι R : Type*} [CommRing R]

/-- The polynomial elementary matrix
$$A(X_i) = \begin{pmatrix} X_i & 1 \\ 0 & 1 \end{pmatrix}
  \in M_{2 \times 2}(R[X_i : i \in \iota])$$
associated with an indeterminate $i \in \iota$. -/
noncomputable def elemMatrixVar (i : ι) : Matrix (Fin 2) (Fin 2) (MvPolynomial ι R) :=
  elemMatrix (MvPolynomial.X i)

/-- Definitional expansion of `elemMatrixVar`. -/
lemma elemMatrixVar_def (i : ι) :
    elemMatrixVar (R := R) i = elemMatrix (MvPolynomial.X i) := rfl

@[simp, grind =] lemma elemMatrixVar_zero_zero (i : ι) :
    elemMatrixVar (R := R) i 0 0 = MvPolynomial.X i := rfl

@[simp, grind =] lemma elemMatrixVar_zero_one (i : ι) :
    elemMatrixVar (R := R) i 0 1 = 1 := rfl

@[simp, grind =] lemma elemMatrixVar_one_zero (i : ι) :
    elemMatrixVar (R := R) i 1 0 = 0 := rfl

@[simp, grind =] lemma elemMatrixVar_one_one (i : ι) :
    elemMatrixVar (R := R) i 1 1 = 1 := rfl

/-- Product of polynomial elementary matrices $A(X_{i_1}) \cdots A(X_{i_n})$ for a word
`w : List ι`. -/
noncomputable def elemMatrixVarProd (w : List ι) : Matrix (Fin 2) (Fin 2) (MvPolynomial ι R) :=
  elemMatrixProd (w.map MvPolynomial.X)

/-- Definitional expansion of `elemMatrixVarProd`. -/
lemma elemMatrixVarProd_def (w : List ι) :
    elemMatrixVarProd (R := R) w = elemMatrixProd (w.map MvPolynomial.X) := rfl

@[simp, grind =] lemma elemMatrixVarProd_nil :
    elemMatrixVarProd (ι := ι) (R := R) [] = 1 := rfl

@[simp, grind =] lemma elemMatrixVarProd_cons (i : ι) (w : List ι) :
    elemMatrixVarProd (R := R) (i :: w) = elemMatrixVar i * elemMatrixVarProd w := rfl

@[grind =] lemma elemMatrixVarProd_singleton (i : ι) :
    elemMatrixVarProd (R := R) [i] = elemMatrixVar i := by
  simp [elemMatrixVarProd_def, elemMatrixVar_def]

@[simp, grind =] lemma elemMatrixVarProd_append (u v : List ι) :
    elemMatrixVarProd (R := R) (u ++ v) = elemMatrixVarProd u * elemMatrixVarProd v := by
  simp [elemMatrixVarProd_def]

/-- Evaluating all polynomial indeterminates at $1 \in R$ maps `elemMatrixVarProd w` to
$\begin{pmatrix} 1 & |w| \\ 0 & 1 \end{pmatrix}$. -/
lemma map_eval_one_elemMatrixVarProd_zero_one (w : List ι) :
    MvPolynomial.eval (fun _ : ι ↦ (1 : R)) (elemMatrixVarProd (R := R) w 0 1) =
      (w.length : R) := by
  have hmap := map_elemMatrixProd (MvPolynomial.eval (fun _ : ι ↦ (1 : R))) (w.map MvPolynomial.X)
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 0 1) hmap
  simp only [Matrix.map_apply, elemMatrixProd_zero_one, List.map_map] at h01
  have hrepl : List.map (⇑(MvPolynomial.eval fun _ : ι ↦ (1 : R)) ∘ MvPolynomial.X) w =
      List.replicate w.length (1 : R) := by
    clear hmap h01
    induction w with
    | nil => rfl
    | cons a ws ih => simp [List.replicate_succ, ih]
  rw [elemMatrixVarProd_def, elemMatrixProd_zero_one, h01, hrepl,
    elemMatrixUpperRight_replicate_one]

/-- Over a characteristic-zero ring, equal products of polynomial elementary matrices must have the
same number of factors. -/
theorem elemMatrixVarProd_length_eq [CharZero R] {u v : List ι}
    (h : elemMatrixVarProd (R := R) u = elemMatrixVarProd (R := R) v) :
    u.length = v.length := by
  have h01 := congrArg (fun M ↦ MvPolynomial.eval (fun _ : ι ↦ (1 : R)) (M 0 1)) h
  rw [map_eval_one_elemMatrixVarProd_zero_one, map_eval_one_elemMatrixVarProd_zero_one] at h01
  exact Nat.cast_injective h01

/-- The constant term of `elemMatrixUpperRight ((i :: w).map X)` is `1` for every list `w`. -/
lemma constantCoeff_elemMatrixUpperRight_map_X {i : ι} (w : List ι) :
    MvPolynomial.constantCoeff
      (elemMatrixUpperRight ((i :: w).map MvPolynomial.X) : MvPolynomial ι R) = 1 := by
  simp [elemMatrixUpperRight_cons]

/-- For every word `w`, the coefficient of the single-variable monomial $X_j$ in
`elemMatrixUpperRight ((i :: w).map X)` is `1` if `w ≠ []` and `j = i`, and `0` otherwise. -/
lemma coeff_single_elemMatrixUpperRight_map_X [DecidableEq ι] (i j : ι) (w : List ι) :
    (elemMatrixUpperRight ((i :: w).map MvPolynomial.X) : MvPolynomial ι R).coeff
        (Finsupp.single j 1) =
      if w = [] then 0 else if j = i then 1 else 0 := by
  have hne0 : (0 : ι →₀ ℕ) ≠ Finsupp.single j 1 := by
    intro h
    have := congrArg (fun f : ι →₀ ℕ ↦ f j) h
    simp at this
  cases w with
  | nil =>
    simp [MvPolynomial.coeff_one, hne0]
  | cons k ws =>
    simp only [List.map_cons, elemMatrixUpperRight_cons, reduceCtorEq, ↓reduceIte]
    rw [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
    change (1 : MvPolynomial ι R).coeff (Finsupp.single j 1) +
      (MvPolynomial.X i * (1 + MvPolynomial.X k *
        elemMatrixUpperRight (ws.map MvPolynomial.X))).coeff (Finsupp.single j 1) =
      if j = i then 1 else 0
    rw [MvPolynomial.coeff_one, ite_eq_right_iff.mpr (fun h ↦ (hne0 h).elim), zero_add,
      MvPolynomial.coeff_X_mul']
    by_cases hji : j = i
    · subst hji
      simp only [Finsupp.mem_support_iff, Finsupp.single_eq_same, ne_eq, one_ne_zero,
        not_false_eq_true, ↓reduceIte, tsub_self]
      rw [← MvPolynomial.constantCoeff_eq]
      simp
    · simp [hji, Ne.symm hji]

/-- **Unique factorization of polynomial elementary matrix products** over any nontrivial
commutative ring `R` (including $\mathbb{Z}$ and every finite field $\mathbb{F}_p$): if
$A(X_{i_1}) \cdots A(X_{i_n}) = A(X_{j_1}) \cdots A(X_{j_m})$ in $M_{2 \times 2}(R[X_i])$,
then the words coincide (`u = v`, hence $n = m$ and $i_t = j_t$). -/
theorem elemMatrixVarProd_injective [Nontrivial R] :
    Function.Injective (elemMatrixVarProd (ι := ι) (R := R)) := by
  classical
  intro u
  induction u with
  | nil =>
    intro v h
    cases v with
    | nil => rfl
    | cons j vs =>
      exfalso
      have h01 := congrArg (fun M ↦ MvPolynomial.constantCoeff (M 0 1)) h
      simp only [elemMatrixVarProd_def, elemMatrixProd_zero_one, List.map_nil,
        elemMatrixUpperRight_nil, map_zero, constantCoeff_elemMatrixUpperRight_map_X] at h01
      exact zero_ne_one h01
  | cons i us ih =>
    intro v h
    cases v with
    | nil =>
      exfalso
      have h01 := congrArg (fun M ↦ MvPolynomial.constantCoeff (M 0 1)) h
      simp only [elemMatrixVarProd_def, elemMatrixProd_zero_one, List.map_nil,
        elemMatrixUpperRight_nil, map_zero, constantCoeff_elemMatrixUpperRight_map_X] at h01
      exact one_ne_zero h01
    | cons j vs =>
      cases us with
      | nil =>
        cases vs with
        | nil =>
          have h00 := congrArg (fun M ↦ M 0 0) h
          simp only [elemMatrixVarProd_singleton, elemMatrixVar_zero_zero] at h00
          exact congrArg List.singleton (MvPolynomial.X_injective h00)
        | cons k ws =>
          exfalso
          have h01 := congrArg (fun M ↦ (M 0 1).coeff (Finsupp.single j 1)) h
          simp only [elemMatrixVarProd_def, elemMatrixProd_zero_one] at h01
          rw [coeff_single_elemMatrixUpperRight_map_X, coeff_single_elemMatrixUpperRight_map_X]
            at h01
          simp only [↓reduceIte, reduceCtorEq] at h01
          exact zero_ne_one h01
      | cons k ws =>
        cases vs with
        | nil =>
          exfalso
          have h01 := congrArg (fun M ↦ (M 0 1).coeff (Finsupp.single i 1)) h
          simp only [elemMatrixVarProd_def, elemMatrixProd_zero_one] at h01
          rw [coeff_single_elemMatrixUpperRight_map_X, coeff_single_elemMatrixUpperRight_map_X]
            at h01
          simp only [↓reduceIte, reduceCtorEq] at h01
          exact one_ne_zero h01
        | cons l zs =>
          have hij : i = j := by
            have h01 := congrArg (fun M ↦ (M 0 1).coeff (Finsupp.single i 1)) h
            simp only [elemMatrixVarProd_def, elemMatrixProd_zero_one] at h01
            rw [coeff_single_elemMatrixUpperRight_map_X, coeff_single_elemMatrixUpperRight_map_X]
              at h01
            simp only [↓reduceIte, reduceCtorEq] at h01
            by_contra hne
            simp [hne] at h01
          subst hij
          have htail : elemMatrixVarProd (R := R) (k :: ws) =
              elemMatrixVarProd (R := R) (l :: zs) := by
            apply elemMatrix_mul_left_cancel (r := MvPolynomial.X i)
            · intro p hp
              ext m
              have hm := congrArg (fun q : MvPolynomial ι R ↦ q.coeff (Finsupp.single i 1 + m)) hp
              simpa [MvPolynomial.coeff_X_mul] using hm
            · simpa [elemMatrixVarProd_cons, elemMatrixVar_def] using h
          exact congrArg (List.cons i) (ih htail)

/-- Explicit `Fin`-indexed unique factorization of polynomial elementary matrix products over
$\mathbb{Z}$: for any variable index type $\iota$, if
$A(X_{i_1}) \cdots A(X_{i_n}) = A(X_{j_1}) \cdots A(X_{j_m})$ in $M_{2 \times 2}(\mathbb{Z}[X_i])$,
then $n = m$ and $i_t = j_t$ for all $t$. -/
theorem elemMatrixVarProd_injective_fin {n m : ℕ} {i : Fin n → ι} {j : Fin m → ι}
    (h : elemMatrixVarProd (R := ℤ) (List.ofFn i) = elemMatrixVarProd (R := ℤ) (List.ofFn j)) :
    ∃ hnm : n = m, ∀ t : Fin n, i t = j (t.cast hnm) := by
  have heq : List.ofFn i = List.ofFn j := elemMatrixVarProd_injective h
  have hnm : n = m := by
    have := congrArg List.length heq
    simpa using this
  refine ⟨hnm, fun t ↦ ?_⟩
  subst hnm
  exact congrFun (List.ofFn_injective heq) t

/-- No indeterminate $X_t$ divides the upper-right polynomial entry
$P(X_{i_1}, \dots, X_{i_n})$ of a nonempty product $A(X_{i_1}) \cdots A(X_{i_n})$ over a nontrivial
commutative ring $R$. -/
lemma not_X_dvd_elemMatrixUpperRight_map_X [Nontrivial R] {i : ι} (w : List ι) (t : ι) :
    ¬ MvPolynomial.X t ∣
      (elemMatrixUpperRight ((i :: w).map MvPolynomial.X) : MvPolynomial ι R) := by
  rintro ⟨q, hq⟩
  have hc := congrArg MvPolynomial.constantCoeff hq
  rw [constantCoeff_elemMatrixUpperRight_map_X, map_mul, MvPolynomial.constantCoeff_X, zero_mul]
    at hc
  exact one_ne_zero hc

end PolynomialElementaryMatrix

/-! ### 3. Motivating Four-Variable Elementary Matrices -/

section FourVarMatrix

variable {R : Type*} [CommRing R]

/-- The four-variable $2 \times 2$ polynomial matrix
$$A_4(k) = \begin{pmatrix} x_{4k+1} & x_{4k+2} \\ x_{4k+3} & x_{4k+4} \end{pmatrix}$$
over $R[x_n : n \in \mathbb{N}]$. -/
noncomputable def fourVarMatrix (k : ℕ) : Matrix (Fin 2) (Fin 2) (MvPolynomial ℕ R) :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => MvPolynomial.X (4 * k + 1)
    | ⟨0, _⟩, ⟨1, _⟩ => MvPolynomial.X (4 * k + 2)
    | ⟨1, _⟩, ⟨0, _⟩ => MvPolynomial.X (4 * k + 3)
    | ⟨1, _⟩, ⟨1, _⟩ => MvPolynomial.X (4 * k + 4)

/-- Definitional expansion of `fourVarMatrix`. -/
lemma fourVarMatrix_def (k : ℕ) :
    fourVarMatrix (R := R) k = Matrix.of fun i j ↦
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => MvPolynomial.X (4 * k + 1)
      | ⟨0, _⟩, ⟨1, _⟩ => MvPolynomial.X (4 * k + 2)
      | ⟨1, _⟩, ⟨0, _⟩ => MvPolynomial.X (4 * k + 3)
      | ⟨1, _⟩, ⟨1, _⟩ => MvPolynomial.X (4 * k + 4) := rfl

/-- Product of four-variable matrices $A_4(k_1) \cdots A_4(k_n)$. -/
noncomputable def fourVarMatrixProd (ks : List ℕ) : Matrix (Fin 2) (Fin 2) (MvPolynomial ℕ R) :=
  (ks.map fourVarMatrix).prod

/-- Definitional expansion of `fourVarMatrixProd`. -/
lemma fourVarMatrixProd_def (ks : List ℕ) :
    fourVarMatrixProd (R := R) ks = (ks.map fourVarMatrix).prod := rfl

/-- Specialization homomorphism sending $x_{4k+1} \mapsto x_k$, $x_{4k+2} \mapsto 1$,
$x_{4k+3} \mapsto 0$, $x_{4k+4} \mapsto 1$, which maps `fourVarMatrix k` to `elemMatrixVar k`. -/
noncomputable def fourVarToElemHom : MvPolynomial ℕ R →+* MvPolynomial ℕ R :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun n ↦
    if n = 0 then 0
    else match (n - 1) % 4 with
      | 0 => MvPolynomial.X ((n - 1) / 4)
      | 1 => 1
      | 2 => 0
      | _ => 1

/-- `fourVarToElemHom` maps each four-variable matrix `fourVarMatrix k` to `elemMatrixVar k`. -/
@[simp, grind =] lemma map_fourVarToElemHom_fourVarMatrix (k : ℕ) :
    (fourVarMatrix (R := R) k).map fourVarToElemHom = elemMatrixVar k := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fourVarMatrix_def, fourVarToElemHom]

/-- `fourVarToElemHom` maps a product `fourVarMatrixProd ks` to `elemMatrixVarProd ks`. -/
@[simp, grind =] lemma map_fourVarToElemHom_fourVarMatrixProd (ks : List ℕ) :
    (fourVarMatrixProd (R := R) ks).map fourVarToElemHom = elemMatrixVarProd ks := by
  induction ks with
  | nil =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [fourVarMatrixProd_def]
  | cons k ks ih =>
    rw [fourVarMatrixProd_def, List.map_cons, List.prod_cons, elemMatrixVarProd_cons,
      ← RingHom.mapMatrix_apply, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
      map_fourVarToElemHom_fourVarMatrix, ← fourVarMatrixProd_def, ih]

/-- **Unique product factorization for four-variable matrices**:
if $A_4(i_1) \cdots A_4(i_n) = A_4(j_1) \cdots A_4(j_m)$ over any nontrivial commutative ring $R$,
then the lists of indices coincide (`u = v`). -/
theorem fourVarMatrixProd_injective [Nontrivial R] :
    Function.Injective (fourVarMatrixProd (R := R)) := by
  intro u v h
  have h' : elemMatrixVarProd (R := R) u = elemMatrixVarProd (R := R) v := by
    rw [← map_fourVarToElemHom_fourVarMatrixProd, ← map_fourVarToElemHom_fourVarMatrixProd, h]
  exact elemMatrixVarProd_injective h'

end FourVarMatrix

end Papers.arxiv_2506_21114

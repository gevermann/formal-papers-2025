module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitalij A. Chatyrko, Alexandre Karassev,
   "Simple polynomial equations over $(2 \times 2)$-matrices", arXiv:2506.07689,
   https://arxiv.org/abs/2506.07689. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MkOfDetNeZero
import TauCeti.LinearAlgebra.Matrix.RationalCanonicalFormFinTwo

/-!
# Canonical Forms and Polynomial Evaluation on `2 × 2` Matrices

This module develops the `2 × 2` canonical matrix blocks, polynomial solution sets, similarity
classification over `ℝ` and `ℂ`, and canonical-block polynomial evaluation identities for
Vitalij A. Chatyrko and Alexandre Karassev, *"Simple polynomial equations over `(2 × 2)`-matrices"*
(`arXiv:2506.07689`, 2025-06-09), Sections 1–2.

## Main declarations

* `matTwo`, `ext_fin_two`, `sq_matTwo`, `sq_fin_two`: explicit `2 × 2` matrix constructor
  `Matrix.of ![![a, b], ![c, d]]` and entrywise algebra, determinant, trace, and squaring formulas.
* `diagTwo`, `jordanTwo`, `rotScaleTwo`, `complexDiagTwo`: the canonical `2 × 2` blocks
  $D(p, q)$, $J(p)$, $R(a, b)$, and $U(a, b)$ together with their power, trace, and determinant
  identities.
* `evalMonicMatrixPoly`, `matrixPolySolSet`, `scalarPolySolSet`,
  `aeval_monic_eq_pow_add_sum`, `evalMonicMatrixPoly_smul_one`, `matrixPolySolSet_smul_one`,
  `scalarPolySolSet_eq_matrixPolySolSet_of_monic`: monic matrix polynomial equations and their
  specialization to scalar-coefficient matrix polynomial equations via `Polynomial.aeval`.
* `isConj_iff_exists_gl_inv_mul_mul`, `equivalence_isConj`, `trace_eq_of_isConj_matrix`,
  `det_eq_of_isConj_matrix`, `isConj_smul_one_iff`, `isConj_diagTwo_swap`, `isConj_rotScaleTwo_neg`,
  `isConj_iff_trace_and_det_of_notMem_range_scalar`: matrix similarity via `IsConj` and its basic
  invariants, non-scalar trace/determinant criterion, and block symmetries.
* `exists_canonical_form_fin_two`, `exists_refined_canonical_form_fin_two`: every real `2 × 2`
  matrix is similar over `ℝ` to $D(p, q)$, $J(p)$, or $R(a, b)$ (and in refined form to $D(p, p)$,
  $J(p)$, $D(p, q)$ with $p < q$, or $R(a, b)$ with $0 < b$).
* `isConj_rotScaleTwo_iff_isConj_complexDiagTwo`: a real `2 × 2` matrix is similar over `ℝ` to
  $R(a, b)$ if and only if its complexification is similar over `ℂ` to $U(a, b)$.
* `aeval_diagTwo`, `aeval_jordanTwo`, `aeval_complexDiagTwo`, `diagTwo_mem_scalarPolySolSet_iff`,
  `jordanTwo_mem_scalarPolySolSet_iff`, `jordanTwo_mem_scalarPolySolSet_iff_eval_derivative`,
  `aeval_complexDiagTwo_eq_zero_iff`, `aeval_complexDiagTwo_eq_zero_iff_left`,
  `aeval_sub_I_mul_eq_star`: polynomial evaluation on $D(p, q)$, $J(p)$, and $U(a, b)$ and
  root-multiplicity characterizations.
* `aeval_eq_zero_of_isConj`, `aeval_eq_zero_iff_of_isConj`, `aeval_map_algebraMap_complex`,
  `mem_scalarPolySolSet_of_isConj`, `mem_scalarPolySolSet_of_isConj_complex`,
  `rotScaleTwo_mem_scalarPolySolSet_iff`, `rotScaleTwo_mem_scalarPolySolSet_iff_left`: invariance
  of polynomial vanishing under similarity over `ℝ` and `ℂ`, and complex-root characterization of
  solutions $R(a, b)$.

## Source correspondence

* Section 1, equations `(2)`–`(3)` (lines 98–124): `evalMonicMatrixPoly`, `matrixPolySolSet`,
  `scalarPolySolSet`, `aeval_monic_eq_pow_add_sum`, `evalMonicMatrixPoly_smul_one`,
  `matrixPolySolSet_smul_one`, `scalarPolySolSet_eq_matrixPolySolSet_of_monic`.
* Section 2, canonical blocks and similarity (lines 170–178): `matTwo`, `diagTwo`, `jordanTwo`,
  `rotScaleTwo`, `complexDiagTwo`, `isConj_iff_exists_gl_inv_mul_mul`, `equivalence_isConj`.
* Proposition 2.1 (`\label{auxprop_1}`, lines 181–185): `exists_canonical_form_fin_two`,
  `exists_refined_canonical_form_fin_two`.
* Proposition 2.2 (`\label{auxprop_3}`, line 188): `isConj_rotScaleTwo_iff_isConj_complexDiagTwo`.
* Lemma 2.3 (`\label{lem_1}`, lines 196–208): `aeval_diagTwo`, `aeval_jordanTwo`,
  `aeval_complexDiagTwo`, `diagTwo_mem_scalarPolySolSet_iff`, `jordanTwo_mem_scalarPolySolSet_iff`,
  `jordanTwo_mem_scalarPolySolSet_iff_eval_derivative`, `aeval_complexDiagTwo_eq_zero_iff`.
* Lemma 2.4 (`\label{lem_2}`, lines 212–215): `aeval_eq_zero_of_isConj`,
  `aeval_eq_zero_iff_of_isConj`, `mem_scalarPolySolSet_of_isConj_complex`,
  `rotScaleTwo_mem_scalarPolySolSet_iff`, `rotScaleTwo_mem_scalarPolySolSet_iff_left`.
* Section 4, squaring formula (line 294): `sq_matTwo`, `sq_fin_two`.
-/

@[expose] public section

namespace Papers.arxiv_2506_07689

/-! ### Explicit `2 × 2` matrices and canonical blocks -/

section MatTwo

/-- The `2 × 2` matrix with first row `(a, b)` and second row `(c, d)`. -/
def matTwo {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![a, b], ![c, d]]

/-- Unfolding identity for `matTwo`. -/
theorem matTwo_def {R : Type*} (a b c d : R) :
    matTwo a b c d = Matrix.of ![![a, b], ![c, d]] := rfl

@[simp, grind =]
theorem matTwo_zero_zero {R : Type*} (a b c d : R) : matTwo a b c d 0 0 = a := rfl

@[simp, grind =]
theorem matTwo_zero_one {R : Type*} (a b c d : R) : matTwo a b c d 0 1 = b := rfl

@[simp, grind =]
theorem matTwo_one_zero {R : Type*} (a b c d : R) : matTwo a b c d 1 0 = c := rfl

@[simp, grind =]
theorem matTwo_one_one {R : Type*} (a b c d : R) : matTwo a b c d 1 1 = d := rfl

/-- Two `2 × 2` matrices are equal when their four entries agree. -/
theorem ext_fin_two {R : Type*} {A B : Matrix (Fin 2) (Fin 2) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i <;> fin_cases j
  exacts [h00, h01, h10, h11]

/-- Every `2 × 2` matrix equals `matTwo` applied to its four entries. -/
theorem eq_matTwo_self {R : Type*} (A : Matrix (Fin 2) (Fin 2) R) :
    A = matTwo (A 0 0) (A 0 1) (A 1 0) (A 1 1) :=
  ext_fin_two rfl rfl rfl rfl

@[simp, grind =]
theorem matTwo_eq_iff {R : Type*} {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R} :
    matTwo a₁ b₁ c₁ d₁ = matTwo a₂ b₂ c₂ d₂ ↔
      a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ := by
  constructor
  · intro h
    exact ⟨congr_fun₂ h 0 0, congr_fun₂ h 0 1, congr_fun₂ h 1 0, congr_fun₂ h 1 1⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

@[simp, grind =]
theorem map_matTwo {R S : Type*} (f : R → S) (a b c d : R) :
    (matTwo a b c d).map f = matTwo (f a) (f b) (f c) (f d) :=
  ext_fin_two rfl rfl rfl rfl

/-- The `2 × 2` zero matrix written as `matTwo 0 0 0 0`. -/
theorem zero_eq_matTwo {R : Type*} [Zero R] :
    (0 : Matrix (Fin 2) (Fin 2) R) = matTwo 0 0 0 0 :=
  ext_fin_two rfl rfl rfl rfl

@[simp, grind =]
theorem matTwo_eq_zero_iff {R : Type*} [Zero R] {a b c d : R} :
    matTwo a b c d = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  rw [zero_eq_matTwo, matTwo_eq_iff]

/-- The `2 × 2` identity matrix written as `matTwo 1 0 0 1`. -/
theorem one_eq_matTwo {R : Type*} [Zero R] [One R] :
    (1 : Matrix (Fin 2) (Fin 2) R) = matTwo 1 0 0 1 :=
  ext_fin_two rfl rfl rfl rfl

@[simp, grind =]
theorem add_matTwo {R : Type*} [Add R] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) :
    matTwo a₁ b₁ c₁ d₁ + matTwo a₂ b₂ c₂ d₂ =
      matTwo (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) :=
  ext_fin_two rfl rfl rfl rfl

@[simp, grind =]
theorem neg_matTwo {R : Type*} [Neg R] (a b c d : R) :
    -matTwo a b c d = matTwo (-a) (-b) (-c) (-d) :=
  ext_fin_two rfl rfl rfl rfl

@[simp, grind =]
theorem sub_matTwo {R : Type*} [Sub R] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) :
    matTwo a₁ b₁ c₁ d₁ - matTwo a₂ b₂ c₂ d₂ =
      matTwo (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) (d₁ - d₂) :=
  ext_fin_two rfl rfl rfl rfl

@[simp, grind =]
theorem smul_matTwo {S R : Type*} [SMul S R] (r : S) (a b c d : R) :
    r • matTwo a b c d = matTwo (r • a) (r • b) (r • c) (r • d) :=
  ext_fin_two rfl rfl rfl rfl

@[simp, grind =]
theorem mul_matTwo {R : Type*} [Semiring R] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) :
    matTwo a₁ b₁ c₁ d₁ * matTwo a₂ b₂ c₂ d₂ =
      matTwo (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  apply ext_fin_two <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp, grind =]
theorem trace_matTwo {R : Type*} [AddCommMonoid R] (a b c d : R) :
    (matTwo a b c d).trace = a + d := by
  simp [Matrix.trace_fin_two]

@[simp, grind =]
theorem det_matTwo {R : Type*} [CommRing R] (a b c d : R) :
    (matTwo a b c d).det = a * d - b * c := by
  simp [Matrix.det_fin_two]

/-- Entrywise formula for the square of `matTwo a b c d` over a commutative semiring. -/
theorem sq_matTwo {R : Type*} [CommSemiring R] (a b c d : R) :
    matTwo a b c d ^ 2 =
      matTwo (a ^ 2 + b * c) (b * (a + d)) (c * (a + d)) (b * c + d ^ 2) := by
  rw [sq, mul_matTwo]
  apply ext_fin_two <;> simp <;> ring

/-- Entrywise formula for the square of any `2 × 2` matrix over a commutative semiring. -/
theorem sq_fin_two {R : Type*} [CommSemiring R] (X : Matrix (Fin 2) (Fin 2) R) :
    X ^ 2 =
      matTwo (X 0 0 ^ 2 + X 0 1 * X 1 0) (X 0 1 * (X 0 0 + X 1 1))
        (X 1 0 * (X 0 0 + X 1 1)) (X 0 1 * X 1 0 + X 1 1 ^ 2) := by
  conv_lhs => rw [eq_matTwo_self X]
  exact sq_matTwo (X 0 0) (X 0 1) (X 1 0) (X 1 1)

end MatTwo

section CanonicalBlocks

/-- The `2 × 2` diagonal matrix $D(p, q)$ with diagonal entries `p` and `q`. -/
def diagTwo {R : Type*} [Zero R] (p q : R) : Matrix (Fin 2) (Fin 2) R :=
  matTwo p 0 0 q

/-- Unfolding identity for `diagTwo`. -/
theorem diagTwo_def {R : Type*} [Zero R] (p q : R) :
    diagTwo p q = matTwo p 0 0 q := rfl

@[simp, grind =]
theorem diagTwo_zero_zero {R : Type*} [Zero R] (p q : R) : diagTwo p q 0 0 = p := rfl

@[simp, grind =]
theorem diagTwo_zero_one {R : Type*} [Zero R] (p q : R) : diagTwo p q 0 1 = 0 := rfl

@[simp, grind =]
theorem diagTwo_one_zero {R : Type*} [Zero R] (p q : R) : diagTwo p q 1 0 = 0 := rfl

@[simp, grind =]
theorem diagTwo_one_one {R : Type*} [Zero R] (p q : R) : diagTwo p q 1 1 = q := rfl

@[simp, grind =]
theorem diagTwo_eq_iff {R : Type*} [Zero R] {p₁ q₁ p₂ q₂ : R} :
    diagTwo p₁ q₁ = diagTwo p₂ q₂ ↔ p₁ = p₂ ∧ q₁ = q₂ := by
  simp [diagTwo_def]

@[simp, grind =]
theorem diagTwo_eq_zero_iff {R : Type*} [Zero R] {p q : R} :
    diagTwo p q = 0 ↔ p = 0 ∧ q = 0 := by
  simp [diagTwo_def]

/-- `diagTwo p q` agrees with `Matrix.diagonal ![p, q]`. -/
theorem diagTwo_eq_diagonal {R : Type*} [Zero R] (p q : R) :
    diagTwo p q = Matrix.diagonal ![p, q] :=
  ext_fin_two rfl rfl rfl rfl

/-- A diagonal matrix with equal diagonal entries `p` equals the scalar matrix `p • 1`. -/
theorem diagTwo_self_eq_smul_one {R : Type*} [Semiring R] (p : R) :
    diagTwo p p = p • (1 : Matrix (Fin 2) (Fin 2) R) := by
  rw [one_eq_matTwo, smul_matTwo, diagTwo_def]
  simp

@[simp, grind =]
theorem add_diagTwo {R : Type*} [AddZeroClass R] (p₁ q₁ p₂ q₂ : R) :
    diagTwo p₁ q₁ + diagTwo p₂ q₂ = diagTwo (p₁ + p₂) (q₁ + q₂) := by
  simp [diagTwo_def]

@[simp, grind =]
theorem sub_diagTwo {R : Type*} [AddGroup R] (p₁ q₁ p₂ q₂ : R) :
    diagTwo p₁ q₁ - diagTwo p₂ q₂ = diagTwo (p₁ - p₂) (q₁ - q₂) := by
  simp [diagTwo_def]

@[simp, grind =]
theorem smul_diagTwo {S R : Type*} [Zero R] [SMulZeroClass S R] (r : S) (p q : R) :
    r • diagTwo p q = diagTwo (r • p) (r • q) := by
  simp [diagTwo_def]

@[simp, grind =]
theorem mul_diagTwo {R : Type*} [Semiring R] (p₁ q₁ p₂ q₂ : R) :
    diagTwo p₁ q₁ * diagTwo p₂ q₂ = diagTwo (p₁ * p₂) (q₁ * q₂) := by
  simp [diagTwo_def]

@[simp, grind =]
theorem diagTwo_pow {R : Type*} [Semiring R] (p q : R) (m : ℕ) :
    diagTwo p q ^ m = diagTwo (p ^ m) (q ^ m) := by
  induction m with
  | zero => simp [diagTwo_def, one_eq_matTwo]
  | succ m ih => rw [pow_succ, ih, mul_diagTwo, pow_succ, pow_succ]

@[simp, grind =]
theorem trace_diagTwo {R : Type*} [AddCommMonoid R] (p q : R) :
    (diagTwo p q).trace = p + q := by
  simp [diagTwo_def]

@[simp, grind =]
theorem det_diagTwo {R : Type*} [CommRing R] (p q : R) :
    (diagTwo p q).det = p * q := by
  simp [diagTwo_def]

/-- The `2 × 2` upper-triangular Jordan block $J(p)$ with eigenvalue `p`. -/
def jordanTwo {R : Type*} [Zero R] [One R] (p : R) : Matrix (Fin 2) (Fin 2) R :=
  matTwo p 1 0 p

/-- Unfolding identity for `jordanTwo`. -/
theorem jordanTwo_def {R : Type*} [Zero R] [One R] (p : R) :
    jordanTwo p = matTwo p 1 0 p := rfl

@[simp, grind =]
theorem jordanTwo_zero_zero {R : Type*} [Zero R] [One R] (p : R) : jordanTwo p 0 0 = p := rfl

@[simp, grind =]
theorem jordanTwo_zero_one {R : Type*} [Zero R] [One R] (p : R) : jordanTwo p 0 1 = 1 := rfl

@[simp, grind =]
theorem jordanTwo_one_zero {R : Type*} [Zero R] [One R] (p : R) : jordanTwo p 1 0 = 0 := rfl

@[simp, grind =]
theorem jordanTwo_one_one {R : Type*} [Zero R] [One R] (p : R) : jordanTwo p 1 1 = p := rfl

@[simp, grind =]
theorem jordanTwo_eq_iff {R : Type*} [Zero R] [One R] {p q : R} :
    jordanTwo p = jordanTwo q ↔ p = q := by
  simp [jordanTwo_def]

@[simp, grind =]
theorem trace_jordanTwo {R : Type*} [AddCommMonoid R] [One R] (p : R) :
    (jordanTwo p).trace = p + p := by
  simp [jordanTwo_def]

@[simp, grind =]
theorem det_jordanTwo {R : Type*} [CommRing R] (p : R) :
    (jordanTwo p).det = p ^ 2 := by
  simp [jordanTwo_def, sq]

/-- Positive-exponent formula for powers of the Jordan block `jordanTwo p`. -/
theorem jordanTwo_pow_succ {R : Type*} [CommSemiring R] (p : R) (m : ℕ) :
    jordanTwo p ^ (m + 1) = matTwo (p ^ (m + 1)) ((m + 1 : ℕ) * p ^ m) 0 (p ^ (m + 1)) := by
  induction m with
  | zero => simp [jordanTwo_def]
  | succ m ih =>
    rw [pow_succ, ih, jordanTwo_def, mul_matTwo]
    apply ext_fin_two
    · simp [pow_succ]
    · simp only [matTwo_zero_one, mul_zero]
      push_cast
      ring
    · simp
    · simp [pow_succ]

/-- General power formula $J(p)^m = \begin{pmatrix} p^m & m p^{m-1} \\ 0 & p^m \end{pmatrix}$ for
all `m : ℕ`. -/
theorem jordanTwo_pow {R : Type*} [CommSemiring R] (p : R) (m : ℕ) :
    jordanTwo p ^ m = matTwo (p ^ m) ((m : R) * p ^ (m - 1)) 0 (p ^ m) := by
  rcases m with _ | m
  · simp [one_eq_matTwo]
  · simpa using jordanTwo_pow_succ p m

/-- The `2 × 2` rotation-scaling matrix $R(a, b)$ with first row `(a, b)` and second row
`(-b, a)`. -/
def rotScaleTwo {R : Type*} [Neg R] (a b : R) : Matrix (Fin 2) (Fin 2) R :=
  matTwo a b (-b) a

/-- Unfolding identity for `rotScaleTwo`. -/
theorem rotScaleTwo_def {R : Type*} [Neg R] (a b : R) :
    rotScaleTwo a b = matTwo a b (-b) a := rfl

@[simp, grind =]
theorem rotScaleTwo_zero_zero {R : Type*} [Neg R] (a b : R) : rotScaleTwo a b 0 0 = a := rfl

@[simp, grind =]
theorem rotScaleTwo_zero_one {R : Type*} [Neg R] (a b : R) : rotScaleTwo a b 0 1 = b := rfl

@[simp, grind =]
theorem rotScaleTwo_one_zero {R : Type*} [Neg R] (a b : R) : rotScaleTwo a b 1 0 = -b := rfl

@[simp, grind =]
theorem rotScaleTwo_one_one {R : Type*} [Neg R] (a b : R) : rotScaleTwo a b 1 1 = a := rfl

@[simp, grind =]
theorem rotScaleTwo_eq_iff {R : Type*} [InvolutiveNeg R] {a₁ b₁ a₂ b₂ : R} :
    rotScaleTwo a₁ b₁ = rotScaleTwo a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  rw [rotScaleTwo_def, rotScaleTwo_def, matTwo_eq_iff, neg_inj]
  tauto

@[simp, grind =]
theorem trace_rotScaleTwo {R : Type*} [AddCommMonoid R] [Neg R] (a b : R) :
    (rotScaleTwo a b).trace = a + a := by
  simp [rotScaleTwo_def]

@[simp, grind =]
theorem det_rotScaleTwo {R : Type*} [CommRing R] (a b : R) :
    (rotScaleTwo a b).det = a ^ 2 + b ^ 2 := by
  simp [rotScaleTwo_def]
  ring

/-- When `b = 0`, the rotation-scaling block `rotScaleTwo a 0` reduces to `diagTwo a a`. -/
theorem rotScaleTwo_zero_right {R : Type*} [AddGroup R] (a : R) :
    rotScaleTwo a 0 = diagTwo a a := by
  simp [rotScaleTwo_def, diagTwo_def]

/-- The `2 × 2` complex diagonal matrix $U(a, b) = D(a + ib, a - ib)$ for real `a` and `b`. -/
noncomputable def complexDiagTwo (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  diagTwo ((a : ℂ) + Complex.I * b) ((a : ℂ) - Complex.I * b)

/-- Unfolding identity for `complexDiagTwo`. -/
theorem complexDiagTwo_def (a b : ℝ) :
    complexDiagTwo a b = diagTwo ((a : ℂ) + Complex.I * b) ((a : ℂ) - Complex.I * b) := rfl

@[simp, grind =]
theorem complexDiagTwo_zero_zero (a b : ℝ) :
    complexDiagTwo a b 0 0 = (a : ℂ) + Complex.I * b := rfl

@[simp, grind =]
theorem complexDiagTwo_zero_one (a b : ℝ) : complexDiagTwo a b 0 1 = 0 := rfl

@[simp, grind =]
theorem complexDiagTwo_one_zero (a b : ℝ) : complexDiagTwo a b 1 0 = 0 := rfl

@[simp, grind =]
theorem complexDiagTwo_one_one (a b : ℝ) :
    complexDiagTwo a b 1 1 = (a : ℂ) - Complex.I * b := rfl

@[simp, grind =]
theorem trace_complexDiagTwo (a b : ℝ) :
    (complexDiagTwo a b).trace = 2 * (a : ℂ) := by
  rw [complexDiagTwo_def, trace_diagTwo]
  ring

@[simp, grind =]
theorem det_complexDiagTwo (a b : ℝ) :
    (complexDiagTwo a b).det = (a : ℂ) ^ 2 + (b : ℂ) ^ 2 := by
  rw [complexDiagTwo_def, det_diagTwo]
  linear_combination -(b : ℂ) ^ 2 * Complex.I_sq

/-- When `b = 0`, `complexDiagTwo a 0` reduces to `diagTwo (a : ℂ) (a : ℂ)`. -/
theorem complexDiagTwo_zero_right (a : ℝ) :
    complexDiagTwo a 0 = diagTwo (a : ℂ) (a : ℂ) := by
  simp [complexDiagTwo_def]

end CanonicalBlocks

/-! ### Monic matrix polynomials and scalar polynomial solution sets -/

section PolySolSets

/-- Evaluates the monic `2 × 2` matrix polynomial $F(X) = X^n + \sum_{i < n} A_i X^i$ at `X`. -/
def evalMonicMatrixPoly {R : Type*} [Semiring R] (n : ℕ)
    (A : Fin n → Matrix (Fin 2) (Fin 2) R) (X : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2) (Fin 2) R :=
  X ^ n + ∑ i : Fin n, A i * X ^ (i : ℕ)

/-- Unfolding identity for `evalMonicMatrixPoly`. -/
theorem evalMonicMatrixPoly_def {R : Type*} [Semiring R] (n : ℕ)
    (A : Fin n → Matrix (Fin 2) (Fin 2) R) (X : Matrix (Fin 2) (Fin 2) R) :
    evalMonicMatrixPoly n A X = X ^ n + ∑ i : Fin n, A i * X ^ (i : ℕ) := rfl

/-- The solution set $\{X \in M_2(R) \mid F(X) = 0\}$ of a monic matrix polynomial equation. -/
def matrixPolySolSet {R : Type*} [Semiring R] (n : ℕ)
    (A : Fin n → Matrix (Fin 2) (Fin 2) R) : Set (Matrix (Fin 2) (Fin 2) R) :=
  {X | evalMonicMatrixPoly n A X = 0}

/-- Unfolding identity for `matrixPolySolSet`. -/
theorem matrixPolySolSet_def {R : Type*} [Semiring R] (n : ℕ)
    (A : Fin n → Matrix (Fin 2) (Fin 2) R) :
    matrixPolySolSet n A = {X | evalMonicMatrixPoly n A X = 0} := rfl

@[simp, grind =]
theorem mem_matrixPolySolSet_iff {R : Type*} [Semiring R] {n : ℕ}
    {A : Fin n → Matrix (Fin 2) (Fin 2) R} {X : Matrix (Fin 2) (Fin 2) R} :
    X ∈ matrixPolySolSet n A ↔ evalMonicMatrixPoly n A X = 0 := Iff.rfl

/-- The solution set $S = \{X \in M_2(\mathbb{R}) \mid f(X) = 0\}$ of a scalar-coefficient real
polynomial equation over `2 × 2` real matrices. -/
def scalarPolySolSet (f : Polynomial ℝ) : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
  {X | Polynomial.aeval X f = 0}

/-- Unfolding identity for `scalarPolySolSet`. -/
theorem scalarPolySolSet_def (f : Polynomial ℝ) :
    scalarPolySolSet f = {X | Polynomial.aeval X f = 0} := rfl

@[simp, grind =]
theorem mem_scalarPolySolSet_iff {f : Polynomial ℝ} {X : Matrix (Fin 2) (Fin 2) ℝ} :
    X ∈ scalarPolySolSet f ↔ Polynomial.aeval X f = 0 := Iff.rfl

/-- Evaluating a monic polynomial `f` of degree `d = f.natDegree` at a `2 × 2` matrix `X` gives
`X ^ d + ∑ i ∈ Finset.range d, f.coeff i • X ^ i`. -/
theorem aeval_monic_eq_pow_add_sum {R : Type*} [CommSemiring R] {f : Polynomial R}
    (hf : f.Monic) (X : Matrix (Fin 2) (Fin 2) R) :
    Polynomial.aeval X f =
      X ^ f.natDegree + ∑ i ∈ Finset.range f.natDegree, f.coeff i • X ^ i := by
  conv_lhs => rw [hf.as_sum]
  simp [map_add, map_pow, map_sum, Algebra.smul_def]

/-- Specializing `evalMonicMatrixPoly` to scalar matrix coefficients `A_i = a_i • 1` agrees with
`Polynomial.aeval` of the scalar polynomial $X^n + \sum_{i < n} a_i X^i$. -/
theorem evalMonicMatrixPoly_smul_one {R : Type*} [CommSemiring R] (n : ℕ) (a : Fin n → R)
    (X : Matrix (Fin 2) (Fin 2) R) :
    evalMonicMatrixPoly n (fun i ↦ a i • (1 : Matrix (Fin 2) (Fin 2) R)) X =
      Polynomial.aeval X
        (Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)) := by
  simp [evalMonicMatrixPoly_def, map_add, map_pow, map_sum, Algebra.smul_def]

/-- For real scalar matrix coefficients `A_i = a_i • 1`, `matrixPolySolSet` coincides with
`scalarPolySolSet` of $X^n + \sum_{i < n} a_i X^i$. -/
theorem matrixPolySolSet_smul_one (n : ℕ) (a : Fin n → ℝ) :
    matrixPolySolSet n (fun i ↦ a i • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      scalarPolySolSet
        (Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)) := by
  ext X
  simp [evalMonicMatrixPoly_smul_one]

/-- For any monic real polynomial `f`, `scalarPolySolSet f` equals `matrixPolySolSet` for the
scalar matrix coefficients `i ↦ f.coeff i • 1`. -/
theorem scalarPolySolSet_eq_matrixPolySolSet_of_monic {f : Polynomial ℝ} (hf : f.Monic) :
    scalarPolySolSet f =
      matrixPolySolSet f.natDegree
        (fun i : Fin f.natDegree ↦ f.coeff i • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  ext X
  rw [mem_scalarPolySolSet_iff, mem_matrixPolySolSet_iff, aeval_monic_eq_pow_add_sum hf,
    evalMonicMatrixPoly_def, ← Fin.sum_univ_eq_sum_range]
  simp

end PolySolSets

/-! ### Similarity of `2 × 2` matrices and canonical forms -/

section Similarity

/-- Over a commutative ring, `IsConj B A` on `2 × 2` matrices holds if and only if there exists
`C : GL (Fin 2) R` such that `A = C⁻¹ * B * C`. -/
theorem isConj_iff_exists_gl_inv_mul_mul {R : Type*} [CommRing R]
    (A B : Matrix (Fin 2) (Fin 2) R) :
    IsConj B A ↔
      ∃ C : Matrix.GeneralLinearGroup (Fin 2) R,
        A = (C⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) * B * (C : Matrix (Fin 2) (Fin 2) R) := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c⁻¹, ?_⟩
    rw [inv_inv, hc.eq, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  · rintro ⟨C, rfl⟩
    refine ⟨C⁻¹, ?_⟩
    rw [SemiconjBy, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

/-- Similarity (`IsConj`) on `2 × 2` matrices is an equivalence relation. -/
theorem equivalence_isConj (R : Type*) [Semiring R] :
    Equivalence (@IsConj (Matrix (Fin 2) (Fin 2) R) _) :=
  ⟨IsConj.refl, IsConj.symm, IsConj.trans⟩

/-- Similar `2 × 2` matrices over a commutative ring have equal traces. -/
theorem trace_eq_of_isConj_matrix {R : Type*} [CommRing R]
    {A B : Matrix (Fin 2) (Fin 2) R} (h : IsConj A B) : A.trace = B.trace := by
  obtain ⟨C, rfl⟩ := (isConj_iff_exists_gl_inv_mul_mul B A).mp h
  exact (Matrix.trace_units_conj' C A).symm

/-- Similar `2 × 2` matrices over a commutative ring have equal determinants. -/
theorem det_eq_of_isConj_matrix {R : Type*} [CommRing R]
    {A B : Matrix (Fin 2) (Fin 2) R} (h : IsConj A B) : A.det = B.det := by
  obtain ⟨C, rfl⟩ := (isConj_iff_exists_gl_inv_mul_mul B A).mp h
  exact (Matrix.det_units_conj' C A).symm

/-- A `2 × 2` matrix is similar to the scalar matrix `r • 1` if and only if it equals `r • 1`. -/
@[scoped simp]
theorem isConj_smul_one_iff {R : Type*} [CommRing R] (r : R)
    (A : Matrix (Fin 2) (Fin 2) R) :
    IsConj (r • (1 : Matrix (Fin 2) (Fin 2) R)) A ↔ A = r • (1 : Matrix (Fin 2) (Fin 2) R) := by
  constructor
  · intro h
    obtain ⟨C, rfl⟩ := (isConj_iff_exists_gl_inv_mul_mul A (r • 1)).mp h
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Units.inv_mul]
  · rintro rfl
    exact IsConj.refl _

/-- Swapping the diagonal entries of `diagTwo` yields a similar `2 × 2` matrix. -/
theorem isConj_diagTwo_swap {R : Type*} [Semiring R] (p q : R) :
    IsConj (diagTwo q p) (diagTwo p q) := by
  let S : Matrix (Fin 2) (Fin 2) R := matTwo 0 1 1 0
  have hS : S * S = 1 := by simp [S, one_eq_matTwo]
  refine ⟨⟨S, S, hS, hS⟩, ?_⟩
  simp [SemiconjBy, S, diagTwo_def]

/-- Negating `b` in `rotScaleTwo a b` yields a similar `2 × 2` matrix. -/
theorem isConj_rotScaleTwo_neg {R : Type*} [Ring R] (a b : R) :
    IsConj (rotScaleTwo a (-b)) (rotScaleTwo a b) := by
  let T : Matrix (Fin 2) (Fin 2) R := matTwo 1 0 0 (-1)
  have hT : T * T = 1 := by simp [T, one_eq_matTwo]
  refine ⟨⟨T, T, hT, hT⟩, ?_⟩
  simp [SemiconjBy, T, rotScaleTwo_def]

/-- Over a field, any non-scalar `2 × 2` matrix is similar to the companion matrix of its
characteristic polynomial. -/
private theorem isConj_companionFinTwo_of_notMem_range_scalar {F : Type*} [Field F]
    {M : Matrix (Fin 2) (Fin 2) F} (hM : M ∉ Set.range (Matrix.scalar (Fin 2))) :
    IsConj (TauCeti.companionFinTwo M.trace M.det) M := by
  obtain ⟨P, hP, hMP⟩ := TauCeti.exists_det_ne_zero_mul_eq_mul_companionFinTwo hM
  exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero P hP, hMP.symm⟩

/-- Over a field, two non-scalar `2 × 2` matrices are similar if and only if they have the same
trace and determinant. -/
theorem isConj_iff_trace_and_det_of_notMem_range_scalar {F : Type*} [Field F]
    {A B : Matrix (Fin 2) (Fin 2) F}
    (hA : A ∉ Set.range (Matrix.scalar (Fin 2)))
    (hB : B ∉ Set.range (Matrix.scalar (Fin 2))) :
    IsConj A B ↔ A.trace = B.trace ∧ A.det = B.det := by
  refine ⟨fun h ↦ ⟨trace_eq_of_isConj_matrix h, det_eq_of_isConj_matrix h⟩, fun ⟨ht, hd⟩ ↦ ?_⟩
  have h1 := isConj_companionFinTwo_of_notMem_range_scalar hA
  have h2 := isConj_companionFinTwo_of_notMem_range_scalar hB
  rw [ht, hd] at h1
  exact h1.symm.trans h2

/-- Being a scalar `2 × 2` matrix is invariant under similarity. -/
private theorem notMem_range_scalar_of_isConj {R : Type*} [CommRing R]
    {A B : Matrix (Fin 2) (Fin 2) R}
    (hA : A ∉ Set.range (Matrix.scalar (Fin 2))) (h : IsConj A B) :
    B ∉ Set.range (Matrix.scalar (Fin 2)) := by
  rintro ⟨r, hr⟩
  have hscalar : r • (1 : Matrix (Fin 2) (Fin 2) R) = B := by
    rw [← hr]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]
  have hBA : A = r • (1 : Matrix (Fin 2) (Fin 2) R) :=
    (isConj_smul_one_iff r A).mp (hscalar ▸ h.symm)
  refine hA ⟨r, ?_⟩
  rw [hBA]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]

/-- Refined real `2 × 2` similarity normal form: every `A : Matrix (Fin 2) (Fin 2) ℝ` is similar
over `ℝ` to `diagTwo p p`, `jordanTwo p`, `diagTwo p q` with `p < q`, or `rotScaleTwo a b` with
`0 < b`. -/
theorem exists_refined_canonical_form_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (∃ p : ℝ, IsConj (diagTwo p p) A) ∨
      (∃ p : ℝ, IsConj (jordanTwo p) A) ∨
      (∃ p q : ℝ, p < q ∧ IsConj (diagTwo p q) A) ∨
      (∃ a b : ℝ, 0 < b ∧ IsConj (rotScaleTwo a b) A) := by
  by_cases hsc : A ∈ Set.range (Matrix.scalar (Fin 2))
  · obtain ⟨p, hp⟩ := hsc
    refine Or.inl ⟨p, ?_⟩
    have hdiag : diagTwo p p = A := by
      rw [← hp, diagTwo_def]
      apply ext_fin_two <;> simp [Matrix.scalar_apply]
    exact hdiag ▸ IsConj.refl A
  · set Δ : ℝ := A.trace ^ 2 - 4 * A.det
    rcases lt_trichotomy Δ 0 with hneg | hzero | hpos
    · let a : ℝ := A.trace / 2
      let b : ℝ := Real.sqrt (-Δ) / 2
      have hsqrt_pos : 0 < Real.sqrt (-Δ) := Real.sqrt_pos.mpr (by linarith)
      have hb_pos : 0 < b := by positivity
      have hrot_ns : rotScaleTwo a b ∉ Set.range (Matrix.scalar (Fin 2)) := by
        rw [TauCeti.mem_range_scalar_fin_two_iff]
        rintro ⟨h01, -, -⟩
        exact hb_pos.ne' h01
      have hsq : Real.sqrt (-Δ) ^ 2 = -Δ := Real.sq_sqrt (by linarith)
      have hconj : IsConj (rotScaleTwo a b) A :=
        (isConj_iff_trace_and_det_of_notMem_range_scalar hrot_ns hsc).mpr
          ⟨by simp only [trace_rotScaleTwo]; dsimp only [a]; ring, by
            rw [det_rotScaleTwo]
            dsimp only [a, b]
            linear_combination hsq / 4⟩
      exact Or.inr (Or.inr (Or.inr ⟨a, b, hb_pos, hconj⟩))
    · let p : ℝ := A.trace / 2
      have hjord_ns : jordanTwo p ∉ Set.range (Matrix.scalar (Fin 2)) := by
        rw [TauCeti.mem_range_scalar_fin_two_iff]
        rintro ⟨h01, -, -⟩
        norm_num at h01
      have hconj : IsConj (jordanTwo p) A :=
        (isConj_iff_trace_and_det_of_notMem_range_scalar hjord_ns hsc).mpr
          ⟨by simp only [trace_jordanTwo]; dsimp only [p]; ring, by
            rw [det_jordanTwo]
            dsimp only [p]
            linear_combination hzero / 4⟩
      exact Or.inr (Or.inl ⟨p, hconj⟩)
    · let s : ℝ := Real.sqrt Δ
      let p : ℝ := (A.trace - s) / 2
      let q : ℝ := (A.trace + s) / 2
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
      have hpq : p < q := by dsimp only [p, q]; linarith
      have hdiag_ns : diagTwo p q ∉ Set.range (Matrix.scalar (Fin 2)) := by
        rw [TauCeti.mem_range_scalar_fin_two_iff]
        rintro ⟨-, -, h00⟩
        exact hpq.ne h00
      have hsq : s ^ 2 = Δ := Real.sq_sqrt hpos.le
      have hconj : IsConj (diagTwo p q) A :=
        (isConj_iff_trace_and_det_of_notMem_range_scalar hdiag_ns hsc).mpr
          ⟨by simp only [trace_diagTwo]; dsimp only [p, q]; ring, by
            rw [det_diagTwo]
            dsimp only [p, q]
            linear_combination -hsq / 4⟩
      exact Or.inr (Or.inr (Or.inl ⟨p, q, hpq, hconj⟩))

/-- Every real `2 × 2` matrix is similar via some `C : GL (Fin 2) ℝ` to `diagTwo p q`,
`jordanTwo p`, or `rotScaleTwo a b` with `a ^ 2 + b ^ 2 ≠ 0`. -/
theorem exists_canonical_form_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ C : Matrix.GeneralLinearGroup (Fin 2) ℝ,
      (∃ p q : ℝ,
        A = (C⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℝ) * diagTwo p q *
          (C : Matrix (Fin 2) (Fin 2) ℝ)) ∨
      (∃ p : ℝ,
        A = (C⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℝ) * jordanTwo p *
          (C : Matrix (Fin 2) (Fin 2) ℝ)) ∨
      (∃ a b : ℝ, a ^ 2 + b ^ 2 ≠ 0 ∧
        A = (C⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℝ) * rotScaleTwo a b *
          (C : Matrix (Fin 2) (Fin 2) ℝ)) := by
  rcases exists_refined_canonical_form_fin_two A with
    ⟨p, h⟩ | ⟨p, h⟩ | ⟨p, q, _, h⟩ | ⟨a, b, hb, h⟩
  · obtain ⟨C, hC⟩ := (isConj_iff_exists_gl_inv_mul_mul A (diagTwo p p)).mp h
    exact ⟨C, Or.inl ⟨p, p, hC⟩⟩
  · obtain ⟨C, hC⟩ := (isConj_iff_exists_gl_inv_mul_mul A (jordanTwo p)).mp h
    exact ⟨C, Or.inr (Or.inl ⟨p, hC⟩)⟩
  · obtain ⟨C, hC⟩ := (isConj_iff_exists_gl_inv_mul_mul A (diagTwo p q)).mp h
    exact ⟨C, Or.inl ⟨p, q, hC⟩⟩
  · obtain ⟨C, hC⟩ := (isConj_iff_exists_gl_inv_mul_mul A (rotScaleTwo a b)).mp h
    have hab : a ^ 2 + b ^ 2 ≠ 0 := by positivity
    exact ⟨C, Or.inr (Or.inr ⟨a, b, hab, hC⟩)⟩

/-- A real `2 × 2` matrix is scalar if and only if its complexification is scalar. -/
private theorem map_complex_mem_range_scalar_iff (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A.map (algebraMap ℝ ℂ) ∈ Set.range (Matrix.scalar (Fin 2)) ↔
      A ∈ Set.range (Matrix.scalar (Fin 2)) := by
  rw [TauCeti.mem_range_scalar_fin_two_iff, TauCeti.mem_range_scalar_fin_two_iff]
  simp [Complex.ofReal_inj]

/-- A real `2 × 2` matrix `A` is similar over `ℝ` to `rotScaleTwo a b` if and only if its
complexification `A.map (algebraMap ℝ ℂ)` is similar over `ℂ` to `complexDiagTwo a b`. -/
theorem isConj_rotScaleTwo_iff_isConj_complexDiagTwo
    (A : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ) :
    IsConj (rotScaleTwo a b) A ↔
      IsConj (complexDiagTwo a b) (A.map (algebraMap ℝ ℂ)) := by
  by_cases hb : b = 0
  · subst hb
    rw [rotScaleTwo_zero_right, complexDiagTwo_zero_right, diagTwo_self_eq_smul_one,
      diagTwo_self_eq_smul_one, isConj_smul_one_iff, isConj_smul_one_iff]
    constructor
    · rintro rfl
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    · intro h
      apply ext_fin_two
      · exact Complex.ofReal_injective (by simpa using congr_fun₂ h 0 0)
      · exact Complex.ofReal_injective (by simpa using congr_fun₂ h 0 1)
      · exact Complex.ofReal_injective (by simpa using congr_fun₂ h 1 0)
      · exact Complex.ofReal_injective (by simpa using congr_fun₂ h 1 1)
  · have hrot_ns : rotScaleTwo a b ∉ Set.range (Matrix.scalar (Fin 2)) := by
      rw [TauCeti.mem_range_scalar_fin_two_iff]
      rintro ⟨h01, -, -⟩
      exact hb h01
    have hcd_ns : complexDiagTwo a b ∉ Set.range (Matrix.scalar (Fin 2)) := by
      rw [TauCeti.mem_range_scalar_fin_two_iff]
      rintro ⟨-, -, h00⟩
      simp only [complexDiagTwo_zero_zero, complexDiagTwo_one_one] at h00
      have h2 : (2 : ℂ) * Complex.I * (b : ℂ) = 0 := by linear_combination h00
      rcases mul_eq_zero.mp h2 with h2I | hbC
      · rcases mul_eq_zero.mp h2I with h20 | hI0
        · norm_num at h20
        · exact Complex.I_ne_zero hI0
      · exact hb (Complex.ofReal_eq_zero.mp hbC)
    constructor
    · intro h
      have hA_ns : A ∉ Set.range (Matrix.scalar (Fin 2)) :=
        notMem_range_scalar_of_isConj hrot_ns h
      have hAC_ns : A.map (algebraMap ℝ ℂ) ∉ Set.range (Matrix.scalar (Fin 2)) :=
        mt (map_complex_mem_range_scalar_iff A).mp hA_ns
      obtain ⟨htr, hdet⟩ :=
        (isConj_iff_trace_and_det_of_notMem_range_scalar hrot_ns hA_ns).mp h
      rw [trace_rotScaleTwo] at htr
      rw [det_rotScaleTwo] at hdet
      refine (isConj_iff_trace_and_det_of_notMem_range_scalar hcd_ns hAC_ns).mpr ⟨?_, ?_⟩
      · rw [trace_complexDiagTwo, Matrix.trace_fin_two, Matrix.map_apply, Matrix.map_apply]
        have htr' : A 0 0 + A 1 1 = a + a := by simpa [Matrix.trace_fin_two] using htr.symm
        have htrC := congrArg (algebraMap ℝ ℂ) htr'
        simp only [Complex.coe_algebraMap, Complex.ofReal_add] at htrC
        simp only [Complex.coe_algebraMap]
        linear_combination -htrC
      · rw [det_complexDiagTwo, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← hdet]
        simp
    · intro h
      have hAC_ns : A.map (algebraMap ℝ ℂ) ∉ Set.range (Matrix.scalar (Fin 2)) :=
        notMem_range_scalar_of_isConj hcd_ns h
      have hA_ns : A ∉ Set.range (Matrix.scalar (Fin 2)) :=
        mt (map_complex_mem_range_scalar_iff A).mpr hAC_ns
      obtain ⟨htr, hdet⟩ :=
        (isConj_iff_trace_and_det_of_notMem_range_scalar hcd_ns hAC_ns).mp h
      refine (isConj_iff_trace_and_det_of_notMem_range_scalar hrot_ns hA_ns).mpr ⟨?_, ?_⟩
      · apply Complex.ofReal_injective
        rw [trace_rotScaleTwo, Matrix.trace_fin_two]
        simp only [Complex.ofReal_add]
        rw [trace_complexDiagTwo, Matrix.trace_fin_two] at htr
        simpa [Complex.coe_algebraMap, two_mul] using htr
      · apply Complex.ofReal_injective
        rw [det_rotScaleTwo]
        rw [det_complexDiagTwo, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hdet
        simpa [Complex.coe_algebraMap] using hdet

end Similarity

/-! ### Polynomial evaluation on canonical blocks and similarity invariance -/

section PolyEval

/-- Polynomial evaluation on a `2 × 2` diagonal matrix over any algebra acts entrywise on the
diagonal. -/
private theorem aeval_diagTwo_algebra {R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] (f : Polynomial R) (p q : S) :
    Polynomial.aeval (diagTwo p q) f = diagTwo (Polynomial.aeval p f) (Polynomial.aeval q f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, map_add, map_add, hf, hg, add_diagTwo]
  | monomial n r =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
      diagTwo_pow, ← Algebra.smul_def r (diagTwo (p ^ n) (q ^ n)), smul_diagTwo,
      Algebra.smul_def, Algebra.smul_def]

/-- Evaluating a real polynomial `f` at `diagTwo p q` produces `diagTwo (f.eval p) (f.eval q)`. -/
@[simp, grind =]
theorem aeval_diagTwo (f : Polynomial ℝ) (p q : ℝ) :
    Polynomial.aeval (diagTwo p q) f = diagTwo (f.eval p) (f.eval q) := by
  simpa using aeval_diagTwo_algebra f p q

/-- Evaluating a real polynomial `f` at the Jordan block `jordanTwo p` yields
`matTwo (f.eval p) (f.derivative.eval p) 0 (f.eval p)`. -/
@[simp, grind =]
theorem aeval_jordanTwo (f : Polynomial ℝ) (p : ℝ) :
    Polynomial.aeval (jordanTwo p) f = matTwo (f.eval p) (f.derivative.eval p) 0 (f.eval p) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, hf, hg, Polynomial.derivative_add, Polynomial.eval_add, Polynomial.eval_add,
      add_matTwo, add_zero]
  | monomial n a =>
    rcases n with _ | m
    · rw [Polynomial.aeval_monomial, pow_zero, mul_one, Algebra.algebraMap_eq_smul_one,
        one_eq_matTwo, smul_matTwo]
      simp
    · rw [Polynomial.aeval_monomial, jordanTwo_pow_succ,
        ← Algebra.smul_def a (matTwo _ _ _ _), smul_matTwo,
        Polynomial.eval_monomial, Polynomial.derivative_monomial, Polynomial.eval_monomial]
      apply ext_fin_two
      · simp [smul_eq_mul]
      · simp only [matTwo_zero_one, smul_eq_mul]
        push_cast
        ring
      · simp
      · simp [smul_eq_mul]

/-- Evaluating a real polynomial `f` at `complexDiagTwo a b` evaluates `f` at `a + ib` and
`a - ib` along the diagonal. -/
@[simp, grind =]
theorem aeval_complexDiagTwo (f : Polynomial ℝ) (a b : ℝ) :
    Polynomial.aeval (complexDiagTwo a b) f =
      diagTwo (Polynomial.aeval ((a : ℂ) + Complex.I * b) f)
        (Polynomial.aeval ((a : ℂ) - Complex.I * b) f) :=
  aeval_diagTwo_algebra f ((a : ℂ) + Complex.I * b) ((a : ℂ) - Complex.I * b)

/-- `diagTwo p q` solves `f(X) = 0` if and only if both `p` and `q` are real roots of `f`. -/
@[grind =]
theorem diagTwo_mem_scalarPolySolSet_iff (f : Polynomial ℝ) (p q : ℝ) :
    diagTwo p q ∈ scalarPolySolSet f ↔ f.eval p = 0 ∧ f.eval q = 0 := by
  simp

/-- `jordanTwo p` solves `f(X) = 0` if and only if both `f` and `f.derivative` vanish at `p`. -/
@[grind =]
theorem jordanTwo_mem_scalarPolySolSet_iff_eval_derivative (f : Polynomial ℝ) (p : ℝ) :
    jordanTwo p ∈ scalarPolySolSet f ↔ f.eval p = 0 ∧ f.derivative.eval p = 0 := by
  rw [mem_scalarPolySolSet_iff, aeval_jordanTwo, matTwo_eq_zero_iff]
  tauto

/-- For a nonzero real polynomial `f`, `jordanTwo p` solves `f(X) = 0` if and only if `p` is a
root of `f` of multiplicity at least `2`. -/
theorem jordanTwo_mem_scalarPolySolSet_iff {f : Polynomial ℝ} (hf : f ≠ 0) (p : ℝ) :
    jordanTwo p ∈ scalarPolySolSet f ↔ 2 ≤ f.rootMultiplicity p := by
  rw [jordanTwo_mem_scalarPolySolSet_iff_eval_derivative,
    show (2 ≤ f.rootMultiplicity p) ↔ 1 < f.rootMultiplicity p by omega,
    Polynomial.one_lt_rootMultiplicity_iff_isRoot hf, Polynomial.IsRoot, Polynomial.IsRoot]

/-- For a real polynomial `f`, evaluation at `a - ib` is the complex conjugate (`star`) of
evaluation at `a + ib`. -/
theorem aeval_sub_I_mul_eq_star (f : Polynomial ℝ) (a b : ℝ) :
    Polynomial.aeval ((a : ℂ) - Complex.I * b) f =
      star (Polynomial.aeval ((a : ℂ) + Complex.I * b) f) := by
  have hconj : Complex.conjAe ((a : ℂ) + Complex.I * b) = (a : ℂ) - Complex.I * b := by
    simp [sub_eq_add_neg]
  have haeval := Polynomial.aeval_algHom_apply Complex.conjAe.toAlgHom ((a : ℂ) + Complex.I * b) f
  simpa [hconj] using haeval

/-- `f` vanishes at `complexDiagTwo a b` if and only if `f` vanishes at both `a + ib` and
`a - ib`. -/
@[grind =]
theorem aeval_complexDiagTwo_eq_zero_iff (f : Polynomial ℝ) (a b : ℝ) :
    Polynomial.aeval (complexDiagTwo a b) f = 0 ↔
      Polynomial.aeval ((a : ℂ) + Complex.I * b) f = 0 ∧
        Polynomial.aeval ((a : ℂ) - Complex.I * b) f = 0 := by
  simp

/-- `f` vanishes at `complexDiagTwo a b` if and only if `f` vanishes at `a + ib`. -/
theorem aeval_complexDiagTwo_eq_zero_iff_left (f : Polynomial ℝ) (a b : ℝ) :
    Polynomial.aeval (complexDiagTwo a b) f = 0 ↔
      Polynomial.aeval ((a : ℂ) + Complex.I * b) f = 0 := by
  rw [aeval_complexDiagTwo_eq_zero_iff, aeval_sub_I_mul_eq_star, star_eq_zero, and_self]

/-- Over any commutative `ℝ`-algebra `K`, if `A` and `B` are similar `2 × 2` matrices and
`f(A) = 0`, then `f(B) = 0`. -/
theorem aeval_eq_zero_of_isConj {K : Type*} [CommRing K] [Algebra ℝ K]
    {A B : Matrix (Fin 2) (Fin 2) K} (h : IsConj A B) {f : Polynomial ℝ}
    (hA : Polynomial.aeval A f = 0) : Polynomial.aeval B f = 0 := by
  obtain ⟨c, hc⟩ := h
  let φ : Matrix (Fin 2) (Fin 2) K →ₐ[ℝ] Matrix (Fin 2) (Fin 2) K :=
    { toFun := fun X ↦ (c : Matrix (Fin 2) (Fin 2) K) * X * (c⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ)
      map_one' := by simp
      map_mul' := fun X Y ↦ by simp [Matrix.mul_assoc]
      map_zero' := by simp
      map_add' := fun X Y ↦ by simp [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
          Units.mul_inv] }
  have hφA : φ A = B := by
    change (c : Matrix (Fin 2) (Fin 2) K) * A * (c⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ) = B
    rw [hc.eq, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rw [← hφA, Polynomial.aeval_algHom_apply φ A f, hA, map_zero]

/-- Over any commutative `ℝ`-algebra `K`, similar `2 × 2` matrices satisfy the same real
polynomial equations. -/
theorem aeval_eq_zero_iff_of_isConj {K : Type*} [CommRing K] [Algebra ℝ K]
    {A B : Matrix (Fin 2) (Fin 2) K} (h : IsConj A B) (f : Polynomial ℝ) :
    Polynomial.aeval A f = 0 ↔ Polynomial.aeval B f = 0 :=
  ⟨aeval_eq_zero_of_isConj h, aeval_eq_zero_of_isConj h.symm⟩

/-- Real `2 × 2` solutions of `f(X) = 0` are preserved under similarity over `ℝ`. -/
theorem mem_scalarPolySolSet_of_isConj {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (h : IsConj A B) {f : Polynomial ℝ} (hA : A ∈ scalarPolySolSet f) :
    B ∈ scalarPolySolSet f :=
  aeval_eq_zero_of_isConj h hA

/-- Evaluating `f : Polynomial ℝ` on the complexification of `A` agrees with complexifying
`Polynomial.aeval A f`. -/
theorem aeval_map_algebraMap_complex (A : Matrix (Fin 2) (Fin 2) ℝ) (f : Polynomial ℝ) :
    Polynomial.aeval (A.map (algebraMap ℝ ℂ)) f =
      (Polynomial.aeval A f).map (algebraMap ℝ ℂ) := by
  let ψ : Matrix (Fin 2) (Fin 2) ℝ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    { (algebraMap ℝ ℂ).mapMatrix with
      commutes' := fun r ↦ by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Algebra.algebraMap_eq_smul_one] }
  exact Polynomial.aeval_algHom_apply ψ A f

private theorem map_algebraMap_complex_eq_zero_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.map (algebraMap ℝ ℂ) = 0 ↔ M = 0 := by
  constructor
  · intro h
    apply Matrix.map_injective (f := algebraMap ℝ ℂ) Complex.ofReal_injective
    dsimp only
    rw [h]
    ext i j
    simp
  · rintro rfl
    ext i j
    simp

/-- Real `2 × 2` solutions of `f(X) = 0` are preserved when their complexifications are similar
over `ℂ`. -/
theorem mem_scalarPolySolSet_of_isConj_complex {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (h : IsConj (A.map (algebraMap ℝ ℂ)) (B.map (algebraMap ℝ ℂ))) {f : Polynomial ℝ}
    (hA : A ∈ scalarPolySolSet f) : B ∈ scalarPolySolSet f := by
  rw [mem_scalarPolySolSet_iff] at hA ⊢
  have hAC : Polynomial.aeval (A.map (algebraMap ℝ ℂ)) f = 0 := by
    rw [aeval_map_algebraMap_complex, map_algebraMap_complex_eq_zero_iff]
    exact hA
  have hBC : Polynomial.aeval (B.map (algebraMap ℝ ℂ)) f = 0 :=
    aeval_eq_zero_of_isConj h hAC
  rwa [aeval_map_algebraMap_complex, map_algebraMap_complex_eq_zero_iff] at hBC

/-- The rotation-scaling block `rotScaleTwo a b` solves `f(X) = 0` if and only if both `a + ib`
and `a - ib` are roots of `f` in `ℂ`. -/
theorem rotScaleTwo_mem_scalarPolySolSet_iff (f : Polynomial ℝ) (a b : ℝ) :
    rotScaleTwo a b ∈ scalarPolySolSet f ↔
      Polynomial.aeval ((a : ℂ) + Complex.I * b) f = 0 ∧
        Polynomial.aeval ((a : ℂ) - Complex.I * b) f = 0 := by
  have hconj :
      IsConj (complexDiagTwo a b) ((rotScaleTwo a b).map (algebraMap ℝ ℂ)) :=
    (isConj_rotScaleTwo_iff_isConj_complexDiagTwo (rotScaleTwo a b) a b).mp (IsConj.refl _)
  rw [← aeval_complexDiagTwo_eq_zero_iff, aeval_eq_zero_iff_of_isConj hconj,
    aeval_map_algebraMap_complex, map_algebraMap_complex_eq_zero_iff, mem_scalarPolySolSet_iff]

/-- The rotation-scaling block `rotScaleTwo a b` solves `f(X) = 0` if and only if `a + ib` is a
root of `f` in `ℂ`. -/
theorem rotScaleTwo_mem_scalarPolySolSet_iff_left (f : Polynomial ℝ) (a b : ℝ) :
    rotScaleTwo a b ∈ scalarPolySolSet f ↔
      Polynomial.aeval ((a : ℂ) + Complex.I * b) f = 0 := by
  rw [rotScaleTwo_mem_scalarPolySolSet_iff, aeval_sub_I_mul_eq_star, star_eq_zero, and_self]

end PolyEval

end Papers.arxiv_2506_07689

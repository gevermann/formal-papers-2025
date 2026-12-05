module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Kutzschebauch, Tran Nam Son, Pham Duy
   Vinh (arXiv metadata: Pham Duy Vin), "On the injectivity of evaluation maps induced by
   polynomials on certain algebras", arXiv:2508.17570v1, https://arxiv.org/abs/2508.17570v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2508_17570.Evaluation
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Nat.Prime.Int
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Tactic.LinearCombination

/-!
# The Rational Quartic $x^4 + 2x + c$ on $\mathrm{M}_n(\mathbb{Q})$ and $\mathbb{Q}$

This module formalizes the rational quartic family $f(x) = x^4 + 2x + c \in \mathbb{Q}[x]$ and block
matrices $A, B \in \mathrm{M}_n(\mathbb{Q})$ ($n \ge 2$) from Section 4 of `arXiv:2508.17570v1`.
Evaluating $f$ at $A = \begin{pmatrix} 0 & 1/2 \\ 1 & -1 \end{pmatrix} \oplus 0_{n-2}$ and
$B = \begin{pmatrix} 0 & -3/2 \\ 1 & 1 \end{pmatrix} \oplus 0_{n-2}$ yields the same diagonal matrix
$\frac{3 + 4c}{4}\mathrm{I}_2 \oplus c\mathrm{I}_{n-2}$ while $A \ne B$, demonstrating that
$\mathrm{eva}_{f,\mathrm{M}_n(\mathbb{Q})}$ fails to be injective already at $n = 2 < 3 = d$ for
$f(x) - f(0) = x(x^3 + 2)$ with $x^3 + 2$ irreducible over $\mathbb{Q}$. Over $\mathbb{Q}$ itself,
we prove by infinite descent in $\mathbb{Z}[i]$ and $\mathbb{Z}[\sqrt{3}]$ that
$\mathrm{eva}_{f,\mathbb{Q}}$ is injective for every $c \in \mathbb{Q}$, and exhibit explicit
counterexamples to the $2$-adic parity step in Remark 4.3. All results are proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_17570.remark2Poly`: the quartic polynomial $X^4 + 2X + c \in \mathbb{Q}[X]$.
- `Papers.arxiv_2508_17570.remark2MatrixA`, `Papers.arxiv_2508_17570.remark2MatrixB`: the block
  direct sum matrices $A, B \in \mathrm{M}_n(\mathbb{Q})$.
- `Papers.arxiv_2508_17570.remark2MatrixA_ne_remark2MatrixB`,
  `Papers.arxiv_2508_17570.polyEval_remark2MatrixA_eq_target`,
  `Papers.arxiv_2508_17570.polyEval_remark2MatrixB_eq_target`,
  `Papers.arxiv_2508_17570.not_polyEval_remark2Poly_matrix_injective`: non-injectivity of
  $\mathrm{eva}_{f,\mathrm{M}_n(\mathbb{Q})}$ for all $n \ge 2$ and $c \in \mathbb{Q}$.
- `Papers.arxiv_2508_17570.remark2Poly_sub_eval_zero_eq`,
  `Papers.arxiv_2508_17570.irreducible_X_cube_add_two_rat`,
  `Papers.arxiv_2508_17570.remark2Poly_rootMultiplicity_zero`,
  `Papers.arxiv_2508_17570.problem_open1_counterexample`: factorization
  $f(X) - f(0) = X(X^3 + 2)$, irreducibility of $X^3 + 2$ in $\mathbb{Q}[X]$, root multiplicity
  $1$ at $0$ ($m = 1, d = 3$), and explicit negative answer to Problem 4.2 at $n = 2 < 3$.
- `Papers.arxiv_2508_17570.eval_remark2Poly_rat_injective`,
  `Papers.arxiv_2508_17570.not_not_eval_remark2Poly_rat_injective`,
  `Papers.arxiv_2508_17570.counterexample_remark2_parity_step`: injectivity of
  $\mathrm{eva}_{f,\mathbb{Q}}$ on $\mathbb{Q}$ for every $c \in \mathbb{Q}$, refutation of its
  negation, and counterexample witnesses for the Case-1 $2$-adic parity step.

## Source correspondence

- Section 4, `\label{open1}` and `\label{remark2}` (lines 331–345): `remark2Poly`,
  `remark2MatrixA`, `remark2MatrixB`, `remark2MatrixA_ne_remark2MatrixB`,
  `polyEval_remark2MatrixA_eq_target`, `polyEval_remark2MatrixB_eq_target`,
  `polyEval_remark2MatrixA_eq_remark2MatrixB`, `not_polyEval_remark2Poly_matrix_injective`,
  `remark2Poly_sub_eval_zero_eq`, `irreducible_X_cube_add_two_rat`,
  `remark2Poly_rootMultiplicity_zero`, `problem_open1_counterexample` (answering `\label{open1}`
  in the negative at $n = 2 < 3$; the subsequent open problem on lines 368–370 asks whether an
  irreducible polynomial of degree $> 2$ over $\mathbb{Q}$ can induce an injective map on
  $\mathrm{M}_2(\mathbb{Q})$).
- Section 4, `\label{remark2}` second paragraph (lines 347–364): `eval_remark2Poly_rat_injective`,
  `not_not_eval_remark2Poly_rat_injective`, `counterexample_remark2_parity_step`.

## Formalization notes

In `arXiv:2508.17570v1`, `\label{remark2}` (lines 347–363), the opening sentence on line 347 states
*"By the way, the evaluation map $\mathrm{eva}_{f,\mathbb{Q}}$ also fails to be injective"*, whereas
the argument on lines 347–363 sets out to prove that no distinct $x, y \in \mathbb{Q}$ satisfy
$f(x) = f(y)$, i.e., that $\mathrm{eva}_{f,\mathbb{Q}}$ *is* injective on $\mathbb{Q}$. In that
argument, line 360 excludes $a, b$ both even from $\gcd(a, b, u) = 1$ alone (which also requires
using $(a + b)(a^2 + b^2) = -2u^3$ to see $2 \mid u$), and lines 360–363 assert that odd integers
$a, b$ necessarily satisfy $a + b \equiv 2 \pmod{4}$ and $v_2(a + b) = 1$, which fails when
$a \equiv -b \pmod{4}$ (for example $(a, b, u) = (-5, -3, 1)$ gives $a + b = -8 \equiv 0 \pmod{4}$,
and $(a', b', u') = (-5, -3, 2)$ gives $v_2((a' + b')(a'^2 + b'^2)) = 4 = 1 + 3v_2(u')$, as
witnessed by `counterexample_remark2_parity_step`). Nevertheless, the intended injectivity over
$\mathbb{Q}$ holds unconditionally: `eval_remark2Poly_rat_injective` establishes injectivity of
$\mathrm{eva}_{f,\mathbb{Q}}$ for every $c \in \mathbb{Q}$, and
`not_not_eval_remark2Poly_rat_injective` refutes the literal negation on line 347.
-/

public section

namespace Papers.arxiv_2508_17570

/-! ### The quartic polynomial $X^4 + 2X + c \in \mathbb{Q}[X]$ and block matrices $A, B$ -/

/-- The rational quartic polynomial $f(X) = X^4 + 2X + c \in \mathbb{Q}[X]$. -/
noncomputable def remark2Poly (c : ℚ) : Polynomial ℚ :=
  Polynomial.X ^ 4 + 2 * Polynomial.X + Polynomial.C c

lemma remark2Poly_def (c : ℚ) :
    remark2Poly c = Polynomial.X ^ 4 + 2 * Polynomial.X + Polynomial.C c := by rfl

@[simp, grind =]
lemma remark2Poly_eval (c x : ℚ) : (remark2Poly c).eval x = x ^ 4 + 2 * x + c := by
  simp [remark2Poly_def]

@[simp, grind =]
lemma polyEval_remark2Poly {A : Type*} [Ring A] [Algebra ℚ A] (c : ℚ) (a : A) :
    polyEval (remark2Poly c) a = a ^ 4 + 2 * a + algebraMap ℚ A c := by
  have h2 : (2 : Polynomial ℚ) = 1 + 1 := by norm_num
  rw [remark2Poly_def, h2, polyEval_add, polyEval_add, polyEval_pow, polyEval_mul, polyEval_add,
    polyEval_one, polyEval_X, polyEval_C, one_add_one_eq_two]

/-- The $n \times n$ rational block matrix
$A = \begin{pmatrix} 0 & 1/2 \\ 1 & -1 \end{pmatrix} \oplus 0_{n-2}$. -/
def remark2MatrixA (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j : Fin n ↦
    if i.val = 0 ∧ j.val = 1 then (1 / 2 : ℚ)
    else if i.val = 1 ∧ j.val = 0 then 1
    else if i.val = 1 ∧ j.val = 1 then -1
    else 0

lemma remark2MatrixA_def (n : ℕ) :
    remark2MatrixA n = Matrix.of fun i j : Fin n ↦
      if i.val = 0 ∧ j.val = 1 then (1 / 2 : ℚ)
      else if i.val = 1 ∧ j.val = 0 then 1
      else if i.val = 1 ∧ j.val = 1 then -1
      else 0 := by rfl

@[simp, grind =]
lemma remark2MatrixA_apply (n : ℕ) (i j : Fin n) :
    remark2MatrixA n i j =
      if i.val = 0 ∧ j.val = 1 then (1 / 2 : ℚ)
      else if i.val = 1 ∧ j.val = 0 then 1
      else if i.val = 1 ∧ j.val = 1 then -1
      else 0 := by rfl

/-- The $n \times n$ rational block matrix
$B = \begin{pmatrix} 0 & -3/2 \\ 1 & 1 \end{pmatrix} \oplus 0_{n-2}$. -/
def remark2MatrixB (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j : Fin n ↦
    if i.val = 0 ∧ j.val = 1 then (-3 / 2 : ℚ)
    else if i.val = 1 ∧ j.val = 0 then 1
    else if i.val = 1 ∧ j.val = 1 then 1
    else 0

lemma remark2MatrixB_def (n : ℕ) :
    remark2MatrixB n = Matrix.of fun i j : Fin n ↦
      if i.val = 0 ∧ j.val = 1 then (-3 / 2 : ℚ)
      else if i.val = 1 ∧ j.val = 0 then 1
      else if i.val = 1 ∧ j.val = 1 then 1
      else 0 := by rfl

@[simp, grind =]
lemma remark2MatrixB_apply (n : ℕ) (i j : Fin n) :
    remark2MatrixB n i j =
      if i.val = 0 ∧ j.val = 1 then (-3 / 2 : ℚ)
      else if i.val = 1 ∧ j.val = 0 then 1
      else if i.val = 1 ∧ j.val = 1 then 1
      else 0 := by rfl

/-- For every $n \ge 2$, the block matrices $A$ and $B$ in $\mathrm{M}_n(\mathbb{Q})$ are
distinct. -/
theorem remark2MatrixA_ne_remark2MatrixB {n : ℕ} (hn : 2 ≤ n) :
    remark2MatrixA n ≠ remark2MatrixB n := by
  intro h
  have h01 := congrFun (congrFun h ⟨0, by omega⟩) ⟨1, by omega⟩
  norm_num [remark2MatrixA_apply, remark2MatrixB_apply] at h01

private def topLeftProj (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.diagonal fun i : Fin n ↦ if i.val < 2 then (1 : ℚ) else 0

private lemma mul_apply_of_support_two {n : ℕ} (hn : 2 ≤ n) (M N : Matrix (Fin n) (Fin n) ℚ)
    (hM : ∀ i k : Fin n, 2 ≤ k.val → M i k = 0) (i j : Fin n) :
    (M * N) i j = M i ⟨0, by omega⟩ * N ⟨0, by omega⟩ j +
      M i ⟨1, by omega⟩ * N ⟨1, by omega⟩ j := by
  let k₀ : Fin n := ⟨0, by omega⟩
  let k₁ : Fin n := ⟨1, by omega⟩
  have hk01 : k₀ ≠ k₁ := by intro h; have hv : (0 : ℕ) = 1 := congrArg Fin.val h; omega
  rw [Matrix.mul_apply, ← Finset.sum_subset (s₁ := {k₀, k₁}) (Finset.subset_univ _),
    Finset.sum_pair hk01]
  intro k _ hk
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  have hk0 : k.val ≠ 0 := fun h ↦ hk.1 (Fin.ext h)
  have hk1 : k.val ≠ 1 := fun h ↦ hk.2 (Fin.ext h)
  rw [hM i k (by omega), zero_mul]

private lemma topLeftProj_mul_right {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ)
    (hM : ∀ i j : Fin n, 2 ≤ i.val → M i j = 0) : topLeftProj n * M = M := by
  ext i j
  simp only [topLeftProj, Matrix.diagonal_mul]
  split_ifs with hi
  · exact one_mul _
  · rw [zero_mul, hM i j (by omega)]

private lemma remark2MatrixA_sq {n : ℕ} (hn : 2 ≤ n) :
    remark2MatrixA n ^ 2 = -remark2MatrixA n + (1 / 2 : ℚ) • topLeftProj n := by
  ext i j
  rw [sq, mul_apply_of_support_two hn _ _ (fun a b hb ↦ by
    simp only [remark2MatrixA_apply]; split_ifs <;> first | rfl | omega)]
  simp only [remark2MatrixA_apply, topLeftProj, Matrix.add_apply, Matrix.neg_apply,
    Matrix.smul_apply, Matrix.diagonal_apply, Fin.ext_iff, smul_eq_mul]
  rcases eq_or_ne i.val 0 with hi0 | hi0
  · rcases eq_or_ne j.val 0 with hj0 | hj0; · simp [hi0, hj0]
    rcases eq_or_ne j.val 1 with hj1 | hj1; · simp [hi0, hj1]
    simp [hi0, hj0, hj1, Ne.symm hj0]
  · rcases eq_or_ne i.val 1 with hi1 | hi1
    · rcases eq_or_ne j.val 0 with hj0 | hj0; · simp [hi1, hj0]
      rcases eq_or_ne j.val 1 with hj1 | hj1; · simp [hi1, hj1]; norm_num
      simp [hi1, hj0, hj1, Ne.symm hj1]
    · simp [hi0, hi1, show ¬ i.val < 2 by omega]

private lemma remark2MatrixB_sq {n : ℕ} (hn : 2 ≤ n) :
    remark2MatrixB n ^ 2 = remark2MatrixB n - (3 / 2 : ℚ) • topLeftProj n := by
  ext i j
  rw [sq, mul_apply_of_support_two hn _ _ (fun a b hb ↦ by
    simp only [remark2MatrixB_apply]; split_ifs <;> first | rfl | omega)]
  simp only [remark2MatrixB_apply, topLeftProj, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.diagonal_apply, Fin.ext_iff, smul_eq_mul]
  rcases eq_or_ne i.val 0 with hi0 | hi0
  · rcases eq_or_ne j.val 0 with hj0 | hj0; · simp [hi0, hj0]; norm_num
    rcases eq_or_ne j.val 1 with hj1 | hj1; · simp [hi0, hj1]
    simp [hi0, hj0, hj1, Ne.symm hj0]
  · rcases eq_or_ne i.val 1 with hi1 | hi1
    · rcases eq_or_ne j.val 0 with hj0 | hj0; · simp [hi1, hj0]
      rcases eq_or_ne j.val 1 with hj1 | hj1; · simp [hi1, hj1]; norm_num
      simp [hi1, hj0, hj1, Ne.symm hj1]
    · simp [hi0, hi1, show ¬ i.val < 2 by omega]

private lemma polyEval_remark2Poly_of_sq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (s t c : ℚ)
    (hPM : topLeftProj n * M = M) (hsq : M ^ 2 = s • M + t • topLeftProj n)
    (hs : s ^ 3 + 2 * s * t + 2 = 0) (ht : s ^ 2 * t + t ^ 2 = 3 / 4) :
    polyEval (remark2Poly c) M =
      Matrix.diagonal fun i : Fin n ↦ if i.val < 2 then (3 + 4 * c) / 4 else c := by
  let P := topLeftProj n
  have hM3 : M ^ 3 = (s ^ 2 + t) • M + (s * t) • P := by
    rw [pow_succ, hsq, add_mul, smul_mul_assoc, smul_mul_assoc, ← sq, hsq, hPM]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, P]; ring
  have hM4 : M ^ 4 + 2 * M = (3 / 4 : ℚ) • P := by
    have h4 : M ^ 4 = ((s ^ 2 + t) • M + (s * t) • P) * M := by rw [pow_succ, hM3]
    rw [add_mul, smul_mul_assoc, smul_mul_assoc, ← sq, hsq, hPM] at h4
    have h2M : (2 : Matrix (Fin n) (Fin n) ℚ) * M = (2 : ℚ) • M := by ext i j; simp [two_mul]
    rw [h4, h2M]; ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, P]
    linear_combination M i j * hs + P i j * ht
  have halg : algebraMap ℚ (Fin n → ℚ) c = fun _ ↦ c := rfl
  rw [polyEval_remark2Poly, hM4, Matrix.algebraMap_eq_diagonal, halg]; ext i j
  simp only [P, topLeftProj, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
    smul_eq_mul]
  split_ifs with hij hi <;> ring

/-- Evaluating $f(X) = X^4 + 2X + c$ at $A \in \mathrm{M}_n(\mathbb{Q})$ ($n \ge 2$) yields the
diagonal matrix $\frac{3 + 4c}{4}\mathrm{I}_2 \oplus c\mathrm{I}_{n-2}$. -/
theorem polyEval_remark2MatrixA_eq_target {n : ℕ} (hn : 2 ≤ n) (c : ℚ) :
    polyEval (remark2Poly c) (remark2MatrixA n) =
      Matrix.diagonal fun i : Fin n ↦ if i.val < 2 then (3 + 4 * c) / 4 else c := by
  refine polyEval_remark2Poly_of_sq (remark2MatrixA n) (-1) (1 / 2) c ?_ ?_
    (by norm_num) (by norm_num)
  · exact topLeftProj_mul_right _ fun i j hi ↦ by
      simp only [remark2MatrixA_apply]; split_ifs <;> first | rfl | omega
  · simpa [neg_one_smul] using remark2MatrixA_sq hn

/-- Evaluating $f(X) = X^4 + 2X + c$ at $B \in \mathrm{M}_n(\mathbb{Q})$ ($n \ge 2$) yields the
diagonal matrix $\frac{3 + 4c}{4}\mathrm{I}_2 \oplus c\mathrm{I}_{n-2}$. -/
theorem polyEval_remark2MatrixB_eq_target {n : ℕ} (hn : 2 ≤ n) (c : ℚ) :
    polyEval (remark2Poly c) (remark2MatrixB n) =
      Matrix.diagonal fun i : Fin n ↦ if i.val < 2 then (3 + 4 * c) / 4 else c := by
  refine polyEval_remark2Poly_of_sq (remark2MatrixB n) 1 (-3 / 2) c ?_ ?_
    (by norm_num) (by norm_num)
  · exact topLeftProj_mul_right _ fun i j hi ↦ by
      simp only [remark2MatrixB_apply]; split_ifs <;> first | rfl | omega
  · ext i j
    have h := congrFun (congrFun (remark2MatrixB_sq hn) i) j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h ⊢
    linarith

/-- The distinct matrices $A$ and $B$ have equal image under
$\mathrm{eva}_{f,\mathrm{M}_n(\mathbb{Q})}$ for $f(X) = X^4 + 2X + c$ and $n \ge 2$. -/
theorem polyEval_remark2MatrixA_eq_remark2MatrixB {n : ℕ} (hn : 2 ≤ n) (c : ℚ) :
    polyEval (remark2Poly c) (remark2MatrixA n) =
      polyEval (remark2Poly c) (remark2MatrixB n) := by
  rw [polyEval_remark2MatrixA_eq_target hn c, polyEval_remark2MatrixB_eq_target hn c]

/-- For every $n \ge 2$ and $c \in \mathbb{Q}$, the evaluation map
$\mathrm{eva}_{f,\mathrm{M}_n(\mathbb{Q})}$ induced by $f(X) = X^4 + 2X + c$ is not injective. -/
theorem not_polyEval_remark2Poly_matrix_injective {n : ℕ} (hn : 2 ≤ n) (c : ℚ) :
    ¬ Function.Injective
      (polyEval (remark2Poly c) : Matrix (Fin n) (Fin n) ℚ → Matrix (Fin n) (Fin n) ℚ) :=
  fun hinj ↦ remark2MatrixA_ne_remark2MatrixB hn
    (hinj (polyEval_remark2MatrixA_eq_remark2MatrixB hn c))

/-- Subtracting the constant term from $f(X) = X^4 + 2X + c$ yields the factorization
$f(X) - f(0) = X(X^3 + 2)$. -/
theorem remark2Poly_sub_eval_zero_eq (c : ℚ) :
    remark2Poly c - Polynomial.C ((remark2Poly c).eval 0) =
      Polynomial.X * (Polynomial.X ^ 3 + 2) := by
  rw [remark2Poly_eval, remark2Poly_def]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
  ring

private lemma no_rat_root_X_cube_add_two (r : ℚ) : r ^ 3 + 2 ≠ 0 := by
  intro hr
  let a : ℤ := r.num
  let b : ℕ := r.den
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hr_eq : r = (a : ℚ) / (b : ℚ) := (Rat.num_div_den r).symm
  rw [hr_eq] at hr
  have hclear : ((a : ℚ) / (b : ℚ)) ^ 3 * (b : ℚ) ^ 3 + 2 * (b : ℚ) ^ 3 = 0 := by
    rw [← add_mul, hr, zero_mul]
  rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 3 hb0)] at hclear
  have hint : a ^ 3 + 2 * (b : ℤ) ^ 3 = 0 := by exact_mod_cast hclear
  have ha_even : a % 2 = 0 := by
    rcases Int.emod_two_eq_zero_or_one a with h0 | h1
    · exact h0
    · have ha_split : a = 2 * (a / 2) + 1 := by omega
      have hcube : (2 * (a / 2) + 1) ^ 3 + 2 * (b : ℤ) ^ 3 = 0 := ha_split ▸ hint
      ring_nf at hcube; omega
  let k : ℤ := a / 2
  have ha2 : a = 2 * k := by omega
  have hb_eq : (b : ℤ) ^ 3 = -4 * k ^ 3 := by rw [ha2] at hint; linarith
  have hb_even : (b : ℤ) % 2 = 0 := by
    rcases Int.emod_two_eq_zero_or_one (b : ℤ) with h0 | h1
    · exact h0
    · have hb_split : (b : ℤ) = 2 * ((b : ℤ) / 2) + 1 := by omega
      have hcube : (2 * ((b : ℤ) / 2) + 1) ^ 3 = -4 * k ^ 3 := hb_split ▸ hb_eq
      ring_nf at hcube; omega
  have h2a : 2 ∣ a.natAbs := by rw [ha2, Int.natAbs_mul]; exact dvd_mul_right 2 k.natAbs
  have h2b : 2 ∣ b := by omega
  have h2gcd : 2 ∣ Nat.gcd a.natAbs b := Nat.dvd_gcd h2a h2b
  rw [r.reduced] at h2gcd; omega

/-- The cubic polynomial $X^3 + 2$ is irreducible in $\mathbb{Q}[X]$. -/
theorem irreducible_X_cube_add_two_rat : Irreducible (Polynomial.X ^ 3 + 2 : Polynomial ℚ) := by
  let p : Polynomial ℚ := Polynomial.X ^ 3 + 2
  have h2 : (2 : Polynomial ℚ) = Polynomial.C 2 := (map_ofNat Polynomial.C 2).symm
  have hdeg : p.natDegree = 3 := by
    change (Polynomial.X ^ 3 + (2 : Polynomial ℚ)).natDegree = 3
    rw [h2, Polynomial.natDegree_add_C, Polynomial.natDegree_X_pow]
  have hp0 : p ≠ 0 := fun h ↦ by rw [h, Polynomial.natDegree_zero] at hdeg; omega
  have hp_not_unit : ¬ IsUnit p := fun hu ↦ by
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  refine ⟨hp_not_unit, fun g h (hgh : p = g * h) ↦ ?_⟩
  by_contra! hnu
  rcases hnu with ⟨hg_nu, hh_nu⟩
  have hg0 : g ≠ 0 := fun hg0 ↦ hp0 (by rw [hgh, hg0, zero_mul])
  have hh0 : h ≠ 0 := fun hh0 ↦ hp0 (by rw [hgh, hh0, mul_zero])
  have deg_pos : ∀ {f : Polynomial ℚ}, f ≠ 0 → ¬ IsUnit f → 0 < f.natDegree :=
    fun {f} hf0 hfnu ↦ by
      by_contra hle
      rw [Polynomial.eq_C_of_natDegree_eq_zero (p := f) (by omega)] at hf0 hfnu
      exact hfnu (IsUnit.map Polynomial.C (Ne.isUnit fun hc ↦ hf0 (by simp [hc])))
  have h_deg_g := deg_pos hg0 hg_nu
  have h_deg_h := deg_pos hh0 hh_nu
  have hsum : g.natDegree + h.natDegree = 3 := by
    rw [← Polynomial.natDegree_mul hg0 hh0, ← hgh, hdeg]
  have hex_lin : ∃ q : Polynomial ℚ, q ∣ p ∧ q.natDegree = 1 := by
    rcases (by omega : g.natDegree = 1 ∨ h.natDegree = 1) with hg1 | hh1
    · exact ⟨g, ⟨h, hgh⟩, hg1⟩
    · exact ⟨h, ⟨g, hgh.trans (mul_comm g h)⟩, hh1⟩
  obtain ⟨q, ⟨k, hqk⟩, hq1⟩ := hex_lin
  have hq_lc : q.coeff 1 ≠ 0 := fun hc1 ↦ by
    rw [Polynomial.eq_X_add_C_of_natDegree_le_one hq1.le, hc1] at hq1; simp at hq1
  let r : ℚ := -q.coeff 0 / q.coeff 1
  have hqr : q.eval r = 0 := by
    rw [Polynomial.eq_X_add_C_of_natDegree_le_one hq1.le]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, r]
    rw [mul_div_cancel₀ _ hq_lc, neg_add_cancel]
  have hpr : p.eval r = 0 := by rw [hqk, Polynomial.eval_mul, hqr, zero_mul]
  have hpr_eq : p.eval r = r ^ 3 + 2 := by simp [p]
  exact no_rat_root_X_cube_add_two r (hpr_eq ▸ hpr)

/-- Zero has root multiplicity $m = 1$ in $f(X) - f(0) = X(X^3 + 2)$ for $f(X) = X^4 + 2X + c$
(while $X^3 + 2$ is irreducible of degree $d = 3$). -/
theorem remark2Poly_rootMultiplicity_zero (c : ℚ) :
    Polynomial.rootMultiplicity 0
      (remark2Poly c - Polynomial.C ((remark2Poly c).eval 0)) = 1 := by
  rw [remark2Poly_sub_eval_zero_eq]
  have hcubic0 : (Polynomial.X ^ 3 + 2 : Polynomial ℚ) ≠ 0 :=
    irreducible_X_cube_add_two_rat.ne_zero
  have hprod0 : Polynomial.X * (Polynomial.X ^ 3 + 2 : Polynomial ℚ) ≠ 0 :=
    mul_ne_zero Polynomial.X_ne_zero hcubic0
  have hpos :
      0 < Polynomial.rootMultiplicity 0 (Polynomial.X * (Polynomial.X ^ 3 + 2 : Polynomial ℚ)) :=
    (Polynomial.rootMultiplicity_pos hprod0).mpr (by simp [Polynomial.IsRoot])
  have hle :
      Polynomial.rootMultiplicity 0 (Polynomial.X * (Polynomial.X ^ 3 + 2 : Polynomial ℚ)) ≤ 1 := by
    rw [Polynomial.rootMultiplicity_le_iff hprod0]
    simp only [map_zero, sub_zero]
    rw [pow_succ, pow_one]
    intro hdvd
    have hXdvd : Polynomial.X ∣ (Polynomial.X ^ 3 + 2 : Polynomial ℚ) :=
      (mul_dvd_mul_iff_left Polynomial.X_ne_zero).mp hdvd
    have heval0 : (Polynomial.X ^ 3 + 2 : Polynomial ℚ).eval 0 = 0 :=
      Polynomial.dvd_iff_isRoot.mp (by simpa using hXdvd)
    norm_num at heval0
  omega

/-- For every $c \in \mathbb{Q}$, the quartic $f(X) = X^4 + 2X + c$ satisfies $\deg f > 1$ and
$f(X) - f(0) = X(X^3 + 2)$ with simple root at $0$ and irreducible cubic cofactor $X^3 + 2$ of
degree $3 > 2$, yet $\mathrm{eva}_{f,\mathrm{M}_2(\mathbb{Q})}$ is not injective. -/
theorem problem_open1_counterexample (c : ℚ) :
    let f := remark2Poly c
    1 < f.natDegree ∧
      Polynomial.rootMultiplicity 0 (f - Polynomial.C (f.eval 0)) = 1 ∧
      f - Polynomial.C (f.eval 0) = Polynomial.X * (Polynomial.X ^ 3 + 2) ∧
      Irreducible (Polynomial.X ^ 3 + 2 : Polynomial ℚ) ∧
      2 < (Polynomial.X ^ 3 + 2 : Polynomial ℚ).natDegree ∧
      ¬ Function.Injective
        (polyEval f : Matrix (Fin 2) (Fin 2) ℚ → Matrix (Fin 2) (Fin 2) ℚ) := by
  dsimp only
  have hdeg_f : (remark2Poly c).natDegree = 4 := by
    rw [remark2Poly_def, Polynomial.natDegree_add_C,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow 4
    · rw [Polynomial.natDegree_X_pow]
      exact Polynomial.natDegree_mul_le.trans_lt (by simp)
  have h2 : (2 : Polynomial ℚ) = Polynomial.C 2 := (map_ofNat Polynomial.C 2).symm
  have hdeg_cubic : (Polynomial.X ^ 3 + 2 : Polynomial ℚ).natDegree = 3 := by
    rw [h2, Polynomial.natDegree_add_C, Polynomial.natDegree_X_pow]
  exact ⟨by omega, remark2Poly_rootMultiplicity_zero c, remark2Poly_sub_eval_zero_eq c,
    irreducible_X_cube_add_two_rat, by omega,
    not_polyEval_remark2Poly_matrix_injective (Nat.le_refl 2) c⟩

/-! ### Arithmetic helpers in $\mathbb{Z}$, $\mathbb{Z}[i]$, and $\mathbb{Z}[\sqrt{3}]$ -/

private lemma reduce_triple {a₀ b₀ : ℤ} {u₀ : ℕ} (hu₀ : 0 < u₀) (hab₀ : a₀ ≠ b₀)
    (heq₀ : (a₀ + b₀) * (a₀ ^ 2 + b₀ ^ 2) = -2 * (u₀ : ℤ) ^ 3) :
    ∃ (a b : ℤ) (u : ℕ), 0 < u ∧ u ≤ u₀ ∧ a ≠ b ∧
      Nat.gcd (Nat.gcd a.natAbs b.natAbs) u = 1 ∧
      (a + b) * (a ^ 2 + b ^ 2) = -2 * (u : ℤ) ^ 3 := by
  let g : ℕ := Nat.gcd (Nat.gcd a₀.natAbs b₀.natAbs) u₀
  have hg_pos : 0 < g := Nat.pos_of_ne_zero fun hg0 ↦ by
    have := (Nat.gcd_eq_zero_iff.mp hg0).2; omega
  have hga : g ∣ a₀.natAbs := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have hgb : g ∣ b₀.natAbs := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  obtain ⟨a, ha⟩ := Int.natCast_dvd.mpr hga; obtain ⟨b, hb⟩ := Int.natCast_dvd.mpr hgb
  obtain ⟨u, hu⟩ := (Nat.gcd_dvd_right _ _ : g ∣ u₀)
  replace hu : u₀ = g * u := hu
  have hu_pos : 0 < u := by
    rcases eq_or_ne u 0 with rfl | hu0; · simp at hu; omega
    exact Nat.pos_of_ne_zero hu0
  have hu_le : u ≤ u₀ := hu ▸ Nat.le_mul_of_pos_left u hg_pos
  have hab : a ≠ b := fun h ↦ hab₀ (by rw [ha, hb, h])
  have ha_abs : a₀.natAbs = g * a.natAbs := by simpa [Int.natAbs_mul] using congrArg Int.natAbs ha
  have hb_abs : b₀.natAbs = g * b.natAbs := by simpa [Int.natAbs_mul] using congrArg Int.natAbs hb
  have hgcd1 : Nat.gcd (Nat.gcd a.natAbs b.natAbs) u = 1 := by
    let h := Nat.gcd (Nat.gcd a.natAbs b.natAbs) u
    have hgh : g * h ∣ g := by
      refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) ?_
      · rw [ha_abs]; exact Nat.mul_dvd_mul_left g
          ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
      · rw [hb_abs]; exact Nat.mul_dvd_mul_left g
          ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
      · rw [hu]; exact Nat.mul_dvd_mul_left g (Nat.gcd_dvd_right _ _)
    exact Nat.dvd_one.mp ((Nat.mul_dvd_mul_iff_left hg_pos).mp (by simpa using hgh))
  have heq : (a + b) * (a ^ 2 + b ^ 2) = -2 * (u : ℤ) ^ 3 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 (Nat.cast_ne_zero.mpr hg_pos.ne') : (g : ℤ) ^ 3 ≠ 0)
    calc
      (g : ℤ) ^ 3 * ((a + b) * (a ^ 2 + b ^ 2)) = (a₀ + b₀) * (a₀ ^ 2 + b₀ ^ 2) := by
        rw [ha, hb]; ring
      _ = -2 * (u₀ : ℤ) ^ 3 := heq₀
      _ = (g : ℤ) ^ 3 * (-2 * (u : ℤ) ^ 3) := by rw [hu, Nat.cast_mul]; ring
  exact ⟨a, b, u, hu_pos, hu_le, hab, hgcd1, heq⟩

private lemma int_exists_cube_of_mul_eq_cube {x y z : ℤ} (hcop : Nat.Coprime x.natAbs y.natAbs)
    (hmul : x * y = z ^ 3) : (∃ r : ℤ, x = r ^ 3) ∧ (∃ s : ℤ, y = s ^ 3) := by
  have hnat : x.natAbs * y.natAbs = z.natAbs ^ 3 := by
    rw [← Int.natAbs_mul, hmul, Int.natAbs_pow]
  have hunit_xy : IsUnit (GCDMonoid.gcd x.natAbs y.natAbs) := by
    change IsUnit (Nat.gcd x.natAbs y.natAbs); rw [hcop.gcd_eq_one]; exact isUnit_one
  have hunit_yx : IsUnit (GCDMonoid.gcd y.natAbs x.natAbs) := by
    change IsUnit (Nat.gcd y.natAbs x.natAbs); rw [hcop.symm.gcd_eq_one]; exact isUnit_one
  obtain ⟨r₀, hr₀⟩ := exists_eq_pow_of_mul_eq_pow hunit_xy hnat
  obtain ⟨s₀, hs₀⟩ := exists_eq_pow_of_mul_eq_pow hunit_yx (mul_comm x.natAbs y.natAbs ▸ hnat)
  have lift_sign : ∀ (w : ℤ) (k : ℕ), w.natAbs = k ^ 3 → ∃ t : ℤ, w = t ^ 3 := fun w k hk ↦ by
    rcases Int.natAbs_eq w with hw | hw
    · exact ⟨(k : ℤ), by rw [hw, hk, Nat.cast_pow]⟩
    · exact ⟨-(k : ℤ), by rw [hw, hk, Nat.cast_pow]; ring⟩
  exact ⟨lift_sign x r₀ hr₀, lift_sign y s₀ hs₀⟩

private lemma zsqrtd_norm_natAbs_dvd {d : ℤ} {x y : Zsqrtd d} (h : x ∣ y) :
    x.norm.natAbs ∣ y.norm.natAbs := by
  rcases h with ⟨k, rfl⟩; rw [Zsqrtd.norm_mul, Int.natAbs_mul]; exact dvd_mul_right _ _

private lemma gaussianInt_unit_is_cube (u : GaussianInt) (hu : IsUnit u) :
    ∃ ε : GaussianInt, u = ε ^ 3 := by
  have hsq : u.re * u.re + u.im * u.im = 1 := by
    simpa [Zsqrtd.norm] using (Zsqrtd.norm_eq_one_iff' (by norm_num : (-1 : ℤ) ≤ 0) u).mpr hu
  have hre_nn : 0 ≤ u.re * u.re := mul_self_nonneg u.re
  have him_nn : 0 ≤ u.im * u.im := mul_self_nonneg u.im
  rcases (by omega : u.re * u.re = 1 ∧ u.im * u.im = 0 ∨
      u.re * u.re = 0 ∧ u.im * u.im = 1) with ⟨hre1, him0⟩ | ⟨hre0, him1⟩
  · have him : u.im = 0 := mul_self_eq_zero.mp him0
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show u.re ^ 2 = 1 ^ 2 by linarith) with hre | hre
    · exact ⟨⟨1, 0⟩, by ext <;> simp [hre, him, pow_succ]⟩
    · exact ⟨⟨-1, 0⟩, by ext <;> simp [hre, him, pow_succ]⟩
  · have hre : u.re = 0 := mul_self_eq_zero.mp hre0
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show u.im ^ 2 = 1 ^ 2 by linarith) with him | him
    · exact ⟨⟨0, -1⟩, by ext <;> simp [hre, him, pow_succ]⟩
    · exact ⟨⟨0, 1⟩, by ext <;> simp [hre, him, pow_succ]⟩

private lemma gaussianInt_cube_of_sum_sq_eq_cube {p₀ q₀ : ℤ} {w : ℕ} (hw_odd : w % 2 = 1)
    (hcop : Nat.Coprime p₀.natAbs q₀.natAbs) (hsum : p₀ ^ 2 + q₀ ^ 2 = (w : ℤ) ^ 3) :
    ∃ c₀ d₀ : ℤ, p₀ = c₀ * (c₀ ^ 2 - 3 * d₀ ^ 2) ∧ c₀ ^ 2 + d₀ ^ 2 = (w : ℤ) ∧
      Nat.Coprime c₀.natAbs d₀.natAbs := by
  let α : GaussianInt := ⟨p₀, q₀⟩
  have hmul : α * star α = (w : GaussianInt) ^ 3 := by
    rw [show ((w : GaussianInt) ^ 3) = (((w : ℤ) ^ 3 : ℤ) : GaussianInt) by norm_cast]
    ext
    · simp only [Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.re_intCast]
      linarith [sq p₀, sq q₀]
    · simp only [Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.im_intCast]; ring
  have hnorm_α : α.norm = (w : ℤ) ^ 3 := by simp only [α, Zsqrtd.norm]; linarith [sq p₀, sq q₀]
  have hrel : IsRelPrime α (star α) := by
    intro δ hδ1 hδ2
    have hadd : δ ∣ (((2 * p₀ : ℤ) : GaussianInt)) :=
      (show α + star α = ((2 * p₀ : ℤ) : GaussianInt) by ext <;> simp [α]; ring) ▸ dvd_add hδ1 hδ2
    have hsub : δ ∣ (((2 * q₀ : ℤ) : GaussianInt)) :=
      (show (α - star α) * (⟨0, -1⟩ : GaussianInt) = ((2 * q₀ : ℤ) : GaussianInt) by
        ext <;> simp [α]; ring) ▸ dvd_mul_of_dvd_left (dvd_sub hδ1 hδ2) _
    have two_sq : ∀ z : ℤ, ((2 * z) * (2 * z)).natAbs = 4 * z.natAbs ^ 2 := fun z ↦ by
      rw [show (2 * z) * (2 * z) = 4 * z ^ 2 by ring, Int.natAbs_mul, Int.natAbs_pow]; rfl
    have hd_p : δ.norm.natAbs ∣ 4 * p₀.natAbs ^ 2 := by
      have h := zsqrtd_norm_natAbs_dvd hadd; rwa [Zsqrtd.norm_intCast, two_sq] at h
    have hd_q : δ.norm.natAbs ∣ 4 * q₀.natAbs ^ 2 := by
      have h := zsqrtd_norm_natAbs_dvd hsub; rwa [Zsqrtd.norm_intCast, two_sq] at h
    have hd_4 : δ.norm.natAbs ∣ 4 := by
      have hgcd_pq : Nat.gcd (4 * p₀.natAbs ^ 2) (4 * q₀.natAbs ^ 2) = 4 := by
        rw [Nat.gcd_mul_left, (hcop.pow 2 2).gcd_eq_one, mul_one]
      exact hgcd_pq ▸ Nat.dvd_gcd hd_p hd_q
    have hd_w : δ.norm.natAbs ∣ w ^ 3 := by
      have h := zsqrtd_norm_natAbs_dvd hδ1
      rwa [hnorm_α, Int.natAbs_pow, Int.natAbs_natCast] at h
    have hcop_4w : Nat.Coprime 4 (w ^ 3) := by
      simpa using (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega) : Nat.Coprime 2 w).pow 2 3
    exact Zsqrtd.norm_eq_one_iff.mp <| Nat.dvd_one.mp <|
      hcop_4w.gcd_eq_one ▸ Nat.dvd_gcd hd_4 hd_w
  let _ : GCDMonoid GaussianInt := EuclideanDomain.gcdMonoid GaussianInt
  obtain ⟨γ, u_i, hγ⟩ := exists_associated_pow_of_mul_eq_pow
    (gcd_isUnit_iff_isRelPrime.mpr hrel) hmul
  obtain ⟨ε, hε⟩ := gaussianInt_unit_is_cube (u_i : GaussianInt) u_i.isUnit
  let β : GaussianInt := γ * ε
  have hβ3 : β ^ 3 = α := by rw [← hγ, hε, ← mul_pow]
  let c₀ := β.re; let d₀ := β.im
  have hcube_expand : (⟨c₀, d₀⟩ : GaussianInt) ^ 3 =
      ⟨c₀ * (c₀ ^ 2 - 3 * d₀ ^ 2), d₀ * (3 * c₀ ^ 2 - d₀ ^ 2)⟩ := by
    ext <;> simp [pow_succ] <;> ring
  have hp₀ : p₀ = c₀ * (c₀ ^ 2 - 3 * d₀ ^ 2) := by
    simpa [α] using (congrArg Zsqrtd.re (hcube_expand.symm.trans hβ3)).symm
  have hq₀ : q₀ = d₀ * (3 * c₀ ^ 2 - d₀ ^ 2) := by
    simpa [α] using (congrArg Zsqrtd.im (hcube_expand.symm.trans hβ3)).symm
  have hnorm3 : (c₀ ^ 2 + d₀ ^ 2) ^ 3 = (w : ℤ) ^ 3 := by
    have h1 := congrArg Zsqrtd.norm hβ3
    have hnorm_β : β.norm = c₀ ^ 2 + d₀ ^ 2 := by
      change (⟨c₀, d₀⟩ : GaussianInt).norm = _; simp [Zsqrtd.norm]; ring
    simpa [pow_succ, Zsqrtd.norm_mul, hnorm_β, hnorm_α] using h1
  have hcd_w : c₀ ^ 2 + d₀ ^ 2 = (w : ℤ) := (by decide : Odd 3).strictMono_pow.injective hnorm3
  have hcop_cd : Nat.Coprime c₀.natAbs d₀.natAbs := by
    refine Nat.coprime_of_dvd' fun p _ hpc hpd ↦ ?_
    have hpp₀ : (p : ℤ) ∣ p₀ := hp₀ ▸ dvd_mul_of_dvd_left (Int.natCast_dvd.mpr hpc) _
    have hpq₀ : (p : ℤ) ∣ q₀ := hq₀ ▸ dvd_mul_of_dvd_left (Int.natCast_dvd.mpr hpd) _
    have h1 := Nat.dvd_gcd (Int.natCast_dvd.mp hpp₀) (Int.natCast_dvd.mp hpq₀)
    rwa [hcop.gcd_eq_one] at h1
  exact ⟨c₀, d₀, hp₀, hcd_w, hcop_cd⟩

private lemma mod9_cube_contradiction {r d s : ℤ} (hr : ¬ (3 : ℤ) ∣ r) :
    3 * d ^ 2 - 16 * (r ^ 3) ^ 2 ≠ s ^ 3 := by
  intro heq
  have hr6_mod9 : ∃ k : ℤ, (r ^ 3) ^ 2 = 9 * k + 1 := by
    let q := r / 3
    rcases (by omega : r = 3 * q + 1 ∨ r = 3 * q + 2) with hr_eq | hr_eq
    · refine ⟨81 * q ^ 6 + 162 * q ^ 5 + 135 * q ^ 4 + 60 * q ^ 3 + 15 * q ^ 2 + 2 * q, ?_⟩
      rw [hr_eq]; ring
    · refine ⟨81 * q ^ 6 + 324 * q ^ 5 + 540 * q ^ 4 + 480 * q ^ 3 + 240 * q ^ 2 + 64 * q + 7, ?_⟩
      rw [hr_eq]; ring
  obtain ⟨kr, hkr⟩ := hr6_mod9
  let qd := d / 3; let qs := s / 3
  have hd_cases : d = 3 * qd ∨ d = 3 * qd + 1 ∨ d = 3 * qd + 2 := by omega
  have hs_cases : s = 3 * qs ∨ s = 3 * qs + 1 ∨ s = 3 * qs + 2 := by omega
  rw [hkr] at heq
  rcases hd_cases with hd | hd | hd <;> rcases hs_cases with hs | hs | hs <;>
    · rw [hd, hs] at heq; ring_nf at heq; omega

private lemma three_nonsquare (n : ℤ) : (3 : ℤ) ≠ n * n := by
  rcases le_or_gt n (-2) with h | h; · nlinarith
  rcases le_or_gt n 1 with h2 | h2 <;> nlinarith

private def nearestIntDiv (n d : ℤ) : ℤ :=
  if d = 0 then 0 else if 0 < d then (2 * n + d) / (2 * d) else -((2 * n - d) / (-2 * d))

private lemma nearestIntDiv_bound (n : ℤ) {d : ℤ} (hd : d ≠ 0) :
    (2 * (n - d * nearestIntDiv n d)) ^ 2 ≤ d ^ 2 := by
  rcases lt_trichotomy d 0 with hlt | rfl | hgt
  · rw [show nearestIntDiv n d = -((2 * n - d) / (-2 * d)) by
      simp [nearestIntDiv, hd, not_lt.mpr hlt.le]]
    let q := (2 * n - d) / (-2 * d); let r := (2 * n - d) % (-2 * d)
    have hdiv := Int.mul_ediv_add_emod (2 * n - d) (-2 * d)
    have hr0 := Int.emod_nonneg (2 * n - d) (by omega : -2 * d ≠ 0)
    have hr1 := Int.emod_lt_of_pos (2 * n - d) (by omega : 0 < -2 * d)
    rw [show 2 * (n - d * (-q)) = r + d by dsimp [q, r]; linarith]; nlinarith
  · exact absurd rfl hd
  · rw [show nearestIntDiv n d = (2 * n + d) / (2 * d) by simp [nearestIntDiv, hd, hgt]]
    let q := (2 * n + d) / (2 * d); let r := (2 * n + d) % (2 * d)
    have hdiv := Int.mul_ediv_add_emod (2 * n + d) (2 * d)
    have hr0 := Int.emod_nonneg (2 * n + d) (by omega : 2 * d ≠ 0)
    have hr1 := Int.emod_lt_of_pos (2 * n + d) (by omega : 0 < 2 * d)
    rw [show 2 * (n - d * q) = r - d by dsimp [q, r]; linarith]; nlinarith

private def zsqrt3Div (x y : Zsqrtd 3) : Zsqrtd 3 :=
  if y = 0 then 0
  else ⟨nearestIntDiv (x * star y).re y.norm, nearestIntDiv (x * star y).im y.norm⟩

private def zsqrt3Mod (x y : Zsqrtd 3) : Zsqrtd 3 := x - y * zsqrt3Div x y

@[instance_reducible]
private noncomputable def zsqrt3EuclideanDomain : EuclideanDomain (Zsqrtd 3) where
  quotient := zsqrt3Div
  quotient_zero a := by simp [zsqrt3Div]
  remainder := zsqrt3Mod
  quotient_mul_add_remainder_eq a b := by simp [zsqrt3Mod]
  r a b := a.norm.natAbs < b.norm.natAbs
  r_wellFounded := (measure (Int.natAbs ∘ Zsqrtd.norm)).wf
  remainder_lt a {b} hb := by
    have hN0 : b.norm ≠ 0 := (Zsqrtd.norm_eq_zero three_nonsquare b).not.mpr hb
    let N : ℤ := b.norm
    let q : Zsqrtd 3 := zsqrt3Div a b
    have hq_def : q = ⟨nearestIntDiv (a * star b).re N, nearestIntDiv (a * star b).im N⟩ := by
      simp [q, zsqrt3Div, hb, N]
    let rem : Zsqrtd 3 := zsqrt3Mod a b
    have hrem_mul : rem * star b = a * star b - q * (N : Zsqrtd 3) := by
      change (a - b * q) * star b = a * star b - q * (b.norm : Zsqrtd 3)
      rw [Zsqrtd.norm_eq_mul_conj b, sub_mul]; ring
    let u_re : ℤ := (rem * star b).re; let u_im : ℤ := (rem * star b).im
    have hu_re : u_re = (a * star b).re - N * nearestIntDiv (a * star b).re N := by
      dsimp only [u_re]; rw [congrArg Zsqrtd.re hrem_mul, hq_def]; simp [mul_comm]
    have hu_im : u_im = (a * star b).im - N * nearestIntDiv (a * star b).im N := by
      dsimp only [u_im]; rw [congrArg Zsqrtd.im hrem_mul, hq_def]; simp [mul_comm]
    have hb_re : (2 * u_re) ^ 2 ≤ N ^ 2 := hu_re ▸ nearestIntDiv_bound _ hN0
    have hb_im : (2 * u_im) ^ 2 ≤ N ^ 2 := hu_im ▸ nearestIntDiv_bound _ hN0
    have h4 : 4 * (rem.norm * N) = (2 * u_re) ^ 2 - 3 * (2 * u_im) ^ 2 := by
      have h1 : rem.norm * N = u_re ^ 2 - 3 * u_im ^ 2 := by
        dsimp only [N]; rw [← Zsqrtd.norm_conj b, ← Zsqrtd.norm_mul]
        simp only [Zsqrtd.norm, u_re, u_im]; ring
      linarith
    have hN2_pos : 0 < N ^ 2 := sq_pos_of_ne_zero hN0
    have hsq_lt : rem.norm ^ 2 < N ^ 2 := by
      have h_up : 4 * (rem.norm * N) ≤ N ^ 2 := by nlinarith [sq_nonneg (2 * u_im)]
      have h_low : -3 * N ^ 2 ≤ 4 * (rem.norm * N) := by nlinarith [sq_nonneg (2 * u_re)]
      have h_prod : 0 ≤ (3 * N ^ 2 - 4 * (rem.norm * N)) * (4 * (rem.norm * N) + 3 * N ^ 2) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    have habs : (rem.norm.natAbs : ℤ) ^ 2 < (N.natAbs : ℤ) ^ 2 := by
      simpa [Int.natAbs_sq] using hsq_lt
    exact Int.ofNat_lt.mp (by
      nlinarith [Nat.cast_nonneg (α := ℤ) rem.norm.natAbs, Nat.cast_nonneg (α := ℤ) N.natAbs])
  mul_left_not_lt a {b} hb := by
    have hN0 : b.norm ≠ 0 := (Zsqrtd.norm_eq_zero three_nonsquare b).not.mpr hb
    rw [Zsqrtd.norm_mul, Int.natAbs_mul]
    exact not_lt.mpr (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hN0)))

private lemma pell_natAbs_step_lt {x y s : ℤ} (hy_ne : y ≠ 0) (hs : s ^ 2 = 1)
    (hxy : x ^ 2 - 3 * y ^ 2 = 1) (hpos : 0 < s * (x * y)) :
    (2 * y - s * x).natAbs < y.natAbs := by
  have hy2_ge : 1 ≤ y ^ 2 := by
    have hz : (1 : ℤ) ≤ (y.natAbs : ℤ) := by exact_mod_cast (Int.natAbs_pos.mpr hy_ne)
    nlinarith [Int.natAbs_sq y]
  have hdiff : (4 * (s * (x * y))) ^ 2 - (6 * y ^ 2 + 1) ^ 2 = 12 * y ^ 4 + 4 * y ^ 2 - 1 := by
    linear_combination 16 * x ^ 2 * y ^ 2 * hs + 16 * y ^ 2 * hxy
  have hlt_lin : 6 * y ^ 2 + 1 < 4 * (s * (x * y)) := by nlinarith [sq_nonneg (y ^ 2 - 1)]
  have hy'_sq : (2 * y - s * x) ^ 2 < y ^ 2 := by
    have hid : (2 * y - s * x) ^ 2 = 7 * y ^ 2 - 4 * (s * (x * y)) + 1 := by
      linear_combination x ^ 2 * hs + hxy
    linarith
  have hz : ((2 * y - s * x).natAbs : ℤ) ^ 2 < (y.natAbs : ℤ) ^ 2 := by
    simpa [Int.natAbs_sq] using hy'_sq
  exact Int.ofNat_lt.mp (by
    nlinarith [Nat.cast_nonneg (α := ℤ) (2 * y - s * x).natAbs, Nat.cast_nonneg (α := ℤ) y.natAbs])

private lemma zsqrt3_pell_mod_cube :
    ∀ n : ℕ, ∀ x y : ℤ, y.natAbs = n → x ^ 2 - 3 * y ^ 2 = 1 →
      ∃ w₀ γ : Zsqrtd 3, (w₀ = ⟨1, 0⟩ ∨ w₀ = ⟨2, 1⟩ ∨ w₀ = ⟨2, -1⟩) ∧ ⟨x, y⟩ = w₀ * γ ^ 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x y hyn hxy
    rcases eq_or_ne n 0 with rfl | hn0
    · have hy0 := Int.natAbs_eq_zero.mp hyn; subst hy0
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show x ^ 2 = 1 ^ 2 by linarith) with rfl | rfl
      · exact ⟨⟨1, 0⟩, ⟨1, 0⟩, Or.inl rfl, by ext <;> simp [pow_succ]⟩
      · exact ⟨⟨1, 0⟩, ⟨-1, 0⟩, Or.inl rfl, by ext <;> simp [pow_succ]⟩
    · have hy_ne : y ≠ 0 := fun hy0 ↦ hn0 (by simp [← hyn, hy0])
      have hx_ne : x ≠ 0 := fun hx0 ↦ by rw [hx0] at hxy; nlinarith [sq_nonneg y]
      rcases lt_or_gt_of_ne (mul_ne_zero hx_ne hy_ne) with hneg | hpos
      · let x' : ℤ := 2 * x + 3 * y; let y' : ℤ := 2 * y + x
        have hlt : y'.natAbs < n := by
          have := pell_natAbs_step_lt (s := -1) hy_ne (by norm_num) hxy (by linarith)
          simpa [y', hyn] using this
        obtain ⟨w₀, γ, hw₀, hγ⟩ := ih y'.natAbs hlt x' y' rfl
          (by dsimp [x', y']; linear_combination hxy)
        rw [show (⟨x, y⟩ : Zsqrtd 3) = ⟨2, -1⟩ * ⟨x', y'⟩ by ext <;> simp [x', y'] <;> ring, hγ]
        rcases hw₀ with rfl | rfl | rfl
        · exact ⟨⟨2, -1⟩, γ, Or.inr (Or.inr rfl), by ext <;> simp⟩
        · exact ⟨⟨1, 0⟩, γ, Or.inl rfl, by ext <;> simp <;> ring⟩
        · exact ⟨⟨2, 1⟩, ⟨2, -1⟩ * γ, Or.inr (Or.inl rfl), by ext <;> simp [pow_succ] <;> ring⟩
      · let x' : ℤ := 2 * x - 3 * y; let y' : ℤ := 2 * y - x
        have hlt : y'.natAbs < n := by
          have := pell_natAbs_step_lt (s := 1) hy_ne (by norm_num) hxy (by linarith)
          simpa [y', hyn] using this
        obtain ⟨w₀, γ, hw₀, hγ⟩ := ih y'.natAbs hlt x' y' rfl
          (by dsimp [x', y']; linear_combination hxy)
        rw [show (⟨x, y⟩ : Zsqrtd 3) = ⟨2, 1⟩ * ⟨x', y'⟩ by ext <;> simp [x', y'] <;> ring, hγ]
        rcases hw₀ with rfl | rfl | rfl
        · exact ⟨⟨2, 1⟩, γ, Or.inr (Or.inl rfl), by ext <;> simp⟩
        · exact ⟨⟨2, -1⟩, ⟨2, 1⟩ * γ, Or.inr (Or.inr rfl), by ext <;> simp [pow_succ] <;> ring⟩
        · exact ⟨⟨1, 0⟩, γ, Or.inl rfl, by ext <;> simp <;> ring⟩

private lemma zsqrt3_unit_mod_cube (u : Zsqrtd 3) (hu : IsUnit u) :
    ∃ w₀ γ : Zsqrtd 3, (w₀ = ⟨1, 0⟩ ∨ w₀ = ⟨2, 1⟩ ∨ w₀ = ⟨2, -1⟩) ∧ u = w₀ * γ ^ 3 := by
  have hnorm_abs : u.norm.natAbs = 1 := Zsqrtd.norm_eq_one_iff.mpr hu
  have hdef : u.norm = u.re ^ 2 - 3 * u.im ^ 2 := by simp [Zsqrtd.norm]; ring
  have hnorm1 : u.re ^ 2 - 3 * u.im ^ 2 = 1 := by
    rcases (by rcases Int.natAbs_eq u.norm with h | h <;> omega : u.norm = 1 ∨ u.norm = -1)
      with h1 | hm1
    · linarith
    · exfalso
      have hm : u.re ^ 2 - 3 * u.im ^ 2 = -1 := by linarith
      let q := u.re / 3
      rcases (by omega : u.re = 3 * q ∨ u.re = 3 * q + 1 ∨ u.re = 3 * q + 2) with h | h | h <;>
        · rw [h] at hm; ring_nf at hm; omega
  exact zsqrt3_pell_mod_cube u.im.natAbs u.re u.im rfl hnorm1

private lemma zsqrt3_factor_pell_cube {d₀ a₁ b₁ : ℤ} (hd_odd : d₀ % 2 = 1)
    (hd_not3 : ¬ (3 : ℤ) ∣ d₀) (hcop : Nat.Coprime a₁.natAbs d₀.natAbs)
    (heq : d₀ ^ 2 - 432 * a₁ ^ 6 = b₁ ^ 3) :
    ∃ x y : ℤ, x ≠ 0 ∧ 4 * a₁ ^ 3 = y * (x ^ 2 + y ^ 2) := by
  let β : Zsqrtd 3 := ⟨d₀, 12 * a₁ ^ 3⟩
  have hmul : β * star β = (b₁ : Zsqrtd 3) ^ 3 := by
    rw [show ((b₁ : Zsqrtd 3) ^ 3) = (((b₁ ^ 3 : ℤ)) : Zsqrtd 3) by norm_cast]
    ext
    · simp only [β, Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.re_intCast]
      linarith [heq, show d₀ * d₀ + 3 * (12 * a₁ ^ 3) * -(12 * a₁ ^ 3) = d₀ ^ 2 - 432 * a₁ ^ 6
        by ring]
    · simp only [β, Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.im_intCast]; ring
  have hrel : IsRelPrime β (star β) := by
    intro δ hδ1 hδ2
    have hadd : δ ∣ (((2 * d₀ : ℤ) : Zsqrtd 3)) := by
      have h1 : β + star β = ((2 * d₀ : ℤ) : Zsqrtd 3) := by
        ext <;> simp only [β, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_star, Zsqrtd.im_star,
          Zsqrtd.re_intCast, Zsqrtd.im_intCast] <;> ring
      exact h1 ▸ dvd_add hδ1 hδ2
    have hsub : δ ∣ (((72 * a₁ ^ 3 : ℤ) : Zsqrtd 3)) := by
      have h2 : (β - star β) * (⟨0, 1⟩ : Zsqrtd 3) = ((72 * a₁ ^ 3 : ℤ) : Zsqrtd 3) := by
        ext <;> simp only [β, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_sub, Zsqrtd.im_sub,
          Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.re_intCast, Zsqrtd.im_intCast] <;> ring
      exact h2 ▸ dvd_mul_of_dvd_left (dvd_sub hδ1 hδ2) _
    have hd_d : δ.norm.natAbs ∣ 4 * d₀.natAbs ^ 2 := by
      have h := zsqrtd_norm_natAbs_dvd hadd; rw [Zsqrtd.norm_intCast] at h
      have hrhs : ((2 * d₀) * (2 * d₀)).natAbs = 4 * d₀.natAbs ^ 2 := by
        rw [show (2 * d₀) * (2 * d₀) = 4 * d₀ ^ 2 by ring, Int.natAbs_mul, Int.natAbs_pow]; rfl
      rwa [hrhs] at h
    have hd_a : δ.norm.natAbs ∣ 5184 * a₁.natAbs ^ 6 := by
      have h := zsqrtd_norm_natAbs_dvd hsub; rw [Zsqrtd.norm_intCast] at h
      have hrhs : ((72 * a₁ ^ 3) * (72 * a₁ ^ 3)).natAbs = 5184 * a₁.natAbs ^ 6 := by
        rw [show (72 * a₁ ^ 3) * (72 * a₁ ^ 3) = 5184 * a₁ ^ 6 by ring, Int.natAbs_mul,
          Int.natAbs_pow]; rfl
      rwa [hrhs] at h
    have hd_odd_norm : δ.norm.natAbs % 2 = 1 := by
      have hβ_odd : β.norm % 2 = 1 := by
        rw [show β.norm = d₀ ^ 2 - 432 * a₁ ^ 6 by simp [β, Zsqrtd.norm]; ring,
          show d₀ = 2 * (d₀ / 2) + 1 by omega]; ring_nf; omega
      have hβ_abs_odd : β.norm.natAbs % 2 = 1 := by
        rcases Int.natAbs_eq β.norm with h | h <;> omega
      obtain ⟨k, hk⟩ := zsqrtd_norm_natAbs_dvd hδ1
      rcases Nat.mod_two_eq_zero_or_one δ.norm.natAbs with h0 | h1
      · exfalso; obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero h0; rw [hm, mul_assoc] at hk; omega
      · exact h1
    have hd_one : δ.norm.natAbs = 1 := by
      by_contra hne1
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne1
      have hp_ne2 : p ≠ 2 := by rintro rfl; omega
      have hp2 : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr fun h ↦
        hp_ne2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one)
      have hp_dvd_d : p ∣ d₀.natAbs := hp.dvd_of_dvd_pow <|
        (show Nat.Coprime p 4 by simpa using hp2.pow_right 2).dvd_of_dvd_mul_left (hpd.trans hd_d)
      have hp_ne3 : p ≠ 3 := by rintro rfl; exact hd_not3 (Int.natCast_dvd.mpr hp_dvd_d)
      have hp3 : Nat.Coprime p 3 := hp.coprime_iff_not_dvd.mpr fun h ↦
        hp_ne3 ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp h |>.resolve_left hp.ne_one)
      have hp5184 : Nat.Coprime p 5184 := by
        rw [show 5184 = 2 ^ 6 * 3 ^ 4 by norm_num]
        exact (hp2.pow_right 6).mul_right (hp3.pow_right 4)
      have hp_dvd_a : p ∣ a₁.natAbs :=
        hp.dvd_of_dvd_pow (hp5184.dvd_of_dvd_mul_left (hpd.trans hd_a))
      exact hp.ne_one <| Nat.dvd_one.mp <| hcop.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd_a hp_dvd_d
    exact Zsqrtd.norm_eq_one_iff.mp hd_one
  let _ : EuclideanDomain (Zsqrtd 3) := zsqrt3EuclideanDomain
  let _ : GCDMonoid (Zsqrtd 3) := EuclideanDomain.gcdMonoid (Zsqrtd 3)
  obtain ⟨γ₀, u_z, hγ₀⟩ := exists_associated_pow_of_mul_eq_pow
    (gcd_isUnit_iff_isRelPrime.mpr hrel) hmul
  obtain ⟨w₀, ε₀, hw₀, hu_z⟩ := zsqrt3_unit_mod_cube (u_z : Zsqrtd 3) u_z.isUnit
  let τ : Zsqrtd 3 := γ₀ * ε₀
  have hβ_eq : β = w₀ * τ ^ 3 := by
    rw [← hγ₀, hu_z, mul_pow]; ring
  let x := τ.re; let y := τ.im
  have hτ_cube : τ ^ 3 = ⟨x * (x ^ 2 + 9 * y ^ 2), 3 * y * (x ^ 2 + y ^ 2)⟩ := by
    change (⟨x, y⟩ : Zsqrtd 3) ^ 3 = _; ext <;> simp [pow_succ] <;> ring
  rw [hτ_cube] at hβ_eq
  have prime3_int : Prime (3 : ℤ) := Int.prime_three
  rcases hw₀ with rfl | rfl | rfl
  · have hre : d₀ = x * (x ^ 2 + 9 * y ^ 2) := by
      have h := congrArg Zsqrtd.re hβ_eq; dsimp only [β, Zsqrtd.re_mul] at h; linarith
    have him : 12 * a₁ ^ 3 = 3 * y * (x ^ 2 + y ^ 2) := by
      have h := congrArg Zsqrtd.im hβ_eq; dsimp only [β, Zsqrtd.im_mul] at h; linarith
    exact ⟨x, y, fun hx0 ↦ by rw [hx0, zero_mul] at hre; omega, by linarith⟩
  · exfalso
    have hre : d₀ = 2 * (x * (x ^ 2 + 9 * y ^ 2)) + 3 * (3 * y * (x ^ 2 + y ^ 2)) := by
      have h := congrArg Zsqrtd.re hβ_eq; dsimp only [β, Zsqrtd.re_mul] at h; linarith
    have him : 12 * a₁ ^ 3 = x * (x ^ 2 + 9 * y ^ 2) + 2 * (3 * y * (x ^ 2 + y ^ 2)) := by
      have h := congrArg Zsqrtd.im hβ_eq; dsimp only [β, Zsqrtd.im_mul] at h; linarith
    obtain ⟨kx, hkx⟩ := prime3_int.dvd_of_dvd_pow
      (⟨4 * a₁ ^ 3 - 3 * x * y ^ 2 - 2 * y * (x ^ 2 + y ^ 2), by linarith⟩ : (3 : ℤ) ∣ x ^ 3)
    exact hd_not3 ⟨2 * kx * (x ^ 2 + 9 * y ^ 2) + 3 * y * (x ^ 2 + y ^ 2), by rw [hre, hkx]; ring⟩
  · exfalso
    have hre : d₀ = 2 * (x * (x ^ 2 + 9 * y ^ 2)) - 3 * (3 * y * (x ^ 2 + y ^ 2)) := by
      have h := congrArg Zsqrtd.re hβ_eq; dsimp only [β, Zsqrtd.re_mul] at h; linarith
    have him : 12 * a₁ ^ 3 = -(x * (x ^ 2 + 9 * y ^ 2)) + 2 * (3 * y * (x ^ 2 + y ^ 2)) := by
      have h := congrArg Zsqrtd.im hβ_eq; dsimp only [β, Zsqrtd.im_mul] at h; linarith
    obtain ⟨kx, hkx⟩ := prime3_int.dvd_of_dvd_pow
      (⟨2 * y * (x ^ 2 + y ^ 2) - 4 * a₁ ^ 3 - 3 * x * y ^ 2, by linarith⟩ : (3 : ℤ) ∣ x ^ 3)
    exact hd_not3 ⟨2 * kx * (x ^ 2 + 9 * y ^ 2) - 3 * y * (x ^ 2 + y ^ 2), by rw [hre, hkx]; ring⟩

private lemma step4_reduce_3adic {c₀ d₀ : ℤ} {v w : ℕ} (hv_pos : 0 < v) (hw_odd : w % 2 = 1)
    (hcd_w : c₀ ^ 2 + d₀ ^ 2 = (w : ℤ)) (hcop_cd : Nat.Coprime c₀.natAbs d₀.natAbs)
    (hv3_eq : 2 * c₀ * (c₀ ^ 2 - 3 * d₀ ^ 2) = -(v : ℤ) ^ 3) :
    ∃ a₁ b₁ : ℤ, a₁ ≠ 0 ∧ d₀ % 2 = 1 ∧ ¬ (3 : ℤ) ∣ d₀ ∧ c₀ = 36 * a₁ ^ 3 ∧
      Nat.Coprime a₁.natAbs d₀.natAbs ∧ d₀ ^ 2 - 432 * a₁ ^ 6 = b₁ ^ 3 := by
  have hv_even : v % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one v with h0 | h1
    · exact h0
    · exfalso
      have hv_split : (v : ℤ) = 2 * (v / 2 : ℤ) + 1 := by omega
      rw [hv_split] at hv3_eq; ring_nf at hv3_eq; omega
  let v₁ : ℕ := v / 2
  have hv_2v₁ : v = 2 * v₁ := by omega
  have hv₁_pos : 0 < v₁ := by omega
  have hc₀_eq4 : c₀ * (c₀ ^ 2 - 3 * d₀ ^ 2) = -4 * (v₁ : ℤ) ^ 3 := by
    have hv3_sub : (v : ℤ) ^ 3 = 8 * (v₁ : ℤ) ^ 3 := by rw [hv_2v₁]; push_cast; ring
    linarith
  have hcd_parity : c₀ % 4 = 0 ∧ d₀ % 2 = 1 := by
    have hw_z_odd : (w : ℤ) % 2 = 1 := by exact_mod_cast hw_odd
    let qc := c₀ / 4
    have hrc : c₀ = 4 * qc ∨ c₀ = 4 * qc + 1 ∨ c₀ = 4 * qc + 2 ∨ c₀ = 4 * qc + 3 := by omega
    let qd := d₀ / 2
    have hrd : d₀ = 2 * qd ∨ d₀ = 2 * qd + 1 := by omega
    rcases hrc with hc0 | hc1 | hc2 | hc3 <;> rcases hrd with hd0 | hd1
    · exfalso; rw [hc0, hd0] at hcd_w; ring_nf at hcd_w; omega
    · omega
    · exfalso; rw [hc1, hd0] at hc₀_eq4; ring_nf at hc₀_eq4; omega
    · exfalso; rw [hc1, hd1] at hcd_w; ring_nf at hcd_w; omega
    · exfalso; rw [hc2, hd0] at hcd_w; ring_nf at hcd_w; omega
    · exfalso; rw [hc2, hd1] at hc₀_eq4; ring_nf at hc₀_eq4; omega
    · exfalso; rw [hc3, hd0] at hc₀_eq4; ring_nf at hc₀_eq4; omega
    · exfalso; rw [hc3, hd1] at hcd_w; ring_nf at hcd_w; omega
  rcases hcd_parity with ⟨hc₀_mod4, hd₀_odd⟩
  let c₁ : ℤ := c₀ / 4
  have hc₀_4c₁ : c₀ = 4 * c₁ := by omega
  have hv₁_eq : c₁ * (3 * d₀ ^ 2 - 16 * c₁ ^ 2) = (v₁ : ℤ) ^ 3 := by
    rw [hc₀_4c₁] at hc₀_eq4; linarith
  have hc₁_ne0 : c₁ ≠ 0 := fun hc₁0 ↦ by
    rw [hc₁0, zero_mul] at hv₁_eq
    linarith [pow_pos (Nat.cast_pos.mpr hv₁_pos : (0 : ℤ) < v₁) 3]
  have hcop_c₁d₀ : Nat.Coprime c₁.natAbs d₀.natAbs := by
    refine Nat.coprime_of_dvd' fun p _ hpc₁ hpd₀ ↦ ?_
    have hpc₀ : p ∣ c₀.natAbs := by rw [hc₀_4c₁, Int.natAbs_mul]; exact dvd_mul_of_dvd_right hpc₁ _
    have h1 : p ∣ Nat.gcd c₀.natAbs d₀.natAbs := Nat.dvd_gcd hpc₀ hpd₀
    rwa [hcop_cd.gcd_eq_one] at h1
  have h3_dvd_c₁ : (3 : ℤ) ∣ c₁ := by
    by_contra hnot3
    have hcop_mod9 : Nat.Coprime c₁.natAbs (3 * d₀ ^ 2 - 16 * c₁ ^ 2).natAbs := by
      refine Nat.coprime_of_dvd' fun p hp hpc₁ hp_rhs ↦ ?_
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hpc₁_z : (p : ℤ) ∣ c₁ := Int.natCast_dvd.mpr hpc₁
      have hprhs_z : (p : ℤ) ∣ 3 * d₀ ^ 2 - 16 * c₁ ^ 2 := Int.natCast_dvd.mpr hp_rhs
      have hp_3d2 : (p : ℤ) ∣ 3 * d₀ ^ 2 := by
        have : 3 * d₀ ^ 2 = (3 * d₀ ^ 2 - 16 * c₁ ^ 2) + 16 * c₁ * c₁ := by ring
        rw [this]; exact dvd_add hprhs_z (dvd_mul_of_dvd_right hpc₁_z _)
      rcases hp_int.dvd_or_dvd hp_3d2 with hp3 | hpd2
      · have hp_eq3 : p = 3 := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp
          (Int.natCast_dvd.mp hp3) |>.resolve_left hp.ne_one
        rw [hp_eq3] at hpc₁_z
        exact False.elim (hnot3 (by simpa using hpc₁_z))
      · have hpd : p ∣ d₀.natAbs := Int.natCast_dvd.mp (hp_int.dvd_of_dvd_pow hpd2)
        have h1 : p ∣ Nat.gcd c₁.natAbs d₀.natAbs := Nat.dvd_gcd hpc₁ hpd
        rwa [hcop_c₁d₀.gcd_eq_one] at h1
    obtain ⟨⟨r, hr⟩, ⟨s_c, hs_c⟩⟩ := int_exists_cube_of_mul_eq_cube hcop_mod9 hv₁_eq
    have hr_not3 : ¬ (3 : ℤ) ∣ r := fun h3r ↦ hnot3 (hr ▸ dvd_pow h3r (by decide : 3 ≠ 0))
    exact mod9_cube_contradiction hr_not3 (hr ▸ hs_c)
  obtain ⟨c₂, hc₁_3c₂⟩ := h3_dvd_c₁
  have hd₀_not3 : ¬ (3 : ℤ) ∣ d₀ := fun h3d ↦ by
    have h3c₁ : 3 ∣ c₁.natAbs := by rw [hc₁_3c₂, Int.natAbs_mul]; exact dvd_mul_right 3 _
    have h3g : 3 ∣ Nat.gcd c₁.natAbs d₀.natAbs := Nat.dvd_gcd h3c₁ (Int.natCast_dvd.mp h3d)
    rw [hcop_c₁d₀.gcd_eq_one] at h3g; omega
  have hv₁_9 : (v₁ : ℤ) ^ 3 = 9 * c₂ * (d₀ ^ 2 - 48 * c₂ ^ 2) := by rw [hc₁_3c₂] at hv₁_eq; linarith
  have prime3_int : Prime (3 : ℤ) := Int.prime_three
  have h3_v₁ : 3 ∣ v₁ := by
    have h3_v₁3 : (3 : ℤ) ∣ (v₁ : ℤ) ^ 3 := ⟨3 * c₂ * (d₀ ^ 2 - 48 * c₂ ^ 2), by linarith⟩
    exact Int.natCast_dvd.mp (prime3_int.dvd_of_dvd_pow h3_v₁3)
  obtain ⟨v₂, hv₁_3v₂⟩ := h3_v₁
  have hv₂_3 : 3 * (v₂ : ℤ) ^ 3 = c₂ * (d₀ ^ 2 - 48 * c₂ ^ 2) := by
    have hv₁_sub : (v₁ : ℤ) ^ 3 = 27 * (v₂ : ℤ) ^ 3 := by rw [hv₁_3v₂]; push_cast; ring
    linarith
  have h3_c₂ : (3 : ℤ) ∣ c₂ := by
    rcases prime3_int.dvd_or_dvd ⟨(v₂ : ℤ) ^ 3, hv₂_3.symm⟩ with hc₂ | hrhs
    · exact hc₂
    · exfalso
      have h3d2 : (3 : ℤ) ∣ d₀ ^ 2 := by
        rw [show d₀ ^ 2 = (d₀ ^ 2 - 48 * c₂ ^ 2) + 3 * (16 * c₂ ^ 2) by ring]
        exact dvd_add hrhs (dvd_mul_right 3 _)
      exact hd₀_not3 (prime3_int.dvd_of_dvd_pow h3d2)
  obtain ⟨c₃, hc₂_3c₃⟩ := h3_c₂
  have hv₂_eq : c₃ * (d₀ ^ 2 - 432 * c₃ ^ 2) = (v₂ : ℤ) ^ 3 := by rw [hc₂_3c₃] at hv₂_3; linarith
  have hc₃_ne0 : c₃ ≠ 0 := fun hc₃0 ↦ hc₁_ne0 (by rw [hc₁_3c₂, hc₂_3c₃, hc₃0]; norm_num)
  have c₃_dvd_c₁ : ∀ {p : ℕ}, p ∣ c₃.natAbs → p ∣ c₁.natAbs := fun hp ↦ by
    have h9 : c₁.natAbs = 9 * c₃.natAbs := by
      have : c₁ = 9 * c₃ := by rw [hc₁_3c₂, hc₂_3c₃]; ring
      rw [this, Int.natAbs_mul]; rfl
    exact h9 ▸ dvd_mul_of_dvd_right hp 9
  have hcop_c₃_rhs : Nat.Coprime c₃.natAbs (d₀ ^ 2 - 432 * c₃ ^ 2).natAbs := by
    refine Nat.coprime_of_dvd' fun p hp hpc₃ hprhs ↦ ?_
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hpd2 : (p : ℤ) ∣ d₀ ^ 2 := by
      rw [show d₀ ^ 2 = (d₀ ^ 2 - 432 * c₃ ^ 2) + 432 * c₃ * c₃ by ring]
      exact dvd_add (Int.natCast_dvd.mpr hprhs)
        (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr hpc₃) _)
    have hpd : p ∣ d₀.natAbs := Int.natCast_dvd.mp (hp_int.dvd_of_dvd_pow hpd2)
    have h1 : p ∣ Nat.gcd c₁.natAbs d₀.natAbs := Nat.dvd_gcd (c₃_dvd_c₁ hpc₃) hpd
    rwa [hcop_c₁d₀.gcd_eq_one] at h1
  obtain ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ := int_exists_cube_of_mul_eq_cube hcop_c₃_rhs hv₂_eq
  have ha₁_ne0 : a₁ ≠ 0 := fun ha₁0 ↦ hc₃_ne0 (by rw [ha₁, ha₁0]; norm_num)
  have hc₀_36 : c₀ = 36 * a₁ ^ 3 := by rw [hc₀_4c₁, hc₁_3c₂, hc₂_3c₃, ha₁]; ring
  have hpell_cube : d₀ ^ 2 - 432 * a₁ ^ 6 = b₁ ^ 3 := by
    linarith [hb₁, show c₃ ^ 2 = a₁ ^ 6 by rw [ha₁]; ring]
  have hcop_a₁d₀ : Nat.Coprime a₁.natAbs d₀.natAbs := by
    refine Nat.coprime_of_dvd' fun p _ hpa₁ hpd₀ ↦ ?_
    have hpc₃ : p ∣ c₃.natAbs := by rw [ha₁, Int.natAbs_pow]; exact dvd_pow hpa₁ (by decide : 3 ≠ 0)
    have h1 : p ∣ Nat.gcd c₁.natAbs d₀.natAbs := Nat.dvd_gcd (c₃_dvd_c₁ hpc₃) hpd₀
    rwa [hcop_c₁d₀.gcd_eq_one] at h1
  exact ⟨a₁, b₁, ha₁_ne0, hd₀_odd, hd₀_not3, hc₀_36, hcop_a₁d₀, hpell_cube⟩

private lemma descent_bound {a₁ c₀ d₀ : ℤ} {v w u : ℕ} (ha₁ : a₁ ≠ 0) (hv_pos : 0 < v)
    (hvw : v * w = u) (hc₀ : c₀ = 36 * a₁ ^ 3) (hcd_w : c₀ ^ 2 + d₀ ^ 2 = (w : ℤ)) :
    2 * a₁.natAbs < u := by
  let t : ℤ := a₁.natAbs
  have ht_pos : 0 < a₁.natAbs := Int.natAbs_pos.mpr ha₁
  have ht1 : (1 : ℤ) ≤ t := by dsimp [t]; omega
  have ht_pow : t ≤ t ^ 6 := by
    have hmul := mul_le_mul_of_nonneg_left (one_le_pow₀ ht1 : 1 ≤ t ^ 5) (by linarith : 0 ≤ t)
    linarith [show t * t ^ 5 = t ^ 6 by ring]
  have ht6_eq : t ^ 6 = (a₁ ^ 3) ^ 2 := by
    rw [show t ^ 6 = (t ^ 2) ^ 3 by ring, Int.natAbs_sq a₁]; ring
  have hw_ge : 1296 * t ≤ (w : ℤ) := by
    have hc₀_sq : c₀ ^ 2 = 1296 * t ^ 6 := by rw [hc₀, mul_pow, ← ht6_eq]; ring
    linarith [sq_nonneg d₀, hcd_w]
  have hu_ge_w : (w : ℤ) ≤ (u : ℤ) := by
    rw [← hvw, Nat.cast_mul]
    simpa using mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ v) (Nat.cast_nonneg w)
  refine Int.ofNat_lt.mp ?_
  rw [Nat.cast_mul, Nat.cast_ofNat]; dsimp [t] at *; linarith

private lemma no_primitive_solution :
    ∀ u : ℕ, ∀ a b : ℤ, 0 < u → a ≠ b → Nat.gcd (Nat.gcd a.natAbs b.natAbs) u = 1 →
      (a + b) * (a ^ 2 + b ^ 2) ≠ -2 * (u : ℤ) ^ 3 := by
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro a b hu hab hgcd heq
    -- Step 1: Both `a` and `b` are odd.
    have hab_odd : a % 2 = 1 ∧ b % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one a with ha0 | ha1 <;>
        rcases Int.emod_two_eq_zero_or_one b with hb0 | hb1
      · exfalso
        let ka := a / 2; let kb := b / 2
        have ha_eq : a = 2 * ka := by omega
        have hb_eq : b = 2 * kb := by omega
        have hu3 : (u : ℤ) ^ 3 = -4 * ((ka + kb) * (ka ^ 2 + kb ^ 2)) := by
          rw [ha_eq, hb_eq] at heq; linarith
        have hu_even : u % 2 = 0 := by
          rcases Nat.mod_two_eq_zero_or_one u with h0 | h1; · exact h0
          exfalso; rw [show (u : ℤ) = 2 * (u / 2 : ℤ) + 1 by omega] at hu3; ring_nf at hu3; omega
        have h2a : 2 ∣ a.natAbs := by rw [ha_eq, Int.natAbs_mul]; exact dvd_mul_right 2 _
        have h2b : 2 ∣ b.natAbs := by rw [hb_eq, Int.natAbs_mul]; exact dvd_mul_right 2 _
        have := Nat.dvd_gcd (Nat.dvd_gcd h2a h2b) (by omega : 2 ∣ u)
        omega
      · exfalso; rw [show a = 2 * (a / 2) by omega, show b = 2 * (b / 2) + 1 by omega] at heq
        ring_nf at heq; omega
      · exfalso; rw [show a = 2 * (a / 2) + 1 by omega, show b = 2 * (b / 2) by omega] at heq
        ring_nf at heq; omega
      · exact ⟨ha1, hb1⟩
    rcases hab_odd with ⟨ha_odd, hb_odd⟩
    -- Step 2: Split `u ^ 3 = s * m` into coprime positive integer cubes `v ^ 3` and `w ^ 3`.
    let ka := a / 2; let kb := b / 2
    let m : ℤ := 2 * (ka ^ 2 + ka + kb ^ 2 + kb) + 1
    have ha2b2 : a ^ 2 + b ^ 2 = 2 * m := by
      dsimp [m]; rw [show a = 2 * ka + 1 by omega, show b = 2 * kb + 1 by omega]; ring
    have hm_pos : 0 < m := by
      have := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (by omega : a ≠ 0)) (sq_nonneg b)
      linarith
    let s : ℤ := -(a + b)
    have hsm : s * m = (u : ℤ) ^ 3 := by
      dsimp [s]; linarith [heq, show (a + b) * (a ^ 2 + b ^ 2) = (a + b) * (2 * m) by rw [ha2b2]]
    have hs_pos : 0 < s := by nlinarith [pow_pos (Nat.cast_pos.mpr hu : (0 : ℤ) < u) 3]
    have hm_odd : m.natAbs % 2 = 1 := by
      have := Int.natAbs_of_nonneg hm_pos.le; have : m % 2 = 1 := by dsimp [m]; omega
      omega
    have hsm_nat : s.natAbs * m.natAbs = u ^ 3 := by
      rw [← Int.natAbs_mul, hsm, Int.natAbs_pow, Int.natAbs_natCast]
    have hcop_sm : Nat.Coprime s.natAbs m.natAbs := by
      refine Nat.coprime_of_dvd' fun p hp hps hpm ↦ ?_
      have hp_ne2 : p ≠ 2 := by rintro rfl; omega
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hps_z : (p : ℤ) ∣ a + b := dvd_neg.mp (by simpa [s] using Int.natCast_dvd.mpr hps)
      have hpm_z : (p : ℤ) ∣ a ^ 2 + b ^ 2 :=
        ha2b2 ▸ dvd_mul_of_dvd_right (Int.natCast_dvd.mpr hpm) 2
      have hdiff2 : (p : ℤ) ∣ (a - b) ^ 2 := by
        rw [show (a - b) ^ 2 = 2 * (a ^ 2 + b ^ 2) - (a + b) * (a + b) by ring]
        exact dvd_sub (dvd_mul_of_dvd_right hpm_z 2) (dvd_mul_of_dvd_left hps_z _)
      have hp_sub : (p : ℤ) ∣ a - b := hp_int.dvd_of_dvd_pow hdiff2
      have hp_2a : (p : ℤ) ∣ 2 * a := by
        rw [show 2 * a = (a + b) + (a - b) by ring]; exact dvd_add hps_z hp_sub
      have hp_2b : (p : ℤ) ∣ 2 * b := by
        rw [show 2 * b = (a + b) - (a - b) by ring]; exact dvd_sub hps_z hp_sub
      have hp_not2 : ¬ (p : ℤ) ∣ 2 := fun h2 ↦
        hp_ne2 ((Nat.dvd_prime Nat.prime_two).mp (Int.natCast_dvd.mp h2) |>.resolve_left hp.ne_one)
      have hpa : p ∣ a.natAbs :=
        Int.natCast_dvd.mp ((hp_int.dvd_or_dvd hp_2a).resolve_left hp_not2)
      have hpb : p ∣ b.natAbs :=
        Int.natCast_dvd.mp ((hp_int.dvd_or_dvd hp_2b).resolve_left hp_not2)
      have hpu : p ∣ u := hp.dvd_of_dvd_pow (hsm_nat ▸ dvd_mul_of_dvd_left hps _)
      have hpg := Nat.dvd_gcd (Nat.dvd_gcd hpa hpb) hpu
      rwa [hgcd] at hpg
    have hunit_sm : IsUnit (GCDMonoid.gcd s.natAbs m.natAbs) := by
      change IsUnit (Nat.gcd s.natAbs m.natAbs); rw [hcop_sm.gcd_eq_one]; exact isUnit_one
    have hunit_ms : IsUnit (GCDMonoid.gcd m.natAbs s.natAbs) := by
      change IsUnit (Nat.gcd m.natAbs s.natAbs); rw [hcop_sm.symm.gcd_eq_one]; exact isUnit_one
    obtain ⟨v, hv⟩ := exists_eq_pow_of_mul_eq_pow hunit_sm hsm_nat
    obtain ⟨w, hw⟩ := exists_eq_pow_of_mul_eq_pow hunit_ms (mul_comm s.natAbs m.natAbs ▸ hsm_nat)
    have hvw_eq_u : v * w = u :=
      Nat.pow_left_injective (by decide : 3 ≠ 0) (by dsimp only; rw [mul_pow, ← hv, ← hw, hsm_nat])
    have hv_pos : 0 < v := by
      rcases eq_or_ne v 0 with rfl | hv0; · simp at hvw_eq_u; omega
      exact Nat.pos_of_ne_zero hv0
    have hw_odd : w % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one w with h0 | h1
      · exfalso; obtain ⟨kw, rfl⟩ := Nat.dvd_of_mod_eq_zero h0
        have : (2 * kw) ^ 3 % 2 = 0 := by ring_nf; omega
        omega
      · exact h1
    have hab_sum : a + b = -(v : ℤ) ^ 3 := by
      have hv_z : s = (v : ℤ) ^ 3 := by
        rw [← Int.natAbs_of_nonneg hs_pos.le, hv, Nat.cast_pow]
      dsimp [s] at hv_z; linarith
    have hm_z : m = (w : ℤ) ^ 3 := by
      rw [← Int.natAbs_of_nonneg hm_pos.le, hw, Nat.cast_pow]
    -- Step 3: Factor `p₀ ^ 2 + q₀ ^ 2 = w ^ 3` in `GaussianInt`.
    let p₀ : ℤ := (a + b) / 2; let q₀ : ℤ := (a - b) / 2
    have hp₀_2 : 2 * p₀ = a + b := by omega
    have hq₀_2 : 2 * q₀ = a - b := by omega
    have hpq_sum : p₀ ^ 2 + q₀ ^ 2 = (w : ℤ) ^ 3 := by
      have h4 : 4 * (p₀ ^ 2 + q₀ ^ 2) = 4 * (w : ℤ) ^ 3 := by
        calc
          4 * (p₀ ^ 2 + q₀ ^ 2) = (2 * p₀) ^ 2 + (2 * q₀) ^ 2 := by ring
          _ = (a + b) ^ 2 + (a - b) ^ 2 := by rw [hp₀_2, hq₀_2]
          _ = 2 * (a ^ 2 + b ^ 2) := by ring
          _ = 4 * (w : ℤ) ^ 3 := by rw [ha2b2, hm_z]; ring
      linarith
    have hcop_pq : Nat.Coprime p₀.natAbs q₀.natAbs := by
      refine Nat.coprime_of_dvd' fun p hp hpp hpq ↦ ?_
      have hpp_z : (p : ℤ) ∣ p₀ := Int.natCast_dvd.mpr hpp
      have hpq_z : (p : ℤ) ∣ q₀ := Int.natCast_dvd.mpr hpq
      have hpa : p ∣ a.natAbs :=
        Int.natCast_dvd.mp ((show p₀ + q₀ = a by linarith) ▸ dvd_add hpp_z hpq_z)
      have hpb : p ∣ b.natAbs :=
        Int.natCast_dvd.mp ((show p₀ - q₀ = b by linarith) ▸ dvd_sub hpp_z hpq_z)
      have hpw3_z : (p : ℤ) ∣ (w : ℤ) ^ 3 := by
        rw [← hpq_sum, sq, sq]
        exact dvd_add (dvd_mul_of_dvd_left hpp_z _) (dvd_mul_of_dvd_left hpq_z _)
      have hpw : p ∣ w := hp.dvd_of_dvd_pow (by exact_mod_cast hpw3_z)
      have hpu : p ∣ u := hvw_eq_u ▸ dvd_mul_of_dvd_right hpw v
      have hpg := Nat.dvd_gcd (Nat.dvd_gcd hpa hpb) hpu
      rwa [hgcd] at hpg
    obtain ⟨c₀, d₀, hp₀_eq, hcd_w, hcop_cd⟩ :=
      gaussianInt_cube_of_sum_sq_eq_cube hw_odd hcop_pq hpq_sum
    have hv3_eq : 2 * c₀ * (c₀ ^ 2 - 3 * d₀ ^ 2) = -(v : ℤ) ^ 3 := by
      linarith [hp₀_2, hab_sum, show 2 * p₀ = 2 * c₀ * (c₀ ^ 2 - 3 * d₀ ^ 2) by rw [hp₀_eq]; ring]
    -- Step 4 & Step 5: 3-adic reduction, `Zsqrtd 3` factorization, and descent.
    obtain ⟨a₁, b₁, ha₁_ne0, hd₀_odd, hd₀_not3, hc₀_36, hcop_a₁d₀, hpell_cube⟩ :=
      step4_reduce_3adic hv_pos hw_odd hcd_w hcop_cd hv3_eq
    obtain ⟨x, y, hx_ne0, h4a₁⟩ := zsqrt3_factor_pell_cube hd₀_odd hd₀_not3 hcop_a₁d₀ hpell_cube
    let u' : ℕ := 2 * a₁.natAbs
    have hu'_pos : 0 < u' := by have := Int.natAbs_pos.mpr ha₁_ne0; omega
    have hu'_lt_u : u' < u := descent_bound ha₁_ne0 hv_pos hvw_eq_u hc₀_36 hcd_w
    have hex_next : ∃ a' b' : ℤ, a' ≠ b' ∧
        (a' + b') * (a' ^ 2 + b' ^ 2) = -2 * (u' : ℤ) ^ 3 := by
      rcases lt_or_gt_of_ne ha₁_ne0 with ha₁_neg | ha₁_pos
      · refine ⟨x + y, -x + y, fun h ↦ hx_ne0 (by linarith), ?_⟩
        rw [show (u' : ℤ) = -2 * a₁ by simp [u', Int.ofNat_natAbs_of_nonpos ha₁_neg.le]]
        linear_combination -4 * h4a₁
      · refine ⟨x - y, -x - y, fun h ↦ hx_ne0 (by linarith), ?_⟩
        rw [show (u' : ℤ) = 2 * a₁ by simp [u', Int.natAbs_of_nonneg ha₁_pos.le]]
        linear_combination 4 * h4a₁
    obtain ⟨a', b', hab', heq'⟩ := hex_next
    obtain ⟨a'', b'', u'', hu''_pos, hu''_le, hab'', hgcd'', heq''⟩ :=
      reduce_triple hu'_pos hab' heq'
    exact ih u'' (lt_of_le_of_lt hu''_le hu'_lt_u) a'' b'' hu''_pos hab'' hgcd'' heq''

/-- For every $c \in \mathbb{Q}$, the evaluation map $\mathrm{eva}_{f,\mathbb{Q}}$ induced by the
quartic $f(X) = X^4 + 2X + c$ on $\mathbb{Q}$ is injective. -/
theorem eval_remark2Poly_rat_injective (c : ℚ) :
    Function.Injective (polyEval (remark2Poly c) : ℚ → ℚ) := by
  intro x y hxy_eval
  by_contra hxy
  rw [polyEval_field_eq_eval, polyEval_field_eq_eval, remark2Poly_eval,
    remark2Poly_eval] at hxy_eval
  have hfac : (x - y) * ((x + y) * (x ^ 2 + y ^ 2) + 2) = 0 := by linear_combination hxy_eval
  have hsum_q : (x + y) * (x ^ 2 + y ^ 2) = -2 := by
    rcases mul_eq_zero.mp hfac with hsub | hquad
    · exact absurd (sub_eq_zero.mp hsub) hxy
    · linarith
  let u₀ : ℕ := x.den * y.den
  have hu₀_pos : 0 < u₀ := Nat.mul_pos x.den_pos y.den_pos
  let a₀ : ℤ := x.num * (y.den : ℤ); let b₀ : ℤ := y.num * (x.den : ℤ)
  have hx_div : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hy_div : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
  have hu₀_div : (u₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hu₀_pos.ne'
  have hx_eq : x = (a₀ : ℚ) / (u₀ : ℚ) := by
    dsimp [a₀, u₀]; push_cast; rw [mul_div_mul_right _ _ hy_div]; exact (Rat.num_div_den x).symm
  have hy_eq : y = (b₀ : ℚ) / (u₀ : ℚ) := by
    dsimp [b₀, u₀]; push_cast; rw [mul_comm (x.den : ℚ), mul_div_mul_right _ _ hx_div]
    exact (Rat.num_div_den y).symm
  have hab₀ : a₀ ≠ b₀ := fun h ↦ hxy (by rw [hx_eq, hy_eq, h])
  have hclear_q : ((a₀ : ℚ) + (b₀ : ℚ)) * ((a₀ : ℚ) ^ 2 + (b₀ : ℚ) ^ 2) = -2 * (u₀ : ℚ) ^ 3 := by
    have h1 := hsum_q; rw [hx_eq, hy_eq] at h1
    have hlhs : (((a₀ : ℚ) / (u₀ : ℚ) + (b₀ : ℚ) / (u₀ : ℚ)) *
        (((a₀ : ℚ) / (u₀ : ℚ)) ^ 2 + ((b₀ : ℚ) / (u₀ : ℚ)) ^ 2)) * (u₀ : ℚ) ^ 3 =
        ((a₀ : ℚ) + (b₀ : ℚ)) * ((a₀ : ℚ) ^ 2 + (b₀ : ℚ) ^ 2) := by field_simp [hu₀_div]
    linear_combination -hlhs + (u₀ : ℚ) ^ 3 * h1
  have heq₀ : (a₀ + b₀) * (a₀ ^ 2 + b₀ ^ 2) = -2 * (u₀ : ℤ) ^ 3 := by exact_mod_cast hclear_q
  obtain ⟨a, b, u, hu, _, hab, hgcd, heq⟩ := reduce_triple hu₀_pos hab₀ heq₀
  exact no_primitive_solution u a b hu hab hgcd heq

/-- Refutation of the negation of injectivity of $\mathrm{eva}_{f,\mathbb{Q}}$ for
$f(X) = X^4 + 2X + c$ on $\mathbb{Q}$. -/
theorem not_not_eval_remark2Poly_rat_injective (c : ℚ) :
    ¬ ¬ Function.Injective (polyEval (remark2Poly c) : ℚ → ℚ) :=
  not_not_intro (eval_remark2Poly_rat_injective c)

/-- Counterexample witnesses for the Case-1 $2$-adic parity step in Section 4 (`\label{remark2}`,
line 360) for $(a + b)(a^2 + b^2) = -2u^3$:
1. From $\gcd(a_0, b_0, u_0) = 1$ alone (without invoking $(a_0 + b_0)(a_0^2 + b_0^2) = -2u_0^3$),
   $a_0$ and $b_0$ can both be even, witnessed by $(a_0, b_0, u_0) = (2, 4, 1)$.
2. Even when $a, b$ are both odd and $\gcd(a, b, u) = 1$, we need not have
   $a + b \equiv 2 \pmod{4}$: for $(a, b, u) = (-5, -3, 1)$, $a + b = -8 \equiv 0 \pmod{4}$.
3. For $(a', b', u') = (-5, -3, 2)$ (with $a', b'$ odd and $\gcd(a', b', u') = 1$), both
   $(a' + b')(a'^2 + b'^2) = -272$ and $-2(u')^3 = -16$ are divisible by $2^4 = 16$ and not by
   $2^5 = 32$, so both sides have $2$-adic valuation $4 = 1 + 3v_2(u')$. -/
theorem counterexample_remark2_parity_step :
    let a₀ : ℤ := 2
    let b₀ : ℤ := 4
    let u₀ : ℕ := 1
    let a : ℤ := -5
    let b : ℤ := -3
    let u : ℕ := 1
    let a' : ℤ := -5
    let b' : ℤ := -3
    let u' : ℕ := 2
    (0 < u₀ ∧ a₀ ≠ b₀ ∧ Nat.gcd (Nat.gcd a₀.natAbs b₀.natAbs) u₀ = 1 ∧
      a₀ % 2 = 0 ∧ b₀ % 2 = 0) ∧
    (0 < u ∧ a ≠ b ∧ a % 2 = 1 ∧ b % 2 = 1 ∧
      Nat.gcd (Nat.gcd a.natAbs b.natAbs) u = 1 ∧
      (a + b) % 4 ≠ 2 ∧ (a + b) % 4 = 0 ∧
      (4 : ℤ) ∣ a + b ∧ ¬ (4 : ℤ) ∣ (a + b - 2)) ∧
    (0 < u' ∧ a' ≠ b' ∧ a' % 2 = 1 ∧ b' % 2 = 1 ∧
      Nat.gcd (Nat.gcd a'.natAbs b'.natAbs) u' = 1 ∧
      ((16 : ℤ) ∣ (a' + b') * (a' ^ 2 + b' ^ 2) ∧
        ¬ (32 : ℤ) ∣ (a' + b') * (a' ^ 2 + b' ^ 2)) ∧
      ((16 : ℤ) ∣ -2 * (u' : ℤ) ^ 3 ∧
        ¬ (32 : ℤ) ∣ -2 * (u' : ℤ) ^ 3)) := by
  decide

end Papers.arxiv_2508_17570

end

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobin A. Driscoll,
   "RationalFunctionApproximation.jl: Rational Approximation On Discrete and Continuous
   Domains", arXiv:2512.06140, https://arxiv.org/abs/2512.06140. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Arnoldi

import Mathlib.Algebra.Polynomial.Roots

/-!
# Vandermonde–Arnoldi Orthogonalization and Polynomial Least Squares

This module formalizes the normalized discrete inner product, the Vandermonde–Arnoldi polynomial
orthogonalization and evaluation algorithms, global discrete polynomial least-squares
approximation, and formal counterexamples for the printed pseudocode loop-bound and inner-product
index discrepancies from Tobin A. Driscoll, *"RationalFunctionApproximation.jl: Rational
Approximation On Discrete and Continuous Domains"* (`arXiv:2512.06140v1`), in Lean with standard
axioms.

## Main declarations

- **Normalized discrete inner product and Euclidean scaling**:
  `Papers.arxiv_2512_06140.discreteInner`, `Papers.arxiv_2512_06140.discreteNorm`,
  `Papers.arxiv_2512_06140.toScaledEuclidean`,
  `Papers.arxiv_2512_06140.inner_toScaledEuclidean`,
  `Papers.arxiv_2512_06140.norm_toScaledEuclidean`.
- **Vandermonde–Arnoldi orthogonalization, evaluation, and polynomial least squares**:
  `Papers.arxiv_2512_06140.vandermondeArnoldiQ`, `Papers.arxiv_2512_06140.vandermondeArnoldiH`,
  `Papers.arxiv_2512_06140.arnoldiBasisPoly`, `Papers.arxiv_2512_06140.arnoldiPolyEval`,
  `Papers.arxiv_2512_06140.toScaledEuclidean_vandermondeArnoldiQ`,
  `Papers.arxiv_2512_06140.poly_eq_zero_of_degree_le_of_eval_image_eq_zero`,
  `Papers.arxiv_2512_06140.vandermondeArnoldiH_subdiag_ne_zero`,
  `Papers.arxiv_2512_06140.vandermondeArnoldiH_eq_zero_of_gt_succ`,
  `Papers.arxiv_2512_06140.discreteInner_vandermondeArnoldiQ`,
  `Papers.arxiv_2512_06140.vandermondeArnoldi_step_eq`,
  `Papers.arxiv_2512_06140.diagonal_mul_vandermondeArnoldiQ_eq`,
  `Papers.arxiv_2512_06140.span_vandermondeArnoldiQ_eq_monomial_span`,
  `Papers.arxiv_2512_06140.degree_arnoldiBasisPoly`,
  `Papers.arxiv_2512_06140.eval_arnoldiBasisPoly_apply`,
  `Papers.arxiv_2512_06140.arnoldiPolyEval_eq_eval_sum`,
  `Papers.arxiv_2512_06140.linearIndependent_arnoldiBasisPoly`,
  `Papers.arxiv_2512_06140.exists_eq_sum_arnoldiBasisPoly`,
  `Papers.arxiv_2512_06140.arnoldiLeastSquaresCoeff`,
  `Papers.arxiv_2512_06140.arnoldiLeastSquaresPoly`,
  `Papers.arxiv_2512_06140.degree_arnoldiLeastSquaresPoly_le`,
  `Papers.arxiv_2512_06140.isLeast_arnoldiLeastSquaresPoly`.
- **Printed pseudocode transcriptions and counterexamples**:
  `Papers.arxiv_2512_06140.printedArnoldiStep`,
  `Papers.arxiv_2512_06140.printedInnerIndexStep`,
  `Papers.arxiv_2512_06140.printedArnoldiPolyEval`,
  `Papers.arxiv_2512_06140.printedArnoldi_j0_nonorthogonal_counterexample`,
  `Papers.arxiv_2512_06140.printedArnoldi_j1_inner_index_counterexample`,
  `Papers.arxiv_2512_06140.printedArnoldiPolyEval_j0_counterexample`.

## Source correspondence

- `arXiv:2512.06140v1`, Subsection 2.3 (`\label{sec:parfrac}`, lines 119–144): normalized discrete
  inner product, Modified Gram–Schmidt Vandermonde–Arnoldi orthogonalization of the evaluated
  monomial basis on test points `t`, companion Hessenberg polynomial evaluation recurrence, and
  equivalence with Krylov–Arnoldi iteration on `Matrix.diagonal t`.
- `arXiv:2512.06140v1`, Subsection 3.2 (`ArnoldiBasis` and `ArnoldiPolynomial`, Listing 1,
  lines 153–162): discrete polynomial linear least-squares approximation (`B \ f`) in the
  Vandermonde–Arnoldi basis.

## Formalization Notes

In `arXiv:2512.06140v1`, Subsection 2.3 (lines 124–127 and 138–140), the two printed
Vandermonde–Arnoldi `algorithmic` blocks write the inner orthogonalization loops over
`k = 0, ..., j - 1` rather than `k = 0, ..., j`, and line 125 writes `H_{k,j} = q_j^* v / m` with
outer index `j` rather than `q_k^* v / m` with inner index `k`:
1. `printedArnoldi_j0_nonorthogonal_counterexample`: on `t = ![1, 2, 4]` (`m = 3`), at `j = 0` the
   empty `k = 0, ..., -1` inner loop leaves `q_1` non-orthogonal to `q_0`.
2. `printedArnoldi_j1_inner_index_counterexample`: on symmetric test points `t = ![-1, 0, 1]`
   (`m = 3`, where `q_1` is orthogonal to `q_0` at `j = 0`), at `j = 1` using `q_j^* v / m` instead
   of `q_k^* v / m` leaves `q_2` non-orthogonal to `q_0` both over `k = 0, ..., j - 1` and over
   `k = 0, ..., j`.
3. `printedArnoldiPolyEval_j0_counterexample`: on `t = ![1, 2, 4]` (`m = 3`, `N = 1`) with
   coefficient vector `a = ![0, 1]`, the `k = 0, ..., j - 1` inner loop in the evaluation
   pseudocode omits subtracting `H_{0,0} q_0`, so `printedArnoldiPolyEval` fails to recover entry
   `vandermondeArnoldiQ t 1 1 i` at every test point `t i`, whereas `arnoldiPolyEval` recovers it
   at all `i`.
The repaired definitions `vandermondeArnoldiQ`, `vandermondeArnoldiH`, `arnoldiBasisPoly`, and
`arnoldiPolyEval` formalize the standard Modified Gram–Schmidt formulation of Brubeck, Nakatsukasa,
and Trefethen (2021) cited in line 119.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2512_06140

/-! ### 1. Normalized Discrete Inner Product and Scaled Euclidean Embedding -/

section DiscreteInner

/-- Normalized discrete inner product $\frac{1}{m} \sum_{i=0}^{m-1} \overline{u_i} v_i$ on
$\mathbb{C}^m$. -/
noncomputable def discreteInner {m : ℕ} (u v : Fin m → ℂ) : ℂ :=
  (∑ i : Fin m, star (u i) * v i) / (m : ℂ)

/-- Definitional expansion of `discreteInner`. -/
theorem discreteInner_def {m : ℕ} (u v : Fin m → ℂ) :
    discreteInner u v = (∑ i : Fin m, star (u i) * v i) / (m : ℂ) := by rfl

/-- Normalized discrete root-mean-square norm
$\frac{1}{\sqrt{m}} \sqrt{\sum_{i=0}^{m-1} \|v_i\|^2}$ on $\mathbb{C}^m$. -/
noncomputable def discreteNorm {m : ℕ} (v : Fin m → ℂ) : ℝ :=
  Real.sqrt (∑ i : Fin m, ‖v i‖ ^ 2) / Real.sqrt (m : ℝ)

/-- Definitional expansion of `discreteNorm`. -/
theorem discreteNorm_def {m : ℕ} (v : Fin m → ℂ) :
    discreteNorm v = Real.sqrt (∑ i : Fin m, ‖v i‖ ^ 2) / Real.sqrt (m : ℝ) := by rfl

/-- Isometric embedding $v \mapsto m^{-1/2} v$ from
$(\mathrm{Fin}\,m \to \mathbb{C}, \mathrm{discreteInner})$ into `EuclideanSpace ℂ (Fin m)`. -/
noncomputable def toScaledEuclidean {m : ℕ} (v : Fin m → ℂ) : EuclideanSpace ℂ (Fin m) :=
  WithLp.toLp 2 ((Real.sqrt (m : ℝ))⁻¹ • v)

/-- Definitional expansion of `toScaledEuclidean`. -/
theorem toScaledEuclidean_def {m : ℕ} (v : Fin m → ℂ) :
    toScaledEuclidean v = WithLp.toLp 2 ((Real.sqrt (m : ℝ))⁻¹ • v) := by rfl

/-- Coordinatewise formula for `toScaledEuclidean`. -/
@[simp, grind =]
theorem toScaledEuclidean_apply {m : ℕ} (v : Fin m → ℂ) (i : Fin m) :
    (toScaledEuclidean v).ofLp i = ((Real.sqrt (m : ℝ))⁻¹ : ℝ) * v i := by
  simp [toScaledEuclidean_def, Algebra.smul_def]

/-- Additivity of `toScaledEuclidean`. -/
@[simp]
theorem toScaledEuclidean_add {m : ℕ} (u v : Fin m → ℂ) :
    toScaledEuclidean (u + v) = toScaledEuclidean u + toScaledEuclidean v := by
  ext i; simp [toScaledEuclidean_apply, mul_add]

/-- Compatibility of `toScaledEuclidean` with vector subtraction. -/
@[simp]
theorem toScaledEuclidean_sub {m : ℕ} (u v : Fin m → ℂ) :
    toScaledEuclidean (u - v) = toScaledEuclidean u - toScaledEuclidean v := by
  ext i; simp [toScaledEuclidean_apply, mul_sub]

/-- Complex-linearity of `toScaledEuclidean` with respect to scalar multiplication. -/
@[simp]
theorem toScaledEuclidean_smul {m : ℕ} (c : ℂ) (v : Fin m → ℂ) :
    toScaledEuclidean (c • v) = c • toScaledEuclidean v := by
  ext i; simp [toScaledEuclidean_apply, mul_left_comm]

/-- `toScaledEuclidean` intertwines `discreteInner` with the standard inner product on
`EuclideanSpace ℂ (Fin m)`. -/
@[simp]
theorem inner_toScaledEuclidean {m : ℕ} (u v : Fin m → ℂ) :
    inner ℂ (toScaledEuclidean u) (toScaledEuclidean v) = discreteInner u v := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [discreteInner_def, PiLp.inner_apply]
  · rw [PiLp.inner_apply, discreteInner_def, div_eq_mul_inv, Finset.sum_mul]
    set s : ℝ := (Real.sqrt (m : ℝ))⁻¹
    have hsq : (s : ℂ) * (s : ℂ) = ((m : ℂ))⁻¹ := by
      have hreal : s * s = (m : ℝ)⁻¹ := by
        dsimp only [s]
        rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg m)]
      simpa using congrArg Complex.ofReal hreal
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [toScaledEuclidean_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    change (s : ℂ) * v i * ((s : ℂ) * star (u i)) = star (u i) * v i * (m : ℂ)⁻¹
    rw [show (s : ℂ) * v i * ((s : ℂ) * star (u i)) =
        star (u i) * v i * ((s : ℂ) * (s : ℂ)) by ring, hsq]

/-- `toScaledEuclidean` intertwines `discreteNorm` with the Euclidean norm on
`EuclideanSpace ℂ (Fin m)`. -/
@[simp]
theorem norm_toScaledEuclidean {m : ℕ} (v : Fin m → ℂ) :
    ‖toScaledEuclidean v‖ = discreteNorm v := by
  have hsq : ‖toScaledEuclidean v‖ ^ 2 = (discreteNorm v) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, discreteNorm_def, div_pow]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Real.sq_sqrt hm_pos.le,
        div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [toScaledEuclidean_apply, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
        Real.sq_sqrt hm_pos.le, mul_comm]
  have hnonneg : 0 ≤ discreteNorm v := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith [norm_nonneg (toScaledEuclidean v)]

/-- Additivity of `discreteInner` in its second argument. -/
theorem discreteInner_add_right {m : ℕ} (u v w : Fin m → ℂ) :
    discreteInner u (v + w) = discreteInner u v + discreteInner u w := by
  rw [← inner_toScaledEuclidean, toScaledEuclidean_add, inner_add_right,
    inner_toScaledEuclidean, inner_toScaledEuclidean]

/-- Compatibility of `discreteInner` with subtraction in its second argument. -/
theorem discreteInner_sub_right {m : ℕ} (u v w : Fin m → ℂ) :
    discreteInner u (v - w) = discreteInner u v - discreteInner u w := by
  rw [← inner_toScaledEuclidean, toScaledEuclidean_sub, inner_sub_right,
    inner_toScaledEuclidean, inner_toScaledEuclidean]

/-- Linearity of `discreteInner` with respect to scalar multiplication in its second argument. -/
theorem discreteInner_smul_right {m : ℕ} (c : ℂ) (u v : Fin m → ℂ) :
    discreteInner u (c • v) = c * discreteInner u v := by
  rw [← inner_toScaledEuclidean, toScaledEuclidean_smul, inner_smul_right,
    inner_toScaledEuclidean]

/-- Conjugate-linearity of `discreteInner` with respect to scalar multiplication in its first
argument. -/
theorem discreteInner_smul_left {m : ℕ} (c : ℂ) (u v : Fin m → ℂ) :
    discreteInner (c • u) v = star c * discreteInner u v := by
  rw [← inner_toScaledEuclidean, toScaledEuclidean_smul, inner_smul_left,
    inner_toScaledEuclidean]
  rfl

/-- Finite-sum linearity of `discreteInner` in its second argument. -/
theorem discreteInner_sum_right {m : ℕ} {ι : Type*} (s : Finset ι) (u : Fin m → ℂ)
    (f : ι → Fin m → ℂ) :
    discreteInner u (∑ x ∈ s, f x) = ∑ x ∈ s, discreteInner u (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [discreteInner_def]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, discreteInner_add_right, ih, Finset.sum_insert ha]

/-- Finite-sum additivity of `discreteInner` in its first argument. -/
theorem discreteInner_sum_left {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin m → ℂ)
    (v : Fin m → ℂ) :
    discreteInner (∑ x ∈ s, f x) v = ∑ x ∈ s, discreteInner (f x) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [discreteInner_def]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ← inner_toScaledEuclidean, toScaledEuclidean_add, inner_add_left,
      inner_toScaledEuclidean, inner_toScaledEuclidean, ih, Finset.sum_insert ha]

end DiscreteInner

/-! ### 2. Vandermonde–Arnoldi Orthogonalization, Evaluation, and Polynomial Least Squares -/

section VandermondeArnoldi

/-- Sequential Modified Gram–Schmidt residual sweep on $(\mathrm{Fin}\,m \to \mathbb{C})$ with
respect to `discreteInner`. -/
noncomputable def vandermondeMgsRes {m j : ℕ} (q : Fin j → (Fin m → ℂ)) (w : Fin m → ℂ) :
    Fin (j + 1) → (Fin m → ℂ) :=
  Fin.induction w fun k v ↦ v - discreteInner (q k) v • q k

/-- Definitional expansion of `vandermondeMgsRes`. -/
theorem vandermondeMgsRes_def {m j : ℕ} (q : Fin j → (Fin m → ℂ)) (w : Fin m → ℂ) :
    vandermondeMgsRes q w = Fin.induction w fun k v ↦ v - discreteInner (q k) v • q k := by rfl

/-- Sequential Modified Gram–Schmidt projection coefficients with respect to `discreteInner`. -/
noncomputable def vandermondeMgsCoeff {m j : ℕ} (q : Fin j → (Fin m → ℂ)) (w : Fin m → ℂ)
    (k : Fin j) : ℂ :=
  discreteInner (q k) (vandermondeMgsRes q w k.castSucc)

/-- Definitional expansion of `vandermondeMgsCoeff`. -/
theorem vandermondeMgsCoeff_def {m j : ℕ} (q : Fin j → (Fin m → ℂ)) (w : Fin m → ℂ)
    (k : Fin j) :
    vandermondeMgsCoeff q w k = discreteInner (q k) (vandermondeMgsRes q w k.castSucc) := by rfl

/-- Final post-sweep Modified Gram–Schmidt residual on $(\mathrm{Fin}\,m \to \mathbb{C})$. -/
noncomputable def vandermondeMgsFinalRes {m j : ℕ} (q : Fin j → (Fin m → ℂ)) (w : Fin m → ℂ) :
    Fin m → ℂ :=
  vandermondeMgsRes q w (Fin.last j)

/-- Definitional expansion of `vandermondeMgsFinalRes`. -/
theorem vandermondeMgsFinalRes_def {m j : ℕ} (q : Fin j → (Fin m → ℂ)) (w : Fin m → ℂ) :
    vandermondeMgsFinalRes q w = vandermondeMgsRes q w (Fin.last j) := by rfl

private lemma toScaledEuclidean_vandermondeMgsRes {m j : ℕ} (q : Fin j → (Fin m → ℂ))
    (w : Fin m → ℂ) (s : Fin (j + 1)) :
    toScaledEuclidean (vandermondeMgsRes q w s) =
      InnerProductSpace.mgsRes ℂ (fun k ↦ toScaledEuclidean (q k)) (toScaledEuclidean w) s := by
  induction s using Fin.induction with
  | zero =>
    rw [InnerProductSpace.mgsRes_zero]
    rfl
  | succ k ih =>
    change toScaledEuclidean
        (vandermondeMgsRes q w k.castSucc -
          discreteInner (q k) (vandermondeMgsRes q w k.castSucc) • q k) = _
    rw [toScaledEuclidean_sub, toScaledEuclidean_smul, InnerProductSpace.mgsRes_succ,
      InnerProductSpace.mgsCoeff_def, ← ih, inner_toScaledEuclidean]

private lemma vandermondeMgsCoeff_eq_mgsCoeff {m j : ℕ} (q : Fin j → (Fin m → ℂ))
    (w : Fin m → ℂ) (k : Fin j) :
    vandermondeMgsCoeff q w k =
      InnerProductSpace.mgsCoeff ℂ (fun r ↦ toScaledEuclidean (q r)) (toScaledEuclidean w) k := by
  rw [vandermondeMgsCoeff, InnerProductSpace.mgsCoeff_def, ← toScaledEuclidean_vandermondeMgsRes,
    inner_toScaledEuclidean]

private lemma toScaledEuclidean_vandermondeMgsFinalRes {m j : ℕ} (q : Fin j → (Fin m → ℂ))
    (w : Fin m → ℂ) :
    toScaledEuclidean (vandermondeMgsFinalRes q w) =
      InnerProductSpace.mgsFinalRes ℂ (fun r ↦ toScaledEuclidean (q r))
        (toScaledEuclidean w) := by
  rw [vandermondeMgsFinalRes, InnerProductSpace.mgsFinalRes_def,
    toScaledEuclidean_vandermondeMgsRes]

/-- Infinite Vandermonde–Arnoldi vector sequence $(q_r)_{r \in \mathbb{N}}$ on
$\mathrm{Fin}\,m \to \mathbb{C}$, starting from $q_0 = [1, \dots, 1]$ and orthogonalizing
$t \odot q_r$ sequentially against $q_0, \dots, q_r$ via Modified Gram–Schmidt. -/
noncomputable def vandermondeArnoldiVec {m : ℕ} (t : Fin m → ℂ) : ℕ → (Fin m → ℂ)
  | 0 => fun _ ↦ 1
  | r + 1 =>
    let res := vandermondeMgsFinalRes
      (fun k : Fin (r + 1) ↦ vandermondeArnoldiVec t k)
      (fun i ↦ t i * vandermondeArnoldiVec t r i)
    (discreteNorm res : ℂ)⁻¹ • res
termination_by k => k
decreasing_by all_goals omega

/-- Initial vector $q_0 = [1, \dots, 1]$ of `vandermondeArnoldiVec`. -/
@[simp, grind =]
theorem vandermondeArnoldiVec_zero {m : ℕ} (t : Fin m → ℂ) :
    vandermondeArnoldiVec t 0 = fun _ ↦ 1 := by
  rw [vandermondeArnoldiVec]

/-- Step recurrence for `vandermondeArnoldiVec`. -/
theorem vandermondeArnoldiVec_succ {m : ℕ} (t : Fin m → ℂ) (r : ℕ) :
    vandermondeArnoldiVec t (r + 1) =
      let res := vandermondeMgsFinalRes
        (fun k : Fin (r + 1) ↦ vandermondeArnoldiVec t k)
        (fun i ↦ t i * vandermondeArnoldiVec t r i)
      (discreteNorm res : ℂ)⁻¹ • res := by
  rw [vandermondeArnoldiVec]

/-- Orthonormalized Vandermonde–Arnoldi basis vectors $q_0, \dots, q_N \in \mathbb{C}^m$
generated from test points $t$ by Modified Gram–Schmidt over $k = 0, \dots, j$. -/
noncomputable def vandermondeArnoldiQ {m : ℕ} (t : Fin m → ℂ) (N : ℕ) :
    Fin (N + 1) → (Fin m → ℂ) :=
  fun k ↦ vandermondeArnoldiVec t k

/-- Definitional expansion of `vandermondeArnoldiQ`. -/
theorem vandermondeArnoldiQ_def {m : ℕ} (t : Fin m → ℂ) (N : ℕ) (k : Fin (N + 1)) :
    vandermondeArnoldiQ t N k = vandermondeArnoldiVec t k := by rfl

/-- Initial basis vector $q_0 = [1, \dots, 1]$ of `vandermondeArnoldiQ`. -/
@[simp, grind =]
theorem vandermondeArnoldiQ_zero {m : ℕ} (t : Fin m → ℂ) (N : ℕ) :
    vandermondeArnoldiQ t N 0 = fun _ ↦ 1 := by
  simp [vandermondeArnoldiQ_def]

/-- Rectangular $(N + 1) \times N$ upper-Hessenberg matrix $H$ generated during the
Vandermonde–Arnoldi orthogonalization of $t$. -/
noncomputable def vandermondeArnoldiH {m : ℕ} (t : Fin m → ℂ) (N : ℕ) :
    Matrix (Fin (N + 1)) (Fin N) ℂ :=
  Matrix.of fun r j ↦
    if h : (r : ℕ) ≤ (j : ℕ) then
      vandermondeMgsCoeff (fun k : Fin (j.1 + 1) ↦ vandermondeArnoldiVec t k)
        (fun i ↦ t i * vandermondeArnoldiVec t j.1 i) ⟨r, Nat.lt_succ_of_le h⟩
    else if (r : ℕ) = (j : ℕ) + 1 then
      (discreteNorm (vandermondeMgsFinalRes
        (fun k : Fin (j.1 + 1) ↦ vandermondeArnoldiVec t k)
        (fun i ↦ t i * vandermondeArnoldiVec t j.1 i)) : ℂ)
    else 0

/-- Definitional expansion of `vandermondeArnoldiH`. -/
theorem vandermondeArnoldiH_def {m : ℕ} (t : Fin m → ℂ) (N : ℕ) (r : Fin (N + 1)) (j : Fin N) :
    vandermondeArnoldiH t N r j =
      if h : (r : ℕ) ≤ (j : ℕ) then
        vandermondeMgsCoeff (fun k : Fin (j.1 + 1) ↦ vandermondeArnoldiVec t k)
          (fun i ↦ t i * vandermondeArnoldiVec t j.1 i) ⟨r, Nat.lt_succ_of_le h⟩
      else if (r : ℕ) = (j : ℕ) + 1 then
        (discreteNorm (vandermondeMgsFinalRes
          (fun k : Fin (j.1 + 1) ↦ vandermondeArnoldiVec t k)
          (fun i ↦ t i * vandermondeArnoldiVec t j.1 i)) : ℂ)
      else 0 := by rfl

/-- Strictly below the first subdiagonal ($c + 1 < r$), `vandermondeArnoldiH` vanishes. -/
theorem vandermondeArnoldiH_eq_zero_of_gt_succ {m : ℕ} (t : Fin m → ℂ) (N : ℕ)
    {r : Fin (N + 1)} {c : Fin N} (h : (c : ℕ) + 1 < (r : ℕ)) :
    vandermondeArnoldiH t N r c = 0 := by
  have h1 : ¬ (r : ℕ) ≤ (c : ℕ) := by omega
  have h2 : (r : ℕ) ≠ (c : ℕ) + 1 := by omega
  simp [vandermondeArnoldiH_def, h1, h2]

private noncomputable def onesEuclidean (m : ℕ) : EuclideanSpace ℂ (Fin m) :=
  WithLp.toLp 2 (fun _ : Fin m ↦ (1 : ℂ))

private lemma diagonal_toEuclideanLin_toScaledEuclidean {m : ℕ} (t v : Fin m → ℂ) :
    (Matrix.diagonal t).toEuclideanLin (toScaledEuclidean v) =
      toScaledEuclidean (fun i ↦ t i * v i) := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
    toScaledEuclidean_apply, mul_left_comm]

private lemma toScaledEuclidean_vandermondeArnoldiVec {m : ℕ} (t : Fin m → ℂ) :
    ∀ r : ℕ, toScaledEuclidean (vandermondeArnoldiVec t r) =
      Matrix.arnoldiVec (Matrix.diagonal t) (onesEuclidean m) r
  | 0 => by
    rw [vandermondeArnoldiVec_zero, Matrix.arnoldiVec_zero]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact Subsingleton.elim _ _
    · have hnorm : ‖onesEuclidean m‖ = Real.sqrt (m : ℝ) := by
        have hsq : ‖onesEuclidean m‖ ^ 2 = (m : ℝ) := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [onesEuclidean]
        rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      ext i
      rw [hnorm]
      simp [toScaledEuclidean_apply, onesEuclidean]
  | r + 1 => by
    rw [vandermondeArnoldiVec_succ, Matrix.arnoldiVec_succ]
    dsimp only
    rw [toScaledEuclidean_smul]
    have hq : (fun s : Fin (r + 1) ↦ toScaledEuclidean (vandermondeArnoldiVec t s)) =
        fun s : Fin (r + 1) ↦ Matrix.arnoldiVec (Matrix.diagonal t) (onesEuclidean m) s := by
      ext s i
      rw [toScaledEuclidean_vandermondeArnoldiVec t s]
    have hw : toScaledEuclidean (fun i ↦ t i * vandermondeArnoldiVec t r i) =
        (Matrix.diagonal t).toEuclideanLin
          (Matrix.arnoldiVec (Matrix.diagonal t) (onesEuclidean m) r) := by
      rw [← diagonal_toEuclideanLin_toScaledEuclidean, toScaledEuclidean_vandermondeArnoldiVec t r]
    have hres : toScaledEuclidean (vandermondeMgsFinalRes
        (fun k : Fin (r + 1) ↦ vandermondeArnoldiVec t k)
        (fun i ↦ t i * vandermondeArnoldiVec t r i)) =
        Matrix.arnoldiRes (Matrix.diagonal t) (onesEuclidean m) r := by
      rw [toScaledEuclidean_vandermondeMgsFinalRes, hq, hw, Matrix.arnoldiRes_def]
    have hsub : discreteNorm (vandermondeMgsFinalRes
        (fun k : Fin (r + 1) ↦ vandermondeArnoldiVec t k)
        (fun i ↦ t i * vandermondeArnoldiVec t r i)) =
        Matrix.arnoldiSubdiag (Matrix.diagonal t) (onesEuclidean m) r := by
      rw [← norm_toScaledEuclidean, hres, Matrix.arnoldiSubdiag_def]
    rw [hres, hsub]
    rfl

/-- **Bridge to `Matrix.arnoldiVec`**: under the $m^{-1/2}$ Euclidean scaling `toScaledEuclidean`,
`vandermondeArnoldiQ t N k` coincides with `Matrix.arnoldiVec (Matrix.diagonal t) v₀ k` for the
all-ones starting vector $v_0 = [1, \dots, 1]$. -/
theorem toScaledEuclidean_vandermondeArnoldiQ {m : ℕ} (t : Fin m → ℂ) (N : ℕ)
    (k : Fin (N + 1)) :
    WithLp.toLp 2 ((Real.sqrt (m : ℝ))⁻¹ • vandermondeArnoldiQ t N k) =
      Matrix.arnoldiVec (Matrix.diagonal t) (WithLp.toLp 2 (fun _ : Fin m ↦ (1 : ℂ))) k :=
  toScaledEuclidean_vandermondeArnoldiVec t k

private lemma toScaledEuclidean_vandermondeArnoldiVec_comp {m : ℕ} (t : Fin m → ℂ) (n : ℕ) :
    (fun s : Fin n ↦ toScaledEuclidean (vandermondeArnoldiVec t s)) =
      fun s : Fin n ↦ Matrix.arnoldiVec (Matrix.diagonal t) (onesEuclidean m) s := by
  ext s i; rw [toScaledEuclidean_vandermondeArnoldiVec t s]

private lemma toScaledEuclidean_mul_vandermondeArnoldiVec {m : ℕ} (t : Fin m → ℂ) (r : ℕ) :
    toScaledEuclidean (fun i ↦ t i * vandermondeArnoldiVec t r i) =
      (Matrix.diagonal t).toEuclideanLin
        (Matrix.arnoldiVec (Matrix.diagonal t) (onesEuclidean m) r) := by
  rw [← diagonal_toEuclideanLin_toScaledEuclidean, toScaledEuclidean_vandermondeArnoldiVec t r]

private lemma vandermondeArnoldiH_of_le {m : ℕ} (t : Fin m → ℂ) (N : ℕ) {r : Fin (N + 1)}
    {j : Fin N} (h : (r : ℕ) ≤ (j : ℕ)) :
    vandermondeArnoldiH t N r j =
      Matrix.arnoldiColCoeff (Matrix.diagonal t) (onesEuclidean m) j
        ⟨r, Nat.lt_succ_of_le h⟩ := by
  rw [vandermondeArnoldiH_def, dite_eq_left h, vandermondeMgsCoeff_eq_mgsCoeff,
    Matrix.arnoldiColCoeff_def, toScaledEuclidean_vandermondeArnoldiVec_comp,
    toScaledEuclidean_mul_vandermondeArnoldiVec]

private lemma vandermondeArnoldiH_succ_left {m : ℕ} (t : Fin m → ℂ) (N : ℕ) (j : Fin N) :
    vandermondeArnoldiH t N j.succ j =
      (Matrix.arnoldiSubdiag (Matrix.diagonal t) (onesEuclidean m) j : ℂ) := by
  have hnot : ¬ (j.succ : ℕ) ≤ (j : ℕ) := by simp
  rw [vandermondeArnoldiH_def, dite_eq_right hnot, ite_eq_left (Fin.val_succ j)]
  congr 1
  rw [← norm_toScaledEuclidean, toScaledEuclidean_vandermondeMgsFinalRes,
    Matrix.arnoldiSubdiag_def, Matrix.arnoldiRes_def,
    toScaledEuclidean_vandermondeArnoldiVec_comp, toScaledEuclidean_mul_vandermondeArnoldiVec]

/-- If $t$ is injective and $N < m$, then `(Finset.univ.image t).card` is at least $N + 1$. -/
theorem card_image_ge_of_injective {m : ℕ} {t : Fin m → ℂ} (ht : Function.Injective t) {N : ℕ}
    (hN : N < m) : N + 1 ≤ (Finset.univ.image t).card := by
  rw [Finset.card_image_of_injective _ ht, Finset.card_fin]
  omega

private lemma pos_of_card_image_ge {m : ℕ} {t : Fin m → ℂ} {N : ℕ}
    (hcard : N + 1 ≤ (Finset.univ.image t).card) : 0 < m := by
  have hc : N + 1 ≤ m := hcard.trans ((Finset.card_image_le (f := t)).trans_eq (Finset.card_fin m))
  omega

/-- A complex polynomial of degree at most $d$ vanishing on a finite set of sample points containing
at least $d + 1$ distinct values is identically zero. -/
theorem poly_eq_zero_of_degree_le_of_eval_image_eq_zero {m : ℕ} {t : Fin m → ℂ}
    {P : ℂ[X]} {d : ℕ} (hdeg : P.degree ≤ ((d : ℕ) : WithBot ℕ))
    (hcard : d + 1 ≤ (Finset.univ.image t).card) (heval : ∀ i : Fin m, P.eval (t i) = 0) :
    P = 0 := by
  by_contra hP
  have hsub : Finset.univ.image t ⊆ P.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr (heval i))
  have hc1 : (Finset.univ.image t).card ≤ P.roots.toFinset.card := Finset.card_le_card hsub
  have hc2 : P.roots.toFinset.card ≤ Multiset.card P.roots := Multiset.toFinset_card_le P.roots
  have hc3 : Multiset.card P.roots ≤ P.natDegree := Polynomial.card_roots' P
  have hc4 : P.natDegree ≤ d := Polynomial.natDegree_le_of_degree_le hdeg
  omega

private lemma krylov_pow_onesEuclidean {m : ℕ} (t : Fin m → ℂ) (r : ℕ) :
    ((Matrix.diagonal t).toEuclideanLin ^ r) (onesEuclidean m) =
      WithLp.toLp 2 (fun i : Fin m ↦ t i ^ r) := by
  induction r with
  | zero => ext i; simp [onesEuclidean]
  | succ r ih =>
    have hstep : ((Matrix.diagonal t).toEuclideanLin ^ (r + 1)) (onesEuclidean m) =
        (Matrix.diagonal t).toEuclideanLin
          (((Matrix.diagonal t).toEuclideanLin ^ r) (onesEuclidean m)) := by
      rw [pow_succ']; rfl
    rw [hstep, ih]
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, pow_succ']

private lemma finrank_krylov_diagonal_eq {m : ℕ} {t : Fin m → ℂ} {N : ℕ}
    (hcard : N + 1 ≤ (Finset.univ.image t).card) :
    Module.finrank ℂ
      (Module.End.krylovSubspace (Matrix.diagonal t).toEuclideanLin (onesEuclidean m) (N + 1)) =
      N + 1 := by
  rw [Matrix.finrank_krylovSubspace_eq_iff_linearIndependent, Fintype.linearIndependent_iff]
  intro c hc
  let P : ℂ[X] := ∑ r : Fin (N + 1), Polynomial.C (c r) * Polynomial.X ^ (r : ℕ)
  have hdeg : P.degree ≤ ((N : ℕ) : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun r _ ↦ ?_)
    calc
      (Polynomial.C (c r) * Polynomial.X ^ (r : ℕ)).degree
        ≤ (Polynomial.C (c r)).degree + (Polynomial.X ^ (r : ℕ)).degree :=
          Polynomial.degree_mul_le _ _
      _ ≤ 0 + ((r : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_X_pow]; exact add_le_add Polynomial.degree_C_le le_rfl
      _ = ((r : ℕ) : WithBot ℕ) := zero_add _
      _ ≤ ((N : ℕ) : WithBot ℕ) := WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp r.2)
  have heval : ∀ i : Fin m, P.eval (t i) = 0 := by
    intro i
    have hi := congrArg (fun v : EuclideanSpace ℂ (Fin m) ↦ v.ofLp i) hc
    simp only [krylov_pow_onesEuclidean, WithLp.ofLp_zero, Pi.zero_apply] at hi
    have hsum_ofLp :
        (∑ r : Fin (N + 1), c r • WithLp.toLp 2 (fun j : Fin m ↦ t j ^ (r : ℕ))).ofLp i =
          ∑ r : Fin (N + 1), c r * t i ^ (r : ℕ) := by
      change (WithLp.linearEquiv 2 ℂ (Fin m → ℂ)
        (∑ r : Fin (N + 1), c r • WithLp.toLp 2 (fun j : Fin m ↦ t j ^ (r : ℕ)))) i = _
      rw [map_sum, Finset.sum_apply]; rfl
    rw [hsum_ofLp] at hi
    simpa [P, Polynomial.eval_finsetSum] using hi
  have hP0 : P = 0 := poly_eq_zero_of_degree_le_of_eval_image_eq_zero hdeg hcard heval
  intro r
  have hcoeff := congrArg (fun q : ℂ[X] ↦ q.coeff (r : ℕ)) hP0
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_zero, mul_ite, mul_one, mul_zero, ← Fin.ext_iff, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte] at hcoeff
  exact hcoeff

/-- **Zero breakdown (strictly positive subdiagonal norms)**: when at least $N + 1$ distinct test
points are present, every subdiagonal residual norm $H_{j+1, j}$ ($j < N$) is strictly positive. -/
theorem discreteNorm_vandermondeArnoldiRes_pos {m : ℕ} {t : Fin m → ℂ} {N : ℕ}
    (hcard : N + 1 ≤ (Finset.univ.image t).card) (j : Fin N) :
    0 < discreteNorm (vandermondeMgsFinalRes
      (fun k : Fin (j.1 + 1) ↦ vandermondeArnoldiVec t k)
      (fun i ↦ t i * vandermondeArnoldiVec t j.1 i)) := by
  have hdim := finrank_krylov_diagonal_eq hcard
  have hpos := Matrix.arnoldiSubdiag_pos_of_lt hdim (Nat.add_lt_add_right j.2 1)
  have hEq := vandermondeArnoldiH_succ_left t N j
  have hnot : ¬ (j.succ : ℕ) ≤ (j : ℕ) := by simp
  rw [vandermondeArnoldiH_def, dite_eq_right hnot, ite_eq_left (Fin.val_succ j),
    Complex.ofReal_inj] at hEq
  rwa [hEq]

/-- **Nonvanishing subdiagonal entries**: under `N + 1 ≤ (Finset.univ.image t).card`, every
subdiagonal entry $H_{j+1, j}$ of `vandermondeArnoldiH t N` is nonzero. -/
theorem vandermondeArnoldiH_subdiag_ne_zero {m : ℕ} {t : Fin m → ℂ} {N : ℕ}
    (hcard : N + 1 ≤ (Finset.univ.image t).card) (j : Fin N) :
    vandermondeArnoldiH t N j.succ j ≠ 0 := by
  rw [vandermondeArnoldiH_succ_left]
  exact Complex.ofReal_ne_zero.mpr
    (Matrix.arnoldiSubdiag_pos_of_lt (finrank_krylov_diagonal_eq hcard)
      (Nat.add_lt_add_right j.2 1)).ne'

/-- **Discrete orthonormality**: under `N + 1 ≤ (Finset.univ.image t).card`, the Vandermonde–Arnoldi
vectors $q_0, \dots, q_N$ are orthonormal with respect to `discreteInner`. -/
theorem discreteInner_vandermondeArnoldiQ {m : ℕ} {t : Fin m → ℂ} {N : ℕ}
    (hcard : N + 1 ≤ (Finset.univ.image t).card) (k ℓ : Fin (N + 1)) :
    discreteInner (vandermondeArnoldiQ t N k) (vandermondeArnoldiQ t N ℓ) =
      if k = ℓ then 1 else 0 := by
  have horth := orthonormal_iff_ite.mp
    (Matrix.orthonormal_arnoldiVec (finrank_krylov_diagonal_eq hcard)) k ℓ
  rw [← inner_toScaledEuclidean, vandermondeArnoldiQ_def, vandermondeArnoldiQ_def,
    toScaledEuclidean_vandermondeArnoldiVec t k, toScaledEuclidean_vandermondeArnoldiVec t ℓ]
  exact horth

private lemma toScaledEuclidean_injective {m : ℕ} (hm : 0 < m) :
    Function.Injective (toScaledEuclidean (m := m)) := by
  intro u v huv
  ext i
  have hi := congrArg (fun x : EuclideanSpace ℂ (Fin m) ↦ x.ofLp i) huv
  simp only [toScaledEuclidean_apply] at hi
  have hs_ne : (((Real.sqrt (m : ℝ))⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hm)))
  exact mul_left_cancel₀ hs_ne hi

private lemma sum_vandermondeArnoldiH_smul_eq {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (t : Fin m → ℂ) (N : ℕ) (j : Fin N) (f : Fin (N + 1) → E) :
    ∑ r : Fin (N + 1), vandermondeArnoldiH t N r j • f r =
      vandermondeArnoldiH t N j.succ j • f j.succ +
        ∑ s : Fin (j.1 + 1), vandermondeArnoldiH t N ⟨s.1, by omega⟩ j • f ⟨s.1, by omega⟩ := by
  let emb : Fin (j.1 + 1) ↪ Fin (N + 1) :=
    ⟨fun s ↦ ⟨s.1, by omega⟩, fun a b hab ↦ Fin.ext (by simpa using hab)⟩
  have hnotmem : j.succ ∉ Finset.univ.map emb := by
    rw [Finset.mem_map]
    rintro ⟨s, _, hs⟩
    have hv := congrArg Fin.val hs
    change (s : ℕ) = (j.succ : ℕ) at hv
    rw [Fin.val_succ] at hv
    have hs2 := s.2
    omega
  rw [← Finset.sum_subset (Finset.subset_univ (insert j.succ (Finset.univ.map emb)))]
  · rw [Finset.sum_insert hnotmem, Finset.sum_map]; rfl
  · intro r _ hr
    have hgt : (j : ℕ) + 1 < (r : ℕ) := by
      by_contra hle
      apply hr
      rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hle) with hlt | heq
      · exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨r.1, hlt⟩, Finset.mem_univ _, rfl⟩)
      · exact Finset.mem_insert.mpr (Or.inl (Fin.ext heq))
    rw [vandermondeArnoldiH_eq_zero_of_gt_succ t N hgt, zero_smul]

/-- **Vector Arnoldi recurrence**: for `0 < m` and every $j < N$,
$t \odot q_j = \sum_{k=0}^{j+1} H_{k, j} q_k$. -/
theorem vandermondeArnoldi_step_eq {m : ℕ} (hm : 0 < m) (t : Fin m → ℂ) (N : ℕ) (j : Fin N) :
    (fun i : Fin m ↦ t i * vandermondeArnoldiQ t N j.castSucc i) =
      ∑ k : Fin (N + 1), vandermondeArnoldiH t N k j • vandermondeArnoldiQ t N k := by
  apply toScaledEuclidean_injective hm
  have hlin := Matrix.toEuclideanLin_arnoldiVec_eq (Matrix.diagonal t) (onesEuclidean m) j
  rw [← toScaledEuclidean_vandermondeArnoldiVec t j, diagonal_toEuclideanLin_toScaledEuclidean]
    at hlin
  have hrhs : toScaledEuclidean
      (∑ k : Fin (N + 1), vandermondeArnoldiH t N k j • vandermondeArnoldiQ t N k) =
      ∑ k : Fin (N + 1), vandermondeArnoldiH t N k j •
        Matrix.arnoldiVec (Matrix.diagonal t) (onesEuclidean m) k := by
    have hmap : ∀ (s : Finset (Fin (N + 1))) (f : Fin (N + 1) → Fin m → ℂ),
        toScaledEuclidean (∑ k ∈ s, f k) = ∑ k ∈ s, toScaledEuclidean (f k) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => ext i; simp [toScaledEuclidean_apply]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, toScaledEuclidean_add, ih, Finset.sum_insert ha]
    rw [hmap]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [toScaledEuclidean_smul, vandermondeArnoldiQ_def, toScaledEuclidean_vandermondeArnoldiVec]
  rw [vandermondeArnoldiQ_def, Fin.val_castSucc, hlin, hrhs,
    sum_vandermondeArnoldiH_smul_eq t N j
      (fun r ↦ Matrix.arnoldiVec (Matrix.diagonal t) (onesEuclidean m) r),
    add_comm, vandermondeArnoldiH_succ_left]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [vandermondeArnoldiH_of_le t N (Nat.le_of_lt_succ s.2)]

/-- **Matrix Vandermonde–Arnoldi relation**: for `0 < m`,
$\mathrm{diag}(t)\, Q_{\mathrm{prev}} = Q_{\mathrm{full}}\, H$. -/
theorem diagonal_mul_vandermondeArnoldiQ_eq {m : ℕ} (hm : 0 < m) (t : Fin m → ℂ) (N : ℕ) :
    Matrix.diagonal t * Matrix.of (fun i (j : Fin N) ↦ vandermondeArnoldiQ t N j.castSucc i) =
      Matrix.of (fun i (k : Fin (N + 1)) ↦ vandermondeArnoldiQ t N k i) *
        vandermondeArnoldiH t N := by
  ext i j
  have hstep := congrArg (fun v : Fin m → ℂ ↦ v i) (vandermondeArnoldi_step_eq hm t N j)
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, Matrix.of_apply]
  rw [hstep, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Pi.smul_apply, mul_comm]

/-- **Monomial span identity**: under `N + 1 ≤ (Finset.univ.image t).card`, the Vandermonde–Arnoldi
vectors $q_0, \dots, q_N$ span the exact evaluated monomial space
$\mathrm{span}_{\mathbb{C}} \{ t^0, t^1, \dots, t^N \} \subseteq \mathbb{C}^m$. -/
theorem span_vandermondeArnoldiQ_eq_monomial_span {m : ℕ} {t : Fin m → ℂ} {N : ℕ}
    (hcard : N + 1 ≤ (Finset.univ.image t).card) :
    Submodule.span ℂ (Set.range (vandermondeArnoldiQ t N)) =
      Submodule.span ℂ (Set.range fun k : Fin (N + 1) ↦ fun i : Fin m ↦ t i ^ (k : ℕ)) := by
  have hm : 0 < m := pos_of_card_image_ge hcard
  have hcol := Matrix.span_col_arnoldiQ_eq_krylovSubspace (finrank_krylov_diagonal_eq hcard)
  rw [Module.End.krylovSubspace_def] at hcol
  have hpow : ∀ r : ℕ, ((Matrix.diagonal t).mulVecLin ^ r) (onesEuclidean m).ofLp =
      fun i : Fin m ↦ t i ^ r := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
      have hs : ((Matrix.diagonal t).mulVecLin ^ (r + 1)) (onesEuclidean m).ofLp =
          (Matrix.diagonal t).mulVecLin
            (((Matrix.diagonal t).mulVecLin ^ r) (onesEuclidean m).ofLp) := by
        rw [pow_succ']; rfl
      rw [hs, ih]
      ext i
      simp [Matrix.mulVec_diagonal, pow_succ']
  have hrhs : ((fun r : ℕ ↦ ((Matrix.diagonal t).mulVecLin ^ r) (onesEuclidean m).ofLp) ''
      Set.Iio (N + 1)) = Set.range fun k : Fin (N + 1) ↦ fun i : Fin m ↦ t i ^ (k : ℕ) := by
    ext x
    simp only [Set.mem_image, Set.mem_Iio, Set.mem_range, hpow]
    exact ⟨fun ⟨r, hr, hx⟩ ↦ ⟨⟨r, hr⟩, hx⟩, fun ⟨k, hx⟩ ↦ ⟨k.1, k.2, hx⟩⟩
  rw [hrhs] at hcol
  have hlhs : Submodule.span ℂ
      (Set.range fun r : Fin (N + 1) ↦
        fun i : Fin m ↦ Matrix.arnoldiQ (Matrix.diagonal t) (onesEuclidean m) (N + 1) i r) =
      Submodule.span ℂ (Set.range (vandermondeArnoldiQ t N)) := by
    have hs_ne : (((Real.sqrt (m : ℝ))⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hm)))
    have hq_eq : ∀ r : Fin (N + 1),
        (fun i : Fin m ↦ Matrix.arnoldiQ (Matrix.diagonal t) (onesEuclidean m) (N + 1) i r) =
          (((Real.sqrt (m : ℝ))⁻¹ : ℝ) : ℂ) • vandermondeArnoldiQ t N r := by
      intro r
      ext i
      rw [Matrix.arnoldiQ_apply]
      have hv := congrArg (fun x : EuclideanSpace ℂ (Fin m) ↦ x.ofLp i)
        (toScaledEuclidean_vandermondeArnoldiVec t r)
      rw [toScaledEuclidean_apply] at hv
      simpa [vandermondeArnoldiQ_def] using hv.symm
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨r, rfl⟩
      dsimp only
      rw [hq_eq r]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    · rintro _ ⟨r, rfl⟩
      have hinv : vandermondeArnoldiQ t N r =
          (((Real.sqrt (m : ℝ))⁻¹ : ℝ) : ℂ)⁻¹ •
            (fun i : Fin m ↦
              Matrix.arnoldiQ (Matrix.diagonal t) (onesEuclidean m) (N + 1) i r) := by
        rw [hq_eq r, inv_smul_smul₀ hs_ne]
      rw [hinv]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  rwa [hlhs] at hcol

/-- Polynomial sequence $P_0, \dots, P_N \in \mathbb{C}[X]$ reconstructed from an
$(N + 1) \times N$ upper-Hessenberg matrix $H$ via the Modified Gram–Schmidt recurrence
$P_0 = 1$, $P_{j+1}(X) = H_{j+1, j}^{-1} \bigl(X P_j(X) - \sum_{k=0}^j H_{k, j} P_k(X)\bigr)$. -/
noncomputable def arnoldiBasisPolyOfH {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin N) ℂ) :
    Fin (N + 1) → ℂ[X]
  | ⟨0, _⟩ => 1
  | ⟨j + 1, hj⟩ =>
    let jFin : Fin N := ⟨j, Nat.lt_of_succ_lt_succ hj⟩
    Polynomial.C (H jFin.succ jFin)⁻¹ *
      (Polynomial.X * arnoldiBasisPolyOfH H ⟨j, Nat.lt_of_succ_lt hj⟩ -
        ∑ k : Fin (j + 1),
          Polynomial.C (H ⟨k.1, by omega⟩ jFin) *
            arnoldiBasisPolyOfH H ⟨k.1, by omega⟩)
termination_by k => k.1

/-- Companion Arnoldi basis polynomials $P_0, \dots, P_N \in \mathbb{C}[X]$ associated with the
Vandermonde–Arnoldi orthogonalization of $t$. -/
noncomputable def arnoldiBasisPoly {m : ℕ} (t : Fin m → ℂ) (N : ℕ) : Fin (N + 1) → ℂ[X] :=
  arnoldiBasisPolyOfH (vandermondeArnoldiH t N)

/-- Definitional expansion of `arnoldiBasisPoly`. -/
theorem arnoldiBasisPoly_def {m : ℕ} (t : Fin m → ℂ) (N : ℕ) :
    arnoldiBasisPoly t N = arnoldiBasisPolyOfH (vandermondeArnoldiH t N) := by rfl

/-- Initial basis polynomial $P_0 = 1$ of `arnoldiBasisPolyOfH`. -/
@[simp, grind =]
theorem arnoldiBasisPolyOfH_zero {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin N) ℂ) :
    arnoldiBasisPolyOfH H 0 = 1 := by
  change arnoldiBasisPolyOfH H ⟨0, Nat.succ_pos N⟩ = 1
  rw [arnoldiBasisPolyOfH]

/-- Step recurrence for `arnoldiBasisPolyOfH`. -/
theorem arnoldiBasisPolyOfH_succ {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin N) ℂ) (j : Fin N) :
    arnoldiBasisPolyOfH H j.succ =
      Polynomial.C (H j.succ j)⁻¹ *
        (Polynomial.X * arnoldiBasisPolyOfH H j.castSucc -
          ∑ k : Fin (j.1 + 1),
            Polynomial.C (H ⟨k.1, by omega⟩ j) *
              arnoldiBasisPolyOfH H ⟨k.1, by omega⟩) := by
  rcases j with ⟨j, hj⟩
  change arnoldiBasisPolyOfH H ⟨j + 1, Nat.succ_lt_succ hj⟩ = _
  rw [arnoldiBasisPolyOfH]
  rfl

/-- Initial basis polynomial $P_0 = 1$ of `arnoldiBasisPoly`. -/
@[simp, grind =]
theorem arnoldiBasisPoly_zero {m : ℕ} (t : Fin m → ℂ) (N : ℕ) :
    arnoldiBasisPoly t N 0 = 1 :=
  arnoldiBasisPolyOfH_zero _

/-- Step recurrence for `arnoldiBasisPoly`. -/
theorem arnoldiBasisPoly_succ {m : ℕ} (t : Fin m → ℂ) (N : ℕ) (j : Fin N) :
    arnoldiBasisPoly t N j.succ =
      Polynomial.C (vandermondeArnoldiH t N j.succ j)⁻¹ *
        (Polynomial.X * arnoldiBasisPoly t N j.castSucc -
          ∑ k : Fin (j.1 + 1),
            Polynomial.C (vandermondeArnoldiH t N ⟨k.1, by omega⟩ j) *
              arnoldiBasisPoly t N ⟨k.1, by omega⟩) :=
  arnoldiBasisPolyOfH_succ _ j

/-- Scalar basis values $q_0(z), \dots, q_N(z) \in \mathbb{C}$ computed at a target point $z$ by
the sequential Arnoldi evaluation loop over $k = 0, \dots, j$. -/
noncomputable def arnoldiEvalBasis {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin N) ℂ) (z : ℂ) :
    Fin (N + 1) → ℂ
  | ⟨0, _⟩ => 1
  | ⟨j + 1, hj⟩ =>
    let jFin : Fin N := ⟨j, Nat.lt_of_succ_lt_succ hj⟩
    let v₀ : ℂ := z * arnoldiEvalBasis H z ⟨j, Nat.lt_of_succ_lt hj⟩
    let sweep : Fin (j + 2) → ℂ :=
      Fin.induction v₀ fun k v ↦
        v - H ⟨k.1, by omega⟩ jFin * arnoldiEvalBasis H z ⟨k.1, by omega⟩
    sweep (Fin.last (j + 1)) / H jFin.succ jFin
termination_by k => k.1

/-- Initial value $q_0(z) = 1$ of `arnoldiEvalBasis`. -/
@[simp, grind =]
theorem arnoldiEvalBasis_zero {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin N) ℂ) (z : ℂ) :
    arnoldiEvalBasis H z 0 = 1 := by
  change arnoldiEvalBasis H z ⟨0, Nat.succ_pos N⟩ = 1
  rw [arnoldiEvalBasis]

/-- Scalar polynomial evaluation algorithm `arnoldiPolyEval H a z`, accumulating
$y = a_0 + \sum_{j=0}^{N-1} a_{j+1} q_{j+1}(z)$ from the Hessenberg matrix $H$ and basis
coefficients $a_0, \dots, a_N$ via the inner loop $k = 0, \dots, j$. -/
noncomputable def arnoldiPolyEval {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin N) ℂ)
    (a : Fin (N + 1) → ℂ) (z : ℂ) : ℂ :=
  (Fin.induction (motive := fun _ ↦ ℂ) (a 0)
    fun (j : Fin N) y ↦ y + a j.succ * arnoldiEvalBasis H z j.succ) (Fin.last N)

/-- Definitional expansion of `arnoldiPolyEval`. -/
theorem arnoldiPolyEval_def {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin N) ℂ)
    (a : Fin (N + 1) → ℂ) (z : ℂ) :
    arnoldiPolyEval H a z =
      (Fin.induction (motive := fun _ ↦ ℂ) (a 0)
        fun (j : Fin N) y ↦ y + a j.succ * arnoldiEvalBasis H z j.succ) (Fin.last N) := by rfl

private lemma arnoldiEvalBasis_succ {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin N) ℂ) (z : ℂ)
    (j : Fin N) :
    arnoldiEvalBasis H z j.succ =
      (let v₀ : ℂ := z * arnoldiEvalBasis H z j.castSucc
       let sweep : Fin (j.1 + 2) → ℂ :=
         Fin.induction v₀ fun s v ↦
           v - H ⟨s.1, by omega⟩ j * arnoldiEvalBasis H z ⟨s.1, by omega⟩
       sweep (Fin.last (j.1 + 1)) / H j.succ j) := by
  rcases j with ⟨j, hj⟩
  change arnoldiEvalBasis H z ⟨j + 1, Nat.succ_lt_succ hj⟩ = _
  rw [arnoldiEvalBasis]
  rfl

private lemma fin_induction_sub_eq {n : ℕ} (v₀ : ℂ) (f : Fin n → ℂ) (s : Fin (n + 1)) :
    (Fin.induction (motive := fun _ ↦ ℂ) v₀ fun (k : Fin n) v ↦ v - f k) s =
      v₀ - ∑ k : Fin n, if (k : ℕ) < (s : ℕ) then f k else 0 := by
  induction s using Fin.induction with
  | zero =>
    change v₀ = _
    simp
  | succ i ih =>
    change (Fin.induction (motive := fun _ ↦ ℂ) v₀ fun (k : Fin n) v ↦ v - f k) i.castSucc -
        f i = _
    rw [ih, Fin.val_castSucc]
    have hlhs : (∑ k : Fin n, if (k : ℕ) < (i.succ : ℕ) then f k else 0) =
        (∑ k ∈ Finset.univ.erase i, if (k : ℕ) < (i : ℕ) then f k else 0) + f i := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hne : (k : ℕ) ≠ (i : ℕ) := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hk)
        have hiff : (k : ℕ) < (i.succ : ℕ) ↔ (k : ℕ) < (i : ℕ) := by
          rw [Fin.val_succ]; omega
        simp only [hiff]
      · simp
    have hrhs : (∑ k : Fin n, if (k : ℕ) < (i : ℕ) then f k else 0) =
        ∑ k ∈ Finset.univ.erase i, if (k : ℕ) < (i : ℕ) then f k else 0 := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      simp
    rw [hlhs, hrhs]
    ring

private lemma arnoldiEvalBasis_eq_eval {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin N) ℂ) (z : ℂ)
    (k : Fin (N + 1)) :
    arnoldiEvalBasis H z k = (arnoldiBasisPolyOfH H k).eval z := by
  rcases k with ⟨k, hk⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | j
    · change arnoldiEvalBasis H z 0 = (arnoldiBasisPolyOfH H 0).eval z
      rw [arnoldiBasisPolyOfH_zero, Polynomial.eval_one, arnoldiEvalBasis_zero]
    · let jFin : Fin N := ⟨j, Nat.lt_of_succ_lt_succ hk⟩
      have hj_cast : jFin.castSucc = ⟨j, Nat.lt_of_succ_lt hk⟩ := rfl
      change arnoldiEvalBasis H z jFin.succ = (arnoldiBasisPolyOfH H jFin.succ).eval z
      rw [arnoldiBasisPolyOfH_succ, arnoldiEvalBasis_succ]
      dsimp only
      rw [fin_induction_sub_eq, hj_cast, ih j (Nat.lt_succ_self j) (Nat.lt_of_succ_lt hk)]
      have hsum : (∑ s : Fin (jFin.1 + 1),
          if (s : ℕ) < (Fin.last (jFin.1 + 1) : ℕ) then
            H ⟨s.1, by omega⟩ jFin * arnoldiEvalBasis H z ⟨s.1, by omega⟩
          else 0) =
          (∑ s : Fin (jFin.1 + 1),
            Polynomial.C (H ⟨s.1, by omega⟩ jFin) *
              arnoldiBasisPolyOfH H ⟨s.1, by omega⟩).eval z := by
        rw [Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hs_lt : (s : ℕ) < (Fin.last (jFin.1 + 1) : ℕ) := s.2
        rw [ite_eq_left hs_lt, Polynomial.eval_mul, Polynomial.eval_C, ih s.1 s.2 (by omega)]
      rw [hsum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_X, div_eq_inv_mul]

/-- **Global evaluation identity**: for every $z \in \mathbb{C}$, `arnoldiPolyEval` evaluates the
exact polynomial $\sum_{k=0}^N a_k P_k(z)$. -/
theorem arnoldiPolyEval_eq_eval_sum {m : ℕ} (t : Fin m → ℂ) (N : ℕ) (a : Fin (N + 1) → ℂ)
    (z : ℂ) :
    arnoldiPolyEval (vandermondeArnoldiH t N) a z =
      (∑ k : Fin (N + 1), Polynomial.C (a k) * arnoldiBasisPoly t N k).eval z := by
  let H := vandermondeArnoldiH t N
  have hacc : ∀ s : Fin (N + 1),
      (Fin.induction (motive := fun _ ↦ ℂ) (a 0)
        fun (j : Fin N) y ↦ y + a j.succ * arnoldiEvalBasis H z j.succ) s =
        ∑ k : Fin (N + 1), if (k : ℕ) ≤ (s : ℕ) then a k * arnoldiEvalBasis H z k else 0 := by
    intro s
    induction s using Fin.induction with
    | zero =>
      change a 0 = _
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (N + 1)))]
      have hrest : ∑ k ∈ Finset.univ.erase (0 : Fin (N + 1)),
          (if (k : ℕ) ≤ ((0 : Fin (N + 1)) : ℕ) then a k * arnoldiEvalBasis H z k else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk_ne : (k : ℕ) ≠ 0 := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hk)
        simp [hk_ne]
      rw [hrest, add_zero, ite_eq_left le_rfl, arnoldiEvalBasis_zero, mul_one]
    | succ j ih =>
      change (Fin.induction (motive := fun _ ↦ ℂ) (a 0)
          fun (r : Fin N) y ↦ y + a r.succ * arnoldiEvalBasis H z r.succ) j.castSucc +
          a j.succ * arnoldiEvalBasis H z j.succ = _
      rw [ih, Fin.val_castSucc]
      have hlhs : (∑ k : Fin (N + 1),
          if (k : ℕ) ≤ (j : ℕ) then a k * arnoldiEvalBasis H z k else 0) =
          ∑ k ∈ Finset.univ.erase j.succ,
            if (k : ℕ) ≤ (j : ℕ) then a k * arnoldiEvalBasis H z k else 0 := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j.succ)]
        simp
      have hrhs : (∑ k : Fin (N + 1),
          if (k : ℕ) ≤ (j.succ : ℕ) then a k * arnoldiEvalBasis H z k else 0) =
          (∑ k ∈ Finset.univ.erase j.succ,
            if (k : ℕ) ≤ (j : ℕ) then a k * arnoldiEvalBasis H z k else 0) +
          a j.succ * arnoldiEvalBasis H z j.succ := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j.succ)]
        congr 1
        · refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hne : (k : ℕ) ≠ (j.succ : ℕ) := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hk)
          have hiff : (k : ℕ) ≤ (j.succ : ℕ) ↔ (k : ℕ) ≤ (j : ℕ) := by
            rw [Fin.val_succ] at hne ⊢; omega
          simp only [hiff]
        · simp
      rw [hlhs, hrhs]
  rw [arnoldiPolyEval_def, hacc (Fin.last N), Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hle : (k : ℕ) ≤ N := Nat.lt_succ_iff.mp k.2
  simp only [Fin.val_last, hle, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C,
    arnoldiBasisPoly_def, arnoldiEvalBasis_eq_eval]
  rfl

/-- **Exact polynomial degrees**: under `N + 1 ≤ (Finset.univ.image t).card`, the $k$-th Arnoldi
basis polynomial has exact degree $k$. -/
theorem degree_arnoldiBasisPoly {m : ℕ} {t : Fin m → ℂ} {N : ℕ}
    (hcard : N + 1 ≤ (Finset.univ.image t).card) (k : Fin (N + 1)) :
    (arnoldiBasisPoly t N k).degree = ((k.1 : ℕ) : WithBot ℕ) := by
  rcases k with ⟨k, hk⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | j
    · change (arnoldiBasisPoly t N 0).degree = 0
      simp
    · let jFin : Fin N := ⟨j, Nat.lt_of_succ_lt_succ hk⟩
      change (arnoldiBasisPoly t N jFin.succ).degree = ((j + 1 : ℕ) : WithBot ℕ)
      rw [arnoldiBasisPoly_succ]
      have hsub_ne : (vandermondeArnoldiH t N jFin.succ jFin)⁻¹ ≠ 0 :=
        inv_ne_zero (vandermondeArnoldiH_subdiag_ne_zero hcard jFin)
      have hprev_deg : (arnoldiBasisPoly t N jFin.castSucc).degree = ((j : ℕ) : WithBot ℕ) :=
        ih j (Nat.lt_succ_self j) (Nat.lt_of_succ_lt hk)
      have hX_deg : (Polynomial.X * arnoldiBasisPoly t N jFin.castSucc).degree =
          ((j + 1 : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_mul, Polynomial.degree_X, hprev_deg]
        exact add_comm 1 ((j : ℕ) : WithBot ℕ)
      have hsum_lt : (∑ s : Fin (j + 1),
          Polynomial.C (vandermondeArnoldiH t N ⟨s.1, by omega⟩ jFin) *
            arnoldiBasisPoly t N ⟨s.1, by omega⟩).degree <
          ((j + 1 : ℕ) : WithBot ℕ) := by
        refine (Polynomial.degree_sum_le _ _).trans_lt ?_
        refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (j + 1))).mpr fun s _ ↦ ?_
        have hs_deg : (arnoldiBasisPoly t N ⟨s.1, by omega⟩).degree = ((s.1 : ℕ) : WithBot ℕ) :=
          ih s.1 s.2 (by omega)
        calc
          (Polynomial.C (vandermondeArnoldiH t N ⟨s.1, by omega⟩ jFin) *
              arnoldiBasisPoly t N ⟨s.1, by omega⟩).degree
            ≤ (Polynomial.C (vandermondeArnoldiH t N ⟨s.1, by omega⟩ jFin)).degree +
                (arnoldiBasisPoly t N ⟨s.1, by omega⟩).degree := Polynomial.degree_mul_le _ _
          _ ≤ 0 + ((s.1 : ℕ) : WithBot ℕ) := add_le_add Polynomial.degree_C_le hs_deg.le
          _ = ((s.1 : ℕ) : WithBot ℕ) := zero_add _
          _ < ((j + 1 : ℕ) : WithBot ℕ) := WithBot.coe_lt_coe.mpr s.2
      rw [Polynomial.degree_C_mul hsub_ne, Polynomial.degree_sub_eq_left_of_degree_lt]
      · exact hX_deg
      · rwa [hX_deg]

/-- **Test-point consistency**: under `N + 1 ≤ (Finset.univ.image t).card`, evaluating the $k$-th
Arnoldi basis polynomial at test point $t_i$ recovers entry $i$ of `vandermondeArnoldiQ t N k`. -/
theorem eval_arnoldiBasisPoly_apply {m : ℕ} {t : Fin m → ℂ} {N : ℕ}
    (hcard : N + 1 ≤ (Finset.univ.image t).card) (k : Fin (N + 1)) (i : Fin m) :
    (arnoldiBasisPoly t N k).eval (t i) = vandermondeArnoldiQ t N k i := by
  have hm : 0 < m := pos_of_card_image_ge hcard
  rcases k with ⟨k, hk⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | j
    · change (arnoldiBasisPoly t N 0).eval (t i) = vandermondeArnoldiQ t N 0 i
      simp
    · let jFin : Fin N := ⟨j, Nat.lt_of_succ_lt_succ hk⟩
      change (arnoldiBasisPoly t N jFin.succ).eval (t i) = vandermondeArnoldiQ t N jFin.succ i
      have hsub_ne : vandermondeArnoldiH t N jFin.succ jFin ≠ 0 :=
        vandermondeArnoldiH_subdiag_ne_zero hcard jFin
      have hstep := congrArg (fun v : Fin m → ℂ ↦ v i)
        (vandermondeArnoldi_step_eq hm t N jFin)
      simp only [Finset.sum_apply, Pi.smul_apply] at hstep
      rw [sum_vandermondeArnoldiH_smul_eq t N jFin (fun r ↦ vandermondeArnoldiQ t N r i)] at hstep
      simp only [smul_eq_mul] at hstep
      have hj_cast : jFin.castSucc = ⟨j, Nat.lt_of_succ_lt hk⟩ := rfl
      rw [arnoldiBasisPoly_succ, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_finsetSum, hj_cast,
        ih j (Nat.lt_succ_self j) (Nat.lt_of_succ_lt hk)]
      have hsum_ih : (∑ s : Fin (j + 1),
          (Polynomial.C (vandermondeArnoldiH t N ⟨s.1, by omega⟩ jFin) *
            arnoldiBasisPoly t N ⟨s.1, by omega⟩).eval (t i)) =
          ∑ s : Fin (j + 1),
            vandermondeArnoldiH t N ⟨s.1, by omega⟩ jFin *
              vandermondeArnoldiQ t N ⟨s.1, by omega⟩ i := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Polynomial.eval_mul, Polynomial.eval_C, ih s.1 s.2 (by omega)]
      rw [hsum_ih, inv_mul_eq_iff_eq_mul₀ hsub_ne, ← hj_cast, hstep]
      ring

private lemma degree_sum_arnoldiBasisPoly_le {m : ℕ} {t : Fin m → ℂ} {N : ℕ}
    (hcard : N + 1 ≤ (Finset.univ.image t).card) (a : Fin (N + 1) → ℂ) :
    (∑ k : Fin (N + 1), Polynomial.C (a k) * arnoldiBasisPoly t N k).degree ≤
      ((N : ℕ) : WithBot ℕ) := by
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun k _ ↦ ?_)
  calc
    (Polynomial.C (a k) * arnoldiBasisPoly t N k).degree
      ≤ (Polynomial.C (a k)).degree + (arnoldiBasisPoly t N k).degree :=
        Polynomial.degree_mul_le _ _
    _ ≤ 0 + ((k.1 : ℕ) : WithBot ℕ) :=
      add_le_add Polynomial.degree_C_le (degree_arnoldiBasisPoly hcard k).le
    _ = ((k.1 : ℕ) : WithBot ℕ) := zero_add _
    _ ≤ ((N : ℕ) : WithBot ℕ) := WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp k.2)

/-- Linear independence of the Arnoldi basis polynomials $P_0, \dots, P_N \in \mathbb{C}[X]$ under
`N + 1 ≤ (Finset.univ.image t).card`. -/
theorem linearIndependent_arnoldiBasisPoly {m : ℕ} {t : Fin m → ℂ} {N : ℕ}
    (hcard : N + 1 ≤ (Finset.univ.image t).card) :
    LinearIndependent ℂ (arnoldiBasisPoly t N) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha k
  have heval_zero : ∀ i : Fin m,
      (∑ r : Fin (N + 1), Polynomial.C (a r) * arnoldiBasisPoly t N r).eval (t i) = 0 := by
    intro i
    have hEq : (∑ r : Fin (N + 1), Polynomial.C (a r) * arnoldiBasisPoly t N r) =
        ∑ r : Fin (N + 1), a r • arnoldiBasisPoly t N r := by
      refine Finset.sum_congr rfl fun r _ ↦ (Polynomial.smul_eq_C_mul (a r)).symm
    rw [hEq, ha, Polynomial.eval_zero]
  have hvec_zero : ∑ r : Fin (N + 1), a r • vandermondeArnoldiQ t N r = 0 := by
    ext i
    have hi := heval_zero i
    rw [Polynomial.eval_finsetSum] at hi
    simpa [eval_arnoldiBasisPoly_apply hcard] using hi
  have hinner := congrArg (discreteInner (vandermondeArnoldiQ t N k)) hvec_zero
  rw [discreteInner_sum_right, show discreteInner (vandermondeArnoldiQ t N k) 0 = 0 by
    simp [discreteInner_def]] at hinner
  have hterm : ∑ r : Fin (N + 1),
      discreteInner (vandermondeArnoldiQ t N k) (a r • vandermondeArnoldiQ t N r) = a k := by
    simp [discreteInner_smul_right, discreteInner_vandermondeArnoldiQ hcard]
  rwa [hterm] at hinner

/-- Every polynomial $p \in \mathbb{C}[X]$ of degree at most $N$ admits an expansion in the
Arnoldi basis polynomials $P_0, \dots, P_N$. -/
theorem exists_eq_sum_arnoldiBasisPoly {m : ℕ} {t : Fin m → ℂ} {N : ℕ}
    (hcard : N + 1 ≤ (Finset.univ.image t).card) {p : ℂ[X]}
    (hp : p.degree ≤ ((N : ℕ) : WithBot ℕ)) :
    ∃ a : Fin (N + 1) → ℂ, p = ∑ k : Fin (N + 1), Polynomial.C (a k) * arnoldiBasisPoly t N k := by
  have hval_mem : (fun i : Fin m ↦ p.eval (t i)) ∈
      Submodule.span ℂ (Set.range (vandermondeArnoldiQ t N)) := by
    rw [span_vandermondeArnoldiQ_eq_monomial_span hcard]
    have hp_eval : (fun i : Fin m ↦ p.eval (t i)) =
        ∑ r : Fin (N + 1), p.coeff (r : ℕ) • fun i : Fin m ↦ t i ^ (r : ℕ) := by
      ext i
      have hdeg_lt : p.natDegree < N + 1 :=
        Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le hp)
      rw [Polynomial.eval_eq_sum_range' hdeg_lt, Finset.sum_apply, ← Fin.sum_univ_eq_sum_range]
      simp [Pi.smul_apply]
    rw [hp_eval]
    exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  rw [Submodule.mem_span_range_iff_exists_fun] at hval_mem
  rcases hval_mem with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  let P := ∑ k : Fin (N + 1), Polynomial.C (a k) * arnoldiBasisPoly t N k
  have hdiff_deg : (p - P).degree ≤ ((N : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_sub_le p P).trans (max_le hp (degree_sum_arnoldiBasisPoly_le hcard a))
  have hdiff_eval : ∀ i : Fin m, (p - P).eval (t i) = 0 := by
    intro i
    have hi := congrArg (fun v : Fin m → ℂ ↦ v i) ha
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
    rw [Polynomial.eval_sub, ← hi]
    have hP_i : P.eval (t i) = ∑ k : Fin (N + 1), a k * vandermondeArnoldiQ t N k i := by
      dsimp only [P]
      rw [Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, eval_arnoldiBasisPoly_apply hcard]
    rw [hP_i, sub_self]
  exact sub_eq_zero.mp (poly_eq_zero_of_degree_le_of_eval_image_eq_zero hdiff_deg hcard hdiff_eval)

/-- Discrete least-squares coefficient vector $a_k = \langle q_k, f(t) \rangle_m$ of a function $f$
in the Vandermonde–Arnoldi basis on test points $t$. -/
noncomputable def arnoldiLeastSquaresCoeff {m : ℕ} (t : Fin m → ℂ) (N : ℕ) (f : ℂ → ℂ) :
    Fin (N + 1) → ℂ :=
  fun k ↦ discreteInner (vandermondeArnoldiQ t N k) (f ∘ t)

/-- Definitional expansion of `arnoldiLeastSquaresCoeff`. -/
theorem arnoldiLeastSquaresCoeff_def {m : ℕ} (t : Fin m → ℂ) (N : ℕ) (f : ℂ → ℂ)
    (k : Fin (N + 1)) :
    arnoldiLeastSquaresCoeff t N f k = discreteInner (vandermondeArnoldiQ t N k) (f ∘ t) := by rfl

/-- Least-squares polynomial $\sum_{k=0}^N \langle q_k, f(t) \rangle_m P_k \in \mathbb{C}[X]$ in
the Vandermonde–Arnoldi basis. -/
noncomputable def arnoldiLeastSquaresPoly {m : ℕ} (t : Fin m → ℂ) (N : ℕ) (f : ℂ → ℂ) : ℂ[X] :=
  ∑ k : Fin (N + 1), Polynomial.C (arnoldiLeastSquaresCoeff t N f k) * arnoldiBasisPoly t N k

/-- Definitional expansion of `arnoldiLeastSquaresPoly`. -/
theorem arnoldiLeastSquaresPoly_def {m : ℕ} (t : Fin m → ℂ) (N : ℕ) (f : ℂ → ℂ) :
    arnoldiLeastSquaresPoly t N f =
      ∑ k : Fin (N + 1),
        Polynomial.C (arnoldiLeastSquaresCoeff t N f k) * arnoldiBasisPoly t N k := by rfl

/-- Under `N + 1 ≤ (Finset.univ.image t).card`, `arnoldiLeastSquaresPoly t N f` has degree at most
$N$. -/
theorem degree_arnoldiLeastSquaresPoly_le {m : ℕ} {t : Fin m → ℂ} {N : ℕ}
    (hcard : N + 1 ≤ (Finset.univ.image t).card) (f : ℂ → ℂ) :
    (arnoldiLeastSquaresPoly t N f).degree ≤ ((N : ℕ) : WithBot ℕ) :=
  degree_sum_arnoldiBasisPoly_le hcard (arnoldiLeastSquaresCoeff t N f)

/-- **Global least-squares optimality of `arnoldiLeastSquaresPoly`**: under
`N + 1 ≤ (Finset.univ.image t).card`, `arnoldiLeastSquaresPoly t N f` achieves the global minimum
(`IsLeast`) of $\sum_{i=0}^{m-1} \|p(t_i) - f(t_i)\|^2$ over all polynomials $p \in \mathbb{C}[X]$
of degree at most $N$. -/
theorem isLeast_arnoldiLeastSquaresPoly {m : ℕ} {t : Fin m → ℂ} {N : ℕ}
    (hcard : N + 1 ≤ (Finset.univ.image t).card) (f : ℂ → ℂ) :
    IsLeast
      ((fun p : ℂ[X] ↦ ∑ i : Fin m, ‖p.eval (t i) - f (t i)‖ ^ 2) ''
        {p : ℂ[X] | p.degree ≤ ((N : ℕ) : WithBot ℕ)})
      (∑ i : Fin m, ‖(arnoldiLeastSquaresPoly t N f).eval (t i) - f (t i)‖ ^ 2) := by
  have hm : 0 < m := pos_of_card_image_ge hcard
  refine ⟨⟨arnoldiLeastSquaresPoly t N f, degree_arnoldiLeastSquaresPoly_le hcard f, rfl⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  let p_ls := arnoldiLeastSquaresPoly t N f
  let rVec : Fin m → ℂ := fun i ↦ p_ls.eval (t i) - f (t i)
  let dVec : Fin m → ℂ := fun i ↦ p.eval (t i) - p_ls.eval (t i)
  have hpeval_ls : ∀ i : Fin m,
      p_ls.eval (t i) = ∑ k : Fin (N + 1),
        arnoldiLeastSquaresCoeff t N f k * vandermondeArnoldiQ t N k i := by
    intro i
    dsimp only [p_ls]
    rw [arnoldiLeastSquaresPoly_def, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, eval_arnoldiBasisPoly_apply hcard]
  have horth_basis : ∀ k : Fin (N + 1), discreteInner (vandermondeArnoldiQ t N k) rVec = 0 := by
    intro k
    have hr_eq : rVec = (∑ s : Fin (N + 1),
        arnoldiLeastSquaresCoeff t N f s • vandermondeArnoldiQ t N s) - (f ∘ t) := by
      ext i; simp [rVec, hpeval_ls]
    rw [hr_eq, discreteInner_sub_right, discreteInner_sum_right]
    have hsum : ∑ s : Fin (N + 1),
        discreteInner (vandermondeArnoldiQ t N k)
          (arnoldiLeastSquaresCoeff t N f s • vandermondeArnoldiQ t N s) =
        arnoldiLeastSquaresCoeff t N f k := by
      simp [discreteInner_smul_right, discreteInner_vandermondeArnoldiQ hcard]
    rw [hsum, arnoldiLeastSquaresCoeff_def, sub_self]
  have hsub_deg : (p - p_ls).degree ≤ ((N : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_sub_le p p_ls).trans
      (max_le hp (degree_arnoldiLeastSquaresPoly_le hcard f))
  obtain ⟨b, hb⟩ := exists_eq_sum_arnoldiBasisPoly hcard hsub_deg
  have hd_eq : dVec = ∑ k : Fin (N + 1), b k • vandermondeArnoldiQ t N k := by
    ext i
    have hi := congrArg (Polynomial.eval (t i)) hb
    rw [Polynomial.eval_sub, Polynomial.eval_finsetSum] at hi
    change p.eval (t i) - p_ls.eval (t i) = (∑ k : Fin (N + 1), b k • vandermondeArnoldiQ t N k) i
    rw [hi, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, eval_arnoldiBasisPoly_apply hcard, Pi.smul_apply,
      smul_eq_mul]
  have horth_eucl : inner ℂ (toScaledEuclidean dVec) (toScaledEuclidean rVec) = 0 := by
    rw [inner_toScaledEuclidean, hd_eq, discreteInner_sum_left]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [discreteInner_smul_left, horth_basis k, mul_zero]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (toScaledEuclidean dVec) (toScaledEuclidean rVec) horth_eucl
  have hadd : dVec + rVec = fun i ↦ p.eval (t i) - f (t i) := by
    ext i; dsimp [dVec, rVec]; ring
  rw [← toScaledEuclidean_add, hadd, norm_toScaledEuclidean, norm_toScaledEuclidean,
    norm_toScaledEuclidean] at hpyth
  have hscale : ∀ v : Fin m → ℂ, discreteNorm v * discreteNorm v * (m : ℝ) =
      ∑ i : Fin m, ‖v i‖ ^ 2 := by
    intro v
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    rw [← sq, discreteNorm_def, div_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt hm_pos.le, div_mul_cancel₀ _ hm_pos.ne']
  have hmul := congrArg (· * (m : ℝ)) hpyth
  rw [add_mul, hscale, hscale, hscale] at hmul
  have hd_nonneg : 0 ≤ ∑ i : Fin m, ‖dVec i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  dsimp only
  linarith

end VandermondeArnoldi

/-! ### 3. Printed Pseudocode Transcriptions and Counterexamples -/

section PrintedPseudocodeCounterexamples

/-- Verbatim transcription of one outer step $j$ of the printed Vandermonde–Arnoldi pseudocode
(inner loop over `Fin j` corresponding to $k = 0, \dots, j - 1$, using $q_j^* v / m$ as the
projection scalar). -/
noncomputable def printedArnoldiStep {m j : ℕ} (t : Fin m → ℂ)
    (q : Fin (j + 1) → (Fin m → ℂ)) : Fin m → ℂ :=
  let v₀ : Fin m → ℂ := fun i ↦ t i * q (Fin.last j) i
  let sweep : Fin (j + 1) → (Fin m → ℂ) :=
    Fin.induction v₀ fun k v ↦ v - discreteInner (q (Fin.last j)) v • q k.castSucc
  let vEnd := sweep (Fin.last j)
  (discreteNorm vEnd : ℂ)⁻¹ • vEnd

/-- Definitional expansion of `printedArnoldiStep`. -/
theorem printedArnoldiStep_def {m j : ℕ} (t : Fin m → ℂ) (q : Fin (j + 1) → (Fin m → ℂ)) :
    printedArnoldiStep t q =
      let v₀ : Fin m → ℂ := fun i ↦ t i * q (Fin.last j) i
      let sweep : Fin (j + 1) → (Fin m → ℂ) :=
        Fin.induction v₀ fun k v ↦ v - discreteInner (q (Fin.last j)) v • q k.castSucc
      (discreteNorm (sweep (Fin.last j)) : ℂ)⁻¹ • sweep (Fin.last j) := by rfl

/-- Variant of one outer step $j$ in which the inner loop runs over $k = 0, \dots, j$
(`Fin (j + 1)`), while retaining the printed projection scalar $q_j^* v / m$ instead of
$q_k^* v / m$. -/
noncomputable def printedInnerIndexStep {m j : ℕ} (t : Fin m → ℂ)
    (q : Fin (j + 1) → (Fin m → ℂ)) : Fin m → ℂ :=
  let v₀ : Fin m → ℂ := fun i ↦ t i * q (Fin.last j) i
  let sweep : Fin (j + 2) → (Fin m → ℂ) :=
    Fin.induction v₀ fun k v ↦ v - discreteInner (q (Fin.last j)) v • q k
  let vEnd := sweep (Fin.last (j + 1))
  (discreteNorm vEnd : ℂ)⁻¹ • vEnd

/-- Definitional expansion of `printedInnerIndexStep`. -/
theorem printedInnerIndexStep_def {m j : ℕ} (t : Fin m → ℂ) (q : Fin (j + 1) → (Fin m → ℂ)) :
    printedInnerIndexStep t q =
      let v₀ : Fin m → ℂ := fun i ↦ t i * q (Fin.last j) i
      let sweep : Fin (j + 2) → (Fin m → ℂ) :=
        Fin.induction v₀ fun k v ↦ v - discreteInner (q (Fin.last j)) v • q k
      (discreteNorm (sweep (Fin.last (j + 1))) : ℂ)⁻¹ • sweep (Fin.last (j + 1)) := by rfl

/-- **Counterexample 1 ($j = 0$ empty inner loop)**: for $m = 3$ injective test points
$t = [1, 2, 4]$ and $q_0 = [1, 1, 1]$, the empty $k = 0, \dots, -1$ loop at $j = 0$ produces $q_1$
with $\langle q_0, q_1 \rangle_m \ne 0$. -/
theorem printedArnoldi_j0_nonorthogonal_counterexample :
    let t : Fin 3 → ℂ := ![(1 : ℂ), 2, 4]
    let q₀ : Fin 3 → ℂ := fun _ ↦ 1
    let q₁ : Fin 3 → ℂ := printedArnoldiStep t (fun _ : Fin 1 ↦ q₀)
    Function.Injective t ∧ discreteInner q₀ q₁ ≠ 0 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  · change discreteInner (fun _ : Fin 3 ↦ (1 : ℂ))
        ((discreteNorm (fun i : Fin 3 ↦ ![(1 : ℂ), 2, 4] i * 1) : ℂ)⁻¹ •
          fun i : Fin 3 ↦ ![(1 : ℂ), 2, 4] i * 1) ≠ 0
    rw [discreteInner_smul_right]
    have hnorm_pos : 0 < discreteNorm (fun i : Fin 3 ↦ ![(1 : ℂ), 2, 4] i * 1) := by
      rw [discreteNorm_def]
      refine div_pos (Real.sqrt_pos.mpr ?_) (Real.sqrt_pos.mpr (by norm_num))
      rw [Fin.sum_univ_three]
      norm_num
    have hinv_ne : ((discreteNorm (fun i : Fin 3 ↦ ![(1 : ℂ), 2, 4] i * 1) : ℂ))⁻¹ ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr hnorm_pos.ne')
    have hinner_ne :
        discreteInner (fun _ : Fin 3 ↦ (1 : ℂ))
          (fun i : Fin 3 ↦ ![(1 : ℂ), 2, 4] i * 1) ≠ 0 := by
      rw [discreteInner_def, Fin.sum_univ_three]
      norm_num
    exact mul_ne_zero hinv_ne hinner_ne

/-- **Counterexample 2 ($j = 1$ inner-product index $q_j^*$ vs $q_k^*$)**: for $m = 3$ symmetric
injective test points $t = [-1, 0, 1]$, $q_0 = [1, 1, 1]$ and $q_1$ are genuinely orthogonal at
$j = 0$, yet at $j = 1$ using $q_j^* v / m$ instead of $q_k^* v / m$ leaves $q_2$ non-orthogonal
to $q_0$ both under `printedArnoldiStep` ($k = 0, \dots, j - 1$) and under `printedInnerIndexStep`
($k = 0, \dots, j$). -/
theorem printedArnoldi_j1_inner_index_counterexample :
    let t : Fin 3 → ℂ := ![(-1 : ℂ), 0, 1]
    let q₀ : Fin 3 → ℂ := fun _ ↦ 1
    let q₁ : Fin 3 → ℂ := printedArnoldiStep t (fun _ : Fin 1 ↦ q₀)
    let q : Fin 2 → (Fin 3 → ℂ) := ![q₀, q₁]
    Function.Injective t ∧
      discreteInner q₀ q₁ = 0 ∧
      discreteInner q₀ (printedArnoldiStep t q) ≠ 0 ∧
      discreteInner q₀ (printedInnerIndexStep t q) ≠ 0 := by
  set t : Fin 3 → ℂ := ![(-1 : ℂ), 0, 1]
  set q₀ : Fin 3 → ℂ := fun _ ↦ 1
  set q₁ : Fin 3 → ℂ := printedArnoldiStep t (fun _ : Fin 1 ↦ q₀)
  set q : Fin 2 → (Fin 3 → ℂ) := ![q₀, q₁]
  have hinj : Function.Injective t := by
    intro a b hab
    fin_cases a <;> fin_cases b
    all_goals first | rfl | (exfalso; have := congrArg Complex.re hab; norm_num [t] at this)
  let v0_step0 : Fin 3 → ℂ := fun i ↦ t i * 1
  have hs_pos : 0 < discreteNorm v0_step0 := by
    rw [discreteNorm_def]
    refine div_pos (Real.sqrt_pos.mpr ?_) (Real.sqrt_pos.mpr (by norm_num))
    rw [Fin.sum_univ_three]
    simp [v0_step0, t]
  have hs_ne : ((discreteNorm v0_step0 : ℂ))⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr hs_pos.ne')
  have hq₁_eq : q₁ = ((discreteNorm v0_step0 : ℂ))⁻¹ • v0_step0 := rfl
  have horth01 : discreteInner q₀ q₁ = 0 := by
    rw [hq₁_eq, discreteInner_smul_right, discreteInner_def, Fin.sum_univ_three]
    simp [q₀, v0_step0, t]
  let w : Fin 3 → ℂ := fun i ↦ t i * q₁ i
  have hw_orth : discreteInner q₁ w = 0 := by
    rw [discreteInner_def, Fin.sum_univ_three]
    simp [w, hq₁_eq, v0_step0, t]
  have hw_norm_pos : 0 < discreteNorm w := by
    rw [discreteNorm_def]
    refine div_pos (Real.sqrt_pos.mpr ?_) (Real.sqrt_pos.mpr (by norm_num))
    rw [Fin.sum_univ_three]
    have h0 : 0 < ‖w 0‖ ^ 2 := by
      have ht0 : t 0 ≠ 0 := by simp [t]
      have hv0_ne : v0_step0 0 ≠ 0 := by simp [v0_step0, t]
      have hq1_0 : q₁ 0 ≠ 0 := by
        rw [hq₁_eq, Pi.smul_apply, smul_eq_mul]
        exact mul_ne_zero hs_ne hv0_ne
      have hw0 : w 0 ≠ 0 := mul_ne_zero ht0 hq1_0
      positivity
    linarith [sq_nonneg ‖w 1‖, sq_nonneg ‖w 2‖]
  have hw_inv_ne : ((discreteNorm w : ℂ))⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr hw_norm_pos.ne')
  have hq₀w_ne : discreteInner q₀ w ≠ 0 := by
    have hw_eq : w = ((discreteNorm v0_step0 : ℂ))⁻¹ • fun i ↦ t i * v0_step0 i := by
      ext i; simp [w, hq₁_eq, mul_left_comm]
    rw [hw_eq, discreteInner_smul_right]
    refine mul_ne_zero hs_ne ?_
    rw [discreteInner_def, Fin.sum_univ_three]
    simp [q₀, v0_step0, t]
  have hlast : q (Fin.last 1) = q₁ := rfl
  have hv0 : (fun i ↦ t i * q (Fin.last 1) i) = w := rfl
  have hstep1 : printedArnoldiStep t q = ((discreteNorm w : ℂ))⁻¹ • w := by
    rw [printedArnoldiStep_def]
    dsimp only
    rw [hv0]
    have hsweep1 : (Fin.induction (motive := fun _ ↦ Fin 3 → ℂ) w
        (fun (k : Fin 1) v ↦ v - discreteInner (q (Fin.last 1)) v • q k.castSucc))
        (Fin.last 1) = w := by
      change w - discreteInner (q (Fin.last 1)) w • q (0 : Fin 1).castSucc = w
      rw [hlast, hw_orth, zero_smul, sub_zero]
    rw [hsweep1]
  have hstep2 : printedInnerIndexStep t q = ((discreteNorm w : ℂ))⁻¹ • w := by
    rw [printedInnerIndexStep_def]
    dsimp only
    rw [hv0]
    let F : Fin 2 → (Fin 3 → ℂ) → (Fin 3 → ℂ) :=
      fun k v ↦ v - discreteInner (q (Fin.last 1)) v • q k
    have hs1 : Fin.induction (motive := fun _ ↦ Fin 3 → ℂ) w F (1 : Fin 3) = w := by
      change F 0 w = w
      dsimp only [F]
      rw [hlast, hw_orth, zero_smul, sub_zero]
    have hs2 : Fin.induction (motive := fun _ ↦ Fin 3 → ℂ) w F (Fin.last 2) = w := by
      change F 1 (Fin.induction (motive := fun _ ↦ Fin 3 → ℂ) w F (1 : Fin 3)) = w
      rw [hs1]
      dsimp only [F]
      rw [hlast, hw_orth, zero_smul, sub_zero]
    rw [hs2]
  refine ⟨hinj, horth01, ?_, ?_⟩
  · rw [hstep1, discreteInner_smul_right]; exact mul_ne_zero hw_inv_ne hq₀w_ne
  · rw [hstep2, discreteInner_smul_right]; exact mul_ne_zero hw_inv_ne hq₀w_ne

/-- Scalar basis values $q_0(z), \dots, q_N(z) \in \mathbb{C}$ computed at a target point $z$ by
the verbatim printed evaluation loop over `Fin j` ($k = 0, \dots, j - 1$). -/
noncomputable def printedArnoldiEvalBasis {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin N) ℂ)
    (z : ℂ) : Fin (N + 1) → ℂ
  | ⟨0, _⟩ => 1
  | ⟨j + 1, hj⟩ =>
    let jFin : Fin N := ⟨j, Nat.lt_of_succ_lt_succ hj⟩
    let v₀ : ℂ := z * printedArnoldiEvalBasis H z ⟨j, Nat.lt_of_succ_lt hj⟩
    let sweep : Fin (j + 1) → ℂ :=
      Fin.induction v₀ fun k v ↦
        v - H ⟨k.1, by omega⟩ jFin * printedArnoldiEvalBasis H z ⟨k.1, by omega⟩
    sweep (Fin.last j) / H jFin.succ jFin
termination_by k => k.1

/-- Initial value $q_0(z) = 1$ of `printedArnoldiEvalBasis`. -/
@[simp, grind =]
theorem printedArnoldiEvalBasis_zero {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin N) ℂ) (z : ℂ) :
    printedArnoldiEvalBasis H z 0 = 1 := by
  change printedArnoldiEvalBasis H z ⟨0, Nat.succ_pos N⟩ = 1
  rw [printedArnoldiEvalBasis]

/-- Verbatim transcription of the printed scalar polynomial evaluation algorithm, accumulating
$y = a_0 + \sum_{j=0}^{N-1} a_{j+1} q_{j+1}(z)$ from the Hessenberg matrix $H$ and basis
coefficients $a_0, \dots, a_N$ with the printed inner loop over `Fin j`
($k = 0, \dots, j - 1$). -/
noncomputable def printedArnoldiPolyEval {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin N) ℂ)
    (a : Fin (N + 1) → ℂ) (z : ℂ) : ℂ :=
  (Fin.induction (motive := fun _ ↦ ℂ) (a 0)
    fun (j : Fin N) y ↦ y + a j.succ * printedArnoldiEvalBasis H z j.succ) (Fin.last N)

/-- Definitional expansion of `printedArnoldiPolyEval`. -/
theorem printedArnoldiPolyEval_def {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin N) ℂ)
    (a : Fin (N + 1) → ℂ) (z : ℂ) :
    printedArnoldiPolyEval H a z =
      (Fin.induction (motive := fun _ ↦ ℂ) (a 0)
        fun (j : Fin N) y ↦ y + a j.succ * printedArnoldiEvalBasis H z j.succ) (Fin.last N) := by
  rfl

/-- **Counterexample 3 ($j = 0$ empty inner loop in polynomial evaluation)**: for $m = 3$ injective
test points $t = [1, 2, 4]$, degree $N = 1$, and basis coefficient vector $a = [0, 1]$ (selecting
the degree-$1$ basis polynomial $P_1$), at every test point $t_i$ the printed evaluation algorithm
`printedArnoldiPolyEval` disagrees with `vandermondeArnoldiQ t 1 1 i`, whereas the repaired
algorithm `arnoldiPolyEval` equals `vandermondeArnoldiQ t 1 1 i`. -/
theorem printedArnoldiPolyEval_j0_counterexample :
    let t : Fin 3 → ℂ := ![(1 : ℂ), 2, 4]
    let a : Fin 2 → ℂ := ![(0 : ℂ), 1]
    Function.Injective t ∧
      1 + 1 ≤ (Finset.univ.image t).card ∧
      (∀ i : Fin 3,
        printedArnoldiPolyEval (vandermondeArnoldiH t 1) a (t i) ≠
          vandermondeArnoldiQ t 1 1 i) ∧
      (∀ i : Fin 3,
        arnoldiPolyEval (vandermondeArnoldiH t 1) a (t i) =
          vandermondeArnoldiQ t 1 1 i) := by
  set t : Fin 3 → ℂ := ![(1 : ℂ), 2, 4]
  set a : Fin 2 → ℂ := ![(0 : ℂ), 1]
  set H := vandermondeArnoldiH t 1
  have hinj : Function.Injective t := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [t]
  have hcard : 1 + 1 ≤ (Finset.univ.image t).card :=
    card_image_ge_of_injective hinj (by decide)
  have hH10_ne : H 1 0 ≠ 0 := vandermondeArnoldiH_subdiag_ne_zero hcard 0
  have hH00_ne : H 0 0 ≠ 0 := by
    change vandermondeArnoldiH t 1 0 0 ≠ 0
    simp only [vandermondeArnoldiH_def, Fin.val_zero, le_refl, ↓reduceDIte, vandermondeMgsCoeff_def]
    change discreteInner (vandermondeArnoldiVec t 0)
        (fun r : Fin 3 ↦ t r * vandermondeArnoldiVec t 0 r) ≠ 0
    rw [vandermondeArnoldiVec_zero, discreteInner_def, Fin.sum_univ_three]
    norm_num [t]
  refine ⟨hinj, hcard, ?_, ?_⟩
  · intro i hEq
    have hprinted : printedArnoldiPolyEval H a (t i) = t i / H 1 0 := by
      change a 0 + a 1 * printedArnoldiEvalBasis H (t i) ⟨1, by decide⟩ = t i / H 1 0
      rw [printedArnoldiEvalBasis]
      dsimp only
      have hb0 : printedArnoldiEvalBasis H (t i) ⟨0, by decide⟩ = 1 := by
        rw [printedArnoldiEvalBasis]
      rw [hb0]
      simp [a]
    rw [hprinted] at hEq
    have hmul : t i = H 1 0 * vandermondeArnoldiQ t 1 1 i :=
      ((div_eq_iff hH10_ne).mp hEq).trans (mul_comm _ _)
    have hstep := congrArg (fun v : Fin 3 → ℂ ↦ v i)
      (vandermondeArnoldi_step_eq (by decide) t 1 0)
    rw [Finset.sum_apply, Fin.sum_univ_two] at hstep
    simp only [Fin.castSucc_zero, vandermondeArnoldiQ_zero, mul_one, Pi.smul_apply,
      smul_eq_mul] at hstep
    have h00 : H 0 0 = 0 := by
      dsimp only [H] at hmul ⊢
      calc
        vandermondeArnoldiH t 1 0 0 =
            (vandermondeArnoldiH t 1 0 0 +
              vandermondeArnoldiH t 1 1 0 * vandermondeArnoldiQ t 1 1 i) -
            vandermondeArnoldiH t 1 1 0 * vandermondeArnoldiQ t 1 1 i := by ring
        _ = t i - t i := by rw [← hstep, ← hmul]
        _ = 0 := sub_self _
    exact hH00_ne h00
  · intro i
    rw [arnoldiPolyEval_eq_eval_sum, Fin.sum_univ_two]
    simp [a, eval_arnoldiBasisPoly_apply hcard]

end PrintedPseudocodeCounterexamples

end Papers.arxiv_2512_06140

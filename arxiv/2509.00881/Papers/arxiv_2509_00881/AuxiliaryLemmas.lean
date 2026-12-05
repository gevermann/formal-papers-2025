module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ingvar Ziemann, "An Elementary Proof of the
   Hanson-Wright Inequality", arXiv:2509.00881, https://arxiv.org/abs/2509.00881. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.GaussianQuadraticForm
public import PaperLib.Probability.Concentration.HansonWright.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm

/-!
# Symmetrization, Hollow Matrices, and Auxiliary MGF Bounds

Matrix symmetrization, diagonal-free (hollow) quadratic-form decompositions, and exponential
moment bounds for weighted Gaussian squares and centered sub-Gaussian squares, proved under standard
Lean axioms for Ingvar Ziemann's elementary proof of the Hanson–Wright inequality
(`arXiv:2509.00881v1`):

1. **Symmetrization, hollow decomposition, operator norm, and Frobenius norm**:
   `symPart`, `IsDiagFree`, `frobeniusNormSq`, upper-triangular off-diagonal quadratic-form
   identities, Euclidean operator-norm bounds `‖symPart M‖ ≤ ‖M‖`,
   `‖A - A.offDiagPart‖ ≤ ‖A‖`, and `‖A.offDiagPart‖ ≤ 2 * ‖A‖`, and Frobenius norm
   contraction and orthogonal splitting.
2. **Weighted Gaussian squared MGF bounds and variance-scaling counterexample**:
   unit-variance and general `N(0, σ²)` weighted chi-squared exponential moment bounds
   (`chi2_mgf_le_unit`, `chi2_mgf_le_unit_of_le_inv`, `chi2_mgf_le`), spectral Gaussian
   quadratic-form MGF bounds (`gaussian_quadForm_mgf_le`, `gaussian_offDiag_quadForm_mgf_le`),
   and a concrete counterexample (`not_chi2_mgf_le_unscaled`) to the unscaled `σ² ≠ 1` formula.
3. **Centered sub-Gaussian squared MGF bounds**:
   two-sided and nonnegative exponential moment bounds with constant `10`
   (`centered_sq_mgf_le_of_abs_le`, `centered_sq_mgf_le`, `centered_sq_mgf_le_of_le_inv`) and
   the independent diagonal-sum MGF bound (`diag_quadForm_mgf_le`).

## Main declarations

* `Papers.arxiv_2509_00881.frobeniusNormSq`,
  `Papers.arxiv_2509_00881.frobeniusNormSq_eq_frobenius_norm_sq`,
  `Papers.arxiv_2509_00881.symPart`, `Papers.arxiv_2509_00881.IsDiagFree`.
* `Papers.arxiv_2509_00881.quadForm_symPart`,
  `Papers.arxiv_2509_00881.quadForm_offDiagPart_eq_two_mul_sum_lt`,
  `Papers.arxiv_2509_00881.quadForm_eq_sum_diag_add_two_mul_sum_lt`.
* `Papers.arxiv_2509_00881.l2_opNorm_symPart_le`,
  `Papers.arxiv_2509_00881.l2_opNorm_sub_offDiagPart_le`,
  `Papers.arxiv_2509_00881.l2_opNorm_offDiagPart_le_two_mul`,
  `Papers.arxiv_2509_00881.frobeniusNormSq_symPart_le`,
  `Papers.arxiv_2509_00881.frobeniusNormSq_sub_offDiagPart_add_offDiagPart`.
* `Papers.arxiv_2509_00881.chi2_mgf_le_unit`,
  `Papers.arxiv_2509_00881.chi2_mgf_le_unit_of_le_inv`,
  `Papers.arxiv_2509_00881.chi2_mgf_le`,
  `Papers.arxiv_2509_00881.gaussian_quadForm_mgf_le`,
  `Papers.arxiv_2509_00881.gaussian_offDiag_quadForm_mgf_le`,
  `Papers.arxiv_2509_00881.not_chi2_mgf_le_unscaled`.
* `Papers.arxiv_2509_00881.centered_sq_mgf_le_of_abs_le`,
  `Papers.arxiv_2509_00881.centered_sq_mgf_le`,
  `Papers.arxiv_2509_00881.centered_sq_mgf_le_of_le_inv`,
  `Papers.arxiv_2509_00881.diag_quadForm_mgf_le`.

## Source correspondence

* `sections/paper.tex`:
  * Section 1, lines 20–28 (symmetrization `A = (M + Mᵀ) / 2`, hollow matrix `Å`, and
    equations (1.3)–(1.4)) ↔ `symPart`, `IsDiagFree`, `quadForm_symPart`,
    `quadForm_offDiagPart_eq_two_mul_sum_lt`, `quadForm_eq_sum_diag_add_two_mul_sum_lt`.
  * Section 2, lines 89–101 and Section 3, lines 143–151 (Lemma 1, equation (2.4), and
    equation (2.5)) ↔ `chi2_mgf_le_unit`, `chi2_mgf_le_unit_of_le_inv`, `chi2_mgf_le`,
    `gaussian_quadForm_mgf_le`, `gaussian_offDiag_quadForm_mgf_le`.
  * Section 2, lines 103–118, 133–135 and Section 3, lines 154–199 (Lemma 2, equation (2.6), and
    equation (2.7)) ↔ `centered_sq_mgf_le_of_abs_le`, `centered_sq_mgf_le`,
    `centered_sq_mgf_le_of_le_inv`, `diag_quadForm_mgf_le`,
    `l2_opNorm_offDiagPart_le_two_mul`, `frobeniusNormSq_sub_offDiagPart_add_offDiagPart`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_00881

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Symmetrization, hollow matrix, operator norm, and Frobenius norm identities -/

section MatrixIdentities

variable {m n ι Ω : Type*}

/-- Squared Frobenius norm `∑ i, ∑ j, M i j ^ 2` of a real rectangular matrix, avoiding norm
typeclass ambiguity when `Matrix.Norms.L2Operator` is active. -/
def frobeniusNormSq [Fintype m] [Fintype n] (M : Matrix m n ℝ) : ℝ :=
  ∑ i : m, ∑ j : n, M i j ^ 2

/-- Definitional unfolding of `frobeniusNormSq`. -/
lemma frobeniusNormSq_def [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    frobeniusNormSq M = ∑ i : m, ∑ j : n, M i j ^ 2 := by rfl

open scoped Matrix.Norms.Frobenius in
/-- Under `Matrix.Norms.Frobenius`, `frobeniusNormSq M` coincides with the squared Frobenius
norm `‖M‖ ^ 2`. -/
theorem frobeniusNormSq_eq_frobenius_norm_sq [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    frobeniusNormSq M = ‖M‖ ^ 2 := by
  rw [frobeniusNormSq_def, ← Matrix.trace_transpose_mul_self_eq_sum_sq,
    Matrix.trace_transpose_mul_self_eq_frobenius_norm_sq]

/-- The squared Frobenius norm of the zero matrix is zero. -/
@[simp, grind =] lemma frobeniusNormSq_zero [Fintype m] [Fintype n] :
    frobeniusNormSq (0 : Matrix m n ℝ) = 0 := by
  simp [frobeniusNormSq_def]

/-- The squared Frobenius norm of any real matrix is nonnegative. -/
lemma frobeniusNormSq_nonneg [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    0 ≤ frobeniusNormSq M :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Transposing a real matrix preserves `frobeniusNormSq`. -/
@[simp, grind =] lemma frobeniusNormSq_transpose [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    frobeniusNormSq Mᵀ = frobeniusNormSq M := by
  simp only [frobeniusNormSq_def, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- Symmetric part `(1 / 2) • (M + Mᵀ)` of a square real matrix. -/
def symPart (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (M + Mᵀ)

/-- Definitional unfolding of `symPart`. -/
lemma symPart_def (M : Matrix ι ι ℝ) :
    symPart M = (1 / 2 : ℝ) • (M + Mᵀ) := by rfl

/-- Entrywise formula for `symPart M`. -/
@[simp, grind =] lemma symPart_apply (M : Matrix ι ι ℝ) (i j : ι) :
    symPart M i j = (M i j + M j i) / 2 := by
  simp [symPart_def, div_eq_inv_mul]

/-- The symmetric part of a square real matrix equals its own transpose. -/
@[simp] lemma symPart_transpose (M : Matrix ι ι ℝ) : (symPart M)ᵀ = symPart M := by
  ext i j; simp [add_comm]

/-- The symmetric part of a square real matrix is symmetric (`Matrix.IsSymm`). -/
lemma isSymm_symPart (M : Matrix ι ι ℝ) : (symPart M).IsSymm :=
  symPart_transpose M

/-- The symmetric part of a square real matrix is Hermitian (`Matrix.IsHermitian`). -/
lemma isHermitian_symPart (M : Matrix ι ι ℝ) : (symPart M).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact symPart_transpose M

/-- Symmetrization preserves all diagonal entries. -/
lemma symPart_diag (M : Matrix ι ι ℝ) (i : ι) : symPart M i i = M i i := by
  simp [symPart_apply]

/-- Predicate asserting that all diagonal entries of a square real matrix vanish. -/
def IsDiagFree (M : Matrix ι ι ℝ) : Prop :=
  ∀ i : ι, M i i = 0

/-- Definitional unfolding of `IsDiagFree`. -/
lemma isDiagFree_def (M : Matrix ι ι ℝ) :
    IsDiagFree M = ∀ i : ι, M i i = 0 := by rfl

/-- Characterization of `IsDiagFree` by vanishing diagonal entries. -/
@[simp, grind =] lemma isDiagFree_iff {M : Matrix ι ι ℝ} :
    IsDiagFree M ↔ ∀ i : ι, M i i = 0 := by rfl

/-- The zero matrix is diagonal-free. -/
lemma isDiagFree_zero : IsDiagFree (0 : Matrix ι ι ℝ) :=
  fun _ ↦ rfl

/-- Symmetrizing a matrix preserves the diagonal-free property. -/
lemma isDiagFree_symPart_iff {M : Matrix ι ι ℝ} :
    IsDiagFree (symPart M) ↔ IsDiagFree M := by
  simp [IsDiagFree]

/-- The off-diagonal (hollow) part of any square real matrix is diagonal-free. -/
lemma isDiagFree_offDiagPart [DecidableEq ι] (A : Matrix ι ι ℝ) :
    IsDiagFree A.offDiagPart :=
  fun i ↦ Matrix.offDiagPart_apply_diag A i

/-- If `M` is diagonal-free, its symmetric part already coincides with its off-diagonal part. -/
lemma symPart_eq_offDiagPart_of_isDiagFree [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : IsDiagFree M) : (symPart M).offDiagPart = symPart M := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [hM i]
  · simp [hij]

private lemma isSymm_offDiagPart [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    A.offDiagPart.IsSymm := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp [Matrix.offDiagPart_apply_of_ne A hji, Matrix.offDiagPart_apply_of_ne A hij, hA.apply i j]

/-- Replacing a matrix `M` by `symPart M` leaves the quadratic form `quadForm M X` unchanged. -/
theorem quadForm_symPart [Fintype ι] (M : Matrix ι ι ℝ) (X : ι → Ω → ℝ) (ω : Ω) :
    quadForm (symPart M) X ω = quadForm M X ω := by
  have hswap : (∑ i : ι, ∑ j : ι, M j i * X i ω * X j ω) =
      ∑ i : ι, ∑ j : ι, M i j * X i ω * X j ω := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  calc quadForm (symPart M) X ω
      = ∑ i : ι, ∑ j : ι, (M i j * X i ω * X j ω + M j i * X i ω * X j ω) / 2 := by
        simp only [quadForm_def, symPart_apply]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ((∑ i : ι, ∑ j : ι, M i j * X i ω * X j ω) +
          ∑ i : ι, ∑ j : ι, M j i * X i ω * X j ω) / 2 := by
        simp only [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
    _ = quadForm M X ω := by rw [hswap, quadForm_def]; ring

/-- For a symmetric matrix `A` on `Fin n`, the hollow quadratic form `quadForm A.offDiagPart X ω`
equals twice the strict upper-triangular sum `2 * ∑ j, X j ω * ∑ i < j, A i j * X i ω`. -/
theorem quadForm_offDiagPart_eq_two_mul_sum_lt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (X : Fin n → Ω → ℝ) (ω : Ω) :
    quadForm A.offDiagPart X ω =
      2 * ∑ j : Fin n, X j ω * ∑ i ∈ Finset.univ.filter (· < j), A i j * X i ω := by
  have hlt : (∑ i : Fin n, ∑ j : Fin n, if i < j then A i j * X i ω * X j ω else 0) =
      ∑ j : Fin n, X j ω * ∑ i ∈ Finset.univ.filter (· < j), A i j * X i ω := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  have hgt : (∑ i : Fin n, ∑ j : Fin n, if j < i then A i j * X i ω * X j ω else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then A i j * X i ω * X j ω else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hij
    · rw [hA.apply j i]; ring
    · rfl
  have hsplit : quadForm A.offDiagPart X ω =
      (∑ i : Fin n, ∑ j : Fin n, if i < j then A i j * X i ω * X j ω else 0) +
        ∑ i : Fin n, ∑ j : Fin n, if j < i then A i j * X i ω * X j ω else 0 := by
    rw [quadForm_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, hij.ne, asymm hij]
    · simp
    · simp [hji, hji.ne', asymm hji]
  rw [hsplit, hgt, hlt]; ring

/-- Decomposition of any quadratic form `quadForm M X ω` on `Fin n` into the symmetrized diagonal
sum plus twice the strict upper-triangular sum. -/
theorem quadForm_eq_sum_diag_add_two_mul_sum_lt {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (X : Fin n → Ω → ℝ) (ω : Ω) :
    quadForm M X ω = (∑ i : Fin n, symPart M i i * X i ω ^ 2) +
      2 * ∑ j : Fin n, X j ω * ∑ i ∈ Finset.univ.filter (· < j), symPart M i j * X i ω := by
  rw [← quadForm_symPart M X ω, quadForm_eq_diag_add_offDiag (symPart M) X ω,
    quadForm_offDiagPart_eq_two_mul_sum_lt (isSymm_symPart M) X ω]

/-- Symmetrizing a square real matrix does not increase its Euclidean operator norm. -/
theorem l2_opNorm_symPart_le [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    ‖symPart M‖ ≤ ‖M‖ := by
  have hT : ‖Mᵀ‖ = ‖M‖ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
  calc ‖symPart M‖ = ‖(1 / 2 : ℝ) • (M + Mᵀ)‖ := rfl
    _ = (1 / 2 : ℝ) * ‖M + Mᵀ‖ := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    _ ≤ (1 / 2 : ℝ) * (‖M‖ + ‖Mᵀ‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le M Mᵀ) (by positivity)
    _ = ‖M‖ := by rw [hT]; ring

/-- Subtracting the off-diagonal part leaves the diagonal matrix of `A`, whose Euclidean operator
norm is at most `‖A‖`. -/
theorem l2_opNorm_sub_offDiagPart_le [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    ‖A - A.offDiagPart‖ ≤ ‖A‖ := by
  have hdiag : A - A.offDiagPart = Matrix.diagonal A.diag := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg A)).mpr fun i ↦ ?_
  simpa [Real.norm_eq_abs, Matrix.diag_apply] using Matrix.abs_diag_le_l2_opNorm A i

/-- The Euclidean operator norm of the hollow matrix `A.offDiagPart` is at most `2 * ‖A‖`. -/
theorem l2_opNorm_offDiagPart_le_two_mul [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    ‖A.offDiagPart‖ ≤ 2 * ‖A‖ := by
  calc ‖A.offDiagPart‖ = ‖A - (A - A.offDiagPart)‖ := by abel_nf
    _ ≤ ‖A‖ + ‖A - A.offDiagPart‖ := norm_sub_le A (A - A.offDiagPart)
    _ ≤ ‖A‖ + ‖A‖ := add_le_add_right (l2_opNorm_sub_offDiagPart_le A) ‖A‖
    _ = 2 * ‖A‖ := by ring

/-- Symmetrizing a square real matrix does not increase its squared Frobenius norm. -/
theorem frobeniusNormSq_symPart_le [Fintype ι] (M : Matrix ι ι ℝ) :
    frobeniusNormSq (symPart M) ≤ frobeniusNormSq M := by
  have hpoint (i j : ι) : ((M i j + M j i) / 2) ^ 2 ≤ (M i j ^ 2 + M j i ^ 2) / 2 := by
    nlinarith [sq_nonneg (M i j - M j i)]
  calc frobeniusNormSq (symPart M)
      = ∑ i : ι, ∑ j : ι, ((M i j + M j i) / 2) ^ 2 := by simp [frobeniusNormSq_def]
    _ ≤ ∑ i : ι, ∑ j : ι, (M i j ^ 2 + M j i ^ 2) / 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpoint i j
    _ = (frobeniusNormSq M + frobeniusNormSq Mᵀ) / 2 := by
        simp only [frobeniusNormSq_def, Matrix.transpose_apply, add_div, Finset.sum_add_distrib,
          ← Finset.sum_div]
    _ = frobeniusNormSq M := by rw [frobeniusNormSq_transpose]; ring

/-- Orthogonal decomposition of `frobeniusNormSq A` into its diagonal part `A - A.offDiagPart` and
its hollow part `A.offDiagPart`. -/
theorem frobeniusNormSq_sub_offDiagPart_add_offDiagPart [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    frobeniusNormSq (A - A.offDiagPart) + frobeniusNormSq A.offDiagPart = frobeniusNormSq A := by
  have hdiag : frobeniusNormSq (A - A.offDiagPart) = ∑ i : ι, A i i ^ 2 := by
    rw [frobeniusNormSq_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hij ↦ by simp [hij.symm]) (by simp)]
    simp
  rw [hdiag, frobeniusNormSq_def, frobeniusNormSq_def]
  exact Matrix.sum_diag_sq_add_sum_offDiagPart_sq A

end MatrixIdentities

/-! ### 2. Weighted Gaussian squared MGF bounds and variance-scaling counterexample -/

section ChiSquaredMGF

private lemma log_three_le_ten_ninths : Real.log 3 ≤ 10 / 9 := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  have h := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 10 / 9) 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

private lemma neg_half_log_one_sub_two_le {x : ℝ} (hx : |x| ≤ 1 / 3) :
    -(1 / 2 : ℝ) * Real.log (1 - 2 * x) ≤ x + 2 * x ^ 2 := by
  obtain ⟨hx_lo, hx_hi⟩ := abs_le.mp hx
  let g : ℝ → ℝ := fun t ↦ t + 2 * t ^ 2 + (1 / 2 : ℝ) * Real.log (1 - 2 * t)
  suffices 0 ≤ g x by dsimp [g] at this; linarith
  have hderiv {t : ℝ} (ht : t < 1 / 2) :
      HasDerivAt g (t * (2 - 8 * t) / (1 - 2 * t)) t := by
    have h1 : 0 < 1 - 2 * t := by linarith
    have hd1 : HasDerivAt (fun u : ℝ ↦ u + 2 * u ^ 2) (1 + 2 * (2 * t ^ (2 - 1) * 1)) t :=
      (hasDerivAt_id t).add (((hasDerivAt_id t).pow 2).const_mul 2)
    have hlin : HasDerivAt (fun u : ℝ ↦ 1 - 2 * u) (0 - 2 * 1) t :=
      (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul 2)
    have hd2 : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * Real.log (1 - 2 * u))
        ((1 / 2 : ℝ) * ((0 - 2 * 1) / (1 - 2 * t))) t :=
      (hlin.log h1.ne').const_mul (1 / 2 : ℝ)
    refine (hd1.add hd2).congr_deriv ?_
    have h1ne : 1 - 2 * t ≠ 0 := h1.ne'
    field_simp [h1ne]
    ring
  have hg0 : g 0 = 0 := by simp [g]
  rcases le_or_gt x 0 with hx0 | hx0
  · have hanti : AntitoneOn g (Icc (-1 / 3) 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun t ht ↦ (hderiv (by linarith [ht.2])).continuousAt.continuousWithinAt)
        (fun t ht ↦
          (hderiv (by linarith [(interior_subset ht).2])).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      have ht' := interior_subset ht
      rw [(hderiv (by linarith [ht'.2])).deriv]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg ht'.2 (by linarith [ht'.2])) (by linarith [ht'.2])
    simpa [hg0] using hanti ⟨by linarith, hx0⟩ ⟨by norm_num, le_rfl⟩ hx0
  · rcases le_or_gt x (1 / 4) with hx4 | hx4
    · have hmono : MonotoneOn g (Icc 0 (1 / 4)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun t ht ↦ (hderiv (by linarith [ht.2])).continuousAt.continuousWithinAt)
          (fun t ht ↦
            (hderiv (by linarith [(interior_subset ht).2])).differentiableAt.differentiableWithinAt)
          fun t ht ↦ ?_
        have ht' := interior_subset ht
        rw [(hderiv (by linarith [ht'.2])).deriv]
        exact div_nonneg (mul_nonneg ht'.1 (by linarith [ht'.2])) (by linarith [ht'.2])
      simpa [hg0] using hmono ⟨le_rfl, by norm_num⟩ ⟨hx0.le, hx4⟩ hx0.le
    · have hanti : AntitoneOn g (Icc (1 / 4) (1 / 3)) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          (fun t ht ↦ (hderiv (by linarith [ht.2])).continuousAt.continuousWithinAt)
          (fun t ht ↦
            (hderiv (by linarith [(interior_subset ht).2])).differentiableAt.differentiableWithinAt)
          fun t ht ↦ ?_
        have ht' := interior_subset ht
        rw [(hderiv (by linarith [ht'.2])).deriv]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by linarith [ht'.1]) (by linarith [ht'.1]))
          (by linarith [ht'.2])
      have hg3 : 0 ≤ g (1 / 3) := by
        dsimp [g]
        rw [show (1 : ℝ) - 2 * (1 / 3) = 3⁻¹ by norm_num, Real.log_inv]
        linarith [log_three_le_ten_ninths]
      exact hg3.trans (hanti ⟨hx4.le, hx_hi⟩ ⟨by norm_num, le_rfl⟩ hx_hi)

private lemma hasLaw_pi_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {Z : ι → Ω → ℝ} {ν : ι → Measure ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (ν i) P) :
    HasLaw (fun ω i ↦ Z i ω) (Measure.pi ν) P where
  aemeasurable := AEMeasurable.of_eval fun i ↦ (hZ i).aemeasurable
  map_eq := by
    rw [hindep.map_fun_eq_pi_map fun i ↦ (hZ i).aemeasurable]
    exact congrArg Measure.pi (funext fun i ↦ (hZ i).map_eq)

private lemma ae_eq_zero_of_hasLaw_gaussianReal_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (gaussianReal 0 ⟨(0 : ℝ) ^ 2, sq_nonneg 0⟩) P) : X =ᵐ[P] 0 := by
  have hv : (⟨(0 : ℝ) ^ 2, sq_nonneg 0⟩ : ℝ≥0) = (0 : ℝ≥0) := by
    apply NNReal.eq; change (0 : ℝ) ^ 2 = 0; norm_num
  have hX0 : HasLaw X (gaussianReal 0 0) P := hv ▸ hX
  have hsub : HasSubgaussianMGF X 0 P := by
    refine (HasSubgaussianMGF.id_map_iff hX0.aemeasurable).mp ?_
    rw [hX0.map_eq, gaussianReal_zero_var]
    exact ⟨fun t ↦ integrable_dirac (by simp), fun t ↦ by simp [mgf]⟩
  exact hsub.ae_eq_zero_of_hasSubgaussianMGF_zero

private lemma hasLaw_inv_mul_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {σ : ℝ} (hσ : σ ≠ 0)
    (hX : HasLaw X (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    HasLaw (fun ω ↦ σ⁻¹ * X ω) (gaussianReal 0 1) P := by
  have hc := (HasLaw.mk (measurable_const_mul σ⁻¹).aemeasurable
    (gaussianReal_map_const_mul (μ := 0) (v := ⟨σ ^ 2, sq_nonneg σ⟩) σ⁻¹)).comp hX
  have hlaw : gaussianReal (σ⁻¹ * 0)
      (NNReal.mk (σ⁻¹ ^ 2) (sq_nonneg σ⁻¹) * ⟨σ ^ 2, sq_nonneg σ⟩) = gaussianReal 0 1 := by
    congr 1
    · ring
    · apply NNReal.eq; change σ⁻¹ ^ 2 * σ ^ 2 = 1; field_simp [hσ]
  exact hlaw ▸ hc

/-- **Weighted standard Gaussian squared MGF bound**: for mutually independent `Z i ~ N(0, 1)`,
weights `μ : ι → ℝ`, and `0 ≤ lam` with `3 * |μ i| * lam ≤ 1` for every `i`, the exponential
`exp (lam * ∑ i, μ i * Z i ^ 2)` is `P`-integrable and its expectation is at most
`exp (∑ i, (lam * μ i + 2 * lam ^ 2 * μ i ^ 2))`. -/
theorem chi2_mgf_le_unit {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {Z : ι → Ω → ℝ} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) (μ : ι → ℝ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam : ∀ i, 3 * |μ i| * lam ≤ 1) :
    Integrable (fun ω ↦ Real.exp (lam * ∑ i, μ i * Z i ω ^ 2)) P ∧
      ∫ ω, Real.exp (lam * ∑ i, μ i * Z i ω ^ 2) ∂P ≤
        Real.exp (∑ i, (lam * μ i + 2 * lam ^ 2 * μ i ^ 2)) := by
  have hpi := hasLaw_pi_of_iIndepFun hindep hZ
  have hlt (i : ι) : 2 * lam * μ i < 1 := by
    have h1 := hlam i
    have h2 : μ i ≤ |μ i| := le_abs_self (μ i)
    nlinarith
  have hint_pi : Integrable (fun c : ι → ℝ ↦ Real.exp (lam * ∑ i, μ i * c i ^ 2))
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
    (TauCeti.Probability.mem_integrableExpSet_sum_mul_sq_pi_gaussianReal_iff μ lam).mpr hlt
  have hint : Integrable (fun ω ↦ Real.exp (lam * ∑ i, μ i * Z i ω ^ 2)) P := by
    have hm : AEStronglyMeasurable (fun c : ι → ℝ ↦ Real.exp (lam * ∑ i, μ i * c i ^ 2))
        (P.map fun ω i ↦ Z i ω) := by
      rw [hpi.map_eq]; exact hint_pi.aestronglyMeasurable
    exact (integrable_map_measure hm hpi.aemeasurable).mp (hpi.map_eq ▸ hint_pi)
  refine ⟨hint, ?_⟩
  have hmgf : ∫ ω, Real.exp (lam * ∑ i, μ i * Z i ω ^ 2) ∂P =
      ∏ i : ι, (1 - 2 * lam * μ i) ^ (-1 / 2 : ℝ) := by
    calc ∫ ω, Real.exp (lam * ∑ i, μ i * Z i ω ^ 2) ∂P
        = mgf (fun c : ι → ℝ ↦ ∑ i, μ i * c i ^ 2) (P.map fun ω i ↦ Z i ω) lam := by
          rw [mgf, integral_map hpi.aemeasurable (by
            rw [hpi.map_eq]; exact hint_pi.aestronglyMeasurable)]
      _ = ∏ i : ι, (1 - 2 * lam * μ i) ^ (-1 / 2 : ℝ) := by
          rw [hpi.map_eq, TauCeti.Probability.mgf_sum_mul_sq_pi_gaussianReal hlt]
  rw [hmgf]
  have hfactor (i : ι) : (1 - 2 * lam * μ i) ^ (-1 / 2 : ℝ) ≤
      Real.exp (lam * μ i + 2 * lam ^ 2 * μ i ^ 2) := by
    rw [Real.rpow_def_of_pos (sub_pos.mpr (hlt i)), Real.exp_le_exp]
    have habs : |lam * μ i| ≤ 1 / 3 := by
      rw [abs_mul, abs_of_nonneg hlam0]; linarith [hlam i]
    have hlog := neg_half_log_one_sub_two_le habs
    have h1 : Real.log (1 - 2 * lam * μ i) * (-1 / 2 : ℝ) =
        -(1 / 2 : ℝ) * Real.log (1 - 2 * (lam * μ i)) := by
      rw [show 1 - 2 * lam * μ i = 1 - 2 * (lam * μ i) by ring]; ring
    linarith
  calc ∏ i : ι, (1 - 2 * lam * μ i) ^ (-1 / 2 : ℝ)
      ≤ ∏ i : ι, Real.exp (lam * μ i + 2 * lam ^ 2 * μ i ^ 2) := by
        gcongr with i
        · exact fun j _ ↦ Real.rpow_nonneg (sub_pos.mpr (hlt j)).le _
        · exact hfactor i
    _ = Real.exp (∑ i : ι, (lam * μ i + 2 * lam ^ 2 * μ i ^ 2)) := (Real.exp_sum _ _).symm

/-- Reciprocal-interval form of `chi2_mgf_le_unit` for `0 < ‖μ‖` and
`lam ∈ [0, 1 / (3 * ‖μ‖)]`. -/
theorem chi2_mgf_le_unit_of_le_inv {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {Z : ι → Ω → ℝ} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) {μ : ι → ℝ} (hμ : 0 < ‖μ‖) {lam : ℝ}
    (hlam : lam ∈ Icc 0 (1 / (3 * ‖μ‖))) :
    Integrable (fun ω ↦ Real.exp (lam * ∑ i, μ i * Z i ω ^ 2)) P ∧
      ∫ ω, Real.exp (lam * ∑ i, μ i * Z i ω ^ 2) ∂P ≤
        Real.exp (∑ i, (lam * μ i + 2 * lam ^ 2 * μ i ^ 2)) := by
  refine chi2_mgf_le_unit hindep hZ μ hlam.1 fun i ↦ ?_
  have hi : |μ i| ≤ ‖μ‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm μ i
  have h1 : 3 * ‖μ‖ * lam ≤ 1 := (le_div_iff₀' (by positivity)).mp hlam.2
  nlinarith [hlam.1]

/-- **Variance-scaled Gaussian squared MGF bound**: for mutually independent
`Z i ~ N(0, σ²)`, weights `μ : ι → ℝ`, and `0 ≤ lam` with `3 * |μ i| * σ ^ 2 * lam ≤ 1` for
every `i`, `exp (lam * ∑ i, μ i * Z i ^ 2)` is `P`-integrable and its expectation is at most
`exp (∑ i, (lam * σ ^ 2 * μ i + 2 * lam ^ 2 * σ ^ 4 * μ i ^ 2))`. -/
theorem chi2_mgf_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {Z : ι → Ω → ℝ} {σ : ℝ} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) (μ : ι → ℝ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam : ∀ i, 3 * |μ i| * σ ^ 2 * lam ≤ 1) :
    Integrable (fun ω ↦ Real.exp (lam * ∑ i, μ i * Z i ω ^ 2)) P ∧
      ∫ ω, Real.exp (lam * ∑ i, μ i * Z i ω ^ 2) ∂P ≤
        Real.exp (∑ i, (lam * σ ^ 2 * μ i + 2 * lam ^ 2 * σ ^ 4 * μ i ^ 2)) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rcases eq_or_ne σ 0 with rfl | hσ
  · have hae (i : ι) : Z i =ᵐ[P] 0 := ae_eq_zero_of_hasLaw_gaussianReal_zero (hZ i)
    have hexp_ae : (fun ω ↦ Real.exp (lam * ∑ i, μ i * Z i ω ^ 2)) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
      filter_upwards [ae_all_iff.mpr hae] with ω hω
      simp [show ∀ i, Z i ω = 0 from hω]
    refine ⟨(integrable_const (1 : ℝ)).congr hexp_ae.symm, ?_⟩
    rw [integral_congr_ae hexp_ae, integral_const, probReal_univ]
    simp
  · let W : ι → Ω → ℝ := fun i ω ↦ σ⁻¹ * Z i ω
    have hindepW : iIndepFun W P :=
      hindep.comp (fun _ x ↦ σ⁻¹ * x) fun _ ↦ by fun_prop
    have hW (i : ι) : HasLaw (W i) (gaussianReal 0 1) P :=
      hasLaw_inv_mul_gaussianReal hσ (hZ i)
    have hunit := chi2_mgf_le_unit hindepW hW (fun i ↦ σ ^ 2 * μ i) hlam0 fun i ↦ by
      rw [abs_mul, abs_of_nonneg (sq_nonneg σ)]
      linarith [hlam i]
    have hfun : (fun ω ↦ Real.exp (lam * ∑ i, μ i * Z i ω ^ 2)) =
        fun ω ↦ Real.exp (lam * ∑ i, (σ ^ 2 * μ i) * W i ω ^ 2) := by
      funext ω; congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [W]; field_simp [hσ]
    rw [hfun]
    refine ⟨hunit.1, hunit.2.trans_eq ?_⟩
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Symmetric Gaussian quadratic-form MGF bound**: for mutually independent `G i ~ N(0, σ²)`,
symmetric `B : Matrix ι ι ℝ`, and `0 ≤ lam` with `3 * σ ^ 2 * ‖B‖ * lam ≤ 1`,
`exp (lam * quadForm B G)` is `P`-integrable and its expectation is at most
`exp (lam * σ ^ 2 * B.trace + 2 * lam ^ 2 * σ ^ 4 * frobeniusNormSq B)`. -/
theorem gaussian_quadForm_mgf_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {G : ι → Ω → ℝ} {σ : ℝ} (hindep : iIndepFun G P)
    (hG : ∀ i, HasLaw (G i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) {B : Matrix ι ι ℝ}
    (hB : B.IsSymm) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam : 3 * σ ^ 2 * ‖B‖ * lam ≤ 1) :
    Integrable (fun ω ↦ Real.exp (lam * quadForm B G ω)) P ∧
      ∫ ω, Real.exp (lam * quadForm B G ω) ∂P ≤
        Real.exp (lam * σ ^ 2 * B.trace + 2 * lam ^ 2 * σ ^ 4 * frobeniusNormSq B) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hBherm : B.IsHermitian := by
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  rcases eq_or_ne σ 0 with rfl | hσ
  · have hae (i : ι) : G i =ᵐ[P] 0 := ae_eq_zero_of_hasLaw_gaussianReal_zero (hG i)
    have hexp_ae : (fun ω ↦ Real.exp (lam * quadForm B G ω)) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
      filter_upwards [ae_all_iff.mpr hae] with ω hω
      simp [quadForm_def, show ∀ i, G i ω = 0 from hω]
    refine ⟨(integrable_const (1 : ℝ)).congr hexp_ae.symm, ?_⟩
    rw [integral_congr_ae hexp_ae, integral_const, probReal_univ]
    simp
  · let W : ι → Ω → ℝ := fun i ω ↦ σ⁻¹ * G i ω
    have hindepW : iIndepFun W P :=
      hindep.comp (fun _ x ↦ σ⁻¹ * x) fun _ ↦ by fun_prop
    have hW (i : ι) : HasLaw (W i) (gaussianReal 0 1) P :=
      hasLaw_inv_mul_gaussianReal hσ (hG i)
    have hpiW := hasLaw_pi_of_iIndepFun hindepW hW
    let gVec : Ω → EuclideanSpace ℝ ι := fun ω ↦ WithLp.toLp 2 (fun i ↦ W i ω)
    have hgLaw : HasLaw gVec (stdGaussian (EuclideanSpace ℝ ι)) P := by
      have htoLp : HasLaw (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι)
          (stdGaussian (EuclideanSpace ℝ ι)) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
        ⟨(WithLp.measurable_toLp 2 _).aemeasurable, map_pi_eq_stdGaussian⟩
      exact htoLp.comp hpiW
    have hqEq (ω : Ω) : lam * quadForm B G ω =
        (lam * σ ^ 2) * ⟪gVec ω, B.toEuclideanLin (gVec ω)⟫ := by
      have hinner : ⟪gVec ω, B.toEuclideanLin (gVec ω)⟫ = quadForm B W ω := by
        change ⟪gVec ω, Matrix.toEuclideanCLM (𝕜 := ℝ) B (gVec ω)⟫ = quadForm B W ω
        rw [Matrix.inner_toEuclideanCLM]
        simp only [gVec, Matrix.mulVec, dotProduct, quadForm_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hinner, quadForm_def, quadForm_def, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [W]; field_simp [hσ]
    have hls : 0 ≤ lam * σ ^ 2 := mul_nonneg hlam0 (sq_nonneg σ)
    have heig_le (i : ι) : 3 * |hBherm.eigenvalues i| * (lam * σ ^ 2) ≤ 1 := by
      calc 3 * |hBherm.eigenvalues i| * (lam * σ ^ 2)
          ≤ 3 * ‖B‖ * (lam * σ ^ 2) := by
            gcongr; exact hBherm.abs_eigenvalues_le_l2_opNorm i
        _ = 3 * σ ^ 2 * ‖B‖ * lam := by ring
        _ ≤ 1 := hlam
    have ht_eig (i : ι) : 2 * (lam * σ ^ 2) * hBherm.eigenvalues i < 1 := by
      have h1 := heig_le i
      have h2 : (lam * σ ^ 2) * hBherm.eigenvalues i ≤
          (lam * σ ^ 2) * |hBherm.eigenvalues i| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hls
      have h3 : 0 ≤ (lam * σ ^ 2) * |hBherm.eigenvalues i| :=
        mul_nonneg hls (abs_nonneg _)
      linarith
    have hint_std : Integrable
        (fun x : EuclideanSpace ℝ ι ↦ Real.exp ((lam * σ ^ 2) * ⟪x, B.toEuclideanLin x⟫))
        (stdGaussian (EuclideanSpace ℝ ι)) :=
      (TauCeti.Probability.mem_integrableExpSet_inner_toEuclideanLin_stdGaussian_iff hBherm
        (lam * σ ^ 2)).mpr ht_eig
    have hint : Integrable (fun ω ↦ Real.exp (lam * quadForm B G ω)) P := by
      simp_rw [hqEq]
      have hm : AEStronglyMeasurable
          (fun x : EuclideanSpace ℝ ι ↦ Real.exp ((lam * σ ^ 2) * ⟪x, B.toEuclideanLin x⟫))
          (P.map gVec) := by
        rw [hgLaw.map_eq]; exact hint_std.aestronglyMeasurable
      exact (integrable_map_measure hm hgLaw.aemeasurable).mp (hgLaw.map_eq ▸ hint_std)
    refine ⟨hint, ?_⟩
    have hmgf : ∫ ω, Real.exp (lam * quadForm B G ω) ∂P =
        ∏ i : ι, (1 - 2 * (lam * σ ^ 2) * hBherm.eigenvalues i) ^ (-1 / 2 : ℝ) := by
      simp_rw [hqEq]
      calc ∫ ω, Real.exp ((lam * σ ^ 2) * ⟪gVec ω, B.toEuclideanLin (gVec ω)⟫) ∂P
          = mgf (fun x : EuclideanSpace ℝ ι ↦ ⟪x, B.toEuclideanLin x⟫)
              (P.map gVec) (lam * σ ^ 2) := by
            rw [mgf, integral_map hgLaw.aemeasurable (by
              rw [hgLaw.map_eq]; exact hint_std.aestronglyMeasurable)]
        _ = ∏ i : ι, (1 - 2 * (lam * σ ^ 2) * hBherm.eigenvalues i) ^ (-1 / 2 : ℝ) := by
            rw [hgLaw.map_eq,
              TauCeti.Probability.mgf_inner_toEuclideanLin_stdGaussian hBherm ht_eig]
    rw [hmgf]
    have hfactor (i : ι) : (1 - 2 * (lam * σ ^ 2) * hBherm.eigenvalues i) ^ (-1 / 2 : ℝ) ≤
        Real.exp ((lam * σ ^ 2) * hBherm.eigenvalues i +
          2 * (lam * σ ^ 2) ^ 2 * hBherm.eigenvalues i ^ 2) := by
      rw [Real.rpow_def_of_pos (sub_pos.mpr (ht_eig i)), Real.exp_le_exp]
      have habs : |(lam * σ ^ 2) * hBherm.eigenvalues i| ≤ 1 / 3 := by
        rw [abs_mul, abs_of_nonneg hls]; linarith [heig_le i]
      have hlog := neg_half_log_one_sub_two_le habs
      have h1 : Real.log (1 - 2 * (lam * σ ^ 2) * hBherm.eigenvalues i) * (-1 / 2 : ℝ) =
          -(1 / 2 : ℝ) * Real.log (1 - 2 * ((lam * σ ^ 2) * hBherm.eigenvalues i)) := by
        rw [show 1 - 2 * (lam * σ ^ 2) * hBherm.eigenvalues i =
            1 - 2 * ((lam * σ ^ 2) * hBherm.eigenvalues i) by ring]; ring
      linarith
    calc ∏ i : ι, (1 - 2 * (lam * σ ^ 2) * hBherm.eigenvalues i) ^ (-1 / 2 : ℝ)
        ≤ ∏ i : ι, Real.exp ((lam * σ ^ 2) * hBherm.eigenvalues i +
            2 * (lam * σ ^ 2) ^ 2 * hBherm.eigenvalues i ^ 2) := by
          gcongr with i
          · exact fun j _ ↦ Real.rpow_nonneg (sub_pos.mpr (ht_eig j)).le _
          · exact hfactor i
      _ = Real.exp (lam * σ ^ 2 * B.trace + 2 * lam ^ 2 * σ ^ 4 * frobeniusNormSq B) := by
          rw [← Real.exp_sum]
          congr 1
          have htr := hBherm.trace_eq_sum_eigenvalues
          simp only [RCLike.ofReal_real_eq_id, id_eq] at htr
          have hfrob : frobeniusNormSq B = ∑ i : ι, hBherm.eigenvalues i ^ 2 := by
            rw [frobeniusNormSq_def, ← hBherm.trace_mul_self_eq_sum_sq,
              hBherm.trace_mul_self_eq_sum_eigenvalues_sq]
          rw [htr, hfrob, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          ring

/-- **Hollow symmetric Gaussian quadratic-form MGF bound**: for mutually independent
`G i ~ N(0, σ²)`, symmetric `A : Matrix ι ι ℝ`, and `0 ≤ lam` with
`3 * σ ^ 2 * ‖A.offDiagPart‖ * lam ≤ 1`, `exp (lam * quadForm A.offDiagPart G)` is `P`-integrable
and its expectation is at most `exp (2 * lam ^ 2 * σ ^ 4 * frobeniusNormSq A.offDiagPart)`. -/
theorem gaussian_offDiag_quadForm_mgf_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {P : Measure Ω} {G : ι → Ω → ℝ} {σ : ℝ} (hindep : iIndepFun G P)
    (hG : ∀ i, HasLaw (G i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam : 3 * σ ^ 2 * ‖A.offDiagPart‖ * lam ≤ 1) :
    Integrable (fun ω ↦ Real.exp (lam * quadForm A.offDiagPart G ω)) P ∧
      ∫ ω, Real.exp (lam * quadForm A.offDiagPart G ω) ∂P ≤
        Real.exp (2 * lam ^ 2 * σ ^ 4 * frobeniusNormSq A.offDiagPart) := by
  have h := gaussian_quadForm_mgf_le hindep hG (isSymm_offDiagPart hA) hlam0 hlam
  simpa [Matrix.trace_offDiagPart] using h

/-- **Counterexample to the unscaled `N(0, σ²)` chi-squared MGF bound**: on `Fin 1 → ℝ` under
`N(0, 4)` (`σ = 2`) with `μ = 1` and `lam = 1 / 9`, every hypothesis of the unscaled statement is
satisfied (`0 < σ`, `iIndepFun Z P`, `Z i ~ N(0, σ²)`, `0 ≤ lam`, `3 * |μ i| * lam ≤ 1`, and
`exp (lam * ∑ i, μ i * Z i ^ 2)` is `P`-integrable), yet
`exp (∑ i, (lam * μ i + 2 * lam ^ 2 * μ i ^ 2)) < ∫ ω, exp (lam * ∑ i, μ i * Z i ω ^ 2) ∂P`. -/
theorem not_chi2_mgf_le_unscaled :
    ∃ (P : Measure (Fin 1 → ℝ)) (_ : IsProbabilityMeasure P) (Z : Fin 1 → (Fin 1 → ℝ) → ℝ)
      (σ : ℝ) (μ : Fin 1 → ℝ) (lam : ℝ),
      0 < σ ∧ iIndepFun Z P ∧
        (∀ i, HasLaw (Z i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) ∧
        0 ≤ lam ∧ (∀ i, 3 * |μ i| * lam ≤ 1) ∧
        Integrable (fun ω ↦ Real.exp (lam * ∑ i, μ i * Z i ω ^ 2)) P ∧
        Real.exp (∑ i, (lam * μ i + 2 * lam ^ 2 * μ i ^ 2)) <
          ∫ ω, Real.exp (lam * ∑ i, μ i * Z i ω ^ 2) ∂P := by
  let v : ℝ≥0 := ⟨(2 : ℝ) ^ 2, sq_nonneg 2⟩
  let P : Measure (Fin 1 → ℝ) := Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 v
  let Z : Fin 1 → (Fin 1 → ℝ) → ℝ := fun i ω ↦ ω i
  let μ : Fin 1 → ℝ := fun _ ↦ 1
  let lam : ℝ := 1 / 9
  have hindep : iIndepFun Z P :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hZ (i : Fin 1) : HasLaw (Z i) (gaussianReal 0 v) P :=
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  have hv_eq : gaussianReal 0 v = (gaussianReal 0 1).map ((2 : ℝ) * ·) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    rfl
  have hint1 : Integrable (fun x : ℝ ↦ Real.exp (lam * (4 * x ^ 2))) (gaussianReal 0 1) :=
    (TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff 4 lam).mpr (by norm_num [lam])
  have hint_v : Integrable (fun y : ℝ ↦ Real.exp (lam * y ^ 2)) (gaussianReal 0 v) := by
    rw [hv_eq]
    refine (integrable_map_measure (by fun_prop) (by fun_prop)).mpr ?_
    simpa [Function.comp_def, show ∀ x : ℝ, (2 * x) ^ 2 = 4 * x ^ 2 by intro x; ring] using hint1
  have hintP : Integrable (fun ω ↦ Real.exp (lam * ∑ i, μ i * Z i ω ^ 2)) P := by
    have hfun : (fun ω : Fin 1 → ℝ ↦ Real.exp (lam * ∑ i, μ i * Z i ω ^ 2)) =
        (fun y : ℝ ↦ Real.exp (lam * y ^ 2)) ∘ (Z 0) := by
      funext ω; simp [Z, μ]
    rw [hfun]
    exact (hZ 0).integrable_comp hint_v
  have hint_val : ∫ ω, Real.exp (lam * ∑ i, μ i * Z i ω ^ 2) ∂P = 3 := by
    have hfun : (fun ω : Fin 1 → ℝ ↦ Real.exp (lam * ∑ i, μ i * Z i ω ^ 2)) =
        (fun y : ℝ ↦ Real.exp (lam * y ^ 2)) ∘ (Z 0) := by
      funext ω; simp [Z, μ]
    rw [hfun, (hZ 0).integral_comp (by fun_prop), hv_eq,
      integral_map (by fun_prop) (by fun_prop)]
    simp only [show ∀ x : ℝ, (2 * x) ^ 2 = 4 * x ^ 2 by intro x; ring]
    have hmgf := TauCeti.Probability.mgf_mul_sq_gaussianReal (w := 4) (t := lam) (by norm_num [lam])
    rw [mgf] at hmgf
    rw [hmgf, show (1 : ℝ) - 2 * lam * 4 = (3 : ℝ) ^ (-2 : ℝ) by norm_num [lam],
      ← Real.rpow_mul (by positivity)]
    norm_num
  have hexp_lt : Real.exp (∑ i, (lam * μ i + 2 * lam ^ 2 * μ i ^ 2)) < 3 := by
    simp only [Fin.sum_univ_one, μ, lam]
    have hsum : (1 / 9 : ℝ) * 1 + 2 * (1 / 9) ^ 2 * 1 ^ 2 = 11 / 81 := by norm_num
    rw [hsum]
    have h1 := Real.add_one_le_exp (-(11 / 81 : ℝ))
    have hprod : Real.exp (-(11 / 81 : ℝ)) * Real.exp (11 / 81) = 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (11 / 81 : ℝ)]
  exact ⟨P, inferInstance, Z, 2, μ, lam, by positivity, hindep, hZ, by norm_num [lam],
    fun _ ↦ by norm_num [μ, lam], hintP, hint_val ▸ hexp_lt⟩

end ChiSquaredMGF

/-! ### 3. Centered sub-Gaussian squared MGF bounds -/

section SubGaussianSquaredMGF

private lemma ofReal_integral_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ}
    (hf : Integrable (fun ω ↦ Real.exp (f ω)) P) :
    ENNReal.ofReal (∫ ω, Real.exp (f ω) ∂P) = ∫⁻ ω, ENNReal.ofReal (Real.exp (f ω)) ∂P :=
  ofReal_integral_eq_lintegral_ofReal hf (.of_forall fun _ ↦ (Real.exp_pos _).le)

private lemma integrable_and_integral_exp_three_eighths_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : HasSubgaussianMGF Y 1 P) :
    Integrable (fun ω ↦ Real.exp ((3 / 8 : ℝ) * Y ω ^ 2)) P ∧
      ∫ ω, Real.exp ((3 / 8 : ℝ) * Y ω ^ 2) ∂P ≤ 2 := by
  set γ : Measure ℝ := gaussianReal 0 1
  have hlin (ω : Ω) : ENNReal.ofReal (Real.exp ((3 / 8 : ℝ) * Y ω ^ 2)) =
      ∫⁻ g, ENNReal.ofReal (Real.exp ((√(3 / 4 : ℝ) * g) * Y ω)) ∂γ := by
    have hmgf := congr_fun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (√(3 / 4 : ℝ) * Y ω)
    simp only [zero_mul, zero_add, NNReal.coe_one, one_mul, mul_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3 / 4)] at hmgf
    rw [show (3 / 8 : ℝ) * Y ω ^ 2 = (3 / 4 : ℝ) * Y ω ^ 2 / 2 by ring, ← hmgf, mgf,
      ofReal_integral_exp (integrable_exp_mul_gaussianReal _)]
    exact lintegral_congr fun _ ↦ by congr 2; ring
  have hle : ∫⁻ ω, ENNReal.ofReal (Real.exp ((3 / 8 : ℝ) * Y ω ^ 2)) ∂P ≤ ENNReal.ofReal 2 := by
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp ((3 / 8 : ℝ) * Y ω ^ 2)) ∂P
        = ∫⁻ g, ∫⁻ ω, ENNReal.ofReal (Real.exp ((√(3 / 4 : ℝ) * g) * Y ω)) ∂P ∂γ :=
          (lintegral_congr hlin).trans (lintegral_lintegral_swap
            (((measurable_const.mul measurable_snd).aemeasurable.mul
              (hY.aemeasurable.comp_quasiMeasurePreserving
                Measure.quasiMeasurePreserving_fst)).exp).ennreal_ofReal)
      _ ≤ ∫⁻ g, ENNReal.ofReal (Real.exp ((3 / 8 : ℝ) * g ^ 2)) ∂γ := lintegral_mono fun g ↦ by
          rw [← ofReal_integral_exp (hY.integrable_exp_mul (√(3 / 4 : ℝ) * g))]
          refine ENNReal.ofReal_le_ofReal ((hY.mgf_le (√(3 / 4 : ℝ) * g)).trans_eq ?_)
          congr 1; push_cast
          rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3 / 4)]; ring
      _ = ENNReal.ofReal 2 := by
          have hint_g : Integrable (fun g : ℝ ↦ Real.exp (1 * ((3 / 8 : ℝ) * g ^ 2))) γ :=
            (TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff (3 / 8) 1).mpr
              (by norm_num)
          rw [← ofReal_integral_exp (by simpa [one_mul] using hint_g)]
          congr 1
          have hm := TauCeti.Probability.mgf_mul_sq_gaussianReal (w := 3 / 8) (t := 1) (by norm_num)
          rw [mgf] at hm; simp only [one_mul] at hm; rw [hm]
          rw [show (1 : ℝ) - 2 * 1 * (3 / 8) = (2 : ℝ) ^ (-2 : ℝ) by norm_num,
            ← Real.rpow_mul (by positivity)]
          norm_num
  have hint : Integrable (fun ω ↦ Real.exp ((3 / 8 : ℝ) * Y ω ^ 2)) P :=
    ⟨(((hY.aemeasurable.pow_const 2).const_mul (3 / 8)).exp).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (Real.exp_pos _).le)]
      exact hle.trans_lt ENNReal.ofReal_lt_top⟩
  exact ⟨hint, (ENNReal.ofReal_le_ofReal_iff zero_le_two).mp (ofReal_integral_exp hint ▸ hle)⟩

private lemma exp_sub_one_sub_le_abs (w : ℝ) :
    Real.exp w - 1 - w ≤ Real.exp |w| - 1 - |w| := by
  rcases le_or_gt 0 w with hw | hw
  · rw [abs_of_nonneg hw]
  · rw [abs_of_neg hw]
    have hv : 0 ≤ -w := by linarith
    have hs (x : ℝ) : HasSum (fun k : ℕ ↦ x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x
    have ht1 : HasSum (fun k : ℕ ↦ w ^ (k + 2) / ((k + 2).factorial : ℝ))
        (Real.exp w - (1 + w)) := by
      simpa [Finset.sum_range_succ, Nat.factorial, add_comm] using
        (hasSum_nat_add_iff' 2).mpr (hs w)
    have ht2 : HasSum (fun k : ℕ ↦ (-w) ^ (k + 2) / ((k + 2).factorial : ℝ))
        (Real.exp (-w) - (1 + -w)) := by
      simpa [Finset.sum_range_succ, Nat.factorial, add_comm] using
        (hasSum_nat_add_iff' 2).mpr (hs (-w))
    have hle_sum : Real.exp w - (1 + w) ≤ Real.exp (-w) - (1 + -w) := by
      rw [← ht1.tsum_eq, ← ht2.tsum_eq]
      refine ht1.summable.tsum_le_tsum (fun k ↦ (le_abs_self _).trans ?_) ht2.summable
      rw [abs_div, abs_pow, abs_of_neg hw,
        abs_of_pos (by positivity : (0 : ℝ) < (k + 2).factorial)]
    linarith

private lemma exp_mul_le_one_add_five_sq_exp {t u : ℝ} (ht : |t| ≤ 1 / 4) (hu : 0 ≤ u) :
    Real.exp (t * u) ≤ 1 + t * u + 5 * t ^ 2 * Real.exp ((3 / 8 : ℝ) * u) := by
  have hs (x : ℝ) : HasSum (fun k : ℕ ↦ x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x
  have ht_rem (x : ℝ) : HasSum (fun k : ℕ ↦ x ^ (k + 2) / ((k + 2).factorial : ℝ))
      (Real.exp x - (1 + x)) := by
    simpa [Finset.sum_range_succ, Nat.factorial, add_comm] using
      (hasSum_nat_add_iff' 2).mpr (hs x)
  have h1 : Real.exp (t * u) - (1 + t * u) ≤ Real.exp (|t| * u) - (1 + |t| * u) := by
    have h := exp_sub_one_sub_le_abs (t * u)
    rw [abs_mul, abs_of_nonneg hu] at h
    linarith
  have h2 : Real.exp (|t| * u) - (1 + |t| * u) ≤
      16 * t ^ 2 * (Real.exp (u / 4) - (1 + u / 4)) := by
    rw [← (ht_rem (|t| * u)).tsum_eq,
      ← ((ht_rem (u / 4)).mul_left (16 * t ^ 2)).tsum_eq]
    refine (ht_rem (|t| * u)).summable.tsum_le_tsum (fun k ↦ ?_)
      ((ht_rem (u / 4)).mul_left _).summable
    have h4t : 4 * |t| ≤ 1 := by linarith
    have hpow : (4 * |t|) ^ k ≤ 1 := pow_le_one₀ (by positivity) h4t
    have hid : (|t| * u) ^ (k + 2) / ((k + 2).factorial : ℝ) =
        (4 * |t|) ^ k * (16 * t ^ 2 * ((u / 4) ^ (k + 2) / ((k + 2).factorial : ℝ))) := by
      rw [pow_add (|t| * u) k 2, pow_add (u / 4) k 2, mul_pow |t| u 2, sq_abs]
      rw [show |t| * u = (4 * |t|) * (u / 4) by ring, mul_pow (4 * |t|) (u / 4) k]
      ring
    rw [hid]
    exact mul_le_of_le_one_left (by positivity) hpow
  have h3 : 16 * (Real.exp (u / 4) - (1 + u / 4)) ≤ 5 * Real.exp ((3 / 8 : ℝ) * u) := by
    set v : ℝ := u / 8
    have hv : 0 ≤ v := by dsimp [v]; positivity
    set z : ℝ := Real.exp v
    have hz1 : 1 ≤ z := Real.one_le_exp hv
    have hz_pos : 0 < z := Real.exp_pos v
    have hinv : 1 - v ≤ z⁻¹ := by
      simpa [z, Real.exp_neg, sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-v)
    have hu4 : Real.exp (u / 4) = z ^ 2 := by
      dsimp [z, v]
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hu38 : Real.exp ((3 / 8 : ℝ) * u) = z ^ 3 := by
      dsimp [z, v]
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hv_eq : u / 4 = 2 * v := by dsimp [v]; ring
    rw [hu4, hu38, hv_eq]
    have hlin : 16 * (z ^ 2 - (1 + 2 * v)) ≤ 16 * z ^ 2 - 48 + 32 * z⁻¹ := by linarith
    refine hlin.trans ?_
    suffices 0 ≤ z * (5 * z ^ 3 - (16 * z ^ 2 - 48 + 32 * z⁻¹)) by
      nlinarith
    have hpoly : z * (5 * z ^ 3 - (16 * z ^ 2 - 48 + 32 * z⁻¹)) =
        5 * ((z - 1) ^ 2 - 1) ^ 2 + 4 * (z - 1) * (z - 3) ^ 2 + 8 * (z - 1) ^ 2 +
          4 * (z - 1) := by
      field_simp [hz_pos.ne']
      ring
    rw [hpoly]
    have hsub : 0 ≤ z - 1 := sub_nonneg.mpr hz1
    positivity
  have h23 : 16 * t ^ 2 * (Real.exp (u / 4) - (1 + u / 4)) ≤
      5 * t ^ 2 * Real.exp ((3 / 8 : ℝ) * u) := by
    nlinarith [sq_nonneg t]
  linarith

/-- **Two-sided centered squared sub-Gaussian MGF bound**: for a `σ²`-sub-Gaussian variable `X` on
a probability space and any real `lam` satisfying `4 * σ ^ 2 * |lam| ≤ 1`,
`exp (lam * (X ^ 2 - ∫ X ^ 2))` is `P`-integrable and its expectation is at most
`exp (10 * lam ^ 2 * σ ^ 4)`. -/
theorem centered_sq_mgf_le_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {σ lam : ℝ}
    (hX : HasSubgaussianMGF X ⟨σ ^ 2, sq_nonneg σ⟩ P) (hlam : 4 * σ ^ 2 * |lam| ≤ 1) :
    Integrable (fun ω ↦ Real.exp (lam * (X ω ^ 2 - ∫ ω', X ω' ^ 2 ∂P))) P ∧
      ∫ ω, Real.exp (lam * (X ω ^ 2 - ∫ ω', X ω' ^ 2 ∂P)) ∂P ≤
        Real.exp (10 * lam ^ 2 * σ ^ 4) := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · have hv0 : (⟨(0 : ℝ) ^ 2, sq_nonneg 0⟩ : ℝ≥0) = 0 := by ext; norm_num
    have hX0 : HasSubgaussianMGF X 0 P := hv0 ▸ hX
    have hsq0 : (fun ω ↦ X ω ^ 2) =ᵐ[P] fun _ ↦ (0 : ℝ) :=
      hX0.ae_eq_zero_of_hasSubgaussianMGF_zero.mono fun _ hω ↦ by simp [hω]
    have hexp0 : (fun ω ↦ Real.exp (lam * (X ω ^ 2 - ∫ ω', X ω' ^ 2 ∂P))) =ᵐ[P]
        fun _ ↦ (1 : ℝ) := by
      have hint0 : ∫ ω', X ω' ^ 2 ∂P = 0 := by simp [integral_congr_ae hsq0]
      exact hsq0.mono fun _ hω ↦ by dsimp at hω ⊢; rw [hω, hint0]; simp
    refine ⟨(integrable_const (1 : ℝ)).congr hexp0.symm, ?_⟩
    rw [integral_congr_ae hexp0, integral_const, probReal_univ]
    simp
  · let Y : Ω → ℝ := fun ω ↦ σ⁻¹ * X ω
    let t : ℝ := lam * σ ^ 2
    have hY : HasSubgaussianMGF Y 1 P := by
      have hc := hX.const_mul σ⁻¹
      have hv : (⟨σ⁻¹ ^ 2, sq_nonneg σ⁻¹⟩ * ⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) = 1 := by
        apply NNReal.eq; change σ⁻¹ ^ 2 * σ ^ 2 = 1; field_simp [hσ]
      exact hv ▸ hc
    have ht_abs : |t| ≤ 1 / 4 := by
      dsimp [t]; rw [abs_mul, abs_of_nonneg (sq_nonneg σ)]
      linarith
    have h38 := integrable_and_integral_exp_three_eighths_sq hY
    have hY_sq_int : Integrable (fun ω ↦ Y ω ^ 2) P := (hY.memLp 2).integrable_sq
    have hint_tY : Integrable (fun ω ↦ Real.exp (t * Y ω ^ 2)) P := by
      refine h38.1.mono' (((hY.aemeasurable.pow_const 2).const_mul t).exp.aestronglyMeasurable)
        (.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      have hle : t ≤ 3 / 8 := (le_abs_self t).trans (by linarith)
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg (Y ω))
    set μ₂ : ℝ := ∫ ω', Y ω' ^ 2 ∂P
    have hscale_eq (ω : Ω) : lam * (X ω ^ 2 - ∫ ω', X ω' ^ 2 ∂P) = t * (Y ω ^ 2 - μ₂) := by
      have hXeq (ω' : Ω) : X ω' ^ 2 = σ ^ 2 * Y ω' ^ 2 := by
        dsimp [Y]; field_simp [hσ]
      have hint_eq : ∫ ω', X ω' ^ 2 ∂P = σ ^ 2 * μ₂ := by
        simp_rw [hXeq]; exact integral_const_mul (σ ^ 2) _
      rw [hXeq ω, hint_eq]
      dsimp [t]; ring
    simp_rw [hscale_eq]
    have hint_cent : Integrable (fun ω ↦ Real.exp (t * (Y ω ^ 2 - μ₂))) P := by
      rw [show (fun ω ↦ Real.exp (t * (Y ω ^ 2 - μ₂))) =
          fun ω ↦ Real.exp (-(t * μ₂)) * Real.exp (t * Y ω ^ 2) by
        funext ω; rw [← Real.exp_add]; congr 1; ring]
      exact hint_tY.const_mul _
    refine ⟨hint_cent, ?_⟩
    have hpt (ω : Ω) : Real.exp (t * Y ω ^ 2) ≤
        1 + t * Y ω ^ 2 + 5 * t ^ 2 * Real.exp ((3 / 8 : ℝ) * Y ω ^ 2) :=
      exp_mul_le_one_add_five_sq_exp ht_abs (sq_nonneg (Y ω))
    have h12 : Integrable (fun ω ↦ 1 + t * Y ω ^ 2) P :=
      (integrable_const (1 : ℝ)).add (hY_sq_int.const_mul t)
    have hmono := integral_mono hint_tY (h12.add (h38.1.const_mul (5 * t ^ 2))) hpt
    simp only [Pi.add_apply] at hmono
    rw [integral_add h12 (h38.1.const_mul _),
      integral_add (integrable_const (1 : ℝ)) (hY_sq_int.const_mul t),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul] at hmono
    have hI : ∫ ω, Real.exp (t * Y ω ^ 2) ∂P ≤ Real.exp (t * μ₂ + 10 * t ^ 2) := by
      have h5 : 5 * t ^ 2 * ∫ ω, Real.exp ((3 / 8 : ℝ) * Y ω ^ 2) ∂P ≤ 10 * t ^ 2 := by
        nlinarith [h38.2, sq_nonneg t]
      linarith [Real.add_one_le_exp (t * μ₂ + 10 * t ^ 2)]
    rw [show (∫ ω, Real.exp (t * (Y ω ^ 2 - μ₂)) ∂P) =
        Real.exp (-(t * μ₂)) * ∫ ω, Real.exp (t * Y ω ^ 2) ∂P by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun ω ↦ by dsimp; rw [← Real.exp_add]; congr 1; ring)]
    refine (mul_le_mul_of_nonneg_left hI (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr (le_of_eq ?_)
    dsimp [t]; ring

/-- **Nonnegative centered squared sub-Gaussian MGF bound**: for a `σ²`-sub-Gaussian variable `X`
on a probability space and `0 ≤ lam` satisfying `4 * σ ^ 2 * lam ≤ 1`,
`exp (lam * (X ^ 2 - ∫ X ^ 2))` is `P`-integrable and its expectation is at most
`exp (10 * lam ^ 2 * σ ^ 4)`. -/
theorem centered_sq_mgf_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {σ lam : ℝ}
    (hX : HasSubgaussianMGF X ⟨σ ^ 2, sq_nonneg σ⟩ P) (hlam0 : 0 ≤ lam)
    (hlam : 4 * σ ^ 2 * lam ≤ 1) :
    Integrable (fun ω ↦ Real.exp (lam * (X ω ^ 2 - ∫ ω', X ω' ^ 2 ∂P))) P ∧
      ∫ ω, Real.exp (lam * (X ω ^ 2 - ∫ ω', X ω' ^ 2 ∂P)) ∂P ≤
        Real.exp (10 * lam ^ 2 * σ ^ 4) :=
  centered_sq_mgf_le_of_abs_le hX (by rwa [abs_of_nonneg hlam0])

/-- Reciprocal-interval form of `centered_sq_mgf_le` for `0 < σ` and
`lam ∈ [0, 1 / (4 * σ ^ 2)]`. -/
theorem centered_sq_mgf_le_of_le_inv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {σ lam : ℝ} (hσ : 0 < σ)
    (hX : HasSubgaussianMGF X ⟨σ ^ 2, sq_nonneg σ⟩ P)
    (hlam : lam ∈ Icc 0 (1 / (4 * σ ^ 2))) :
    Integrable (fun ω ↦ Real.exp (lam * (X ω ^ 2 - ∫ ω', X ω' ^ 2 ∂P))) P ∧
      ∫ ω, Real.exp (lam * (X ω ^ 2 - ∫ ω', X ω' ^ 2 ∂P)) ∂P ≤
        Real.exp (10 * lam ^ 2 * σ ^ 4) :=
  centered_sq_mgf_le hX hlam.1 ((le_div_iff₀' (by positivity)).mp hlam.2)

/-- **Diagonal quadratic-form MGF bound**: for mutually independent `σ²`-sub-Gaussian coordinates
`X i`, any matrix `A : Matrix ι ι ℝ`, and `lam : ℝ` satisfying `4 * |lam * A i i| * σ ^ 2 ≤ 1`
for every `i`, `exp (lam * ∑ i, (X i ^ 2 - ∫ X i ^ 2) * A i i)` is `P`-integrable and its
expectation is at most `exp (10 * lam ^ 2 * σ ^ 4 * frobeniusNormSq (A - A.offDiagPart))`. -/
theorem diag_quadForm_mgf_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {X : ι → Ω → ℝ} {σ lam : ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasSubgaussianMGF (X i) ⟨σ ^ 2, sq_nonneg σ⟩ P) (A : Matrix ι ι ℝ)
    (hlam : ∀ i, 4 * |lam * A i i| * σ ^ 2 ≤ 1) :
    Integrable (fun ω ↦ Real.exp (lam * ∑ i, (X i ω ^ 2 - ∫ ω', X i ω' ^ 2 ∂P) * A i i)) P ∧
      ∫ ω, Real.exp (lam * ∑ i, (X i ω ^ 2 - ∫ ω', X i ω' ^ 2 ∂P) * A i i) ∂P ≤
        Real.exp (10 * lam ^ 2 * σ ^ 4 * frobeniusNormSq (A - A.offDiagPart)) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let f : ι → ℝ → ℝ := fun i x ↦
    Real.exp ((lam * A i i) * (x ^ 2 - ∫ ω', X i ω' ^ 2 ∂P))
  have hf_meas (i : ι) : Measurable (f i) := by fun_prop
  have hcoord (i : ι) := centered_sq_mgf_le_of_abs_le (hX i) (lam := lam * A i i)
    (by linarith [hlam i])
  have hindep_f : iIndepFun (fun i ω ↦ f i (X i ω)) P := hindep.comp f hf_meas
  have hprod_eq (ω : Ω) :
      Real.exp (lam * ∑ i, (X i ω ^ 2 - ∫ ω', X i ω' ^ 2 ∂P) * A i i) =
        ∏ i : ι, f i (X i ω) := by
    rw [Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ by dsimp [f]; congr 1; ring
  simp_rw [hprod_eq]
  have hint_prod : Integrable (fun ω ↦ ∏ i : ι, f i (X i ω)) P := by
    classical
    have hs : ∀ s : Finset ι, Integrable (fun ω ↦ ∏ i ∈ s, f i (X i ω)) P := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons j s hj ihs =>
        simp_rw [Finset.prod_cons]
        have hind_js : IndepFun (fun ω ↦ f j (X j ω)) (fun ω ↦ ∏ i ∈ s, f i (X i ω)) P := by
          have hp := (hindep_f.indepFun_finsetProd_of_notMem₀
            (fun i ↦ (hf_meas i).comp_aemeasurable (hX i).aemeasurable) hj).symm
          rwa [show (∏ i ∈ s, fun ω ↦ f i (X i ω)) = fun ω ↦ ∏ i ∈ s, f i (X i ω) by
            funext ω; exact Finset.prod_apply ω s fun i ω' ↦ f i (X i ω')] at hp
        exact hind_js.integrable_mul (hcoord j).1 ihs
    exact hs Finset.univ
  refine ⟨hint_prod, ?_⟩
  rw [hindep_f.integral_fun_prod_eq_prod_integral fun i ↦ (hcoord i).1.aestronglyMeasurable]
  have hdiag : frobeniusNormSq (A - A.offDiagPart) = ∑ i : ι, A i i ^ 2 := by
    rw [frobeniusNormSq_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hij ↦ by simp [hij.symm]) (by simp)]
    simp
  calc ∏ i : ι, ∫ ω, f i (X i ω) ∂P
      ≤ ∏ i : ι, Real.exp (10 * (lam * A i i) ^ 2 * σ ^ 4) := by
        gcongr with i
        exact (hcoord i).2
    _ = Real.exp (10 * lam ^ 2 * σ ^ 4 * frobeniusNormSq (A - A.offDiagPart)) := by
        rw [← Real.exp_sum, hdiag, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

end SubGaussianSquaredMGF

end Papers.arxiv_2509_00881

end

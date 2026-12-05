module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haishan Ye, Xiangyu Chang, "Stochastic
   Diagonal Estimation Based on Matrix Quadratic Form Oracles", arXiv:2506.15360,
   https://arxiv.org/abs/2506.15360v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2506_15360.GaussianMoments
public import Papers.arxiv_2506_15360.QuadraticMoments

/-!
# Variance of the Quadratic-Form Diagonal Estimator

Formalization of Section 3.1 ("Variance of Estimation") of Ye and Chang (`arXiv:2506.15360`),
deriving the exact single-coordinate and coordinate-sum variance formulas for the single-sample
estimator $u^\top A u \cdot u_p^2 - u^\top A u$ from the fourth-order Gaussian quadratic form
moments in `QuadraticMoments`:
- Frobenius norm squared $\mathrm{tr}(M^\top M) = \sum_{i,j} M_{i,j}^2$ and symmetric row-column
  norm identities for $A + A^\top$.
- Variance decomposition `\label{eq:var}`:
  $\mathbb{E}[(u^\top A u \cdot u_p^2 - u^\top A u - 2A_{p,p})^2] =
  \mathbb{E}[(u^\top A u \cdot u_p^2)^2] + \mathbb{E}[(u^\top A u)^2] -
  2\mathbb{E}[(u^\top A u \cdot u_p)^2] - 4A_{p,p}^2$.
- Single-coordinate variance `\label{eq:main}`:
  $V_p(A) = 2(\mathrm{tr}(A) + 4A_{p,p})^2 + \|A + A^\top\|_F^2 +
  8\|A_{p,:}^\top + A_{:,p}\|_2^2 - 12A_{p,p}^2$.
- Coordinate-sum variance `\label{eq:main1}`:
  $\sum_{p=1}^d V_p(A) = (4d + 16)(\mathrm{tr}(A))^2 + d\|A + A^\top\|_F^2 +
  8\sum_{p=1}^d \|A_{p,:}^\top + A_{:,p}\|_2^2 + 20\sum_{i=1}^d A_{i,i}^2$.

## Main declarations
- `Papers.arxiv_2506_15360.frobNormSq`
- `Papers.arxiv_2506_15360.frobNormSq_eq_trace_transpose_mul`
- `Papers.arxiv_2506_15360.rowColSymNormSq`
- `Papers.arxiv_2506_15360.singleCoordVar`
- `Papers.arxiv_2506_15360.integral_estimator_centered_sq_decomp`
- `Papers.arxiv_2506_15360.integral_estimator_centered_sq`
- `Papers.arxiv_2506_15360.sum_integral_estimator_centered_sq`
- `Papers.arxiv_2506_15360.sum_singleCoordVar`
-/

public section

namespace Papers.arxiv_2506_15360

open MeasureTheory ProbabilityTheory
open scoped Matrix

/-! ### 1. Matrix Frobenius and Row-Column Symmetric Norms -/

/-- Squared Frobenius norm $\sum_{i,j} M_{i,j}^2$ of a real $m \times n$ matrix. -/
def frobNormSq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, M i j ^ 2

theorem frobNormSq_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    frobNormSq M = ∑ i : Fin m, ∑ j : Fin n, M i j ^ 2 := by
  rw [frobNormSq]

/-- Connection to the paper's definition $\|M\|_F^2 = \mathrm{tr}(M^\top M)$. -/
theorem frobNormSq_eq_trace_transpose_mul {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    frobNormSq M = Matrix.trace (Mᵀ * M) := by
  simp only [frobNormSq_def, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Squared Euclidean norm $\|A_{p,:}^\top + A_{:,p}\|_2^2 = \sum_{j=1}^d (A_{p,j} + A_{j,p})^2$
of the $p$-th row-plus-column vector of $A$. -/
def rowColSymNormSq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d) : ℝ :=
  ∑ j : Fin d, (A p j + A j p) ^ 2

theorem rowColSymNormSq_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d) :
    rowColSymNormSq A p = ∑ j : Fin d, (A p j + A j p) ^ 2 := by
  rw [rowColSymNormSq]

/-- Sum of `rowColSymNormSq A p` over all $p$ equals $\|A + A^\top\|_F^2$. -/
theorem sum_rowColSymNormSq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ∑ p : Fin d, rowColSymNormSq A p = frobNormSq (A + Aᵀ) := by
  simp only [rowColSymNormSq_def, frobNormSq_def, Matrix.add_apply, Matrix.transpose_apply]

/-- Decomposition of $\|A + A^\top\|_F^2$ into diagonal and strict lower-triangular parts:
$\|A + A^\top\|_F^2 = 4\sum_{i=1}^d A_{i,i}^2 + 2\sum_{i > j} (A_{i,j} + A_{j,i})^2$. -/
theorem frobNormSq_add_transpose {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    frobNormSq (A + Aᵀ) =
      4 * (∑ i : Fin d, A i i ^ 2) +
        2 * (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), (A i j + A j i) ^ 2) := by
  simp only [frobNormSq_def, Matrix.add_apply, Matrix.transpose_apply]
  have hsplit : ∀ i : Fin d, ∑ j : Fin d, (A i j + A j i) ^ 2 =
      (A i i + A i i) ^ 2 +
        (∑ j ∈ Finset.univ.filter (fun j ↦ j < i), (A i j + A j i) ^ 2) +
        (∑ j ∈ Finset.univ.filter (fun j ↦ i < j), (A i j + A j i) ^ 2) := by
    intro i
    have h1 := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun j : Fin d ↦ j = i) (fun j ↦ (A i j + A j i) ^ 2)).symm
    have heq : ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j = i), (A i j + A j i) ^ 2 =
        (A i i + A i i) ^ 2 := by
      simp [Finset.filter_eq']
    have hneq : ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ ¬ j = i), (A i j + A j i) ^ 2 =
        (∑ j ∈ Finset.univ.filter (fun j ↦ j < i), (A i j + A j i) ^ 2) +
          (∑ j ∈ Finset.univ.filter (fun j ↦ i < j), (A i j + A j i) ^ 2) := by
      have h2 := (Finset.sum_filter_add_sum_filter_not
        (s := Finset.univ.filter (fun j : Fin d ↦ ¬ j = i))
        (p := fun j : Fin d ↦ j < i) (fun j ↦ (A i j + A j i) ^ 2)).symm
      rw [h2]
      congr 1
      · congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨ne_of_lt h, h⟩⟩
      · congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ lt_of_le_of_ne (not_lt.mp h.2) (Ne.symm h.1),
          fun h ↦ ⟨ne_of_gt h, not_lt.mpr (le_of_lt h)⟩⟩
    rw [h1, heq, hneq]
    ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hdiag : ∑ i : Fin d, (A i i + A i i) ^ 2 = 4 * ∑ i : Fin d, A i i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hsym : ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), (A i j + A j i) ^ 2 =
      ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), (A i j + A j i) ^ 2 := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hji
    · congr 1; ring
    · rfl
  rw [hdiag, hsym]
  ring

/-- Decomposition of $\|A_{p,:}^\top + A_{:,p}\|_2^2$ around the diagonal entry $p$:
$\|A_{p,:}^\top + A_{:,p}\|_2^2 = 4A_{p,p}^2 + \sum_{i > p}(A_{i,p} + A_{p,i})^2 +
\sum_{j < p}(A_{p,j} + A_{j,p})^2$. -/
theorem rowColSymNormSq_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d) :
    rowColSymNormSq A p =
      4 * A p p ^ 2 +
        (∑ i ∈ Finset.univ.filter (fun i ↦ p < i), (A i p + A p i) ^ 2) +
        (∑ j ∈ Finset.univ.filter (fun j ↦ j < p), (A p j + A j p) ^ 2) := by
  simp only [rowColSymNormSq_def]
  have h1 := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun j : Fin d ↦ j = p) (fun j ↦ (A p j + A j p) ^ 2)).symm
  have heq : ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j = p), (A p j + A j p) ^ 2 =
      (A p p + A p p) ^ 2 := by
    simp [Finset.filter_eq']
  have hneq : ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ ¬ j = p), (A p j + A j p) ^ 2 =
      (∑ j ∈ Finset.univ.filter (fun j ↦ j < p), (A p j + A j p) ^ 2) +
        (∑ i ∈ Finset.univ.filter (fun i ↦ p < i), (A i p + A p i) ^ 2) := by
    have h2 := (Finset.sum_filter_add_sum_filter_not
      (s := Finset.univ.filter (fun j : Fin d ↦ ¬ j = p))
      (p := fun j : Fin d ↦ j < p) (fun j ↦ (A p j + A j p) ^ 2)).symm
    rw [h2]
    congr 1
    · congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨ne_of_lt h, h⟩⟩
    · congr 1
      · ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ lt_of_le_of_ne (not_lt.mp h.2) (Ne.symm h.1),
          fun h ↦ ⟨ne_of_gt h, not_lt.mpr (le_of_lt h)⟩⟩
      · funext i; ring
  rw [h1, heq, hneq]
  ring

/-! ### 2. Single-Coordinate and Total Variance Formulas -/

/-- Closed-form single-coordinate variance constant $V$ in Eq. `\eqref{eq:N}` and
Eq. `\eqref{eq:main}`:
$V_p(A) = 2(\mathrm{tr}(A) + 4A_{p,p})^2 + \|A + A^\top\|_F^2 +
8\|A_{p,:}^\top + A_{:,p}\|_2^2 - 12A_{p,p}^2$. -/
def singleCoordVar {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d) : ℝ :=
  2 * (Matrix.trace A + 4 * A p p) ^ 2 +
    frobNormSq (A + Aᵀ) +
    8 * rowColSymNormSq A p -
    12 * A p p ^ 2

theorem singleCoordVar_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d) :
    singleCoordVar A p =
      2 * (Matrix.trace A + 4 * A p p) ^ 2 +
        frobNormSq (A + Aᵀ) +
        8 * rowColSymNormSq A p -
        12 * A p p ^ 2 := by
  rw [singleCoordVar]

/-- Variance expansion:
$\mathbb{E}[(u^\top A u \cdot u_p^2 - u^\top A u - 2A_{p,p})^2] =
\mathbb{E}[(u^\top A u \cdot u_p^2)^2] + \mathbb{E}[(u^\top A u)^2] -
2\mathbb{E}[(u^\top A u \cdot u_p)^2] - 4A_{p,p}^2$. -/
theorem integral_estimator_centered_sq_decomp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {u : Ω → Fin d → ℝ} (hu : IsStdGaussianVec u P)
    (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d) :
    (∫ ω, (quadForm A (u ω) * u ω p ^ 2 - quadForm A (u ω) - 2 * A p p) ^ 2 ∂P) =
      (∫ ω, (quadForm A (u ω) * u ω p ^ 2) ^ 2 ∂P) +
        (∫ ω, (quadForm A (u ω)) ^ 2 ∂P) -
        2 * (∫ ω, (quadForm A (u ω) * u ω p) ^ 2 ∂P) -
        4 * A p p ^ 2 := by
  have hint0 : Integrable (fun ω ↦ (quadForm A (u ω)) ^ 2) P := by
    simpa using integrable_quadForm_mul_coord_pow_sq hu A p 0
  have hint1 : Integrable (fun ω ↦ (quadForm A (u ω) * u ω p) ^ 2) P := by
    simpa using integrable_quadForm_mul_coord_pow_sq hu A p 1
  have hint2 : Integrable (fun ω ↦ (quadForm A (u ω) * u ω p ^ 2) ^ 2) P :=
    integrable_quadForm_mul_coord_pow_sq hu A p 2
  have hint_sub : Integrable (fun ω ↦ quadForm A (u ω) * u ω p ^ 2 - quadForm A (u ω)) P :=
    (integrable_quadForm_mul_coord_sq hu A p).sub (integrable_quadForm hu A)
  have hint_sub_sq : Integrable
      (fun ω ↦ (quadForm A (u ω) * u ω p ^ 2 - quadForm A (u ω)) ^ 2) P := by
    have heq : (fun ω ↦ (quadForm A (u ω) * u ω p ^ 2 - quadForm A (u ω)) ^ 2) =
        fun ω ↦ (quadForm A (u ω) * u ω p ^ 2) ^ 2 + (quadForm A (u ω)) ^ 2 -
          2 * (quadForm A (u ω) * u ω p) ^ 2 := by
      ext ω; ring
    rw [heq]
    exact (hint2.add hint0).sub (hint1.const_mul 2)
  have hmem : MemLp (fun ω ↦ quadForm A (u ω) * u ω p ^ 2 - quadForm A (u ω)) 2 P :=
    (memLp_two_iff_integrable_sq hint_sub.aestronglyMeasurable).mpr hint_sub_sq
  have hvar := integral_sub_integral_sq hmem
  rw [integral_quadForm_mul_coord_sq_sub hu A p] at hvar
  have hint20 : Integrable
      (fun ω ↦ (quadForm A (u ω) * u ω p ^ 2) ^ 2 + (quadForm A (u ω)) ^ 2) P :=
    hint2.add hint0
  have hexp : (fun ω ↦ (quadForm A (u ω) * u ω p ^ 2 - quadForm A (u ω)) ^ 2) =
      fun ω ↦ (quadForm A (u ω) * u ω p ^ 2) ^ 2 + (quadForm A (u ω)) ^ 2 -
        2 * (quadForm A (u ω) * u ω p) ^ 2 := by
    ext ω; ring
  rw [hvar, hexp, integral_sub hint20 (hint1.const_mul 2),
    integral_add hint2 hint0, integral_const_mul]
  ring

/-- Exact closed-form single-coordinate variance:
$\mathbb{E}[(u^\top A u \cdot u_p^2 - u^\top A u - 2A_{p,p})^2] = \mathrm{singleCoordVar}(A, p)$. -/
theorem integral_estimator_centered_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {u : Ω → Fin d → ℝ} (hu : IsStdGaussianVec u P)
    (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d) :
    (∫ ω, (quadForm A (u ω) * u ω p ^ 2 - quadForm A (u ω) - 2 * A p p) ^ 2 ∂P) =
      singleCoordVar A p := by
  rw [integral_estimator_centered_sq_decomp hu A p,
    integral_quadForm_mul_coord_sq_n2 hu A p,
    integral_quadForm_sq hu A,
    integral_quadForm_mul_coord_sq_n1 hu A p,
    singleCoordVar_def, frobNormSq_add_transpose A, rowColSymNormSq_eq A p]
  ring

/-- Nonnegativity of `singleCoordVar A p`. -/
theorem singleCoordVar_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d) :
    0 ≤ singleCoordVar A p := by
  have hsq : 0 ≤ 2 * (Matrix.trace A + 4 * A p p) ^ 2 := by positivity
  have hfrob : 0 ≤ frobNormSq (A + Aᵀ) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hrc : 0 ≤ rowColSymNormSq A p :=
    Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hrc_ge : 4 * A p p ^ 2 ≤ rowColSymNormSq A p := by
    rw [rowColSymNormSq_eq]
    have h1 : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ p < i), (A i p + A p i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ j < p), (A p j + A j p) ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    linarith
  rw [singleCoordVar_def]
  linarith

/-- Exact sum of `singleCoordVar A p` over all $p = 1, \dots, d$ (repaired `\label{eq:main1}`):
$\sum_{p=1}^d V_p(A) = (2d + 16)(\mathrm{tr}(A))^2 + (d + 8)\|A + A^\top\|_F^2 +
20\sum_{i=1}^d A_{i,i}^2$. -/
theorem sum_singleCoordVar {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ∑ p : Fin d, singleCoordVar A p =
      (2 * (d : ℝ) + 16) * (Matrix.trace A) ^ 2 +
        ((d : ℝ) + 8) * frobNormSq (A + Aᵀ) +
        20 * ∑ i : Fin d, A i i ^ 2 := by
  simp only [singleCoordVar_def, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : ∑ p : Fin d, 2 * (Matrix.trace A + 4 * A p p) ^ 2 =
      2 * (d : ℝ) * (Matrix.trace A) ^ 2 +
        16 * Matrix.trace A * (∑ p : Fin d, A p p) +
        32 * (∑ p : Fin d, A p p ^ 2) := by
    have hexp : ∀ p : Fin d, 2 * (Matrix.trace A + 4 * A p p) ^ 2 =
        2 * (Matrix.trace A) ^ 2 + 16 * Matrix.trace A * A p p + 32 * A p p ^ 2 := by
      intro p; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have htr : ∑ p : Fin d, A p p = Matrix.trace A := rfl
  have h2 : ∑ _p : Fin d, frobNormSq (A + Aᵀ) = (d : ℝ) * frobNormSq (A + Aᵀ) := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h3 : ∑ p : Fin d, 8 * rowColSymNormSq A p = 8 * frobNormSq (A + Aᵀ) := by
    rw [← Finset.mul_sum, sum_rowColSymNormSq]
  have h4 : ∑ p : Fin d, 12 * A p p ^ 2 = 12 * ∑ p : Fin d, A p p ^ 2 := by
    rw [← Finset.mul_sum]
  rw [h1, htr, h2, h3, h4]
  ring

/-- Upper bound on `∑ p, singleCoordVar A p` matching the paper's `(4d + 16)` sample-complexity
numerator in Eq. `\eqref{eq:N1}`. -/
theorem sum_singleCoordVar_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ∑ p : Fin d, singleCoordVar A p ≤
      (4 * (d : ℝ) + 16) * (Matrix.trace A) ^ 2 +
        ((d : ℝ) + 8) * frobNormSq (A + Aᵀ) +
        20 * ∑ i : Fin d, A i i ^ 2 := by
  rw [sum_singleCoordVar]
  have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have htr : (0 : ℝ) ≤ (Matrix.trace A) ^ 2 := sq_nonneg _
  nlinarith

/-- Sum of coordinate variances (`\label{eq:main1}`, repaired coefficient $2d + 16$):
$\sum_{p=1}^d \mathbb{E}[(u^\top A u \cdot u_p^2 - u^\top A u - 2A_{p,p})^2] =
(2d + 16)(\mathrm{tr}(A))^2 + d\|A + A^\top\|_F^2 +
8\sum_{p=1}^d \|A_{p,:}^\top + A_{:,p}\|_2^2 + 20\sum_{i=1}^d A_{i,i}^2$. -/
theorem sum_integral_estimator_centered_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {u : Ω → Fin d → ℝ} (hu : IsStdGaussianVec u P)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    (∑ p : Fin d, ∫ ω, (quadForm A (u ω) * u ω p ^ 2 - quadForm A (u ω) - 2 * A p p) ^ 2 ∂P) =
      (2 * (d : ℝ) + 16) * (Matrix.trace A) ^ 2 +
        (d : ℝ) * frobNormSq (A + Aᵀ) +
        8 * (∑ p : Fin d, rowColSymNormSq A p) +
        20 * ∑ i : Fin d, A i i ^ 2 := by
  simp_rw [integral_estimator_centered_sq hu A]
  rw [sum_singleCoordVar A, sum_rowColSymNormSq A]
  ring

/-- Counterexample for the unreduced `(4d + 16)` coefficient in Eq. `\eqref{eq:main1}`: for
$d = 1$ and $A = [1]$, the exact sum of coordinate variances equals $74$, whereas substituting
$4d + 16$ yields $76$. -/
theorem sum_integral_estimator_centered_sq_one_by_one_counterexample {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u : Ω → Fin 1 → ℝ} (hu : IsStdGaussianVec u P) :
    (∑ p : Fin 1,
      ∫ ω, (quadForm (1 : Matrix (Fin 1) (Fin 1) ℝ) (u ω) * u ω p ^ 2 -
        quadForm (1 : Matrix (Fin 1) (Fin 1) ℝ) (u ω) -
        2 * (1 : Matrix (Fin 1) (Fin 1) ℝ) p p) ^ 2 ∂P) = 74 ∧
    (4 * (1 : ℝ) + 16) * (Matrix.trace (1 : Matrix (Fin 1) (Fin 1) ℝ)) ^ 2 +
      (1 : ℝ) * frobNormSq ((1 : Matrix (Fin 1) (Fin 1) ℝ) + (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ) +
      8 * (∑ p : Fin 1, rowColSymNormSq (1 : Matrix (Fin 1) (Fin 1) ℝ) p) +
      20 * ∑ i : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℝ) i i ^ 2 = 76 := by
  rw [sum_integral_estimator_centered_sq hu (1 : Matrix (Fin 1) (Fin 1) ℝ)]
  simp [frobNormSq_def, rowColSymNormSq_def]
  norm_num

end Papers.arxiv_2506_15360

end

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianchao Xiu, Anning Yang, Chenyi Huang,
   Xinrong Li, Wanquan Liu, "Enhancing Unsupervised Feature Selection via Double Sparsity
   Constrained Optimization", arXiv:2501.00726 (v1), https://arxiv.org/abs/2501.00726v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MetricProjection
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Analysis.Matrix.Frobenius
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Double Sparsity Constrained Optimization for Unsupervised Feature Selection: Definitions

Core matrix norms, sparsity functionals, constraint manifolds/sets, objective functionals,
gradients, stopping criterion, and evaluation metrics for *Enhancing Unsupervised Feature Selection
via Double Sparsity Constrained Optimization* (`arXiv:2501.00726v1`).

## Main declarations
- `Papers.arxiv_2501_00726.l0Norm`, `l20Norm`, `l2pNorm`, `l21Norm`: entrywise $\ell_0$,
  row-wise $\ell_{2,0}$, $\ell_{2,p}$, and $\ell_{2,1}$ matrix sparsity functionals.
- `Papers.arxiv_2501_00726.frobenius_norm_sq_eq_trace_transpose_mul`, `frobenius_norm_sq_add`:
  Frobenius norm trace and polarization identities.
- `Papers.arxiv_2501_00726.stiefelSet`, `entrySparseSet`, `rowSparseSet`: the orthogonal
  constraint set $\mathcal{M}$, entry-sparse set $\mathcal{S}$, and row-sparse set $\mathcal{R}$.
- `Papers.arxiv_2501_00726.pcaObj`, `dscofsPenaltyObj`: PCA reconstruction trace objective
  and quadratic penalty objective $f(X, Y, Z)$.
- `Papers.arxiv_2501_00726.FrobeniusDualSpace`, `frobeniusDual`, `gradX`, `gradY`, `gradZ`:
  Frobenius dual pairing and exact partial Fréchet gradients of $f$.
- `Papers.arxiv_2501_00726.dscofsStopCriterion`, `clusteringAccuracy`,
  `normalizedMutualInfo`, `featureSimilarityRate`: stopping criterion and evaluation metrics.

## Source correspondence
- Section 2.1 (`PR.tex:176-179`): matrix inner product, $\ell_0$, $\ell_{2,0}$, $\ell_{2,p}$,
  $\ell_{2,1}$, and Frobenius norms.
- Section 2.2 (`PR.tex:183-204`, `\eqref{pca-c}`, `\eqref{pca}`, `\eqref{fspca-m}`): PCA
  reconstruction equivalence and FSPCA formulation.
- Section 3.1–3.2 (`PR.tex:218-267`, `\eqref{dsco}`, `\eqref{dsco-1}`, `\eqref{dsco-2}`):
  DSCOFS formulation, variable-splitting reformulation, and penalty objective.
- Section 3.3 (`PR.tex:431-449`, `\eqref{fxyz}`, `\eqref{fgra}`): smooth objective $f(X, Y, Z)$
  and partial gradients $\nabla f(X, Y, Z)$.
- Section 4 (`PR.tex:571-604`, `\eqref{stop-dsco}`, `\eqref{acc}`, `\eqref{nmi}`, `\eqref{fsr}`):
  stopping criterion, ACC, NMI, and FSR metrics.

## Formalization Notes
None in this module; see `README.md#formalization-notes` for threshold tie-breaking and
penalty-scaling notes in subsequent modules.
-/

public section

namespace Papers.arxiv_2501_00726

open scoped Matrix Matrix.Norms.Frobenius

section Norms

variable {d m : ℕ}

/-- The entrywise $\ell_0$-norm $\|X\|_0 = \mathrm{card}(\{(i, j) \mid X_{ij} \neq 0\})$ of a
real matrix $X \in \mathbb{R}^{d \times m}$. -/
noncomputable def l0Norm (X : Matrix (Fin d) (Fin m) ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : Fin d × Fin m ↦ X p.1 p.2 ≠ 0).card

/-- Definitional unfolding of `l0Norm`. -/
theorem l0Norm_def (X : Matrix (Fin d) (Fin m) ℝ)
    [DecidablePred fun p : Fin d × Fin m ↦ X p.1 p.2 ≠ 0] :
    l0Norm X = (Finset.univ.filter fun p : Fin d × Fin m ↦ X p.1 p.2 ≠ 0).card := by
  classical
  unfold l0Norm
  congr 1
  ext p
  simp

/-- The $\ell_0$-norm of the zero matrix is `0`. -/
@[simp]
theorem l0Norm_zero : l0Norm (0 : Matrix (Fin d) (Fin m) ℝ) = 0 := by
  classical
  simp [l0Norm]

/-- The $\ell_0$-norm is bounded above by the total number of matrix entries $d \cdot m$. -/
theorem l0Norm_le_mul (X : Matrix (Fin d) (Fin m) ℝ) : l0Norm X ≤ d * m := by
  classical
  unfold l0Norm
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-- `l0Norm X = 0` if and only if `X = 0`. -/
@[simp]
theorem l0Norm_eq_zero_iff {X : Matrix (Fin d) (Fin m) ℝ} : l0Norm X = 0 ↔ X = 0 := by
  classical
  unfold l0Norm
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    ext i j
    by_contra hij
    exact h (Finset.mem_univ (i, j)) hij
  · rintro rfl
    simp

/-- The row-wise $\ell_{2,0}$-norm $\|X\|_{2,0} = \mathrm{card}(\{i \mid \|X_{i:}\|_2 \neq 0\})$
counting nonzero rows of $X \in \mathbb{R}^{d \times m}$. -/
noncomputable def l20Norm (X : Matrix (Fin d) (Fin m) ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin d ↦ X i ≠ 0).card

/-- Definitional unfolding of `l20Norm`. -/
theorem l20Norm_def (X : Matrix (Fin d) (Fin m) ℝ) [DecidablePred fun i : Fin d ↦ X i ≠ 0] :
    l20Norm X = (Finset.univ.filter fun i : Fin d ↦ X i ≠ 0).card := by
  classical
  unfold l20Norm
  congr 1
  ext i
  simp

/-- Equivalently, `l20Norm X` counts rows `i` whose Euclidean row norm `‖WithLp.toLp 2 (X i)‖` is
nonzero. -/
theorem l20Norm_eq_card_row_norm_ne_zero (X : Matrix (Fin d) (Fin m) ℝ)
    [DecidablePred fun i : Fin d ↦ ‖(WithLp.toLp 2 (X i) : EuclideanSpace ℝ (Fin m))‖ ≠ 0] :
    l20Norm X =
      (Finset.univ.filter fun i : Fin d ↦
        ‖(WithLp.toLp 2 (X i) : EuclideanSpace ℝ (Fin m))‖ ≠ 0).card := by
  classical
  rw [l20Norm_def]
  congr 1
  ext i
  simp

/-- The $\ell_{2,0}$-norm of the zero matrix is `0`. -/
@[simp]
theorem l20Norm_zero : l20Norm (0 : Matrix (Fin d) (Fin m) ℝ) = 0 := by
  classical
  unfold l20Norm
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  exact not_not.mpr rfl

/-- The $\ell_{2,0}$-norm is bounded above by the row count `d`. -/
theorem l20Norm_le (X : Matrix (Fin d) (Fin m) ℝ) : l20Norm X ≤ d := by
  classical
  unfold l20Norm
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-- `l20Norm X = 0` if and only if `X = 0`. -/
@[simp]
theorem l20Norm_eq_zero_iff {X : Matrix (Fin d) (Fin m) ℝ} : l20Norm X = 0 ↔ X = 0 := by
  classical
  unfold l20Norm
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    ext i j
    by_contra hij
    exact h (Finset.mem_univ i) (fun hrow ↦ hij (congrFun hrow j))
  · rintro rfl
    intro i _
    exact not_not.mpr rfl

/-- The row-wise $\ell_{2,0}$-norm never exceeds the entrywise $\ell_0$-norm:
$\|X\|_{2,0} \le \|X\|_0$. -/
theorem l20Norm_le_l0Norm (X : Matrix (Fin d) (Fin m) ℝ) : l20Norm X ≤ l0Norm X := by
  classical
  unfold l20Norm l0Norm
  have hsub :
      (Finset.univ.filter fun i : Fin d ↦ X i ≠ 0) ⊆
        (Finset.univ.filter fun p : Fin d × Fin m ↦ X p.1 p.2 ≠ 0).image Prod.fst := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases Function.ne_iff.mp hi with ⟨j, hij⟩
    exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- The $\ell_{2,p}$-quasi-norm power $\|X\|_{2,p}^p = \sum_{i=1}^d \|X_{i:}\|_2^p$ for $p > 0$. -/
noncomputable def l2pNormPow (p : ℝ) (X : Matrix (Fin d) (Fin m) ℝ) : ℝ :=
  ∑ i : Fin d, ‖(WithLp.toLp 2 (X i) : EuclideanSpace ℝ (Fin m))‖ ^ p

/-- Definitional unfolding of `l2pNormPow`. -/
theorem l2pNormPow_def (p : ℝ) (X : Matrix (Fin d) (Fin m) ℝ) :
    l2pNormPow p X = ∑ i : Fin d, ‖(WithLp.toLp 2 (X i) : EuclideanSpace ℝ (Fin m))‖ ^ p := by
  unfold l2pNormPow; rfl

/-- The $\ell_{2,p}$-norm $\|X\|_{2,p} = \left(\sum_{i=1}^d \|X_{i:}\|_2^p\right)^{1/p}$ for
$p > 0$. -/
noncomputable def l2pNorm (p : ℝ) (X : Matrix (Fin d) (Fin m) ℝ) : ℝ :=
  (l2pNormPow p X) ^ (1 / p)

/-- Definitional unfolding of `l2pNorm`. -/
theorem l2pNorm_def (p : ℝ) (X : Matrix (Fin d) (Fin m) ℝ) :
    l2pNorm p X = (l2pNormPow p X) ^ (1 / p) := by
  unfold l2pNorm; rfl

/-- The $\ell_{2,1}$-norm $\|X\|_{2,1} = \sum_{i=1}^d \|X_{i:}\|_2$. -/
noncomputable def l21Norm (X : Matrix (Fin d) (Fin m) ℝ) : ℝ :=
  ∑ i : Fin d, ‖(WithLp.toLp 2 (X i) : EuclideanSpace ℝ (Fin m))‖

/-- Definitional unfolding of `l21Norm`. -/
theorem l21Norm_def (X : Matrix (Fin d) (Fin m) ℝ) :
    l21Norm X = ∑ i : Fin d, ‖(WithLp.toLp 2 (X i) : EuclideanSpace ℝ (Fin m))‖ := by
  unfold l21Norm; rfl

/-- For $p = 1$, `l2pNorm 1 X` equals `l21Norm X`. -/
theorem l2pNorm_one_eq_l21Norm (X : Matrix (Fin d) (Fin m) ℝ) : l2pNorm 1 X = l21Norm X := by
  simp [l2pNorm, l2pNormPow, l21Norm]

end Norms

section FrobeniusAlgebra

variable {d m n : ℕ}

private lemma trace_transpose_mul_eq_inner (X Y : Matrix (Fin d) (Fin m) ℝ) :
    (Xᵀ * Y).trace = inner ℝ X Y := by
  simpa using (Matrix.frobenius_inner_eq_trace_conjTranspose_mul X Y).symm

/-- Squared Frobenius norm expressed as $\sum_{i,j} X_{ij}^2$. -/
theorem frobenius_norm_sq_eq_sum_sq {α β : Type*} [Fintype α] [Fintype β]
    (X : Matrix α β ℝ) :
    ‖X‖ ^ 2 = ∑ i : α, ∑ j : β, X i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp [sq]

/-- Squared Frobenius norm expressed as $\mathrm{Tr}(X^\top X)$. -/
theorem frobenius_norm_sq_eq_trace_transpose_mul (X : Matrix (Fin d) (Fin m) ℝ) :
    ‖X‖ ^ 2 = (Xᵀ * X).trace := by
  rw [← real_inner_self_eq_norm_sq, trace_transpose_mul_eq_inner]

private lemma frobenius_norm_sq_eq_trace_mul_transpose (X : Matrix (Fin d) (Fin m) ℝ) :
    ‖X‖ ^ 2 = (X * Xᵀ).trace := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul, Matrix.trace_mul_comm]

/-- Polarization / expansion identity for squared Frobenius norm of a sum:
$\|X + H\|_{\mathrm{F}}^2 = \|X\|_{\mathrm{F}}^2 + 2 \mathrm{Tr}(X^\top H) + \|H\|_{\mathrm{F}}^2$.
-/
theorem frobenius_norm_sq_add (X H : Matrix (Fin d) (Fin m) ℝ) :
    ‖X + H‖ ^ 2 = ‖X‖ ^ 2 + 2 * (Xᵀ * H).trace + ‖H‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul (X + H),
    frobenius_norm_sq_eq_trace_transpose_mul X,
    frobenius_norm_sq_eq_trace_transpose_mul H]
  have hmul : (X + H)ᵀ * (X + H) = Xᵀ * X + Xᵀ * H + Hᵀ * X + Hᵀ * H := by
    simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
    abel
  have htr : (Hᵀ * X).trace = (Xᵀ * H).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [hmul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, htr]
  ring

/-- Submultiplicativity bound
$\|A^\top X\|_{\mathrm{F}}^2 \le \|A\|_{\mathrm{F}}^2 \|X\|_{\mathrm{F}}^2$
derived directly by Cauchy–Schwarz on rows and columns. -/
theorem frobenius_norm_sq_transpose_mul_le (A : Matrix (Fin d) (Fin n) ℝ)
    (X : Matrix (Fin d) (Fin m) ℝ) :
    ‖Aᵀ * X‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖X‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
  calc
    ∑ j : Fin n, ∑ k : Fin m, ((Aᵀ * X) j k) ^ 2
      = ∑ j : Fin n, ∑ k : Fin m, (∑ i : Fin d, A i j * X i k) ^ 2 := by
          simp [Matrix.mul_apply]
    _ ≤ ∑ j : Fin n, ∑ k : Fin m, (∑ i : Fin d, A i j ^ 2) * (∑ i : Fin d, X i k ^ 2) := by
          refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
          exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ A i j) (fun i ↦ X i k)
    _ = (∑ j : Fin n, ∑ i : Fin d, A i j ^ 2) * (∑ k : Fin m, ∑ i : Fin d, X i k ^ 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.mul_sum]
    _ = (∑ i : Fin d, ∑ j : Fin n, A i j ^ 2) * (∑ i : Fin d, ∑ k : Fin m, X i k ^ 2) := by
          rw [Finset.sum_comm (f := fun j i ↦ A i j ^ 2),
            Finset.sum_comm (f := fun k i ↦ X i k ^ 2)]

/-- Cauchy–Schwarz bound for the Frobenius trace inner product:
$|\mathrm{Tr}(X^\top Y)| \le \|X\|_{\mathrm{F}} \|Y\|_{\mathrm{F}}$. -/
theorem abs_trace_transpose_mul_le (X Y : Matrix (Fin d) (Fin m) ℝ) :
    |(Xᵀ * Y).trace| ≤ ‖X‖ * ‖Y‖ := by
  rw [trace_transpose_mul_eq_inner]
  exact abs_real_inner_le_norm X Y

end FrobeniusAlgebra

section ConstraintSets

/-- The Stiefel manifold constraint set
$\mathcal{M} = \{X \in \mathbb{R}^{d \times m} \mid X^\top X = I_m\}$,
reusing `Matrix.stiefelMatrixSet`. -/
def stiefelSet (d m : ℕ) : Set (Matrix (Fin d) (Fin m) ℝ) :=
  Matrix.stiefelMatrixSet (Fin d) (Fin m)

/-- Definitional unfolding of `stiefelSet`. -/
theorem stiefelSet_def (d m : ℕ) :
    stiefelSet d m = Matrix.stiefelMatrixSet (Fin d) (Fin m) := by
  unfold stiefelSet; rfl

/-- The entrywise sparsity constraint set
$\mathcal{S} = \{Y \in \mathbb{R}^{d \times m} \mid \|Y\|_0 \le s\}$. -/
def entrySparseSet (d m s : ℕ) : Set (Matrix (Fin d) (Fin m) ℝ) :=
  {Y | l0Norm Y ≤ s}

/-- Definitional unfolding of `entrySparseSet`. -/
theorem entrySparseSet_def (d m s : ℕ) :
    entrySparseSet d m s = {Y | l0Norm Y ≤ s} := by
  unfold entrySparseSet; rfl

/-- The row-wise sparsity constraint set
$\mathcal{R} = \{Z \in \mathbb{R}^{d \times m} \mid \|Z\|_{2,0} \le r\}$. -/
def rowSparseSet (d m r : ℕ) : Set (Matrix (Fin d) (Fin m) ℝ) :=
  {Z | l20Norm Z ≤ r}

/-- Definitional unfolding of `rowSparseSet`. -/
theorem rowSparseSet_def (d m r : ℕ) :
    rowSparseSet d m r = {Z | l20Norm Z ≤ r} := by
  unfold rowSparseSet; rfl

variable {d m : ℕ}

/-- Membership in `stiefelSet d m` is equivalent to $X^\top X = 1$. -/
theorem mem_stiefelSet_iff {X : Matrix (Fin d) (Fin m) ℝ} :
    X ∈ stiefelSet d m ↔ Xᵀ * X = 1 :=
  (Matrix.mem_stiefelMatrixSet_iff).trans Matrix.isOrthonormalCols_iff

/-- Membership in `entrySparseSet d m s` is equivalent to `l0Norm Y ≤ s`. -/
@[simp]
theorem mem_entrySparseSet_iff {s : ℕ} {Y : Matrix (Fin d) (Fin m) ℝ} :
    Y ∈ entrySparseSet d m s ↔ l0Norm Y ≤ s := by
  unfold entrySparseSet; rfl

/-- Membership in `rowSparseSet d m r` is equivalent to `l20Norm Z ≤ r`. -/
@[simp]
theorem mem_rowSparseSet_iff {r : ℕ} {Z : Matrix (Fin d) (Fin m) ℝ} :
    Z ∈ rowSparseSet d m r ↔ l20Norm Z ≤ r := by
  unfold rowSparseSet; rfl

/-- The zero matrix belongs to `entrySparseSet d m s`. -/
theorem zero_mem_entrySparseSet (s : ℕ) :
    (0 : Matrix (Fin d) (Fin m) ℝ) ∈ entrySparseSet d m s := by
  simp

/-- The zero matrix belongs to `rowSparseSet d m r`. -/
theorem zero_mem_rowSparseSet (r : ℕ) :
    (0 : Matrix (Fin d) (Fin m) ℝ) ∈ rowSparseSet d m r := by
  simp

/-- Every matrix in `stiefelSet d m` has squared Frobenius norm equal to `m`. -/
theorem frobenius_norm_sq_of_mem_stiefelSet {X : Matrix (Fin d) (Fin m) ℝ}
    (hX : X ∈ stiefelSet d m) :
    ‖X‖ ^ 2 = (m : ℝ) := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul, mem_stiefelSet_iff.mp hX]
  simp

/-- `stiefelSet d m` is closed in `Matrix (Fin d) (Fin m) ℝ`. -/
theorem isClosed_stiefelSet (d m : ℕ) : IsClosed (stiefelSet d m) :=
  Matrix.isClosed_stiefelMatrixSet (Fin d) (Fin m)

/-- `stiefelSet d m` is compact in `Matrix (Fin d) (Fin m) ℝ`. -/
theorem isCompact_stiefelSet (d m : ℕ) : IsCompact (stiefelSet d m) :=
  Matrix.isCompact_stiefelMatrixSet (Fin d) (Fin m)

/-- `stiefelSet d m` is nonempty if and only if `m ≤ d`. -/
theorem stiefelSet_nonempty_iff (d m : ℕ) : (stiefelSet d m).Nonempty ↔ m ≤ d := by
  simpa [stiefelSet] using Matrix.stiefelMatrixSet_nonempty_iff (Fin d) (Fin m)

/-- `entrySparseSet d m s` is closed in `Matrix (Fin d) (Fin m) ℝ`. -/
theorem isClosed_entrySparseSet (d m s : ℕ) : IsClosed (entrySparseSet d m s) := by
  classical
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro Y hY
  simp only [Set.mem_compl_iff, mem_entrySparseSet_iff, not_le] at hY
  let S : Finset (Fin d × Fin m) := Finset.univ.filter fun p : Fin d × Fin m ↦ Y p.1 p.2 ≠ 0
  have hS_card : s < S.card := hY
  have hS_ne : S.Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt hS_card)
  let δ : ℝ := S.inf' hS_ne fun p ↦ |Y p.1 p.2|
  have hδ : 0 < δ := by
    rw [Finset.lt_inf'_iff]
    intro p hp
    exact abs_pos.mpr (Finset.mem_filter.mp hp).2
  refine Filter.mem_of_superset (Metric.ball_mem_nhds Y hδ) fun Y' hY' ↦ ?_
  simp only [Set.mem_compl_iff, mem_entrySparseSet_iff, not_le]
  have hsub : S ⊆ Finset.univ.filter fun p : Fin d × Fin m ↦ Y' p.1 p.2 ≠ 0 := by
    intro p hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, fun hp0 ↦ ?_⟩
    have hle1 : |Y p.1 p.2| ≤ ‖Y' - Y‖ := by
      have hdiff : |Y' p.1 p.2 - Y p.1 p.2| ≤ ‖Y' - Y‖ :=
        Matrix.norm_apply_le_frobenius_norm (Y' - Y) p.1 p.2
      simpa [hp0] using hdiff
    have hle2 : δ ≤ |Y p.1 p.2| := Finset.inf'_le _ hp
    rw [Metric.mem_ball, dist_eq_norm] at hY'
    linarith
  exact lt_of_lt_of_le hS_card (Finset.card_le_card hsub)

/-- `rowSparseSet d m r` is closed in `Matrix (Fin d) (Fin m) ℝ`. -/
theorem isClosed_rowSparseSet (d m r : ℕ) : IsClosed (rowSparseSet d m r) := by
  classical
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro Z hZ
  simp only [Set.mem_compl_iff, mem_rowSparseSet_iff, not_le] at hZ
  let R : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ Z i ≠ 0
  have hR_card : r < R.card := hZ
  have hR_ne : R.Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt hR_card)
  have hex : ∀ i ∈ R, ∃ j : Fin m, Z i j ≠ 0 := by
    intro i hi
    exact Function.ne_iff.mp (Finset.mem_filter.mp hi).2
  choose witness hwitness using hex
  let δ : ℝ := R.attach.inf' (hR_ne.attach) fun i ↦ |Z i.1 (witness i.1 i.2)|
  have hδ : 0 < δ := by
    rw [Finset.lt_inf'_iff]
    intro i _
    exact abs_pos.mpr (hwitness i.1 i.2)
  refine Filter.mem_of_superset (Metric.ball_mem_nhds Z hδ) fun Z' hZ' ↦ ?_
  simp only [Set.mem_compl_iff, mem_rowSparseSet_iff, not_le]
  have hsub : R ⊆ Finset.univ.filter fun i : Fin d ↦ Z' i ≠ 0 := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun hrow ↦ ?_⟩
    have hj0 : Z' i (witness i hi) = 0 := congrFun hrow (witness i hi)
    have hle1 : |Z i (witness i hi)| ≤ ‖Z' - Z‖ := by
      have hdiff : |Z' i (witness i hi) - Z i (witness i hi)| ≤ ‖Z' - Z‖ :=
        Matrix.norm_apply_le_frobenius_norm (Z' - Z) i (witness i hi)
      simpa [hj0] using hdiff
    have hle2 : δ ≤ |Z i (witness i hi)| :=
      Finset.inf'_le (f := fun q : {x // x ∈ R} ↦ |Z q.1 (witness q.1 q.2)|)
        (Finset.mem_attach R ⟨i, hi⟩)
    rw [Metric.mem_ball, dist_eq_norm] at hZ'
    linarith
  exact lt_of_lt_of_le hR_card (Finset.card_le_card hsub)

end ConstraintSets

section ObjectivesAndGradients

variable {d m n : ℕ}

/-- The PCA / SPCA negative variance trace objective $-\mathrm{Tr}(X^\top A A^\top X)$
from `\eqref{pca}`, `\eqref{fspca-m}`, and `\eqref{dsco}`. -/
noncomputable def pcaObj (A : Matrix (Fin d) (Fin n) ℝ) (X : Matrix (Fin d) (Fin m) ℝ) : ℝ :=
  -(Xᵀ * (A * Aᵀ) * X).trace

/-- Definitional unfolding of `pcaObj`. -/
theorem pcaObj_def (A : Matrix (Fin d) (Fin n) ℝ) (X : Matrix (Fin d) (Fin m) ℝ) :
    pcaObj A X = -(Xᵀ * (A * Aᵀ) * X).trace := by
  unfold pcaObj; rfl

/-- Equivalence of the PCA reconstruction error `\eqref{pca-c}` and the trace objective
`\eqref{pca}` on the Stiefel manifold $\mathcal{M}$: for $X^\top X = I_m$,
$\|A - X X^\top A\|_{\mathrm{F}}^2 = \|A\|_{\mathrm{F}}^2 - \mathrm{Tr}(X^\top A A^\top X)$.
-/
theorem pca_reconstruction_eq_norm_sq_add_pcaObj (A : Matrix (Fin d) (Fin n) ℝ)
    {X : Matrix (Fin d) (Fin m) ℝ} (hX : X ∈ stiefelSet d m) :
    ‖A - X * Xᵀ * A‖ ^ 2 = ‖A‖ ^ 2 + pcaObj A X := by
  have hortho : Xᵀ * X = 1 := mem_stiefelSet_iff.mp hX
  rw [frobenius_norm_sq_eq_trace_transpose_mul (A - X * Xᵀ * A),
    frobenius_norm_sq_eq_trace_transpose_mul A, pcaObj]
  have hmul :
      (A - X * Xᵀ * A)ᵀ * (A - X * Xᵀ * A) =
        Aᵀ * A - Aᵀ * (X * Xᵀ * A) := by
    have h1 : (A - X * Xᵀ * A)ᵀ = Aᵀ - Aᵀ * X * Xᵀ := by
      simp [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [h1]
    calc
      (Aᵀ - Aᵀ * X * Xᵀ) * (A - X * Xᵀ * A)
        = (Aᵀ * A - Aᵀ * (X * Xᵀ * A)) -
            ((Aᵀ * X * Xᵀ) * A - (Aᵀ * X * Xᵀ) * (X * Xᵀ * A)) := by
          simp [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      _ = (Aᵀ * A - Aᵀ * (X * Xᵀ * A)) -
            ((Aᵀ * X * Xᵀ) * A - Aᵀ * X * (Xᵀ * X) * Xᵀ * A) := by
          simp [Matrix.mul_assoc]
      _ = Aᵀ * A - Aᵀ * (X * Xᵀ * A) := by
          rw [hortho]
          simp [Matrix.mul_assoc]
  rw [hmul, Matrix.trace_sub]
  have hcyc : (Aᵀ * (X * Xᵀ * A)).trace = (Xᵀ * (A * Aᵀ) * X).trace := by
    calc
      (Aᵀ * (X * Xᵀ * A)).trace
        = ((Aᵀ * X) * (Xᵀ * A)).trace := by simp [Matrix.mul_assoc]
      _ = ((Xᵀ * A) * (Aᵀ * X)).trace := Matrix.trace_mul_comm _ _
      _ = (Xᵀ * (A * Aᵀ) * X).trace := by simp [Matrix.mul_assoc]
  rw [hcyc]
  ring

/-- Minimizer equivalence between the PCA reconstruction error `\eqref{pca-c}` and the trace
objective `\eqref{pca}` on the Stiefel manifold $\mathcal{M}$ (`PR.tex:189`). -/
theorem isMinOn_pca_reconstruction_iff_isMinOn_pcaObj (A : Matrix (Fin d) (Fin n) ℝ)
    {X : Matrix (Fin d) (Fin m) ℝ} (hX : X ∈ stiefelSet d m) :
    IsMinOn (fun U ↦ ‖A - U * Uᵀ * A‖ ^ 2) (stiefelSet d m) X ↔
      IsMinOn (pcaObj A) (stiefelSet d m) X := by
  refine ⟨fun hmin U hU ↦ ?_, fun hmin U hU ↦ ?_⟩
  · have hle : ‖A - X * Xᵀ * A‖ ^ 2 ≤ ‖A - U * Uᵀ * A‖ ^ 2 := hmin hU
    rw [pca_reconstruction_eq_norm_sq_add_pcaObj A hX,
      pca_reconstruction_eq_norm_sq_add_pcaObj A hU] at hle
    exact le_of_add_le_add_left hle
  · have hle : pcaObj A X ≤ pcaObj A U := hmin hU
    change ‖A - X * Xᵀ * A‖ ^ 2 ≤ ‖A - U * Uᵀ * A‖ ^ 2
    rw [pca_reconstruction_eq_norm_sq_add_pcaObj A hX,
      pca_reconstruction_eq_norm_sq_add_pcaObj A hU]
    exact add_le_add_right hle _

/-- The DSCOFS penalty objective `\eqref{dsco-2}` / `\eqref{fxyz}`:
$f(X, Y, Z) = -\mathrm{Tr}(X^\top A A^\top X) + \mu_1 \|X - Y\|_{\mathrm{F}}^2 +
\mu_2 \|X - Z\|_{\mathrm{F}}^2$. -/
noncomputable def dscofsPenaltyObj (A : Matrix (Fin d) (Fin n) ℝ) (μ₁ μ₂ : ℝ)
    (X Y Z : Matrix (Fin d) (Fin m) ℝ) : ℝ :=
  pcaObj A X + μ₁ * ‖X - Y‖ ^ 2 + μ₂ * ‖X - Z‖ ^ 2

/-- Definitional unfolding of `dscofsPenaltyObj`. -/
theorem dscofsPenaltyObj_def (A : Matrix (Fin d) (Fin n) ℝ) (μ₁ μ₂ : ℝ)
    (X Y Z : Matrix (Fin d) (Fin m) ℝ) :
    dscofsPenaltyObj A μ₁ μ₂ X Y Z = pcaObj A X + μ₁ * ‖X - Y‖ ^ 2 + μ₂ * ‖X - Z‖ ^ 2 := by
  unfold dscofsPenaltyObj; rfl

/-- On the diagonal $Y = X$ and $Z = X$, the penalty objective `dscofsPenaltyObj`
equals `pcaObj`. -/
@[simp]
theorem dscofsPenaltyObj_self (A : Matrix (Fin d) (Fin n) ℝ) (μ₁ μ₂ : ℝ)
    (X : Matrix (Fin d) (Fin m) ℝ) :
    dscofsPenaltyObj A μ₁ μ₂ X X X = pcaObj A X := by
  simp [dscofsPenaltyObj]

/-- Equivalence between the constrained formulation `\eqref{dsco}` and the variable-splitting
formulation `\eqref{dsco-1}`: $(X, X, X)$ is feasible for `\eqref{dsco-1}` if and only if
$X$ is feasible for `\eqref{dsco}`, with identical objective values. -/
theorem dsco_feasible_iff_splitting (s r : ℕ) (X : Matrix (Fin d) (Fin m) ℝ) :
    (X ∈ stiefelSet d m ∧ l20Norm X ≤ r ∧ l0Norm X ≤ s) ↔
      (X ∈ stiefelSet d m ∧ X ∈ entrySparseSet d m s ∧ X ∈ rowSparseSet d m r) := by
  simp only [mem_entrySparseSet_iff, mem_rowSparseSet_iff]
  tauto

/-- Uniform lower bound on `pcaObj A X` for $X \in \mathcal{M}$:
$-(m : ℝ) * \|A\|_{\mathrm{F}}^2 \le -\mathrm{Tr}(X^\top A A^\top X)$. -/
theorem neg_card_mul_norm_sq_le_pcaObj (A : Matrix (Fin d) (Fin n) ℝ)
    {X : Matrix (Fin d) (Fin m) ℝ} (hX : X ∈ stiefelSet d m) :
    -(m : ℝ) * ‖A‖ ^ 2 ≤ pcaObj A X := by
  rw [pcaObj]
  have htr : (Xᵀ * (A * Aᵀ) * X).trace = ‖Aᵀ * X‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul]
    simp [Matrix.mul_assoc]
  rw [htr]
  have hle := (frobenius_norm_sq_transpose_mul_le A X).trans_eq
    (by rw [frobenius_norm_sq_of_mem_stiefelSet hX, mul_comm])
  linarith

/-- Uniform lower bound on `dscofsPenaltyObj A μ₁ μ₂ X Y Z` when $X \in \mathcal{M}$ and
$\mu_1, \mu_2 \ge 0$. -/
theorem neg_card_mul_norm_sq_le_dscofsPenaltyObj (A : Matrix (Fin d) (Fin n) ℝ)
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂)
    {X : Matrix (Fin d) (Fin m) ℝ} (hX : X ∈ stiefelSet d m)
    (Y Z : Matrix (Fin d) (Fin m) ℝ) :
    -(m : ℝ) * ‖A‖ ^ 2 ≤ dscofsPenaltyObj A μ₁ μ₂ X Y Z := by
  unfold dscofsPenaltyObj
  have hpca := neg_card_mul_norm_sq_le_pcaObj A hX
  have h1 : 0 ≤ μ₁ * ‖X - Y‖ ^ 2 := by positivity
  have h2 : 0 ≤ μ₂ * ‖X - Z‖ ^ 2 := by positivity
  linarith

/-- Ambient continuous dual space on a seminormed real vector space `E`, keeping the normed
topology, addition, and scalar action aligned with `HasFDerivAt` and `VariationalAnalysis`. -/
abbrev FrobeniusDualSpace (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] : Type _ :=
  E →L[ℝ] ℝ

private noncomputable def mkFrobDual {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (toFun : E → ℝ) (map_add' : ∀ x y, toFun (x + y) = toFun x + toFun y)
    (map_smul' : ∀ (c : ℝ) (x : E), toFun (c • x) = c * toFun x)
    (C : ℝ) (hC : ∀ x, ‖toFun x‖ ≤ C * ‖x‖) : FrobeniusDualSpace E :=
  LinearMap.mkContinuous
    { toFun := toFun
      map_add' := map_add'
      map_smul' := map_smul' }
    C hC

private lemma mkFrobDual_apply {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (toFun : E → ℝ) (map_add' : ∀ x y, toFun (x + y) = toFun x + toFun y)
    (map_smul' : ∀ (c : ℝ) (x : E), toFun (c • x) = c * toFun x)
    (C : ℝ) (hC : ∀ x, ‖toFun x‖ ≤ C * ‖x‖) (x : E) :
    mkFrobDual toFun map_add' map_smul' C hC x = toFun x := rfl

private lemma mkFrobDual_norm_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (toFun : E → ℝ) (map_add' : ∀ x y, toFun (x + y) = toFun x + toFun y)
    (map_smul' : ∀ (c : ℝ) (x : E), toFun (c • x) = c * toFun x)
    (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ x, ‖toFun x‖ ≤ C * ‖x‖) :
    ‖mkFrobDual toFun map_add' map_smul' C hC‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC0 hC

/-- Continuous linear functional `H ↦ Tr(Gᵀ * H)` representing the Frobenius dual of a matrix
`G : Matrix (Fin d) (Fin m) ℝ`, typed with Frobenius normed instances for direct compatibility
with `HasFDerivAt` and `VariationalAnalysis`. -/
noncomputable def frobeniusDual (G : Matrix (Fin d) (Fin m) ℝ) :
    FrobeniusDualSpace (Matrix (Fin d) (Fin m) ℝ) :=
  mkFrobDual (fun H ↦ (Gᵀ * H).trace)
    (fun H₁ H₂ ↦ by
      change (Gᵀ * (H₁ + H₂)).trace = (Gᵀ * H₁).trace + (Gᵀ * H₂).trace
      simp [Matrix.mul_add, Matrix.trace_add])
    (fun c H ↦ by
      change (Gᵀ * (c • H)).trace = c * (Gᵀ * H).trace
      simp [Matrix.mul_smul, Matrix.trace_smul])
    ‖G‖
    (fun H ↦ by rw [Real.norm_eq_abs]; exact abs_trace_transpose_mul_le G H)

/-- Evaluation of `frobeniusDual G` on `H`. -/
@[simp]
theorem frobeniusDual_apply (G H : Matrix (Fin d) (Fin m) ℝ) :
    frobeniusDual G H = (Gᵀ * H).trace := by
  unfold frobeniusDual
  exact mkFrobDual_apply _ _ _ _ _ H

/-- `frobeniusDual 0` is `0`. -/
@[simp]
theorem frobeniusDual_zero :
    frobeniusDual (0 : Matrix (Fin d) (Fin m) ℝ) = 0 := by
  ext H
  simp

/-- `frobeniusDual` is additive in `G`. -/
theorem frobeniusDual_add (G₁ G₂ : Matrix (Fin d) (Fin m) ℝ) :
    frobeniusDual (G₁ + G₂) = frobeniusDual G₁ + frobeniusDual G₂ := by
  ext H
  simp [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]

/-- `frobeniusDual` is homogeneous in `G`. -/
theorem frobeniusDual_smul (c : ℝ) (G : Matrix (Fin d) (Fin m) ℝ) :
    frobeniusDual (c • G) = c • frobeniusDual G := by
  ext H
  simp [Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul]

/-- Operator norm bound `‖frobeniusDual G‖ ≤ ‖G‖` under the Frobenius operator norm. -/
theorem norm_frobeniusDual_le (G : Matrix (Fin d) (Fin m) ℝ) :
    ‖frobeniusDual G‖ ≤ ‖G‖ := by
  unfold frobeniusDual
  exact mkFrobDual_norm_le _ _ _ _ (norm_nonneg G) _

/-- Partial gradient $\frac{\partial f}{\partial X}(X, Y, Z) =
-2(A A^\top X - \mu_1(X - Y) - \mu_2(X - Z))$ from `\eqref{fgra}`. -/
noncomputable def gradX (A : Matrix (Fin d) (Fin n) ℝ) (μ₁ μ₂ : ℝ)
    (X Y Z : Matrix (Fin d) (Fin m) ℝ) : Matrix (Fin d) (Fin m) ℝ :=
  (-2 : ℝ) • (A * Aᵀ * X - μ₁ • (X - Y) - μ₂ • (X - Z))

/-- Definitional unfolding of `gradX`. -/
theorem gradX_def (A : Matrix (Fin d) (Fin n) ℝ) (μ₁ μ₂ : ℝ)
    (X Y Z : Matrix (Fin d) (Fin m) ℝ) :
    gradX A μ₁ μ₂ X Y Z = (-2 : ℝ) • (A * Aᵀ * X - μ₁ • (X - Y) - μ₂ • (X - Z)) := by
  unfold gradX; rfl

/-- Partial gradient $\frac{\partial f}{\partial Y}(X, Y, Z) = 2\mu_1(Y - X)$
from `\eqref{fgra}`. -/
noncomputable def gradY (μ₁ : ℝ) (X Y : Matrix (Fin d) (Fin m) ℝ) : Matrix (Fin d) (Fin m) ℝ :=
  (2 * μ₁) • (Y - X)

/-- Definitional unfolding of `gradY`. -/
theorem gradY_def (μ₁ : ℝ) (X Y : Matrix (Fin d) (Fin m) ℝ) :
    gradY μ₁ X Y = (2 * μ₁) • (Y - X) := by
  unfold gradY; rfl

/-- Partial gradient $\frac{\partial f}{\partial Z}(X, Y, Z) = 2\mu_2(Z - X)$
from `\eqref{fgra}`. -/
noncomputable def gradZ (μ₂ : ℝ) (X Z : Matrix (Fin d) (Fin m) ℝ) : Matrix (Fin d) (Fin m) ℝ :=
  (2 * μ₂) • (Z - X)

/-- Definitional unfolding of `gradZ`. -/
theorem gradZ_def (μ₂ : ℝ) (X Z : Matrix (Fin d) (Fin m) ℝ) :
    gradZ μ₂ X Z = (2 * μ₂) • (Z - X) := by
  unfold gradZ; rfl

/-- Fréchet derivative of $X \mapsto -\mathrm{Tr}(X^\top A A^\top X)$ at $X$. -/
theorem hasFDerivAt_pcaObj (A : Matrix (Fin d) (Fin n) ℝ) (X : Matrix (Fin d) (Fin m) ℝ) :
    HasFDerivAt (pcaObj A) (frobeniusDual ((-2 : ℝ) • (A * Aᵀ * X))) X := by
  have hexp : ∀ X' : Matrix (Fin d) (Fin m) ℝ,
      pcaObj A X' - pcaObj A X - frobeniusDual ((-2 : ℝ) • (A * Aᵀ * X)) (X' - X) =
        pcaObj A (X' - X) := fun X' ↦ by
    have hX' : X' = X + (X' - X) := (add_sub_cancel X X').symm
    conv_lhs => rw [hX']
    simp only [pcaObj, frobeniusDual_apply, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add,
      Matrix.trace_add, Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have hsym : ((X' - X)ᵀ * (A * Aᵀ) * X).trace = ((A * Aᵀ * X)ᵀ * (X' - X)).trace := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.mul_assoc]
      simp [Matrix.mul_assoc]
    have hassoc : (Xᵀ * (A * Aᵀ) * (X' - X)).trace = ((A * Aᵀ * X)ᵀ * (X' - X)).trace := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hsym, hassoc, add_sub_cancel_left]
    ring
  have hbigO :
      (fun X' : Matrix (Fin d) (Fin m) ℝ ↦
        pcaObj A X' - pcaObj A X - frobeniusDual ((-2 : ℝ) • (A * Aᵀ * X)) (X' - X)) =O[nhds X]
        fun X' ↦ ‖X' - X‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound (‖A‖ ^ 2) (Filter.Eventually.of_forall fun X' ↦ ?_)
    have heq :
        pcaObj A X' - pcaObj A X -
            (frobeniusDual ((-2 : ℝ) • (A * Aᵀ * X))) (X' - X) =
          pcaObj A (X' - X) := hexp X'
    rw [heq, Real.norm_eq_abs, pcaObj, abs_neg]
    have htr : ((X' - X)ᵀ * (A * Aᵀ) * (X' - X)).trace = ‖Aᵀ * (X' - X)‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_trace_transpose_mul]
      simp [Matrix.mul_assoc]
    rw [htr, abs_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    exact frobenius_norm_sq_transpose_mul_le A (X' - X)
  exact HasFDerivAt.of_isLittleO
    (hbigO.trans_isLittleO (Asymptotics.isLittleO_pow_sub_sub X (by norm_num)))

/-- Fréchet derivative of $X \mapsto \|X - C\|_{\mathrm{F}}^2$ at $X$. -/
theorem hasFDerivAt_frobenius_norm_sq_sub_right (C X : Matrix (Fin d) (Fin m) ℝ) :
    HasFDerivAt (fun U ↦ ‖U - C‖ ^ 2) (frobeniusDual ((2 : ℝ) • (X - C))) X := by
  have hexp : ∀ X' : Matrix (Fin d) (Fin m) ℝ,
      ‖X' - C‖ ^ 2 - ‖X - C‖ ^ 2 - frobeniusDual ((2 : ℝ) • (X - C)) (X' - X) =
        ‖X' - X‖ ^ 2 := fun X' ↦ by
    have h1 : X' - C = (X - C) + (X' - X) := by abel
    rw [h1, frobenius_norm_sq_add (X - C) (X' - X), frobeniusDual_apply, Matrix.transpose_smul,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    ring
  have hbigO :
      (fun X' : Matrix (Fin d) (Fin m) ℝ ↦
        ‖X' - C‖ ^ 2 - ‖X - C‖ ^ 2 - frobeniusDual ((2 : ℝ) • (X - C)) (X' - X)) =O[nhds X]
        fun X' ↦ ‖X' - X‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun X' ↦ ?_)
    have heq :
        ‖X' - C‖ ^ 2 - ‖X - C‖ ^ 2 - (frobeniusDual ((2 : ℝ) • (X - C))) (X' - X) =
          ‖X' - X‖ ^ 2 := hexp X'
    rw [heq, one_mul]
  exact HasFDerivAt.of_isLittleO
    (hbigO.trans_isLittleO (Asymptotics.isLittleO_pow_sub_sub X (by norm_num)))

/-- Fréchet derivative of $Y \mapsto \|C - Y\|_{\mathrm{F}}^2$ at $Y$. -/
theorem hasFDerivAt_frobenius_norm_sq_sub_left (C Y : Matrix (Fin d) (Fin m) ℝ) :
    HasFDerivAt (fun V ↦ ‖C - V‖ ^ 2) (frobeniusDual ((2 : ℝ) • (Y - C))) Y := by
  have hfun : (fun V ↦ ‖C - V‖ ^ 2) = (fun V ↦ ‖V - C‖ ^ 2) := by
    ext V
    rw [norm_sub_rev]
  rw [hfun]
  exact hasFDerivAt_frobenius_norm_sq_sub_right C Y

/-- Partial Fréchet derivative of `dscofsPenaltyObj` with respect to `X` equals `gradX`. -/
theorem hasFDerivAt_dscofsPenaltyObj_X (A : Matrix (Fin d) (Fin n) ℝ) (μ₁ μ₂ : ℝ)
    (X Y Z : Matrix (Fin d) (Fin m) ℝ) :
    HasFDerivAt (fun U ↦ dscofsPenaltyObj A μ₁ μ₂ U Y Z)
      (frobeniusDual (gradX A μ₁ μ₂ X Y Z)) X := by
  have h1 := hasFDerivAt_pcaObj A X
  have h2 := (hasFDerivAt_frobenius_norm_sq_sub_right Y X).const_mul μ₁
  have h3 := (hasFDerivAt_frobenius_norm_sq_sub_right Z X).const_mul μ₂
  refine ((h1.add h2).add h3).congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  change (frobeniusDual ((-2 : ℝ) • (A * Aᵀ * X)) + μ₁ • frobeniusDual ((2 : ℝ) • (X - Y)) +
      μ₂ • frobeniusDual ((2 : ℝ) • (X - Z))) H =
    frobeniusDual (gradX A μ₁ μ₂ X Y Z) H
  simp only [add_apply, smul_apply, smul_eq_mul, gradX, frobeniusDual_apply, sub_eq_add_neg,
    smul_add, smul_neg, Matrix.transpose_add, Matrix.transpose_neg, Matrix.transpose_smul,
    Matrix.add_mul, Matrix.neg_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_neg,
    Matrix.trace_smul]
  ring

/-- Partial Fréchet derivative of `dscofsPenaltyObj` with respect to `Y` equals `gradY`. -/
theorem hasFDerivAt_dscofsPenaltyObj_Y (A : Matrix (Fin d) (Fin n) ℝ) (μ₁ μ₂ : ℝ)
    (X Y Z : Matrix (Fin d) (Fin m) ℝ) :
    HasFDerivAt (fun V ↦ dscofsPenaltyObj A μ₁ μ₂ X V Z)
      (frobeniusDual (gradY μ₁ X Y)) Y := by
  have h1 : HasFDerivAt (fun _ : Matrix (Fin d) (Fin m) ℝ ↦ pcaObj A X) 0 Y :=
    hasFDerivAt_const (𝕜 := ℝ) (pcaObj A X) Y
  have h2 := (hasFDerivAt_frobenius_norm_sq_sub_left X Y).const_mul μ₁
  have h3 : HasFDerivAt (fun _ : Matrix (Fin d) (Fin m) ℝ ↦ μ₂ * ‖X - Z‖ ^ 2) 0 Y :=
    hasFDerivAt_const (𝕜 := ℝ) (μ₂ * ‖X - Z‖ ^ 2) Y
  refine ((h1.add h2).add h3).congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  change ((0 + μ₁ • frobeniusDual ((2 : ℝ) • (Y - X))) + 0) H =
    frobeniusDual (gradY μ₁ X Y) H
  simp only [add_apply, zero_apply, smul_apply, smul_eq_mul, gradY, frobeniusDual_apply,
    Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul]
  ring

/-- Partial Fréchet derivative of `dscofsPenaltyObj` with respect to `Z` equals `gradZ`. -/
theorem hasFDerivAt_dscofsPenaltyObj_Z (A : Matrix (Fin d) (Fin n) ℝ) (μ₁ μ₂ : ℝ)
    (X Y Z : Matrix (Fin d) (Fin m) ℝ) :
    HasFDerivAt (fun W ↦ dscofsPenaltyObj A μ₁ μ₂ X Y W)
      (frobeniusDual (gradZ μ₂ X Z)) Z := by
  have h1 : HasFDerivAt (fun _ : Matrix (Fin d) (Fin m) ℝ ↦ pcaObj A X + μ₁ * ‖X - Y‖ ^ 2) 0 Z :=
    hasFDerivAt_const (𝕜 := ℝ) (pcaObj A X + μ₁ * ‖X - Y‖ ^ 2) Z
  have h2 := (hasFDerivAt_frobenius_norm_sq_sub_left X Z).const_mul μ₂
  refine (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  change (0 + μ₂ • frobeniusDual ((2 : ℝ) • (Z - X))) H =
    frobeniusDual (gradZ μ₂ X Z) H
  simp only [add_apply, zero_apply, smul_apply, smul_eq_mul, gradZ, frobeniusDual_apply,
    Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul]
  ring

end ObjectivesAndGradients

section EvaluationMetrics

/-- Relative objective stopping criterion (`\eqref{stop-dsco}`, `PR.tex:574`):
$\frac{|f(X^{k+1}, Y^{k+1}, Z^{k+1}) - f(X^k, Y^k, Z^k)|}{1 + |f(X^k, Y^k, Z^k)|} \le \varepsilon$
(with $\varepsilon = 10^{-3}$ in Section 4.1.3). -/
def dscofsStopCriterion (fCur fNext tol : ℝ) : Prop :=
  |fNext - fCur| / (1 + |fCur|) ≤ tol

/-- Definitional unfolding of `dscofsStopCriterion`. -/
theorem dscofsStopCriterion_def (fCur fNext tol : ℝ) :
    dscofsStopCriterion fCur fNext tol = (|fNext - fCur| / (1 + |fCur|) ≤ tol) := by
  unfold dscofsStopCriterion; rfl

/-- Shannon entropy $H(P) = -\sum_{c} p(c) \log p(c)$ of an empirical label vector `P : Fin n → L`
(with $0 \log 0 = 0$ via Mathlib's `Real.log 0 = 0`, guarded to `0` when $n = 0$). -/
noncomputable def labelEntropy {L : Type*} [Fintype L] [DecidableEq L] {n : ℕ}
    (labels : Fin n → L) : ℝ :=
  if n = 0 then 0 else
    -∑ c : L,
      let p : ℝ := ((Finset.univ.filter fun i : Fin n ↦ labels i = c).card : ℝ) / (n : ℝ)
      p * Real.log p

/-- Mutual information $I(P, Q) = \sum_{a, b} p(a, b) \log \frac{p(a, b)}{p(a) p(b)}$ of two
empirical label vectors `P : Fin n → L₁` and `Q : Fin n → L₂` (guarded to `0` when $n = 0$). -/
noncomputable def labelMutualInfo {L₁ L₂ : Type*} [Fintype L₁] [Fintype L₂]
    [DecidableEq L₁] [DecidableEq L₂] {n : ℕ}
    (pred : Fin n → L₁) (truth : Fin n → L₂) : ℝ :=
  if n = 0 then 0 else
    ∑ a : L₁, ∑ b : L₂,
      let pab : ℝ :=
        ((Finset.univ.filter fun i : Fin n ↦ pred i = a ∧ truth i = b).card : ℝ) / (n : ℝ)
      let pa : ℝ := ((Finset.univ.filter fun i : Fin n ↦ pred i = a).card : ℝ) / (n : ℝ)
      let pb : ℝ := ((Finset.univ.filter fun i : Fin n ↦ truth i = b).card : ℝ) / (n : ℝ)
      pab * Real.log (pab / (pa * pb))

/-- Normalized Mutual Information (`\eqref{nmi}`, `PR.tex:600`):
$\mathrm{NMI} = \frac{I(P, Q)}{\sqrt{H(P) H(Q)}}$ (guarded to `0` when the denominator vanishes). -/
noncomputable def normalizedMutualInfo {L₁ L₂ : Type*} [Fintype L₁] [Fintype L₂]
    [DecidableEq L₁] [DecidableEq L₂] {n : ℕ}
    (pred : Fin n → L₁) (truth : Fin n → L₂) : ℝ :=
  let denom := Real.sqrt (labelEntropy pred * labelEntropy truth)
  if denom = 0 then 0 else labelMutualInfo pred truth / denom

/-- Definitional unfolding of `normalizedMutualInfo`. -/
theorem normalizedMutualInfo_def {L₁ L₂ : Type*} [Fintype L₁] [Fintype L₂]
    [DecidableEq L₁] [DecidableEq L₂] {n : ℕ}
    (pred : Fin n → L₁) (truth : Fin n → L₂) :
    normalizedMutualInfo pred truth =
      let denom := Real.sqrt (labelEntropy pred * labelEntropy truth)
      if denom = 0 then 0 else labelMutualInfo pred truth / denom := by
  unfold normalizedMutualInfo; rfl

/-- Feature Similarity Rate (`\eqref{fsr}`, `PR.tex:1149`):
$\mathrm{FSR} = \frac{1}{n}\mathrm{card}(T_{\mathrm{DSCOFS}} \cap T_{2,0})$ for $n > 0$ selected
features, guarded to `0` when $n = 0$. -/
noncomputable def featureSimilarityRate {α : Type*} [DecidableEq α]
    (T_dscofs T_20 : Finset α) (n : ℕ) : ℝ :=
  if n = 0 then 0 else ((T_dscofs ∩ T_20).card : ℝ) / (n : ℝ)

/-- Definitional unfolding of `featureSimilarityRate`. -/
theorem featureSimilarityRate_def {α : Type*} [DecidableEq α]
    (T_dscofs T_20 : Finset α) (n : ℕ) :
    featureSimilarityRate T_dscofs T_20 n =
      if n = 0 then 0 else ((T_dscofs ∩ T_20).card : ℝ) / (n : ℝ) := by
  unfold featureSimilarityRate; rfl

/-- Clustering accuracy (`\eqref{acc}`, `PR.tex:591`):
$\mathrm{ACC} = \frac{1}{n}\sum_{i=1}^n \delta(\phi(i), \varphi(i))$ for $n > 0$ samples, guarded
to `0` when $n = 0$. -/
noncomputable def clusteringAccuracy {L : Type*} [DecidableEq L] {n : ℕ}
    (pred truth : Fin n → L) : ℝ :=
  if n = 0 then 0 else
    ((Finset.univ.filter fun i : Fin n ↦ pred i = truth i).card : ℝ) / (n : ℝ)

/-- Definitional unfolding of `clusteringAccuracy`. -/
theorem clusteringAccuracy_def {L : Type*} [DecidableEq L] {n : ℕ}
    (pred truth : Fin n → L) :
    clusteringAccuracy pred truth =
      if n = 0 then 0 else
        ((Finset.univ.filter fun i : Fin n ↦ pred i = truth i).card : ℝ) / (n : ℝ) := by
  unfold clusteringAccuracy; rfl

/-- `featureSimilarityRate` lies in `[0, 1]` whenever `T_dscofs.card ≤ n`. -/
theorem featureSimilarityRate_mem_Icc {α : Type*} [DecidableEq α]
    {T_dscofs T_20 : Finset α} {n : ℕ} (hcard : T_dscofs.card ≤ n) :
    featureSimilarityRate T_dscofs T_20 n ∈ Set.Icc (0 : ℝ) 1 := by
  unfold featureSimilarityRate
  split_ifs with hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hn_pos]
    exact Nat.cast_le.mpr ((Finset.card_le_card Finset.inter_subset_left).trans hcard)

/-- `clusteringAccuracy` always lies in `[0, 1]`. -/
theorem clusteringAccuracy_mem_Icc {L : Type*} [DecidableEq L] {n : ℕ}
    (pred truth : Fin n → L) :
    clusteringAccuracy pred truth ∈ Set.Icc (0 : ℝ) 1 := by
  unfold clusteringAccuracy
  split_ifs with hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hn_pos]
    exact Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans_eq (by simp))

/-- Empirical Shannon entropy `labelEntropy labels` is nonnegative (`PR.tex:600`). -/
theorem labelEntropy_nonneg {L : Type*} [Fintype L] [DecidableEq L] {n : ℕ}
    (labels : Fin n → L) :
    0 ≤ labelEntropy labels := by
  unfold labelEntropy
  split_ifs with hn
  · exact le_rfl
  · rw [neg_nonneg]
    refine Finset.sum_nonpos fun c _ ↦ ?_
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hp0 :
        0 ≤ ((Finset.univ.filter fun i : Fin n ↦ labels i = c).card : ℝ) / (n : ℝ) := by
      positivity
    have hp1 :
        ((Finset.univ.filter fun i : Fin n ↦ labels i = c).card : ℝ) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]
      exact Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans_eq (by simp))
    exact mul_nonpos_of_nonneg_of_nonpos hp0 (Real.log_nonpos hp0 hp1)

end EvaluationMetrics

end Papers.arxiv_2501_00726

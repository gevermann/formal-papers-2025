module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernesto Araya, Hemant Tyagi, "Matching
   correlated VAR time series", arXiv:2511.18553, https://arxiv.org/abs/2511.18553. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ernesto Araya and Hemant Tyagi,
"Matching correlated VAR time series", arXiv:2511.18553 (staged 2026-06-14 source),
https://arxiv.org/abs/2511.18553. Original paper copyright (c) 2026 Ernesto Araya and
Hemant Tyagi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of the CC BY 4.0 legal code at
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2511.18553/README.md.
-/

public import Mathlib.Analysis.Convex.Birkhoff
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.LinearAlgebra.Matrix.SuperdiagonalShift

/-!
# Foundations and Model Definitions for Matching Correlated VAR Time Series

This module defines the algebraic, probabilistic, statistical, and convex-relaxation objects
underlying the correlated order-1 vector autoregressive model (`CVAR(1)`) and its maximum
likelihood and linear assignment estimators.

## Main declarations

* `Papers.«arxiv-2511.18553».colVec`, `Papers.«arxiv-2511.18553».trajMatrix`: column-vector and
  trajectory-matrix representations between `Fin T → EuclideanSpace ℝ (Fin d)` and
  `Matrix (Fin d) (Fin T) ℝ`, with Frobenius norm and inner product decompositions.
* `Papers.«arxiv-2511.18553».shiftMat`: the `T × T` superdiagonal shift matrix.
* `Papers.«arxiv-2511.18553».permMat`, `Papers.«arxiv-2511.18553».permMatSet`:
  permutation matrices and their range, with group, orthogonality, injectivity, and
  column-permutation identities.
* `Papers.«arxiv-2511.18553».varTrajectory`, `Papers.«arxiv-2511.18553».NoiseSpace`,
  `Papers.«arxiv-2511.18553».cvarNoiseMeasure`, `Papers.«arxiv-2511.18553».cvarPrimeTraj`,
  `Papers.«arxiv-2511.18553».cvarSharpTraj`, `Papers.«arxiv-2511.18553».cvarObsMap`,
  `Papers.«arxiv-2511.18553».cvarMeasure`, `Papers.«arxiv-2511.18553».IsCVARData`:
  the `VAR(1)` causal convolution, canonical standard Gaussian product noise space, `CVAR(1)`
  trajectories, pushforward observation law, and abstract `HasLaw` predicate, together with the
  `A^* = 0` reduction and noiseless `σ = 0` almost-sure injectivity and permutation uniqueness.
* `Papers.«arxiv-2511.18553».similarityMat`, `Papers.«arxiv-2511.18553».IsLAEstimator`,
  `Papers.«arxiv-2511.18553».laEstimator`, `Papers.«arxiv-2511.18553».measurable_laEstimator`:
  similarity matrix, linear assignment optimality predicate, and canonical Borel-measurable
  tie-breaking estimator.
* `Papers.«arxiv-2511.18553».mismatchSet`, `Papers.«arxiv-2511.18553».recoveryFraction`,
  `Papers.«arxiv-2511.18553».mseMat`:
  Hamming mismatch set, permutation recovery fraction, and matrix mean squared error.
* `Papers.«arxiv-2511.18553».hyperplaneConstraint`, `Papers.«arxiv-2511.18553».simplexConstraint`,
  `Papers.«arxiv-2511.18553».birkhoffConstraint`:
  convex relaxations of the permutation matrices, their inclusion chain, convexity, and
  Birkhoff–von Neumann characterization.

## Source correspondence

* `introduction.tex`:
  * Section `\label{subsec:corr_var_model}`: `varTrajectory`, `NoiseSpace`, `cvarNoiseMeasure`,
    `cvarPrimeTraj`, `cvarSharpTraj`, `cvarObsMap`, `cvarMeasure`, `IsCVARData`.
  * Section 1.1 Remarks 1–2: `varTrajectory_zero`, `cvarPrimeTraj_zero`,
    `measure_varTrajectory_eq_self_eq_zero`, `ae_injective_varTrajectory`,
    `ae_unique_perm_cvarSharpTraj_zero`.
* `problem_setup.tex`:
  * `\label{sec:MLE_pi}` (`\label{eq:MLE_2_sigma_known_mat}`): `colVec`, `trajMatrix`, `shiftMat`,
    `permMat`, `permMatSet`, `trajMatrix_varTrajectory_sub_mul_shiftMat`, `colVec_mul_permMat`.
  * `\label{sec:LA}` (`\label{eq:LA_pi}`, `\label{thm:main_upper_bound}`): `similarityMat`,
    `IsLAEstimator`, `laEstimator`, `mismatchSet`.
* `algorithms.tex`:
  * `\label{eq:relaxed_general}`: `hyperplaneConstraint`, `simplexConstraint`,
    `birkhoffConstraint`, `convexHull_permMatSet_eq_birkhoffConstraint`.
* `experiments.tex`:
  * Error metrics: `recoveryFraction`, `recoveryFraction_permMat`, `mseMat`.

-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2511_18553

/-- Second-countability of finite real matrices, scoped to `Papers.«arxiv-2511.18553»` so
product matrix spaces automatically acquire `BorelSpace` and `OpensMeasurableSpace`. -/
scoped instance instSecondCountableTopologyMatrix {m n R : Type*} [Finite m] [Finite n]
    [TopologicalSpace R] [SecondCountableTopology R] :
    SecondCountableTopology (Matrix m n R) :=
  inferInstanceAs (SecondCountableTopology (m → n → R))

/-! ### 1. Vector, data-matrix, shift-matrix, and permutation-matrix representations -/

section VectorMatrix

/-- The `t`-th column of `X : Matrix (Fin d) (Fin T) ℝ`, as a vector in
`EuclideanSpace ℝ (Fin d)`. -/
def colVec {d T : ℕ} (X : Matrix (Fin d) (Fin T) ℝ) (t : Fin T) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ X i t

/-- Definitional expansion of `colVec`. -/
lemma colVec_def {d T : ℕ} (X : Matrix (Fin d) (Fin T) ℝ) (t : Fin T) :
    colVec X t = WithLp.toLp 2 fun i ↦ X i t := rfl
/-- Entrywise evaluation of `colVec X t`. -/
@[simp, grind =] lemma colVec_apply {d T : ℕ} (X : Matrix (Fin d) (Fin T) ℝ) (t : Fin T)
    (i : Fin d) : colVec X t i = X i t := rfl

/-- The data matrix `Matrix (Fin d) (Fin T) ℝ` whose `t`-th column is `x t`. -/
def trajMatrix {d T : ℕ} (x : Fin T → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin T) ℝ :=
  Matrix.of fun i t ↦ x t i
/-- Definitional expansion of `trajMatrix`. -/
lemma trajMatrix_def {d T : ℕ} (x : Fin T → EuclideanSpace ℝ (Fin d)) :
    trajMatrix x = Matrix.of fun i t ↦ x t i := rfl
/-- Entrywise evaluation of `trajMatrix x`. -/
@[simp, grind =] lemma trajMatrix_apply {d T : ℕ} (x : Fin T → EuclideanSpace ℝ (Fin d))
    (i : Fin d) (t : Fin T) : trajMatrix x i t = x t i := rfl

/-- Extracting column `t` from `trajMatrix x` recovers `x t`. -/
@[simp, grind =] lemma colVec_trajMatrix {d T : ℕ} (x : Fin T → EuclideanSpace ℝ (Fin d))
    (t : Fin T) : colVec (trajMatrix x) t = x t := by ext i; simp
/-- Forming `trajMatrix` from the columns `colVec X` recovers `X`. -/
@[simp, grind =] lemma trajMatrix_colVec {d T : ℕ} (X : Matrix (Fin d) (Fin T) ℝ) :
    trajMatrix (colVec X) = X := by ext i t; simp
/-- Columns of the zero matrix are zero. -/
@[simp, grind =] lemma colVec_zero {d T : ℕ} (t : Fin T) :
    colVec (0 : Matrix (Fin d) (Fin T) ℝ) t = 0 := by ext i; simp
/-- `colVec` preserves matrix addition. -/
@[simp, grind =] lemma colVec_add {d T : ℕ} (X Y : Matrix (Fin d) (Fin T) ℝ) (t : Fin T) :
    colVec (X + Y) t = colVec X t + colVec Y t := by ext i; simp
/-- `colVec` preserves matrix negation. -/
@[simp, grind =] lemma colVec_neg {d T : ℕ} (X : Matrix (Fin d) (Fin T) ℝ) (t : Fin T) :
    colVec (-X) t = -colVec X t := by ext i; simp
/-- `colVec` preserves matrix subtraction. -/
@[simp, grind =] lemma colVec_sub {d T : ℕ} (X Y : Matrix (Fin d) (Fin T) ℝ) (t : Fin T) :
    colVec (X - Y) t = colVec X t - colVec Y t := by ext i; simp
/-- `colVec` preserves scalar multiplication. -/
@[simp, grind =] lemma colVec_smul {d T : ℕ} (c : ℝ) (X : Matrix (Fin d) (Fin T) ℝ) (t : Fin T) :
    colVec (c • X) t = c • colVec X t := by ext i; simp
/-- `trajMatrix` of the zero trajectory is the zero matrix. -/
@[simp, grind =] lemma trajMatrix_zero {d T : ℕ} :
    trajMatrix (0 : Fin T → EuclideanSpace ℝ (Fin d)) = 0 := by ext i t; simp
/-- `trajMatrix` preserves trajectory addition. -/
@[simp, grind =] lemma trajMatrix_add {d T : ℕ} (x y : Fin T → EuclideanSpace ℝ (Fin d)) :
    trajMatrix (x + y) = trajMatrix x + trajMatrix y := by ext i t; simp
/-- `trajMatrix` preserves trajectory negation. -/
@[simp, grind =] lemma trajMatrix_neg {d T : ℕ} (x : Fin T → EuclideanSpace ℝ (Fin d)) :
    trajMatrix (-x) = -trajMatrix x := by ext i t; simp
/-- `trajMatrix` preserves trajectory subtraction. -/
@[simp, grind =] lemma trajMatrix_sub {d T : ℕ} (x y : Fin T → EuclideanSpace ℝ (Fin d)) :
    trajMatrix (x - y) = trajMatrix x - trajMatrix y := by ext i t; simp
/-- `trajMatrix` preserves scalar multiplication. -/
@[simp, grind =] lemma trajMatrix_smul {d T : ℕ} (c : ℝ)
    (x : Fin T → EuclideanSpace ℝ (Fin d)) :
    trajMatrix (c • x) = c • trajMatrix x := by ext i t; simp
/-- Left multiplication of a data matrix `X` by `A` acts on each column via `A.toEuclideanLin`. -/
@[simp, grind =] lemma colVec_left_mul {d k T : ℕ} (A : Matrix (Fin d) (Fin k) ℝ)
    (X : Matrix (Fin k) (Fin T) ℝ) (t : Fin T) :
    colVec (A * X) t = A.toEuclideanLin (colVec X t) := by
  ext i; simp [Matrix.mul_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
/-- Left multiplication of `trajMatrix x` by `A` applies `A.toEuclideanLin` columnwise. -/
lemma left_mul_trajMatrix {d k T : ℕ} (A : Matrix (Fin d) (Fin k) ℝ)
    (x : Fin T → EuclideanSpace ℝ (Fin k)) :
    A * trajMatrix x = trajMatrix (fun t ↦ A.toEuclideanLin (x t)) := by
  ext i t; simp [Matrix.mul_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Extracting column `t` from a matrix is continuous. -/
@[fun_prop] theorem continuous_colVec {d T : ℕ} (t : Fin T) :
    Continuous (fun X : Matrix (Fin d) (Fin T) ℝ ↦ colVec X t) := by
  change Continuous fun X : Matrix (Fin d) (Fin T) ℝ ↦ WithLp.toLp 2 fun i ↦ X i t
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ (continuous_apply t).comp
    (continuous_apply i))
/-- Extracting column `t` from a matrix is Borel measurable. -/
@[fun_prop] theorem measurable_colVec {d T : ℕ} (t : Fin T) :
    Measurable (fun X : Matrix (Fin d) (Fin T) ℝ ↦ colVec X t) := (continuous_colVec t).measurable
/-- Forming a trajectory matrix from a sequence of vectors is continuous. -/
@[fun_prop] theorem continuous_trajMatrix {d T : ℕ} :
    Continuous (trajMatrix (d := d) (T := T)) := by
  change Continuous fun x : Fin T → EuclideanSpace ℝ (Fin d) ↦ Matrix.of fun i t ↦ x t i
  exact continuous_pi fun i ↦ continuous_pi fun t ↦
    (PiLp.continuous_apply 2 _ i).comp (continuous_apply t)
/-- Forming a trajectory matrix from a sequence of vectors is Borel measurable. -/
@[fun_prop] theorem measurable_trajMatrix {d T : ℕ} :
    Measurable (trajMatrix (d := d) (T := T)) := continuous_trajMatrix.measurable

section FrobeniusDecomp

open scoped Matrix.Norms.Frobenius

/-- The squared Frobenius norm of a matrix equals the sum of squared Euclidean norms of its
columns. -/
theorem frobenius_norm_sq_eq_sum_colVec {d T : ℕ} (X : Matrix (Fin d) (Fin T) ℝ) :
    ‖X‖ ^ 2 = ∑ t : Fin T, ‖colVec X t‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [PiLp.norm_sq_eq_of_L2]; simp
/-- The squared Frobenius norm of a trajectory matrix equals the sum of squared Euclidean norms of
its columns. -/
theorem frobenius_norm_sq_trajMatrix {d T : ℕ} (x : Fin T → EuclideanSpace ℝ (Fin d)) :
    ‖trajMatrix x‖ ^ 2 = ∑ t : Fin T, ‖x t‖ ^ 2 := by
  simpa using frobenius_norm_sq_eq_sum_colVec (trajMatrix x)
/-- The Frobenius inner product of two matrices equals the sum of the Euclidean inner products of
their corresponding columns. -/
theorem frobenius_inner_eq_sum_colVec {d T : ℕ} (X Y : Matrix (Fin d) (Fin T) ℝ) :
    ⟪X, Y⟫_ℝ = ∑ t : Fin T, ⟪colVec X t, colVec Y t⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_; simp [PiLp.inner_apply, mul_comm]
/-- The Frobenius inner product of two trajectory matrices equals the sum of the Euclidean inner
products of their columns. -/
theorem frobenius_inner_trajMatrix {d T : ℕ} (x y : Fin T → EuclideanSpace ℝ (Fin d)) :
    ⟪trajMatrix x, trajMatrix y⟫_ℝ = ∑ t : Fin T, ⟪x t, y t⟫_ℝ := by
  simpa using frobenius_inner_eq_sum_colVec (trajMatrix x) (trajMatrix y)

end FrobeniusDecomp

end VectorMatrix

section ShiftMatrix

/-- The `T × T` superdiagonal shift matrix `S` with `S i j = 1` iff `(j : ℕ) = i + 1`. -/
def shiftMat (T : ℕ) : Matrix (Fin T) (Fin T) ℝ := TauCeti.superdiagonalShift T

/-- Definitional expansion of `shiftMat`. -/
lemma shiftMat_def (T : ℕ) : shiftMat T = TauCeti.superdiagonalShift T := rfl

/-- Entrywise formula for `shiftMat`. -/
@[simp, grind =]
lemma shiftMat_apply (T : ℕ) (i j : Fin T) :
    shiftMat T i j = if (j : ℕ) = i + 1 then 1 else 0 := TauCeti.superdiagonalShift_apply T i j

/-- Column `t` of `X * shiftMat T` is `0` when `(t : ℕ) = 0` and column `t - 1` of `X`
otherwise. -/
theorem colVec_mul_shiftMat {d T : ℕ} (X : Matrix (Fin d) (Fin T) ℝ) (t : Fin T) :
    colVec (X * shiftMat T) t =
      if _ : (t : ℕ) = 0 then 0 else colVec X ⟨(t : ℕ) - 1, by omega⟩ := by
  ext i; simp only [colVec_apply, Matrix.mul_apply, shiftMat_apply, mul_ite, mul_one, mul_zero]
  split_ifs with ht
  · simp only [PiLp.zero_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [show (t : ℕ) ≠ (k : ℕ) + 1 by omega]
  · have htlt : (t : ℕ) < T := t.isLt; have htpos : 0 < (t : ℕ) := Nat.pos_of_ne_zero ht
    let prev : Fin T := ⟨(t : ℕ) - 1, by omega⟩
    rw [colVec_apply, Finset.sum_eq_single prev]
    · simp [show (t : ℕ) = (prev : ℕ) + 1 by dsimp [prev]; omega]
    · intro k _ hk
      simp [show (t : ℕ) ≠ (k : ℕ) + 1 from fun heq ↦ hk (Fin.ext (by dsimp [prev]; omega))]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Column `0` of `X * shiftMat (T + 1)` vanishes. -/
theorem colVec_mul_shiftMat_zero {d T : ℕ} (X : Matrix (Fin d) (Fin (T + 1)) ℝ) :
    colVec (X * shiftMat (T + 1)) 0 = 0 := by rw [colVec_mul_shiftMat]; simp

/-- Column `t.succ` of `X * shiftMat (T + 1)` equals column `t.castSucc` of `X`. -/
theorem colVec_mul_shiftMat_succ {d T : ℕ} (X : Matrix (Fin d) (Fin (T + 1)) ℝ) (t : Fin T) :
    colVec (X * shiftMat (T + 1)) t.succ = colVec X t.castSucc := by
  rw [colVec_mul_shiftMat]
  simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
    Nat.add_sub_cancel]; rfl

/-- Column `t` of `X - A * X * shiftMat T` equals `colVec X t` at `t = 0` and
`colVec X t - A * colVec X (t - 1)` otherwise. -/
theorem colVec_sub_mul_shiftMat {d T : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (X : Matrix (Fin d) (Fin T) ℝ) (t : Fin T) :
    colVec (X - A * X * shiftMat T) t =
      if (t : ℕ) = 0 then colVec X t
      else colVec X t - A.toEuclideanLin (colVec X ⟨(t : ℕ) - 1, by omega⟩) := by
  rw [colVec_sub, Matrix.mul_assoc, colVec_left_mul, colVec_mul_shiftMat]; split_ifs <;> simp

/-- Column `0` of `X - A * X * shiftMat (T + 1)` is `colVec X 0`. -/
theorem colVec_sub_mul_shiftMat_zero {d T : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (X : Matrix (Fin d) (Fin (T + 1)) ℝ) :
    colVec (X - A * X * shiftMat (T + 1)) 0 = colVec X 0 := by
  rw [colVec_sub, Matrix.mul_assoc, colVec_left_mul, colVec_mul_shiftMat_zero, map_zero, sub_zero]

/-- Column `t.succ` of `X - A * X * shiftMat (T + 1)` is
`colVec X t.succ - A.toEuclideanLin (colVec X t.castSucc)`. -/
theorem colVec_sub_mul_shiftMat_succ {d T : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (X : Matrix (Fin d) (Fin (T + 1)) ℝ) (t : Fin T) :
    colVec (X - A * X * shiftMat (T + 1)) t.succ =
      colVec X t.succ - A.toEuclideanLin (colVec X t.castSucc) := by
  rw [colVec_sub, Matrix.mul_assoc, colVec_left_mul, colVec_mul_shiftMat_succ]

end ShiftMatrix

section PermutationMatrix

/-- The permutation matrix `permMat π` associated to `π : Equiv.Perm (Fin T)`, whose `t`-th row
is `e_{π(t)}ᵀ`. -/
def permMat {T : ℕ} (π : Equiv.Perm (Fin T)) : Matrix (Fin T) (Fin T) ℝ :=
  Matrix.of fun t s ↦ if s = π t then 1 else 0

/-- Definitional expansion of `permMat`. -/
lemma permMat_def {T : ℕ} (π : Equiv.Perm (Fin T)) :
    permMat π = Matrix.of fun t s ↦ if s = π t then 1 else 0 := rfl

/-- Entrywise evaluation of `permMat π`. -/
@[simp, grind =]
lemma permMat_apply {T : ℕ} (π : Equiv.Perm (Fin T)) (t s : Fin T) :
    permMat π t s = if s = π t then 1 else 0 := rfl

/-- `permMat π` coincides with Mathlib's `π.permMatrix ℝ`. -/
lemma permMat_eq_permMatrix {T : ℕ} (π : Equiv.Perm (Fin T)) : permMat π = π.permMatrix ℝ := by
  ext t s; simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

/-- The set of all `T × T` real permutation matrices. -/
def permMatSet (T : ℕ) : Set (Matrix (Fin T) (Fin T) ℝ) := Set.range (permMat (T := T))

/-- Definitional expansion of `permMatSet`. -/
lemma permMatSet_def (T : ℕ) : permMatSet T = Set.range (permMat (T := T)) := rfl

/-- Membership characterization for `permMatSet`. -/
@[simp, grind =]
lemma mem_permMatSet_iff {T : ℕ} (P : Matrix (Fin T) (Fin T) ℝ) :
    P ∈ permMatSet T ↔ ∃ π : Equiv.Perm (Fin T), permMat π = P := Iff.rfl

/-- Every `permMat π` lies in `permMatSet T`. -/
lemma permMat_mem_permMatSet {T : ℕ} (π : Equiv.Perm (Fin T)) :
    permMat π ∈ permMatSet T := ⟨π, rfl⟩

/-- The permutation matrix of the identity permutation is the identity matrix. -/
@[simp]
theorem permMat_one (T : ℕ) : permMat (1 : Equiv.Perm (Fin T)) = 1 := by
  ext t s; simp [Matrix.one_apply, eq_comm]

/-- Permutation matrices reverse group multiplication in `Equiv.Perm`:
`permMat (π₁ * π₂) = permMat π₂ * permMat π₁`. -/
theorem permMat_mul {T : ℕ} (π₁ π₂ : Equiv.Perm (Fin T)) :
    permMat (π₁ * π₂) = permMat π₂ * permMat π₁ := by
  simp_rw [permMat_eq_permMatrix]; exact Matrix.permMatrix_mul π₁ π₂

/-- Permutation matrices preserve `Equiv.trans` order:
`permMat (π₁.trans π₂) = permMat π₁ * permMat π₂`. -/
theorem permMat_trans {T : ℕ} (π₁ π₂ : Equiv.Perm (Fin T)) :
    permMat (π₁.trans π₂) = permMat π₁ * permMat π₂ := by
  simpa [Equiv.Perm.mul_def] using permMat_mul π₂ π₁

/-- The permutation matrix of `π.symm` is the transpose of `permMat π`. -/
@[simp]
theorem permMat_symm_eq_transpose {T : ℕ} (π : Equiv.Perm (Fin T)) :
    permMat π.symm = (permMat π)ᵀ := by ext t s; simp [Equiv.eq_symm_apply, eq_comm]

/-- The permutation matrix of `π⁻¹` is the transpose of `permMat π`. -/
@[simp]
theorem permMat_inv_eq_transpose {T : ℕ} (π : Equiv.Perm (Fin T)) :
    permMat π⁻¹ = (permMat π)ᵀ := permMat_symm_eq_transpose π

/-- Every permutation matrix is orthogonal on the left: `(permMat π)ᵀ * permMat π = 1`. -/
@[simp]
theorem permMat_transpose_mul_self {T : ℕ} (π : Equiv.Perm (Fin T)) :
    (permMat π)ᵀ * permMat π = 1 := by
  rw [← permMat_inv_eq_transpose, ← permMat_mul, mul_inv_cancel, permMat_one]

/-- Every permutation matrix is orthogonal on the right: `permMat π * (permMat π)ᵀ = 1`. -/
@[simp]
theorem permMat_mul_transpose_self {T : ℕ} (π : Equiv.Perm (Fin T)) :
    permMat π * (permMat π)ᵀ = 1 := by
  rw [← permMat_inv_eq_transpose, ← permMat_mul, inv_mul_cancel, permMat_one]

/-- The map `π ↦ permMat π` is injective. -/
theorem permMat_injective (T : ℕ) : Function.Injective (permMat (T := T)) := by
  intro π₁ π₂ h; ext t
  have ht := congrFun (congrFun h t) (π₁ t)
  simp only [permMat_apply, ↓reduceIte] at ht
  split_ifs at ht with heq
  · rw [heq]
  · norm_num at ht

/-- Right multiplication of `XSharp` by `permMat π` permutes columns by `π.symm`. -/
theorem colVec_mul_permMat {d T : ℕ} (XSharp : Matrix (Fin d) (Fin T) ℝ)
    (π : Equiv.Perm (Fin T)) (t : Fin T) :
    colVec (XSharp * permMat π) t = colVec XSharp (π.symm t) := by
  ext i; simp only [colVec_apply, Matrix.mul_apply, permMat_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (π.symm t)]
  · simp
  · intro s _ hs; simp [show t ≠ π s from fun h ↦ hs (π.symm_apply_eq.mpr h).symm]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Right multiplication of `X` by `(permMat π)ᵀ` permutes columns by `π`. -/
theorem colVec_mul_permMat_transpose {d T : ℕ} (X : Matrix (Fin d) (Fin T) ℝ)
    (π : Equiv.Perm (Fin T)) (t : Fin T) :
    colVec (X * (permMat π)ᵀ) t = colVec X (π t) := by
  rw [← permMat_symm_eq_transpose, colVec_mul_permMat, Equiv.symm_symm]

end PermutationMatrix

/-! ### 2. VAR(1) and CVAR(1) probabilistic model -/

section VARModel

/-- The `VAR(1)` trajectory generated by `A : Matrix (Fin d) (Fin d) ℝ` and innovation sequence
`ξ : Fin T → EuclideanSpace ℝ (Fin d)`, defined by `x_t = ∑_{s ≤ t} A^(t - s) ξ_s`. -/
noncomputable def varTrajectory {d T : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (ξ : Fin T → EuclideanSpace ℝ (Fin d)) (t : Fin T) : EuclideanSpace ℝ (Fin d) :=
  ∑ s : Fin T, if (s : ℕ) ≤ (t : ℕ) then (A ^ ((t : ℕ) - (s : ℕ))).toEuclideanLin (ξ s) else 0

/-- Definitional expansion of `varTrajectory`. -/
lemma varTrajectory_def {d T : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (ξ : Fin T → EuclideanSpace ℝ (Fin d)) :
    varTrajectory A ξ = fun t : Fin T ↦
      ∑ s : Fin T,
        if (s : ℕ) ≤ (t : ℕ) then (A ^ ((t : ℕ) - (s : ℕ))).toEuclideanLin (ξ s) else 0 := rfl

/-- Coordinatewise evaluation of `varTrajectory`. -/
lemma varTrajectory_apply {d T : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (ξ : Fin T → EuclideanSpace ℝ (Fin d)) (t : Fin T) :
    varTrajectory A ξ t =
      ∑ s : Fin T,
        if (s : ℕ) ≤ (t : ℕ) then (A ^ ((t : ℕ) - (s : ℕ))).toEuclideanLin (ξ s) else 0 := rfl

/-- Initial condition of `varTrajectory`: at time `0`, `x_0 = ξ_0`. -/
@[simp]
theorem varTrajectory_zero_index {d T : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (ξ : Fin (T + 1) → EuclideanSpace ℝ (Fin d)) :
    varTrajectory A ξ 0 = ξ 0 := by
  rw [varTrajectory_apply, Finset.sum_eq_single 0]
  · simp
  · intro s _ hs
    simp [show ¬ ((s : ℕ) ≤ (0 : ℕ)) from fun hle ↦ hs (Fin.ext (Nat.eq_zero_of_le_zero hle))]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- One-step recursion of `varTrajectory`: `x_{t+1} = A x_t + ξ_{t+1}`. -/
theorem varTrajectory_succ {d T : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (ξ : Fin (T + 1) → EuclideanSpace ℝ (Fin d)) (t : Fin T) :
    varTrajectory A ξ t.succ = A.toEuclideanLin (varTrajectory A ξ t.castSucc) + ξ t.succ := by
  rw [varTrajectory_apply, varTrajectory_apply, map_sum,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t.succ)]
  have hlast :
      (if (t.succ : ℕ) ≤ (t.succ : ℕ) then
        (A ^ ((t.succ : ℕ) - (t.succ : ℕ))).toEuclideanLin (ξ t.succ) else 0) = ξ t.succ := by
    simp
  rw [hlast, add_comm]; congr 1
  have hnot : ¬ (t.succ : ℕ) ≤ (t.castSucc : ℕ) := by rw [Fin.val_succ, Fin.val_castSucc]; omega
  have hzero :
      A.toEuclideanLin
          (if (t.succ : ℕ) ≤ (t.castSucc : ℕ) then
            (A ^ ((t.castSucc : ℕ) - (t.succ : ℕ))).toEuclideanLin (ξ t.succ) else 0) = 0 := by
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, map_zero]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t.succ), hzero, zero_add]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsne : s ≠ t.succ := (Finset.mem_erase.mp hs).1
  have hiff : (s : ℕ) ≤ (t.succ : ℕ) ↔ (s : ℕ) ≤ (t.castSucc : ℕ) := by
    rw [Fin.val_succ, Fin.val_castSucc]
    have hsne' : (s : ℕ) ≠ (t : ℕ) + 1 := fun h ↦ hsne (Fin.ext h); omega
  by_cases hle : (s : ℕ) ≤ (t.castSucc : ℕ)
  · have hle' : (s : ℕ) ≤ (t.succ : ℕ) := hiff.mpr hle
    simp only [hle', hle, ↓reduceIte]
    have hexp : (t.succ : ℕ) - (s : ℕ) = ((t.castSucc : ℕ) - (s : ℕ)) + 1 := by
      rw [Fin.val_succ, Fin.val_castSucc]; rw [Fin.val_castSucc] at hle; omega
    rw [hexp, pow_succ', Matrix.toLpLin_mul_same 2]; rfl
  · have hle' : ¬ (s : ℕ) ≤ (t.succ : ℕ) := fun h ↦ hle (hiff.mp h)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle',
      ite_eq_right_iff.mpr fun h ↦ absurd h hle, map_zero]

/-- Matrix innovation identity: `X - A X S` recovers the innovation matrix `trajMatrix ξ`. -/
theorem trajMatrix_varTrajectory_sub_mul_shiftMat {d T : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (ξ : Fin T → EuclideanSpace ℝ (Fin d)) :
    trajMatrix (varTrajectory A ξ) - A * trajMatrix (varTrajectory A ξ) * shiftMat T =
      trajMatrix ξ := by
  cases T with
  | zero => ext i t; exact Fin.elim0 t
  | succ T' =>
    rw [← trajMatrix_colVec (trajMatrix (varTrajectory A ξ) -
      A * trajMatrix (varTrajectory A ξ) * shiftMat (T' + 1))]
    congr 1; funext t
    induction t using Fin.cases with
    | zero => rw [colVec_sub_mul_shiftMat_zero, colVec_trajMatrix, varTrajectory_zero_index]
    | succ k =>
      rw [colVec_sub_mul_shiftMat_succ, colVec_trajMatrix, colVec_trajMatrix,
        varTrajectory_succ, add_sub_cancel_left]

/-- `varTrajectory A` is additive in the innovation sequence. -/
lemma varTrajectory_add {d T : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (ξ η : Fin T → EuclideanSpace ℝ (Fin d)) :
    varTrajectory A (ξ + η) = varTrajectory A ξ + varTrajectory A η := by
  ext t : 1; simp only [varTrajectory_apply, Pi.add_apply, map_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_; split_ifs <;> simp

/-- `varTrajectory A` commutes with scalar multiplication of the innovation sequence. -/
lemma varTrajectory_smul {d T : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (ξ : Fin T → EuclideanSpace ℝ (Fin d)) :
    varTrajectory A (c • ξ) = c • varTrajectory A ξ := by
  ext t : 1; simp only [varTrajectory_apply, Pi.smul_apply, map_smul]; rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_; split_ifs <;> simp

/-- Evaluating `varTrajectory A · t` is continuous in the innovation sequence. -/
@[fun_prop]
theorem continuous_varTrajectory_apply {d T : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (t : Fin T) :
    Continuous (fun ξ : Fin T → EuclideanSpace ℝ (Fin d) ↦ varTrajectory A ξ t) := by
  have heq : (fun ξ : Fin T → EuclideanSpace ℝ (Fin d) ↦ varTrajectory A ξ t) =
      fun ξ ↦ ∑ s : Fin T,
        if (s : ℕ) ≤ (t : ℕ) then (A ^ ((t : ℕ) - (s : ℕ))).toEuclideanLin (ξ s) else 0 :=
    funext fun ξ ↦ varTrajectory_apply A ξ t
  rw [heq]; refine continuous_finsetSum Finset.univ fun s _ ↦ ?_
  by_cases h : (s : ℕ) ≤ (t : ℕ)
  · simp only [h, ↓reduceIte]
    exact ((A ^ ((t : ℕ) - (s : ℕ))).toEuclideanLin.continuous_of_finiteDimensional).comp
      (continuous_apply s)
  · simp only [h, ↓reduceIte]; exact continuous_const

/-- The `VAR(1)` trajectory map `varTrajectory A` is continuous. -/
@[fun_prop]
theorem continuous_varTrajectory {d T : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (varTrajectory (T := T) A) :=
  continuous_pi fun t ↦ continuous_varTrajectory_apply A t

/-- Evaluating `varTrajectory A · t` is Borel measurable in the innovation sequence. -/
@[fun_prop]
theorem measurable_varTrajectory_apply {d T : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (t : Fin T) :
    Measurable (fun ξ : Fin T → EuclideanSpace ℝ (Fin d) ↦ varTrajectory A ξ t) :=
  (continuous_varTrajectory_apply A t).measurable

/-- The `VAR(1)` trajectory map `varTrajectory A` is Borel measurable. -/
@[fun_prop]
theorem measurable_varTrajectory {d T : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (varTrajectory (T := T) A) := (continuous_varTrajectory A).measurable

/-- For `A = 0`, `varTrajectory 0 ξ` reduces to the innovation sequence `ξ`. -/
@[simp]
theorem varTrajectory_zero {d T : ℕ} (ξ : Fin T → EuclideanSpace ℝ (Fin d)) :
    varTrajectory (0 : Matrix (Fin d) (Fin d) ℝ) ξ = ξ := by
  ext t : 1; rw [varTrajectory_apply, Finset.sum_eq_single t]
  · simp
  · intro s _ hs; by_cases hle : (s : ℕ) ≤ (t : ℕ)
    · simp [hle, zero_pow (show (t : ℕ) - (s : ℕ) ≠ 0 from fun heq ↦ hs (Fin.ext (by omega)))]
    · simp [hle]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ t))

/-- Pointwise form of `varTrajectory_zero`. -/
theorem varTrajectory_zero_apply {d T : ℕ} (ξ : Fin T → EuclideanSpace ℝ (Fin d)) (t : Fin T) :
    varTrajectory (0 : Matrix (Fin d) (Fin d) ℝ) ξ t = ξ t := by simp

end VARModel

section CVARProbabilitySpace

/-- Canonical innovation space `(Fin T → EuclideanSpace ℝ (Fin d))` squared,
carrying both the base innovations `ω.1` and the independent noise innovations `ω.2`. -/
abbrev NoiseSpace (d T : ℕ) : Type :=
  (Fin T → EuclideanSpace ℝ (Fin d)) × (Fin T → EuclideanSpace ℝ (Fin d))

/-- Standard Gaussian product measure on `NoiseSpace d T`, modeling two independent sequences
of `T` i.i.d. standard Gaussian innovation vectors in `ℝ^d`. -/
noncomputable def cvarNoiseMeasure (d T : ℕ) : Measure (NoiseSpace d T) :=
  (Measure.pi fun _ : Fin T ↦ ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).prod
    (Measure.pi fun _ : Fin T ↦ ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)))

/-- Definitional expansion of `cvarNoiseMeasure`. -/
lemma cvarNoiseMeasure_def (d T : ℕ) :
    cvarNoiseMeasure d T =
      (Measure.pi fun _ : Fin T ↦ ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).prod
        (Measure.pi fun _ : Fin T ↦ ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) :=
  rfl

/-- `cvarNoiseMeasure d T` is a probability measure. -/
instance instIsProbabilityMeasureCvarNoiseMeasure (d T : ℕ) :
    IsProbabilityMeasure (cvarNoiseMeasure d T) := by rw [cvarNoiseMeasure_def]; infer_instance

/-- The two innovation sequences `ω.1` and `ω.2` are independent under `cvarNoiseMeasure d T`. -/
theorem indepFun_fst_snd_cvarNoiseMeasure (d T : ℕ) :
    IndepFun (Prod.fst : NoiseSpace d T → _) Prod.snd (cvarNoiseMeasure d T) := by
  rw [cvarNoiseMeasure_def]; exact indepFun_prod measurable_id measurable_id

/-- Each base innovation vector `ω ↦ ω.1 t` has standard Gaussian law under
`cvarNoiseMeasure d T`. -/
theorem hasLaw_fst_eval_cvarNoiseMeasure (d T : ℕ) (t : Fin T) :
    HasLaw (fun ω : NoiseSpace d T ↦ ω.1 t) (stdGaussian (EuclideanSpace ℝ (Fin d)))
      (cvarNoiseMeasure d T) := by
  rw [cvarNoiseMeasure_def]
  exact ((measurePreserving_eval (fun _ : Fin T ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) t).comp
    measurePreserving_fst).hasLaw

/-- Each noise innovation vector `ω ↦ ω.2 t` has standard Gaussian law under
`cvarNoiseMeasure d T`. -/
theorem hasLaw_snd_eval_cvarNoiseMeasure (d T : ℕ) (t : Fin T) :
    HasLaw (fun ω : NoiseSpace d T ↦ ω.2 t) (stdGaussian (EuclideanSpace ℝ (Fin d)))
      (cvarNoiseMeasure d T) := by
  rw [cvarNoiseMeasure_def]
  exact ((measurePreserving_eval (fun _ : Fin T ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) t).comp
    measurePreserving_snd).hasLaw

/-- All `2 * T` innovation vectors `(ω.1 t)_{t}` and `(ω.2 t)_{t}` are mutually independent under
`cvarNoiseMeasure d T`. -/
theorem iIndepFun_sumElim_cvarNoiseMeasure (d T : ℕ) :
    iIndepFun (fun (k : Fin T ⊕ Fin T) (ω : NoiseSpace d T) ↦ Sum.elim ω.1 ω.2 k)
      (cvarNoiseMeasure d T) := by
  have hmeas : ∀ k : Fin T ⊕ Fin T,
      AEMeasurable (fun ω : NoiseSpace d T ↦ Sum.elim ω.1 ω.2 k) (cvarNoiseMeasure d T) := by
    rintro (t | t)
    · exact ((measurable_pi_apply t).comp measurable_fst).aemeasurable
    · exact ((measurable_pi_apply t).comp measurable_snd).aemeasurable
  rw [iIndepFun_iff_map_fun_eq_pi_map hmeas]
  have hmap_k (k : Fin T ⊕ Fin T) :
      (cvarNoiseMeasure d T).map (fun ω : NoiseSpace d T ↦ Sum.elim ω.1 ω.2 k) =
        stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    cases k with
    | inl t => exact (hasLaw_fst_eval_cvarNoiseMeasure d T t).map_eq
    | inr t => exact (hasLaw_snd_eval_cvarNoiseMeasure d T t).map_eq
  simp_rw [hmap_k]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hcomb : Measurable (fun (ω : NoiseSpace d T) (k : Fin T ⊕ Fin T) ↦ Sum.elim ω.1 ω.2 k) :=
    Measurable.of_eval fun k ↦ by
      cases k with
      | inl t => exact (measurable_pi_apply t).comp measurable_fst
      | inr t => exact (measurable_pi_apply t).comp measurable_snd
  rw [Measure.map_apply hcomb (MeasurableSet.univ_pi hs)]
  have hpre :
      (fun (ω : NoiseSpace d T) (k : Fin T ⊕ Fin T) ↦ Sum.elim ω.1 ω.2 k) ⁻¹'
          (Set.univ.pi s) =
        (Set.univ.pi fun t ↦ s (Sum.inl t)) ×ˢ (Set.univ.pi fun t ↦ s (Sum.inr t)) := by
    ext ⟨ξ₁, ξ₂⟩; simp [Set.mem_pi, Sum.forall]
  rw [hpre, cvarNoiseMeasure_def, Measure.prod_prod,
    Measure.pi_pi (fun _ : Fin T ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))
      (fun t ↦ s (Sum.inl t)),
    Measure.pi_pi (fun _ : Fin T ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))
      (fun t ↦ s (Sum.inr t))]
  exact (Fintype.prod_sum_type fun k : Fin T ⊕ Fin T ↦
    stdGaussian (EuclideanSpace ℝ (Fin d)) (s k)).symm

/-- The base innovation vectors `(ω ↦ ω.1 t)_{t : Fin T}` are mutually independent under
`cvarNoiseMeasure d T`. -/
theorem iIndepFun_fst_eval_cvarNoiseMeasure (d T : ℕ) :
    iIndepFun (fun (t : Fin T) (ω : NoiseSpace d T) ↦ ω.1 t) (cvarNoiseMeasure d T) :=
  (iIndepFun_sumElim_cvarNoiseMeasure d T).precomp Sum.inl_injective

/-- The noise innovation vectors `(ω ↦ ω.2 t)_{t : Fin T}` are mutually independent under
`cvarNoiseMeasure d T`. -/
theorem iIndepFun_snd_eval_cvarNoiseMeasure (d T : ℕ) :
    iIndepFun (fun (t : Fin T) (ω : NoiseSpace d T) ↦ ω.2 t) (cvarNoiseMeasure d T) :=
  (iIndepFun_sumElim_cvarNoiseMeasure d T).precomp Sum.inr_injective

/-- The perturbed `CVAR(1)` trajectory `x'_t = x_t + σ x̃_t`. -/
noncomputable def cvarPrimeTraj {d T : ℕ} (AStar : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    (ω : NoiseSpace d T) (t : Fin T) : EuclideanSpace ℝ (Fin d) :=
  varTrajectory AStar ω.1 t + σ • varTrajectory AStar ω.2 t

/-- Definitional expansion of `cvarPrimeTraj`. -/
lemma cvarPrimeTraj_def {d T : ℕ} (AStar : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) :
    cvarPrimeTraj (T := T) AStar σ =
      fun ω t ↦ varTrajectory AStar ω.1 t + σ • varTrajectory AStar ω.2 t := rfl

/-- Evaluation formula for `cvarPrimeTraj`. -/
@[simp, grind =]
lemma cvarPrimeTraj_apply {d T : ℕ} (AStar : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    (ω : NoiseSpace d T) (t : Fin T) :
    cvarPrimeTraj AStar σ ω t = varTrajectory AStar ω.1 t + σ • varTrajectory AStar ω.2 t := rfl

/-- The permuted perturbed `CVAR(1)` trajectory `x^\#_t = x'_{\pi^*(t)}`. -/
noncomputable def cvarSharpTraj {d T : ℕ} (AStar : Matrix (Fin d) (Fin d) ℝ)
    (πStar : Equiv.Perm (Fin T)) (σ : ℝ) (ω : NoiseSpace d T) (t : Fin T) :
    EuclideanSpace ℝ (Fin d) := cvarPrimeTraj AStar σ ω (πStar t)

/-- Definitional expansion of `cvarSharpTraj`. -/
lemma cvarSharpTraj_def {d T : ℕ} (AStar : Matrix (Fin d) (Fin d) ℝ)
    (πStar : Equiv.Perm (Fin T)) (σ : ℝ) :
    cvarSharpTraj AStar πStar σ = fun ω t ↦ cvarPrimeTraj AStar σ ω (πStar t) := rfl

/-- Evaluation formula for `cvarSharpTraj`. -/
@[simp, grind =]
lemma cvarSharpTraj_apply {d T : ℕ} (AStar : Matrix (Fin d) (Fin d) ℝ)
    (πStar : Equiv.Perm (Fin T)) (σ : ℝ) (ω : NoiseSpace d T) (t : Fin T) :
    cvarSharpTraj AStar πStar σ ω t = cvarPrimeTraj AStar σ ω (πStar t) := rfl

/-- The canonical observation map sending innovation pair `ω` to the matrix pair `(X, X^\#)`. -/
noncomputable def cvarObsMap {d T : ℕ} (AStar : Matrix (Fin d) (Fin d) ℝ)
    (πStar : Equiv.Perm (Fin T)) (σ : ℝ) (ω : NoiseSpace d T) :
    Matrix (Fin d) (Fin T) ℝ × Matrix (Fin d) (Fin T) ℝ :=
  (trajMatrix (varTrajectory AStar ω.1), trajMatrix (cvarSharpTraj AStar πStar σ ω))

/-- Definitional expansion of `cvarObsMap`. -/
lemma cvarObsMap_def {d T : ℕ} (AStar : Matrix (Fin d) (Fin d) ℝ)
    (πStar : Equiv.Perm (Fin T)) (σ : ℝ) :
    cvarObsMap AStar πStar σ =
      fun ω ↦ (trajMatrix (varTrajectory AStar ω.1), trajMatrix (cvarSharpTraj AStar πStar σ ω)) :=
  rfl

/-- Evaluation formula for `cvarObsMap`. -/
@[simp, grind =]
lemma cvarObsMap_apply {d T : ℕ} (AStar : Matrix (Fin d) (Fin d) ℝ)
    (πStar : Equiv.Perm (Fin T)) (σ : ℝ) (ω : NoiseSpace d T) :
    cvarObsMap AStar πStar σ ω =
      (trajMatrix (varTrajectory AStar ω.1), trajMatrix (cvarSharpTraj AStar πStar σ ω)) := rfl

/-- `cvarPrimeTraj AStar σ · t` is continuous in `ω : NoiseSpace d T`. -/
@[fun_prop]
theorem continuous_cvarPrimeTraj_apply {d T : ℕ} (AStar : Matrix (Fin d) (Fin d) ℝ)
    (σ : ℝ) (t : Fin T) :
    Continuous (fun ω : NoiseSpace d T ↦ cvarPrimeTraj AStar σ ω t) := by
  simp_rw [cvarPrimeTraj_def]
  exact ((continuous_varTrajectory_apply AStar t).comp continuous_fst).add
    (((continuous_varTrajectory_apply AStar t).comp continuous_snd).const_smul σ)

/-- `cvarPrimeTraj AStar σ` is continuous in `ω : NoiseSpace d T`. -/
@[fun_prop]
theorem continuous_cvarPrimeTraj {d T : ℕ} (AStar : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) :
    Continuous (cvarPrimeTraj (T := T) AStar σ) :=
  continuous_pi fun t ↦ continuous_cvarPrimeTraj_apply AStar σ t

/-- `cvarSharpTraj AStar πStar σ` is continuous in `ω : NoiseSpace d T`. -/
@[fun_prop]
theorem continuous_cvarSharpTraj {d T : ℕ} (AStar : Matrix (Fin d) (Fin d) ℝ)
    (πStar : Equiv.Perm (Fin T)) (σ : ℝ) : Continuous (cvarSharpTraj AStar πStar σ) :=
  continuous_pi fun t ↦ continuous_cvarPrimeTraj_apply AStar σ (πStar t)

/-- `cvarObsMap AStar πStar σ` is continuous on `NoiseSpace d T`. -/
@[fun_prop]
theorem continuous_cvarObsMap {d T : ℕ} (AStar : Matrix (Fin d) (Fin d) ℝ)
    (πStar : Equiv.Perm (Fin T)) (σ : ℝ) : Continuous (cvarObsMap AStar πStar σ) :=
  (continuous_trajMatrix.comp ((continuous_varTrajectory AStar).comp continuous_fst)).prodMk
    (continuous_trajMatrix.comp (continuous_cvarSharpTraj AStar πStar σ))

/-- `cvarObsMap AStar πStar σ` is Borel measurable on `NoiseSpace d T`. -/
@[fun_prop]
theorem measurable_cvarObsMap {d T : ℕ} (AStar : Matrix (Fin d) (Fin d) ℝ)
    (πStar : Equiv.Perm (Fin T)) (σ : ℝ) : Measurable (cvarObsMap AStar πStar σ) :=
  (continuous_cvarObsMap AStar πStar σ).measurable

/-- Unscrambling identity: `X^\# * permMat πStar = X'`. -/
theorem trajMatrix_cvarSharpTraj_mul_permMat {d T : ℕ} (AStar : Matrix (Fin d) (Fin d) ℝ)
    (πStar : Equiv.Perm (Fin T)) (σ : ℝ) (ω : NoiseSpace d T) :
    trajMatrix (cvarSharpTraj AStar πStar σ ω) * permMat πStar =
      trajMatrix (cvarPrimeTraj AStar σ ω) := by
  rw [← trajMatrix_colVec (trajMatrix (cvarSharpTraj AStar πStar σ ω) * permMat πStar)]
  congr 1; funext t
  rw [colVec_mul_permMat, colVec_trajMatrix, cvarSharpTraj_apply, Equiv.apply_symm_apply]

/-- Matrix representation of `X^\#` in terms of `X'` and `(permMat πStar)ᵀ`. -/
theorem trajMatrix_cvarSharpTraj_eq {d T : ℕ} (AStar : Matrix (Fin d) (Fin d) ℝ)
    (πStar : Equiv.Perm (Fin T)) (σ : ℝ) (ω : NoiseSpace d T) :
    trajMatrix (cvarSharpTraj AStar πStar σ ω) =
      trajMatrix (cvarPrimeTraj AStar σ ω) * (permMat πStar)ᵀ := by
  rw [← trajMatrix_cvarSharpTraj_mul_permMat AStar πStar σ ω, Matrix.mul_assoc,
    permMat_mul_transpose_self, Matrix.mul_one]

/-- The pushforward probability law of `(X, X^\#)` under `CVAR(1, d, T; AStar, πStar, σ)`. -/
noncomputable def cvarMeasure {d T : ℕ} (AStar : Matrix (Fin d) (Fin d) ℝ)
    (πStar : Equiv.Perm (Fin T)) (σ : ℝ) :
    Measure (Matrix (Fin d) (Fin T) ℝ × Matrix (Fin d) (Fin T) ℝ) :=
  (cvarNoiseMeasure d T).map (cvarObsMap AStar πStar σ)

/-- Definitional expansion of `cvarMeasure`. -/
lemma cvarMeasure_def {d T : ℕ} (AStar : Matrix (Fin d) (Fin d) ℝ)
    (πStar : Equiv.Perm (Fin T)) (σ : ℝ) :
    cvarMeasure AStar πStar σ = (cvarNoiseMeasure d T).map (cvarObsMap AStar πStar σ) := rfl

/-- `cvarMeasure AStar πStar σ` is a probability measure. -/
instance instIsProbabilityMeasureCvarMeasure {d T : ℕ} (AStar : Matrix (Fin d) (Fin d) ℝ)
    (πStar : Equiv.Perm (Fin T)) (σ : ℝ) :
    IsProbabilityMeasure (cvarMeasure AStar πStar σ) := by rw [cvarMeasure_def]; infer_instance

/-- Predicate asserting that random matrices `(X, XSharp)` on `(Ω, μ)` are jointly distributed
according to `CVAR(1, d, T; AStar, πStar, σ)`. -/
def IsCVARData {Ω : Type*} [MeasurableSpace Ω] {d T : ℕ}
    (X XSharp : Ω → Matrix (Fin d) (Fin T) ℝ)
    (AStar : Matrix (Fin d) (Fin d) ℝ) (πStar : Equiv.Perm (Fin T)) (σ : ℝ)
    (μ : Measure Ω) : Prop :=
  HasLaw (fun ω ↦ (X ω, XSharp ω)) (cvarMeasure AStar πStar σ) μ

/-- Unfolding equivalence for `IsCVARData`. -/
@[simp, grind =]
lemma isCVARData_iff {Ω : Type*} [MeasurableSpace Ω] {d T : ℕ}
    (X XSharp : Ω → Matrix (Fin d) (Fin T) ℝ)
    (AStar : Matrix (Fin d) (Fin d) ℝ) (πStar : Equiv.Perm (Fin T)) (σ : ℝ)
    (μ : Measure Ω) :
    IsCVARData X XSharp AStar πStar σ μ ↔
      HasLaw (fun ω ↦ (X ω, XSharp ω)) (cvarMeasure AStar πStar σ) μ := Iff.rfl

/-- Canonical realization of `IsCVARData` on `(NoiseSpace d T, cvarNoiseMeasure d T)`. -/
theorem isCVARData_canonical {d T : ℕ} (AStar : Matrix (Fin d) (Fin d) ℝ)
    (πStar : Equiv.Perm (Fin T)) (σ : ℝ) :
    IsCVARData (fun ω : NoiseSpace d T ↦ (cvarObsMap AStar πStar σ ω).1)
      (fun ω : NoiseSpace d T ↦ (cvarObsMap AStar πStar σ ω).2)
      AStar πStar σ (cvarNoiseMeasure d T) := by
  rw [isCVARData_iff, cvarMeasure_def]
  exact hasLaw_map (measurable_cvarObsMap AStar πStar σ).aemeasurable

/-- Any space carrying `CVAR(1)` observations is a probability space. -/
lemma IsCVARData.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω] {d T : ℕ}
    {X XSharp : Ω → Matrix (Fin d) (Fin T) ℝ}
    {AStar : Matrix (Fin d) (Fin d) ℝ} {πStar : Equiv.Perm (Fin T)} {σ : ℝ}
    {μ : Measure Ω} (h : IsCVARData X XSharp AStar πStar σ μ) :
    IsProbabilityMeasure μ := HasLaw.isProbabilityMeasure h

/-- Under `IsCVARData`, the joint observation map `(X, XSharp)` is `aemeasurable`. -/
lemma IsCVARData.aemeasurable {Ω : Type*} [MeasurableSpace Ω] {d T : ℕ}
    {X XSharp : Ω → Matrix (Fin d) (Fin T) ℝ}
    {AStar : Matrix (Fin d) (Fin d) ℝ} {πStar : Equiv.Perm (Fin T)} {σ : ℝ}
    {μ : Measure Ω} (h : IsCVARData X XSharp AStar πStar σ μ) :
    AEMeasurable (fun ω ↦ (X ω, XSharp ω)) μ := HasLaw.aemeasurable h

/-- Under `IsCVARData`, event probabilities for `(X, XSharp)` transfer to `cvarNoiseMeasure`. -/
theorem IsCVARData.measure_eq {Ω : Type*} [MeasurableSpace Ω] {d T : ℕ}
    {X XSharp : Ω → Matrix (Fin d) (Fin T) ℝ}
    {AStar : Matrix (Fin d) (Fin d) ℝ} {πStar : Equiv.Perm (Fin T)} {σ : ℝ}
    {μ : Measure Ω} (h : IsCVARData X XSharp AStar πStar σ μ)
    {S : Set (Matrix (Fin d) (Fin T) ℝ × Matrix (Fin d) (Fin T) ℝ)} (hS : MeasurableSet S) :
    μ {ω | (X ω, XSharp ω) ∈ S} =
      cvarNoiseMeasure d T {ω | cvarObsMap AStar πStar σ ω ∈ S} := by
  have hset : {x : Matrix (Fin d) (Fin T) ℝ × Matrix (Fin d) (Fin T) ℝ | x ∈ S} = S := rfl
  rw [HasLaw.measure_eq h (p := (· ∈ S)) hS, hset, cvarMeasure_def,
    Measure.map_apply (measurable_cvarObsMap AStar πStar σ) hS]; rfl

/-- Under `IsCVARData`, expectations of measurable functionals of `(X, XSharp)` equal those on
`cvarNoiseMeasure`. -/
theorem IsCVARData.integral_eq {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {d T : ℕ}
    {X XSharp : Ω → Matrix (Fin d) (Fin T) ℝ}
    {AStar : Matrix (Fin d) (Fin d) ℝ} {πStar : Equiv.Perm (Fin T)} {σ : ℝ}
    {μ : Measure Ω} (h : IsCVARData X XSharp AStar πStar σ μ)
    {f : Matrix (Fin d) (Fin T) ℝ × Matrix (Fin d) (Fin T) ℝ → E}
    (hf : AEStronglyMeasurable f (cvarMeasure AStar πStar σ)) :
    ∫ ω, f (X ω, XSharp ω) ∂μ = ∫ ω, f (cvarObsMap AStar πStar σ ω) ∂cvarNoiseMeasure d T := by
  rw [← Function.comp_def f (fun ω ↦ (X ω, XSharp ω)), HasLaw.integral_comp h hf,
    cvarMeasure_def, integral_map (measurable_cvarObsMap AStar πStar σ).aemeasurable hf]

end CVARProbabilitySpace

section SectionOneRemarks

/-- For `A^* = 0`, the perturbed `CVAR(1)` trajectory reduces to independent point cloud
perturbations `ω.1 t + σ • ω.2 t`. -/
theorem cvarPrimeTraj_zero {d T : ℕ} (σ : ℝ) (ω : NoiseSpace d T) (t : Fin T) :
    cvarPrimeTraj (0 : Matrix (Fin d) (Fin d) ℝ) σ ω t = ω.1 t + σ • ω.2 t := by
  simp [cvarPrimeTraj]

/-- In the noiseless case `σ = 0`, `cvarSharpTraj` is an exact permutation of `varTrajectory`. -/
theorem cvarSharpTraj_zero_noise {d T : ℕ} (AStar : Matrix (Fin d) (Fin d) ℝ)
    (πStar : Equiv.Perm (Fin T)) (ω : NoiseSpace d T) (t : Fin T) :
    cvarSharpTraj AStar πStar 0 ω t = varTrajectory AStar ω.1 (πStar t) := by
  simp [cvarSharpTraj, cvarPrimeTraj]

private noncomputable def coordPastDiff {d T : ℕ} (i₀ : Fin d)
    (AStar : Matrix (Fin d) (Fin d) ℝ) (S : Finset (Fin T)) (s t : Fin T) :
    (S → EuclideanSpace ℝ (Fin d)) → ℝ := fun g ↦
  ((∑ r ∈ Finset.univ.filter (fun r : Fin T ↦ (r : ℕ) ≤ (s : ℕ)),
      (AStar ^ ((s : ℕ) - (r : ℕ))).toEuclideanLin (if hr : r ∈ S then g ⟨r, hr⟩ else 0)) -
    (∑ r ∈ Finset.univ.filter (fun r : Fin T ↦ (r : ℕ) < (t : ℕ)),
      (AStar ^ ((t : ℕ) - (r : ℕ))).toEuclideanLin (if hr : r ∈ S then g ⟨r, hr⟩ else 0))) i₀

private lemma measurable_coordPastDiff {d T : ℕ} (i₀ : Fin d)
    (AStar : Matrix (Fin d) (Fin d) ℝ) (S : Finset (Fin T)) (s t : Fin T) :
    Measurable (coordPastDiff i₀ AStar S s t) := by
  classical
  have hterm (r : Fin T) :
      Measurable (fun g : S → EuclideanSpace ℝ (Fin d) ↦
        if hr : r ∈ S then g ⟨r, hr⟩ else 0) := by
    by_cases hr : r ∈ S
    · simp only [hr, ↓reduceDIte]; exact measurable_pi_apply (⟨r, hr⟩ : S)
    · simp [hr]
  refine (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i₀).measurable.comp ?_
  refine Measurable.sub (Finset.measurable_sum _ fun r _ ↦ ?_)
    (Finset.measurable_sum _ fun r _ ↦ ?_)
  · exact ((AStar ^ ((s : ℕ) - (r : ℕ))).toEuclideanLin.continuous_of_finiteDimensional
      ).measurable.comp (hterm r)
  · exact ((AStar ^ ((t : ℕ) - (r : ℕ))).toEuclideanLin.continuous_of_finiteDimensional
      ).measurable.comp (hterm r)

private lemma measure_indep_eq_zero_of_nullSingleton {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : Measurable X)
    (hY : Measurable Y) (hindep : IndepFun X Y μ)
    (hno_atoms : NullSingletonClass (μ.map Y)) : μ {ω | X ω = Y ω} = 0 := by
  have hprod := hindep.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
  have hdiag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hset : {ω | X ω = Y ω} = (fun ω ↦ (X ω, Y ω)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := rfl
  rw [hset, ← Measure.map_apply (hX.prodMk hY) hdiag, hprod, Measure.measure_prod_null hdiag]
  refine ae_of_all _ fun x ↦ ?_
  have hpre_x : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
  change (μ.map Y) (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0
  rw [hpre_x]; exact @measure_singleton _ _ _ hno_atoms x

private lemma pastDiff_eq_eval_of_eq {d T : ℕ} (AStar : Matrix (Fin d) (Fin d) ℝ)
    {s t : Fin T} (hst : s < t) (ω : NoiseSpace d T)
    (hω : varTrajectory AStar ω.1 t = varTrajectory AStar ω.1 s) :
    (∑ r ∈ Finset.univ.filter (fun r : Fin T ↦ (r : ℕ) ≤ (s : ℕ)),
        (AStar ^ ((s : ℕ) - (r : ℕ))).toEuclideanLin
          (if _ : r ∈ Finset.univ.erase t then ω.1 r else 0)) -
      (∑ r ∈ Finset.univ.filter (fun r : Fin T ↦ (r : ℕ) < (t : ℕ)),
        (AStar ^ ((t : ℕ) - (r : ℕ))).toEuclideanLin
          (if _ : r ∈ Finset.univ.erase t then ω.1 r else 0)) = ω.1 t := by
  let S : Finset (Fin T) := Finset.univ.erase t
  have hsplit_t :
      varTrajectory AStar ω.1 t =
        ω.1 t + ∑ r ∈ Finset.univ.filter (fun r : Fin T ↦ (r : ℕ) < (t : ℕ)),
          (AStar ^ ((t : ℕ) - (r : ℕ))).toEuclideanLin (ω.1 r) := by
    rw [varTrajectory_apply, ← Finset.sum_filter (p := fun r : Fin T ↦ (r : ℕ) ≤ (t : ℕ))]
    have ht_mem : t ∈ Finset.univ.filter (fun r : Fin T ↦ (r : ℕ) ≤ (t : ℕ)) := by simp
    rw [← Finset.add_sum_erase _ _ ht_mem]; congr 1
    · simp
    · refine Finset.sum_congr ?_ fun r _ ↦ rfl
      ext r; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hne, hle⟩ ↦ lt_of_le_of_ne hle (Fin.val_ne_iff.mpr hne),
        fun hlt ↦ ⟨Fin.val_ne_iff.mp hlt.ne, hlt.le⟩⟩
  have h_s :
      varTrajectory AStar ω.1 s =
        ∑ r ∈ Finset.univ.filter (fun r : Fin T ↦ (r : ℕ) ≤ (s : ℕ)),
          (AStar ^ ((s : ℕ) - (r : ℕ))).toEuclideanLin (if _ : r ∈ S then ω.1 r else 0) := by
    rw [varTrajectory_apply, ← Finset.sum_filter (p := fun r : Fin T ↦ (r : ℕ) ≤ (s : ℕ))]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_mem : r ∈ S := Finset.mem_erase.mpr
      ⟨fun heq ↦ (not_le_of_gt hst) (heq ▸ (Finset.mem_filter.mp hr).2), Finset.mem_univ _⟩
    simp [hr_mem]
  have h_lt :
      ∑ r ∈ Finset.univ.filter (fun r : Fin T ↦ (r : ℕ) < (t : ℕ)),
          (AStar ^ ((t : ℕ) - (r : ℕ))).toEuclideanLin (ω.1 r) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin T ↦ (r : ℕ) < (t : ℕ)),
          (AStar ^ ((t : ℕ) - (r : ℕ))).toEuclideanLin (if _ : r ∈ S then ω.1 r else 0) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_mem : r ∈ S := Finset.mem_erase.mpr
      ⟨fun heq ↦ lt_irrefl _ (heq ▸ (Finset.mem_filter.mp hr).2), Finset.mem_univ _⟩
    simp [hr_mem]
  rw [← h_s, ← h_lt, ← hω, hsplit_t, add_sub_cancel_right]

private lemma nullSingleton_coord_eval_cvarNoiseMeasure {d T : ℕ} (i₀ : Fin d) (t : Fin T) :
    NullSingletonClass ((cvarNoiseMeasure d T).map (fun ω : NoiseSpace d T ↦ (ω.1 t) i₀)) := by
  have h1 := hasLaw_fst_eval_cvarNoiseMeasure d T t
  have h2 : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) ↦ x i₀)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) (gaussianReal 0 1) := by
    simpa [multivariateGaussian_zero_one] using
      (measurePreserving_eval_multivariateGaussian (ι := Fin d)
        (μ := (0 : EuclideanSpace ℝ (Fin d))) Matrix.PosSemidef.one (i := i₀))
  rw [(h2.hasLaw.fun_comp h1).map_eq]; exact nullSingletonClass_gaussianReal one_ne_zero

private lemma measure_varTrajectory_eq_self_of_lt {d T : ℕ} (hd : 0 < d)
    (AStar : Matrix (Fin d) (Fin d) ℝ) {s t : Fin T} (hst : s < t) :
    cvarNoiseMeasure d T {ω | varTrajectory AStar ω.1 t = varTrajectory AStar ω.1 s} = 0 := by
  let i₀ : Fin d := ⟨0, hd⟩; let S : Finset (Fin T) := Finset.univ.erase t
  let Tset : Finset (Fin T) := {t}
  have hindep_sets : IndepFun (fun (ω : NoiseSpace d T) (r : S) ↦ ω.1 r.1)
      (fun (ω : NoiseSpace d T) (r : Tset) ↦ ω.1 r.1) (cvarNoiseMeasure d T) :=
    (iIndepFun_fst_eval_cvarNoiseMeasure d T).indepFun_finset S Tset
      (Finset.disjoint_singleton_right.mpr (Finset.notMem_erase t _))
      fun r ↦ (measurable_pi_apply r).comp measurable_fst
  let projT : (Tset → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun g ↦ (g ⟨t, Finset.mem_singleton_self t⟩) i₀
  have hpast_meas := measurable_coordPastDiff i₀ AStar S s t
  have hproj_meas : Measurable projT :=
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i₀).comp
      (continuous_apply (⟨t, Finset.mem_singleton_self t⟩ : Tset))).measurable
  have hindep_real := hindep_sets.comp hpast_meas hproj_meas
  have hX_meas : Measurable ((coordPastDiff i₀ AStar S s t) ∘
      fun (ω : NoiseSpace d T) (r : S) ↦ ω.1 r.1) :=
    hpast_meas.comp (Measurable.of_eval fun r ↦ (measurable_pi_apply r.1).comp measurable_fst)
  have hY_meas : Measurable (projT ∘ fun (ω : NoiseSpace d T) (r : Tset) ↦ ω.1 r.1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i₀).measurable.comp
      ((measurable_pi_apply t).comp measurable_fst)
  have hXY_zero := measure_indep_eq_zero_of_nullSingleton hX_meas hY_meas hindep_real
    (nullSingleton_coord_eval_cvarNoiseMeasure i₀ t)
  refine measure_mono_null (fun ω hω ↦ ?_) hXY_zero
  exact congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i₀) (pastDiff_eq_eval_of_eq AStar hst ω hω)

/-- In dimension `d > 0`, distinct time indices `s ≠ t` of a `VAR(1)` trajectory agree with
probability `0`. -/
theorem measure_varTrajectory_eq_self_eq_zero {d T : ℕ} (hd : 0 < d)
    (AStar : Matrix (Fin d) (Fin d) ℝ) {s t : Fin T} (hst : s ≠ t) :
    cvarNoiseMeasure d T {ω | varTrajectory AStar ω.1 t = varTrajectory AStar ω.1 s} = 0 := by
  rcases lt_or_gt_of_ne hst with hlt | hgt
  · exact measure_varTrajectory_eq_self_of_lt hd AStar hlt
  · have heq :
        {ω : NoiseSpace d T | varTrajectory AStar ω.1 t = varTrajectory AStar ω.1 s} =
          {ω : NoiseSpace d T | varTrajectory AStar ω.1 s = varTrajectory AStar ω.1 t} := by
      ext ω; exact eq_comm
    rw [heq]; exact measure_varTrajectory_eq_self_of_lt hd AStar hgt

/-- In dimension `d > 0`, the `VAR(1)` trajectory `t ↦ varTrajectory AStar ω.1 t` is almost
surely injective on `Fin T`. -/
theorem ae_injective_varTrajectory {d T : ℕ} (hd : 0 < d) (AStar : Matrix (Fin d) (Fin d) ℝ) :
    ∀ᵐ ω ∂cvarNoiseMeasure d T, Function.Injective (varTrajectory AStar ω.1) := by
  have hall : ∀ᵐ ω ∂cvarNoiseMeasure d T,
      ∀ s t : Fin T, s ≠ t → varTrajectory AStar ω.1 t ≠ varTrajectory AStar ω.1 s := by
    rw [ae_all_iff]; intro s; rw [ae_all_iff]; intro t
    by_cases hst : s = t
    · exact ae_of_all _ fun _ hne ↦ absurd hst hne
    · have hnot :
          {ω : NoiseSpace d T | ¬ (s ≠ t → varTrajectory AStar ω.1 t ≠ varTrajectory AStar ω.1 s)} =
            {ω : NoiseSpace d T | varTrajectory AStar ω.1 t = varTrajectory AStar ω.1 s} := by
        ext ω; simp [hst]
      rw [ae_iff, hnot]; exact measure_varTrajectory_eq_self_eq_zero hd AStar hst
  filter_upwards [hall] with ω hω s t heq; by_contra hne; exact hω s t hne heq.symm

/-- In the noiseless case `σ = 0` with `d > 0`, almost surely `πStar` is the unique permutation
matching `cvarSharpTraj AStar πStar 0 ω` to `varTrajectory AStar ω.1`. -/
theorem ae_unique_perm_cvarSharpTraj_zero {d T : ℕ} (hd : 0 < d)
    (AStar : Matrix (Fin d) (Fin d) ℝ) (πStar : Equiv.Perm (Fin T)) :
    ∀ᵐ ω ∂cvarNoiseMeasure d T,
      ∀ π : Equiv.Perm (Fin T),
        (∀ t : Fin T, cvarSharpTraj AStar πStar 0 ω t = varTrajectory AStar ω.1 (π t)) ↔
          π = πStar := by
  filter_upwards [ae_injective_varTrajectory hd AStar] with ω hinj π; constructor
  · intro h; apply Equiv.ext; intro t
    have ht := h t; rw [cvarSharpTraj_zero_noise] at ht; exact (hinj ht).symm
  · intro h t; rw [h]; exact cvarSharpTraj_zero_noise AStar πStar ω t

/-- Over any probability space carrying noiseless `CVAR(1)` observations (`σ = 0`, `d > 0`),
almost surely `πStar` is the unique permutation aligning the columns of `XSharp` and `X`. -/
theorem IsCVARData.ae_unique_perm_of_sigma_zero {Ω : Type*} [MeasurableSpace Ω] {d T : ℕ}
    (hd : 0 < d) {X XSharp : Ω → Matrix (Fin d) (Fin T) ℝ}
    {AStar : Matrix (Fin d) (Fin d) ℝ} {πStar : Equiv.Perm (Fin T)} {μ : Measure Ω}
    (hdata : IsCVARData X XSharp AStar πStar 0 μ) :
    ∀ᵐ ω ∂μ,
      ∀ π : Equiv.Perm (Fin T),
        (∀ t : Fin T, colVec (XSharp ω) t = colVec (X ω) (π t)) ↔ π = πStar := by
  let S : Set (Matrix (Fin d) (Fin T) ℝ × Matrix (Fin d) (Fin T) ℝ) :=
    {M | ∀ π : Equiv.Perm (Fin T),
      (∀ t : Fin T, colVec M.2 t = colVec M.1 (π t)) ↔ π = πStar}
  have hS_meas : MeasurableSet S := by
    have heq : S = ⋂ π : Equiv.Perm (Fin T),
        let A : Set (Matrix (Fin d) (Fin T) ℝ × Matrix (Fin d) (Fin T) ℝ) :=
          {M | ∀ t : Fin T, colVec M.2 t = colVec M.1 (π t)}
        if π = πStar then A else Aᶜ := by
      ext M; simp only [S, Set.mem_iInter, Set.mem_ofPred_eq]
      refine forall_congr' fun π ↦ ?_; by_cases hπ : π = πStar <;> simp [hπ]
    rw [heq]; refine MeasurableSet.iInter fun π ↦ ?_
    have hA_closed : IsClosed
        {M : Matrix (Fin d) (Fin T) ℝ × Matrix (Fin d) (Fin T) ℝ |
          ∀ t : Fin T, colVec M.2 t = colVec M.1 (π t)} := by
      have hinter :
          {M : Matrix (Fin d) (Fin T) ℝ × Matrix (Fin d) (Fin T) ℝ |
            ∀ t : Fin T, colVec M.2 t = colVec M.1 (π t)} =
          ⋂ t : Fin T, {M | colVec M.2 t = colVec M.1 (π t)} := by ext M; simp
      rw [hinter]
      exact isClosed_iInter fun t ↦ isClosed_eq ((continuous_colVec t).comp continuous_snd)
        ((continuous_colVec (π t)).comp continuous_fst)
    by_cases hπ : π = πStar
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hπ h]; exact hA_closed.measurableSet
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hπ]; exact hA_closed.measurableSet.compl
  have hcanon : cvarNoiseMeasure d T {ω | cvarObsMap AStar πStar 0 ω ∈ S}ᶜ = 0 := by
    have hc : {ω : NoiseSpace d T | cvarObsMap AStar πStar 0 ω ∈ S}ᶜ =
        {ω : NoiseSpace d T | ¬ (cvarObsMap AStar πStar 0 ω ∈ S)} := rfl
    rw [hc, ← ae_iff]
    filter_upwards [ae_unique_perm_cvarSharpTraj_zero hd AStar πStar] with ω hω π
    simpa [S, cvarObsMap_apply] using hω π
  rw [ae_iff]
  have hcompl : {ω | ¬ ∀ π : Equiv.Perm (Fin T),
      (∀ t : Fin T, colVec (XSharp ω) t = colVec (X ω) (π t)) ↔ π = πStar} =
      {ω | (X ω, XSharp ω) ∈ Sᶜ} := rfl
  rw [hcompl, hdata.measure_eq hS_meas.compl]; exact hcanon

end SectionOneRemarks

/-! ### 3. Similarity matrix, linear assignment estimator, error metrics, and relaxations -/

section LinearAssignment

/-- The similarity matrix `W = (X^\#)ᵀ * X` whose `(t, s)` entry is `⟪x^\#_t, x_s⟫`. -/
def similarityMat {d T : ℕ} (X XSharp : Matrix (Fin d) (Fin T) ℝ) :
    Matrix (Fin T) (Fin T) ℝ := XSharpᵀ * X

/-- Definitional expansion of `similarityMat`. -/
lemma similarityMat_def {d T : ℕ} (X XSharp : Matrix (Fin d) (Fin T) ℝ) :
    similarityMat X XSharp = XSharpᵀ * X := rfl

/-- Entry `(t, s)` of `similarityMat X XSharp` is `⟪colVec XSharp t, colVec X s⟫`. -/
@[simp, grind =]
theorem similarityMat_apply {d T : ℕ} (X XSharp : Matrix (Fin d) (Fin T) ℝ) (t s : Fin T) :
    similarityMat X XSharp t s = ⟪colVec XSharp t, colVec X s⟫_ℝ := by
  simp only [similarityMat_def, Matrix.mul_apply, Matrix.transpose_apply, PiLp.inner_apply,
    colVec_apply, RCLike.inner_apply, conj_trivial, mul_comm]

section FrobeniusObj

open scoped Matrix.Norms.Frobenius

/-- Frobenius inner product adjointness:
`⟪XSharp * permMat π, X⟫_ℝ = ⟪permMat π, similarityMat X XSharp⟫_ℝ`. -/
theorem frobenius_inner_mul_permMat_eq_similarityMat {d T : ℕ}
    (X XSharp : Matrix (Fin d) (Fin T) ℝ) (π : Equiv.Perm (Fin T)) :
    ⟪XSharp * permMat π, X⟫_ℝ = ⟪permMat π, similarityMat X XSharp⟫_ℝ := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul, Matrix.mul_assoc, similarityMat_def]

/-- Pairing `permMat π` with `similarityMat X XSharp` sums `similarityMat X XSharp t (π t)`. -/
theorem frobenius_inner_permMat_similarityMat {d T : ℕ}
    (X XSharp : Matrix (Fin d) (Fin T) ℝ) (π : Equiv.Perm (Fin T)) :
    ⟪permMat π, similarityMat X XSharp⟫_ℝ = ∑ t : Fin T, similarityMat X XSharp t (π t) := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun t _ ↦ ?_; simp [permMat_apply]

/-- The linear assignment objective `⟪XSharp * permMat π, X⟫_ℝ` equals
`∑ t, similarityMat X XSharp t (π t)`. -/
theorem frobenius_inner_mul_permMat_eq_sum {d T : ℕ}
    (X XSharp : Matrix (Fin d) (Fin T) ℝ) (π : Equiv.Perm (Fin T)) :
    ⟪XSharp * permMat π, X⟫_ℝ = ∑ t : Fin T, similarityMat X XSharp t (π t) := by
  rw [frobenius_inner_mul_permMat_eq_similarityMat, frobenius_inner_permMat_similarityMat]

/-- Column-inner-product form of the linear assignment objective:
`⟪XSharp * permMat π, X⟫_ℝ = ∑ t, ⟪colVec XSharp (π.symm t), colVec X t⟫_ℝ`. -/
theorem frobenius_inner_mul_permMat_eq_sum_colVec {d T : ℕ}
    (X XSharp : Matrix (Fin d) (Fin T) ℝ) (π : Equiv.Perm (Fin T)) :
    ⟪XSharp * permMat π, X⟫_ℝ = ∑ t : Fin T, ⟪colVec XSharp (π.symm t), colVec X t⟫_ℝ := by
  rw [frobenius_inner_eq_sum_colVec]; simp_rw [colVec_mul_permMat]

end FrobeniusObj

/-- The similarity matrix `similarityMat` is continuous in `(X, XSharp)`. -/
@[fun_prop]
theorem continuous_similarityMat {d T : ℕ} :
    Continuous (fun p : Matrix (Fin d) (Fin T) ℝ × Matrix (Fin d) (Fin T) ℝ ↦
      similarityMat p.1 p.2) := by
  simp_rw [similarityMat_def]; exact (continuous_snd.matrix_transpose).matrix_mul continuous_fst

/-- The similarity matrix `similarityMat` is Borel measurable in `(X, XSharp)`. -/
@[fun_prop]
theorem measurable_similarityMat {d T : ℕ} :
    Measurable (fun p : Matrix (Fin d) (Fin T) ℝ × Matrix (Fin d) (Fin T) ℝ ↦
      similarityMat p.1 p.2) := continuous_similarityMat.measurable

section LAOpt

open scoped Matrix.Norms.Frobenius

/-- Optimality predicate for the linear assignment estimator: `πHat` maximizes
`⟪XSharp * permMat π, X⟫_ℝ` over `Equiv.Perm (Fin T)`. -/
def IsLAEstimator {d T : ℕ} (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (πHat : Equiv.Perm (Fin T)) : Prop :=
  ∀ π : Equiv.Perm (Fin T), ⟪XSharp * permMat π, X⟫_ℝ ≤ ⟪XSharp * permMat πHat, X⟫_ℝ

/-- Unfolding equivalence for `IsLAEstimator`. -/
@[simp, grind =]
lemma isLAEstimator_iff {d T : ℕ} (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (πHat : Equiv.Perm (Fin T)) :
    IsLAEstimator X XSharp πHat ↔
      ∀ π : Equiv.Perm (Fin T), ⟪XSharp * permMat π, X⟫_ℝ ≤ ⟪XSharp * permMat πHat, X⟫_ℝ :=
  Iff.rfl

/-- Characterization of `IsLAEstimator` via `similarityMat`. -/
theorem isLAEstimator_iff_similarityMat {d T : ℕ} (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (πHat : Equiv.Perm (Fin T)) :
    IsLAEstimator X XSharp πHat ↔
      ∀ π : Equiv.Perm (Fin T),
        ∑ t : Fin T, similarityMat X XSharp t (π t) ≤
          ∑ t : Fin T, similarityMat X XSharp t (πHat t) := by
  simp_rw [isLAEstimator_iff, frobenius_inner_mul_permMat_eq_sum]

/-- Existence of a linear assignment estimator for any pair of data matrices `(X, XSharp)`. -/
theorem exists_isLAEstimator {d T : ℕ} (X XSharp : Matrix (Fin d) (Fin T) ℝ) :
    ∃ πHat : Equiv.Perm (Fin T), IsLAEstimator X XSharp πHat := by
  obtain ⟨πHat, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun π : Equiv.Perm (Fin T) ↦ ⟪XSharp * permMat π, X⟫_ℝ) Finset.univ_nonempty
  exact ⟨πHat, fun π ↦ hmax π (Finset.mem_univ π)⟩

end LAOpt

/-- Discrete measurable space on `Equiv.Perm (Fin T)`, scoped to `Papers.«arxiv-2511.18553»`. -/
scoped instance instMeasurableSpacePerm (T : ℕ) : MeasurableSpace (Equiv.Perm (Fin T)) := ⊤

/-- Canonical Borel-measurable linear assignment estimator selecting the maximizing permutation
with smallest index under `Fintype.equivFin (Equiv.Perm (Fin T))`. -/
noncomputable def laEstimator {d T : ℕ} (X XSharp : Matrix (Fin d) (Fin T) ℝ) :
    Equiv.Perm (Fin T) := by
  classical
  let e := Fintype.equivFin (Equiv.Perm (Fin T))
  let S := Finset.univ.filter fun k ↦ IsLAEstimator X XSharp (e.symm k)
  have hS : S.Nonempty := by
    obtain ⟨πHat, hπHat⟩ := exists_isLAEstimator X XSharp
    exact ⟨e πHat, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hπHat⟩⟩
  exact e.symm (S.min' hS)

/-- `laEstimator X XSharp` satisfies `IsLAEstimator`. -/
theorem isLAEstimator_laEstimator {d T : ℕ} (X XSharp : Matrix (Fin d) (Fin T) ℝ) :
    IsLAEstimator X XSharp (laEstimator X XSharp) := by
  classical
  unfold laEstimator
  let e := Fintype.equivFin (Equiv.Perm (Fin T))
  let S := Finset.univ.filter fun k ↦ IsLAEstimator X XSharp (e.symm k)
  have hS : S.Nonempty := by
    obtain ⟨πHat, hπHat⟩ := exists_isLAEstimator X XSharp
    exact ⟨e πHat, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hπHat⟩⟩
  have hmem := Finset.min'_mem S hS; rw [Finset.mem_filter] at hmem; exact hmem.2

private lemma laEstimator_eq_iff {d T : ℕ} (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (π : Equiv.Perm (Fin T)) :
    laEstimator X XSharp = π ↔
      IsLAEstimator X XSharp π ∧
        ∀ τ : Equiv.Perm (Fin T),
          Fintype.equivFin (Equiv.Perm (Fin T)) τ < Fintype.equivFin (Equiv.Perm (Fin T)) π →
            ∑ t : Fin T, similarityMat X XSharp t (τ t) <
              ∑ t : Fin T, similarityMat X XSharp t (π t) := by
  classical
  let e := Fintype.equivFin (Equiv.Perm (Fin T))
  let S := Finset.univ.filter fun k ↦ IsLAEstimator X XSharp (e.symm k)
  have hS : S.Nonempty := by
    obtain ⟨πHat, hπHat⟩ := exists_isLAEstimator X XSharp
    exact ⟨e πHat, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hπHat⟩⟩
  have hla : laEstimator X XSharp = e.symm (S.min' hS) := rfl
  constructor
  · intro heq; have hbest : IsLAEstimator X XSharp π := heq ▸ isLAEstimator_laEstimator X XSharp
    refine ⟨hbest, fun τ hlt ↦ ?_⟩
    rw [← frobenius_inner_mul_permMat_eq_sum, ← frobenius_inner_mul_permMat_eq_sum]
    by_contra hle; rw [not_lt] at hle
    have hτ : IsLAEstimator X XSharp τ := fun σ ↦ (hbest σ).trans hle
    have hτ_mem : e τ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [e] using hτ⟩
    have hmin_le : S.min' hS ≤ e τ := Finset.min'_le S (e τ) hτ_mem
    have hmin_eq : S.min' hS = e π := by
      have h1 := congrArg e (hla.symm.trans heq); simpa [e] using h1
    change e τ < e π at hlt; exact (not_lt_of_ge (hmin_eq ▸ hmin_le)) hlt
  · rintro ⟨hbest, hstrict⟩
    have hπ_mem : e π ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [e] using hbest⟩
    have hmin_eq : S.min' hS = e π := by
      apply le_antisymm
      · exact Finset.min'_le S (e π) hπ_mem
      · refine Finset.le_min' S hS (e π) fun k hk ↦ ?_
        rw [Finset.mem_filter] at hk; by_contra hlt
        have hk' := hstrict (e.symm k) (by simpa [e] using lt_of_not_ge hlt)
        have hbad := (isLAEstimator_iff_similarityMat X XSharp (e.symm k)).mp hk.2 π; linarith
    rw [hla, hmin_eq, Equiv.symm_apply_apply]

/-- The canonical linear assignment estimator `laEstimator` is jointly Borel measurable in
`(X, XSharp)`. -/
@[fun_prop]
theorem measurable_laEstimator {d T : ℕ} :
    Measurable (fun p : Matrix (Fin d) (Fin T) ℝ × Matrix (Fin d) (Fin T) ℝ ↦
      laEstimator p.1 p.2) := by
  classical
  have hobj_cont (π : Equiv.Perm (Fin T)) :
      Continuous (fun p : Matrix (Fin d) (Fin T) ℝ × Matrix (Fin d) (Fin T) ℝ ↦
        ∑ t : Fin T, similarityMat p.1 p.2 t (π t)) :=
    continuous_finsetSum Finset.univ fun t _ ↦
      (continuous_apply (π t)).comp ((continuous_apply t).comp continuous_similarityMat)
  have hsingleton (π : Equiv.Perm (Fin T)) :
      MeasurableSet {p : Matrix (Fin d) (Fin T) ℝ × Matrix (Fin d) (Fin T) ℝ |
        laEstimator p.1 p.2 = π} := by
    have heq : {p : Matrix (Fin d) (Fin T) ℝ × Matrix (Fin d) (Fin T) ℝ |
          laEstimator p.1 p.2 = π} =
        (⋂ τ : Equiv.Perm (Fin T),
          {p | ∑ t : Fin T, similarityMat p.1 p.2 t (τ t) ≤
            ∑ t : Fin T, similarityMat p.1 p.2 t (π t)}) ∩
        (⋂ τ : Equiv.Perm (Fin T),
          ⋂ (_ : Fintype.equivFin (Equiv.Perm (Fin T)) τ <
              Fintype.equivFin (Equiv.Perm (Fin T)) π),
            {p | ∑ t : Fin T, similarityMat p.1 p.2 t (τ t) <
              ∑ t : Fin T, similarityMat p.1 p.2 t (π t)}) := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, laEstimator_eq_iff,
        isLAEstimator_iff_similarityMat]
    rw [heq]; refine MeasurableSet.inter ?_ ?_
    · exact MeasurableSet.iInter fun τ ↦ (isClosed_le (hobj_cont τ) (hobj_cont π)).measurableSet
    · exact MeasurableSet.iInter fun τ ↦ MeasurableSet.iInter fun _ ↦
        (isOpen_lt (hobj_cont τ) (hobj_cont π)).measurableSet
  intro s _
  have hs_eq : (fun p : Matrix (Fin d) (Fin T) ℝ × Matrix (Fin d) (Fin T) ℝ ↦
        laEstimator p.1 p.2) ⁻¹' s =
      ⋃ π ∈ s, {p | laEstimator p.1 p.2 = π} := by ext p; simp
  rw [hs_eq]; exact MeasurableSet.biUnion (Set.to_countable s) fun π _ ↦ hsingleton π

end LinearAssignment

section ErrorMetrics

/-- The set of time indices `t ∈ Fin T` mismatched between `πHat` and `πStar`. -/
def mismatchSet {T : ℕ} (πHat πStar : Equiv.Perm (Fin T)) : Finset (Fin T) :=
  Finset.univ.filter (fun t ↦ πHat t ≠ πStar t)

/-- Definitional expansion of `mismatchSet`. -/
lemma mismatchSet_def {T : ℕ} (πHat πStar : Equiv.Perm (Fin T)) :
    mismatchSet πHat πStar = Finset.univ.filter (fun t ↦ πHat t ≠ πStar t) := rfl

/-- Membership characterization for `mismatchSet`. -/
@[simp, grind =]
lemma mem_mismatchSet_iff {T : ℕ} (πHat πStar : Equiv.Perm (Fin T)) (t : Fin T) :
    t ∈ mismatchSet πHat πStar ↔ πHat t ≠ πStar t := by simp [mismatchSet_def]

/-- The mismatch set of a permutation with itself is empty. -/
@[simp]
lemma mismatchSet_self {T : ℕ} (π : Equiv.Perm (Fin T)) : mismatchSet π π = ∅ := by ext t; simp

/-- `mismatchSet` is symmetric in its two permutation arguments. -/
lemma mismatchSet_comm {T : ℕ} (π₁ π₂ : Equiv.Perm (Fin T)) :
    mismatchSet π₁ π₂ = mismatchSet π₂ π₁ := by ext t; simp [ne_comm]

/-- `mismatchSet πHat πStar` is empty if and only if `πHat = πStar`. -/
@[simp]
lemma mismatchSet_eq_empty_iff {T : ℕ} (πHat πStar : Equiv.Perm (Fin T)) :
    mismatchSet πHat πStar = ∅ ↔ πHat = πStar := by simp [Finset.ext_iff, Equiv.Perm.ext_iff]

/-- The number of mismatches is at most `T`. -/
lemma card_mismatchSet_le {T : ℕ} (πHat πStar : Equiv.Perm (Fin T)) :
    (mismatchSet πHat πStar).card ≤ T := by
  simpa using Finset.card_le_univ (mismatchSet πHat πStar)

section FrobeniusErrorMetrics

open scoped Matrix.Norms.Frobenius

/-- The permutation recovery fraction `⟪P, PStar⟫_ℝ / T`. -/
noncomputable def recoveryFraction {T : ℕ} (P PStar : Matrix (Fin T) (Fin T) ℝ) : ℝ :=
  ⟪P, PStar⟫_ℝ / (T : ℝ)

/-- Definitional expansion of `recoveryFraction`. -/
lemma recoveryFraction_def {T : ℕ} (P PStar : Matrix (Fin T) (Fin T) ℝ) :
    recoveryFraction P PStar = ⟪P, PStar⟫_ℝ / (T : ℝ) := rfl

/-- The Frobenius inner product of two permutation matrices equals `T` minus the number of
mismatches. -/
theorem frobenius_inner_permMat_eq_sub_card_mismatchSet {T : ℕ}
    (πHat πStar : Equiv.Perm (Fin T)) :
    ⟪permMat πHat, permMat πStar⟫_ℝ = (T : ℝ) - ((mismatchSet πHat πStar).card : ℝ) := by
  have hinner :
      ⟪permMat πHat, permMat πStar⟫_ℝ =
        ((Finset.univ.filter (fun t : Fin T ↦ πHat t = πStar t)).card : ℝ) := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    have hsum :
        (∑ t : Fin T, ∑ s : Fin T, permMat πHat t s * permMat πStar t s) =
          ∑ t : Fin T, if πHat t = πStar t then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [Finset.sum_eq_single (πHat t)]
      · simp [permMat_apply]
      · intro s _ hs; simp [permMat_apply, hs]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    rw [hsum, Finset.sum_boole]
  have hpart :
      (Finset.univ.filter (fun t : Fin T ↦ πHat t = πStar t)).card +
          (mismatchSet πHat πStar).card = T := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin T)))
      (p := fun t ↦ πHat t = πStar t)
    simpa [mismatchSet_def] using h
  rw [hinner]
  have hpartR :
      ((Finset.univ.filter (fun t : Fin T ↦ πHat t = πStar t)).card : ℝ) +
        ((mismatchSet πHat πStar).card : ℝ) = (T : ℝ) := by exact_mod_cast hpart
  linarith

/-- For `0 < T`, the recovery fraction of `permMat πHat` relative to `permMat πStar` equals
`1 - (mismatchSet πHat πStar).card / T`. -/
theorem recoveryFraction_permMat {T : ℕ} (hT : 0 < T) (πHat πStar : Equiv.Perm (Fin T)) :
    recoveryFraction (permMat πHat) (permMat πStar) =
      1 - ((mismatchSet πHat πStar).card : ℝ) / (T : ℝ) := by
  have hTR : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  rw [recoveryFraction_def, frobenius_inner_permMat_eq_sub_card_mismatchSet, sub_div, div_self hTR]

/-- For `0 < T`, the recovery fraction of `permMat π` with itself is `1`. -/
theorem recoveryFraction_permMat_self {T : ℕ} (hT : 0 < T) (π : Equiv.Perm (Fin T)) :
    recoveryFraction (permMat π) (permMat π) = 1 := by
  rw [recoveryFraction_permMat hT π π, mismatchSet_self]; simp

/-- Matrix mean squared error `‖A - AStar‖ ^ 2 / d` using the Frobenius norm. -/
noncomputable def mseMat {d : ℕ} (A AStar : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ‖A - AStar‖ ^ 2 / (d : ℝ)

/-- Definitional expansion of `mseMat`. -/
lemma mseMat_def {d : ℕ} (A AStar : Matrix (Fin d) (Fin d) ℝ) :
    mseMat A AStar = ‖A - AStar‖ ^ 2 / (d : ℝ) := rfl

/-- `mseMat` is always nonnegative. -/
theorem mseMat_nonneg {d : ℕ} (A AStar : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ mseMat A AStar := by
  rw [mseMat_def]; positivity

/-- The mean squared error of a matrix relative to itself is zero. -/
@[simp]
theorem mseMat_self {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : mseMat A A = 0 := by simp [mseMat_def]

/-- `mseMat` is symmetric in its two matrix arguments. -/
theorem mseMat_comm {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) : mseMat A B = mseMat B A := by
  rw [mseMat_def, mseMat_def, norm_sub_rev]

/-- For `0 < d`, `mseMat A AStar = 0` if and only if `A = AStar`. -/
theorem mseMat_eq_zero_iff {d : ℕ} (hd : 0 < d) (A AStar : Matrix (Fin d) (Fin d) ℝ) :
    mseMat A AStar = 0 ↔ A = AStar := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [mseMat_def, div_eq_zero_iff, or_iff_left hdR, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

end FrobeniusErrorMetrics

end ErrorMetrics

section ConvexRelaxations

/-- The hyperplane relaxation `{Z ∈ ℝ^{T × T} : 1ᵀ Z 1 = T}`. -/
def hyperplaneConstraint (T : ℕ) : Set (Matrix (Fin T) (Fin T) ℝ) :=
  {Z | ∑ t : Fin T, ∑ s : Fin T, Z t s = (T : ℝ)}

/-- Definitional expansion of `hyperplaneConstraint`. -/
lemma hyperplaneConstraint_def (T : ℕ) :
    hyperplaneConstraint T = {Z : Matrix (Fin T) (Fin T) ℝ |
      ∑ t : Fin T, ∑ s : Fin T, Z t s = (T : ℝ)} := rfl

/-- Membership characterization for `hyperplaneConstraint`. -/
@[simp, grind =]
lemma mem_hyperplaneConstraint_iff {T : ℕ} (Z : Matrix (Fin T) (Fin T) ℝ) :
    Z ∈ hyperplaneConstraint T ↔ ∑ t : Fin T, ∑ s : Fin T, Z t s = (T : ℝ) := Iff.rfl

/-- Matrix-vector characterization `1 ⬝ᵥ (Z *ᵥ 1) = T` for `hyperplaneConstraint`. -/
lemma mem_hyperplaneConstraint_iff_dotProduct {T : ℕ} (Z : Matrix (Fin T) (Fin T) ℝ) :
    Z ∈ hyperplaneConstraint T ↔ (1 : Fin T → ℝ) ⬝ᵥ (Z *ᵥ 1) = (T : ℝ) := by
  simp [mem_hyperplaneConstraint_iff, dotProduct, Matrix.mulVec]

/-- The simplex relaxation `{Z ∈ ℝ^{T × T} : 1ᵀ Z 1 = T, Z ≥ 0}`. -/
def simplexConstraint (T : ℕ) : Set (Matrix (Fin T) (Fin T) ℝ) :=
  {Z | (∑ t : Fin T, ∑ s : Fin T, Z t s = (T : ℝ)) ∧ ∀ t s : Fin T, 0 ≤ Z t s}

/-- Definitional expansion of `simplexConstraint`. -/
lemma simplexConstraint_def (T : ℕ) :
    simplexConstraint T = {Z : Matrix (Fin T) (Fin T) ℝ |
      (∑ t : Fin T, ∑ s : Fin T, Z t s = (T : ℝ)) ∧ ∀ t s : Fin T, 0 ≤ Z t s} := rfl

/-- Membership characterization for `simplexConstraint`. -/
@[simp, grind =]
lemma mem_simplexConstraint_iff {T : ℕ} (Z : Matrix (Fin T) (Fin T) ℝ) :
    Z ∈ simplexConstraint T ↔
      (∑ t : Fin T, ∑ s : Fin T, Z t s = (T : ℝ)) ∧ ∀ t s : Fin T, 0 ≤ Z t s := Iff.rfl

/-- The Birkhoff polytope relaxation, consisting of `T × T` doubly stochastic matrices. -/
def birkhoffConstraint (T : ℕ) : Set (Matrix (Fin T) (Fin T) ℝ) :=
  (doublyStochastic ℝ (Fin T) : Set (Matrix (Fin T) (Fin T) ℝ))

/-- Definitional expansion of `birkhoffConstraint`. -/
lemma birkhoffConstraint_def (T : ℕ) :
    birkhoffConstraint T = (doublyStochastic ℝ (Fin T) : Set (Matrix (Fin T) (Fin T) ℝ)) := rfl

/-- Entrywise sum characterization of `birkhoffConstraint`. -/
@[simp, grind =]
lemma mem_birkhoffConstraint_iff {T : ℕ} (Z : Matrix (Fin T) (Fin T) ℝ) :
    Z ∈ birkhoffConstraint T ↔
      (∀ t s : Fin T, 0 ≤ Z t s) ∧ (∀ t : Fin T, ∑ s : Fin T, Z t s = 1) ∧
        (∀ s : Fin T, ∑ t : Fin T, Z t s = 1) := by
  rw [birkhoffConstraint_def, SetLike.mem_coe, mem_doublyStochastic_iff_sum]

/-- Matrix-vector characterization `Z ≥ 0`, `Z *ᵥ 1 = 1`, `1 ᵥ* Z = 1` of `birkhoffConstraint`. -/
lemma mem_birkhoffConstraint_iff_mulVec {T : ℕ} (Z : Matrix (Fin T) (Fin T) ℝ) :
    Z ∈ birkhoffConstraint T ↔ (∀ t s : Fin T, 0 ≤ Z t s) ∧ Z *ᵥ 1 = 1 ∧ 1 ᵥ* Z = 1 := by
  rw [birkhoffConstraint_def, SetLike.mem_coe, mem_doublyStochastic]

/-- Every permutation matrix lies in the Birkhoff polytope. -/
theorem permMatSet_subset_birkhoffConstraint (T : ℕ) : permMatSet T ⊆ birkhoffConstraint T := by
  rintro P ⟨π, rfl⟩; rw [birkhoffConstraint_def, SetLike.mem_coe, permMat_eq_permMatrix]
  exact permMatrix_mem_doublyStochastic

/-- Every doubly stochastic matrix lies in the simplex relaxation. -/
theorem birkhoffConstraint_subset_simplexConstraint (T : ℕ) :
    birkhoffConstraint T ⊆ simplexConstraint T := by
  intro Z hZ; rw [mem_birkhoffConstraint_iff] at hZ; refine ⟨?_, hZ.1⟩
  calc ∑ t : Fin T, ∑ s : Fin T, Z t s = ∑ _t : Fin T, (1 : ℝ) :=
        Finset.sum_congr rfl fun t _ ↦ hZ.2.1 t
    _ = (T : ℝ) := by simp

/-- Every simplex-constrained matrix lies in the hyperplane relaxation. -/
theorem simplexConstraint_subset_hyperplaneConstraint (T : ℕ) :
    simplexConstraint T ⊆ hyperplaneConstraint T := fun _ hZ ↦ hZ.1

/-- Every permutation matrix lies in the simplex relaxation. -/
theorem permMatSet_subset_simplexConstraint (T : ℕ) : permMatSet T ⊆ simplexConstraint T :=
  (permMatSet_subset_birkhoffConstraint T).trans (birkhoffConstraint_subset_simplexConstraint T)

/-- Every permutation matrix lies in the hyperplane relaxation. -/
theorem permMatSet_subset_hyperplaneConstraint (T : ℕ) : permMatSet T ⊆ hyperplaneConstraint T :=
  (permMatSet_subset_simplexConstraint T).trans (simplexConstraint_subset_hyperplaneConstraint T)

/-- The hyperplane relaxation `hyperplaneConstraint T` is convex. -/
theorem convex_hyperplaneConstraint (T : ℕ) : Convex ℝ (hyperplaneConstraint T) := by
  intro X hX Y hY a b _ _ hab; rw [mem_hyperplaneConstraint_iff] at hX hY ⊢
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hX, hY]
  calc a * (T : ℝ) + b * (T : ℝ) = (a + b) * (T : ℝ) := by ring
    _ = (T : ℝ) := by rw [hab, one_mul]

/-- The simplex relaxation `simplexConstraint T` is convex. -/
theorem convex_simplexConstraint (T : ℕ) : Convex ℝ (simplexConstraint T) := by
  intro X hX Y hY a b ha hb hab; rw [mem_simplexConstraint_iff] at hX hY ⊢
  refine ⟨?_, fun t s ↦ add_nonneg (mul_nonneg ha (hX.2 t s)) (mul_nonneg hb (hY.2 t s))⟩
  have hc := convex_hyperplaneConstraint T hX.1 hY.1 ha hb hab; simpa using hc

/-- The Birkhoff polytope `birkhoffConstraint T` is convex. -/
theorem convex_birkhoffConstraint (T : ℕ) : Convex ℝ (birkhoffConstraint T) :=
  convex_doublyStochastic

/-- **Birkhoff–von Neumann theorem**: the convex hull of the permutation matrices `permMatSet T`
is the Birkhoff polytope `birkhoffConstraint T`. -/
theorem convexHull_permMatSet_eq_birkhoffConstraint (T : ℕ) :
    convexHull ℝ (permMatSet T) = birkhoffConstraint T := by
  have hset : permMatSet T = {σ.permMatrix ℝ | σ : Equiv.Perm (Fin T)} := by
    ext P; simp [permMatSet_def, permMat_eq_permMatrix]
  rw [hset, birkhoffConstraint_def, doublyStochastic_eq_convexHull_permMatrix]

end ConvexRelaxations

end Papers.arxiv_2511_18553

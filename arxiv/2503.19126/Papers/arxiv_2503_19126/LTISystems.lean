module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maya V. Marmary, Christian Grussler,
   "Tractable Downfall of Basis Pursuit in Structured Sparse Optimization", arXiv:2503.19126,
   https://arxiv.org/abs/2503.19126, DOI: https://doi.org/10.1137/25m178122x. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_19126/README.md.
-/

public import PaperLib.Analysis.TotalPositivity.Basic
public import PaperLib.Analysis.TotalPositivity.CompoundMatrix
public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Papers.arxiv_2503_19126.SparseDuality

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Discrete-Time LTI System Matrices and Fuel-Optimal Sparse Control (arXiv:2503.19126)

Formalization of discrete-time linear time-invariant (LTI) system matrices (extended and
infinite-horizon controllability and observability operators, state-solution variation of constants,
causal impulse response, Hankel matrices, minimal realizations, factored-matrix Moore–Penrose
projections, and infinite-horizon sign consistency and total positivity characterizations) together
with the fuel-optimal sparse control reformulation from Marmary and Grussler (arXiv:2503.19126).

## Main declarations

- `Papers.arxiv_2503_19126.extControllabilityMatrix`,
  `Papers.arxiv_2503_19126.infControllabilityMatrix`,
  `Papers.arxiv_2503_19126.extObservabilityMatrix`,
  `Papers.arxiv_2503_19126.infObservabilityMatrix`,
  `Papers.arxiv_2503_19126.controlTrajectory_replicateCol_eq_pow_add_extControllabilityMatrix`:
  finite- and infinite-horizon single-input controllability/observability matrices and discrete-time
  state-solution formula.
- `Papers.arxiv_2503_19126.ltiImpulseResponse`, `Papers.arxiv_2503_19126.ltiHankelMatrix`,
  `Papers.arxiv_2503_19126.IsControllableVec`, `Papers.arxiv_2503_19126.IsObservableVec`,
  `Papers.arxiv_2503_19126.IsMinimalRealization`,
  `Papers.arxiv_2503_19126.rank_eq_of_mul_of_det_ne_zero`,
  `Papers.arxiv_2503_19126.pinv_submatrix_mul_of_factor`: causal LTI impulse response, Hankel
  factorization, determinant controllability/observability predicates, bridges to
  `Matrix.IsControllable` and `Matrix.IsObservable`, and factored-matrix rank/pseudoinverse
  identities.
- `Papers.arxiv_2503_19126.isSignConsistent_infControllabilityMatrix_iff`,
  `Papers.arxiv_2503_19126.isStrictlySignConsistent_infControllabilityMatrix_iff`,
  `Papers.arxiv_2503_19126.isTotallyNonnegOfOrder_infControllabilityMatrix_iff`,
  `Papers.arxiv_2503_19126.isTotallyPositiveOfOrder_infControllabilityMatrix_iff`:
  infinite-horizon `(S)SC_k` and `(S)TP_k` characterizations via all finite horizons `N ≥ k`, with
  transpose bridges for `infObservabilityMatrix`.
- `Papers.arxiv_2503_19126.IsFuelOptimalControl`, `Papers.arxiv_2503_19126.IsFuelBPControl`,
  `Papers.arxiv_2503_19126.isFuelOptimalControl_iff_isL0Minimizer`,
  `Papers.arxiv_2503_19126.isFuelBPControl_iff_isBPMinimizer`: fuel-optimal control reformulation
  as sparse recovery on `extControllabilityMatrix`.

## Source correspondence

- `\label{eq:ctrl_intro}`, `\label{eq:recov_state_fuel}` (`sec_intro.tex:29–50`):
  `IsFuelOptimalControl`, `IsFuelBPControl`, `isFuelOptimalControl_iff_isL0Minimizer`,
  `isFuelBPControl_iff_isBPMinimizer`.
- `\label{eq:LTI}`, `\label{eq:sol_state}` (`sec_prelim.tex:47–79`):
  `extControllabilityMatrix`, `infControllabilityMatrix`, `extObservabilityMatrix`,
  `infObservabilityMatrix`, `controlTrajectory_replicateCol_eq_pow_add_extControllabilityMatrix`,
  `ltiImpulseResponse`, `ltiHankelMatrix`, `ltiHankelMatrix_apply`, `IsControllableVec`,
  `isControllableVec_iff_isControllable`, `IsObservableVec`, `isObservableVec_iff_isObservable`,
  `IsMinimalRealization`.
- `sec_main.tex:19–21` (factored `V = L * R` rank and pseudoinverse projection):
  `rank_eq_of_mul_of_det_ne_zero`, `pinv_submatrix_mul_of_factor`.
- `sec_prelim.tex:118` (infinite-horizon `(S)SC_k` and `(S)TP_k` operators):
  `isSignConsistent_infControllabilityMatrix_iff`,
  `isStrictlySignConsistent_infControllabilityMatrix_iff`,
  `isTotallyNonnegOfOrder_infControllabilityMatrix_iff`,
  `isTotallyPositiveOfOrder_infControllabilityMatrix_iff`,
  `isSignConsistent_infObservabilityMatrix_forall_iff`,
  `isStrictlySignConsistent_infObservabilityMatrix_forall_iff`,
  `isTotallyNonnegOfOrder_infObservabilityMatrix_forall_iff`,
  `isTotallyPositiveOfOrder_infObservabilityMatrix_forall_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_19126

open Matrix

/-! ### Section 1: LTI Discrete-Time System Carriers and Bridges -/

section LTISemiring

variable {m : ℕ} {R : Type*} [Semiring R]

/-- The `N`-step extended controllability matrix `[b, A b, A^2 b, …, A^(N-1) b]` of a pair
`(A, b)`, with `(i, j)` entry `(A ^ j.1 *ᵥ b) i`. -/
def extControllabilityMatrix (N : ℕ) (A : Matrix (Fin m) (Fin m) R) (b : Fin m → R) :
    Matrix (Fin m) (Fin N) R :=
  Matrix.of fun i j ↦ (A ^ j.1 *ᵥ b) i

/-- Definitional unfolding of `extControllabilityMatrix`. -/
theorem extControllabilityMatrix_def (N : ℕ) (A : Matrix (Fin m) (Fin m) R) (b : Fin m → R) :
    extControllabilityMatrix N A b = Matrix.of fun i (j : Fin N) ↦ (A ^ j.1 *ᵥ b) i := by rfl

/-- Entrywise evaluation of `extControllabilityMatrix`. -/
@[simp, grind =] theorem extControllabilityMatrix_apply (N : ℕ)
    (A : Matrix (Fin m) (Fin m) R) (b : Fin m → R) (i : Fin m) (j : Fin N) :
    extControllabilityMatrix N A b i j = (A ^ j.1 *ᵥ b) i := by rfl

/-- Extracting the leading `r` columns (`r ≤ N`) of `extControllabilityMatrix N A b` yields
`extControllabilityMatrix r A b`. -/
@[simp, grind =] theorem extControllabilityMatrix_submatrix_castLE {r N : ℕ} (hr : r ≤ N)
    (A : Matrix (Fin m) (Fin m) R) (b : Fin m → R) :
    (extControllabilityMatrix N A b).submatrix id (Fin.castLE hr) =
      extControllabilityMatrix r A b := by
  ext i j
  simp

/-- The infinite-horizon controllability matrix `[b, A b, A^2 b, …]` indexed by `Fin m × ℕ`,
with `(i, j)` entry `(A ^ j *ᵥ b) i`. -/
def infControllabilityMatrix (A : Matrix (Fin m) (Fin m) R) (b : Fin m → R) :
    Matrix (Fin m) ℕ R :=
  Matrix.of fun i j ↦ (A ^ j *ᵥ b) i

/-- Definitional unfolding of `infControllabilityMatrix`. -/
theorem infControllabilityMatrix_def (A : Matrix (Fin m) (Fin m) R) (b : Fin m → R) :
    infControllabilityMatrix A b = Matrix.of fun i (j : ℕ) ↦ (A ^ j *ᵥ b) i := by rfl

/-- Entrywise evaluation of `infControllabilityMatrix`. -/
@[simp, grind =] theorem infControllabilityMatrix_apply (A : Matrix (Fin m) (Fin m) R)
    (b : Fin m → R) (i : Fin m) (j : ℕ) :
    infControllabilityMatrix A b i j = (A ^ j *ᵥ b) i := by rfl

/-- Restricting `infControllabilityMatrix A b` to its first `N` columns recovers
`extControllabilityMatrix N A b`. -/
@[simp, grind =] theorem infControllabilityMatrix_submatrix_val (N : ℕ)
    (A : Matrix (Fin m) (Fin m) R) (b : Fin m → R) :
    (infControllabilityMatrix A b).submatrix id (fun j : Fin N ↦ j.1) =
      extControllabilityMatrix N A b := by
  ext i j
  simp

/-- The `N`-step extended observability matrix `(extControllabilityMatrix N Aᵀ c)ᵀ` of `(A, c)`. -/
def extObservabilityMatrix (N : ℕ) (A : Matrix (Fin m) (Fin m) R) (c : Fin m → R) :
    Matrix (Fin N) (Fin m) R :=
  (extControllabilityMatrix N Aᵀ c)ᵀ

/-- Definitional unfolding of `extObservabilityMatrix`. -/
theorem extObservabilityMatrix_def (N : ℕ) (A : Matrix (Fin m) (Fin m) R) (c : Fin m → R) :
    extObservabilityMatrix N A c = (extControllabilityMatrix N Aᵀ c)ᵀ := by rfl

/-- Entrywise evaluation of `extObservabilityMatrix`. -/
@[simp, grind =] theorem extObservabilityMatrix_apply (N : ℕ) (A : Matrix (Fin m) (Fin m) R)
    (c : Fin m → R) (j : Fin N) (i : Fin m) :
    extObservabilityMatrix N A c j i = (Aᵀ ^ j.1 *ᵥ c) i := by
  rw [extObservabilityMatrix_def, transpose_apply, extControllabilityMatrix_apply]

/-- The infinite-horizon observability matrix `(infControllabilityMatrix Aᵀ c)ᵀ` indexed by
`ℕ × Fin m`. -/
def infObservabilityMatrix (A : Matrix (Fin m) (Fin m) R) (c : Fin m → R) :
    Matrix ℕ (Fin m) R :=
  (infControllabilityMatrix Aᵀ c)ᵀ

/-- Definitional unfolding of `infObservabilityMatrix`. -/
theorem infObservabilityMatrix_def (A : Matrix (Fin m) (Fin m) R) (c : Fin m → R) :
    infObservabilityMatrix A c = (infControllabilityMatrix Aᵀ c)ᵀ := by rfl

/-- Entrywise evaluation of `infObservabilityMatrix`. -/
@[simp, grind =] theorem infObservabilityMatrix_apply (A : Matrix (Fin m) (Fin m) R)
    (c : Fin m → R) (j : ℕ) (i : Fin m) :
    infObservabilityMatrix A c j i = (Aᵀ ^ j *ᵥ c) i := by
  rw [infObservabilityMatrix_def, transpose_apply, infControllabilityMatrix_apply]

/-- Restricting `infObservabilityMatrix A c` to its first `N` rows recovers
`extObservabilityMatrix N A c`. -/
@[simp, grind =] theorem infObservabilityMatrix_submatrix_val (N : ℕ)
    (A : Matrix (Fin m) (Fin m) R) (c : Fin m → R) :
    (infObservabilityMatrix A c).submatrix (fun j : Fin N ↦ j.1) id =
      extObservabilityMatrix N A c := by
  ext j i
  simp

/-- Causal discrete-time impulse response `g(t) = c ⬝ᵥ (A^(t - 1) *ᵥ b)` for `t > 0` and `0` for
`t ≤ 0`. -/
def ltiImpulseResponse (A : Matrix (Fin m) (Fin m) R) (b c : Fin m → R) (t : ℤ) : R :=
  if 0 < t then c ⬝ᵥ (A ^ (t.toNat - 1) *ᵥ b) else 0

/-- Definitional unfolding of `ltiImpulseResponse`. -/
theorem ltiImpulseResponse_def (A : Matrix (Fin m) (Fin m) R) (b c : Fin m → R) (t : ℤ) :
    ltiImpulseResponse A b c t = if 0 < t then c ⬝ᵥ (A ^ (t.toNat - 1) *ᵥ b) else 0 := by rfl

/-- Causality of `ltiImpulseResponse`: `g(t) = 0` for all `t ≤ 0`. -/
@[simp, grind =] theorem ltiImpulseResponse_of_nonpos (A : Matrix (Fin m) (Fin m) R)
    (b c : Fin m → R) {t : ℤ} (ht : t ≤ 0) :
    ltiImpulseResponse A b c t = 0 := by simp [ltiImpulseResponse, not_lt.mpr ht]

/-- Evaluation of `ltiImpulseResponse` at positive integer time `(k : ℤ) + 1`. -/
@[simp, grind =]
theorem ltiImpulseResponse_natCast_add_one (A : Matrix (Fin m) (Fin m) R) (b c : Fin m → R)
    (k : ℕ) :
    ltiImpulseResponse A b c ((k : ℤ) + 1) = c ⬝ᵥ (A ^ k *ᵥ b) := by
  have hpos : (0 : ℤ) < (k : ℤ) + 1 := by omega
  rw [ltiImpulseResponse]
  simp [hpos]

/-- Evaluation of `ltiImpulseResponse` at cast successor time `((k + 1 : ℕ) : ℤ)`. -/
theorem ltiImpulseResponse_natCast_succ (A : Matrix (Fin m) (Fin m) R) (b c : Fin m → R) (k : ℕ) :
    ltiImpulseResponse A b c ((k + 1 : ℕ) : ℤ) = c ⬝ᵥ (A ^ k *ᵥ b) := by
  simp

end LTISemiring

section LTICommRing

variable {m : ℕ} {R : Type*} [CommRing R]

/-- At horizon `N = m`, `extControllabilityMatrix m A b` agrees with
`Matrix.controllabilityVectorMatrix A b` up to the canonical index equivalence
`Fin m ≃ Fin (Fintype.card (Fin m))`. -/
theorem extControllabilityMatrix_eq_submatrix_controllabilityVectorMatrix
    (A : Matrix (Fin m) (Fin m) R) (b : Fin m → R) :
    extControllabilityMatrix m A b =
      (controllabilityVectorMatrix A b).submatrix id (finCongr (Fintype.card_fin m)).symm := by
  ext i j
  simp [controllabilityVectorMatrix_apply]

/-- Entrywise bridge between `extControllabilityMatrix m A b` and
`Matrix.controllabilityVectorMatrix A b`. -/
theorem extControllabilityMatrix_self_apply_eq_controllabilityVectorMatrix
    (A : Matrix (Fin m) (Fin m) R) (b : Fin m → R) (i j : Fin m) :
    extControllabilityMatrix m A b i j =
      controllabilityVectorMatrix A b i ((finCongr (Fintype.card_fin m)).symm j) := by
  simp [controllabilityVectorMatrix_apply]

/-- Discrete-time state-solution formula expressing `Matrix.controlTrajectory` for a single-input
system `x(t + 1) = A x(t) + b u(t)` in terms of `extControllabilityMatrix N A b` and the
time-reversed input vector `j ↦ u (N - 1 - j.1)`. -/
theorem controlTrajectory_replicateCol_eq_pow_add_extControllabilityMatrix
    (A : Matrix (Fin m) (Fin m) R) (b x₀ : Fin m → R) (u : ℕ → R) (N : ℕ) :
    controlTrajectory A (replicateCol (Fin 1) b) x₀ (fun t _ ↦ u t) N =
      A ^ N *ᵥ x₀ + extControllabilityMatrix N A b *ᵥ (fun j : Fin N ↦ u (N - 1 - j.1)) := by
  rw [controlTrajectory_eq_pow_add_sum]
  congr 1
  ext i
  rw [Finset.sum_apply, ← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp Fin.revPerm]
  simp only [mulVec, dotProduct, Fin.sum_univ_one, Matrix.mul_apply, replicateCol_apply,
    extControllabilityMatrix_apply, Fin.revPerm_apply, Fin.val_rev]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : j.1 < N := j.2
  have hsub : N - 1 - (N - (j.1 + 1)) = j.1 := by omega
  have hsub' : N - (j.1 + 1) = N - 1 - j.1 := by omega
  rw [hsub, hsub']

/-- Finite-dimensional `M × N` LTI Hankel matrix
`H_{M,N}(A, b, c) = extObservabilityMatrix M A c * extControllabilityMatrix N A b`. -/
def ltiHankelMatrix (M N : ℕ) (A : Matrix (Fin m) (Fin m) R) (b c : Fin m → R) :
    Matrix (Fin M) (Fin N) R :=
  extObservabilityMatrix M A c * extControllabilityMatrix N A b

/-- Definitional unfolding of `ltiHankelMatrix`. -/
theorem ltiHankelMatrix_def (M N : ℕ) (A : Matrix (Fin m) (Fin m) R) (b c : Fin m → R) :
    ltiHankelMatrix M N A b c =
      extObservabilityMatrix M A c * extControllabilityMatrix N A b := by rfl

/-- Markov-parameter entry identity `(H_{M,N}(A, b, c))_{i, j} = c ⬝ᵥ (A^(i + j) *ᵥ b)`. -/
@[simp, grind =]
theorem ltiHankelMatrix_apply (M N : ℕ) (A : Matrix (Fin m) (Fin m) R) (b c : Fin m → R)
    (i : Fin M) (j : Fin N) :
    ltiHankelMatrix M N A b c i j = c ⬝ᵥ (A ^ (i.1 + j.1) *ᵥ b) := by
  rw [ltiHankelMatrix_def, Matrix.mul_apply]
  have hsum : ∑ k : Fin m, extObservabilityMatrix M A c i k * extControllabilityMatrix N A b k j =
      (Aᵀ ^ i.1 *ᵥ c) ⬝ᵥ (A ^ j.1 *ᵥ b) := by
    simp [dotProduct]
  rw [hsum, ← transpose_pow, mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, ← pow_add]

/-- Impulse-response entry representation of `ltiHankelMatrix`:
`(H_{M,N}(A, b, c))_{i, j} = g(i + j + 1)`. -/
theorem ltiHankelMatrix_apply_eq_ltiImpulseResponse (M N : ℕ) (A : Matrix (Fin m) (Fin m) R)
    (b c : Fin m → R) (i : Fin M) (j : Fin N) :
    ltiHankelMatrix M N A b c i j = ltiImpulseResponse A b c (((i.1 + j.1 : ℕ) : ℤ) + 1) := by
  rw [ltiImpulseResponse_natCast_add_one, ltiHankelMatrix_apply]

/-- Single-input determinant controllability predicate `det(C^m(A, b)) ≠ 0`. -/
def IsControllableVec (A : Matrix (Fin m) (Fin m) R) (b : Fin m → R) : Prop :=
  (extControllabilityMatrix m A b).det ≠ 0

/-- Definitional unfolding of `IsControllableVec`. -/
theorem isControllableVec_def (A : Matrix (Fin m) (Fin m) R) (b : Fin m → R) :
    IsControllableVec A b ↔ (extControllabilityMatrix m A b).det ≠ 0 := Iff.rfl

/-- Characterization of `IsControllableVec`. -/
@[simp, grind =]
theorem isControllableVec_iff (A : Matrix (Fin m) (Fin m) R) (b : Fin m → R) :
    IsControllableVec A b ↔ (extControllabilityMatrix m A b).det ≠ 0 := Iff.rfl

/-- Single-output determinant observability predicate `det(O^m(A, c)) ≠ 0`. -/
def IsObservableVec (A : Matrix (Fin m) (Fin m) R) (c : Fin m → R) : Prop :=
  (extObservabilityMatrix m A c).det ≠ 0

/-- Definitional unfolding of `IsObservableVec`. -/
theorem isObservableVec_def (A : Matrix (Fin m) (Fin m) R) (c : Fin m → R) :
    IsObservableVec A c ↔ (extObservabilityMatrix m A c).det ≠ 0 := Iff.rfl

/-- Characterization of `IsObservableVec`. -/
@[simp, grind =]
theorem isObservableVec_iff (A : Matrix (Fin m) (Fin m) R) (c : Fin m → R) :
    IsObservableVec A c ↔ (extObservabilityMatrix m A c).det ≠ 0 := Iff.rfl

/-- Kalman duality between `IsObservableVec A c` and `IsControllableVec Aᵀ c`. -/
theorem isObservableVec_iff_isControllableVec_transpose (A : Matrix (Fin m) (Fin m) R)
    (c : Fin m → R) :
    IsObservableVec A c ↔ IsControllableVec Aᵀ c := by
  rw [isObservableVec_iff, extObservabilityMatrix_def, det_transpose, isControllableVec_iff]

/-- Minimal realization predicate for a single-input single-output LTI realization `(A, b, c)`. -/
def IsMinimalRealization (A : Matrix (Fin m) (Fin m) R) (b c : Fin m → R) : Prop :=
  IsControllableVec A b ∧ IsObservableVec A c

/-- Definitional unfolding of `IsMinimalRealization`. -/
theorem isMinimalRealization_def (A : Matrix (Fin m) (Fin m) R) (b c : Fin m → R) :
    IsMinimalRealization A b c ↔ IsControllableVec A b ∧ IsObservableVec A c := Iff.rfl

/-- Characterization of `IsMinimalRealization`. -/
@[simp, grind =]
theorem isMinimalRealization_iff (A : Matrix (Fin m) (Fin m) R) (b c : Fin m → R) :
    IsMinimalRealization A b c ↔ IsControllableVec A b ∧ IsObservableVec A c := Iff.rfl

end LTICommRing

section LTIField

variable {m : ℕ} {K : Type*} [Field K]

private lemma det_ne_zero_iff_rank_eq_fin (M : Matrix (Fin m) (Fin m) K) :
    M.det ≠ 0 ↔ M.rank = m := by
  refine ⟨fun h ↦ by simpa using Matrix.rank_of_det_ne_zero h, fun h ↦ ?_⟩
  have hinj : Function.Injective M.mulVec :=
    M.rank_eq_card_iff_mulVec_injective.mp (by simpa using h)
  have hunit : IsUnit M.det :=
    (Matrix.isUnit_iff_isUnit_det M).mp (M.mulVec_injective_iff_isUnit.mp hinj)
  exact isUnit_iff_ne_zero.mp hunit

/-- Over a field, `IsControllableVec A b` (`det(C^m(A, b)) ≠ 0`) is equivalent to
`Matrix.IsControllable A (Matrix.replicateCol (Fin 1) b)`. -/
theorem isControllableVec_iff_isControllable (A : Matrix (Fin m) (Fin m) K) (b : Fin m → K) :
    IsControllableVec A b ↔ IsControllable A (replicateCol (Fin 1) b) := by
  have hsub : extControllabilityMatrix m A b =
      (controllabilityVectorMatrix A b).submatrix (Equiv.refl _)
        (finCongr (Fintype.card_fin m)).symm :=
    extControllabilityMatrix_eq_submatrix_controllabilityVectorMatrix A b
  have hcard := controllabilityRank_eq_card_iff_isControllable A (replicateCol (Fin 1) b)
  rw [Fintype.card_fin] at hcard
  rw [isControllableVec_iff, det_ne_zero_iff_rank_eq_fin, hsub, Matrix.rank_submatrix,
    ← controllabilityRank_replicateCol_eq_rank_controllabilityVectorMatrix, hcard]

/-- Over a field, `IsObservableVec A c` (`det(O^m(A, c)) ≠ 0`) is equivalent to
`Matrix.IsObservable A (Matrix.replicateRow (Fin 1) c)`. -/
theorem isObservableVec_iff_isObservable (A : Matrix (Fin m) (Fin m) K) (c : Fin m → K) :
    IsObservableVec A c ↔ IsObservable A (replicateRow (Fin 1) c) := by
  let e : Fin m ≃ Fin (Fintype.card (Fin m)) × Fin 1 :=
    (finCongr (Fintype.card_fin m)).symm.trans (Equiv.prodPUnit _).symm |>.trans
      (Equiv.prodCongr (Equiv.refl _) (finOneEquiv.symm))
  have hsub : extObservabilityMatrix m A c =
      (observabilityMatrix A (replicateRow (Fin 1) c)).submatrix e (Equiv.refl _) := by
    ext j i
    simp [extObservabilityMatrix_apply, observabilityMatrix_apply, e, mulVec, dotProduct,
      Matrix.mul_apply, ← transpose_pow, mul_comm]
  have hcard := observabilityRank_eq_card_iff_isObservable A (replicateRow (Fin 1) c)
  rw [Fintype.card_fin] at hcard
  rw [isObservableVec_iff, det_ne_zero_iff_rank_eq_fin, hsub, Matrix.rank_submatrix,
    ← observabilityRank_eq_rank, hcard]

/-- Over a field, `IsMinimalRealization A b c` holds if and only if
`(A, replicateCol (Fin 1) b)` is controllable and `(A, replicateRow (Fin 1) c)` is observable. -/
theorem isMinimalRealization_iff_isControllable_and_isObservable
    (A : Matrix (Fin m) (Fin m) K) (b c : Fin m → K) :
    IsMinimalRealization A b c ↔
      IsControllable A (replicateCol (Fin 1) b) ∧ IsObservable A (replicateRow (Fin 1) c) := by
  rw [isMinimalRealization_iff, isControllableVec_iff_isControllable,
    isObservableVec_iff_isObservable]

end LTIField

section InfiniteHorizonTotalPositivity

private def natValOrderEmb (N : ℕ) : Fin N ↪o ℕ :=
  OrderEmbedding.ofStrictMono (fun j : Fin N ↦ j.1) fun _ _ h ↦ h

private def finPrefixOrderEmb {k N : ℕ} (J : Fin k ↪o ℕ) (hJ : ∀ a : Fin k, J a < N) :
    Fin k ↪o Fin N :=
  OrderEmbedding.ofStrictMono (fun a : Fin k ↦ (⟨J a, hJ a⟩ : Fin N)) fun _ _ h ↦ J.strictMono h

private lemma rectCompoundMatrix_ext_eq_inf_trans {m N k : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin m) R) (b : Fin m → R) (I : Fin k ↪o Fin m) (J : Fin k ↪o Fin N) :
    rectCompoundMatrix k (extControllabilityMatrix N A b) I J =
      rectCompoundMatrix k (infControllabilityMatrix A b) I (J.trans (natValOrderEmb N)) := by
  rw [rectCompoundMatrix_apply, rectCompoundMatrix_apply, ← infControllabilityMatrix_submatrix_val,
    submatrix_submatrix]
  rfl

private lemma rectCompoundMatrix_ext_finPrefix_eq {m N k : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin m) R) (b : Fin m → R) (I : Fin k ↪o Fin m) (J : Fin k ↪o ℕ)
    (hJ : ∀ a : Fin k, J a < N) :
    rectCompoundMatrix k (extControllabilityMatrix N A b) I (finPrefixOrderEmb J hJ) =
      rectCompoundMatrix k (infControllabilityMatrix A b) I J := by
  rw [rectCompoundMatrix_apply, rectCompoundMatrix_apply, ← infControllabilityMatrix_submatrix_val,
    submatrix_submatrix]
  rfl

private lemma exists_horizon_bound_two {k : ℕ} (J₁ J₂ : Fin k ↪o ℕ) :
    ∃ N : ℕ, k ≤ N ∧ (∀ a : Fin k, J₁ a < N) ∧ (∀ a : Fin k, J₂ a < N) := by
  let B₁ : ℕ := Finset.univ.sup fun a : Fin k ↦ J₁ a
  let B₂ : ℕ := Finset.univ.sup fun a : Fin k ↦ J₂ a
  refine ⟨max k (max B₁ B₂ + 1), le_max_left _ _, fun a ↦ ?_, fun a ↦ ?_⟩
  · have ha : J₁ a ≤ B₁ := Finset.le_sup (f := fun x : Fin k ↦ J₁ x) (Finset.mem_univ a)
    omega
  · have ha : J₂ a ≤ B₂ := Finset.le_sup (f := fun x : Fin k ↦ J₂ x) (Finset.mem_univ a)
    omega

/-- Over a linearly ordered commutative ring, the infinite controllability operator `C(A, b)` is
`k`-sign consistent if and only if `C^N(A, b)` is `k`-sign consistent for all `N ≥ k`. -/
theorem isSignConsistent_infControllabilityMatrix_iff {m k : ℕ} {R : Type*} [CommRing R]
    [LinearOrder R] (A : Matrix (Fin m) (Fin m) R) (b : Fin m → R) :
    (infControllabilityMatrix A b).IsSignConsistent k ↔
      ∀ N : ℕ, k ≤ N → (extControllabilityMatrix N A b).IsSignConsistent k := by
  refine ⟨fun ⟨hm, _, hsign⟩ N hkN ↦ ?_, fun hall ↦ ?_⟩
  · refine ⟨hm, nonempty_orderEmbedding_fin_iff.mpr hkN, ?_⟩
    rcases hsign with hpos | hneg
    · exact Or.inl fun I J ↦
        (rectCompoundMatrix_ext_eq_inf_trans A b I J).symm ▸ hpos I (J.trans (natValOrderEmb N))
    · exact Or.inr fun I J ↦
        (rectCompoundMatrix_ext_eq_inf_trans A b I J).symm ▸ hneg I (J.trans (natValOrderEmb N))
  · refine ⟨(hall k le_rfl).1, ⟨natValOrderEmb k⟩, ?_⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨⟨I₁, J₁, hlt₁⟩, ⟨I₂, J₂, hgt₂⟩⟩ := hnot
    obtain ⟨N, hkN, hJ₁, hJ₂⟩ := exists_horizon_bound_two J₁ J₂
    rcases (hall N hkN).2.2 with hpos | hneg
    · have hle := rectCompoundMatrix_ext_finPrefix_eq A b I₁ J₁ hJ₁ ▸
        hpos I₁ (finPrefixOrderEmb J₁ hJ₁)
      exact not_lt_of_ge hle hlt₁
    · have hle := rectCompoundMatrix_ext_finPrefix_eq A b I₂ J₂ hJ₂ ▸
        hneg I₂ (finPrefixOrderEmb J₂ hJ₂)
      exact not_lt_of_ge hle hgt₂

/-- Over a linearly ordered commutative ring, the infinite controllability operator `C(A, b)` is
strictly `k`-sign consistent if and only if `C^N(A, b)` is strictly `k`-sign consistent for all
`N ≥ k`. -/
theorem isStrictlySignConsistent_infControllabilityMatrix_iff {m k : ℕ} {R : Type*} [CommRing R]
    [LinearOrder R] (A : Matrix (Fin m) (Fin m) R) (b : Fin m → R) :
    (infControllabilityMatrix A b).IsStrictlySignConsistent k ↔
      ∀ N : ℕ, k ≤ N → (extControllabilityMatrix N A b).IsStrictlySignConsistent k := by
  refine ⟨fun ⟨hm, _, hsign⟩ N hkN ↦ ?_, fun hall ↦ ?_⟩
  · refine ⟨hm, nonempty_orderEmbedding_fin_iff.mpr hkN, ?_⟩
    rcases hsign with hpos | hneg
    · exact Or.inl fun I J ↦
        (rectCompoundMatrix_ext_eq_inf_trans A b I J).symm ▸ hpos I (J.trans (natValOrderEmb N))
    · exact Or.inr fun I J ↦
        (rectCompoundMatrix_ext_eq_inf_trans A b I J).symm ▸ hneg I (J.trans (natValOrderEmb N))
  · refine ⟨(hall k le_rfl).1, ⟨natValOrderEmb k⟩, ?_⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨⟨I₁, J₁, hle₁⟩, ⟨I₂, J₂, hge₂⟩⟩ := hnot
    obtain ⟨N, hkN, hJ₁, hJ₂⟩ := exists_horizon_bound_two J₁ J₂
    rcases (hall N hkN).2.2 with hpos | hneg
    · have hgt := rectCompoundMatrix_ext_finPrefix_eq A b I₁ J₁ hJ₁ ▸
        hpos I₁ (finPrefixOrderEmb J₁ hJ₁)
      exact not_lt_of_ge hle₁ hgt
    · have hlt := rectCompoundMatrix_ext_finPrefix_eq A b I₂ J₂ hJ₂ ▸
        hneg I₂ (finPrefixOrderEmb J₂ hJ₂)
      exact not_lt_of_ge hge₂ hlt

private lemma exists_prefix_cols_strictMono {m j k : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin m) (Fin m) R) (b : Fin m → R) (rows : Fin j → Fin m)
    {cols : Fin j → ℕ} (hcols : StrictMono cols) :
    ∃ (N : ℕ) (cols' : Fin j → Fin N),
      k ≤ N ∧ StrictMono cols' ∧
      (extControllabilityMatrix N A b).submatrix rows cols' =
        (infControllabilityMatrix A b).submatrix rows cols := by
  let B : ℕ := Finset.univ.sup cols
  let N : ℕ := max k (B + 1)
  have hlt : ∀ a : Fin j, cols a < N := fun a ↦ by
    have ha : cols a ≤ B := Finset.le_sup (Finset.mem_univ a)
    omega
  refine ⟨N, fun a ↦ ⟨cols a, hlt a⟩, le_max_left _ _, fun _ _ hab ↦ hcols hab, ?_⟩
  ext a c
  simp

/-- The infinite controllability operator `C(A, b)` is totally nonnegative of order `k` if and only
if `C^N(A, b)` is totally nonnegative of order `k` for all `N ≥ k`. -/
theorem isTotallyNonnegOfOrder_infControllabilityMatrix_iff {m k : ℕ} {R : Type*} [CommRing R]
    [PartialOrder R] (A : Matrix (Fin m) (Fin m) R) (b : Fin m → R) :
    (infControllabilityMatrix A b).IsTotallyNonnegOfOrder k ↔
      ∀ N : ℕ, k ≤ N → (extControllabilityMatrix N A b).IsTotallyNonnegOfOrder k := by
  refine ⟨fun h N _ ↦ ?_, fun hall j hjk rows cols hrows hcols ↦ ?_⟩
  · rw [← infControllabilityMatrix_submatrix_val]
    exact h.submatrix strictMono_id fun _ _ hab ↦ hab
  · obtain ⟨N, cols', hkN, hcols', hsub⟩ := exists_prefix_cols_strictMono A b rows hcols
    exact hsub ▸ hall N hkN hjk hrows hcols'

/-- The infinite controllability operator `C(A, b)` is totally positive of order `k` if and only if
`C^N(A, b)` is totally positive of order `k` for all `N ≥ k`. -/
theorem isTotallyPositiveOfOrder_infControllabilityMatrix_iff {m k : ℕ} {R : Type*} [CommRing R]
    [PartialOrder R] (A : Matrix (Fin m) (Fin m) R) (b : Fin m → R) :
    (infControllabilityMatrix A b).IsTotallyPositiveOfOrder k ↔
      ∀ N : ℕ, k ≤ N → (extControllabilityMatrix N A b).IsTotallyPositiveOfOrder k := by
  refine ⟨fun h N _ ↦ ?_, fun hall j hjk rows cols hrows hcols ↦ ?_⟩
  · rw [← infControllabilityMatrix_submatrix_val]
    exact h.submatrix strictMono_id fun _ _ hab ↦ hab
  · obtain ⟨N, cols', hkN, hcols', hsub⟩ := exists_prefix_cols_strictMono A b rows hcols
    exact hsub ▸ hall N hkN hjk hrows hcols'

/-- Transpose duality between `k`-sign consistency of `extObservabilityMatrix N A c` and
`extControllabilityMatrix N Aᵀ c`. -/
@[simp, grind =] theorem isSignConsistent_extObservabilityMatrix_iff {m N k : ℕ} {R : Type*}
    [CommRing R] [Preorder R] (A : Matrix (Fin m) (Fin m) R) (c : Fin m → R) :
    (extObservabilityMatrix N A c).IsSignConsistent k ↔
      (extControllabilityMatrix N Aᵀ c).IsSignConsistent k := by
  rw [extObservabilityMatrix_def, isSignConsistent_transpose_iff]

/-- Transpose duality between strict `k`-sign consistency of `extObservabilityMatrix N A c` and
`extControllabilityMatrix N Aᵀ c`. -/
@[simp, grind =] theorem isStrictlySignConsistent_extObservabilityMatrix_iff {m N k : ℕ}
    {R : Type*} [CommRing R] [Preorder R] (A : Matrix (Fin m) (Fin m) R) (c : Fin m → R) :
    (extObservabilityMatrix N A c).IsStrictlySignConsistent k ↔
      (extControllabilityMatrix N Aᵀ c).IsStrictlySignConsistent k := by
  rw [extObservabilityMatrix_def, isStrictlySignConsistent_transpose_iff]

/-- Transpose duality between order-`k` total nonnegativity of `extObservabilityMatrix N A c` and
`extControllabilityMatrix N Aᵀ c`. -/
@[simp, grind =] theorem isTotallyNonnegOfOrder_extObservabilityMatrix_iff {m N k : ℕ} {R : Type*}
    [CommRing R] [PartialOrder R] (A : Matrix (Fin m) (Fin m) R) (c : Fin m → R) :
    (extObservabilityMatrix N A c).IsTotallyNonnegOfOrder k ↔
      (extControllabilityMatrix N Aᵀ c).IsTotallyNonnegOfOrder k := by
  rw [extObservabilityMatrix_def, isTotallyNonnegOfOrder_transpose_iff]

/-- Transpose duality between order-`k` total positivity of `extObservabilityMatrix N A c` and
`extControllabilityMatrix N Aᵀ c`. -/
@[simp, grind =] theorem isTotallyPositiveOfOrder_extObservabilityMatrix_iff {m N k : ℕ}
    {R : Type*} [CommRing R] [PartialOrder R] (A : Matrix (Fin m) (Fin m) R) (c : Fin m → R) :
    (extObservabilityMatrix N A c).IsTotallyPositiveOfOrder k ↔
      (extControllabilityMatrix N Aᵀ c).IsTotallyPositiveOfOrder k := by
  rw [extObservabilityMatrix_def, isTotallyPositiveOfOrder_transpose_iff]

/-- Transpose duality between `k`-sign consistency of `infObservabilityMatrix A c` and
`infControllabilityMatrix Aᵀ c`. -/
@[simp, grind =] theorem isSignConsistent_infObservabilityMatrix_iff {m k : ℕ} {R : Type*}
    [CommRing R] [Preorder R] (A : Matrix (Fin m) (Fin m) R) (c : Fin m → R) :
    (infObservabilityMatrix A c).IsSignConsistent k ↔
      (infControllabilityMatrix Aᵀ c).IsSignConsistent k := by
  rw [infObservabilityMatrix_def, isSignConsistent_transpose_iff]

/-- Transpose duality between strict `k`-sign consistency of `infObservabilityMatrix A c` and
`infControllabilityMatrix Aᵀ c`. -/
@[simp, grind =] theorem isStrictlySignConsistent_infObservabilityMatrix_iff {m k : ℕ} {R : Type*}
    [CommRing R] [Preorder R] (A : Matrix (Fin m) (Fin m) R) (c : Fin m → R) :
    (infObservabilityMatrix A c).IsStrictlySignConsistent k ↔
      (infControllabilityMatrix Aᵀ c).IsStrictlySignConsistent k := by
  rw [infObservabilityMatrix_def, isStrictlySignConsistent_transpose_iff]

/-- Transpose duality between order-`k` total nonnegativity of `infObservabilityMatrix A c` and
`infControllabilityMatrix Aᵀ c`. -/
@[simp, grind =] theorem isTotallyNonnegOfOrder_infObservabilityMatrix_iff {m k : ℕ} {R : Type*}
    [CommRing R] [PartialOrder R] (A : Matrix (Fin m) (Fin m) R) (c : Fin m → R) :
    (infObservabilityMatrix A c).IsTotallyNonnegOfOrder k ↔
      (infControllabilityMatrix Aᵀ c).IsTotallyNonnegOfOrder k := by
  rw [infObservabilityMatrix_def, isTotallyNonnegOfOrder_transpose_iff]

/-- Transpose duality between order-`k` total positivity of `infObservabilityMatrix A c` and
`infControllabilityMatrix Aᵀ c`. -/
@[simp, grind =] theorem isTotallyPositiveOfOrder_infObservabilityMatrix_iff {m k : ℕ} {R : Type*}
    [CommRing R] [PartialOrder R] (A : Matrix (Fin m) (Fin m) R) (c : Fin m → R) :
    (infObservabilityMatrix A c).IsTotallyPositiveOfOrder k ↔
      (infControllabilityMatrix Aᵀ c).IsTotallyPositiveOfOrder k := by
  rw [infObservabilityMatrix_def, isTotallyPositiveOfOrder_transpose_iff]

/-- Finite-horizon characterization of `k`-sign consistency for `infObservabilityMatrix`. -/
theorem isSignConsistent_infObservabilityMatrix_forall_iff {m k : ℕ} {R : Type*} [CommRing R]
    [LinearOrder R] (A : Matrix (Fin m) (Fin m) R) (c : Fin m → R) :
    (infObservabilityMatrix A c).IsSignConsistent k ↔
      ∀ N : ℕ, k ≤ N → (extObservabilityMatrix N A c).IsSignConsistent k := by
  simp [isSignConsistent_infControllabilityMatrix_iff]

/-- Finite-horizon characterization of strict `k`-sign consistency for `infObservabilityMatrix`. -/
theorem isStrictlySignConsistent_infObservabilityMatrix_forall_iff {m k : ℕ} {R : Type*}
    [CommRing R] [LinearOrder R] (A : Matrix (Fin m) (Fin m) R) (c : Fin m → R) :
    (infObservabilityMatrix A c).IsStrictlySignConsistent k ↔
      ∀ N : ℕ, k ≤ N → (extObservabilityMatrix N A c).IsStrictlySignConsistent k := by
  simp [isStrictlySignConsistent_infControllabilityMatrix_iff]

/-- Finite-horizon characterization of order-`k` total nonnegativity for
`infObservabilityMatrix`. -/
theorem isTotallyNonnegOfOrder_infObservabilityMatrix_forall_iff {m k : ℕ} {R : Type*} [CommRing R]
    [PartialOrder R] (A : Matrix (Fin m) (Fin m) R) (c : Fin m → R) :
    (infObservabilityMatrix A c).IsTotallyNonnegOfOrder k ↔
      ∀ N : ℕ, k ≤ N → (extObservabilityMatrix N A c).IsTotallyNonnegOfOrder k := by
  simp [isTotallyNonnegOfOrder_infControllabilityMatrix_iff]

/-- Finite-horizon characterization of order-`k` total positivity for `infObservabilityMatrix`. -/
theorem isTotallyPositiveOfOrder_infObservabilityMatrix_forall_iff {m k : ℕ} {R : Type*}
    [CommRing R] [PartialOrder R] (A : Matrix (Fin m) (Fin m) R) (c : Fin m → R) :
    (infObservabilityMatrix A c).IsTotallyPositiveOfOrder k ↔
      ∀ N : ℕ, k ≤ N → (extObservabilityMatrix N A c).IsTotallyPositiveOfOrder k := by
  simp [isTotallyPositiveOfOrder_infControllabilityMatrix_iff]

end InfiniteHorizonTotalPositivity

/-! ### Section 2: Fuel-Optimal Control Reformulation -/

section FuelOptimalControl

/-- Discrete-time `ℓ_0` fuel-optimal (hands-off) control predicate: `uStar : Fin N → ℝ` steers
initial state `ξ` to `0` at horizon `N` under `x(t + 1) = A x(t) + b u(t)` with minimum number of
nonzero control inputs (`vecL0Count`). -/
def IsFuelOptimalControl {m N : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (b ξ : Fin m → ℝ)
    (uStar : Fin N → ℝ) : Prop :=
  controlTrajectory A (replicateCol (Fin 1) b) ξ
      (fun t _ ↦ if h : t < N then uStar ⟨t, h⟩ else 0) N = 0 ∧
    ∀ u : Fin N → ℝ,
      controlTrajectory A (replicateCol (Fin 1) b) ξ
        (fun t _ ↦ if h : t < N then u ⟨t, h⟩ else 0) N = 0 →
      vecL0Count uStar ≤ vecL0Count u

/-- Definitional unfolding of `IsFuelOptimalControl`. -/
theorem isFuelOptimalControl_def {m N : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (b ξ : Fin m → ℝ)
    (uStar : Fin N → ℝ) :
    IsFuelOptimalControl A b ξ uStar ↔
      controlTrajectory A (replicateCol (Fin 1) b) ξ
          (fun t _ ↦ if h : t < N then uStar ⟨t, h⟩ else 0) N = 0 ∧
        ∀ u : Fin N → ℝ,
          controlTrajectory A (replicateCol (Fin 1) b) ξ
            (fun t _ ↦ if h : t < N then u ⟨t, h⟩ else 0) N = 0 →
          vecL0Count uStar ≤ vecL0Count u :=
  Iff.rfl

/-- Characterization of `IsFuelOptimalControl`. -/
@[simp, grind =]
theorem isFuelOptimalControl_iff {m N : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (b ξ : Fin m → ℝ)
    (uStar : Fin N → ℝ) :
    IsFuelOptimalControl A b ξ uStar ↔
      controlTrajectory A (replicateCol (Fin 1) b) ξ
          (fun t _ ↦ if h : t < N then uStar ⟨t, h⟩ else 0) N = 0 ∧
        ∀ u : Fin N → ℝ,
          controlTrajectory A (replicateCol (Fin 1) b) ξ
            (fun t _ ↦ if h : t < N then u ⟨t, h⟩ else 0) N = 0 →
          vecL0Count uStar ≤ vecL0Count u :=
  Iff.rfl

/-- Discrete-time `ℓ_1` Basis Pursuit fuel-control relaxation: `uStar : Fin N → ℝ` steers initial
state `ξ` to `0` at horizon `N` under `x(t + 1) = A x(t) + b u(t)` with minimum `ℓ_1` norm
(`vecL1Norm`). -/
def IsFuelBPControl {m N : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (b ξ : Fin m → ℝ)
    (uStar : Fin N → ℝ) : Prop :=
  controlTrajectory A (replicateCol (Fin 1) b) ξ
      (fun t _ ↦ if h : t < N then uStar ⟨t, h⟩ else 0) N = 0 ∧
    ∀ u : Fin N → ℝ,
      controlTrajectory A (replicateCol (Fin 1) b) ξ
        (fun t _ ↦ if h : t < N then u ⟨t, h⟩ else 0) N = 0 →
      vecL1Norm uStar ≤ vecL1Norm u

/-- Definitional unfolding of `IsFuelBPControl`. -/
theorem isFuelBPControl_def {m N : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (b ξ : Fin m → ℝ)
    (uStar : Fin N → ℝ) :
    IsFuelBPControl A b ξ uStar ↔
      controlTrajectory A (replicateCol (Fin 1) b) ξ
          (fun t _ ↦ if h : t < N then uStar ⟨t, h⟩ else 0) N = 0 ∧
        ∀ u : Fin N → ℝ,
          controlTrajectory A (replicateCol (Fin 1) b) ξ
            (fun t _ ↦ if h : t < N then u ⟨t, h⟩ else 0) N = 0 →
          vecL1Norm uStar ≤ vecL1Norm u :=
  Iff.rfl

/-- Characterization of `IsFuelBPControl`. -/
@[simp, grind =]
theorem isFuelBPControl_iff {m N : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (b ξ : Fin m → ℝ)
    (uStar : Fin N → ℝ) :
    IsFuelBPControl A b ξ uStar ↔
      controlTrajectory A (replicateCol (Fin 1) b) ξ
          (fun t _ ↦ if h : t < N then uStar ⟨t, h⟩ else 0) N = 0 ∧
        ∀ u : Fin N → ℝ,
          controlTrajectory A (replicateCol (Fin 1) b) ξ
            (fun t _ ↦ if h : t < N then u ⟨t, h⟩ else 0) N = 0 →
          vecL1Norm uStar ≤ vecL1Norm u :=
  Iff.rfl

private lemma controlTrajectory_fin_eq_zero_iff {m N : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (b ξ : Fin m → ℝ) (u : Fin N → ℝ) :
    controlTrajectory A (replicateCol (Fin 1) b) ξ
        (fun t _ ↦ if h : t < N then u ⟨t, h⟩ else 0) N = 0 ↔
      extControllabilityMatrix N A b *ᵥ (u ∘ Fin.revPerm) = -(A ^ N *ᵥ ξ) := by
  rw [controlTrajectory_replicateCol_eq_pow_add_extControllabilityMatrix]
  have hrev : (fun j : Fin N ↦ if h : N - 1 - j.1 < N then u ⟨N - 1 - j.1, h⟩ else 0) =
      u ∘ Fin.revPerm := by
    ext j
    have hj : N - 1 - j.1 < N := by have := j.2; omega
    simp only [hj, ↓reduceDIte, Function.comp_apply, Fin.revPerm_apply]
    congr 1
    ext
    simp only [Fin.val_rev]
    have := j.2
    omega
  rw [hrev, add_comm, add_eq_zero_iff_eq_neg]

private lemma vecL0Count_comp_equiv {N : ℕ} (u : Fin N → ℝ) (e : Fin N ≃ Fin N) :
    vecL0Count (u ∘ e) = vecL0Count u := by
  classical
  rw [vecL0Count_def, vecL0Count_def]
  refine Finset.card_bij (fun i _ ↦ e i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
    fun j hj ↦ ⟨e.symm j, ?_, e.apply_symm_apply j⟩
  · simpa using (Finset.mem_filter.mp hi).2
  · rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩

private lemma vecL1Norm_comp_equiv {N : ℕ} (u : Fin N → ℝ) (e : Fin N ≃ Fin N) :
    vecL1Norm (u ∘ e) = vecL1Norm u := by
  rw [vecL1Norm_def, vecL1Norm_def]
  exact Equiv.sum_comp e fun i ↦ |u i|

/-- Exact reformulation of `IsFuelOptimalControl` as `IsL0Minimizer` for
`V = extControllabilityMatrix N A b`, `y = -(A ^ N *ᵥ ξ)`, and time-reversed input
`uStar ∘ Fin.revPerm`. -/
theorem isFuelOptimalControl_iff_isL0Minimizer {m N : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (b ξ : Fin m → ℝ) (uStar : Fin N → ℝ) :
    IsFuelOptimalControl A b ξ uStar ↔
      IsL0Minimizer (extControllabilityMatrix N A b) (-(A ^ N *ᵥ ξ)) (uStar ∘ Fin.revPerm) := by
  rw [isFuelOptimalControl_def, isL0Minimizer_iff, controlTrajectory_fin_eq_zero_iff]
  refine and_congr_right fun _ ↦ ⟨fun h v hv ↦ ?_, fun h u hu ↦ ?_⟩
  · have hfeas : controlTrajectory A (replicateCol (Fin 1) b) ξ
        (fun t _ ↦ if ht : t < N then (v ∘ Fin.revPerm) ⟨t, ht⟩ else 0) N = 0 := by
      rw [controlTrajectory_fin_eq_zero_iff]
      simpa [Function.comp_def] using hv
    simpa [vecL0Count_comp_equiv] using h (v ∘ Fin.revPerm) hfeas
  · rw [controlTrajectory_fin_eq_zero_iff] at hu
    simpa [vecL0Count_comp_equiv] using h (u ∘ Fin.revPerm) hu

/-- Exact reformulation of `IsFuelBPControl` as `IsBPMinimizer` for
`V = extControllabilityMatrix N A b`, `y = -(A ^ N *ᵥ ξ)`, and time-reversed input
`uStar ∘ Fin.revPerm`. -/
theorem isFuelBPControl_iff_isBPMinimizer {m N : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (b ξ : Fin m → ℝ) (uStar : Fin N → ℝ) :
    IsFuelBPControl A b ξ uStar ↔
      IsBPMinimizer (extControllabilityMatrix N A b) (-(A ^ N *ᵥ ξ)) (uStar ∘ Fin.revPerm) := by
  rw [isFuelBPControl_def, isBPMinimizer_iff, controlTrajectory_fin_eq_zero_iff]
  refine and_congr_right fun _ ↦ ⟨fun h v hv ↦ ?_, fun h u hu ↦ ?_⟩
  · have hfeas : controlTrajectory A (replicateCol (Fin 1) b) ξ
        (fun t _ ↦ if ht : t < N then (v ∘ Fin.revPerm) ⟨t, ht⟩ else 0) N = 0 := by
      rw [controlTrajectory_fin_eq_zero_iff]
      simpa [Function.comp_def] using hv
    simpa [vecL1Norm_comp_equiv] using h (v ∘ Fin.revPerm) hfeas
  · rw [controlTrajectory_fin_eq_zero_iff] at hu
    simpa [vecL1Norm_comp_equiv] using h (u ∘ Fin.revPerm) hu

end FuelOptimalControl

/-! ### Section 3: Rank and Pseudoinverse Projection of Factored Matrices -/

section FactoredProjection

/-- If `V = L * R` with `L : Matrix (Fin m) (Fin r) ℝ`, `R : Matrix (Fin r) (Fin n) ℝ`,
`L.rank = r`, and `(R.submatrix id (Fin.castLE hr)).det ≠ 0` (`hr : r ≤ n`), then both the
leading `r`-column submatrix `V_{(:, 1:r)}` and `V` itself have rank `r`. -/
theorem rank_eq_of_mul_of_det_ne_zero {m n r : ℕ} (hr : r ≤ n)
    (L : Matrix (Fin m) (Fin r) ℝ) (R : Matrix (Fin r) (Fin n) ℝ)
    (hL : L.rank = r) (hR : (R.submatrix id (Fin.castLE hr)).det ≠ 0) :
    ((L * R).submatrix id (Fin.castLE hr)).rank = r ∧ (L * R).rank = r := by
  let R₀ : Matrix (Fin r) (Fin r) ℝ := R.submatrix id (Fin.castLE hr)
  have hsub : (L * R).submatrix id (Fin.castLE hr) = L * R₀ := by
    ext i j; simp [R₀, Matrix.mul_apply]
  have hunit : IsUnit R₀.det := isUnit_iff_ne_zero.mpr hR
  have hL_eq : L = (L * R₀) * R₀⁻¹ := by
    rw [Matrix.mul_assoc, R₀.mul_nonsing_inv hunit, Matrix.mul_one]
  have hrk_sub : ((L * R).submatrix id (Fin.castLE hr)).rank = r := by
    rw [hsub]
    refine le_antisymm (by simpa using (L * R₀).rank_le_card_width) ?_
    calc r = L.rank := hL.symm
      _ = ((L * R₀) * R₀⁻¹).rank := congrArg Matrix.rank hL_eq
      _ ≤ (L * R₀).rank := Matrix.rank_mul_le_left (L * R₀) R₀⁻¹
  refine ⟨hrk_sub, le_antisymm ?_ ?_⟩
  · calc (L * R).rank ≤ L.rank := Matrix.rank_mul_le_left L R
      _ = r := hL
  · calc r = ((L * R).submatrix id (Fin.castLE hr)).rank := hrk_sub.symm
      _ ≤ (L * R).rank := Matrix.rank_submatrix_le _ _ _

/-- Under the factorization hypotheses of `rank_eq_of_mul_of_det_ne_zero`, the leading
`r`-column Moore–Penrose projection satisfies `V_{(:, 1:r)}.pinv * V = R_{(:, 1:r)}⁻¹ * R` and
`V = V_{(:, 1:r)} * V_{(:, 1:r)}.pinv * V`. -/
theorem pinv_submatrix_mul_of_factor {m n r : ℕ} (hr : r ≤ n)
    (L : Matrix (Fin m) (Fin r) ℝ) (R : Matrix (Fin r) (Fin n) ℝ)
    (hL : L.rank = r) (hR : (R.submatrix id (Fin.castLE hr)).det ≠ 0) :
    let V := L * R
    let R₀ := R.submatrix id (Fin.castLE hr)
    (V.submatrix id (Fin.castLE hr)).pinv * V = R₀⁻¹ * R ∧
      V = (V.submatrix id (Fin.castLE hr)) * (V.submatrix id (Fin.castLE hr)).pinv * V := by
  intro V R₀
  have hsub : V.submatrix id (Fin.castLE hr) = L * R₀ := by
    ext i j; simp [V, R₀, Matrix.mul_apply]
  have hunit : IsUnit R₀.det := isUnit_iff_ne_zero.mpr hR
  have hR₀_mul : R₀ * R₀⁻¹ = 1 := R₀.mul_nonsing_inv hunit
  have hR₀_inv : R₀⁻¹ * R₀ = 1 := R₀.nonsing_inv_mul hunit
  have hinjL : Function.Injective L.mulVec :=
    L.rank_eq_card_iff_mulVec_injective.mp (by simpa using hL)
  have hL_pinv : L.pinv * L = 1 := by
    refine Matrix.toLin'.injective (LinearMap.ext fun x ↦ hinjL ?_)
    simp only [Matrix.toLin'_apply]
    rw [mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self, one_mulVec]
  have hMP : Matrix.IsMoorePenroseInverse (L * R₀) (R₀⁻¹ * L.pinv) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc (L * R₀) * (R₀⁻¹ * L.pinv) * (L * R₀)
          = L * (R₀ * R₀⁻¹) * (L.pinv * L) * R₀ := by simp only [Matrix.mul_assoc]
        _ = L * R₀ := by rw [hR₀_mul, hL_pinv, Matrix.mul_one, Matrix.mul_one]
    · calc (R₀⁻¹ * L.pinv) * (L * R₀) * (R₀⁻¹ * L.pinv)
          = R₀⁻¹ * (L.pinv * L) * (R₀ * R₀⁻¹) * L.pinv := by simp only [Matrix.mul_assoc]
        _ = R₀⁻¹ * L.pinv := by rw [hL_pinv, hR₀_mul, Matrix.mul_one, Matrix.mul_one]
    · have heq : (L * R₀) * (R₀⁻¹ * L.pinv) = L * L.pinv := by
        calc (L * R₀) * (R₀⁻¹ * L.pinv)
            = L * (R₀ * R₀⁻¹) * L.pinv := by simp only [Matrix.mul_assoc]
          _ = L * L.pinv := by rw [hR₀_mul, Matrix.mul_one]
      rw [heq]
      exact Matrix.isHermitian_mul_pinv L
    · have heq : (R₀⁻¹ * L.pinv) * (L * R₀) = 1 := by
        calc (R₀⁻¹ * L.pinv) * (L * R₀)
            = R₀⁻¹ * (L.pinv * L) * R₀ := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hL_pinv, Matrix.mul_one, hR₀_inv]
      rw [heq]
      exact Matrix.isHermitian_one
  have hpinv_eq : (V.submatrix id (Fin.castLE hr)).pinv = R₀⁻¹ * L.pinv := by
    rw [hsub]
    exact hMP.eq_pinv.symm
  have hproj1 : (V.submatrix id (Fin.castLE hr)).pinv * V = R₀⁻¹ * R := by
    rw [hpinv_eq]
    calc (R₀⁻¹ * L.pinv) * (L * R)
        = R₀⁻¹ * (L.pinv * L) * R := by simp only [Matrix.mul_assoc]
      _ = R₀⁻¹ * R := by rw [hL_pinv, Matrix.mul_one]
  refine ⟨hproj1, ?_⟩
  rw [Matrix.mul_assoc, hproj1, hsub]
  calc L * R = L * (R₀ * R₀⁻¹) * R := by rw [hR₀_mul, Matrix.mul_one]
    _ = L * R₀ * (R₀⁻¹ * R) := by simp only [Matrix.mul_assoc]

end FactoredProjection

end Papers.arxiv_2503_19126

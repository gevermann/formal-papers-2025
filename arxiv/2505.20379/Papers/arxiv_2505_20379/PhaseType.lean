module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eliran Sherzer, Yehezkel Resheff, Miklos
   Telek, "An Unconstrained Optimization Approach to Moment Fitting with Phase Type
   Distributions", arXiv:2505.20379, https://arxiv.org/abs/2505.20379. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.LinearAlgebra.Matrix.Metzler
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.CDF

import PaperLib.Analysis.Matrix.HurwitzLyapunov
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Phase-Type Distributions, Subgenerator Spectra, Probability Laws, and Raw Moments

This module formalizes the core mathematical theory of continuous-time Markovian phase-type (PH)
distributions, subgenerator spectral stability, probability measures and cumulative distribution
functions, and exact matrix-inverse raw moment identities under standard Lean axioms.

## Main declarations

- **Vectors and Markovian PH predicates**:
  `onesVec`, `IsProbVec`, `IsSubgenerator`, `IsMarkovianPH`, `IsPositiveMarkovianPH`,
  `IsInteriorMarkovianPH` (with `_def`, `_iff`, and projection lemmas).
- **Structural and spectral theorems for subgenerators**:
  `IsSubgenerator.diag_neg`, `exists_metzler_row_sum_nonpos_diag_zero_fin_one`,
  `det_ne_zero_of_isMetzler_of_row_sum_neg`, `IsInteriorMarkovianPH.isSubgenerator`,
  `IsInteriorMarkovianPH.isMarkovianPH`, `IsInteriorMarkovianPH.isPositiveMarkovianPH`,
  `IsSubgenerator.isHurwitzStable`, `IsSubgenerator.exists_exp_decay_apply`,
  `IsSubgenerator.tendsto_exp_smul_atTop_zero`, `IsSubgenerator.exp_smul_apply_nonneg`,
  `IsSubgenerator.neg_inv_apply_eq_integral_exp`, `IsSubgenerator.neg_inv_eq_integral_exp`,
  `IsSubgenerator.neg_inv_apply_nonneg`, `IsSubgenerator.neg_inv_diag_pos`.
- **Probability law, survival, CDF, and raw moments**:
  `phExitRates`, `phSurvival`, `phCDF`, `phDensity`, `phMeasure`, `phMatrixMoment`,
  `phMatrixMoment_eq_neg_inv_pow`, `IsMarkovianPH.phDensity_nonneg`,
  `hasDerivAt_phSurvival_core`, `IsMarkovianPH.intervalIntegral_phDensity`,
  `IsMarkovianPH.integral_Ioi_phDensity`, `IsMarkovianPH.isProbabilityMeasure_phMeasure`,
  `IsMarkovianPH.cdf_phMeasure_eq`, `IsMarkovianPH.cdf_phMeasure_of_nonneg`,
  `IsMarkovianPH.integrable_pow_phMeasure`, `IsMarkovianPH.integral_pow_phMeasure`,
  `IsMarkovianPH.phMatrixMoment_pos`.

## Source correspondence

- `arxiv.tex` (`arXiv:2505.20379v1`):
  - Section 3 (`\label{sec:PH-dist-about}`, lines 297–343, `\label{eq:parmetrization-1}`):
    Markovian PH representations, subgenerator diagonal negativity, Gershgorin diagonal dominance,
    underlying probability distribution, CDF (Section 8, line 1043), and exact raw moment formula
    $m_i = i! (-1)^i \bm{\alpha} \bm{T}^{-i} \mathds{1}_n$.
  - Section 4 (`\label{sec:opt_approach}`, Section 4.1): positive and interior Markovian PH
    representations.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Matrix Topology ENNReal

namespace Papers.arxiv_2505_20379

/-! ### 1. Vectors and Markovian Phase-Type Predicates -/

section Predicates

/-- The all-ones column/row vector $\mathds{1}_n \in \mathbb{R}^n$. -/
def onesVec (n : ℕ) : Fin n → ℝ :=
  fun _ ↦ 1

/-- Definitional expansion of `onesVec`. -/
theorem onesVec_def (n : ℕ) : onesVec n = fun _ : Fin n ↦ (1 : ℝ) :=
  rfl

/-- Every coordinate of `onesVec n` equals `1`. -/
@[simp, grind =]
theorem onesVec_apply (n : ℕ) (i : Fin n) : onesVec n i = 1 :=
  rfl

/-- A vector `α : Fin n → ℝ` is a **probability vector** if its entries are nonnegative and sum to
`1`. -/
def IsProbVec {n : ℕ} (α : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1

/-- Definitional expansion of `IsProbVec`. -/
theorem isProbVec_def {n : ℕ} (α : Fin n → ℝ) :
    IsProbVec α ↔ (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1 :=
  Iff.rfl

/-- Characterization of `IsProbVec`. -/
@[simp, grind =]
theorem isProbVec_iff {n : ℕ} {α : Fin n → ℝ} :
    IsProbVec α ↔ (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1 :=
  Iff.rfl

/-- Entries of a probability vector are nonnegative. -/
theorem IsProbVec.nonneg {n : ℕ} {α : Fin n → ℝ} (h : IsProbVec α) (i : Fin n) :
    0 ≤ α i :=
  h.1 i

/-- Entries of a probability vector sum to `1`. -/
theorem IsProbVec.sum_eq_one {n : ℕ} {α : Fin n → ℝ} (h : IsProbVec α) :
    ∑ i, α i = 1 :=
  h.2

/-- Every entry of a probability vector is bounded above by `1`. -/
theorem IsProbVec.le_one {n : ℕ} {α : Fin n → ℝ} (h : IsProbVec α) (i : Fin n) :
    α i ≤ 1 := by
  rw [← h.sum_eq_one]
  exact Finset.single_le_sum (fun j _ ↦ h.nonneg j) (Finset.mem_univ i)

/-- Any probability vector on `Fin n` forces `0 < n`. -/
theorem IsProbVec.pos_n {n : ℕ} {α : Fin n → ℝ} (h : IsProbVec α) :
    0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : (∑ i : Fin 0, α i) = 0 := Finset.sum_empty
    linarith [h.sum_eq_one]
  · exact hn

/-- Every probability vector has at least one strictly positive coordinate. -/
theorem IsProbVec.exists_pos {n : ℕ} {α : Fin n → ℝ} (h : IsProbVec α) :
    ∃ i : Fin n, 0 < α i := by
  by_contra! hall
  have hzero : ∀ i, α i = 0 := fun i ↦ le_antisymm (hall i) (h.nonneg i)
  have hsum : ∑ i, α i = 0 := Finset.sum_eq_zero fun i _ ↦ hzero i
  linarith [h.sum_eq_one]

/-- A real `n × n` matrix `T` is a **subgenerator** of a finite-state continuous-time Markov chain
if it is Metzler (nonnegative off-diagonal entries), has nonpositive row sums, and is nonsingular
(`T.det ≠ 0`). -/
def IsSubgenerator {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  T.IsMetzler ∧ (∀ i, ∑ j, T i j ≤ 0) ∧ T.det ≠ 0

/-- Definitional expansion of `IsSubgenerator`. -/
theorem isSubgenerator_def {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) :
    IsSubgenerator T ↔ T.IsMetzler ∧ (∀ i, ∑ j, T i j ≤ 0) ∧ T.det ≠ 0 :=
  Iff.rfl

/-- Characterization of `IsSubgenerator`. -/
@[simp, grind =]
theorem isSubgenerator_iff {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} :
    IsSubgenerator T ↔ T.IsMetzler ∧ (∀ i, ∑ j, T i j ≤ 0) ∧ T.det ≠ 0 :=
  Iff.rfl

/-- Extract `T.IsMetzler` from `IsSubgenerator T`. -/
theorem IsSubgenerator.isMetzler {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} (h : IsSubgenerator T) :
    T.IsMetzler :=
  h.1

/-- Extract the row-sum nonpositivity `∑ j, T i j ≤ 0` from `IsSubgenerator T`. -/
theorem IsSubgenerator.row_sum_nonpos {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (h : IsSubgenerator T) (i : Fin n) :
    ∑ j, T i j ≤ 0 :=
  h.2.1 i

/-- Extract nonsingularity `T.det ≠ 0` from `IsSubgenerator T`. -/
theorem IsSubgenerator.det_ne_zero {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} (h : IsSubgenerator T) :
    T.det ≠ 0 :=
  h.2.2

/-- Every subgenerator matrix is a unit in the matrix ring `Matrix (Fin n) (Fin n) ℝ`. -/
theorem IsSubgenerator.isUnit {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} (h : IsSubgenerator T) :
    IsUnit T :=
  (Matrix.isUnit_iff_isUnit_det T).mpr (IsUnit.mk0 T.det h.det_ne_zero)

/-- A pair `(α, T)` is a **Markovian phase-type representation** of order `n` if `α` is a
probability vector and `T` is a subgenerator matrix. -/
def IsMarkovianPH {n : ℕ} (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsProbVec α ∧ IsSubgenerator T

/-- Definitional expansion of `IsMarkovianPH`. -/
theorem isMarkovianPH_def {n : ℕ} (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) :
    IsMarkovianPH α T ↔ IsProbVec α ∧ IsSubgenerator T :=
  Iff.rfl

/-- Characterization of `IsMarkovianPH`. -/
@[simp, grind =]
theorem isMarkovianPH_iff {n : ℕ} {α : Fin n → ℝ} {T : Matrix (Fin n) (Fin n) ℝ} :
    IsMarkovianPH α T ↔ IsProbVec α ∧ IsSubgenerator T :=
  Iff.rfl

/-- Extract `IsProbVec α` from `IsMarkovianPH α T`. -/
theorem IsMarkovianPH.isProbVec {n : ℕ} {α : Fin n → ℝ} {T : Matrix (Fin n) (Fin n) ℝ}
    (h : IsMarkovianPH α T) : IsProbVec α :=
  h.1

/-- Extract `IsSubgenerator T` from `IsMarkovianPH α T`. -/
theorem IsMarkovianPH.isSubgenerator {n : ℕ} {α : Fin n → ℝ} {T : Matrix (Fin n) (Fin n) ℝ}
    (h : IsMarkovianPH α T) : IsSubgenerator T :=
  h.2

/-- Any Markovian phase-type representation of order `n` has `0 < n`. -/
theorem IsMarkovianPH.pos_n {n : ℕ} {α : Fin n → ℝ} {T : Matrix (Fin n) (Fin n) ℝ}
    (h : IsMarkovianPH α T) : 0 < n :=
  h.isProbVec.pos_n

/-- A Markovian phase-type representation `(α, T)` has **no zero elements** if every coordinate of
`α` and every entry of `T` is nonzero. -/
def IsPositiveMarkovianPH {n : ℕ} (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsMarkovianPH α T ∧ (∀ i, α i ≠ 0) ∧ (∀ i j, T i j ≠ 0)

/-- Definitional expansion of `IsPositiveMarkovianPH`. -/
theorem isPositiveMarkovianPH_def {n : ℕ} (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) :
    IsPositiveMarkovianPH α T ↔ IsMarkovianPH α T ∧ (∀ i, α i ≠ 0) ∧ (∀ i j, T i j ≠ 0) :=
  Iff.rfl

/-- Characterization of `IsPositiveMarkovianPH`. -/
@[simp, grind =]
theorem isPositiveMarkovianPH_iff {n : ℕ} {α : Fin n → ℝ} {T : Matrix (Fin n) (Fin n) ℝ} :
    IsPositiveMarkovianPH α T ↔ IsMarkovianPH α T ∧ (∀ i, α i ≠ 0) ∧ (∀ i j, T i j ≠ 0) :=
  Iff.rfl

/-- A pair `(α, T)` is a **strictly interior Markovian phase-type representation** if `α` has
strictly positive entries summing to `1`, `T` has strictly positive off-diagonal entries, and every
row sum of `T` is strictly negative. -/
def IsInteriorMarkovianPH {n : ℕ} (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i, 0 < α i) ∧ ∑ i, α i = 1 ∧ (∀ i j, i ≠ j → 0 < T i j) ∧ (∀ i, ∑ j, T i j < 0)

/-- Definitional expansion of `IsInteriorMarkovianPH`. -/
theorem isInteriorMarkovianPH_def {n : ℕ} (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) :
    IsInteriorMarkovianPH α T ↔
      (∀ i, 0 < α i) ∧ ∑ i, α i = 1 ∧ (∀ i j, i ≠ j → 0 < T i j) ∧ (∀ i, ∑ j, T i j < 0) :=
  Iff.rfl

/-- Characterization of `IsInteriorMarkovianPH`. -/
@[simp, grind =]
theorem isInteriorMarkovianPH_iff {n : ℕ} {α : Fin n → ℝ} {T : Matrix (Fin n) (Fin n) ℝ} :
    IsInteriorMarkovianPH α T ↔
      (∀ i, 0 < α i) ∧ ∑ i, α i = 1 ∧ (∀ i j, i ≠ j → 0 < T i j) ∧ (∀ i, ∑ j, T i j < 0) :=
  Iff.rfl

end Predicates

/-! ### 2. Structural and Spectral Theorems for Subgenerators -/

section SpectralTheory

/-- **Strict diagonal negativity of subgenerators**: every diagonal entry of a subgenerator `T` is
strictly negative (`T i i < 0`). -/
theorem IsSubgenerator.diag_neg {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (h : IsSubgenerator T) (i : Fin n) : T i i < 0 := by
  by_contra! hnonneg
  have hoff_sum : 0 ≤ ∑ j ∈ Finset.univ.erase i, T i j :=
    Finset.sum_nonneg fun j hj ↦ h.isMetzler.offDiag (Finset.ne_of_mem_erase hj).symm
  have hsplit : T i i + ∑ j ∈ Finset.univ.erase i, T i j = ∑ j, T i j :=
    Finset.add_sum_erase Finset.univ (fun j ↦ T i j) (Finset.mem_univ i)
  have hrow := h.row_sum_nonpos i
  have hdiag_zero : T i i = 0 := by linarith
  have herase_zero : ∑ j ∈ Finset.univ.erase i, T i j = 0 := by linarith
  have hall_erase_zero : ∀ j ∈ Finset.univ.erase i, T i j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦
      h.isMetzler.offDiag (Finset.ne_of_mem_erase hj).symm).mp herase_zero
  have hrow_zero : ∀ j, T i j = 0 := by
    intro j
    by_cases hij : j = i
    · subst hij; exact hdiag_zero
    · exact hall_erase_zero j (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩)
  exact h.det_ne_zero (Matrix.det_eq_zero_of_row_eq_zero i hrow_zero)

/-- **Sharpness of nonsingularity for diagonal negativity**: on `Fin 1`, the zero matrix is Metzler
and has nonpositive row sums, yet its diagonal entry `T 0 0 = 0` is not strictly negative. -/
theorem exists_metzler_row_sum_nonpos_diag_zero_fin_one :
    ∃ T : Matrix (Fin 1) (Fin 1) ℝ,
      T.IsMetzler ∧ (∀ i, ∑ j, T i j ≤ 0) ∧ T 0 0 = 0 := by
  refine ⟨0, Matrix.isMetzler_zero, ?_, rfl⟩
  intro i
  simp

/-- **Gershgorin strict diagonal dominance criterion**: every Metzler matrix with strictly negative
row sums is strictly row diagonally dominant and therefore has nonzero determinant (`T.det ≠ 0`). -/
theorem det_ne_zero_of_isMetzler_of_row_sum_neg {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hM : T.IsMetzler) (hrow : ∀ i, ∑ j, T i j < 0) :
    T.det ≠ 0 := by
  refine det_ne_zero_of_sum_row_lt_diag fun i ↦ ?_
  have hoff_nonneg : ∀ j ∈ Finset.univ.erase i, 0 ≤ T i j := fun j hj ↦
    hM.offDiag (Finset.ne_of_mem_erase hj).symm
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.univ.erase i, T i j :=
    Finset.sum_nonneg hoff_nonneg
  have hsplit : T i i + ∑ j ∈ Finset.univ.erase i, T i j = ∑ j, T i j :=
    Finset.add_sum_erase Finset.univ (fun j ↦ T i j) (Finset.mem_univ i)
  have hlt : T i i + ∑ j ∈ Finset.univ.erase i, T i j < 0 := by
    rw [hsplit]
    exact hrow i
  have hdiag_neg : T i i < 0 := by linarith
  have hnorm_sum :
      ∑ j ∈ Finset.univ.erase i, ‖T i j‖ = ∑ j ∈ Finset.univ.erase i, T i j :=
    Finset.sum_congr rfl fun j hj ↦ Real.norm_of_nonneg (hoff_nonneg j hj)
  rw [hnorm_sum, Real.norm_eq_abs, abs_of_neg hdiag_neg]
  linarith

/-- Every strictly interior Markovian PH matrix `T` is a valid subgenerator. -/
theorem IsInteriorMarkovianPH.isSubgenerator {n : ℕ} {α : Fin n → ℝ}
    {T : Matrix (Fin n) (Fin n) ℝ} (h : IsInteriorMarkovianPH α T) :
    IsSubgenerator T := by
  have hM : T.IsMetzler := Matrix.isMetzler_iff.mpr fun i j hij ↦ (h.2.2.1 i j hij).le
  exact ⟨hM, fun i ↦ (h.2.2.2 i).le, det_ne_zero_of_isMetzler_of_row_sum_neg hM h.2.2.2⟩

/-- Every strictly interior Markovian PH representation is a valid Markovian PH representation. -/
theorem IsInteriorMarkovianPH.isMarkovianPH {n : ℕ} {α : Fin n → ℝ}
    {T : Matrix (Fin n) (Fin n) ℝ} (h : IsInteriorMarkovianPH α T) :
    IsMarkovianPH α T :=
  ⟨⟨fun i ↦ (h.1 i).le, h.2.1⟩, h.isSubgenerator⟩

/-- Every strictly interior Markovian PH representation has no zero elements. -/
theorem IsInteriorMarkovianPH.isPositiveMarkovianPH {n : ℕ} {α : Fin n → ℝ}
    {T : Matrix (Fin n) (Fin n) ℝ} (h : IsInteriorMarkovianPH α T) :
    IsPositiveMarkovianPH α T := by
  refine ⟨h.isMarkovianPH, fun i ↦ (h.1 i).ne', fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    exact (h.isSubgenerator.diag_neg i).ne
  · exact (h.2.2.1 i j hij).ne'

/-- **Hurwitz stability of subgenerators**: every subgenerator `T` is Hurwitz stable (every complex
eigenvalue of `T` has strictly negative real part). -/
theorem IsSubgenerator.isHurwitzStable {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (h : IsSubgenerator T) : T.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro μ v hv heig
  obtain ⟨k₀, hk₀⟩ : ∃ k : Fin n, v k ≠ 0 := by
    by_contra! hall
    exact hv (funext hall)
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨k₀, Finset.mem_univ k₀⟩
  obtain ⟨i₀, -, hi₀_max⟩ := Finset.exists_mem_eq_sup' huniv (fun i ↦ ‖v i‖)
  have hle_max : ∀ j : Fin n, ‖v j‖ ≤ ‖v i₀‖ := fun j ↦
    hi₀_max ▸ Finset.le_sup' (fun i ↦ ‖v i‖) (Finset.mem_univ j)
  have hvi₀_pos : 0 < ‖v i₀‖ :=
    lt_of_lt_of_le (norm_pos_iff.mpr hk₀) (hle_max k₀)
  let c : ℝ := 1 + ∑ i : Fin n, (-T i i)
  have hc_ge : ∀ i : Fin n, -T i i ≤ c := by
    intro i
    have hsingle : -T i i ≤ ∑ k : Fin n, (-T k k) :=
      Finset.single_le_sum (fun k _ ↦ neg_nonneg.mpr (h.diag_neg k).le) (Finset.mem_univ i)
    linarith
  have hc_pos : 0 < c := by
    have hsum_nn : 0 ≤ ∑ k : Fin n, (-T k k) :=
      Finset.sum_nonneg fun k _ ↦ neg_nonneg.mpr (h.diag_neg k).le
    linarith
  let B : Matrix (Fin n) (Fin n) ℝ := T + c • 1
  have hB_nonneg : ∀ j : Fin n, 0 ≤ B i₀ j := by
    intro j
    by_cases hij : i₀ = j
    · subst hij
      simp only [B, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      linarith [hc_ge i₀]
    · simp only [B, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul,
        mul_zero, add_zero]
      exact h.isMetzler.offDiag hij
  have hB_row : ∑ j : Fin n, B i₀ j ≤ c := by
    have hsum_one : ∑ j : Fin n, (c • (1 : Matrix (Fin n) (Fin n) ℝ)) i₀ j = c := by
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
    have hsum_B : ∑ j : Fin n, B i₀ j = (∑ j : Fin n, T i₀ j) + c := by
      simp only [B, Matrix.add_apply, Finset.sum_add_distrib, hsum_one]
    linarith [h.row_sum_nonpos i₀]
  have hBeig : ((B.map (algebraMap ℝ ℂ)) *ᵥ v) i₀ = (μ + (c : ℂ)) * v i₀ := by
    have hcoord := congrFun heig i₀
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hcoord ⊢
    calc ∑ j : Fin n, (B.map (algebraMap ℝ ℂ)) i₀ j * v j
        = ∑ j : Fin n, ((T.map (algebraMap ℝ ℂ)) i₀ j * v j +
            ((c : ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ) i₀ j) * v j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hij : i₀ = j
          · subst hij; simp [B, add_mul]
          · simp [B, hij]
      _ = (∑ j : Fin n, (T.map (algebraMap ℝ ℂ)) i₀ j * v j) +
            ∑ j : Fin n, ((c : ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ) i₀ j) * v j :=
          Finset.sum_add_distrib
      _ = μ * v i₀ + (c : ℂ) * v i₀ := by
          rw [hcoord]
          congr 1
          rw [Finset.sum_eq_single i₀]
          · simp
          · intro j _ hj; simp [Ne.symm hj]
          · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
      _ = (μ + (c : ℂ)) * v i₀ := by ring
  have hnorm_bound : ‖μ + (c : ℂ)‖ * ‖v i₀‖ ≤ c * ‖v i₀‖ := by
    calc ‖μ + (c : ℂ)‖ * ‖v i₀‖
        = ‖(μ + (c : ℂ)) * v i₀‖ := (norm_mul _ _).symm
      _ = ‖((B.map (algebraMap ℝ ℂ)) *ᵥ v) i₀‖ := by rw [← hBeig]
      _ = ‖∑ j : Fin n, (B i₀ j : ℂ) * v j‖ := by rfl
      _ ≤ ∑ j : Fin n, ‖(B i₀ j : ℂ) * v j‖ := norm_sum_le _ _
      _ = ∑ j : Fin n, B i₀ j * ‖v j‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hB_nonneg j)]
      _ ≤ ∑ j : Fin n, B i₀ j * ‖v i₀‖ :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hle_max j) (hB_nonneg j)
      _ = (∑ j : Fin n, B i₀ j) * ‖v i₀‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ c * ‖v i₀‖ := mul_le_mul_of_nonneg_right hB_row hvi₀_pos.le
  have hnorm_le_c : ‖μ + (c : ℂ)‖ ≤ c := le_of_mul_le_mul_right hnorm_bound hvi₀_pos
  have hsq : (μ.re + c) ^ 2 + μ.im ^ 2 ≤ c ^ 2 := by
    have h1 : ‖μ + (c : ℂ)‖ ^ 2 ≤ c ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_le_c 2
    have h2 : ‖μ + (c : ℂ)‖ ^ 2 = (μ.re + c) ^ 2 + μ.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [sq]
    linarith
  by_contra! hre_nonneg
  have hre_zero : μ.re = 0 := by nlinarith [sq_nonneg μ.re, sq_nonneg μ.im]
  have him_zero : μ.im = 0 := by nlinarith [sq_nonneg μ.re, sq_nonneg μ.im]
  have hμ_zero : μ = 0 := Complex.ext hre_zero him_zero
  rw [hμ_zero, zero_smul] at heig
  have hdetC : (T.map (algebraMap ℝ ℂ)).det ≠ 0 := by
    change ((algebraMap ℝ ℂ).mapMatrix T).det ≠ 0
    rw [← RingHom.map_det]
    exact (map_ne_zero_iff (algebraMap ℝ ℂ) (RingHom.injective _)).mpr h.det_ne_zero
  exact hv (Matrix.eq_zero_of_mulVec_eq_zero hdetC heig)

/-- **Uniform entrywise exponential decay of `exp (x • T)`**: for every subgenerator `T`, there
exist `C > 0` and `a > 0` with `|NormedSpace.exp (x • T) i j| ≤ C * Real.exp (-a * x)` for all
`x ≥ 0` and `i, j : Fin n`. -/
theorem IsSubgenerator.exists_exp_decay_apply {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (h : IsSubgenerator T) :
    ∃ C > 0, ∃ a > 0, ∀ x : ℝ, 0 ≤ x → ∀ i j : Fin n,
      |NormedSpace.exp (x • T) i j| ≤ C * Real.exp (-a * x) := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨C, a, hC, ha, hdecay⟩ := h.isHurwitzStable.exists_l2_opNorm_exp_smul_le
  refine ⟨C, hC, a, ha, fun x hx i j ↦ ?_⟩
  open scoped Matrix.Norms.L2Operator in
  have hle := (Matrix.norm_apply_le_l2_opNorm (NormedSpace.exp (x • T)) i j).trans (hdecay x hx)
  rwa [Real.norm_eq_abs] at hle

/-- For any subgenerator `T`, `NormedSpace.exp (x • T) → 0` as `x → +∞`. -/
theorem IsSubgenerator.tendsto_exp_smul_atTop_zero {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (h : IsSubgenerator T) :
    Tendsto (fun x : ℝ ↦ NormedSpace.exp (x • T)) atTop (𝓝 0) :=
  h.isHurwitzStable.tendsto_exp_smul_atTop_zero

/-- For any subgenerator `T` and `0 ≤ x`, `NormedSpace.exp (x • T)` has nonnegative entries. -/
theorem IsSubgenerator.exp_smul_apply_nonneg {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (h : IsSubgenerator T) {x : ℝ} (hx : 0 ≤ x) (i j : Fin n) :
    0 ≤ NormedSpace.exp (x • T) i j :=
  ((Matrix.isMetzler_iff_forall_exp_nonneg T).mp h.isMetzler x hx) i j

private lemma continuous_exp_smul_apply {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    Continuous fun x : ℝ ↦ NormedSpace.exp (x • T) i j :=
  continuous_iff_continuousAt.mpr fun x ↦
    (Matrix.hasDerivAt_exp_smul_const_apply T x i j).continuousAt

private lemma hasDerivAt_exp_smul_apply_left {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (x : ℝ)
    (i j : Fin n) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • T) i j)
      ((T * NormedSpace.exp (x • T)) i j) x := by
  have hcomm : NormedSpace.exp (x • T) * T = T * NormedSpace.exp (x • T) := by
    open scoped Matrix.Norms.L2Operator in
    have hcomm_op : Commute T (x • T) := (Commute.refl T).smul_right x
    exact (hcomm_op.exp_right (𝔸 := Matrix (Fin n) (Fin n) ℝ)).symm.eq
  rw [← hcomm]
  exact Matrix.hasDerivAt_exp_smul_const_apply T x i j

private lemma pow_le_factorial_mul_exp {a : ℝ} (ha : 0 < a) (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ m ≤ (m.factorial : ℝ) * (a⁻¹) ^ m * Real.exp (a * x) := by
  have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
  have hpow_le : (a * x) ^ m / (m.factorial : ℝ) ≤ Real.exp (a * x) := by
    have hsum := Finset.single_le_sum
      (f := fun k : ℕ ↦ (a * x) ^ k / (k.factorial : ℝ))
      (fun k _ ↦ div_nonneg (pow_nonneg (mul_nonneg ha.le hx) k) (Nat.cast_nonneg _)) hmem
    exact hsum.trans (Real.sum_le_exp_of_nonneg (mul_nonneg ha.le hx) (m + 1))
  have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have h1 : a ^ m * x ^ m ≤ (m.factorial : ℝ) * Real.exp (a * x) := by
    rw [← mul_pow]
    exact ((div_le_iff₀ hfac_pos).mp hpow_le).trans_eq (mul_comm _ _)
  calc x ^ m = (a⁻¹) ^ m * (a ^ m * x ^ m) := by
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha.ne', one_pow, one_mul]
    _ ≤ (a⁻¹) ^ m * ((m.factorial : ℝ) * Real.exp (a * x)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (m.factorial : ℝ) * (a⁻¹) ^ m * Real.exp (a * x) := by ring

/-- Entrywise integrability of `x ^ m * NormedSpace.exp (x • T) i j` on `(0, ∞)` for any
subgenerator `T` and any `m : ℕ`. -/
theorem IsSubgenerator.integrableOn_pow_mul_exp_smul_apply {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (h : IsSubgenerator T) (m : ℕ) (i j : Fin n) :
    IntegrableOn (fun x : ℝ ↦ x ^ m * NormedSpace.exp (x • T) i j) (Ioi 0) := by
  obtain ⟨C, _, a, ha, hdecay⟩ := h.exists_exp_decay_apply
  have ha2 : 0 < a / 2 := half_pos ha
  let K : ℝ := C * ((m.factorial : ℝ) * ((a / 2)⁻¹) ^ m)
  have hdom : IntegrableOn (fun x : ℝ ↦ K * Real.exp (-(a / 2) * x)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -(a / 2)) (by linarith) 0).const_mul K
  have hcont : Continuous (fun x : ℝ ↦ x ^ m * NormedSpace.exp (x • T) i j) :=
    (continuous_pow m).mul (continuous_exp_smul_apply T i j)
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 ≤ x := le_of_lt hx
  have hxm_le := pow_le_factorial_mul_exp ha2 m hx0
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx0 m)]
  calc x ^ m * |NormedSpace.exp (x • T) i j|
      ≤ ((m.factorial : ℝ) * ((a / 2)⁻¹) ^ m * Real.exp (a / 2 * x)) *
          (C * Real.exp (-a * x)) :=
        mul_le_mul hxm_le (hdecay x hx0 i j) (abs_nonneg _) (by positivity)
    _ = K * (Real.exp (a / 2 * x) * Real.exp (-a * x)) := by dsimp [K]; ring
    _ = K * Real.exp (-(a / 2) * x) := by
        rw [← Real.exp_add]
        congr 2
        ring

/-- Entrywise integrability of `NormedSpace.exp (x • T) i j` on `(0, ∞)` for a subgenerator `T`. -/
theorem IsSubgenerator.integrableOn_exp_smul_apply {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (h : IsSubgenerator T) (i j : Fin n) :
    IntegrableOn (fun x : ℝ ↦ NormedSpace.exp (x • T) i j) (Ioi 0) := by
  simpa using h.integrableOn_pow_mul_exp_smul_apply 0 i j

/-- `x ^ m * NormedSpace.exp (x • T) i j → 0` as `x → +∞` for any `m : ℕ`. -/
theorem IsSubgenerator.tendsto_pow_mul_exp_smul_apply_atTop_zero {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℝ} (h : IsSubgenerator T) (m : ℕ) (i j : Fin n) :
    Tendsto (fun x : ℝ ↦ x ^ m * NormedSpace.exp (x • T) i j) atTop (𝓝 0) := by
  obtain ⟨C, _, a, ha, hdecay⟩ := h.exists_exp_decay_apply
  have ha2 : 0 < a / 2 := half_pos ha
  let K : ℝ := C * ((m.factorial : ℝ) * ((a / 2)⁻¹) ^ m)
  refine squeeze_zero_norm' (a := fun x : ℝ ↦ K * Real.exp (-(a / 2) * x)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx0
    have hxm_le := pow_le_factorial_mul_exp ha2 m hx0
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx0 m)]
    calc x ^ m * |NormedSpace.exp (x • T) i j|
        ≤ ((m.factorial : ℝ) * ((a / 2)⁻¹) ^ m * Real.exp (a / 2 * x)) *
            (C * Real.exp (-a * x)) :=
          mul_le_mul hxm_le (hdecay x hx0 i j) (abs_nonneg _) (by positivity)
      _ = K * (Real.exp (a / 2 * x) * Real.exp (-a * x)) := by dsimp [K]; ring
      _ = K * Real.exp (-(a / 2) * x) := by
          rw [← Real.exp_add]
          congr 2
          ring
  · have harg : Tendsto (fun x : ℝ ↦ -(a / 2) * x) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp harg).const_mul K

/-- **Entrywise resolvent integral identity**: for any subgenerator `T`, the `(i, j)`-entry of the
expected-sojourn-time matrix `(-T)⁻¹` equals `∫ x in Ioi 0, NormedSpace.exp (x • T) i j`. -/
theorem IsSubgenerator.neg_inv_apply_eq_integral_exp {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (h : IsSubgenerator T) (i j : Fin n) :
    ((-T)⁻¹) i j = ∫ x in Ioi (0 : ℝ), NormedSpace.exp (x • T) i j := by
  let R : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun p q ↦ ∫ x in Ioi (0 : ℝ), NormedSpace.exp (x • T) p q
  suffices hmul : (-T) * R = 1 by
    have hinv : (-T)⁻¹ = R := Matrix.inv_eq_right_inv hmul
    rw [hinv]
    rfl
  ext p q
  rw [Matrix.mul_apply]
  have hsum_int :
      ∑ k : Fin n, (-T) p k * R k q =
        ∫ x in Ioi (0 : ℝ), ∑ k : Fin n, (-T) p k * NormedSpace.exp (x • T) k q := by
    rw [integral_finsetSum Finset.univ fun k _ ↦
      (h.integrableOn_exp_smul_apply k q).const_mul ((-T) p k)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [R]
    rw [← integral_const_mul]
  rw [hsum_int]
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun u : ℝ ↦ -NormedSpace.exp (u • T) p q)
        (∑ k : Fin n, (-T) p k * NormedSpace.exp (x • T) k q) x := by
    intro x _
    refine (hasDerivAt_exp_smul_apply_left T x p q).neg.congr_deriv ?_
    rw [Matrix.mul_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Matrix.neg_apply, neg_mul]
  have hint_deriv :
      IntegrableOn (fun x : ℝ ↦ ∑ k : Fin n, (-T) p k * NormedSpace.exp (x • T) k q) (Ioi 0) :=
    integrable_finsetSum _ fun k _ ↦ (h.integrableOn_exp_smul_apply k q).const_mul ((-T) p k)
  have htend : Tendsto (fun u : ℝ ↦ -NormedSpace.exp (u • T) p q) atTop (𝓝 0) := by
    have hpq := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h.tendsto_exp_smul_atTop_zero p) q)
    simpa using hpq.neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_deriv htend]
  simp [zero_smul, NormedSpace.exp_zero]

open scoped Matrix.Norms.L2Operator in
private def matrixEntryCLM {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  { toFun := fun M ↦ M i j
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := continuous_iff_continuousAt.mpr fun _ ↦
      Tendsto.of_neBot_imp fun _ ↦
        (continuous_apply j |>.comp (continuous_apply i)).continuousAt.tendsto }

open scoped Matrix.Norms.L2Operator in
/-- **Matrix resolvent integral identity**: for any subgenerator `T`,
`(-T)⁻¹ = ∫ x in Ioi (0 : ℝ), NormedSpace.exp (x • T)` in `Matrix (Fin n) (Fin n) ℝ`. -/
theorem IsSubgenerator.neg_inv_eq_integral_exp {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (h : IsSubgenerator T) :
    (-T)⁻¹ = ∫ x in Ioi (0 : ℝ), NormedSpace.exp (x • T) := by
  obtain ⟨C, a, _, ha, hdecay⟩ := h.isHurwitzStable.exists_l2_opNorm_exp_smul_le
  have hint_mat : IntegrableOn (fun x : ℝ ↦ NormedSpace.exp (x • T)) (Ioi 0) := by
    let : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.l2OpNormedAlgebraReal
    let : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
    have hcont : Continuous (fun x : ℝ ↦ NormedSpace.exp (x • T)) :=
      NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
    have hdom : IntegrableOn (fun x : ℝ ↦ C * Real.exp (-a * x)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (a := -a) (by linarith) 0).const_mul C
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact hdecay x (le_of_lt hx)
  ext i j
  rw [h.neg_inv_apply_eq_integral_exp i j]
  exact (matrixEntryCLM i j).integral_comp_comm hint_mat

/-- Every entry of `(-T)⁻¹` is nonnegative for a subgenerator `T`. -/
theorem IsSubgenerator.neg_inv_apply_nonneg {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (h : IsSubgenerator T) (i j : Fin n) :
    0 ≤ ((-T)⁻¹) i j := by
  rw [h.neg_inv_apply_eq_integral_exp i j]
  exact setIntegral_nonneg measurableSet_Ioi fun x hx ↦
    h.exp_smul_apply_nonneg (le_of_lt hx) i j

/-- Exposed entrywise power-series expansion of `NormedSpace.exp M i j`. -/
lemma exp_apply_eq_tsum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    NormedSpace.exp M i j = ∑' m : ℕ, ((m.factorial : ℝ)⁻¹) * (M ^ m) i j := by
  open scoped Matrix.Norms.L2Operator in
  have hsum_mat : Summable (fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹) • M ^ m) := by
    let : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.l2OpNormedAlgebraReal
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_summable (𝕂 := ℝ) M
  let evalIJ : Matrix (Fin n) (Fin n) ℝ →+ ℝ :=
    (Matrix.entryLinearMap ℝ ℝ i j).toAddMonoidHom
  have hcont_eval : Continuous evalIJ := by
    change Continuous fun A : Matrix (Fin n) (Fin n) ℝ ↦ A i j
    exact (continuous_apply j).comp (continuous_apply i)
  have hhas := hsum_mat.hasSum.map evalIJ hcont_eval
  rw [NormedSpace.exp_eq_tsum ℝ]
  simpa [evalIJ, Function.comp_def] using hhas.tsum_eq.symm

/-- Every diagonal entry of `(-T)⁻¹` is strictly positive for a subgenerator `T`. -/
theorem IsSubgenerator.neg_inv_diag_pos {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (h : IsSubgenerator T) (i : Fin n) :
    0 < ((-T)⁻¹) i i := by
  let c : ℝ := -T i i
  have hc_pos : 0 < c := neg_pos.mpr (h.diag_neg i)
  have hlower : ∀ x : ℝ, 0 ≤ x → Real.exp (-c * x) ≤ NormedSpace.exp (x • T) i i := by
    intro x hx
    let r : ℝ := 1 + ∑ k : Fin n, (-T k k)
    let S : Matrix (Fin n) (Fin n) ℝ := T + r • 1
    have hr_ge : ∀ k : Fin n, -T k k ≤ r := by
      intro k
      have hsingle : -T k k ≤ ∑ m : Fin n, (-T m m) :=
        Finset.single_le_sum (fun m _ ↦ neg_nonneg.mpr (h.diag_neg m).le) (Finset.mem_univ k)
      linarith
    have hS_nonneg : S.IsEntrywiseNonneg := by
      intro p q
      by_cases hpq : p = q
      · subst hpq
        simp only [S, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
          mul_one]
        linarith [hr_ge p]
      · simp only [S, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hpq, smul_eq_mul,
          mul_zero, add_zero]
        exact h.isMetzler.offDiag hpq
    let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun k ↦ r + T k k)
    have hD_le_S : ∀ p q : Fin n, D p q ≤ S p q := by
      intro p q
      by_cases hpq : p = q
      · subst hpq; simp [D, S, add_comm]
      · simp only [D, Matrix.diagonal_apply_ne _ hpq]; exact hS_nonneg p q
    have hpow_le : ∀ m : ℕ, ((x • D) ^ m) i i ≤ ((x • S) ^ m) i i := by
      suffices hall : ∀ m : ℕ, ∀ p q : Fin n,
          0 ≤ ((x • D) ^ m) p q ∧ ((x • D) ^ m) p q ≤ ((x • S) ^ m) p q from
        fun m ↦ (hall m i i).2
      intro m
      induction m with
      | zero =>
        intro p q
        simp only [pow_zero]
        exact ⟨Matrix.isEntrywiseNonneg_one p q, le_rfl⟩
      | succ m ih =>
        intro p q
        rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
        have hd_nn : ∀ k u : Fin n, 0 ≤ (x • D) k u := by
          intro k u
          by_cases hku : k = u
          · subst hku
            simp only [D, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
            exact mul_nonneg hx (by linarith [hr_ge k])
          · simp [D, hku]
        refine ⟨Finset.sum_nonneg fun k _ ↦ mul_nonneg (ih p k).1 (hd_nn k q),
          Finset.sum_le_sum fun k _ ↦ mul_le_mul (ih p k).2 ?_ (hd_nn k q)
            ((hS_nonneg.smul hx).pow m p k)⟩
        simp only [Matrix.smul_apply, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (hD_le_S k q) hx
    have hsplit : x • T = (-(x * r)) • (1 : Matrix (Fin n) (Fin n) ℝ) + x • S := by
      simp [S, smul_add, smul_smul, add_comm]
    have hcomm : Commute ((-(x * r)) • (1 : Matrix (Fin n) (Fin n) ℝ)) (x • S) :=
      (Commute.one_left (x • S)).smul_left (-(x * r))
    have hexp_T : NormedSpace.exp (x • T) i i =
        Real.exp (-(x * r)) * NormedSpace.exp (x • S) i i := by
      rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, Matrix.exp_smul_one, Matrix.smul_mul,
        Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
    have hsplitD : Matrix.diagonal (fun k ↦ x * T k k) =
        (-(x * r)) • (1 : Matrix (Fin n) (Fin n) ℝ) + x • D := by
      ext p q
      by_cases hpq : p = q
      · subst hpq; simp [D]; ring
      · simp [D, hpq]
    have hcommD : Commute ((-(x * r)) • (1 : Matrix (Fin n) (Fin n) ℝ)) (x • D) :=
      (Commute.one_left (x • D)).smul_left (-(x * r))
    have hexp_D : Real.exp (-c * x) =
        Real.exp (-(x * r)) * NormedSpace.exp (x • D) i i := by
      have h1 : Matrix.diagonal (fun k ↦ Real.exp (x * T k k)) i i = Real.exp (-c * x) := by
        simp [c, mul_comm]
      have h2 : Matrix.diagonal (fun k ↦ Real.exp (x * T k k)) =
          NormedSpace.exp (Matrix.diagonal (fun k ↦ x * T k k)) := by
        rw [Matrix.exp_diagonal]
        congr 1
        ext k
        rw [Real.exp_eq_exp_ℝ]
        simp_rw [NormedSpace.exp_eq_tsum ℝ]
        rw [Pi.tsum_apply]
        · simp
        · refine Pi.summable.mpr fun j ↦ ?_
          simpa [smul_eq_mul, div_eq_inv_mul] using Real.summable_pow_div_factorial (x * T j j)
      rw [← h1, h2, hsplitD, Matrix.exp_add_of_commute _ _ hcommD, Matrix.exp_smul_one,
        Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
    rw [hexp_T, hexp_D]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have hsum_le : ∀ M : Matrix (Fin n) (Fin n) ℝ,
        Summable (fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹) * (M ^ m) i i) := by
      intro M
      open scoped Matrix.Norms.L2Operator in
      have hsum_mat : Summable (fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹) • M ^ m) := by
        let : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.l2OpNormedAlgebraReal
        simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_summable (𝕂 := ℝ) M
      let evalII : Matrix (Fin n) (Fin n) ℝ →+ ℝ :=
        (Matrix.entryLinearMap ℝ ℝ i i).toAddMonoidHom
      have hcont_eval : Continuous evalII := by
        change Continuous fun A : Matrix (Fin n) (Fin n) ℝ ↦ A i i
        exact (continuous_apply i).comp (continuous_apply i)
      exact ⟨_, by simpa [evalII, Function.comp_def] using hsum_mat.hasSum.map evalII hcont_eval⟩
    rw [exp_apply_eq_tsum (x • D) i i, exp_apply_eq_tsum (x • S) i i]
    exact Summable.tsum_le_tsum
      (fun m ↦ mul_le_mul_of_nonneg_left (hpow_le m) (by positivity))
      (hsum_le (x • D)) (hsum_le (x • S))
  rw [h.neg_inv_apply_eq_integral_exp i i]
  have hint_lower : IntegrableOn (fun x : ℝ ↦ Real.exp (-c * x)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hint_val : ∫ x in Ioi (0 : ℝ), Real.exp (-c * x) = c⁻¹ := by
    rw [integral_exp_mul_Ioi (by linarith) 0]
    simp [div_eq_mul_inv]
  have hle_int : ∫ x in Ioi (0 : ℝ), Real.exp (-c * x) ≤
      ∫ x in Ioi (0 : ℝ), NormedSpace.exp (x • T) i i :=
    setIntegral_mono_on hint_lower (h.integrableOn_exp_smul_apply i i) measurableSet_Ioi
      fun x hx ↦ hlower x (le_of_lt hx)
  rw [hint_val] at hle_int
  exact lt_of_lt_of_le (inv_pos.mpr hc_pos) hle_int

end SpectralTheory

/-! ### 3. Phase-Type Probability Law, CDF, Survival, and Raw Moments -/

section ProbabilityAndMoments

/-- The **absorption / exit rate vector** $\bm{t} = -\bm{T}\mathds{1}_n \in \mathbb{R}^n$. -/
def phExitRates {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) : Fin n → ℝ :=
  -(T *ᵥ onesVec n)

/-- Definitional expansion of `phExitRates`. -/
theorem phExitRates_def {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) :
    phExitRates T = -(T *ᵥ onesVec n) :=
  rfl

/-- Coordinatewise formula `phExitRates T i = -∑ j, T i j`. -/
@[simp, grind =]
theorem phExitRates_apply {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    phExitRates T i = -∑ j, T i j := by
  simp [phExitRates, Matrix.mulVec, dotProduct]

/-- When row sums of `T` are nonpositive, every absorption rate `phExitRates T i` is nonnegative. -/
theorem phExitRates_nonneg {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hrow : ∀ i, ∑ j, T i j ≤ 0) (i : Fin n) :
    0 ≤ phExitRates T i := by
  rw [phExitRates_apply]
  linarith [hrow i]

/-- The **survival function** $S(x) = \bm{\alpha} e^{x\bm{T}} \mathds{1}_n$ for $x \ge 0$ (and $1$
for $x < 0$). -/
noncomputable def phSurvival {n : ℕ} (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ)
    (x : ℝ) : ℝ :=
  if 0 ≤ x then (α ᵥ* NormedSpace.exp (x • T)) ⬝ᵥ onesVec n else 1

/-- Definitional expansion of `phSurvival`. -/
theorem phSurvival_def {n : ℕ} (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) (x : ℝ) :
    phSurvival α T x = if 0 ≤ x then (α ᵥ* NormedSpace.exp (x • T)) ⬝ᵥ onesVec n else 1 :=
  rfl

/-- Evaluation of `phSurvival` on `0 ≤ x`. -/
theorem phSurvival_of_nonneg {n : ℕ} (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ)
    {x : ℝ} (hx : 0 ≤ x) :
    phSurvival α T x = (α ᵥ* NormedSpace.exp (x • T)) ⬝ᵥ onesVec n := by
  simp [phSurvival, hx]

/-- Evaluation of `phSurvival` on `x < 0`. -/
theorem phSurvival_of_neg {n : ℕ} (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ)
    {x : ℝ} (hx : x < 0) :
    phSurvival α T x = 1 := by
  simp [phSurvival, not_le.mpr hx]

/-- The **cumulative distribution function** $F(x) = 1 - \bm{\alpha} e^{x\bm{T}} \mathds{1}_n$ for
$x \ge 0$ (and $0$ for $x < 0$). -/
noncomputable def phCDF {n : ℕ} (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then 1 - (α ᵥ* NormedSpace.exp (x • T)) ⬝ᵥ onesVec n else 0

/-- Definitional expansion of `phCDF`. -/
theorem phCDF_def {n : ℕ} (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) (x : ℝ) :
    phCDF α T x = if 0 ≤ x then 1 - (α ᵥ* NormedSpace.exp (x • T)) ⬝ᵥ onesVec n else 0 :=
  rfl

/-- Evaluation of `phCDF` on `0 ≤ x`. -/
theorem phCDF_of_nonneg {n : ℕ} (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ)
    {x : ℝ} (hx : 0 ≤ x) :
    phCDF α T x = 1 - (α ᵥ* NormedSpace.exp (x • T)) ⬝ᵥ onesVec n := by
  simp [phCDF, hx]

/-- Evaluation of `phCDF` on `x < 0`. -/
theorem phCDF_of_neg {n : ℕ} (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ)
    {x : ℝ} (hx : x < 0) :
    phCDF α T x = 0 := by
  simp [phCDF, not_le.mpr hx]

/-- Complement identity `phCDF α T x + phSurvival α T x = 1` for all `x : ℝ`. -/
@[simp, grind =]
theorem phCDF_add_phSurvival {n : ℕ} (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) (x : ℝ) :
    phCDF α T x + phSurvival α T x = 1 := by
  by_cases hx : 0 ≤ x <;> simp [phCDF, phSurvival, hx]

/-- The **phase-type probability density function** $f(x) = \bm{\alpha} e^{x\bm{T}} (-\bm{T}
\mathds{1}_n)$ for $x > 0$ (and $0$ for $x \le 0$). -/
noncomputable def phDensity {n : ℕ} (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) (x : ℝ) : ℝ :=
  if 0 < x then (α ᵥ* NormedSpace.exp (x • T)) ⬝ᵥ phExitRates T else 0

/-- Definitional expansion of `phDensity`. -/
theorem phDensity_def {n : ℕ} (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) (x : ℝ) :
    phDensity α T x = if 0 < x then (α ᵥ* NormedSpace.exp (x • T)) ⬝ᵥ phExitRates T else 0 :=
  rfl

/-- Evaluation of `phDensity` on `0 < x`. -/
theorem phDensity_of_pos {n : ℕ} (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ)
    {x : ℝ} (hx : 0 < x) :
    phDensity α T x = (α ᵥ* NormedSpace.exp (x • T)) ⬝ᵥ phExitRates T := by
  simp [phDensity, hx]

/-- Evaluation of `phDensity` on `x ≤ 0`. -/
theorem phDensity_of_nonpos {n : ℕ} (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ)
    {x : ℝ} (hx : x ≤ 0) :
    phDensity α T x = 0 := by
  simp [phDensity, not_lt.mpr hx]

/-- The **phase-type probability measure** on `ℝ` with Lebesgue density `phDensity α T`. -/
noncomputable def phMeasure {n : ℕ} (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (phDensity α T x))

/-- Definitional expansion of `phMeasure`. -/
theorem phMeasure_def {n : ℕ} (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) :
    phMeasure α T = volume.withDensity (fun x ↦ ENNReal.ofReal (phDensity α T x)) :=
  rfl

/-- The **matrix-algebraic $i$-th raw moment**
$m_i = i! (-1)^i \bm{\alpha} \bm{T}^{-i} \mathds{1}_n$. -/
noncomputable def phMatrixMoment {n : ℕ} (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ)
    (i : ℕ) : ℝ :=
  (i.factorial : ℝ) * (-1 : ℝ) ^ i * ((α ᵥ* (T⁻¹ ^ i)) ⬝ᵥ onesVec n)

/-- Definitional expansion of `phMatrixMoment`. -/
theorem phMatrixMoment_def {n : ℕ} (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) :
    phMatrixMoment α T i =
      (i.factorial : ℝ) * (-1 : ℝ) ^ i * ((α ᵥ* (T⁻¹ ^ i)) ⬝ᵥ onesVec n) :=
  rfl

/-- At order `i = 0`, `phMatrixMoment α T 0 = ∑ k, α k`. -/
@[simp, grind =]
theorem phMatrixMoment_zero {n : ℕ} (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) :
    phMatrixMoment α T 0 = ∑ k, α k := by
  simp [phMatrixMoment, dotProduct]

private lemma neg_matrix_inv {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) :
    (-T)⁻¹ = -T⁻¹ := by
  have h1 : -T = (-1 : ℝ) • T := by simp
  by_cases hdet : IsUnit T.det
  · refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_nonsing_inv T hdet]
  · have hdet_neg : ¬IsUnit (-T).det := by
      intro hneg
      apply hdet
      rw [h1, Matrix.det_smul] at hneg
      have hpm : IsUnit ((-1 : ℝ) ^ Fintype.card (Fin n)) :=
        IsUnit.pow _ (IsUnit.mk0 (-1 : ℝ) (by norm_num))
      exact (IsUnit.mul_iff.mp hneg).2
    rw [Matrix.nonsing_inv_apply_not_isUnit T hdet,
      Matrix.nonsing_inv_apply_not_isUnit (-T) hdet_neg, neg_zero]

/-- **Sign-absorbed matrix moment formula**:
`phMatrixMoment α T i = i.factorial * ((α ᵥ* ((-T)⁻¹ ^ i)) ⬝ᵥ onesVec n)`. -/
theorem phMatrixMoment_eq_neg_inv_pow {n : ℕ} (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ)
    (i : ℕ) :
    phMatrixMoment α T i = (i.factorial : ℝ) * ((α ᵥ* ((-T)⁻¹ ^ i)) ⬝ᵥ onesVec n) := by
  have hpow : (-T)⁻¹ ^ i = (-1 : ℝ) ^ i • (T⁻¹ ^ i) := by
    rw [neg_matrix_inv]
    have hsmul : -T⁻¹ = (-1 : ℝ) • T⁻¹ := by simp
    rw [hsmul, smul_pow]
  rw [hpow, Matrix.vecMul_smul, smul_dotProduct, smul_eq_mul, phMatrixMoment]
  ring

/-- Nonnegativity of `phDensity α T x` for all `x : ℝ` when `(α, T)` is a Markovian PH
representation. -/
theorem IsMarkovianPH.phDensity_nonneg {n : ℕ} {α : Fin n → ℝ} {T : Matrix (Fin n) (Fin n) ℝ}
    (h : IsMarkovianPH α T) (x : ℝ) :
    0 ≤ phDensity α T x := by
  by_cases hx : 0 < x
  · rw [phDensity_of_pos α T hx, dotProduct]
    refine Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ ?_
    · rw [Matrix.vecMul, dotProduct]
      exact Finset.sum_nonneg fun k _ ↦
        mul_nonneg (h.isProbVec.nonneg k) (h.isSubgenerator.exp_smul_apply_nonneg hx.le k j)
    · exact phExitRates_nonneg h.isSubgenerator.row_sum_nonpos j
  · rw [phDensity_of_nonpos α T (not_lt.mp hx)]

private lemma continuous_phDensity_core {n : ℕ} (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) :
    Continuous fun x : ℝ ↦ (α ᵥ* NormedSpace.exp (x • T)) ⬝ᵥ phExitRates T := by
  simp only [dotProduct, Matrix.vecMul]
  refine continuous_finsetSum _ fun j _ ↦ Continuous.mul ?_ continuous_const
  exact continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_exp_smul_apply T k j)

/-- Measurability of `phDensity α T`. -/
theorem measurable_phDensity {n : ℕ} (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (phDensity α T) :=
  Measurable.ite measurableSet_Ioi (continuous_phDensity_core α T).measurable measurable_const

/-- **Derivative of the phase-type survival core**:
`(fun u ↦ (α ᵥ* exp (u • T)) ⬝ᵥ onesVec n)` has derivative
`-((α ᵥ* exp (x • T)) ⬝ᵥ phExitRates T)` at `x`. -/
theorem hasDerivAt_phSurvival_core {n : ℕ} (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ)
    (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (α ᵥ* NormedSpace.exp (u • T)) ⬝ᵥ onesVec n)
      (-((α ᵥ* NormedSpace.exp (x • T)) ⬝ᵥ phExitRates T)) x := by
  have hcoord : ∀ k j : Fin n,
      HasDerivAt (fun u : ℝ ↦ α k * NormedSpace.exp (u • T) k j)
        (α k * (NormedSpace.exp (x • T) * T) k j) x :=
    fun k j ↦ (Matrix.hasDerivAt_exp_smul_const_apply T x k j).const_mul (α k)
  have hsum : HasDerivAt
      (fun u : ℝ ↦ ∑ j : Fin n, (∑ k : Fin n, α k * NormedSpace.exp (u • T) k j) * 1)
      (∑ j : Fin n, (∑ k : Fin n, α k * (NormedSpace.exp (x • T) * T) k j) * 1) x :=
    HasDerivAt.fun_sum fun j _ ↦ (HasDerivAt.fun_sum fun k _ ↦ hcoord k j).mul_const 1
  have hfun : (fun u : ℝ ↦ ∑ j : Fin n, (∑ k : Fin n, α k * NormedSpace.exp (u • T) k j) * 1) =
      fun u : ℝ ↦ (α ᵥ* NormedSpace.exp (u • T)) ⬝ᵥ onesVec n := by
    funext u
    simp [dotProduct, Matrix.vecMul]
  rw [hfun] at hsum
  refine hsum.congr_deriv ?_
  calc ∑ j : Fin n, (∑ k : Fin n, α k * (NormedSpace.exp (x • T) * T) k j) * 1
      = (α ᵥ* (NormedSpace.exp (x • T) * T)) ⬝ᵥ onesVec n := by
          simp [dotProduct, Matrix.vecMul]
    _ = (α ᵥ* NormedSpace.exp (x • T)) ⬝ᵥ (T *ᵥ onesVec n) := by
          rw [← Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec]
    _ = -((α ᵥ* NormedSpace.exp (x • T)) ⬝ᵥ phExitRates T) := by
          simp [phExitRates]

/-- **FTC for the phase-type density on `[0, x]`**: for any Markovian PH `(α, T)` and `0 ≤ x`,
`∫ t in (0 : ℝ)..x, phDensity α T t = 1 - (α ᵥ* NormedSpace.exp (x • T)) ⬝ᵥ onesVec n`. -/
theorem IsMarkovianPH.intervalIntegral_phDensity {n : ℕ} {α : Fin n → ℝ}
    {T : Matrix (Fin n) (Fin n) ℝ} (h : IsMarkovianPH α T) {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, phDensity α T t =
      1 - (α ᵥ* NormedSpace.exp (x • T)) ⬝ᵥ onesVec n := by
  have hae : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) x →
      phDensity α T t = (α ᵥ* NormedSpace.exp (t • T)) ⬝ᵥ phExitRates T := by
    filter_upwards with t ht
    rw [uIoc_of_le hx] at ht
    exact phDensity_of_pos α T ht.1
  rw [intervalIntegral.integral_congr_ae hae]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) x,
      HasDerivAt (fun u : ℝ ↦ -((α ᵥ* NormedSpace.exp (u • T)) ⬝ᵥ onesVec n))
        ((α ᵥ* NormedSpace.exp (t • T)) ⬝ᵥ phExitRates T) t := by
    intro t _
    have hd := (hasDerivAt_phSurvival_core α T t).neg
    have hfun : (-fun u : ℝ ↦ (α ᵥ* NormedSpace.exp (u • T)) ⬝ᵥ onesVec n) =
        fun u : ℝ ↦ -((α ᵥ* NormedSpace.exp (u • T)) ⬝ᵥ onesVec n) := rfl
    rw [hfun, neg_neg] at hd
    exact hd
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ (α ᵥ* NormedSpace.exp (t • T)) ⬝ᵥ phExitRates T) volume 0 x :=
    (continuous_phDensity_core α T).intervalIntegrable 0 x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h0 : (α ᵥ* NormedSpace.exp ((0 : ℝ) • T)) ⬝ᵥ onesVec n = 1 := by
    simp [zero_smul, NormedSpace.exp_zero, dotProduct, h.isProbVec.sum_eq_one]
  linarith

/-- **Integrability of `x ^ m * phDensity α T x` on `(0, ∞)`**. -/
theorem IsSubgenerator.integrableOn_pow_mul_phDensity {n : ℕ} (α : Fin n → ℝ)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsSubgenerator T) (m : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ m * phDensity α T x) (Ioi 0) := by
  have hcore : IntegrableOn
      (fun x : ℝ ↦ x ^ m * ((α ᵥ* NormedSpace.exp (x • T)) ⬝ᵥ phExitRates T)) (Ioi 0) := by
    have hrewrite :
        (fun x : ℝ ↦ x ^ m * ((α ᵥ* NormedSpace.exp (x • T)) ⬝ᵥ phExitRates T)) =
          fun x : ℝ ↦ ∑ j : Fin n, ∑ k : Fin n,
            (α k * phExitRates T j) * (x ^ m * NormedSpace.exp (x • T) k j) := by
      funext x
      simp only [dotProduct, Matrix.vecMul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hrewrite]
    exact integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
      (hT.integrableOn_pow_mul_exp_smul_apply m k j).const_mul _
  refine hcore.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  rw [phDensity_of_pos α T hx]

/-- Global Lebesgue integrability of `x ^ m * phDensity α T x` on `ℝ` for any subgenerator `T`. -/
theorem IsSubgenerator.integrable_pow_mul_phDensity {n : ℕ} (α : Fin n → ℝ)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsSubgenerator T) (m : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ m * phDensity α T x) volume := by
  have hioi := hT.integrableOn_pow_mul_phDensity α m
  have hiic : IntegrableOn (fun x : ℝ ↦ x ^ m * phDensity α T x) (Iic 0) := by
    have hzero : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Iic 0) := integrableOn_zero
    refine hzero.congr_fun (fun x hx ↦ ?_) measurableSet_Iic
    simp [phDensity_of_nonpos α T hx]
  have huniv : Iic (0 : ℝ) ∪ Ioi (0 : ℝ) = univ := Iic_union_Ioi
  rw [← integrableOn_univ, ← huniv]
  exact hiic.union hioi

/-- **Normalization of the phase-type density on `(0, ∞)`**: `∫ t in Ioi 0, phDensity α T t = 1`. -/
theorem IsMarkovianPH.integral_Ioi_phDensity {n : ℕ} {α : Fin n → ℝ}
    {T : Matrix (Fin n) (Fin n) ℝ} (h : IsMarkovianPH α T) :
    ∫ t in Ioi (0 : ℝ), phDensity α T t = 1 := by
  have hint : IntegrableOn (phDensity α T) (Ioi 0) := by
    simpa using h.isSubgenerator.integrableOn_pow_mul_phDensity α 0
  have hlim_int := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint tendsto_id
  have hlim_surv : Tendsto
      (fun x : ℝ ↦ 1 - (α ᵥ* NormedSpace.exp (x • T)) ⬝ᵥ onesVec n) atTop (𝓝 1) := by
    have hexp := h.isSubgenerator.tendsto_exp_smul_atTop_zero
    have hdot_cont :
        Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ (α ᵥ* M) ⬝ᵥ onesVec n) := by
      simp only [dotProduct, Matrix.vecMul]
      exact continuous_finsetSum _ fun j _ ↦
        (continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_apply_apply k j)).mul
          continuous_const
    have hdot_zero : Tendsto (fun x : ℝ ↦ (α ᵥ* NormedSpace.exp (x • T)) ⬝ᵥ onesVec n)
        atTop (𝓝 0) := by
      have h0 : (α ᵥ* (0 : Matrix (Fin n) (Fin n) ℝ)) ⬝ᵥ onesVec n = 0 := by simp
      have hc := (hdot_cont.tendsto 0).comp hexp
      rw [h0] at hc
      exact hc
    simpa using tendsto_const_nhds.sub hdot_zero
  refine tendsto_nhds_unique hlim_int (hlim_surv.congr' ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  exact (h.intervalIntegral_phDensity hx).symm

/-- **Every Markovian PH representation defines a bona fide probability measure on `ℝ`**. -/
theorem IsMarkovianPH.isProbabilityMeasure_phMeasure {n : ℕ} {α : Fin n → ℝ}
    {T : Matrix (Fin n) (Fin n) ℝ} (h : IsMarkovianPH α T) :
    IsProbabilityMeasure (phMeasure α T) := by
  constructor
  rw [phMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (phDensity α T) volume := by
    simpa using h.isSubgenerator.integrable_pow_mul_phDensity α 0
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall h.phDensity_nonneg)]
  have hsplit : ∫ t : ℝ, phDensity α T t =
      (∫ t in Iic (0 : ℝ), phDensity α T t) + ∫ t in Ioi (0 : ℝ), phDensity α T t := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn, Iic_union_Ioi, Measure.restrict_univ]
  have hiic : ∫ t in Iic (0 : ℝ), phDensity α T t = 0 := by
    rw [setIntegral_congr_fun measurableSet_Iic (fun x hx ↦ phDensity_of_nonpos α T hx)]
    simp
  rw [hsplit, hiic, zero_add, h.integral_Ioi_phDensity, ENNReal.ofReal_one]

/-- **Exact CDF theorem**: `ProbabilityTheory.cdf (phMeasure α T) x = phCDF α T x`. -/
theorem IsMarkovianPH.cdf_phMeasure_eq {n : ℕ} {α : Fin n → ℝ}
    {T : Matrix (Fin n) (Fin n) ℝ} (h : IsMarkovianPH α T) (x : ℝ) :
    ProbabilityTheory.cdf (phMeasure α T) x = phCDF α T x := by
  let _ : IsProbabilityMeasure (phMeasure α T) := h.isProbabilityMeasure_phMeasure
  rw [ProbabilityTheory.cdf_eq_real, Measure.real, phMeasure_def,
    withDensity_apply _ measurableSet_Iic]
  have hint : Integrable (phDensity α T) volume := by
    simpa using h.isSubgenerator.integrable_pow_mul_phDensity α 0
  rw [← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
    (Eventually.of_forall h.phDensity_nonneg)]
  by_cases hx : 0 ≤ x
  · have hunion : Iic x = Iic (0 : ℝ) ∪ Ioc (0 : ℝ) x := (Iic_union_Ioc_eq_Iic hx).symm
    rw [hunion, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      hint.integrableOn hint.integrableOn]
    have hiic : ∫ t in Iic (0 : ℝ), phDensity α T t = 0 := by
      rw [setIntegral_congr_fun measurableSet_Iic (fun t ht ↦ phDensity_of_nonpos α T ht)]
      simp
    rw [hiic, zero_add, ← intervalIntegral.integral_of_le hx]
    have hint_nonneg : 0 ≤ ∫ t in (0 : ℝ)..x, phDensity α T t :=
      intervalIntegral.integral_nonneg hx fun t _ ↦ h.phDensity_nonneg t
    rw [ENNReal.toReal_ofReal hint_nonneg, h.intervalIntegral_phDensity hx, phCDF_of_nonneg α T hx]
  · have hxlt : x < 0 := not_le.mp hx
    have hiic : ∫ t in Iic x, phDensity α T t = 0 := by
      rw [setIntegral_congr_fun measurableSet_Iic
        (fun t ht ↦ phDensity_of_nonpos α T (ht.trans hxlt.le))]
      simp
    rw [hiic, ENNReal.ofReal_zero, ENNReal.toReal_zero, phCDF_of_neg α T hxlt]

/-- On `0 ≤ x`, `ProbabilityTheory.cdf (phMeasure α T) x` evaluates to
`1 - (α ᵥ* NormedSpace.exp (x • T)) ⬝ᵥ onesVec n`. -/
theorem IsMarkovianPH.cdf_phMeasure_of_nonneg {n : ℕ} {α : Fin n → ℝ}
    {T : Matrix (Fin n) (Fin n) ℝ} (h : IsMarkovianPH α T) {x : ℝ} (hx : 0 ≤ x) :
    ProbabilityTheory.cdf (phMeasure α T) x =
      1 - (α ᵥ* NormedSpace.exp (x • T)) ⬝ᵥ onesVec n := by
  rw [h.cdf_phMeasure_eq x, phCDF_of_nonneg α T hx]

/-- **Polynomial moment integrability**: `x ↦ x ^ i` is integrable with respect to
`phMeasure α T`. -/
theorem IsMarkovianPH.integrable_pow_phMeasure {n : ℕ} {α : Fin n → ℝ}
    {T : Matrix (Fin n) (Fin n) ℝ} (h : IsMarkovianPH α T) (i : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ i) (phMeasure α T) := by
  rw [phMeasure_def]
  have hf_meas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (phDensity α T x)) :=
    (measurable_phDensity α T).ennreal_ofReal
  have hf_lt : ∀ᵐ x ∂volume, ENNReal.ofReal (phDensity α T x) < ∞ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integrable_withDensity_iff hf_meas hf_lt]
  refine (h.isSubgenerator.integrable_pow_mul_phDensity α i).congr ?_
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (h.phDensity_nonneg x)]

private theorem IsSubgenerator.integral_Ioi_pow_mul_exp_smul_apply {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℝ} (h : IsSubgenerator T) :
    ∀ i : ℕ, ∀ p q : Fin n,
      ∫ x in Ioi (0 : ℝ), x ^ i * NormedSpace.exp (x • T) p q =
        (i.factorial : ℝ) * (((-T)⁻¹ ^ (i + 1)) p q)
  | 0, p, q => by
      simp [pow_one, h.neg_inv_apply_eq_integral_exp p q]
  | i + 1, p, q => by
      let J : Matrix (Fin n) (Fin n) ℝ :=
        Matrix.of fun r s ↦ ∫ x in Ioi (0 : ℝ), x ^ (i + 1) * NormedSpace.exp (x • T) r s
      let K : Matrix (Fin n) (Fin n) ℝ :=
        Matrix.of fun r s ↦ ∫ x in Ioi (0 : ℝ), x ^ i * NormedSpace.exp (x • T) r s
      have hK_eq : K = (i.factorial : ℝ) • ((-T)⁻¹ ^ (i + 1)) := by
        ext r s
        simp [K, h.integral_Ioi_pow_mul_exp_smul_apply i r s]
      have hTJ : (-T) * J = ((i + 1 : ℕ) : ℝ) • K := by
        ext r s
        rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
        have hsum_int :
            ∑ k : Fin n, (-T) r k * J k s =
              ∫ x in Ioi (0 : ℝ),
                ∑ k : Fin n, (-T) r k * (x ^ (i + 1) * NormedSpace.exp (x • T) k s) := by
          rw [integral_finsetSum Finset.univ fun k _ ↦
            (h.integrableOn_pow_mul_exp_smul_apply (i + 1) k s).const_mul ((-T) r k)]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp [J]
          rw [← integral_const_mul]
        rw [hsum_int]
        let F : ℝ → ℝ := fun u ↦ -(u ^ (i + 1) * NormedSpace.exp (u • T) r s)
        have hF_deriv : ∀ x ∈ Ici (0 : ℝ),
            HasDerivAt F
              ((∑ k : Fin n, (-T) r k * (x ^ (i + 1) * NormedSpace.exp (x • T) k s)) -
                ((i + 1 : ℕ) : ℝ) * (x ^ i * NormedSpace.exp (x • T) r s)) x := by
          intro x _
          have hd1 : HasDerivAt (fun u : ℝ ↦ u ^ (i + 1)) (((i + 1 : ℕ) : ℝ) * x ^ i) x := by
            simpa using hasDerivAt_pow (i + 1) x
          have hd2 := hasDerivAt_exp_smul_apply_left T x r s
          refine (hd1.mul hd2).neg.congr_deriv ?_
          rw [Matrix.mul_apply, Finset.mul_sum]
          have hsum_eq :
              ∑ k : Fin n, x ^ (i + 1) * (T r k * NormedSpace.exp (x • T) k s) =
                -∑ k : Fin n, (-T) r k * (x ^ (i + 1) * NormedSpace.exp (x • T) k s) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp [Matrix.neg_apply]
            ring
          rw [hsum_eq]
          ring
        have hint1 : IntegrableOn
            (fun x : ℝ ↦ ∑ k : Fin n, (-T) r k * (x ^ (i + 1) * NormedSpace.exp (x • T) k s))
            (Ioi 0) :=
          integrable_finsetSum Finset.univ fun k _ ↦
            (h.integrableOn_pow_mul_exp_smul_apply (i + 1) k s).const_mul ((-T) r k)
        have hint2 : IntegrableOn
            (fun x : ℝ ↦ ((i + 1 : ℕ) : ℝ) * (x ^ i * NormedSpace.exp (x • T) r s)) (Ioi 0) :=
          (h.integrableOn_pow_mul_exp_smul_apply i r s).const_mul ((i + 1 : ℕ) : ℝ)
        have htend : Tendsto F atTop (𝓝 0) := by
          simpa [F] using (h.tendsto_pow_mul_exp_smul_apply_atTop_zero (i + 1) r s).neg
        have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv (hint1.sub hint2) htend
        have hF0 : F 0 = 0 := by simp [F]
        rw [hF0, sub_zero] at hftc
        have hsplit := integral_sub hint1 hint2
        rw [hftc, integral_const_mul] at hsplit
        have hsplit' :
            (∫ x in Ioi (0 : ℝ),
                ∑ k : Fin n, (-T) r k * (x ^ (i + 1) * NormedSpace.exp (x • T) k s)) =
              ((i + 1 : ℕ) : ℝ) * ∫ x in Ioi (0 : ℝ), x ^ i * NormedSpace.exp (x • T) r s :=
          eq_of_sub_eq_zero hsplit.symm
        simpa [K] using hsplit'
      have hdet_neg : IsUnit (-T).det := by
        have h1 : -T = (-1 : ℝ) • T := by simp
        rw [h1, Matrix.det_smul]
        exact (IsUnit.pow _ (IsUnit.mk0 (-1 : ℝ) (by norm_num))).mul
          (IsUnit.mk0 T.det h.det_ne_zero)
      have hJ_eq : J = ((i + 1).factorial : ℝ) • ((-T)⁻¹ ^ (i + 2)) := by
        calc J = ((-T)⁻¹ * (-T)) * J := by rw [Matrix.nonsing_inv_mul (-T) hdet_neg, Matrix.one_mul]
          _ = (-T)⁻¹ * ((-T) * J) := Matrix.mul_assoc _ _ _
          _ = (-T)⁻¹ * (((i + 1 : ℕ) : ℝ) • K) := by rw [hTJ]
          _ = (((i + 1 : ℕ) : ℝ) * (i.factorial : ℝ)) • ((-T)⁻¹ * ((-T)⁻¹ ^ (i + 1))) := by
              rw [hK_eq, Matrix.mul_smul, Matrix.mul_smul, smul_smul]
          _ = ((i + 1).factorial : ℝ) • ((-T)⁻¹ ^ (i + 2)) := by
              rw [← pow_succ', Nat.factorial_succ, Nat.cast_mul]
      simpa [J] using congrFun (congrFun hJ_eq p) q

/-- **Raw Moment Theorem**: for every Markovian PH representation `(α, T)` and `i : ℕ`,
$\int_{\mathbb{R}} x^i \, d\mu(x) = i! (-1)^i \bm{\alpha} \bm{T}^{-i} \mathds{1}_n$. -/
theorem IsMarkovianPH.integral_pow_phMeasure {n : ℕ} {α : Fin n → ℝ}
    {T : Matrix (Fin n) (Fin n) ℝ} (h : IsMarkovianPH α T) (i : ℕ) :
    ∫ x : ℝ, x ^ i ∂(phMeasure α T) = phMatrixMoment α T i := by
  rw [phMeasure_def]
  have hf_meas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (phDensity α T x)) :=
    (measurable_phDensity α T).ennreal_ofReal
  have hf_lt : ∀ᵐ x ∂volume, ENNReal.ofReal (phDensity α T x) < ∞ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hf_meas hf_lt]
  have hcongr_univ :
      (∫ x : ℝ, (ENNReal.ofReal (phDensity α T x)).toReal • x ^ i) =
        ∫ x : ℝ, x ^ i * phDensity α T x := by
    refine integral_congr_ae ?_
    filter_upwards with x
    rw [ENNReal.toReal_ofReal (h.phDensity_nonneg x), smul_eq_mul, mul_comm]
  rw [hcongr_univ]
  have hint := h.isSubgenerator.integrable_pow_mul_phDensity α i
  have hsplit : ∫ x : ℝ, x ^ i * phDensity α T x =
      (∫ x in Iic (0 : ℝ), x ^ i * phDensity α T x) +
        ∫ x in Ioi (0 : ℝ), x ^ i * phDensity α T x := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn, Iic_union_Ioi, Measure.restrict_univ]
  have hiic : ∫ x in Iic (0 : ℝ), x ^ i * phDensity α T x = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      rw [phDensity_of_nonpos α T hx, mul_zero]
  rw [hsplit, hiic, zero_add]
  have hioi_eq :
      ∫ x in Ioi (0 : ℝ), x ^ i * phDensity α T x =
        ∑ j : Fin n, ∑ k : Fin n,
          (α k * phExitRates T j) * ∫ x in Ioi (0 : ℝ), x ^ i * NormedSpace.exp (x • T) k j := by
    have hfun : EqOn (fun x : ℝ ↦ x ^ i * phDensity α T x)
        (fun x : ℝ ↦ ∑ j : Fin n, ∑ k : Fin n,
          (α k * phExitRates T j) * (x ^ i * NormedSpace.exp (x • T) k j)) (Ioi 0) := by
      intro x hx
      dsimp only
      rw [phDensity_of_pos α T hx]
      simp only [dotProduct, Matrix.vecMul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_finsetSum Finset.univ
      fun j _ ↦ integrable_finsetSum _ fun k _ ↦
        (h.isSubgenerator.integrableOn_pow_mul_exp_smul_apply i k j).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun k _ ↦
      (h.isSubgenerator.integrableOn_pow_mul_exp_smul_apply i k j).const_mul _]
    refine Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
  rw [hioi_eq]
  simp_rw [h.isSubgenerator.integral_Ioi_pow_mul_exp_smul_apply i]
  have hdet_neg : IsUnit (-T).det := by
    have h1 : -T = (-1 : ℝ) • T := by simp
    rw [h1, Matrix.det_smul]
    exact (IsUnit.pow _ (IsUnit.mk0 (-1 : ℝ) (by norm_num))).mul
      (IsUnit.mk0 T.det h.isSubgenerator.det_ne_zero)
  have hexit_eq : phExitRates T = (-T) *ᵥ onesVec n := by
    ext j
    simp [phExitRates_apply, Matrix.mulVec, dotProduct]
  have hcancel : ((-T)⁻¹ ^ (i + 1)) *ᵥ phExitRates T = ((-T)⁻¹ ^ i) *ᵥ onesVec n := by
    rw [hexit_eq, pow_succ, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul (-T) hdet_neg, Matrix.mul_one]
  rw [phMatrixMoment_eq_neg_inv_pow]
  calc ∑ j : Fin n, ∑ k : Fin n,
        (α k * phExitRates T j) * ((i.factorial : ℝ) * ((-T)⁻¹ ^ (i + 1)) k j)
      = (i.factorial : ℝ) *
          ∑ k : Fin n, α k * (∑ j : Fin n, ((-T)⁻¹ ^ (i + 1)) k j * phExitRates T j) := by
        rw [Finset.mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (i.factorial : ℝ) * (α ⬝ᵥ (((-T)⁻¹ ^ (i + 1)) *ᵥ phExitRates T)) := rfl
    _ = (i.factorial : ℝ) * (α ⬝ᵥ (((-T)⁻¹ ^ i) *ᵥ onesVec n)) := by rw [hcancel]
    _ = (i.factorial : ℝ) * ((α ᵥ* ((-T)⁻¹ ^ i)) ⬝ᵥ onesVec n) := by
        rw [Matrix.dotProduct_mulVec]

/-- **Strict Moment Positivity**: for every Markovian PH `(α, T)` and `i : ℕ`,
`0 < phMatrixMoment α T i`. -/
theorem IsMarkovianPH.phMatrixMoment_pos {n : ℕ} {α : Fin n → ℝ}
    {T : Matrix (Fin n) (Fin n) ℝ} (h : IsMarkovianPH α T) (i : ℕ) :
    0 < phMatrixMoment α T i := by
  rw [phMatrixMoment_eq_neg_inv_pow]
  have hpow_ones_pos : ∀ m : ℕ, ∀ r : Fin n, 0 < (((-T)⁻¹ ^ m) *ᵥ onesVec n) r := by
    intro m
    induction m with
    | zero =>
      intro r
      simp
    | succ m ih =>
      intro r
      rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
      have hterm_nonneg : ∀ s : Fin n,
          0 ≤ ((-T)⁻¹) r s * (((-T)⁻¹ ^ m) *ᵥ onesVec n) s := fun s ↦
        mul_nonneg (h.isSubgenerator.neg_inv_apply_nonneg r s) (ih s).le
      have hdiag_pos : 0 < ((-T)⁻¹) r r * (((-T)⁻¹ ^ m) *ᵥ onesVec n) r :=
        mul_pos (h.isSubgenerator.neg_inv_diag_pos r) (ih r)
      exact lt_of_lt_of_le hdiag_pos
        (Finset.single_le_sum (fun s _ ↦ hterm_nonneg s) (Finset.mem_univ r))
  obtain ⟨r₀, hr₀⟩ := h.isProbVec.exists_pos
  have hdot_pos : 0 < (α ᵥ* ((-T)⁻¹ ^ i)) ⬝ᵥ onesVec n := by
    rw [← Matrix.dotProduct_mulVec, dotProduct]
    have hterm_nonneg : ∀ r : Fin n, 0 ≤ α r * (((-T)⁻¹ ^ i) *ᵥ onesVec n) r := fun r ↦
      mul_nonneg (h.isProbVec.nonneg r) (hpow_ones_pos i r).le
    have hr₀_pos : 0 < α r₀ * (((-T)⁻¹ ^ i) *ᵥ onesVec n) r₀ :=
      mul_pos hr₀ (hpow_ones_pos i r₀)
    exact lt_of_lt_of_le hr₀_pos
      (Finset.single_le_sum (fun r _ ↦ hterm_nonneg r) (Finset.mem_univ r₀))
  exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos i)) hdot_pos

end ProbabilityAndMoments

end Papers.arxiv_2505_20379

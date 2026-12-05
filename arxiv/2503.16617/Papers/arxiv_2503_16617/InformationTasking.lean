module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Malav Patel, Kento Tomita, and Koki Ho,
"Concurrent Optimization of Satellite Phasing and Tasking for Cislunar Space Situational
Awareness", arXiv:2503.16617 (v1), https://arxiv.org/abs/2503.16617. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.Filter.Extr

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Propagated Fisher Information Matrices and Lower-Level Tasking Programs

Formalization of the propagated Fisher information matrix, binary and LP-relaxed observer-target
tasking schedules, cumulative (`Max`) and minimum-target (`MaxMin`) information gain objectives,
closed-form greedy one-hot optimality, zero LP-ILP integrality gap for cumulative information, and
strict LP-ILP integrality gap for minimum-target information from Sections 3.1 and 3.3 of
Malav Patel, Kento Tomita, and Koki Ho, *Concurrent Optimization of Satellite Phasing and Tasking
for Cislunar Space Situational Awareness* (`arXiv:2503.16617v1`).

## Main declarations

- **Propagated Fisher information matrix**:
  `Optimization.propagatedInfoMatrix`, `Optimization.propagatedInfoMatrix_eq_transpose_mul`,
  `Optimization.isSymm_propagatedInfoMatrix`, `Optimization.posSemidef_propagatedInfoMatrix`,
  `Optimization.diag_propagatedInfoMatrix_nonneg`,
  `Optimization.trace_propagatedInfoMatrix_nonneg`,
  `Optimization.trace_propagatedInfoMatrix_eq_zero_iff`,
  `Optimization.trace_propagatedInfoMatrix_pos`,
  `Optimization.trace_propagatedInfoMatrix_pos_of_isUnit`, and
  `Optimization.exists_propagatedInfoMatrix_neg_offDiag`.
- **Binary, LP-relaxed, and one-hot tasking schedules**:
  `Optimization.IsBinaryTensor`, `Optimization.isBinaryTensor_zero`,
  `Optimization.isBinaryTensor_one`, `Optimization.IsFeasibleTasking`,
  `Optimization.isFeasibleTasking_zero`, `Optimization.feasibleTaskingSet`,
  `Optimization.nonempty_feasibleTaskingSet`, `Optimization.finite_feasibleTaskingSet`,
  `Optimization.IsLPFeasibleTasking`, `Optimization.IsFeasibleTasking.isLPFeasibleTasking`,
  `Optimization.lpFeasibleTaskingSet`,
  `Optimization.feasibleTaskingSet_subset_lpFeasibleTaskingSet`, `Optimization.IsOneHotVec`, and
  `Optimization.isOneHotVec_iff_exists_single`.
- **Cumulative and minimum-target information objectives**:
  `Optimization.cumulInfoObj`, `Optimization.targetInfoGain`,
  `Optimization.sum_targetInfoGain_eq_cumulInfoObj`, `Optimization.minTargetInfoObj`,
  `Optimization.minTargetInfoObj_le_targetInfoGain`, `Optimization.le_minTargetInfoObj_iff`, and
  `Optimization.minTargetInfoObj_mul_card_le_cumulInfoObj`.
- **Lower-level optimality, one-hot characterization, and LP integrality gap**:
  `Optimization.cumulInfoObj_le_ones_of_nonneg`, `Optimization.cumulInfoObj_eq_ones_iff_of_pos`,
  `Optimization.closedFormMaxTaskingVal`, `Optimization.greedyTarget`,
  `Optimization.greedyTarget_spec`, `Optimization.greedyOneHotSchedule`,
  `Optimization.isOneHotVec_greedyOneHotSchedule`,
  `Optimization.isFeasibleTasking_greedyOneHotSchedule`,
  `Optimization.cumulInfoObj_greedyOneHotSchedule`,
  `Optimization.cumulInfoObj_le_closedFormMaxTaskingVal`,
  `Optimization.isMaxOn_feasibleTaskingSet_greedyOneHotSchedule`,
  `Optimization.isMaxOn_lpFeasibleTaskingSet_greedyOneHotSchedule`,
  `Optimization.sSup_cumulInfoObj_feasibleTaskingSet`,
  `Optimization.sSup_cumulInfoObj_lpFeasibleTaskingSet`,
  `Optimization.sSup_cumulInfoObj_lpFeasibleTaskingSet_eq_feasibleTaskingSet`,
  `Optimization.isOneHotVec_of_isMaxOn_feasibleTaskingSet`,
  `Optimization.exists_isMaxOn_minTargetInfoObj_feasibleTaskingSet`, and
  `Optimization.exists_maxMin_lp_strict_gap`.

## Source correspondence

Corresponds to `AAStemplatev2_0_6.tex` (`arXiv:2503.16617v1`):
- **Section 3.1, Maximizing Cumulative Information (`\label{eq:1}`, lines 99–107)**:
  `propagatedInfoMatrix`, `IsFeasibleTasking`, `feasibleTaskingSet`, and `cumulInfoObj`.
- **Section 3.1, Maximizing Minimum Target Information (`\label{eq:2}`, lines 109–117)**:
  `targetInfoGain`, `minTargetInfoObj`, `exists_isMaxOn_minTargetInfoObj_feasibleTaskingSet`, and
  `exists_maxMin_lp_strict_gap`.
- **Section 3.3, Greedy Solution Approach (`\label{eq:4}`, lines 140–153)**:
  trace nonnegativity `A[i,j,k] = tr(I_{ij}(t_L, t_k)) ≥ 0` from `R.PosDef`
  (`trace_propagatedInfoMatrix_nonneg`), unconstrained all-ones binary optimum
  (`cumulInfoObj_le_ones_of_nonneg`, `cumulInfoObj_eq_ones_iff_of_pos`), greedy one-hot schedule and
  closed-form LP/ILP optimal value (`closedFormMaxTaskingVal`, `greedyOneHotSchedule`,
  `isMaxOn_feasibleTaskingSet_greedyOneHotSchedule`,
  `isMaxOn_lpFeasibleTaskingSet_greedyOneHotSchedule`), and one-hot structure of binary maximizers
  (`isOneHotVec_of_isMaxOn_feasibleTaskingSet`).

## Formalization Notes

Two minor formalization notes on Section 3.3 (`AAStemplatev2_0_6.tex`, lines 141–142,
`arXiv:2503.16617v1`):
1. Line 141 writes that "the matrix $I_{ij}(t_L, t_k)$ has non-negative coefficients,
   $\boldsymbol{A}[i,j,k] \triangleq \mathrm{tr}(I_{ij}(t_L, t_k)) \geq 0$." While the propagated
   Fisher information matrix
   $I_{ij}(t_L, t_k) = \Phi_j^\top H_{ijk}^\top R_{ij}^{-1} H_{ijk} \Phi_j$ is symmetric positive
   semidefinite with nonnegative diagonal entries and nonnegative trace
   $\boldsymbol{A}[i,j,k] \geq 0$ (`posSemidef_propagatedInfoMatrix`,
   `diag_propagatedInfoMatrix_nonneg`, `trace_propagatedInfoMatrix_nonneg`), its off-diagonal matrix
   entries need not be nonnegative (`exists_propagatedInfoMatrix_neg_offDiag`). Only the trace
   coefficients $\boldsymbol{A}[i,j,k] \geq 0$ enter the optimization programs.
2. Line 142 notes that the constraint $\sum_{j=1}^N u_{ijk} \leq 1$ forces the optimal slice
   $\boldsymbol{u}^*[i, :, k]$ to be a one-hot vector for all $i, k$. When $N \geq 1$, a one-hot
   maximizer always exists (`greedyOneHotSchedule`), and *every* binary maximizer has a one-hot
   slice at $(i_0, k_0)$ whenever $\max_j \boldsymbol{A}[i_0, j, k_0] > 0$
   (`isOneHotVec_of_isMaxOn_feasibleTaskingSet`); if $\boldsymbol{A}[i_0, j, k_0] = 0$ for all $j$,
   the zero slice also attains the maximum.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2503_16617

open Optimization

/-! ### Propagated Fisher information matrix -/

section PropagatedInfoMatrix

variable {d m : Type*} [Fintype d] [Fintype m] [DecidableEq m]

/-- The propagated Fisher information matrix `Φᵀ * Hᵀ * R⁻¹ * H * Φ` associated with state
transition matrix `Φ : Matrix d d ℝ`, observation Jacobian `H : Matrix m d ℝ`, and measurement
noise covariance `R : Matrix m m ℝ`. -/
noncomputable def propagatedInfoMatrix
    (Φ : Matrix d d ℝ) (H : Matrix m d ℝ) (R : Matrix m m ℝ) : Matrix d d ℝ :=
  Φᵀ * Hᵀ * R⁻¹ * H * Φ

lemma propagatedInfoMatrix_def
    (Φ : Matrix d d ℝ) (H : Matrix m d ℝ) (R : Matrix m m ℝ) :
    propagatedInfoMatrix Φ H R = Φᵀ * Hᵀ * R⁻¹ * H * Φ := rfl

@[simp, grind =]
lemma propagatedInfoMatrix_eq
    (Φ : Matrix d d ℝ) (H : Matrix m d ℝ) (R : Matrix m m ℝ) :
    propagatedInfoMatrix Φ H R = Φᵀ * Hᵀ * R⁻¹ * H * Φ := rfl

/-- Congruence factorization `propagatedInfoMatrix Φ H R = (H * Φ)ᵀ * R⁻¹ * (H * Φ)`. -/
theorem propagatedInfoMatrix_eq_transpose_mul
    (Φ : Matrix d d ℝ) (H : Matrix m d ℝ) (R : Matrix m m ℝ) :
    propagatedInfoMatrix Φ H R = (H * Φ)ᵀ * R⁻¹ * (H * Φ) := by
  simp only [propagatedInfoMatrix_eq, Matrix.transpose_mul, Matrix.mul_assoc]

section MatrixProps

variable {Φ : Matrix d d ℝ} {H : Matrix m d ℝ} {R : Matrix m m ℝ}

/-- Whenever `R` is symmetric, `propagatedInfoMatrix Φ H R` is symmetric. -/
theorem isSymm_propagatedInfoMatrix (hR : R.IsSymm) :
    (propagatedInfoMatrix Φ H R).IsSymm := by
  rw [Matrix.IsSymm, propagatedInfoMatrix_eq_transpose_mul]
  simp only [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hR.eq,
    Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Whenever `R` is positive definite, `propagatedInfoMatrix Φ H R` is positive semidefinite. -/
theorem posSemidef_propagatedInfoMatrix (hR : R.PosDef) :
    (propagatedInfoMatrix Φ H R).PosSemidef := by
  rw [propagatedInfoMatrix_eq_transpose_mul, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hR.inv.posSemidef.conjTranspose_mul_mul_same (H * Φ)

/-- Every diagonal entry of `propagatedInfoMatrix Φ H R` is nonnegative when `R` is positive
definite. -/
theorem diag_propagatedInfoMatrix_nonneg (hR : R.PosDef) (a : d) :
    0 ≤ propagatedInfoMatrix Φ H R a a :=
  (posSemidef_propagatedInfoMatrix hR).diag_nonneg

/-- The trace of `propagatedInfoMatrix Φ H R` is nonnegative when `R` is positive definite. -/
theorem trace_propagatedInfoMatrix_nonneg (hR : R.PosDef) :
    0 ≤ (propagatedInfoMatrix Φ H R).trace :=
  (posSemidef_propagatedInfoMatrix hR).trace_nonneg

/-- When `R` is positive definite, `(propagatedInfoMatrix Φ H R).trace = 0` if and only if
`H * Φ = 0`. -/
theorem trace_propagatedInfoMatrix_eq_zero_iff (hR : R.PosDef) :
    (propagatedInfoMatrix Φ H R).trace = 0 ↔ H * Φ = 0 := by
  classical
  constructor
  · intro htr
    have hdiag_nonneg : ∀ a : d, 0 ≤ propagatedInfoMatrix Φ H R a a :=
      diag_propagatedInfoMatrix_nonneg hR
    have hsum : ∑ a : d, propagatedInfoMatrix Φ H R a a = 0 := htr
    have hdiag_zero : ∀ a : d, propagatedInfoMatrix Φ H R a a = 0 := fun a ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦ hdiag_nonneg b)).mp hsum a (Finset.mem_univ a)
    ext i a
    let e : d → ℝ := Pi.single a 1
    have hquad :
        star ((H * Φ) *ᵥ e) ⬝ᵥ (R⁻¹ *ᵥ ((H * Φ) *ᵥ e)) =
          propagatedInfoMatrix Φ H R a a := by
      calc
        star ((H * Φ) *ᵥ e) ⬝ᵥ (R⁻¹ *ᵥ ((H * Φ) *ᵥ e))
          = ((H * Φ) *ᵥ e) ⬝ᵥ (R⁻¹ *ᵥ ((H * Φ) *ᵥ e)) := by rw [star_trivial]
        _ = e ⬝ᵥ ((H * Φ)ᵀ *ᵥ (R⁻¹ *ᵥ ((H * Φ) *ᵥ e))) := by
          symm
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        _ = e ⬝ᵥ ((propagatedInfoMatrix Φ H R) *ᵥ e) := by
          rw [propagatedInfoMatrix_eq_transpose_mul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = propagatedInfoMatrix Φ H R a a := by
          dsimp only [e]
          rw [single_one_dotProduct, Matrix.mulVec_single_one, Matrix.col_apply]
    rw [hdiag_zero a] at hquad
    have hvec_zero : (H * Φ) *ᵥ Pi.single a (1 : ℝ) = 0 := by
      by_contra hne
      exact (hR.inv.dotProduct_mulVec_pos hne).ne' hquad
    have hcol := congr_fun hvec_zero i
    simpa [Matrix.mulVec_single_one] using hcol
  · intro hHΦ
    rw [propagatedInfoMatrix_eq_transpose_mul, hHΦ]
    simp

/-- When `R` is positive definite and `H * Φ ≠ 0`, the trace of `propagatedInfoMatrix Φ H R` is
strictly positive. -/
theorem trace_propagatedInfoMatrix_pos (hR : R.PosDef) (hHΦ : H * Φ ≠ 0) :
    0 < (propagatedInfoMatrix Φ H R).trace :=
  (trace_propagatedInfoMatrix_nonneg hR).lt_of_ne'
    ((trace_propagatedInfoMatrix_eq_zero_iff hR).not.mpr hHΦ)

/-- When `R` is positive definite, `Φ` has invertible determinant, and `H ≠ 0`, the trace of
`propagatedInfoMatrix Φ H R` is strictly positive. -/
theorem trace_propagatedInfoMatrix_pos_of_isUnit [DecidableEq d]
    (hR : R.PosDef) (hΦ : IsUnit Φ.det) (hH : H ≠ 0) :
    0 < (propagatedInfoMatrix Φ H R).trace := by
  refine trace_propagatedInfoMatrix_pos hR ?_
  intro hHΦ
  apply hH
  calc
    H = H * (Φ * Φ⁻¹) := by rw [Matrix.mul_nonsing_inv Φ hΦ, Matrix.mul_one]
    _ = (H * Φ) * Φ⁻¹ := (Matrix.mul_assoc H Φ Φ⁻¹).symm
    _ = 0 := by rw [hHΦ, Matrix.zero_mul]

end MatrixProps

/-- Concrete `2 × 2` witness with positive definite `R`, nonsingular `Φ`, and strictly positive
information trace for which an off-diagonal entry of `propagatedInfoMatrix Φ H R` is strictly
negative. -/
theorem exists_propagatedInfoMatrix_neg_offDiag :
    ∃ (Φ H R : Matrix (Fin 2) (Fin 2) ℝ),
      R.PosDef ∧ IsUnit Φ.det ∧
      0 < (propagatedInfoMatrix Φ H R).trace ∧
      propagatedInfoMatrix Φ H R 0 1 < 0 := by
  refine ⟨1, Matrix.of ![![1, -1], ![0, 0]], 1, Matrix.PosDef.one, ?_, ?_, ?_⟩
  · simp
  · simp [propagatedInfoMatrix_eq, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]
  · simp [propagatedInfoMatrix_eq, Fin.sum_univ_two, Matrix.mul_apply]

end PropagatedInfoMatrix

/-! ### Binary, LP-relaxed, and one-hot tasking schedules -/

section TaskingSchedules

/-- A 3D real tensor `u : Fin M → Fin N → Fin L → ℝ` is binary if every entry belongs to
`{0, 1}`. -/
def IsBinaryTensor {M N L : ℕ} (u : Fin M → Fin N → Fin L → ℝ) : Prop :=
  ∀ i j k, IsBinary (u i j k)

lemma isBinaryTensor_def {M N L : ℕ} (u : Fin M → Fin N → Fin L → ℝ) :
    IsBinaryTensor u = (∀ i j k, IsBinary (u i j k)) := rfl

@[simp, grind =]
lemma isBinaryTensor_iff {M N L : ℕ} {u : Fin M → Fin N → Fin L → ℝ} :
    IsBinaryTensor u ↔ ∀ i j k, IsBinary (u i j k) := Iff.rfl

/-- The all-zeros 3D tensor is binary. -/
theorem isBinaryTensor_zero {M N L : ℕ} :
    IsBinaryTensor (0 : Fin M → Fin N → Fin L → ℝ) :=
  fun _ _ _ ↦ isBinary_zero

/-- The all-ones 3D tensor is binary. -/
theorem isBinaryTensor_one {M N L : ℕ} :
    IsBinaryTensor (1 : Fin M → Fin N → Fin L → ℝ) :=
  fun _ _ _ ↦ isBinary_one

/-- A 3D schedule `u` is binary-feasible if every entry is binary and each observer `i` views at
most one target at each timestep `k` (`∑ j, u i j k ≤ 1`). -/
def IsFeasibleTasking {M N L : ℕ} (u : Fin M → Fin N → Fin L → ℝ) : Prop :=
  IsBinaryTensor u ∧ ∀ i k, ∑ j, u i j k ≤ 1

lemma isFeasibleTasking_def {M N L : ℕ} (u : Fin M → Fin N → Fin L → ℝ) :
    IsFeasibleTasking u = (IsBinaryTensor u ∧ ∀ i k, ∑ j, u i j k ≤ 1) := rfl

@[simp, grind =]
lemma isFeasibleTasking_iff {M N L : ℕ} {u : Fin M → Fin N → Fin L → ℝ} :
    IsFeasibleTasking u ↔ IsBinaryTensor u ∧ ∀ i k, ∑ j, u i j k ≤ 1 := Iff.rfl

/-- The idle zero schedule is a feasible binary tasking schedule. -/
theorem isFeasibleTasking_zero {M N L : ℕ} :
    IsFeasibleTasking (0 : Fin M → Fin N → Fin L → ℝ) :=
  ⟨isBinaryTensor_zero, fun _ _ ↦ by simp⟩

/-- The set of binary-feasible observer-target tasking schedules of shape `M × N × L`. -/
def feasibleTaskingSet (M N L : ℕ) : Set (Fin M → Fin N → Fin L → ℝ) :=
  {u | IsFeasibleTasking u}

lemma feasibleTaskingSet_def (M N L : ℕ) :
    feasibleTaskingSet M N L = {u | IsFeasibleTasking u} := rfl

@[simp, grind =]
lemma mem_feasibleTaskingSet_iff {M N L : ℕ} {u : Fin M → Fin N → Fin L → ℝ} :
    u ∈ feasibleTaskingSet M N L ↔ IsFeasibleTasking u := Iff.rfl

/-- The binary-feasible tasking set is nonempty for every `(M, N, L)`. -/
theorem nonempty_feasibleTaskingSet (M N L : ℕ) :
    (feasibleTaskingSet M N L).Nonempty :=
  ⟨0, isFeasibleTasking_zero⟩

/-- The binary-feasible tasking set is finite for every `(M, N, L)`. -/
theorem finite_feasibleTaskingSet (M N L : ℕ) :
    (feasibleTaskingSet M N L).Finite := by
  have hB : ({0, 1} : Set ℝ).Finite := by simp
  have h1 : (Set.univ.pi fun (_ : Fin L) ↦ ({0, 1} : Set ℝ)).Finite :=
    Set.Finite.pi fun _ ↦ hB
  have h2 : (Set.univ.pi fun (_ : Fin N) ↦
      Set.univ.pi fun (_ : Fin L) ↦ ({0, 1} : Set ℝ)).Finite :=
    Set.Finite.pi fun _ ↦ h1
  have h3 : (Set.univ.pi fun (_ : Fin M) ↦ Set.univ.pi fun (_ : Fin N) ↦
      Set.univ.pi fun (_ : Fin L) ↦ ({0, 1} : Set ℝ)).Finite :=
    Set.Finite.pi fun _ ↦ h2
  refine h3.subset fun u hu ↦ ?_
  intro i _ j _ k _
  simpa using hu.1 i j k

/-- A 3D schedule `u` is feasible for the linear-programming relaxation if all entries lie in
`[0, 1]` and `∑ j, u i j k ≤ 1` for all `i, k`. -/
def IsLPFeasibleTasking {M N L : ℕ} (u : Fin M → Fin N → Fin L → ℝ) : Prop :=
  (∀ i j k, 0 ≤ u i j k ∧ u i j k ≤ 1) ∧ ∀ i k, ∑ j, u i j k ≤ 1

lemma isLPFeasibleTasking_def {M N L : ℕ} (u : Fin M → Fin N → Fin L → ℝ) :
    IsLPFeasibleTasking u =
      ((∀ i j k, 0 ≤ u i j k ∧ u i j k ≤ 1) ∧ ∀ i k, ∑ j, u i j k ≤ 1) := rfl

@[simp, grind =]
lemma isLPFeasibleTasking_iff {M N L : ℕ} {u : Fin M → Fin N → Fin L → ℝ} :
    IsLPFeasibleTasking u ↔
      (∀ i j k, 0 ≤ u i j k ∧ u i j k ≤ 1) ∧ ∀ i k, ∑ j, u i j k ≤ 1 := Iff.rfl

/-- Every binary-feasible tasking schedule is LP-feasible. -/
theorem IsFeasibleTasking.isLPFeasibleTasking {M N L : ℕ} {u : Fin M → Fin N → Fin L → ℝ}
    (hu : IsFeasibleTasking u) : IsLPFeasibleTasking u :=
  ⟨fun i j k ↦ ⟨(hu.1 i j k).nonneg, (hu.1 i j k).le_one⟩, hu.2⟩

/-- The LP-relaxation feasible region of observer-target tasking schedules of shape `M × N × L`. -/
def lpFeasibleTaskingSet (M N L : ℕ) : Set (Fin M → Fin N → Fin L → ℝ) :=
  {u | IsLPFeasibleTasking u}

lemma lpFeasibleTaskingSet_def (M N L : ℕ) :
    lpFeasibleTaskingSet M N L = {u | IsLPFeasibleTasking u} := rfl

@[simp, grind =]
lemma mem_lpFeasibleTaskingSet_iff {M N L : ℕ} {u : Fin M → Fin N → Fin L → ℝ} :
    u ∈ lpFeasibleTaskingSet M N L ↔ IsLPFeasibleTasking u := Iff.rfl

/-- The binary-feasible tasking set is contained in the LP-relaxation feasible set. -/
theorem feasibleTaskingSet_subset_lpFeasibleTaskingSet (M N L : ℕ) :
    feasibleTaskingSet M N L ⊆ lpFeasibleTaskingSet M N L :=
  fun _ hu ↦ hu.isLPFeasibleTasking

/-- A vector `v : Fin N → ℝ` is one-hot if every coordinate is binary and `∑ j, v j = 1`. -/
def IsOneHotVec {N : ℕ} (v : Fin N → ℝ) : Prop :=
  (∀ j, IsBinary (v j)) ∧ ∑ j, v j = 1

lemma isOneHotVec_def {N : ℕ} (v : Fin N → ℝ) :
    IsOneHotVec v = ((∀ j, IsBinary (v j)) ∧ ∑ j, v j = 1) := rfl

@[simp, grind =]
lemma isOneHotVec_iff {N : ℕ} {v : Fin N → ℝ} :
    IsOneHotVec v ↔ (∀ j, IsBinary (v j)) ∧ ∑ j, v j = 1 := Iff.rfl

/-- A vector `v : Fin N → ℝ` is one-hot if and only if it equals `Pi.single j₀ 1` for some index
`j₀ : Fin N`. -/
theorem isOneHotVec_iff_exists_single {N : ℕ} {v : Fin N → ℝ} :
    IsOneHotVec v ↔ ∃ j₀ : Fin N, v = Pi.single j₀ 1 := by
  constructor
  · rintro ⟨hbin, hsum⟩
    have hex : ∃ j₀ : Fin N, v j₀ ≠ 0 := by
      by_contra! hall
      have hzero : ∑ j : Fin N, v j = 0 := by simp [hall]
      linarith
    obtain ⟨j₀, hj₀ne⟩ := hex
    have hj₀ : v j₀ = 1 := (hbin j₀).eq_one_of_ne_zero hj₀ne
    have herase : ∑ j ∈ Finset.univ.erase j₀, v j = 0 := by
      have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin N)) v (Finset.mem_univ j₀)
      linarith
    have hother : ∀ j : Fin N, j ≠ j₀ → v j = 0 := fun j hj ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ ↦ (hbin j').nonneg)).mp herase j
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    refine ⟨j₀, funext fun j ↦ ?_⟩
    rcases eq_or_ne j j₀ with rfl | hj
    · simp [hj₀]
    · simp [Pi.single_eq_of_ne hj, hother j hj]
  · rintro ⟨j₀, rfl⟩
    refine ⟨fun j ↦ ?_, by simp⟩
    rcases eq_or_ne j j₀ with rfl | hj
    · simp
    · simp [Pi.single_eq_of_ne hj]

end TaskingSchedules

/-! ### Cumulative and minimum-target information objectives -/

section Objectives

/-- Cumulative information gain objective `∑ i, ∑ j, ∑ k, u i j k * A i j k` across all observers,
targets, and timesteps. -/
def cumulInfoObj {M N L : ℕ}
    (A : Fin M → Fin N → Fin L → ℝ) (u : Fin M → Fin N → Fin L → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, u i j k * A i j k

lemma cumulInfoObj_def {M N L : ℕ}
    (A u : Fin M → Fin N → Fin L → ℝ) :
    cumulInfoObj A u = ∑ i, ∑ j, ∑ k, u i j k * A i j k := rfl

@[simp, grind =]
lemma cumulInfoObj_apply {M N L : ℕ}
    (A u : Fin M → Fin N → Fin L → ℝ) :
    cumulInfoObj A u = ∑ i, ∑ j, ∑ k, u i j k * A i j k := rfl

/-- Total propagated information gain `∑ i, ∑ k, u i j k * A i j k` accumulated on target `j`. -/
def targetInfoGain {M N L : ℕ}
    (A : Fin M → Fin N → Fin L → ℝ) (u : Fin M → Fin N → Fin L → ℝ) (j : Fin N) : ℝ :=
  ∑ i, ∑ k, u i j k * A i j k

lemma targetInfoGain_def {M N L : ℕ}
    (A u : Fin M → Fin N → Fin L → ℝ) (j : Fin N) :
    targetInfoGain A u j = ∑ i, ∑ k, u i j k * A i j k := rfl

@[simp, grind =]
lemma targetInfoGain_apply {M N L : ℕ}
    (A u : Fin M → Fin N → Fin L → ℝ) (j : Fin N) :
    targetInfoGain A u j = ∑ i, ∑ k, u i j k * A i j k := rfl

/-- Summing per-target information gains over all targets recovers `cumulInfoObj A u`. -/
theorem sum_targetInfoGain_eq_cumulInfoObj {M N L : ℕ}
    (A u : Fin M → Fin N → Fin L → ℝ) :
    ∑ j, targetInfoGain A u j = cumulInfoObj A u := by
  simp only [targetInfoGain_apply, cumulInfoObj_apply]
  rw [Finset.sum_comm]

/-- Minimum per-target information gain `min_j ∑ i, ∑ k, u i j k * A i j k` over `N ≥ 1` targets. -/
def minTargetInfoObj {M N L : ℕ} [NeZero N]
    (A : Fin M → Fin N → Fin L → ℝ) (u : Fin M → Fin N → Fin L → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j ↦ targetInfoGain A u j)

lemma minTargetInfoObj_def {M N L : ℕ} [NeZero N]
    (A u : Fin M → Fin N → Fin L → ℝ) :
    minTargetInfoObj A u =
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ targetInfoGain A u j) := rfl

@[simp, grind =]
lemma minTargetInfoObj_apply {M N L : ℕ} [NeZero N]
    (A u : Fin M → Fin N → Fin L → ℝ) :
    minTargetInfoObj A u =
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ targetInfoGain A u j) := rfl

/-- The minimum-target information objective bounds every individual target's information gain from
below. -/
theorem minTargetInfoObj_le_targetInfoGain {M N L : ℕ} [NeZero N]
    (A u : Fin M → Fin N → Fin L → ℝ) (j : Fin N) :
    minTargetInfoObj A u ≤ targetInfoGain A u j :=
  Finset.inf'_le _ (Finset.mem_univ j)

/-- A scalar `c` bounds `minTargetInfoObj A u` from below if and only if `c` bounds every target's
information gain from below. -/
theorem le_minTargetInfoObj_iff {M N L : ℕ} [NeZero N]
    {A u : Fin M → Fin N → Fin L → ℝ} {c : ℝ} :
    c ≤ minTargetInfoObj A u ↔ ∀ j, c ≤ targetInfoGain A u j := by
  simp [minTargetInfoObj_apply]

/-- Multiplying the minimum-target information gain by the number of targets `N` is bounded above by
the cumulative information gain. -/
theorem minTargetInfoObj_mul_card_le_cumulInfoObj {M N L : ℕ} [NeZero N]
    (A u : Fin M → Fin N → Fin L → ℝ) :
    (N : ℝ) * minTargetInfoObj A u ≤ cumulInfoObj A u := by
  rw [← sum_targetInfoGain_eq_cumulInfoObj]
  calc
    (N : ℝ) * minTargetInfoObj A u = ∑ _ : Fin N, minTargetInfoObj A u := by simp
    _ ≤ ∑ j : Fin N, targetInfoGain A u j :=
      Finset.sum_le_sum fun j _ ↦ minTargetInfoObj_le_targetInfoGain A u j

end Objectives

/-! ### Lower-level optimality, one-hot structure, and LP integrality gap -/

section Optimality

/-- Without the per-timestep target-exclusivity constraint, the all-ones tensor `1` maximizes
`cumulInfoObj A` among all binary tensors whenever `A` has nonnegative entries. -/
theorem cumulInfoObj_le_ones_of_nonneg {M N L : ℕ} {A u : Fin M → Fin N → Fin L → ℝ}
    (hA : ∀ i j k, 0 ≤ A i j k) (hu : IsBinaryTensor u) :
    cumulInfoObj A u ≤ cumulInfoObj A 1 := by
  simp only [cumulInfoObj_apply, Pi.one_apply, one_mul]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
  calc
    u i j k * A i j k ≤ 1 * A i j k :=
      mul_le_mul_of_nonneg_right (hu i j k).le_one (hA i j k)
    _ = A i j k := one_mul _

/-- When every entry of `A` is strictly positive, a binary tensor `u` achieves the unconstrained
binary maximum `cumulInfoObj A 1` if and only if `u = 1`. -/
theorem cumulInfoObj_eq_ones_iff_of_pos {M N L : ℕ} {A u : Fin M → Fin N → Fin L → ℝ}
    (hA : ∀ i j k, 0 < A i j k) (hu : IsBinaryTensor u) :
    cumulInfoObj A u = cumulInfoObj A 1 ↔ u = 1 := by
  constructor
  · intro heq
    have hdiff : ∑ i, ∑ j, ∑ k, (1 - u i j k) * A i j k = 0 := by
      have hsub :
          (∑ i, ∑ j, ∑ k, (1 - u i j k) * A i j k) = cumulInfoObj A 1 - cumulInfoObj A u := by
        simp only [cumulInfoObj_apply, Pi.one_apply, one_mul, sub_mul, one_mul,
          Finset.sum_sub_distrib]
      linarith
    have hterm_nonneg : ∀ i j k, 0 ≤ (1 - u i j k) * A i j k := fun i j k ↦
      mul_nonneg (sub_nonneg.mpr (hu i j k).le_one) (hA i j k).le
    ext i j k
    have hi :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
        Finset.sum_nonneg fun j' _ ↦ Finset.sum_nonneg fun k' _ ↦ hterm_nonneg i' j' k').mp
        hdiff i (Finset.mem_univ i)
    have hj :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
        Finset.sum_nonneg fun k' _ ↦ hterm_nonneg i j' k').mp hi j (Finset.mem_univ j)
    have hk :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦ hterm_nonneg i j k').mp hj k (Finset.mem_univ k)
    have h1 : 1 - u i j k = 0 := (mul_eq_zero.mp hk).resolve_right (hA i j k).ne'
    simp only [Pi.one_apply]
    linarith
  · rintro rfl
    rfl

/-- Closed-form optimal value `∑ i, ∑ k, max_j A i j k` of the cumulative-information tasking
problem over `N ≥ 1` targets. -/
def closedFormMaxTaskingVal {M N L : ℕ} [NeZero N] (A : Fin M → Fin N → Fin L → ℝ) : ℝ :=
  ∑ i, ∑ k, Finset.univ.sup' Finset.univ_nonempty (fun j ↦ A i j k)

lemma closedFormMaxTaskingVal_def {M N L : ℕ} [NeZero N] (A : Fin M → Fin N → Fin L → ℝ) :
    closedFormMaxTaskingVal A =
      ∑ i, ∑ k, Finset.univ.sup' Finset.univ_nonempty (fun j ↦ A i j k) := rfl

@[simp, grind =]
lemma closedFormMaxTaskingVal_apply {M N L : ℕ} [NeZero N] (A : Fin M → Fin N → Fin L → ℝ) :
    closedFormMaxTaskingVal A =
      ∑ i, ∑ k, Finset.univ.sup' Finset.univ_nonempty (fun j ↦ A i j k) := rfl

/-- Chosen target `j*` maximizing `j ↦ A i j k` for observer `i` at timestep `k`. -/
noncomputable def greedyTarget {M N L : ℕ} [NeZero N]
    (A : Fin M → Fin N → Fin L → ℝ) (i : Fin M) (k : Fin L) : Fin N :=
  (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ A i j k)).choose

lemma greedyTarget_def {M N L : ℕ} [NeZero N]
    (A : Fin M → Fin N → Fin L → ℝ) (i : Fin M) (k : Fin L) :
    greedyTarget A i k =
      (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ A i j k)).choose := rfl

/-- The target `greedyTarget A i k` attains `max_j A i j k`. -/
theorem greedyTarget_spec {M N L : ℕ} [NeZero N]
    (A : Fin M → Fin N → Fin L → ℝ) (i : Fin M) (k : Fin L) :
    A i (greedyTarget A i k) k = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ A i j k) :=
  (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ A i j k)).choose_spec.2.symm

/-- Greedy one-hot tasking schedule assigning each observer `i` at timestep `k` to the maximizing
target `greedyTarget A i k` via `Pi.single (greedyTarget A i k) 1`. -/
noncomputable def greedyOneHotSchedule {M N L : ℕ} [NeZero N]
    (A : Fin M → Fin N → Fin L → ℝ) : Fin M → Fin N → Fin L → ℝ :=
  fun i j k ↦ (Pi.single (greedyTarget A i k) 1 : Fin N → ℝ) j

lemma greedyOneHotSchedule_def {M N L : ℕ} [NeZero N]
    (A : Fin M → Fin N → Fin L → ℝ) :
    greedyOneHotSchedule A =
      fun i j k ↦ (Pi.single (greedyTarget A i k) 1 : Fin N → ℝ) j := rfl

@[simp, grind =]
lemma greedyOneHotSchedule_apply {M N L : ℕ} [NeZero N]
    (A : Fin M → Fin N → Fin L → ℝ) (i : Fin M) (j : Fin N) (k : Fin L) :
    greedyOneHotSchedule A i j k = (Pi.single (greedyTarget A i k) 1 : Fin N → ℝ) j := rfl

/-- Every `(i, k)` target slice of `greedyOneHotSchedule A` is a one-hot vector. -/
theorem isOneHotVec_greedyOneHotSchedule {M N L : ℕ} [NeZero N]
    (A : Fin M → Fin N → Fin L → ℝ) (i : Fin M) (k : Fin L) :
    IsOneHotVec (fun j ↦ greedyOneHotSchedule A i j k) :=
  isOneHotVec_iff_exists_single.mpr ⟨greedyTarget A i k, rfl⟩

/-- The greedy one-hot tasking schedule is binary-feasible. -/
theorem isFeasibleTasking_greedyOneHotSchedule {M N L : ℕ} [NeZero N]
    (A : Fin M → Fin N → Fin L → ℝ) :
    IsFeasibleTasking (greedyOneHotSchedule A) := by
  refine ⟨fun i j k ↦ (isOneHotVec_greedyOneHotSchedule A i k).1 j, fun i k ↦ ?_⟩
  rw [(isOneHotVec_greedyOneHotSchedule A i k).2]

/-- Evaluating `cumulInfoObj A` on `greedyOneHotSchedule A` yields `closedFormMaxTaskingVal A`. -/
theorem cumulInfoObj_greedyOneHotSchedule {M N L : ℕ} [NeZero N]
    (A : Fin M → Fin N → Fin L → ℝ) :
    cumulInfoObj A (greedyOneHotSchedule A) = closedFormMaxTaskingVal A := by
  simp only [cumulInfoObj_apply, greedyOneHotSchedule_apply, closedFormMaxTaskingVal_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Pi.single_apply, greedyTarget_spec]

private lemma slice_dot_le_sup {M N L : ℕ} [NeZero N]
    {A u : Fin M → Fin N → Fin L → ℝ}
    (hA : ∀ i j k, 0 ≤ A i j k) (hu : IsLPFeasibleTasking u) (i : Fin M) (k : Fin L) :
    ∑ j, u i j k * A i j k ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ A i j k) := by
  set M_ik := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ A i j k)
  have hM_nonneg : 0 ≤ M_ik :=
    le_trans (hA i 0 k) (Finset.le_sup' (fun j ↦ A i j k) (Finset.mem_univ 0))
  calc
    ∑ j, u i j k * A i j k ≤ ∑ j, u i j k * M_ik :=
      Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j' ↦ A i j' k) (Finset.mem_univ j))
          (hu.1 i j k).1
    _ = (∑ j, u i j k) * M_ik := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * M_ik := mul_le_mul_of_nonneg_right (hu.2 i k) hM_nonneg
    _ = M_ik := one_mul _

/-- For nonnegative information coefficients `A`, every LP-feasible tasking schedule `u` satisfies
`cumulInfoObj A u ≤ closedFormMaxTaskingVal A`. -/
theorem cumulInfoObj_le_closedFormMaxTaskingVal {M N L : ℕ} [NeZero N]
    {A u : Fin M → Fin N → Fin L → ℝ}
    (hA : ∀ i j k, 0 ≤ A i j k) (hu : IsLPFeasibleTasking u) :
    cumulInfoObj A u ≤ closedFormMaxTaskingVal A := by
  simp only [cumulInfoObj_apply, closedFormMaxTaskingVal_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun k _ ↦ slice_dot_le_sup hA hu i k

/-- For nonnegative `A`, `greedyOneHotSchedule A` maximizes `cumulInfoObj A` over the binary
feasible set `feasibleTaskingSet M N L`. -/
theorem isMaxOn_feasibleTaskingSet_greedyOneHotSchedule {M N L : ℕ} [NeZero N]
    {A : Fin M → Fin N → Fin L → ℝ} (hA : ∀ i j k, 0 ≤ A i j k) :
    IsMaxOn (cumulInfoObj A) (feasibleTaskingSet M N L) (greedyOneHotSchedule A) := by
  intro u hu
  rw [cumulInfoObj_greedyOneHotSchedule]
  exact cumulInfoObj_le_closedFormMaxTaskingVal hA hu.isLPFeasibleTasking

/-- For nonnegative `A`, `greedyOneHotSchedule A` also maximizes `cumulInfoObj A` over the LP
relaxation `lpFeasibleTaskingSet M N L`. -/
theorem isMaxOn_lpFeasibleTaskingSet_greedyOneHotSchedule {M N L : ℕ} [NeZero N]
    {A : Fin M → Fin N → Fin L → ℝ} (hA : ∀ i j k, 0 ≤ A i j k) :
    IsMaxOn (cumulInfoObj A) (lpFeasibleTaskingSet M N L) (greedyOneHotSchedule A) := by
  intro u hu
  rw [cumulInfoObj_greedyOneHotSchedule]
  exact cumulInfoObj_le_closedFormMaxTaskingVal hA hu

/-- For nonnegative `A`, the supremum of `cumulInfoObj A` over the binary feasible set equals
`closedFormMaxTaskingVal A`. -/
theorem sSup_cumulInfoObj_feasibleTaskingSet {M N L : ℕ} [NeZero N]
    {A : Fin M → Fin N → Fin L → ℝ} (hA : ∀ i j k, 0 ≤ A i j k) :
    sSup (cumulInfoObj A '' feasibleTaskingSet M N L) = closedFormMaxTaskingVal A := by
  refine IsGreatest.csSup_eq ⟨⟨greedyOneHotSchedule A, isFeasibleTasking_greedyOneHotSchedule A,
    cumulInfoObj_greedyOneHotSchedule A⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact cumulInfoObj_le_closedFormMaxTaskingVal hA hu.isLPFeasibleTasking

/-- For nonnegative `A`, the supremum of `cumulInfoObj A` over the LP relaxation equals
`closedFormMaxTaskingVal A`. -/
theorem sSup_cumulInfoObj_lpFeasibleTaskingSet {M N L : ℕ} [NeZero N]
    {A : Fin M → Fin N → Fin L → ℝ} (hA : ∀ i j k, 0 ≤ A i j k) :
    sSup (cumulInfoObj A '' lpFeasibleTaskingSet M N L) = closedFormMaxTaskingVal A := by
  refine IsGreatest.csSup_eq ⟨⟨greedyOneHotSchedule A,
    (isFeasibleTasking_greedyOneHotSchedule A).isLPFeasibleTasking,
    cumulInfoObj_greedyOneHotSchedule A⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact cumulInfoObj_le_closedFormMaxTaskingVal hA hu

/-- The cumulative-information tasking problem has zero integrality gap between its LP relaxation
and its binary ILP whenever `A` has nonnegative entries. -/
theorem sSup_cumulInfoObj_lpFeasibleTaskingSet_eq_feasibleTaskingSet {M N L : ℕ} [NeZero N]
    {A : Fin M → Fin N → Fin L → ℝ} (hA : ∀ i j k, 0 ≤ A i j k) :
    sSup (cumulInfoObj A '' lpFeasibleTaskingSet M N L) =
      sSup (cumulInfoObj A '' feasibleTaskingSet M N L) := by
  rw [sSup_cumulInfoObj_lpFeasibleTaskingSet hA, sSup_cumulInfoObj_feasibleTaskingSet hA]

/-- Every binary-feasible maximizer `u` of `cumulInfoObj A` (with `A ≥ 0`) induces a one-hot target
slice `j ↦ u i₀ j k₀` supported on `argmax_j A i₀ j k₀` at every pair `(i₀, k₀)` where at least
one target has strictly positive information gain. -/
theorem isOneHotVec_of_isMaxOn_feasibleTaskingSet {M N L : ℕ} [NeZero N]
    {A u : Fin M → Fin N → Fin L → ℝ} {i₀ : Fin M} {k₀ : Fin L}
    (hA : ∀ i j k, 0 ≤ A i j k)
    (hu : u ∈ feasibleTaskingSet M N L)
    (hmax : IsMaxOn (cumulInfoObj A) (feasibleTaskingSet M N L) u)
    (hpos : ∃ j, 0 < A i₀ j k₀) :
    IsOneHotVec (fun j ↦ u i₀ j k₀) ∧
      ∀ j, u i₀ j k₀ = 1 →
        A i₀ j k₀ = Finset.univ.sup' Finset.univ_nonempty (fun j' ↦ A i₀ j' k₀) := by
  have hval_ge : closedFormMaxTaskingVal A ≤ cumulInfoObj A u := by
    rw [← cumulInfoObj_greedyOneHotSchedule A]
    exact hmax (isFeasibleTasking_greedyOneHotSchedule A)
  have hval_eq : cumulInfoObj A u = closedFormMaxTaskingVal A :=
    le_antisymm (cumulInfoObj_le_closedFormMaxTaskingVal hA hu.isLPFeasibleTasking) hval_ge
  have hsum_diff :
      ∑ i, ∑ k,
        (Finset.univ.sup' Finset.univ_nonempty (fun j' ↦ A i j' k) - ∑ j, u i j k * A i j k) =
        0 := by
    have hrew : cumulInfoObj A u = ∑ i, ∑ k, ∑ j, u i j k * A i j k := by
      simp only [cumulInfoObj_apply]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    simp only [Finset.sum_sub_distrib, ← closedFormMaxTaskingVal_apply, ← hrew, hval_eq, sub_self]
  have hslice_eq :
      ∑ j, u i₀ j k₀ * A i₀ j k₀ =
        Finset.univ.sup' Finset.univ_nonempty (fun j' ↦ A i₀ j' k₀) := by
    have hnonneg : ∀ i k,
        0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun j' ↦ A i j' k) -
          ∑ j, u i j k * A i j k := fun i k ↦
      sub_nonneg.mpr (slice_dot_le_sup hA hu.isLPFeasibleTasking i k)
    have hi :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        Finset.sum_nonneg fun k _ ↦ hnonneg i k).mp hsum_diff i₀ (Finset.mem_univ i₀)
    have hk :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnonneg i₀ k).mp hi k₀ (Finset.mem_univ k₀)
    linarith
  obtain ⟨j₁, hj₁⟩ := hpos
  have hsup_pos : 0 < Finset.univ.sup' Finset.univ_nonempty (fun j' ↦ A i₀ j' k₀) :=
    lt_of_lt_of_le hj₁ (Finset.le_sup' (fun j' ↦ A i₀ j' k₀) (Finset.mem_univ j₁))
  have hex_ne : ∃ jStar, u i₀ jStar k₀ ≠ 0 := by
    by_contra! hall
    have hzero : ∑ j, u i₀ j k₀ * A i₀ j k₀ = 0 := by simp [hall]
    linarith
  obtain ⟨jStar, hjStar_ne⟩ := hex_ne
  have hjStar_one : u i₀ jStar k₀ = 1 := (hu.1 i₀ jStar k₀).eq_one_of_ne_zero hjStar_ne
  have hsum_one : ∑ j, u i₀ j k₀ = 1 := by
    refine le_antisymm (hu.2 i₀ k₀) ?_
    calc
      (1 : ℝ) = u i₀ jStar k₀ := hjStar_one.symm
      _ ≤ ∑ j, u i₀ j k₀ :=
        Finset.single_le_sum (fun j _ ↦ (hu.1 i₀ j k₀).nonneg) (Finset.mem_univ jStar)
  have honeHot : IsOneHotVec (fun j ↦ u i₀ j k₀) := ⟨fun j ↦ hu.1 i₀ j k₀, hsum_one⟩
  refine ⟨honeHot, fun j hj ↦ ?_⟩
  obtain ⟨j₀, hj₀⟩ := isOneHotVec_iff_exists_single.mp honeHot
  have hjj₀ : j = j₀ := by
    by_contra hne
    have h0 : u i₀ j k₀ = 0 := by
      have := congr_fun hj₀ j
      simpa [Pi.single_eq_of_ne hne] using this
    linarith
  subst hjj₀
  have hsum_single : ∑ j', u i₀ j' k₀ * A i₀ j' k₀ = A i₀ j k₀ := by
    have hfun : ∀ j', u i₀ j' k₀ = (Pi.single j 1 : Fin N → ℝ) j' := congr_fun hj₀
    simp [hfun, Pi.single_apply]
  linarith

/-- The minimum-target information objective `minTargetInfoObj A` attains its maximum on the finite
nonempty binary feasible set `feasibleTaskingSet M N L`. -/
theorem exists_isMaxOn_minTargetInfoObj_feasibleTaskingSet {M N L : ℕ} [NeZero N]
    (A : Fin M → Fin N → Fin L → ℝ) :
    ∃ u ∈ feasibleTaskingSet M N L, IsMaxOn (minTargetInfoObj A) (feasibleTaskingSet M N L) u := by
  let s := (finite_feasibleTaskingSet M N L).toFinset
  have hs_ne : s.Nonempty := by
    obtain ⟨u₀, hu₀⟩ := nonempty_feasibleTaskingSet M N L
    exact ⟨u₀, (finite_feasibleTaskingSet M N L).mem_toFinset.mpr hu₀⟩
  obtain ⟨u, hu_mem, hu_max⟩ := s.exists_max_image (minTargetInfoObj A) hs_ne
  refine ⟨u, (finite_feasibleTaskingSet M N L).mem_toFinset.mp hu_mem, fun v hv ↦ ?_⟩
  exact hu_max v ((finite_feasibleTaskingSet M N L).mem_toFinset.mpr hv)

/-- For `M = 1` observer, `N = 2` targets, and `L = 1` timestep with strictly positive unit
information coefficients, every binary-feasible schedule yields `minTargetInfoObj A u = 0`, whereas
a fractional LP-feasible schedule achieves `1 / 2`. -/
theorem exists_maxMin_lp_strict_gap :
    ∃ (A uLP : Fin 1 → Fin 2 → Fin 1 → ℝ),
      (∀ i j k, 0 < A i j k) ∧
      (∀ u ∈ feasibleTaskingSet 1 2 1, minTargetInfoObj A u = 0) ∧
      uLP ∈ lpFeasibleTaskingSet 1 2 1 ∧
      minTargetInfoObj A uLP = 1 / 2 := by
  refine ⟨fun _ _ _ ↦ 1, fun _ _ _ ↦ 1 / 2, fun _ _ _ ↦ by norm_num, ?_, ?_, ?_⟩
  · intro u hu
    have h0_bin : IsBinary (u 0 0 0) := hu.1 0 0 0
    have h1_bin : IsBinary (u 0 1 0) := hu.1 0 1 0
    have hsum : u 0 0 0 + u 0 1 0 ≤ 1 := by
      simpa [Fin.sum_univ_two] using hu.2 0 0
    have hge : 0 ≤ minTargetInfoObj (fun _ _ _ ↦ 1) u := by
      rw [le_minTargetInfoObj_iff]
      intro j
      fin_cases j
      · simpa [targetInfoGain_apply] using h0_bin.nonneg
      · simpa [targetInfoGain_apply] using h1_bin.nonneg
    have hle : minTargetInfoObj (fun _ _ _ ↦ 1) u ≤ 0 := by
      by_cases h0 : u 0 0 0 = 0
      · calc
          minTargetInfoObj (fun _ _ _ ↦ 1) u ≤ targetInfoGain (fun _ _ _ ↦ 1) u 0 :=
            minTargetInfoObj_le_targetInfoGain _ u 0
          _ = 0 := by simp [targetInfoGain_apply, h0]
      · have h0_one : u 0 0 0 = 1 := h0_bin.eq_one_of_ne_zero h0
        have h1_zero : u 0 1 0 = 0 := by linarith [h1_bin.nonneg]
        calc
          minTargetInfoObj (fun _ _ _ ↦ 1) u ≤ targetInfoGain (fun _ _ _ ↦ 1) u 1 :=
            minTargetInfoObj_le_targetInfoGain _ u 1
          _ = 0 := by simp [targetInfoGain_apply, h1_zero]
    exact le_antisymm hle hge
  · refine ⟨fun _ _ _ ↦ by norm_num, fun i k ↦ ?_⟩
    fin_cases i
    fin_cases k
    norm_num [Fin.sum_univ_two]
  · refine le_antisymm ?_ ?_
    · calc
        minTargetInfoObj (fun _ _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ (1 / 2 : ℝ)) ≤
            targetInfoGain (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1 / 2) 0 :=
          minTargetInfoObj_le_targetInfoGain _ _ 0
        _ = 1 / 2 := by norm_num [targetInfoGain_apply]
    · rw [le_minTargetInfoObj_iff]
      intro j
      fin_cases j <;> norm_num [targetInfoGain_apply]

end Optimality

end Papers.arxiv_2503_16617

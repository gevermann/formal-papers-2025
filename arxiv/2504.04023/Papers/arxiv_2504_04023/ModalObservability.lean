module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajasekhar Anguluri, Abdullah Al Maruf,
   "Mode Participation and Inter-Area-Observability Blocking Controllers for Power Networks",
   arXiv:2504.04023 (v1), https://arxiv.org/abs/2504.04023. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.Control.ModalAnalysis
public import Papers.arxiv_2504_04023.SmallSignalDAE

import Mathlib.Tactic.FinCases

/-!
# Modal Analysis, Participation Factors, and Tie-Line Observability

This module formalizes modal coordinate decoupling, state-mode participation factors, and tie-line
modal observability via the Popov–Belevitch–Hautus (PBH) rank criterion and Kalman unobservable
submodule from `arXiv:2504.04023v1` under standard Lean axioms:

1. **Modal coordinates, decoupling, and exponential solution**: modal coordinate transform
   `modalVariables` and state reconstruction `stateFromModal`, continuous-time modal decoupling
   `modalStateODE_decoupled`, exponential solutions `modalVariables_exp_solution` and
   `modalStateODE_exp_solution`, and real `SmallSignalPlant` trajectory specializations
   `plant_modalStateODE_decoupled`, `plant_modalVariables_exp_solution`, and
   `plant_modalStateODE_exp_solution`.
2. **Mode participation factors and conservation/redistribution laws**: participation factors
   `modeParticipation` and participation matrix `participationMatrixOf`, column-sum and row-sum
   conservation (`participation_col_sum_eq_one`, `participation_row_sum_eq_one`), eigenvector
   rescaling invariance (`participation_rescaling_invariant`, `participationMatrixOf_rescale`),
   zero-entry vanishing (`participation_eq_zero_of_rightEigenvector_zero`,
   `participation_eq_zero_of_leftEigenvector_zero`), and complement redistribution when states or
   modes are blocked (`participation_redistribution_of_blocked`,
   `participation_row_redistribution_of_blocked`).
3. **Tie-line modal observability and PBH criterion**: modal observability matrix
   `modeObservabilityMatrix`, modal output expansions (`output_modal_expansion`,
   `realOutput_modal_expansion`, `outputTrajectory_modal_expansion`,
   `outputTrajectory_unforced_modal_exp`), kernel equivalence
   `mode_unobservable_iff_output_mulVec_zero`, PBH rank drop `pbhRank_lt_of_mode_unobservable`,
   distinct-mode PBH rank characterization `mode_unobservable_iff_pbhRank_lt`, and Kalman
   unobservability (`mode_unobservable_mem_kalmanUnobservable`,
   `not_isObservable_of_mode_unobservable`).
4. **Concrete two-state oscillatory plant witness**: `exists_oscillatory_smallSignalPlant_witness`
   verifying conjugate modes $\pm i$, participation factors $1/2$, nonzero tie-line modal
   observability, and full PBH observability rank on a real $2 \times 2$ oscillatory plant.

## Main declarations

- `Papers.«arxiv-2504.04023».modalVariables`, `Papers.«arxiv-2504.04023».stateFromModal`,
  `Papers.«arxiv-2504.04023».modalStateODE_decoupled`,
  `Papers.«arxiv-2504.04023».modalVariables_exp_solution`,
  `Papers.«arxiv-2504.04023».modalStateODE_exp_solution`,
  `Papers.«arxiv-2504.04023».plant_modalStateODE_decoupled`,
  `Papers.«arxiv-2504.04023».plant_modalVariables_exp_solution`,
  `Papers.«arxiv-2504.04023».plant_modalStateODE_exp_solution`.
- `Papers.«arxiv-2504.04023».modeParticipation`,
  `Papers.«arxiv-2504.04023».participationMatrixOf`,
  `Papers.«arxiv-2504.04023».participation_col_sum_eq_one`,
  `Papers.«arxiv-2504.04023».participation_row_sum_eq_one`,
  `Papers.«arxiv-2504.04023».participation_rescaling_invariant`,
  `Papers.«arxiv-2504.04023».participationMatrixOf_rescale`,
  `Papers.«arxiv-2504.04023».participation_eq_zero_of_rightEigenvector_zero`,
  `Papers.«arxiv-2504.04023».participation_redistribution_of_blocked`,
  `Papers.«arxiv-2504.04023».participation_row_redistribution_of_blocked`.
- `Papers.«arxiv-2504.04023».modeObservabilityMatrix`,
  `Papers.«arxiv-2504.04023».output_modal_expansion`,
  `Papers.«arxiv-2504.04023».realOutput_modal_expansion`,
  `Papers.«arxiv-2504.04023».outputTrajectory_modal_expansion`,
  `Papers.«arxiv-2504.04023».outputTrajectory_unforced_modal_exp`,
  `Papers.«arxiv-2504.04023».mode_unobservable_iff_output_mulVec_zero`,
  `Papers.«arxiv-2504.04023».pbhRank_lt_of_mode_unobservable`,
  `Papers.«arxiv-2504.04023».mode_unobservable_iff_pbhRank_lt`,
  `Papers.«arxiv-2504.04023».mode_unobservable_mem_kalmanUnobservable`,
  `Papers.«arxiv-2504.04023».not_isObservable_of_mode_unobservable`.
- `Papers.«arxiv-2504.04023».exists_oscillatory_smallSignalPlant_witness`.

## Source correspondence

Formalizes Subsections II.A, II.B, and II.C (`\label{sec: prelims}`) of
`main.tex` (`arXiv:2504.04023v1`):
- Subsection II.A (Modal Analysis): `modalVariables`, `stateFromModal`,
  `stateFromModal_modalVariables`, `modalVariables_stateFromModal`, `modalStateODE_decoupled`,
  `modalVariables_exp_solution`, `modalStateODE_exp_solution`, `plant_modalStateODE_decoupled`,
  `plant_modalVariables_exp_solution`, and `plant_modalStateODE_exp_solution`.
- Subsection II.B (Participation Factors): `modeParticipation`, `participationMatrixOf`,
  `participation_col_sum_eq_one`, `participation_row_sum_eq_one`,
  `participation_rescaling_invariant`, `participationMatrixOf_rescale`,
  `participation_eq_zero_of_rightEigenvector_zero`, `participation_eq_zero_of_leftEigenvector_zero`,
  `participation_redistribution_of_blocked`, and `participation_row_redistribution_of_blocked`.
- Subsection II.C (Inter-Area Mode Observability in Tie-Line Power Flows):
  `modeObservabilityMatrix`, `modeObservabilityMatrix_closedLoop`, `output_modal_expansion`,
  `realOutput_modal_expansion`, `outputTrajectory_modal_expansion`,
  `outputTrajectory_unforced_modal_exp`, `mode_unobservable_iff_output_mulVec_zero`,
  `pbhRank_lt_of_mode_unobservable`, `mode_unobservable_iff_pbhRank_lt`,
  `mode_unobservable_mem_kalmanUnobservable`, `not_isObservable_of_mode_unobservable`, and
  `exists_oscillatory_smallSignalPlant_witness`.
-/

public section

namespace Papers.arxiv_2504_04023

open scoped Matrix

/-! ### 1. Modal coordinates, decoupling, and exponential solution -/

private lemma hasDerivAt_ofReal_plant_trajectory {n q p : Type*} [Fintype n] [Fintype q] [Fintype p]
    (plant : SmallSignalPlant n q p) {x : ℝ → n → ℝ}
    (hx : ∀ t i, HasDerivAt (fun s ↦ x s i) ((plant.stateMat *ᵥ x t) i) t) :
    ∀ s j, HasDerivAt (fun r ↦ (x r j : ℂ))
      ((plant.complexStateMat *ᵥ (fun m ↦ (x s m : ℂ))) j) s := by
  intro s j
  have hofReal : HasDerivAt (fun r ↦ (x r j : ℂ)) (((plant.stateMat *ᵥ x s) j : ℝ) : ℂ) s :=
    (hx s j).ofReal_comp
  have hmul : ((plant.stateMat *ᵥ x s) j : ℂ) =
      (plant.complexStateMat *ᵥ (fun m ↦ (x s m : ℂ))) j :=
    (congrFun (plant.complexStateMat_mulVec_ofReal (x s)) j).symm
  rwa [hmul] at hofReal

section ModalCoordinates
variable {n q p : Type*} [Fintype n] [DecidableEq n]

/-- Modal coordinate vector $z = W^{\mathsf{T}} x \in \mathbb{C}^n$ associated with a biorthogonal
modal decomposition $M = (V, W, \lambda)$. -/
def modalVariables {A : Matrix n n ℂ} (M : Matrix.ModalDecomposition A) (x : n → ℂ) : n → ℂ :=
  Matrix.modalCoord M.leftModal x

/-- Defining expression for `modalVariables` in terms of `Matrix.modalCoord`. -/
theorem modalVariables_def {A : Matrix n n ℂ} (M : Matrix.ModalDecomposition A) (x : n → ℂ) :
    modalVariables M x = Matrix.modalCoord M.leftModal x := by
  rfl

/-- Coordinatewise modal variable expansion $z_i = \sum_{k \in n} W_{ki} x_k$. -/
@[simp, grind =]
lemma modalVariables_apply {A : Matrix n n ℂ} (M : Matrix.ModalDecomposition A)
    (x : n → ℂ) (i : n) :
    modalVariables M x i = ∑ k : n, M.leftModal k i * x k := by
  exact Matrix.modalCoord_apply M.leftModal x i

/-- State reconstruction $x = V z \in \mathbb{C}^n$ from modal coordinates $z \in \mathbb{C}^n$
along a biorthogonal modal decomposition $M = (V, W, \lambda)$. -/
def stateFromModal {A : Matrix n n ℂ} (M : Matrix.ModalDecomposition A) (z : n → ℂ) : n → ℂ :=
  Matrix.stateOfModal M.rightModal z

/-- Defining expression for `stateFromModal` in terms of `Matrix.stateOfModal`. -/
theorem stateFromModal_def {A : Matrix n n ℂ} (M : Matrix.ModalDecomposition A) (z : n → ℂ) :
    stateFromModal M z = Matrix.stateOfModal M.rightModal z := by
  rfl

/-- Coordinatewise state reconstruction expansion $x_k = \sum_{i \in n} V_{ki} z_i$. -/
@[simp, grind =]
lemma stateFromModal_apply {A : Matrix n n ℂ} (M : Matrix.ModalDecomposition A)
    (z : n → ℂ) (k : n) :
    stateFromModal M z k = ∑ i : n, M.rightModal k i * z i := by
  exact Matrix.stateOfModal_apply M.rightModal z k

/-- State reconstruction inverts the modal coordinate transformation: $V (W^{\mathsf{T}} x) = x$.
-/
@[simp]
theorem stateFromModal_modalVariables {A : Matrix n n ℂ} (M : Matrix.ModalDecomposition A)
    (x : n → ℂ) :
    stateFromModal M (modalVariables M x) = x := by
  exact Matrix.stateOfModal_modalCoord M.leftModal_mul_rightModal x

/-- The modal coordinate transformation inverts state reconstruction: $W^{\mathsf{T}} (V z) = z$.
-/
@[simp]
theorem modalVariables_stateFromModal {A : Matrix n n ℂ} (M : Matrix.ModalDecomposition A)
    (z : n → ℂ) :
    modalVariables M (stateFromModal M z) = z := by
  exact Matrix.modalCoord_stateOfModal M.leftModal_mul_rightModal z

/-- Continuous-time modal ODE decoupling: if $\dot{x}(t) = A x(t)$ for all $t \in \mathbb{R}$,
then the modal variables $z(t) = W^{\mathsf{T}} x(t)$ satisfy the decoupled scalar differential
equations $\dot{z}_i(t) = \lambda_i z_i(t)$. -/
theorem modalStateODE_decoupled {A : Matrix n n ℂ} (M : Matrix.ModalDecomposition A)
    {x : ℝ → n → ℂ} (hx : ∀ t i, HasDerivAt (fun s ↦ x s i) ((A *ᵥ x t) i) t)
    (t : ℝ) (i : n) :
    HasDerivAt (fun s ↦ modalVariables M (x s) i)
      (M.modes i * modalVariables M (x t) i) t := by
  exact M.hasDerivAt_modalCoord hx t i

/-- Closed-form exponential evolution of each modal coordinate:
$z_i(t) = e^{\lambda_i t} z_i(0)$ along any homogeneous trajectory $\dot{x}(t) = A x(t)$. -/
theorem modalVariables_exp_solution {A : Matrix n n ℂ} (M : Matrix.ModalDecomposition A)
    {x : ℝ → n → ℂ} (hx : ∀ t i, HasDerivAt (fun s ↦ x s i) ((A *ᵥ x t) i) t)
    (t : ℝ) (i : n) :
    modalVariables M (x t) i =
      Complex.exp (M.modes i * t) * modalVariables M (x 0) i := by
  exact M.modalCoord_eq_exp hx t i

/-- Closed-form exponential superposition solution for a homogeneous state trajectory
$\dot{x}(t) = A x(t)$:
$x_k(t) = \sum_{i \in n} e^{\lambda_i t} (W^{\mathsf{T}} x(0))_i V_{ki}$. -/
theorem modalStateODE_exp_solution {A : Matrix n n ℂ} (M : Matrix.ModalDecomposition A)
    {x : ℝ → n → ℂ} (hx : ∀ t i, HasDerivAt (fun s ↦ x s i) ((A *ᵥ x t) i) t)
    (t : ℝ) (k : n) :
    x t k = ∑ i : n,
      Complex.exp (M.modes i * t) * modalVariables M (x 0) i * M.rightModal k i := by
  exact M.state_eq_sum_modal_exp hx t k

/-- Continuous-time modal decoupling for a real unforced trajectory $\Delta \dot{x}(t) =
\mathbf{A} \Delta x(t)$ of a `SmallSignalPlant`. -/
theorem plant_modalStateODE_decoupled [Fintype q] [Fintype p]
    (plant : SmallSignalPlant n q p) (M : Matrix.ModalDecomposition plant.complexStateMat)
    {x : ℝ → n → ℝ} (hx : ∀ t i, HasDerivAt (fun s ↦ x s i) ((plant.stateMat *ᵥ x t) i) t)
    (t : ℝ) (i : n) :
    HasDerivAt (fun s ↦ modalVariables M (fun k ↦ (x s k : ℂ)) i)
      (M.modes i * modalVariables M (fun k ↦ (x t k : ℂ)) i) t := by
  exact modalStateODE_decoupled M (hasDerivAt_ofReal_plant_trajectory plant hx) t i

/-- Closed-form exponential evolution of each modal coordinate along a real unforced trajectory
$\Delta \dot{x}(t) = \mathbf{A} \Delta x(t)$ of a `SmallSignalPlant`. -/
theorem plant_modalVariables_exp_solution [Fintype q] [Fintype p]
    (plant : SmallSignalPlant n q p) (M : Matrix.ModalDecomposition plant.complexStateMat)
    {x : ℝ → n → ℝ} (hx : ∀ t i, HasDerivAt (fun s ↦ x s i) ((plant.stateMat *ᵥ x t) i) t)
    (t : ℝ) (i : n) :
    modalVariables M (fun j ↦ (x t j : ℂ)) i =
      Complex.exp (M.modes i * t) * modalVariables M (fun j ↦ (x 0 j : ℂ)) i := by
  exact modalVariables_exp_solution M (hasDerivAt_ofReal_plant_trajectory plant hx) t i

/-- Closed-form modal exponential superposition for a real unforced trajectory
$\Delta \dot{x}(t) = \mathbf{A} \Delta x(t)$ of a `SmallSignalPlant`. -/
theorem plant_modalStateODE_exp_solution [Fintype q] [Fintype p]
    (plant : SmallSignalPlant n q p) (M : Matrix.ModalDecomposition plant.complexStateMat)
    {x : ℝ → n → ℝ} (hx : ∀ t i, HasDerivAt (fun s ↦ x s i) ((plant.stateMat *ᵥ x t) i) t)
    (t : ℝ) (k : n) :
    (x t k : ℂ) = ∑ i : n,
      Complex.exp (M.modes i * t) *
        modalVariables M (fun j ↦ (x 0 j : ℂ)) i * M.rightModal k i := by
  exact modalStateODE_exp_solution M (hasDerivAt_ofReal_plant_trajectory plant hx) t k

end ModalCoordinates

/-! ### 2. Mode participation factors and conservation/redistribution laws -/

section ParticipationFactors
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Mode participation factor $p_{ki} = V_{ki} W_{ki}$ measuring the relative participation of state
variable $k \in n$ in mode $i \in n$ along a biorthogonal modal decomposition
$M = (V, W, \lambda)$. -/
def modeParticipation {A : Matrix n n ℂ} (M : Matrix.ModalDecomposition A) (k i : n) : ℂ :=
  Matrix.participationFactor M.rightModal M.leftModal k i

/-- Defining expression for `modeParticipation`. -/
theorem modeParticipation_def {A : Matrix n n ℂ} (M : Matrix.ModalDecomposition A) (k i : n) :
    modeParticipation M k i = Matrix.participationFactor M.rightModal M.leftModal k i := by
  rfl

/-- Entrywise product formula $p_{ki} = V_{ki} W_{ki}$ for `modeParticipation`. -/
@[simp, grind =]
lemma modeParticipation_apply {A : Matrix n n ℂ} (M : Matrix.ModalDecomposition A) (k i : n) :
    modeParticipation M k i = M.rightModal k i * M.leftModal k i := by
  exact Matrix.participationFactor_def M.rightModal M.leftModal k i

/-- Full participation matrix $P = V \circ W \in \mathbb{C}^{n \times n}$ whose $(k, i)$-entry
is `modeParticipation M k i`. -/
def participationMatrixOf {A : Matrix n n ℂ} (M : Matrix.ModalDecomposition A) :
    Matrix n n ℂ :=
  Matrix.participationMatrix M.rightModal M.leftModal

/-- Defining Hadamard product expression for `participationMatrixOf`. -/
theorem participationMatrixOf_def {A : Matrix n n ℂ} (M : Matrix.ModalDecomposition A) :
    participationMatrixOf M = Matrix.participationMatrix M.rightModal M.leftModal := by
  rfl

/-- Entrywise evaluation of `participationMatrixOf` in terms of `modeParticipation`. -/
@[simp, grind =]
lemma participationMatrixOf_apply {A : Matrix n n ℂ} (M : Matrix.ModalDecomposition A)
    (k i : n) :
    participationMatrixOf M k i = modeParticipation M k i := by
  rw [participationMatrixOf_def, modeParticipation_def, Matrix.participationMatrix_apply]

/-- Column-sum conservation of participation factors: for every mode $i \in n$,
$\sum_{k \in n} p_{ki} = 1$. -/
theorem participation_col_sum_eq_one {A : Matrix n n ℂ} (M : Matrix.ModalDecomposition A)
    (i : n) :
    ∑ k : n, modeParticipation M k i = 1 := by
  exact Matrix.sum_participationFactor_col M.leftModal_mul_rightModal i

/-- Row-sum conservation of participation factors: for every state $k \in n$,
$\sum_{i \in n} p_{ki} = 1$. -/
theorem participation_row_sum_eq_one {A : Matrix n n ℂ} (M : Matrix.ModalDecomposition A)
    (k : n) :
    ∑ i : n, modeParticipation M k i = 1 := by
  exact Matrix.sum_participationFactor_row M.leftModal_mul_rightModal k

/-- Invariance of mode participation factors under nonzero column rescaling
$V \mapsto V \mathrm{diag}(\alpha)$ and $W \mapsto W \mathrm{diag}(\alpha^{-1})$. -/
theorem participation_rescaling_invariant {A : Matrix n n ℂ} (M : Matrix.ModalDecomposition A)
    (α : n → ℂˣ) (k i : n) :
    modeParticipation (M.rescale α) k i = modeParticipation M k i := by
  rw [modeParticipation_def, modeParticipation_def, M.rescale_rightModal, M.rescale_leftModal]
  exact Matrix.participationFactor_rescale M.rightModal M.leftModal α k i

/-- Invariance of the participation matrix under nonzero eigenvector column rescaling. -/
theorem participationMatrixOf_rescale {A : Matrix n n ℂ} (M : Matrix.ModalDecomposition A)
    (α : n → ℂˣ) :
    participationMatrixOf (M.rescale α) = participationMatrixOf M := by
  ext k i
  rw [participationMatrixOf_apply, participationMatrixOf_apply]
  exact participation_rescaling_invariant M α k i

/-- Zero right-eigenvector entry forces zero mode participation: if $V_{ki} = 0$, then
$p_{ki} = 0$. -/
theorem participation_eq_zero_of_rightEigenvector_zero {A : Matrix n n ℂ}
    (M : Matrix.ModalDecomposition A) {k i : n} (hV : M.rightModal k i = 0) :
    modeParticipation M k i = 0 := by
  rw [modeParticipation_def]
  exact Matrix.participationFactor_eq_zero_of_right_eq_zero hV

/-- Zero left-eigenvector entry forces zero mode participation: if $W_{ki} = 0$, then
$p_{ki} = 0$. -/
theorem participation_eq_zero_of_leftEigenvector_zero {A : Matrix n n ℂ}
    (M : Matrix.ModalDecomposition A) {k i : n} (hW : M.leftModal k i = 0) :
    modeParticipation M k i = 0 := by
  rw [modeParticipation_def]
  exact Matrix.participationFactor_eq_zero_of_left_eq_zero hW

/-- Column redistribution of participation when states in $S \subseteq n$ are blocked in mode $i$:
if $p_{ki} = 0$ for all $k \in S$, then the participation factors over the complement
$n \setminus S$ sum to $1$ and at least one unblocked state $k \notin S$ has $p_{ki} \neq 0$
(in particular $S \neq n$). -/
theorem participation_redistribution_of_blocked {A : Matrix n n ℂ}
    (M : Matrix.ModalDecomposition A) (i : n) (S : Finset n)
    (hS : ∀ k ∈ S, modeParticipation M k i = 0) :
    (∑ k ∈ Finset.univ \ S, modeParticipation M k i = 1) ∧
      ∃ k ∉ S, modeParticipation M k i ≠ 0 := by
  have hS' : ∀ k ∈ S, Matrix.participationFactor M.rightModal M.leftModal k i = 0 := by
    intro k hk
    rw [← modeParticipation_def]
    exact hS k hk
  have hSne : S ≠ Finset.univ := by
    intro huniv
    have hzero : ∑ k : n, modeParticipation M k i = 0 :=
      Finset.sum_eq_zero fun k _ ↦ hS k (huniv ▸ Finset.mem_univ k)
    rw [participation_col_sum_eq_one M i] at hzero
    exact one_ne_zero hzero
  refine ⟨?_, ?_⟩
  · simpa only [modeParticipation_def] using
      Matrix.sum_compl_participationFactor_col M.leftModal_mul_rightModal i S hS'
  · simpa only [modeParticipation_def] using
      Matrix.exists_ne_zero_participationFactor_of_subset_zero
        M.leftModal_mul_rightModal i S hS' hSne

/-- Row redistribution of participation when a state $k$ is blocked across a subset of modes
$I \subseteq n$: if $p_{ki} = 0$ for all $i \in I$, then the participation factors of state $k$
over the remaining modes $n \setminus I$ sum to $1$ and state $k$ participates nontrivially in some
mode $i \notin I$. -/
theorem participation_row_redistribution_of_blocked {A : Matrix n n ℂ}
    (M : Matrix.ModalDecomposition A) (k : n) (I : Finset n)
    (hI : ∀ i ∈ I, modeParticipation M k i = 0) :
    (∑ i ∈ Finset.univ \ I, modeParticipation M k i = 1) ∧
      ∃ i ∉ I, modeParticipation M k i ≠ 0 := by
  have hsum : ∑ i ∈ Finset.univ \ I, modeParticipation M k i = 1 := by
    have hsplit := Finset.sum_sdiff (Finset.subset_univ I) (f := fun i ↦ modeParticipation M k i)
    have hzero : ∑ i ∈ I, modeParticipation M k i = 0 := Finset.sum_eq_zero hI
    rw [hzero, add_zero, participation_row_sum_eq_one M k] at hsplit
    exact hsplit
  refine ⟨hsum, ?_⟩
  by_contra hnone
  push Not at hnone
  have hzero : ∑ i ∈ Finset.univ \ I, modeParticipation M k i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ hnone i (Finset.mem_sdiff.mp hi).2
  rw [hsum] at hzero
  exact one_ne_zero hzero

end ParticipationFactors

/-! ### 3. Tie-line modal observability and PBH criterion -/

section ModalObservability
variable {n q p : Type*} [Fintype n] [DecidableEq n] [Fintype q] [Fintype p]

/-- Modal observability matrix $O = \mathbf{C}_{\mathbb{C}} V \in \mathbb{C}^{p \times n}$
pairing the complexified plant output matrix $\mathbf{C}_{\mathbb{C}}$ with the right modal
matrix $V$ of a modal decomposition $M$ of $\mathbf{A}_{\mathbb{C}}$. -/
noncomputable def modeObservabilityMatrix (plant : SmallSignalPlant n q p)
    (M : Matrix.ModalDecomposition plant.complexStateMat) : Matrix p n ℂ :=
  Matrix.modalObservabilityMatrix plant.complexOutputMat M.rightModal

/-- Defining matrix product expression for `modeObservabilityMatrix`. -/
theorem modeObservabilityMatrix_def (plant : SmallSignalPlant n q p)
    (M : Matrix.ModalDecomposition plant.complexStateMat) :
    modeObservabilityMatrix plant M =
      Matrix.modalObservabilityMatrix plant.complexOutputMat M.rightModal := by
  rfl

/-- Entrywise modal observability coefficient $o_{ji} = \sum_{k \in n} C_{jk} V_{ki}$. -/
@[simp, grind =]
lemma modeObservabilityMatrix_apply (plant : SmallSignalPlant n q p)
    (M : Matrix.ModalDecomposition plant.complexStateMat) (j : p) (i : n) :
    modeObservabilityMatrix plant M j i =
      ∑ k : n, plant.complexOutputMat j k * M.rightModal k i := by
  exact Matrix.modalObservabilityMatrix_apply plant.complexOutputMat M.rightModal j i

/-- Column identity $(O)_{\bullet i} = \mathbf{C}_{\mathbb{C}} v_i$ for `modeObservabilityMatrix`.
-/
theorem modeObservabilityMatrix_col (plant : SmallSignalPlant n q p)
    (M : Matrix.ModalDecomposition plant.complexStateMat) (i : n) :
    (modeObservabilityMatrix plant M).col i =
      plant.complexOutputMat *ᵥ M.rightModal.col i := by
  exact Matrix.modalObservabilityMatrix_col plant.complexOutputMat M.rightModal i

/-- Closed-loop modal observability matrix uses the unchanged open-loop output matrix
$\mathbf{C}_{\mathbb{C}}$ paired with the closed-loop right modal matrix. -/
theorem modeObservabilityMatrix_closedLoop (plant : SmallSignalPlant n q p) (F : Matrix q n ℝ)
    (M_cl : Matrix.ModalDecomposition (plant.closedLoop F).complexStateMat) :
    modeObservabilityMatrix (plant.closedLoop F) M_cl =
      Matrix.modalObservabilityMatrix plant.complexOutputMat M_cl.rightModal := by
  rw [modeObservabilityMatrix_def, complexOutputMat_closedLoop]

/-- Modal expansion of the complexified output vector:
$(\mathbf{C}_{\mathbb{C}} x)_j = \sum_{i \in n} o_{ji} z_i$, where $o_{ji}$ are the entries of
`modeObservabilityMatrix plant M` and $z_i = (\mathrm{modalVariables}\ M\ x)_i$. -/
theorem output_modal_expansion (plant : SmallSignalPlant n q p)
    (M : Matrix.ModalDecomposition plant.complexStateMat) (x : n → ℂ) (j : p) :
    (plant.complexOutputMat *ᵥ x) j =
      ∑ i : n, modeObservabilityMatrix plant M j i * modalVariables M x i := by
  calc
    (plant.complexOutputMat *ᵥ x) j
      = (plant.complexOutputMat *ᵥ stateFromModal M (modalVariables M x)) j := by
          rw [stateFromModal_modalVariables]
    _ = (plant.complexOutputMat *ᵥ (M.rightModal *ᵥ modalVariables M x)) j := by
          rw [stateFromModal_def, Matrix.stateOfModal_def]
    _ = ((plant.complexOutputMat * M.rightModal) *ᵥ modalVariables M x) j := by
          rw [Matrix.mulVec_mulVec]
    _ = (modeObservabilityMatrix plant M *ᵥ modalVariables M x) j := by
          rw [modeObservabilityMatrix_def, Matrix.modalObservabilityMatrix_def]
    _ = ∑ i : n, modeObservabilityMatrix plant M j i * modalVariables M x i := rfl

/-- Modal expansion of a real output vector $(\mathbf{C} x)_j = \sum_{i \in n} o_{ji} z_i$ for
$x \in \mathbb{R}^n$. -/
theorem realOutput_modal_expansion (plant : SmallSignalPlant n q p)
    (M : Matrix.ModalDecomposition plant.complexStateMat) (x : n → ℝ) (j : p) :
    ((plant.outputMat *ᵥ x) j : ℂ) =
      ∑ i : n, modeObservabilityMatrix plant M j i *
        modalVariables M (fun k ↦ (x k : ℂ)) i := by
  rw [← congrFun (plant.complexOutputMat_mulVec_ofReal x) j]
  exact output_modal_expansion plant M (fun k ↦ (x k : ℂ)) j

/-- Time-domain modal expansion of a plant measurement trajectory $y(t) = \mathbf{C} x(t)$:
$y_j(t) = \sum_{i \in n} o_{ji} z_i(t)$ for every sensor channel $j \in p$. -/
theorem outputTrajectory_modal_expansion (plant : SmallSignalPlant n q p)
    (M : Matrix.ModalDecomposition plant.complexStateMat)
    {x : ℝ → n → ℝ} {y : ℝ → p → ℝ} (hy : ∀ t, y t = plant.outputMat *ᵥ x t)
    (t : ℝ) (j : p) :
    (y t j : ℂ) =
      ∑ i : n, modeObservabilityMatrix plant M j i *
        modalVariables M (fun k ↦ (x t k : ℂ)) i := by
  rw [hy t]
  exact realOutput_modal_expansion plant M (x t) j

/-- Closed-form modal exponential expansion of a measurement trajectory $y(t) = \mathbf{C} x(t)$
along an unforced state trajectory $\dot{x}(t) = \mathbf{A} x(t)$:
$y_j(t) = \sum_{i \in n} o_{ji} e^{\lambda_i t} z_i(0)$. -/
theorem outputTrajectory_unforced_modal_exp (plant : SmallSignalPlant n q p)
    (M : Matrix.ModalDecomposition plant.complexStateMat)
    {x : ℝ → n → ℝ} {y : ℝ → p → ℝ}
    (hx : ∀ t i, HasDerivAt (fun s ↦ x s i) ((plant.stateMat *ᵥ x t) i) t)
    (hy : ∀ t, y t = plant.outputMat *ᵥ x t)
    (t : ℝ) (j : p) :
    (y t j : ℂ) =
      ∑ i : n, modeObservabilityMatrix plant M j i *
        (Complex.exp (M.modes i * t) * modalVariables M (fun k ↦ (x 0 k : ℂ)) i) := by
  rw [outputTrajectory_modal_expansion plant M hy t j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [plant_modalVariables_exp_solution plant M hx t i]

/-- Mode $i$ has vanishing modal observability coefficients across all measurements ($o_{ji} = 0$
for all $j \in p$) if and only if its right eigenvector $v_i$ lies in
$\ker(\mathbf{C}_{\mathbb{C}})$. -/
theorem mode_unobservable_iff_output_mulVec_zero (plant : SmallSignalPlant n q p)
    (M : Matrix.ModalDecomposition plant.complexStateMat) (i : n) :
    (∀ j : p, modeObservabilityMatrix plant M j i = 0) ↔
      plant.complexOutputMat *ᵥ M.rightModal.col i = 0 := by
  rw [← modeObservabilityMatrix_col plant M i, funext_iff]
  rfl

/-- Vanishing modal observability of mode $i$ implies a rank drop of the PBH observability matrix
$\mathcal{O}_{\mathrm{PBH}}(\mathbf{A}_{\mathbb{C}}, \mathbf{C}_{\mathbb{C}}, \lambda_i)$
below $|n|$. -/
theorem pbhRank_lt_of_mode_unobservable (plant : SmallSignalPlant n q p)
    (M : Matrix.ModalDecomposition plant.complexStateMat) (i : n)
    (hunobs : ∀ j : p, modeObservabilityMatrix plant M j i = 0) :
    (Matrix.pbhObsMatrix plant.complexStateMat plant.complexOutputMat
      (M.modes i)).rank < Fintype.card n := by
  have hcol :
      (Matrix.modalObservabilityMatrix plant.complexOutputMat M.rightModal).col i = 0 := by
    rw [← modeObservabilityMatrix_def]
    ext j
    exact hunobs j
  exact Matrix.rank_pbhObsMatrix_lt_of_col_modalObservabilityMatrix_eq_zero
    M plant.complexOutputMat hcol

/-- When the modes $\lambda : n \to \mathbb{C}$ are distinct, mode $i$ has vanishing modal
observability ($o_{ji} = 0$ for all $j \in p$) if and only if the PBH observability matrix
$\mathcal{O}_{\mathrm{PBH}}(\mathbf{A}_{\mathbb{C}}, \mathbf{C}_{\mathbb{C}}, \lambda_i)$
drops rank below $|n|$. -/
theorem mode_unobservable_iff_pbhRank_lt (plant : SmallSignalPlant n q p)
    (M : Matrix.ModalDecomposition plant.complexStateMat)
    (hdist : Function.Injective M.modes) (i : n) :
    (∀ j : p, modeObservabilityMatrix plant M j i = 0) ↔
      (Matrix.pbhObsMatrix plant.complexStateMat plant.complexOutputMat
        (M.modes i)).rank < Fintype.card n := by
  refine ⟨pbhRank_lt_of_mode_unobservable plant M i, fun hrank ↦ ?_⟩
  obtain ⟨v, hv_ne, hAv, hCv⟩ := Matrix.exists_eigenvector_unobservable_iff_rank_lt.mpr hrank
  let z : n → ℂ := Matrix.modalCoord M.leftModal v
  have hv_rec : Matrix.stateOfModal M.rightModal z = v :=
    Matrix.stateOfModal_modalCoord M.leftModal_mul_rightModal v
  have hz_zero : ∀ k : n, k ≠ i → z k = 0 := by
    intro k hki
    have h1 : (M.leftModalᵀ *ᵥ (plant.complexStateMat *ᵥ v)) k = M.modes i * z k := by
      rw [hAv, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, ← Matrix.modalCoord_def]
    have h2 : (M.leftModalᵀ *ᵥ (plant.complexStateMat *ᵥ v)) k = M.modes k * z k := by
      rw [Matrix.mulVec_mulVec, M.leftModal_mul, ← Matrix.mulVec_mulVec, ← Matrix.modalCoord_def]
      simp [z, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
    have hdiff : (M.modes k - M.modes i) * z k = 0 := by
      calc
        (M.modes k - M.modes i) * z k = M.modes k * z k - M.modes i * z k := by ring
        _ = 0 := by rw [← h2, ← h1, sub_self]
    have hmode_ne : M.modes k - M.modes i ≠ 0 := sub_ne_zero.mpr (fun h ↦ hki (hdist h))
    exact (mul_eq_zero.mp hdiff).resolve_left hmode_ne
  have hv_smul : v = z i • M.rightModal.col i := by
    rw [← hv_rec]
    ext r
    rw [Matrix.stateOfModal_apply, Finset.sum_eq_single i
      (fun k _ hki ↦ by rw [hz_zero k hki, mul_zero])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
    simp [Matrix.col_apply, mul_comm]
  have hzi_ne : z i ≠ 0 := by
    intro hzi
    apply hv_ne
    rw [hv_smul, hzi, zero_smul]
  have hCcol : plant.complexOutputMat *ᵥ M.rightModal.col i = 0 := by
    have hsmul : z i • (plant.complexOutputMat *ᵥ M.rightModal.col i) = 0 := by
      rw [← Matrix.mulVec_smul, ← hv_smul, hCv]
    exact (smul_eq_zero.mp hsmul).resolve_left hzi_ne
  exact (mode_unobservable_iff_output_mulVec_zero plant M i).mpr hCcol

/-- Mode $i$ has vanishing modal observability across all measurements ($o_{ji} = 0$ for all
$j \in p$) if and only if its right eigenvector $v_i$ belongs to the Kalman unobservable
submodule $\mathscr{U}(\mathbf{A}_{\mathbb{C}}, \mathbf{C}_{\mathbb{C}})$. -/
theorem mode_unobservable_mem_kalmanUnobservable (plant : SmallSignalPlant n q p)
    (M : Matrix.ModalDecomposition plant.complexStateMat) (i : n) :
    (∀ j : p, modeObservabilityMatrix plant M j i = 0) ↔
      M.rightModal.col i ∈
        Matrix.unobservableSubmodule plant.complexStateMat plant.complexOutputMat := by
  refine ⟨fun hunobs ↦ ?_, fun hmem ↦ ?_⟩
  · have hcol :
        (Matrix.modalObservabilityMatrix plant.complexOutputMat M.rightModal).col i = 0 := by
      rw [← modeObservabilityMatrix_def]
      ext j
      exact hunobs j
    exact Matrix.col_rightModal_mem_unobservableSubmodule M plant.complexOutputMat hcol
  · have hpow0 := Matrix.mem_unobservableSubmodule_iff.mp hmem 0
    rw [pow_zero, Matrix.mul_one] at hpow0
    exact (mode_unobservable_iff_output_mulVec_zero plant M i).mpr hpow0

/-- Any mode $i$ with vanishing modal observability across all measurements witnesses failure of
Kalman observability of $(\mathbf{A}_{\mathbb{C}}, \mathbf{C}_{\mathbb{C}})$. -/
theorem not_isObservable_of_mode_unobservable (plant : SmallSignalPlant n q p)
    (M : Matrix.ModalDecomposition plant.complexStateMat) (i : n)
    (hunobs : ∀ j : p, modeObservabilityMatrix plant M j i = 0) :
    ¬ Matrix.IsObservable plant.complexStateMat plant.complexOutputMat := by
  intro hobs
  have hmem := (mode_unobservable_mem_kalmanUnobservable plant M i).mp hunobs
  rw [Matrix.isObservable_iff.mp hobs, Submodule.mem_bot] at hmem
  exact M.col_rightModal_ne_zero i hmem

end ModalObservability

/-! ### 4. Concrete benchmark verification on a 2-state oscillatory plant -/

section ConcreteWitness

/-- Concrete non-vacuity witness on a 2-state small-signal oscillatory plant with distinct
conjugate modes $\pm i$: mode participation factors equal $1/2$, a differential tie-line sensor
renders both conjugate modes observable, and the PBH observability matrix has full column rank $2$
at each mode. -/
theorem exists_oscillatory_smallSignalPlant_witness :
    ∃ (plant : SmallSignalPlant (Fin 2) (Fin 1) (Fin 1))
      (M : Matrix.ModalDecomposition plant.complexStateMat),
      Function.Injective M.modes ∧
      (∀ k i : Fin 2, modeParticipation M k i = (1 / 2 : ℂ)) ∧
      (∀ i : Fin 2, modeObservabilityMatrix plant M 0 i ≠ 0) ∧
      (∀ i : Fin 2,
        (Matrix.pbhObsMatrix plant.complexStateMat plant.complexOutputMat (M.modes i)).rank = 2) :=
  by
  let plant : SmallSignalPlant (Fin 2) (Fin 1) (Fin 1) :=
    { stateMat := Matrix.of ![![0, -1], ![1, 0]]
      inputMat := Matrix.of ![![0], ![1]]
      outputMat := Matrix.of ![![1, -1]] }
  let V : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![-Complex.I, Complex.I]]
  let W : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![(1 / 2 : ℂ), (1 / 2 : ℂ)], ![Complex.I / 2, -Complex.I / 2]]
  let modes : Fin 2 → ℂ := ![Complex.I, -Complex.I]
  have hAV : plant.complexStateMat * V = V * Matrix.diagonal modes := by
    ext j i
    fin_cases j <;> fin_cases i <;>
      simp [plant, V, modes, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]
  have hWA : Wᵀ * plant.complexStateMat = Matrix.diagonal modes * Wᵀ := by
    ext j i
    fin_cases j <;> fin_cases i <;>
      simp [plant, W, modes, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
        Complex.ext_iff] <;> norm_num
  have hWV : Wᵀ * V = 1 := by
    ext j i
    fin_cases j <;> fin_cases i <;>
      simp [V, W, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num
  let M : Matrix.ModalDecomposition plant.complexStateMat := ⟨V, W, modes, hAV, hWA, hWV⟩
  have hdist : Function.Injective M.modes := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [M, modes, Complex.ext_iff] at hij ⊢
    all_goals norm_num at hij
  have hobs : ∀ i : Fin 2, modeObservabilityMatrix plant M 0 i ≠ 0 := by
    intro i
    fin_cases i
    · simp [plant, M, V, Fin.sum_univ_two, Complex.ext_iff]
    · simp [plant, M, V, Fin.sum_univ_two, Complex.ext_iff]
  refine ⟨plant, M, hdist, ?_, hobs, ?_⟩
  · intro k i
    fin_cases k <;> fin_cases i <;> simp [M, V, W, Complex.ext_iff]
    norm_num
  · intro i
    have hle :
        (Matrix.pbhObsMatrix plant.complexStateMat plant.complexOutputMat (M.modes i)).rank ≤ 2 :=
      (Matrix.pbhObsMatrix plant.complexStateMat plant.complexOutputMat
        (M.modes i)).rank_le_card_width.trans (Fintype.card_fin 2).le
    have hnlt :
        ¬ (Matrix.pbhObsMatrix plant.complexStateMat plant.complexOutputMat (M.modes i)).rank <
          Fintype.card (Fin 2) := by
      intro hlt
      exact hobs i ((mode_unobservable_iff_pbhRank_lt plant M hdist i).mpr hlt 0)
    rw [Fintype.card_fin 2] at hnlt
    omega

end ConcreteWitness

end Papers.arxiv_2504_04023

end

module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   John M. Mango and Ronald Katende, "A Frobenius-Optimal Projection for Enforcing Linear
   Conservation in Learned Dynamical Models", arXiv:2512.22084 (v1),
   https://arxiv.org/abs/2512.22084. Original paper copyright (c) 2025 John M. Mango and Ronald
   Katende, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Papers.arxiv_2512_22084.Conservation
public import Papers.arxiv_2512_22084.MultiProjection
public import Papers.arxiv_2512_22084.RankOneProjection

import Mathlib.Analysis.Calculus.Deriv.Comp
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Dynamical Integration, Discrete-Time Repairs, and Markov Benchmarks

This module connects the algebraic Frobenius-optimal projections of
`Papers.«arxiv-2512.22084».RankOneProjection` and `Papers.«arxiv-2512.22084».MultiProjection` to
the continuous- and discrete-time dynamical conservation predicates of
`Papers.«arxiv-2512.22084».Conservation`, analyzes the discrete-time conservation remark and both of
its sharp repairs, proves quantitative Euclidean trajectory perturbation bounds, and instantiates
concrete non-degenerate Markov and multi-compartment benchmarks from Section 4 and Section 3 of
John M. Mango and Ronald Katende, *"A Frobenius-Optimal Projection for Enforcing Linear Conservation
in Learned Dynamical Models"* (`arXiv:2512.22084v1`):

1. **Cross-section dynamical, orthogonal-projection, and single-column bridges**: membership in
   `Papers.«arxiv-2512.22084».singleConservationSubmodule` and
   `Papers.«arxiv-2512.22084».conservationSubmodule`, identification with Mathlib's
   `Submodule.starProjection` via `Papers.«arxiv-2512.22084».frobeniusMatrixSubmodule`, trajectory
   conservation `Papers.«arxiv-2512.22084».ConservesVector` and
   `Papers.«arxiv-2512.22084».ConservesMatrix`, exact invariance along
   `Papers.«arxiv-2512.22084».linearTrajectory`, and specialization of
   `Papers.«arxiv-2512.22084».conservationProjector` and
   `Papers.«arxiv-2512.22084».conservationCorrection` at `Matrix.replicateCol u c` (`[Unique u]`) to
   `Papers.«arxiv-2512.22084».singleConservationProjector` and
   `Papers.«arxiv-2512.22084».rankOneConservationCorrection`.
2. **Discrete-time discrepancy analysis and sharp repairs**: annihilation of `Cᵀ *ᵥ x_{k+1}` by the
   homogeneous projection `P_C * A` along `Papers.«arxiv-2512.22084».discreteTrajectory`, exact
   characterization of constant discrete-time invariants under `P_C * A` (`Cᵀ *ᵥ x₀ = 0`), general
   refutation `¬ ConservesDiscreteMatrix (conservationCorrection C A) C` for every nonempty
   full-column-rank constraint matrix `C`, affine Frobenius-optimal transition repair via
   `Papers.«arxiv-2512.22084».discreteConservationCorrection`, and forward-Euler increment repair
   `1 + dt • conservationCorrection C A`.
3. **Quantitative continuous-time trajectory perturbation bounds**: Frobenius-to-Euclidean
   matrix-vector norm bound `Papers.«arxiv-2512.22084».norm_toLp_mulVec_le_frobenius_norm`,
   matrix-exponential flow sensitivity
   `Papers.«arxiv-2512.22084».norm_toLp_linearTrajectory_sub_le`, and specializations to
   `Papers.«arxiv-2512.22084».rankOneConservationCorrection` and
   `Papers.«arxiv-2512.22084».conservationCorrection`.
4. **Concrete non-degenerate benchmarks**: a `3 × 3` continuous- and discrete-time Markov benchmark
   (`Papers.«arxiv-2512.22084».markov_three_state_benchmark`, generator sign lemmas
   `Papers.«arxiv-2512.22084».markovCorrectedOp_diag_neg` and
   `Papers.«arxiv-2512.22084».markovCorrectedOp_offDiag_nonneg`, and
   `Papers.«arxiv-2512.22084».remark2_markov_counterexample`), a `3 × 2` multi-constraint standing-
   hypothesis witness (`Papers.«arxiv-2512.22084».remark2_multi_constraint_nonvacuity_witness`),
   and a `4 × 2` two-compartment multi-invariant benchmark
   (`Papers.«arxiv-2512.22084».multi_invariant_four_state_benchmark`).

## Main declarations

- `Papers.«arxiv-2512.22084».rankOneConservationCorrection_mem_singleConservationSubmodule`,
  `Papers.«arxiv-2512.22084».frobeniusMatrixSubmodule`,
  `Papers.«arxiv-2512.22084».mem_frobeniusMatrixSubmodule_iff`,
  `Papers.«arxiv-2512.22084».hasOrthogonalProjection_frobeniusMatrixSubmodule`,
  `Papers.«arxiv-2512.22084».hasOrthogonalProjection_frobenius_singleConservationSubmodule`,
  `Papers.«arxiv-2512.22084».rankOneConservationCorrection_eq_starProjection`,
  `Papers.«arxiv-2512.22084».conservesVector_rankOneConservationCorrection`,
  `Papers.«arxiv-2512.22084».dotProduct_linearTrajectory_rankOneConservationCorrection`,
  `Papers.«arxiv-2512.22084».conservationCorrection_mem_conservationSubmodule`,
  `Papers.«arxiv-2512.22084».hasOrthogonalProjection_frobenius_conservationSubmodule`,
  `Papers.«arxiv-2512.22084».conservationCorrection_eq_starProjection`,
  `Papers.«arxiv-2512.22084».conservesMatrix_conservationCorrection`,
  `Papers.«arxiv-2512.22084».transpose_mulVec_linearTrajectory_conservationCorrection`.
- `Papers.«arxiv-2512.22084».rank_replicateCol_eq_card_of_ne_zero`,
  `Papers.«arxiv-2512.22084».conservationProjector_replicateCol`,
  `Papers.«arxiv-2512.22084».conservationCorrection_replicateCol`.
- `Papers.«arxiv-2512.22084».transpose_mulVec_discreteTrajectory_conservationCorrection_succ`,
  `Papers.«arxiv-2512.22084».forall_discreteTrajectory_conservationCorrection_eq_iff`,
  `Papers.«arxiv-2512.22084».not_conservesDiscreteMatrix_conservationCorrection`,
  `Papers.«arxiv-2512.22084».conservesDiscreteMatrix_discreteConservationCorrection`,
  `Papers.«arxiv-2512.22084».forall_frobenius_norm_sub_le_conservesDiscreteMatrix_iff`,
  `Papers.«arxiv-2512.22084».conservesDiscreteMatrix_one_add_smul_conservationCorrection`.
- `Papers.«arxiv-2512.22084».norm_toLp_mulVec_le_frobenius_norm`,
  `Papers.«arxiv-2512.22084».norm_toLp_linearTrajectory_sub_le`,
  `Papers.«arxiv-2512.22084».norm_toLp_linearTrajectory_rankOneConservationCorrection_sub_le`,
  `Papers.«arxiv-2512.22084».norm_toLp_linearTrajectory_conservationCorrection_sub_le`.
- `Papers.«arxiv-2512.22084».markovOnes`, `Papers.«arxiv-2512.22084».markovOnes_def`,
  `Papers.«arxiv-2512.22084».markovInitState`, `Papers.«arxiv-2512.22084».markovInitState_def`,
  `Papers.«arxiv-2512.22084».markovInitState_pos`, `Papers.«arxiv-2512.22084».markovTrueGen`,
  `Papers.«arxiv-2512.22084».markovTrueGen_def`,
  `Papers.«arxiv-2512.22084».markovTrueGen_diag_neg`,
  `Papers.«arxiv-2512.22084».markovTrueGen_offDiag_pos`,
  `Papers.«arxiv-2512.22084».markovLearnedOp`, `Papers.«arxiv-2512.22084».markovLearnedOp_def`,
  `Papers.«arxiv-2512.22084».markovCorrectedOp`,
  `Papers.«arxiv-2512.22084».markovCorrectedOp_def`,
  `Papers.«arxiv-2512.22084».markovCorrectedOp_diag_neg`,
  `Papers.«arxiv-2512.22084».markovCorrectedOp_offDiag_nonneg`,
  `Papers.«arxiv-2512.22084».markovTransition`, `Papers.«arxiv-2512.22084».markovTransition_def`,
  `Papers.«arxiv-2512.22084».markov_three_state_benchmark`,
  `Papers.«arxiv-2512.22084».remark2_markov_counterexample`,
  `Papers.«arxiv-2512.22084».remark2_multi_constraint_nonvacuity_witness`.
- `Papers.«arxiv-2512.22084».twoInvariantConstraint`,
  `Papers.«arxiv-2512.22084».twoInvariantConstraint_def`,
  `Papers.«arxiv-2512.22084».twoInvariantLearned`,
  `Papers.«arxiv-2512.22084».twoInvariantLearned_def`,
  `Papers.«arxiv-2512.22084».multi_invariant_four_state_benchmark`.

## Source correspondence

Mango and Katende, `arXiv:2512.22084v1`:
- `\label{sec:problem}`, `\label{sec:projection}`, `\label{thm:rank1}`, `\label{sec:multi}`,
  `\label{prop:rankk}`:
  `Papers.«arxiv-2512.22084».rankOneConservationCorrection_mem_singleConservationSubmodule`,
  `Papers.«arxiv-2512.22084».frobeniusMatrixSubmodule`,
  `Papers.«arxiv-2512.22084».mem_frobeniusMatrixSubmodule_iff`,
  `Papers.«arxiv-2512.22084».hasOrthogonalProjection_frobeniusMatrixSubmodule`,
  `Papers.«arxiv-2512.22084».hasOrthogonalProjection_frobenius_singleConservationSubmodule`,
  `Papers.«arxiv-2512.22084».rankOneConservationCorrection_eq_starProjection`,
  `Papers.«arxiv-2512.22084».conservesVector_rankOneConservationCorrection`,
  `Papers.«arxiv-2512.22084».dotProduct_linearTrajectory_rankOneConservationCorrection`,
  `Papers.«arxiv-2512.22084».conservationCorrection_mem_conservationSubmodule`,
  `Papers.«arxiv-2512.22084».hasOrthogonalProjection_frobenius_conservationSubmodule`,
  `Papers.«arxiv-2512.22084».conservationCorrection_eq_starProjection`,
  `Papers.«arxiv-2512.22084».conservesMatrix_conservationCorrection`,
  `Papers.«arxiv-2512.22084».transpose_mulVec_linearTrajectory_conservationCorrection`,
  `Papers.«arxiv-2512.22084».rank_replicateCol_eq_card_of_ne_zero`,
  `Papers.«arxiv-2512.22084».conservationProjector_replicateCol`,
  `Papers.«arxiv-2512.22084».conservationCorrection_replicateCol`,
  `Papers.«arxiv-2512.22084».twoInvariantConstraint`,
  `Papers.«arxiv-2512.22084».twoInvariantConstraint_def`,
  `Papers.«arxiv-2512.22084».twoInvariantLearned`,
  `Papers.«arxiv-2512.22084».twoInvariantLearned_def`,
  `Papers.«arxiv-2512.22084».multi_invariant_four_state_benchmark`.
- Remark 2 (`cond_preprint.tex`, lines 282–284):
  `Papers.«arxiv-2512.22084».transpose_mulVec_discreteTrajectory_conservationCorrection_succ`,
  `Papers.«arxiv-2512.22084».forall_discreteTrajectory_conservationCorrection_eq_iff`,
  `Papers.«arxiv-2512.22084».not_conservesDiscreteMatrix_conservationCorrection`,
  `Papers.«arxiv-2512.22084».conservesDiscreteMatrix_discreteConservationCorrection`,
  `Papers.«arxiv-2512.22084».forall_frobenius_norm_sub_le_conservesDiscreteMatrix_iff`,
  `Papers.«arxiv-2512.22084».conservesDiscreteMatrix_one_add_smul_conservationCorrection`,
  `Papers.«arxiv-2512.22084».remark2_markov_counterexample`,
  `Papers.«arxiv-2512.22084».remark2_multi_constraint_nonvacuity_witness`.
- `\label{sec:examples}`, `\label{tab:rowsums1}`, `\label{tab:rowsums2}`, `\label{fig:plots}`
  (`cond_preprint.tex`, lines 291–365):
  `Papers.«arxiv-2512.22084».norm_toLp_mulVec_le_frobenius_norm`,
  `Papers.«arxiv-2512.22084».norm_toLp_linearTrajectory_sub_le`,
  `Papers.«arxiv-2512.22084».norm_toLp_linearTrajectory_rankOneConservationCorrection_sub_le`,
  `Papers.«arxiv-2512.22084».norm_toLp_linearTrajectory_conservationCorrection_sub_le`,
  `Papers.«arxiv-2512.22084».markovOnes`, `Papers.«arxiv-2512.22084».markovOnes_def`,
  `Papers.«arxiv-2512.22084».markovInitState`, `Papers.«arxiv-2512.22084».markovInitState_def`,
  `Papers.«arxiv-2512.22084».markovInitState_pos`, `Papers.«arxiv-2512.22084».markovTrueGen`,
  `Papers.«arxiv-2512.22084».markovTrueGen_def`,
  `Papers.«arxiv-2512.22084».markovTrueGen_diag_neg`,
  `Papers.«arxiv-2512.22084».markovTrueGen_offDiag_pos`,
  `Papers.«arxiv-2512.22084».markovLearnedOp`, `Papers.«arxiv-2512.22084».markovLearnedOp_def`,
  `Papers.«arxiv-2512.22084».markovCorrectedOp`,
  `Papers.«arxiv-2512.22084».markovCorrectedOp_def`,
  `Papers.«arxiv-2512.22084».markovCorrectedOp_diag_neg`,
  `Papers.«arxiv-2512.22084».markovCorrectedOp_offDiag_nonneg`,
  `Papers.«arxiv-2512.22084».markovTransition`, `Papers.«arxiv-2512.22084».markovTransition_def`,
  `Papers.«arxiv-2512.22084».markov_three_state_benchmark`.

## Formalization notes

- **Remark 2 (`cond_preprint.tex`, lines 282–284), discrete-time state-transition discrepancy**:
  Remark 2 states that replacing $\widehat{A}$ by $P_C \widehat{A}$ in the discrete-time recurrence
  $x_{k + 1} = \widehat{A} x_k$ keeps $C^\top x_k$ constant in $k$. Because
  $C^\top (P_C \widehat{A}) = 0$, the homogeneous operator $P_C \widehat{A}$ instead forces
  $C^\top x_{k + 1} = 0$ for every $k \ge 0$
  (`Papers.«arxiv-2512.22084».transpose_mulVec_discreteTrajectory_conservationCorrection_succ`), so
  $C^\top x_k$ stays constant if and only if $C^\top x_0 = 0$
  (`Papers.«arxiv-2512.22084».forall_discreteTrajectory_conservationCorrection_eq_iff`), and
  $P_C \widehat{A}$ never satisfies `Papers.«arxiv-2512.22084».ConservesDiscreteMatrix C` when
  $C$ has nonempty full column rank
  (`Papers.«arxiv-2512.22084».not_conservesDiscreteMatrix_conservationCorrection`, illustrated on a
  strictly positive column-stochastic Markov chain in
  `Papers.«arxiv-2512.22084».remark2_markov_counterexample` and on a `3 × 2` multi-constraint
  system in `Papers.«arxiv-2512.22084».remark2_multi_constraint_nonvacuity_witness`). Conservation
  of $C^\top x_k$ across all initial states holds under two standard discrete-time formulations:
  1. projecting the transition increment $\widehat{A} - I$ via
     `Papers.«arxiv-2512.22084».discreteConservationCorrection C A = 1 + P_C * (A - 1)`, which is
     the unique Frobenius minimizer over `{M | ConservesDiscreteMatrix M C}`
     (`Papers.«arxiv-2512.22084».forall_frobenius_norm_sub_le_conservesDiscreteMatrix_iff`);
  2. interpreting $\widehat{A}$ as a forward-Euler step generator in
     $x_{k + 1} = (I + \Delta t\, P_C \widehat{A}) x_k$
     (`Papers.«arxiv-2512.22084».conservesDiscreteMatrix_one_add_smul_conservationCorrection`).
-/

@[expose] public section

namespace Papers.arxiv_2512_22084

open Matrix

/-! ### 1. Cross-section dynamical and single-column specialization bridges -/

section DynamicalBridges

open scoped Matrix.Norms.Frobenius InnerProductSpace

/-- For any nonzero vector `c : ι → ℝ`, `rankOneConservationCorrection c A` belongs to the
single-invariant feasible submodule `singleConservationSubmodule c`. -/
theorem rankOneConservationCorrection_mem_singleConservationSubmodule {ι : Type*} [Fintype ι]
    {c : ι → ℝ} (hc : c ≠ 0) (A : Matrix ι ι ℝ) :
    rankOneConservationCorrection c A ∈ singleConservationSubmodule c :=
  mem_singleConservationSubmodule_iff.mpr (vecMul_rankOneConservationCorrection hc A)

/-- Re-packages an `ℝ`-submodule of `Matrix ι ι ℝ` (over `Matrix.module`) as a submodule over the
Frobenius inner-product space `Module ℝ (Matrix ι ι ℝ)` instance so that `Submodule.starProjection`
applies directly. -/
def frobeniusMatrixSubmodule {ι : Type*} [Fintype ι]
    (W : @Submodule ℝ (Matrix ι ι ℝ) Real.semiring Matrix.addCommMonoid Matrix.module) :
    @Submodule ℝ (Matrix ι ι ℝ) Real.semiring
      (inferInstance : NormedAddCommGroup (Matrix ι ι ℝ)).toAddCommGroup.toAddCommMonoid
      (inferInstance : InnerProductSpace ℝ (Matrix ι ι ℝ)).toModule :=
  @Submodule.mk ℝ (Matrix ι ι ℝ) Real.semiring
    (inferInstance : NormedAddCommGroup (Matrix ι ι ℝ)).toAddCommGroup.toAddCommMonoid
    (inferInstance : InnerProductSpace ℝ (Matrix ι ι ℝ)).toModule
    { toAddSubsemigroup :=
        { carrier := W
          add_mem' := fun ha hb ↦ W.add_mem ha hb }
      zero_mem' := W.zero_mem }
    (fun r {x} hx ↦ by
      have hsmul :
          @HSMul.hSMul ℝ (Matrix ι ι ℝ) (Matrix ι ι ℝ)
            (@instHSMul ℝ (Matrix ι ι ℝ)
              (inferInstance : InnerProductSpace ℝ (Matrix ι ι ℝ)).toModule.toSMul) r x =
            r • x := by
        refine ext_inner_right ℝ fun y ↦ ?_
        have h1 :
            ⟪@HSMul.hSMul ℝ (Matrix ι ι ℝ) (Matrix ι ι ℝ)
              (@instHSMul ℝ (Matrix ι ι ℝ)
                (inferInstance : InnerProductSpace ℝ (Matrix ι ι ℝ)).toModule.toSMul) r x,
              y⟫_ℝ = r * ⟪x, y⟫_ℝ := by
          rw [← conj_trivial r]
          exact @inner_smul_left ℝ (Matrix ι ι ℝ) _ _
            (inferInstance : InnerProductSpace ℝ (Matrix ι ι ℝ)) x y r
        rw [h1, frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc]
      dsimp only
      rw [hsmul]
      exact W.smul_mem r hx)

/-- Membership characterization for `frobeniusMatrixSubmodule`. -/
@[simp]
theorem mem_frobeniusMatrixSubmodule_iff {ι : Type*} [Fintype ι]
    (W : @Submodule ℝ (Matrix ι ι ℝ) Real.semiring Matrix.addCommMonoid Matrix.module)
    (M : Matrix ι ι ℝ) :
    M ∈ frobeniusMatrixSubmodule W ↔ M ∈ W :=
  Iff.rfl

/-- Existence of orthogonal projections onto `frobeniusMatrixSubmodule W` from an explicit
orthogonal best-approximation map on `W`. -/
theorem hasOrthogonalProjection_frobeniusMatrixSubmodule {ι : Type*} [Fintype ι]
    (W : @Submodule ℝ (Matrix ι ι ℝ) Real.semiring Matrix.addCommMonoid Matrix.module)
    (hproj : ∀ B : Matrix ι ι ℝ, ∃ P ∈ W, ∀ w ∈ W, ⟪B - P, w⟫_ℝ = 0) :
    (frobeniusMatrixSubmodule W).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.mk fun B ↦ by
    obtain ⟨P, hP, horth⟩ := hproj B
    refine ⟨P, (mem_frobeniusMatrixSubmodule_iff W P).mpr hP, ?_⟩
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [real_inner_comm]
    exact horth w ((mem_frobeniusMatrixSubmodule_iff W w).mp hw)

/-- Existence of orthogonal projections onto
`frobeniusMatrixSubmodule (singleConservationSubmodule c)` for nonzero `c : ι → ℝ`. -/
theorem hasOrthogonalProjection_frobenius_singleConservationSubmodule {ι : Type*} [Fintype ι]
    {c : ι → ℝ} (hc : c ≠ 0) :
    (frobeniusMatrixSubmodule (singleConservationSubmodule c)).HasOrthogonalProjection :=
  hasOrthogonalProjection_frobeniusMatrixSubmodule (singleConservationSubmodule c) fun B ↦ by
    let P : Matrix ι ι ℝ := rankOneConservationCorrection c B
    refine ⟨P, rankOneConservationCorrection_mem_singleConservationSubmodule hc B, ?_⟩
    have h0 : ⟪P, P - B⟫_ℝ = 0 := by
      have h := frobenius_inner_sub_rankOneConservationCorrection hc B (vecMul_zero c)
      rw [zero_sub, inner_neg_left, neg_eq_zero] at h
      exact h
    intro w hw
    have hw_orth := frobenius_inner_sub_rankOneConservationCorrection hc B
      (mem_singleConservationSubmodule_iff.mp hw)
    have hsum : ⟪w, P - B⟫_ℝ = 0 := by
      have hsplit : w = (w - P) + P := (sub_add_cancel w P).symm
      rw [hsplit, inner_add_left, hw_orth, h0, add_zero]
    rw [real_inner_comm, show B - P = -(P - B) from (neg_sub P B).symm, inner_neg_right,
      hsum, neg_zero]

/-- For any nonzero vector `c : ι → ℝ`, `rankOneConservationCorrection c A` equals the Frobenius
orthogonal projection of `A` onto `frobeniusMatrixSubmodule (singleConservationSubmodule c)`. -/
theorem rankOneConservationCorrection_eq_starProjection {ι : Type*} [Fintype ι]
    {c : ι → ℝ} (hc : c ≠ 0) (A : Matrix ι ι ℝ) :
    rankOneConservationCorrection c A =
      have : (frobeniusMatrixSubmodule (singleConservationSubmodule c)).HasOrthogonalProjection :=
        hasOrthogonalProjection_frobenius_singleConservationSubmodule hc
      (frobeniusMatrixSubmodule (singleConservationSubmodule c)).starProjection A := by
  have : (frobeniusMatrixSubmodule (singleConservationSubmodule c)).HasOrthogonalProjection :=
    hasOrthogonalProjection_frobenius_singleConservationSubmodule hc
  let P : Matrix ι ι ℝ := rankOneConservationCorrection c A
  have hmem : P ∈ frobeniusMatrixSubmodule (singleConservationSubmodule c) :=
    (mem_frobeniusMatrixSubmodule_iff (singleConservationSubmodule c) P).mpr
      (rankOneConservationCorrection_mem_singleConservationSubmodule hc A)
  have h0 : ⟪P, P - A⟫_ℝ = 0 := by
    have h := frobenius_inner_sub_rankOneConservationCorrection hc A (vecMul_zero c)
    rw [zero_sub, inner_neg_left, neg_eq_zero] at h
    exact h
  have horth : ∀ w ∈ frobeniusMatrixSubmodule (singleConservationSubmodule c),
      ⟪A - P, w⟫_ℝ = 0 := by
    intro w hw
    have hw_orth := frobenius_inner_sub_rankOneConservationCorrection hc A
      (mem_singleConservationSubmodule_iff.mp ((mem_frobeniusMatrixSubmodule_iff _ w).mp hw))
    have hsum : ⟪w, P - A⟫_ℝ = 0 := by
      have hsplit : w = (w - P) + P := (sub_add_cancel w P).symm
      rw [hsplit, inner_add_left, hw_orth, h0, add_zero]
    rw [real_inner_comm, show A - P = -(P - A) from (neg_sub P A).symm, inner_neg_right,
      hsum, neg_zero]
  exact (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem horth).symm

/-- For any nonzero vector `c : ι → ℝ`, the rank-one corrected generator
`rankOneConservationCorrection c A` conserves `c ⬝ᵥ x t` along every continuous-time linear
trajectory. -/
theorem conservesVector_rankOneConservationCorrection {ι : Type*} [Fintype ι]
    {c : ι → ℝ} (hc : c ≠ 0) (A : Matrix ι ι ℝ) :
    ConservesVector (rankOneConservationCorrection c A) c :=
  (conservesVector_iff_vecMul_eq_zero _ c).mpr (vecMul_rankOneConservationCorrection hc A)

/-- For any nonzero vector `c : ι → ℝ`, initial state `x₀ : ι → ℝ`, and time `t : ℝ`, the
matrix-exponential trajectory of `rankOneConservationCorrection c A` preserves `c ⬝ᵥ x₀`. -/
theorem dotProduct_linearTrajectory_rankOneConservationCorrection {ι : Type*} [Fintype ι]
    [DecidableEq ι] {c : ι → ℝ} (hc : c ≠ 0) (A : Matrix ι ι ℝ) (x₀ : ι → ℝ) (t : ℝ) :
    c ⬝ᵥ linearTrajectory (rankOneConservationCorrection c A) x₀ t = c ⬝ᵥ x₀ := by
  have h := (conservesVector_def _ c).mp (conservesVector_rankOneConservationCorrection hc A)
    (linearTrajectory (rankOneConservationCorrection c A) x₀)
    (isLinearTrajectory_linearTrajectory _ x₀) t
  rwa [linearTrajectory_zero_time] at h

/-- Under full column rank `C.rank = Fintype.card κ`, `conservationCorrection C A` belongs to the
multi-constraint feasible submodule `conservationSubmodule C`. -/
theorem conservationCorrection_mem_conservationSubmodule {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {C : Matrix ι κ ℝ} (hC : C.rank = Fintype.card κ)
    (A : Matrix ι ι ℝ) :
    conservationCorrection C A ∈ conservationSubmodule C :=
  mem_conservationSubmodule_iff.mpr (transpose_mul_conservationCorrection hC A)

/-- Existence of orthogonal projections onto
`frobeniusMatrixSubmodule (conservationSubmodule C)` under full column rank
`C.rank = Fintype.card κ`. -/
theorem hasOrthogonalProjection_frobenius_conservationSubmodule {ι κ : Type*} [Fintype ι]
    [Fintype κ] {C : Matrix ι κ ℝ} (hC : C.rank = Fintype.card κ) :
    (frobeniusMatrixSubmodule (conservationSubmodule C)).HasOrthogonalProjection := by
  classical
  exact hasOrthogonalProjection_frobeniusMatrixSubmodule (conservationSubmodule C) fun B ↦ by
    let P : Matrix ι ι ℝ := conservationCorrection C B
    refine ⟨P, conservationCorrection_mem_conservationSubmodule hC B, ?_⟩
    have h0 : ⟪P, P - B⟫_ℝ = 0 := by
      have h := frobenius_inner_sub_conservationCorrection hC B (Matrix.mul_zero Cᵀ)
      rw [zero_sub, inner_neg_left, neg_eq_zero] at h
      exact h
    intro w hw
    have hw_orth := frobenius_inner_sub_conservationCorrection hC B
      (mem_conservationSubmodule_iff.mp hw)
    have hsum : ⟪w, P - B⟫_ℝ = 0 := by
      have hsplit : w = (w - P) + P := (sub_add_cancel w P).symm
      rw [hsplit, inner_add_left, hw_orth, h0, add_zero]
    rw [real_inner_comm, show B - P = -(P - B) from (neg_sub P B).symm, inner_neg_right,
      hsum, neg_zero]

/-- Under full column rank `C.rank = Fintype.card κ`, `conservationCorrection C A` equals the
Frobenius orthogonal projection of `A` onto `frobeniusMatrixSubmodule (conservationSubmodule C)`. -/
theorem conservationCorrection_eq_starProjection {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {C : Matrix ι κ ℝ} (hC : C.rank = Fintype.card κ)
    (A : Matrix ι ι ℝ) :
    conservationCorrection C A =
      have : (frobeniusMatrixSubmodule (conservationSubmodule C)).HasOrthogonalProjection :=
        hasOrthogonalProjection_frobenius_conservationSubmodule hC
      (frobeniusMatrixSubmodule (conservationSubmodule C)).starProjection A := by
  have : (frobeniusMatrixSubmodule (conservationSubmodule C)).HasOrthogonalProjection :=
    hasOrthogonalProjection_frobenius_conservationSubmodule hC
  let P : Matrix ι ι ℝ := conservationCorrection C A
  have hmem : P ∈ frobeniusMatrixSubmodule (conservationSubmodule C) :=
    (mem_frobeniusMatrixSubmodule_iff (conservationSubmodule C) P).mpr
      (conservationCorrection_mem_conservationSubmodule hC A)
  have h0 : ⟪P, P - A⟫_ℝ = 0 := by
    have h := frobenius_inner_sub_conservationCorrection hC A (Matrix.mul_zero Cᵀ)
    rw [zero_sub, inner_neg_left, neg_eq_zero] at h
    exact h
  have horth : ∀ w ∈ frobeniusMatrixSubmodule (conservationSubmodule C), ⟪A - P, w⟫_ℝ = 0 := by
    intro w hw
    have hw_orth := frobenius_inner_sub_conservationCorrection hC A
      (mem_conservationSubmodule_iff.mp ((mem_frobeniusMatrixSubmodule_iff _ w).mp hw))
    have hsum : ⟪w, P - A⟫_ℝ = 0 := by
      have hsplit : w = (w - P) + P := (sub_add_cancel w P).symm
      rw [hsplit, inner_add_left, hw_orth, h0, add_zero]
    rw [real_inner_comm, show A - P = -(P - A) from (neg_sub P A).symm, inner_neg_right,
      hsum, neg_zero]
  exact (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem horth).symm

/-- Under full column rank `C.rank = Fintype.card κ`, the projected generator
`conservationCorrection C A` conserves `Cᵀ *ᵥ x t` along every continuous-time linear trajectory. -/
theorem conservesMatrix_conservationCorrection {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {C : Matrix ι κ ℝ} (hC : C.rank = Fintype.card κ)
    (A : Matrix ι ι ℝ) :
    ConservesMatrix (conservationCorrection C A) C :=
  (conservesMatrix_iff_transpose_mul_eq_zero _ C).mpr (transpose_mul_conservationCorrection hC A)

/-- Under full column rank `C.rank = Fintype.card κ`, the matrix-exponential trajectory of
`conservationCorrection C A` preserves all linear invariants `Cᵀ *ᵥ x₀` at every time `t : ℝ`. -/
theorem transpose_mulVec_linearTrajectory_conservationCorrection {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] {C : Matrix ι κ ℝ} (hC : C.rank = Fintype.card κ)
    (A : Matrix ι ι ℝ) (x₀ : ι → ℝ) (t : ℝ) :
    Cᵀ *ᵥ linearTrajectory (conservationCorrection C A) x₀ t = Cᵀ *ᵥ x₀ := by
  have h := (conservesMatrix_def _ C).mp (conservesMatrix_conservationCorrection hC A)
    (linearTrajectory (conservationCorrection C A) x₀)
    (isLinearTrajectory_linearTrajectory _ x₀) t
  rwa [linearTrajectory_zero_time] at h

/-- For a unique column index type `u` and a nonzero vector `c : ι → ℝ`, the single-column matrix
`Matrix.replicateCol u c` has full column rank `Fintype.card u`. -/
theorem rank_replicateCol_eq_card_of_ne_zero {ι : Type*} (u : Type*) [Unique u]
    {c : ι → ℝ} (hc : c ≠ 0) :
    (Matrix.replicateCol u c).rank = Fintype.card u := by
  rw [(Matrix.replicateCol u c).rank_eq_card_iff_mulVec_injective]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
  intro x y hxy
  have hval : c i * x default = c i * y default := by
    simpa [mulVec, dotProduct] using congr_fun hxy i
  ext k
  rw [Unique.eq_default k]
  exact mul_left_cancel₀ hi hval

/-- Single-column specialization of `conservationProjector`: for a unique column index type `u` and
nonzero `c : ι → ℝ`, `conservationProjector (Matrix.replicateCol u c)` equals
`singleConservationProjector c`. -/
theorem conservationProjector_replicateCol {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : Type*) [Unique u] {c : ι → ℝ} (hc : c ≠ 0) :
    conservationProjector (Matrix.replicateCol u c) = singleConservationProjector c := by
  open scoped Matrix.Norms.Frobenius in
  have hC : (Matrix.replicateCol u c).rank = Fintype.card u :=
    rank_replicateCol_eq_card_of_ne_zero u hc
  have hmem : ∀ X : Matrix ι ι ℝ, (Matrix.replicateCol u c)ᵀ * X = 0 ↔ c ᵥ* X = 0 := fun X ↦ by
    rw [← mem_conservationSubmodule_iff,
      conservationSubmodule_replicateCol_eq_singleConservationSubmodule u c,
      mem_singleConservationSubmodule_iff]
  have hopt :=
    (forall_frobenius_norm_sub_le_iff_eq_rankOneConservationCorrection hc (1 : Matrix ι ι ℝ)
      (rankOneConservationCorrection c 1)).mpr rfl
  have heq : rankOneConservationCorrection c (1 : Matrix ι ι ℝ) =
      conservationCorrection (Matrix.replicateCol u c) 1 := by
    refine (forall_frobenius_norm_sub_le_iff_eq_conservationCorrection hC 1 _).mp ?_
    exact ⟨(hmem _).mpr hopt.1, fun N hN ↦ hopt.2 N ((hmem N).mp hN)⟩
  calc conservationProjector (Matrix.replicateCol u c)
    _ = conservationCorrection (Matrix.replicateCol u c) 1 := by
        rw [conservationCorrection_def, Matrix.mul_one]
    _ = rankOneConservationCorrection c 1 := heq.symm
    _ = singleConservationProjector c := by
        rw [rankOneConservationCorrection_eq_projector_mul, Matrix.mul_one]

/-- Single-column specialization of `conservationCorrection`: for a unique column index type `u` and
nonzero `c : ι → ℝ`, `conservationCorrection (Matrix.replicateCol u c) A` equals
`rankOneConservationCorrection c A`. -/
theorem conservationCorrection_replicateCol {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : Type*) [Unique u] {c : ι → ℝ} (hc : c ≠ 0) (A : Matrix ι ι ℝ) :
    conservationCorrection (Matrix.replicateCol u c) A = rankOneConservationCorrection c A := by
  rw [conservationCorrection_def, conservationProjector_replicateCol u hc,
    ← rankOneConservationCorrection_eq_projector_mul]

end DynamicalBridges

/-! ### 2. Discrete-time discrepancy analysis, general refutation, and sharp repairs -/

section DiscreteTimeAnalysis

open scoped Matrix.Norms.Frobenius

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Under full column rank `C.rank = Fintype.card κ`, iterating `conservationCorrection C A` in
discrete time annihilates `Cᵀ *ᵥ x_{k+1}` at every positive step `k + 1`. -/
theorem transpose_mulVec_discreteTrajectory_conservationCorrection_succ {C : Matrix ι κ ℝ}
    (hC : C.rank = Fintype.card κ) (A : Matrix ι ι ℝ) (x₀ : ι → ℝ) (k : ℕ) :
    Cᵀ *ᵥ discreteTrajectory (conservationCorrection C A) x₀ (k + 1) = 0 := by
  rw [discreteTrajectory_succ, mulVec_mulVec, transpose_mul_conservationCorrection hC A,
    zero_mulVec]

/-- Under full column rank `C.rank = Fintype.card κ`, the discrete-time trajectory of
`conservationCorrection C A` starting at `x₀` keeps `Cᵀ *ᵥ x_k` equal to `Cᵀ *ᵥ x₀` for all `k : ℕ`
if and only if `Cᵀ *ᵥ x₀ = 0`. -/
theorem forall_discreteTrajectory_conservationCorrection_eq_iff {C : Matrix ι κ ℝ}
    (hC : C.rank = Fintype.card κ) (A : Matrix ι ι ℝ) (x₀ : ι → ℝ) :
    (∀ k : ℕ, Cᵀ *ᵥ discreteTrajectory (conservationCorrection C A) x₀ k = Cᵀ *ᵥ x₀) ↔
      Cᵀ *ᵥ x₀ = 0 := by
  refine ⟨fun h ↦ ?_, fun hx₀ k ↦ ?_⟩
  · have h1 := h 1
    rwa [transpose_mulVec_discreteTrajectory_conservationCorrection_succ hC A x₀ 0, eq_comm] at h1
  · cases k with
    | zero => rw [discreteTrajectory_zero]
    | succ k =>
      rw [transpose_mulVec_discreteTrajectory_conservationCorrection_succ hC A x₀ k, hx₀]

/-- For every nonempty full-column-rank constraint matrix `C : Matrix ι κ ℝ` and every matrix
`A : Matrix ι ι ℝ`, the homogeneous projection `conservationCorrection C A` fails to satisfy
discrete-time conservation `ConservesDiscreteMatrix _ C`. -/
theorem not_conservesDiscreteMatrix_conservationCorrection [Nonempty κ] {C : Matrix ι κ ℝ}
    (hC : C.rank = Fintype.card κ) (A : Matrix ι ι ℝ) :
    ¬ ConservesDiscreteMatrix (conservationCorrection C A) C := by
  intro hdisc
  have hCT : Cᵀ = 0 := by
    have h1 := (conservesDiscreteMatrix_iff_transpose_mul_eq _ C).mp hdisc
    rw [transpose_mul_conservationCorrection hC A] at h1
    exact h1.symm
  have hC0 : C = 0 := transpose_eq_zero.mp hCT
  rw [hC0, Matrix.rank_zero] at hC
  exact Fintype.card_ne_zero hC.symm

/-- Under full column rank `C.rank = Fintype.card κ`, the affine transition correction
`discreteConservationCorrection C A` conserves `C` along all discrete-time trajectories. -/
theorem conservesDiscreteMatrix_discreteConservationCorrection {C : Matrix ι κ ℝ}
    (hC : C.rank = Fintype.card κ) (A : Matrix ι ι ℝ) :
    ConservesDiscreteMatrix (discreteConservationCorrection C A) C :=
  (conservesDiscreteMatrix_iff_transpose_mul_eq _ C).mpr
    (transpose_mul_discreteConservationCorrection hC A)

/-- Under full column rank `C.rank = Fintype.card κ`, `discreteConservationCorrection C A` is the
unique Frobenius-norm minimizer of `‖M - A‖` over all discrete-time conservative operators
`{M | ConservesDiscreteMatrix M C}`. -/
theorem forall_frobenius_norm_sub_le_conservesDiscreteMatrix_iff {C : Matrix ι κ ℝ}
    (hC : C.rank = Fintype.card κ) (A M : Matrix ι ι ℝ) :
    (ConservesDiscreteMatrix M C ∧
        ∀ N : Matrix ι ι ℝ, ConservesDiscreteMatrix N C → ‖M - A‖ ≤ ‖N - A‖) ↔
      M = discreteConservationCorrection C A := by
  simp_rw [conservesDiscreteMatrix_iff_transpose_mul_eq]
  exact forall_frobenius_norm_sub_le_iff_eq_discreteConservationCorrection hC A M

/-- Under full column rank `C.rank = Fintype.card κ`, the forward-Euler discrete-time transition
matrix `1 + dt • conservationCorrection C A` conserves `C` for every step size `dt : ℝ`. -/
theorem conservesDiscreteMatrix_one_add_smul_conservationCorrection {C : Matrix ι κ ℝ}
    (hC : C.rank = Fintype.card κ) (A : Matrix ι ι ℝ) (dt : ℝ) :
    ConservesDiscreteMatrix (1 + dt • conservationCorrection C A) C := by
  rw [conservesDiscreteMatrix_iff_transpose_mul_eq, Matrix.mul_add, Matrix.mul_one,
    Matrix.mul_smul, transpose_mul_conservationCorrection hC A, smul_zero, add_zero]

end DiscreteTimeAnalysis

/-! ### 3. Quantitative continuous-time trajectory perturbation bounds -/

section TrajectoryPerturbation

open scoped Matrix.Norms.Frobenius InnerProductSpace

/-- Submultiplicativity of matrix-vector multiplication from the Frobenius matrix norm to the
Euclidean `L²` vector norm: `‖M *ᵥ v‖₂ ≤ ‖M‖_F * ‖v‖₂`. -/
theorem norm_toLp_mulVec_le_frobenius_norm {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    ‖WithLp.toLp 2 (M *ᵥ v)‖ ≤ ‖M‖ * ‖WithLp.toLp 2 v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  have hvec (w : ι → ℝ) : ‖WithLp.toLp 2 w‖ ^ 2 = ∑ i : ι, w i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sq]
  have hmat : ‖M‖ ^ 2 = ∑ i : ι, ∑ j : ι, M i j ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
    simp only [sq]
  rw [mul_pow, hvec, hvec, hmat, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa only [mulVec, dotProduct] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M i) v

private lemma frobenius_norm_pow_succ_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : Matrix ι ι ℝ) (k : ℕ) :
    ‖u ^ (k + 1) - v ^ (k + 1)‖ ≤ (k + 1 : ℝ) * max ‖u‖ ‖v‖ ^ k * ‖u - v‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : u ^ (k + 2) - v ^ (k + 2) =
        u * (u ^ (k + 1) - v ^ (k + 1)) + (u - v) * v ^ (k + 1) := by
      simp only [pow_succ']
      noncomm_ring
    have hu_le : ‖u‖ ≤ max ‖u‖ ‖v‖ := le_max_left _ _
    have hv_pow : ‖v ^ (k + 1)‖ ≤ max ‖u‖ ‖v‖ ^ (k + 1) :=
      (norm_pow_le' v (Nat.succ_pos k)).trans
        (pow_le_pow_left₀ (norm_nonneg v) (le_max_right _ _) _)
    have h1 : ‖u * (u ^ (k + 1) - v ^ (k + 1))‖ ≤
        max ‖u‖ ‖v‖ * ((k + 1 : ℝ) * max ‖u‖ ‖v‖ ^ k * ‖u - v‖) :=
      (norm_mul_le _ _).trans (mul_le_mul hu_le ih (norm_nonneg _) (norm_nonneg u |>.trans hu_le))
    have h2 : ‖(u - v) * v ^ (k + 1)‖ ≤ ‖u - v‖ * max ‖u‖ ‖v‖ ^ (k + 1) :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hv_pow (norm_nonneg _))
    calc ‖u ^ (k + 2) - v ^ (k + 2)‖
      _ = ‖u * (u ^ (k + 1) - v ^ (k + 1)) + (u - v) * v ^ (k + 1)‖ := by rw [hsplit]
      _ ≤ ‖u * (u ^ (k + 1) - v ^ (k + 1))‖ + ‖(u - v) * v ^ (k + 1)‖ := norm_add_le _ _
      _ ≤ max ‖u‖ ‖v‖ * ((k + 1 : ℝ) * max ‖u‖ ‖v‖ ^ k * ‖u - v‖) +
            ‖u - v‖ * max ‖u‖ ‖v‖ ^ (k + 1) := add_le_add h1 h2
      _ = ((k + 1 : ℕ) : ℝ) * max ‖u‖ ‖v‖ ^ (k + 1) * ‖u - v‖ +
            ‖u - v‖ * max ‖u‖ ‖v‖ ^ (k + 1) := by
            push_cast
            rw [pow_succ]
            ring
      _ = ((k + 1 : ℕ) + 1 : ℝ) * max ‖u‖ ‖v‖ ^ (k + 1) * ‖u - v‖ := by ring

private lemma frobenius_norm_exp_smul_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (t : ℝ) :
    ‖NormedSpace.exp (t • B) - NormedSpace.exp (t • A)‖ ≤
      |t| * ‖B - A‖ * Real.exp (|t| * max ‖A‖ ‖B‖) := by
  let g : ℕ → Matrix ι ι ℝ := fun n ↦
    (n.factorial : ℝ)⁻¹ • (t • B) ^ n - (n.factorial : ℝ)⁻¹ • (t • A) ^ n
  have hg_sum :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • B)).sub
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A))
  have hg_tendsto :=
    (hg_sum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)).norm
  let r : ℝ := |t| * max ‖A‖ ‖B‖
  let c : ℝ := |t| * ‖B - A‖
  let b : ℕ → ℝ := fun k ↦ c * (r ^ k / (k.factorial : ℝ))
  have hb_sum : HasSum b (c * Real.exp r) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp r).mul_left c
  have hterm : ∀ k : ℕ, ‖g (k + 1)‖ ≤ b k := by
    intro k
    have hmax : max ‖t • B‖ ‖t • A‖ = r := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, max_comm,
        ← mul_max_of_nonneg ‖A‖ ‖B‖ (abs_nonneg t)]
    have hdiff : ‖t • B - t • A‖ = c := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    have hpow := frobenius_norm_pow_succ_sub_le (t • B) (t • A) k
    rw [hmax, hdiff] at hpow
    have hfac_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    calc ‖g (k + 1)‖
      _ = ‖((k + 1).factorial : ℝ)⁻¹ • ((t • B) ^ (k + 1) - (t • A) ^ (k + 1))‖ := by
          rw [smul_sub]
      _ = ((k + 1).factorial : ℝ)⁻¹ * ‖(t • B) ^ (k + 1) - (t • A) ^ (k + 1)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hfac_pos]
      _ ≤ ((k + 1).factorial : ℝ)⁻¹ * ((k + 1 : ℝ) * r ^ k * c) :=
          mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hfac_pos.le)
      _ = b k := by
          have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
          have hkfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          simp only [b, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          field_simp [hk1, hkfac]
  refine le_of_tendsto_of_tendsto hg_tendsto hb_sum.tendsto_sum_nat
    (Filter.Eventually.of_forall fun N ↦ ?_)
  have hsum : (∑ n ∈ Finset.range (N + 1), g n) = ∑ k ∈ Finset.range N, g (k + 1) := by
    rw [Finset.sum_range_succ']
    simp [g]
  change ‖∑ n ∈ Finset.range (N + 1), g n‖ ≤ ∑ k ∈ Finset.range N, b k
  rw [hsum]
  exact (norm_sum_le (Finset.range N) (fun k ↦ g (k + 1))).trans
    (Finset.sum_le_sum fun k _ ↦ hterm k)

/-- Continuous-time linear trajectory perturbation bound: for any generators `A, B : Matrix ι ι ℝ`,
initial state `x₀ : ι → ℝ`, and time `t : ℝ`, the Euclidean deviation between
`linearTrajectory B x₀ t` and `linearTrajectory A x₀ t` is bounded by
`|t| * ‖B - A‖_F * exp(|t| * max ‖A‖_F ‖B‖_F) * ‖x₀‖₂`. -/
theorem norm_toLp_linearTrajectory_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (x₀ : ι → ℝ) (t : ℝ) :
    ‖WithLp.toLp 2 (linearTrajectory B x₀ t - linearTrajectory A x₀ t)‖ ≤
      |t| * ‖B - A‖ * Real.exp (|t| * max ‖A‖ ‖B‖) * ‖WithLp.toLp 2 x₀‖ := by
  rw [linearTrajectory_def, linearTrajectory_def, ← sub_mulVec]
  exact (norm_toLp_mulVec_le_frobenius_norm _ x₀).trans
    (mul_le_mul_of_nonneg_right (frobenius_norm_exp_smul_sub_le A B t) (norm_nonneg _))

/-- Quantitative trajectory deviation bound for `rankOneConservationCorrection`: for any nonzero
conservation vector `c : ι → ℝ`, generator `A : Matrix ι ι ℝ`, initial state `x₀ : ι → ℝ`, and time
`t : ℝ`, the Euclidean deviation between the corrected and uncorrected trajectories is at most
`|t| * (‖c ᵥ* A‖₂ / ‖c‖₂) * exp(|t| * ‖A‖_F) * ‖x₀‖₂`. -/
theorem norm_toLp_linearTrajectory_rankOneConservationCorrection_sub_le {ι : Type*} [Fintype ι]
    [DecidableEq ι] {c : ι → ℝ} (hc : c ≠ 0) (A : Matrix ι ι ℝ) (x₀ : ι → ℝ) (t : ℝ) :
    ‖WithLp.toLp 2
        (linearTrajectory (rankOneConservationCorrection c A) x₀ t -
          linearTrajectory A x₀ t)‖ ≤
      |t| * (‖WithLp.toLp 2 (c ᵥ* A)‖ / ‖WithLp.toLp 2 c‖) *
        Real.exp (|t| * ‖A‖) * ‖WithLp.toLp 2 x₀‖ := by
  have hpyth := frobenius_norm_sub_sq_eq_rankOneConservationCorrection hc A (vecMul_zero c)
  rw [zero_sub, zero_sub, norm_neg, norm_neg] at hpyth
  have hle : ‖rankOneConservationCorrection c A‖ ≤ ‖A‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    linarith [sq_nonneg ‖rankOneConservationCorrection c A - A‖]
  have hbound := norm_toLp_linearTrajectory_sub_le A (rankOneConservationCorrection c A) x₀ t
  rwa [frobenius_norm_rankOneConservationCorrection_sub hc A, max_eq_left hle] at hbound

/-- Quantitative trajectory deviation bound for `conservationCorrection`: under full column rank
`C.rank = Fintype.card κ`, the Euclidean deviation between the corrected and uncorrected linear
trajectories is at most `|t| * ‖conservationCorrection C A - A‖_F * exp(|t| * ‖A‖_F) * ‖x₀‖₂`. -/
theorem norm_toLp_linearTrajectory_conservationCorrection_sub_le {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] {C : Matrix ι κ ℝ}
    (hC : C.rank = Fintype.card κ) (A : Matrix ι ι ℝ) (x₀ : ι → ℝ) (t : ℝ) :
    open scoped Matrix.Norms.Frobenius in
    ‖WithLp.toLp 2
        (linearTrajectory (conservationCorrection C A) x₀ t - linearTrajectory A x₀ t)‖ ≤
      |t| * ‖conservationCorrection C A - A‖ * Real.exp (|t| * ‖A‖) * ‖WithLp.toLp 2 x₀‖ := by
  have hpyth := frobenius_norm_sub_sq_eq_conservationCorrection hC A (Matrix.mul_zero Cᵀ)
  rw [zero_sub, zero_sub, norm_neg, norm_neg] at hpyth
  have hle : ‖conservationCorrection C A‖ ≤ ‖A‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    linarith [sq_nonneg ‖conservationCorrection C A - A‖]
  have hbound := norm_toLp_linearTrajectory_sub_le A (conservationCorrection C A) x₀ t
  rwa [max_eq_left hle] at hbound

end TrajectoryPerturbation

/-! ### 4. Concrete non-degenerate Markov and multi-invariant benchmarks -/

section ConcreteBenchmarks

open scoped Matrix.Norms.Frobenius

/-- All-ones probability-conservation vector `(1, 1, 1)` on `Fin 3`. -/
def markovOnes : Fin 3 → ℝ := Function.const (Fin 3) 1

/-- Definitional formula for `markovOnes`. -/
theorem markovOnes_def : markovOnes = Function.const (Fin 3) 1 := rfl

/-- Three-state probability initial vector `(7/10, 2/10, 1/10)`. -/
noncomputable def markovInitState : Fin 3 → ℝ := ![7 / 10, 2 / 10, 1 / 10]

/-- Definitional formula for `markovInitState`. -/
theorem markovInitState_def : markovInitState = ![7 / 10, 2 / 10, 1 / 10] := rfl

/-- Every entry of the initial probability vector `markovInitState` is strictly positive. -/
theorem markovInitState_pos (i : Fin 3) : 0 < markovInitState i := by
  fin_cases i <;> norm_num [markovInitState]

/-- Explicit `3 × 3` continuous-time Markov column-generator with negative diagonal entries,
strictly positive off-diagonal transition rates, and zero column sums. -/
noncomputable def markovTrueGen : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => -3 / 10 | 0, 1 => 1 / 10  | 0, _ => 2 / 10
    | 1, 0 => 2 / 10  | 1, 1 => -4 / 10 | 1, _ => 2 / 10
    | _, 0 => 1 / 10  | _, 1 => 3 / 10  | _, _ => -4 / 10

/-- Definitional entry formula for `markovTrueGen`. -/
theorem markovTrueGen_def (i j : Fin 3) :
    markovTrueGen i j =
      match i.val, j.val with
      | 0, 0 => -3 / 10 | 0, 1 => 1 / 10  | 0, _ => 2 / 10
      | 1, 0 => 2 / 10  | 1, 1 => -4 / 10 | 1, _ => 2 / 10
      | _, 0 => 1 / 10  | _, 1 => 3 / 10  | _, _ => -4 / 10 := rfl

/-- Every diagonal entry of `markovTrueGen` is strictly negative. -/
theorem markovTrueGen_diag_neg (i : Fin 3) : markovTrueGen i i < 0 := by
  fin_cases i <;> norm_num [markovTrueGen]

/-- Every off-diagonal entry of `markovTrueGen` is strictly positive. -/
theorem markovTrueGen_offDiag_pos {i j : Fin 3} (hij : i ≠ j) : 0 < markovTrueGen i j := by
  fin_cases i <;> fin_cases j <;> simp_all [markovTrueGen]

/-- Perturbed `3 × 3` learned operator violating total-mass conservation `1ᵀ A = 0`. -/
noncomputable def markovLearnedOp : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => -1 / 10 | 0, 1 => 1 / 10  | 0, _ => 2 / 10
    | 1, 0 => 3 / 10  | 1, 1 => -1 / 10 | 1, _ => 2 / 10
    | _, 0 => 1 / 10  | _, 1 => 3 / 10  | _, _ => -1 / 10

/-- Definitional entry formula for `markovLearnedOp`. -/
theorem markovLearnedOp_def (i j : Fin 3) :
    markovLearnedOp i j =
      match i.val, j.val with
      | 0, 0 => -1 / 10 | 0, 1 => 1 / 10  | 0, _ => 2 / 10
      | 1, 0 => 3 / 10  | 1, 1 => -1 / 10 | 1, _ => 2 / 10
      | _, 0 => 1 / 10  | _, 1 => 3 / 10  | _, _ => -1 / 10 := rfl

/-- Rank-one Frobenius-optimal conservation correction of `markovLearnedOp` with respect to
`markovOnes`. -/
noncomputable def markovCorrectedOp : Matrix (Fin 3) (Fin 3) ℝ :=
  rankOneConservationCorrection markovOnes markovLearnedOp

/-- Definitional formula for `markovCorrectedOp`. -/
theorem markovCorrectedOp_def :
    markovCorrectedOp = rankOneConservationCorrection markovOnes markovLearnedOp := rfl

private lemma markovOnes_norm_sq : ‖WithLp.toLp 2 markovOnes‖ ^ 2 = 3 := by
  open scoped InnerProductSpace in
  rw [← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, markovOnes,
    Function.const_apply, Fin.sum_univ_three]
  norm_num

/-- Every diagonal entry of `markovCorrectedOp` is strictly negative. -/
theorem markovCorrectedOp_diag_neg (i : Fin 3) : markovCorrectedOp i i < 0 := by
  rw [markovCorrectedOp_def, rankOneConservationCorrection_eq_sub_vecMulVec, markovOnes_norm_sq]
  fin_cases i <;>
    norm_num [markovLearnedOp, markovOnes, vecMulVec_apply, vecMul, dotProduct,
      Fin.sum_univ_three]

/-- Every off-diagonal entry of `markovCorrectedOp` is non-negative. -/
theorem markovCorrectedOp_offDiag_nonneg {i j : Fin 3} (hij : i ≠ j) :
    0 ≤ markovCorrectedOp i j := by
  rw [markovCorrectedOp_def, rankOneConservationCorrection_eq_sub_vecMulVec, markovOnes_norm_sq]
  fin_cases i <;> fin_cases j <;>
    simp_all [markovLearnedOp, markovOnes, vecMul, dotProduct, Fin.sum_univ_three] <;>
    norm_num

/-- Strictly positive `3 × 3` column-stochastic discrete-time Markov transition matrix. -/
noncomputable def markovTransition : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 7 / 10 | 0, 1 => 1 / 10 | 0, _ => 2 / 10
    | 1, 0 => 2 / 10 | 1, 1 => 6 / 10 | 1, _ => 2 / 10
    | _, 0 => 1 / 10 | _, 1 => 3 / 10 | _, _ => 6 / 10

/-- Definitional entry formula for `markovTransition`. -/
theorem markovTransition_def (i j : Fin 3) :
    markovTransition i j =
      match i.val, j.val with
      | 0, 0 => 7 / 10 | 0, 1 => 1 / 10 | 0, _ => 2 / 10
      | 1, 0 => 2 / 10 | 1, 1 => 6 / 10 | 1, _ => 2 / 10
      | _, 0 => 1 / 10 | _, 1 => 3 / 10 | _, _ => 6 / 10 := rfl

private lemma markovOnes_ne_zero : markovOnes ≠ 0 := by
  intro h
  have h0 := congr_fun h 0
  norm_num [markovOnes] at h0

private lemma markovOnes_dotProduct_markovInitState :
    markovOnes ⬝ᵥ markovInitState = 1 := by
  norm_num [markovOnes, markovInitState, dotProduct, Fin.sum_univ_three]

/-- Non-degenerate `3 × 3` continuous-time Markov generator benchmark verifying conservation of the
true generator, nonzero instantaneous mass drift of the noisy learned operator from
`x₀ = (7/10, 2/10, 1/10)`, exact mass conservation `1ᵀ e^{t A⋆} x₀ = 1` of the rank-one corrected
operator, exact update rank `1`, singularity `det A⋆ = 0` with zero eigenvalue, and strict Frobenius
optimality `‖A⋆ - A‖_F < ‖Q_true - A‖_F`. -/
theorem markov_three_state_benchmark :
    markovOnes ≠ 0 ∧
      markovOnes ⬝ᵥ markovInitState = 1 ∧
      ConservesVector markovTrueGen markovOnes ∧
      ¬ ConservesVector markovLearnedOp markovOnes ∧
      HasDerivAt (fun t ↦ markovOnes ⬝ᵥ linearTrajectory markovLearnedOp markovInitState t)
        (markovOnes ⬝ᵥ (markovLearnedOp *ᵥ markovInitState)) 0 ∧
      markovOnes ⬝ᵥ (markovLearnedOp *ᵥ markovInitState) ≠ 0 ∧
      ConservesVector markovCorrectedOp markovOnes ∧
      (∀ t : ℝ, markovOnes ⬝ᵥ linearTrajectory markovCorrectedOp markovInitState t = 1) ∧
      (markovCorrectedOp - markovLearnedOp).rank = 1 ∧
      markovCorrectedOp.det = 0 ∧
      Module.End.HasEigenvalue markovCorrectedOp.toLin' 0 ∧
      ‖markovCorrectedOp - markovLearnedOp‖ < ‖markovTrueGen - markovLearnedOp‖ := by
  have h_ones : markovOnes ≠ 0 := markovOnes_ne_zero
  have h_init : markovOnes ⬝ᵥ markovInitState = 1 := markovOnes_dotProduct_markovInitState
  have h_true_vecMul : markovOnes ᵥ* markovTrueGen = 0 := by
    ext j
    fin_cases j <;>
      norm_num [markovOnes, markovTrueGen, vecMul, dotProduct, Fin.sum_univ_three]
  have h_learned_vecMul : markovOnes ᵥ* markovLearnedOp ≠ 0 := by
    intro h
    have h0 := congr_fun h 0
    norm_num [markovOnes, markovLearnedOp, vecMul, dotProduct, Fin.sum_univ_three] at h0
  have h_deriv : HasDerivAt
      (fun t ↦ markovOnes ⬝ᵥ linearTrajectory markovLearnedOp markovInitState t)
      (markovOnes ⬝ᵥ (markovLearnedOp *ᵥ markovInitState)) 0 := by
    let L : (Fin 3 → ℝ) →L[ℝ] ℝ :=
      ∑ i : Fin 3, markovOnes i • ContinuousLinearMap.proj (R := ℝ) i
    have hL : ∀ w : Fin 3 → ℝ, L w = markovOnes ⬝ᵥ w := fun w ↦ by
      simp [L, dotProduct]
    have hx0 : HasDerivAt (linearTrajectory markovLearnedOp markovInitState)
        (markovLearnedOp *ᵥ linearTrajectory markovLearnedOp markovInitState 0) 0 :=
      (isLinearTrajectory_def _ _).mp
        (isLinearTrajectory_linearTrajectory markovLearnedOp markovInitState) 0
    rw [linearTrajectory_zero_time] at hx0
    have hd := L.hasFDerivAt.comp_hasDerivAt 0 hx0
    have hfun : L ∘ linearTrajectory markovLearnedOp markovInitState =
        fun t ↦ markovOnes ⬝ᵥ linearTrajectory markovLearnedOp markovInitState t :=
      funext fun t ↦ hL _
    rwa [hfun, hL] at hd
  have h_drift : markovOnes ⬝ᵥ (markovLearnedOp *ᵥ markovInitState) ≠ 0 := by
    norm_num [markovOnes, markovLearnedOp, markovInitState, mulVec, dotProduct,
      Fin.sum_univ_three]
  have h_true_ne : markovTrueGen ≠ markovCorrectedOp := by
    intro heq
    have h00 := congr_fun (congr_fun heq 0) 0
    rw [markovCorrectedOp_def, rankOneConservationCorrection_eq_sub_vecMulVec,
      markovOnes_norm_sq] at h00
    norm_num [markovTrueGen, markovLearnedOp, markovOnes, vecMulVec_apply, vecMul, dotProduct,
      Fin.sum_univ_three] at h00
  refine ⟨h_ones, h_init,
    (conservesVector_iff_vecMul_eq_zero _ _).mpr h_true_vecMul,
    fun hc ↦ h_learned_vecMul ((conservesVector_iff_vecMul_eq_zero _ _).mp hc),
    h_deriv, h_drift,
    conservesVector_rankOneConservationCorrection h_ones markovLearnedOp,
    fun t ↦ (dotProduct_linearTrajectory_rankOneConservationCorrection h_ones markovLearnedOp
      markovInitState t).trans h_init,
    (rank_rankOneConservationCorrection_sub_eq_one_iff h_ones markovLearnedOp).mpr h_learned_vecMul,
    det_rankOneConservationCorrection h_ones markovLearnedOp,
    hasEigenvalue_rankOneConservationCorrection_zero h_ones markovLearnedOp,
    frobenius_norm_rankOneConservationCorrection_sub_lt_of_ne h_ones markovLearnedOp
      h_true_vecMul h_true_ne⟩

/-- Concrete discrete-time Markov counterexample on `C = Matrix.replicateCol (Fin 1) markovOnes`
and the strictly positive column-stochastic transition matrix `markovTransition`: although
`markovTransition` already conserves total probability
(`ConservesDiscreteMatrix markovTransition C`), replacing `markovTransition` by
`conservationCorrection C markovTransition` collapses total probability from `1` to `0` in one step,
whereas `discreteConservationCorrection C markovTransition` fixes `markovTransition`. -/
theorem remark2_markov_counterexample :
    let C : Matrix (Fin 3) (Fin 1) ℝ := Matrix.replicateCol (Fin 1) markovOnes
    C.rank = Fintype.card (Fin 1) ∧
      (∀ i j : Fin 3, 0 < markovTransition i j) ∧
      ConservesDiscreteMatrix markovTransition C ∧
      Cᵀ *ᵥ markovInitState ≠ 0 ∧
      Cᵀ *ᵥ discreteTrajectory (conservationCorrection C markovTransition) markovInitState 1 = 0 ∧
      Cᵀ *ᵥ discreteTrajectory (conservationCorrection C markovTransition) markovInitState 1 ≠
        Cᵀ *ᵥ markovInitState ∧
      discreteConservationCorrection C markovTransition = markovTransition := by
  let C : Matrix (Fin 3) (Fin 1) ℝ := Matrix.replicateCol (Fin 1) markovOnes
  have hC : C.rank = Fintype.card (Fin 1) :=
    rank_replicateCol_eq_card_of_ne_zero (Fin 1) markovOnes_ne_zero
  have hpos : ∀ i j : Fin 3, 0 < markovTransition i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [markovTransition]
  have hCT_mul : Cᵀ * markovTransition = Cᵀ := by
    ext r j
    fin_cases r
    fin_cases j <;>
      norm_num [C, markovOnes, markovTransition, Matrix.mul_apply, Fin.sum_univ_three]
  have hdisc : ConservesDiscreteMatrix markovTransition C :=
    (conservesDiscreteMatrix_iff_transpose_mul_eq _ C).mpr hCT_mul
  have hx₀ : Cᵀ *ᵥ markovInitState ≠ 0 := by
    intro h
    have h0 := congr_fun h 0
    norm_num [C, markovOnes, markovInitState, mulVec, dotProduct, Fin.sum_univ_three] at h0
  have hstep1 :
      Cᵀ *ᵥ discreteTrajectory (conservationCorrection C markovTransition) markovInitState 1 = 0 :=
    transpose_mulVec_discreteTrajectory_conservationCorrection_succ hC markovTransition
      markovInitState 0
  have hfix : discreteConservationCorrection C markovTransition = markovTransition := by
    symm
    refine (forall_frobenius_norm_sub_le_conservesDiscreteMatrix_iff hC markovTransition
      markovTransition).mp ⟨hdisc, fun N _ ↦ ?_⟩
    rw [sub_self, norm_zero]
    exact norm_nonneg _
  exact ⟨hC, hpos, hdisc, hx₀, hstep1, fun h ↦ hx₀ (h.symm.trans hstep1), hfix⟩

/-- Multi-constraint (`1 < 2 < 3`) standing-hypothesis non-vacuity witness on `Fin 3` and
`Fin 2`: exhibits a full-column-rank constraint matrix `C : Matrix (Fin 3) (Fin 2) ℝ`, a
discrete-conservative operator `A : Matrix (Fin 3) (Fin 3) ℝ` (`Cᵀ * A = Cᵀ`), and an initial
state `x₀ : Fin 3 → ℝ` with `Cᵀ *ᵥ x₀ ≠ 0` such that `conservationCorrection C A` collapses
`Cᵀ *ᵥ discreteTrajectory (conservationCorrection C A) x₀ 1` to `0 ≠ Cᵀ *ᵥ x₀` and violates
`ConservesDiscreteMatrix _ C`. -/
theorem remark2_multi_constraint_nonvacuity_witness :
    1 < Fintype.card (Fin 2) ∧
      Fintype.card (Fin 2) < Fintype.card (Fin 3) ∧
      ∃ (C : Matrix (Fin 3) (Fin 2) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (x₀ : Fin 3 → ℝ),
        C.rank = Fintype.card (Fin 2) ∧
          Cᵀ * A = Cᵀ ∧
          Cᵀ *ᵥ x₀ ≠ 0 ∧
          Cᵀ *ᵥ discreteTrajectory (conservationCorrection C A) x₀ 1 = 0 ∧
          Cᵀ *ᵥ discreteTrajectory (conservationCorrection C A) x₀ 1 ≠ Cᵀ *ᵥ x₀ ∧
          ¬ ConservesDiscreteMatrix (conservationCorrection C A) C := by
  let C : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 0], ![0, 1]]
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![7 / 10, 2 / 10, 0], ![3 / 10, 8 / 10, 0], ![0, 0, 1]]
  let x₀ : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
  have hC : C.rank = Fintype.card (Fin 2) := by
    rw [C.rank_eq_card_iff_mulVec_injective]
    intro u v huv
    have h0 := congr_fun huv 0
    have h2 := congr_fun huv 2
    norm_num [C, mulVec, dotProduct, Fin.sum_univ_two] at h0 h2
    ext j
    fin_cases j
    · exact h0
    · exact h2
  have hCA : Cᵀ * A = Cᵀ := by
    ext r j
    fin_cases r <;> fin_cases j <;>
      norm_num [C, A, Matrix.mul_apply, Fin.sum_univ_three]
  have hx₀ : Cᵀ *ᵥ x₀ ≠ 0 := by
    intro h
    have h0 := congr_fun h 0
    norm_num [C, x₀, mulVec, dotProduct, Fin.sum_univ_three] at h0
  have hstep1 : Cᵀ *ᵥ discreteTrajectory (conservationCorrection C A) x₀ 1 = 0 :=
    transpose_mulVec_discreteTrajectory_conservationCorrection_succ hC A x₀ 0
  refine ⟨by norm_num, by norm_num, C, A, x₀, hC, hCA, hx₀, hstep1,
    fun h ↦ hx₀ (h.symm.trans hstep1), not_conservesDiscreteMatrix_conservationCorrection hC A⟩

/-- Full-column-rank `4 × 2` constraint matrix encoding two independent compartmental conservation
laws `(1, 1, 0, 0)ᵀ` and `(0, 0, 1, 1)ᵀ` on `Fin 4`. -/
def twoInvariantConstraint : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1 | 1, 0 => 1
    | 2, 1 => 1 | 3, 1 => 1
    | _, _ => 0

/-- Definitional entry formula for `twoInvariantConstraint`. -/
theorem twoInvariantConstraint_def (i : Fin 4) (j : Fin 2) :
    twoInvariantConstraint i j =
      match i.val, j.val with
      | 0, 0 => 1 | 1, 0 => 1
      | 2, 1 => 1 | 3, 1 => 1
      | _, _ => 0 := rfl

/-- Perturbed `4 × 4` two-compartment learned operator with independent mass-balance violations in
both compartments. -/
noncomputable def twoInvariantLearned : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => -2 / 10 | 0, 1 => 2 / 10
    | 1, 0 => 3 / 10  | 1, 1 => -2 / 10
    | 2, 2 => -3 / 10 | 2, 3 => 1 / 10
    | 3, 2 => 5 / 10  | 3, 3 => -1 / 10
    | _, _ => 0

/-- Definitional entry formula for `twoInvariantLearned`. -/
theorem twoInvariantLearned_def (i j : Fin 4) :
    twoInvariantLearned i j =
      match i.val, j.val with
      | 0, 0 => -2 / 10 | 0, 1 => 2 / 10
      | 1, 0 => 3 / 10  | 1, 1 => -2 / 10
      | 2, 2 => -3 / 10 | 2, 3 => 1 / 10
      | 3, 2 => 5 / 10  | 3, 3 => -1 / 10
      | _, _ => 0 := rfl

/-- Non-degenerate `4 × 2` multi-invariant benchmark (`1 < m < n`) verifying full column rank
`twoInvariantConstraint.rank = 2`, positive definiteness of the Gram matrix `Cᵀ * C`,
continuous-time multi-invariant conservation of
`conservationCorrection twoInvariantConstraint twoInvariantLearned`, and exact rank-`2` update
`(A⋆ - A).rank = 2`. -/
theorem multi_invariant_four_state_benchmark :
    twoInvariantConstraint.rank = Fintype.card (Fin 2) ∧
      (twoInvariantConstraintᵀ * twoInvariantConstraint).PosDef ∧
      ConservesMatrix (conservationCorrection twoInvariantConstraint twoInvariantLearned)
        twoInvariantConstraint ∧
      (conservationCorrection twoInvariantConstraint twoInvariantLearned -
        twoInvariantLearned).rank = 2 := by
  have hC : twoInvariantConstraint.rank = Fintype.card (Fin 2) := by
    rw [twoInvariantConstraint.rank_eq_card_iff_mulVec_injective]
    intro u v huv
    have h0 : u 0 = v 0 := by
      simpa [twoInvariantConstraint, mulVec, dotProduct, Fin.sum_univ_two] using congr_fun huv 0
    have h1 : u 1 = v 1 := by
      simpa [twoInvariantConstraint, mulVec, dotProduct, Fin.sum_univ_two] using congr_fun huv 2
    ext j
    fin_cases j
    · exact h0
    · exact h1
  have hrank :
      (conservationCorrection twoInvariantConstraint twoInvariantLearned -
        twoInvariantLearned).rank = 2 := by
    rw [rank_conservationCorrection_sub_eq hC twoInvariantLearned]
    have hinj : Function.Injective (twoInvariantConstraintᵀ * twoInvariantLearned).vecMul := by
      intro u v huv
      have h0 := congr_fun huv 0
      have h2 := congr_fun huv 2
      simp only [twoInvariantConstraint, twoInvariantLearned, vecMul, dotProduct,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two,
        Fin.sum_univ_four] at h0 h2
      norm_num at h0 h2
      ext j
      fin_cases j
      · exact h0
      · exact h2
    have hcard : (twoInvariantConstraintᵀ * twoInvariantLearned).rank = Fintype.card (Fin 2) :=
      ((twoInvariantConstraintᵀ * twoInvariantLearned).rank_eq_card_iff_vecMul_injective).mpr hinj
    simpa using hcard
  exact ⟨hC, posDef_transpose_mul_self_of_rank_eq_card hC,
    conservesMatrix_conservationCorrection hC twoInvariantLearned, hrank⟩

end ConcreteBenchmarks

end Papers.arxiv_2512_22084

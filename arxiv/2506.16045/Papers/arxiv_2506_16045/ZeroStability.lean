module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linwan Feng, David Shirokoff, Wooyoung
   Choi, "Preconditioning and Linearly Implicit Time Integration for the Serre-Green-Naghdi
   Equations", arXiv:2506.16045v1, https://arxiv.org/abs/2506.16045v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16045.TimeSteppingSchemes

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Group.Submodule
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.LinearAlgebra.Charpoly.Quotient

/-!
# Zero-Stability of Linearly Implicit Multistep Schemes for Index-1 DAEs

This module formalizes the zero-stability analysis of linearly implicit multistep schemes for
differential-algebraic equations with linear constraints in `arXiv:2506.16045v1` under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2506_16045.isHomogeneousZeroS3Trajectory_geom_iff`: equivalence between the
  homogeneous algebraic recurrence for a geometric eigenvector mode `n ↦ z ^ n • pBar` and the
  complex characteristic polynomial equation `eval z (charPolyDAE M lam) = 0`.
* `Papers.arxiv_2506_16045.zeroStability_of_rootCondition_and_mem_region`: sufficiency of the
  Dahlquist root condition on `coeffPolyA M` and containment of all generalized eigenvalues of
  `(A, G)` in `zeroStabilityRegion M` for uniform boundedness of `IsZeroStabilityTrajectory`
  (without diagonalizability assumptions on `A⁻¹ * G`).
* `Papers.arxiv_2506_16045.exists_unbounded_literalZeroS2_sbdf2`,
  `Papers.arxiv_2506_16045.isLiteralZeroS2Trajectory_sbdf1_iff`: counterexample and
  degeneracy results for the literal `j = 1` lower summation index printed in the source
  recurrences.
* `Papers.arxiv_2506_16045.mem_zeroStabilityRegion_sbdf1_real_iff`,
  `Papers.arxiv_2506_16045.Ioc_zero_one_subset_zeroStabilityRegion_sbdf1`,
  `Papers.arxiv_2506_16045.mem_zeroStabilityRegion_sbdf2_real_iff`,
  `Papers.arxiv_2506_16045.Ioc_zero_one_subset_zeroStabilityRegion_sbdf2`,
  `Papers.arxiv_2506_16045.charPolyDAE_sbdf3_eq`,
  `Papers.arxiv_2506_16045.mem_zeroStabilityRegion_sbdf3_real_iff`,
  `Papers.arxiv_2506_16045.not_mem_zeroStabilityRegion_sbdf3_of_gt_two`,
  `Papers.arxiv_2506_16045.not_mem_zeroStabilityRegion_sbdf3_of_le_half`: exact real intervals
  of the zero-stability region `𝒟` for SBDF1, SBDF2, and SBDF3.

## Source correspondence

* Section 5.4, Equations `(5.11)`–`(5.14)` (`Eq:ZeroS3`, `Eq:GenEV`, `Eq:CharEq`,
  `zeroStabilityRegion`): `isHomogeneousZeroS3Trajectory_geom_iff`.
* Section 5.4, Theorem 5.1 (`MainBody.tex:626–628`) and Equations `(5.9)` (`Eq:ZeroStability`):
  `zeroStability_of_rootCondition_and_mem_region`.
* Section 5.4, Figure 2 (`Fig:StabilityRegion`, `MainBody.tex:631–639`):
  `mem_zeroStabilityRegion_sbdf1_real_iff`, `Ioc_zero_one_subset_zeroStabilityRegion_sbdf1`,
  `mem_zeroStabilityRegion_sbdf2_real_iff`, `Ioc_zero_one_subset_zeroStabilityRegion_sbdf2`,
  `charPolyDAE_sbdf3_eq`, `mem_zeroStabilityRegion_sbdf3_real_iff`,
  `not_mem_zeroStabilityRegion_sbdf3_of_gt_two`, `not_mem_zeroStabilityRegion_sbdf3_of_le_half`.

## Formalization Notes

In `arXiv:2506.16045v1`, Section 5.4, Equations `(5.9b)` (`Eq:ZeroS2`) and `(5.11)` (`Eq:ZeroS3`)
print the lower summation limit of the explicit extrapolation term as `j = 1` instead of `j = 0`
(whereas Equation `(5.6)` `Eq:IMEX_DAE` and Equation `(5.10)` `Eq:PolynomialCoeff` both begin at
`j = 0`). Under the literal `j = 1` limit, `sbdf2Coeffs` admits an unbounded trajectory (`p_n =
(3 / 2)^n`) even with `A = I`, `G = (1 / 4) I`, and `w_n = 0` satisfying all hypotheses of Theorem
5.1 (`exists_unbounded_literalZeroS2_sbdf2`), while `sbdf1Coeffs` drops the explicit term
entirely (`isLiteralZeroS2Trajectory_sbdf1_iff`). Using the corrected `j = 0` lower limit in
`IsZeroStabilityTrajectory` and `IsHomogeneousZeroS3Trajectory` restores both
`isHomogeneousZeroS3Trajectory_geom_iff` and `zeroStability_of_rootCondition_and_mem_region`.
-/

public section

namespace Papers.arxiv_2506_16045

open Polynomial
open scoped Matrix

/-! ## Section 1: Homogeneous Eigenvector Ansatz -/

private theorem smul_sum_fin_vec {n : ℕ} {I : Type*} (f : Fin n → ℂ) (v : I → ℂ) :
    (∑ j : Fin n, f j • v) = (∑ j : Fin n, f j) • v :=
  (Finset.sum_smul (s := Finset.univ) (f := f) (x := v)).symm

/-- Equivalence between the homogeneous algebraic constraint recurrence on a geometric mode
`n ↦ z ^ n • pBar` for a generalized eigenpair `(pBar, lam)` of `(A, G)` and vanishing of the
characteristic polynomial `charPolyDAE M lam` at `z`. -/
theorem isHomogeneousZeroS3Trajectory_geom_iff {s : ℕ} {I : Type*} [Fintype I]
    (M : ImExMultistepCoeffs s) (A G : Matrix I I ℝ) {pBar : I → ℂ} {lam : ℂ}
    (heig : IsMatrixGenEigenpair A G pBar lam) (z : ℂ) :
    IsHomogeneousZeroS3Trajectory M A G (fun n ↦ z ^ n • pBar) ↔
      (charPolyDAE M lam).eval z = 0 := by
  rw [isMatrixGenEigenpair_iff] at heig
  rcases heig with ⟨hAG, hAne⟩
  let AC : Matrix I I ℂ := A.map (algebraMap ℝ ℂ)
  let GC : Matrix I I ℂ := G.map (algebraMap ℝ ℂ)
  let v : I → ℂ := AC *ᵥ pBar
  have hv_ne : v ≠ 0 := hAne
  have hGC : GC *ᵥ pBar = lam • v := hAG.symm
  have hLHS : ∀ n : ℕ,
      (∑ j : Fin (s + 1), (M.c j : ℂ) • (AC *ᵥ (z ^ (n + (j : ℕ)) • pBar))) =
        (z ^ n * aeval z (coeffPolyC M)) • v := by
    intro n
    calc ∑ j : Fin (s + 1), (M.c j : ℂ) • (AC *ᵥ (z ^ (n + (j : ℕ)) • pBar))
        = ∑ j : Fin (s + 1), ((M.c j : ℂ) * z ^ (n + (j : ℕ))) • v := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Matrix.mulVec_smul, smul_smul]
      _ = (∑ j : Fin (s + 1), (M.c j : ℂ) * z ^ (n + (j : ℕ))) • v := smul_sum_fin_vec _ v
      _ = (z ^ n * ∑ j : Fin (s + 1), (M.c j : ℂ) * z ^ (j : ℕ)) • v := by
            congr 1; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [pow_add]; ring
      _ = (z ^ n * aeval z (coeffPolyC M)) • v := by rw [aeval_coeffPolyC]
  have hRHS : ∀ n : ℕ,
      (∑ j : Fin s, (M.b j : ℂ) •
          (AC *ᵥ (z ^ (n + (j : ℕ)) • pBar) - GC *ᵥ (z ^ (n + (j : ℕ)) • pBar))) =
        (z ^ n * ((1 - lam) * aeval z (coeffPolyB M))) • v := by
    intro n
    calc ∑ j : Fin s, (M.b j : ℂ) •
            (AC *ᵥ (z ^ (n + (j : ℕ)) • pBar) - GC *ᵥ (z ^ (n + (j : ℕ)) • pBar))
        = ∑ j : Fin s, ((M.b j : ℂ) * (z ^ (n + (j : ℕ)) * (1 - lam))) • v := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hGC, smul_smul]
            change (M.b j : ℂ) • (z ^ (n + (j : ℕ)) • v - (z ^ (n + (j : ℕ)) * lam) • v) = _
            rw [← sub_smul, smul_smul]
            congr 1; ring
      _ = (∑ j : Fin s, (M.b j : ℂ) * (z ^ (n + (j : ℕ)) * (1 - lam))) • v :=
            smul_sum_fin_vec _ v
      _ = (z ^ n * ((1 - lam) * ∑ j : Fin s, (M.b j : ℂ) * z ^ (j : ℕ))) • v := by
            congr 1; rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [pow_add]; ring
      _ = (z ^ n * ((1 - lam) * aeval z (coeffPolyB M))) • v := by rw [aeval_coeffPolyB]
  rw [isHomogeneousZeroS3Trajectory_iff]
  have hdiff : ∀ n : ℕ,
      ((∑ j : Fin (s + 1), (M.c j : ℂ) • (A.map (algebraMap ℝ ℂ) *ᵥ (z ^ (n + (j : ℕ)) • pBar))) =
        ∑ j : Fin s, (M.b j : ℂ) •
          (A.map (algebraMap ℝ ℂ) *ᵥ (z ^ (n + (j : ℕ)) • pBar) -
            G.map (algebraMap ℝ ℂ) *ᵥ (z ^ (n + (j : ℕ)) • pBar))) ↔
        z ^ n * (charPolyDAE M lam).eval z = 0 := by
    intro n
    change ((∑ j : Fin (s + 1), (M.c j : ℂ) • (AC *ᵥ (z ^ (n + (j : ℕ)) • pBar))) =
        ∑ j : Fin s, (M.b j : ℂ) •
          (AC *ᵥ (z ^ (n + (j : ℕ)) • pBar) - GC *ᵥ (z ^ (n + (j : ℕ)) • pBar))) ↔
      z ^ n * (charPolyDAE M lam).eval z = 0
    rw [hLHS n, hRHS n]
    constructor
    · intro heq
      have hsub : (z ^ n * aeval z (coeffPolyC M) -
          z ^ n * ((1 - lam) * aeval z (coeffPolyB M))) • v = 0 := by
        rw [sub_smul, heq, sub_self]
      rcases smul_eq_zero.mp hsub with hcoef | hv0
      · rw [eval_charPolyDAE]
        linear_combination hcoef
      · exact (hv_ne hv0).elim
    · intro hz
      have hcoef : z ^ n * aeval z (coeffPolyC M) =
          z ^ n * ((1 - lam) * aeval z (coeffPolyB M)) := by
        rw [eval_charPolyDAE] at hz
        linear_combination hz
      rw [hcoef]
  rw [forall_congr' hdiff]
  constructor
  · intro hforall
    have h0 := hforall 0
    rwa [pow_zero, one_mul] at h0
  · intro heval n
    rw [heval, mul_zero]

/-! ## Section 2: Polynomial Shift Recurrence Bounds and Invariant Subspace Induction -/

private def polyShift {V : Type*} [AddCommGroup V] [Module ℂ V]
    (P : ℂ[X]) (y : ℕ → V) (n : ℕ) : V :=
  P.sum fun k c ↦ c • y (n + k)

private theorem polyShift_eq_sum_range' {V : Type*} [AddCommGroup V] [Module ℂ V]
    (P : ℂ[X]) (y : ℕ → V) (n N : ℕ) (hN : P.natDegree < N) :
    polyShift P y n = ∑ k ∈ Finset.range N, P.coeff k • y (n + k) :=
  sum_over_range' P (fun k ↦ zero_smul ℂ (y (n + k))) N hN

private theorem polyShift_eq_sum_subset {V : Type*} [AddCommGroup V] [Module ℂ V]
    (P : ℂ[X]) (y : ℕ → V) (n : ℕ) {S : Finset ℕ} (hS : P.support ⊆ S) :
    polyShift P y n = ∑ k ∈ S, P.coeff k • y (n + k) :=
  sum_eq_of_subset (fun k c ↦ c • y (n + k)) (fun k ↦ zero_smul ℂ (y (n + k))) hS

private theorem polyShift_zero {V : Type*} [AddCommGroup V] [Module ℂ V] (y : ℕ → V) (n : ℕ) :
    polyShift (0 : ℂ[X]) y n = 0 := by
  rw [polyShift, sum_zero_index]

private theorem polyShift_C {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : ℂ) (y : ℕ → V) (n : ℕ) :
    polyShift (C c) y n = c • y n := by
  rw [polyShift, sum_C_index (zero_smul ℂ (y (n + 0))), add_zero]

private theorem polyShift_one {V : Type*} [AddCommGroup V] [Module ℂ V] (y : ℕ → V) (n : ℕ) :
    polyShift (1 : ℂ[X]) y n = y n := by
  rw [← C_1, polyShift_C, one_smul]

private theorem polyShift_X_sub_C {V : Type*} [AddCommGroup V] [Module ℂ V]
    (r : ℂ) (y : ℕ → V) (n : ℕ) :
    polyShift (X - C r) y n = y (n + 1) - r • y n := by
  have hdeg : (X - C r : ℂ[X]).natDegree < 2 := by
    calc (X - C r : ℂ[X]).natDegree ≤ max X.natDegree (C r).natDegree := natDegree_sub_le _ _
      _ ≤ 1 := max_le natDegree_X_le (by simp)
      _ < 2 := by omega
  rw [polyShift_eq_sum_range' (X - C r) y n 2 hdeg, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [coeff_sub, coeff_X, coeff_C, one_ne_zero, ↓reduceIte, zero_sub, one_smul, sub_zero,
    add_zero]
  rw [neg_smul, add_comm, ← sub_eq_add_neg]

private theorem polyShift_add {V : Type*} [AddCommGroup V] [Module ℂ V]
    (P Q : ℂ[X]) (y : ℕ → V) (n : ℕ) :
    polyShift (P + Q) y n = polyShift P y n + polyShift Q y n := by
  simp only [polyShift]
  exact sum_add_index P Q _ (fun k ↦ zero_smul ℂ (y (n + k))) (fun _ _ _ ↦ add_smul _ _ _)

private theorem polyShift_smul {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : ℂ) (P : ℂ[X]) (y : ℕ → V) (n : ℕ) :
    polyShift (c • P) y n = c • polyShift P y n := by
  simp only [polyShift]
  rw [sum_smul_index P c _ (fun k ↦ zero_smul ℂ (y (n + k))), Polynomial.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only
  rw [smul_smul]

private theorem polyShift_C_mul {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : ℂ) (Q : ℂ[X]) (y : ℕ → V) (n : ℕ) :
    polyShift (C c * Q) y n = c • polyShift Q y n := by
  rw [C_mul', polyShift_smul]

private theorem polyShift_X_mul {V : Type*} [AddCommGroup V] [Module ℂ V]
    (Q : ℂ[X]) (y : ℕ → V) (n : ℕ) :
    polyShift (X * Q) y n = polyShift Q y (n + 1) := by
  by_cases hQ0 : Q = 0
  · subst hQ0; rw [mul_zero, polyShift_zero, polyShift_zero]
  · have hXQ_deg : (X * Q).natDegree < Q.natDegree + 2 := by
      rw [natDegree_X_mul hQ0]
      omega
    rw [polyShift_eq_sum_range' (X * Q) y n (Q.natDegree + 2) hXQ_deg]
    rw [polyShift_eq_sum_range' Q y (n + 1) (Q.natDegree + 1) (Nat.lt_succ_self _)]
    rw [Finset.sum_range_succ', coeff_X_mul_zero, zero_smul, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeff_X_mul, add_assoc, add_comm k 1, ← add_assoc]

private theorem polyShift_mul {V : Type*} [AddCommGroup V] [Module ℂ V]
    (P Q : ℂ[X]) (y : ℕ → V) (n : ℕ) :
    polyShift (P * Q) y n = polyShift P (polyShift Q y) n := by
  induction P using Polynomial.induction_on generalizing n with
  | C a => rw [polyShift_C_mul, polyShift_C]
  | add P₁ P₂ ih₁ ih₂ => rw [add_mul, polyShift_add, polyShift_add, ih₁, ih₂]
  | monomial k a ih =>
    have hpow : C a * X ^ (k + 1) = X * (C a * X ^ k) := by ring
    rw [hpow, mul_assoc, polyShift_X_mul, ih, polyShift_X_mul]

private theorem polyShift_map_linear {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (T : V →ₗ[ℂ] W) (P : ℂ[X]) (y : ℕ → V) (n : ℕ) :
    T (polyShift P y n) = polyShift P (fun k ↦ T (y k)) n := by
  rw [polyShift_eq_sum_subset P y n Finset.Subset.rfl]
  rw [polyShift_eq_sum_subset P (fun k ↦ T (y k)) n Finset.Subset.rfl, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ map_smul T _ _

private theorem bounded_polyShift {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℂ V]
    (P : ℂ[X]) {y : ℕ → V} (hy : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖y n‖ ≤ C) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ n : ℕ, ‖polyShift P y n‖ ≤ C' := by
  rcases hy with ⟨C, hC0, hy⟩
  let M : ℝ := ∑ k ∈ P.support, ‖P.coeff k‖ * C
  refine ⟨M, Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) hC0, fun n ↦ ?_⟩
  rw [polyShift_eq_sum_subset P y n Finset.Subset.rfl]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hy (n + k)) (norm_nonneg _)

private theorem bounded_of_shift_sub_smul_bounded {V : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℂ V] {r : ℂ} (hr : ‖r‖ < 1) {v : ℕ → V} {B : ℝ} (_hB0 : 0 ≤ B)
    (hv : ∀ n : ℕ, ‖v (n + 1) - r • v n‖ ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖v n‖ ≤ C := by
  let M : ℝ := max ‖v 0‖ (B / (1 - ‖r‖))
  have hM0 : 0 ≤ M := le_max_of_le_left (norm_nonneg _)
  have h1r : 0 < 1 - ‖r‖ := sub_pos.mpr hr
  have hB_le : B ≤ (1 - ‖r‖) * M := by
    have hdiv : B / (1 - ‖r‖) ≤ M := le_max_right _ _
    exact (div_le_iff₀ h1r).mp hdiv |>.trans_eq (mul_comm _ _)
  refine ⟨M, hM0, fun n ↦ ?_⟩
  induction n with
  | zero => exact le_max_left _ _
  | succ k ih =>
    have heq : v (k + 1) = r • v k + (v (k + 1) - r • v k) := by abel
    have htri : ‖v (k + 1)‖ ≤ ‖r • v k‖ + ‖v (k + 1) - r • v k‖ := by
      conv_lhs => rw [heq]
      exact norm_add_le _ _
    calc ‖v (k + 1)‖ ≤ ‖r‖ * ‖v k‖ + ‖v (k + 1) - r • v k‖ := by simpa [norm_smul] using htri
      _ ≤ ‖r‖ * M + B := add_le_add (mul_le_mul_of_nonneg_left ih (norm_nonneg _)) (hv k)
      _ ≤ ‖r‖ * M + (1 - ‖r‖) * M := add_le_add le_rfl hB_le
      _ = M := by ring

private theorem bounded_of_polyShift_roots_lt_one {V : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℂ V] :
    ∀ (d : ℕ) (Q : ℂ[X]), Q ≠ 0 → Q.natDegree = d → (∀ z : ℂ, Q.eval z = 0 → ‖z‖ < 1) →
      ∀ (u : ℕ → V), (∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ‖polyShift Q u n‖ ≤ B) →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖u n‖ ≤ C
  | 0, Q, hQne, hQdeg, _, u, ⟨B, hB0, hu⟩ => by
    have hQeq : Q = C (Q.coeff 0) := eq_C_of_natDegree_eq_zero hQdeg
    have hc0 : Q.coeff 0 ≠ 0 := by
      intro h0
      apply hQne
      rw [hQeq, h0, C_0]
    have hnormc : 0 < ‖Q.coeff 0‖ := norm_pos_iff.mpr hc0
    refine ⟨B / ‖Q.coeff 0‖, div_nonneg hB0 hnormc.le, fun n ↦ ?_⟩
    have hun := hu n
    rw [hQeq, polyShift_C, norm_smul] at hun
    exact (le_div_iff₀' hnormc).mpr hun
  | d + 1, Q, hQne, hQdeg, hQroots, u, ⟨B, hB0, hu⟩ => by
    have hdeg_pos : 0 < Q.degree := by
      rw [degree_eq_natDegree hQne, hQdeg]
      exact WithBot.coe_lt_coe.mpr (Nat.succ_pos d)
    have hdeg_ne : Q.degree ≠ 0 := hdeg_pos.ne'
    obtain ⟨r, hr_root⟩ := IsAlgClosed.exists_root Q hdeg_ne
    have hr_lt : ‖r‖ < 1 := hQroots r hr_root
    obtain ⟨Q₁, hQmul⟩ := dvd_iff_isRoot.mpr hr_root
    have hQ₁ne : Q₁ ≠ 0 := fun h0 ↦ hQne (by rw [hQmul, h0, mul_zero])
    have hQ₁deg : Q₁.natDegree = d := by
      have hlin_mon : (X - C r).Monic := monic_X_sub_C r
      have hdeg_mul := congr_arg natDegree hQmul
      rw [hQdeg, hlin_mon.natDegree_mul' hQ₁ne, natDegree_X_sub_C] at hdeg_mul
      omega
    have hQ₁roots : ∀ z : ℂ, Q₁.eval z = 0 → ‖z‖ < 1 := fun z hz ↦
      hQroots z (by rw [hQmul, eval_mul, hz, mul_zero])
    let v : ℕ → V := polyShift Q₁ u
    have hv_step : ∀ n : ℕ, ‖v (n + 1) - r • v n‖ ≤ B := fun n ↦ by
      have hlin : polyShift (X - C r) v n = polyShift Q u n := by
        dsimp [v]; rw [← polyShift_mul, ← hQmul]
      rw [← polyShift_X_sub_C r v n, hlin]
      exact hu n
    have hv_bdd := bounded_of_shift_sub_smul_bounded hr_lt hB0 hv_step
    exact bounded_of_polyShift_roots_lt_one d Q₁ hQ₁ne hQ₁deg hQ₁roots u hv_bdd

private theorem bounded_of_polyShift_rootCondition {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] :
    ∀ (d : ℕ) (P : ℂ[X]), P ≠ 0 → P.natDegree = d →
      (∀ z : ℂ, P.eval z = 0 → ‖z‖ ≤ 1 ∧ (‖z‖ = 1 → P.derivative.eval z ≠ 0)) →
      ∀ (y : ℕ → V), (∀ n : ℕ, polyShift P y n = 0) →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖y n‖ ≤ C
  | d, P, hPne, hPdeg, hProot, y, hy => by
    induction d generalizing P y with
    | zero =>
      have hPeq : P = C (P.coeff 0) := eq_C_of_natDegree_eq_zero hPdeg
      have hc0 : P.coeff 0 ≠ 0 := by
        intro h0
        apply hPne
        rw [hPeq, h0, C_0]
      refine ⟨0, le_rfl, fun n ↦ ?_⟩
      have hyn := hy n
      rw [hPeq, polyShift_C, smul_eq_zero] at hyn
      rcases hyn with hc | hy0
      · exact (hc0 hc).elim
      · simp [hy0]
    | succ d ih =>
      by_cases hunit : ∃ r : ℂ, P.eval r = 0 ∧ ‖r‖ = 1
      · rcases hunit with ⟨r, hr_root, hr_norm⟩
        obtain ⟨Q, hPQ⟩ := dvd_iff_isRoot.mpr hr_root
        have hQne : Q ≠ 0 := fun h0 ↦ hPne (by rw [hPQ, h0, mul_zero])
        have hQdeg : Q.natDegree = d := by
          have hlin_mon : (X - C r).Monic := monic_X_sub_C r
          have hdeg_mul := congr_arg natDegree hPQ
          rw [hPdeg, hlin_mon.natDegree_mul' hQne, natDegree_X_sub_C] at hdeg_mul
          omega
        have hderiv : P.derivative = Q + (X - C r) * Q.derivative := by
          rw [hPQ, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
        have hQr_ne : Q.eval r ≠ 0 := by
          have hPd := (hProot r hr_root).2 hr_norm
          simpa [hderiv] using hPd
        have hQroot : ∀ z : ℂ, Q.eval z = 0 → ‖z‖ ≤ 1 ∧ (‖z‖ = 1 → Q.derivative.eval z ≠ 0) := by
          intro z hz
          have hPz : P.eval z = 0 := by rw [hPQ, eval_mul, hz, mul_zero]
          obtain ⟨hzle, hzd⟩ := hProot z hPz
          refine ⟨hzle, fun hz1 ↦ ?_⟩
          have hPd_nz := hzd hz1
          rw [hderiv, eval_add, eval_mul, eval_sub, eval_X, eval_C, hz, zero_add] at hPd_nz
          exact right_ne_zero_of_mul hPd_nz
        have hcop : IsCoprime (X - C r) Q := by
          rw [(irreducible_X_sub_C r).coprime_iff_not_dvd, dvd_iff_isRoot]
          exact hQr_ne
        rcases hcop with ⟨U, Vpoly, hbez⟩
        let zseq : ℕ → V := polyShift (X - C r) y
        have hz_rec : ∀ n : ℕ, polyShift Q zseq n = 0 := fun n ↦ by
          dsimp [zseq]; rw [← polyShift_mul, ← mul_comm (X - C r) Q, ← hPQ, hy n]
        have hz_bdd := ih Q hQne hQdeg hQroot zseq hz_rec
        have hUz_bdd := bounded_polyShift U hz_bdd
        let useq : ℕ → V := polyShift Q y
        have hu_rec : ∀ n : ℕ, useq (n + 1) = r • useq n := fun n ↦ by
          have h0 : polyShift (X - C r) useq n = 0 := by
            dsimp [useq]; rw [← polyShift_mul, ← hPQ, hy n]
          rw [polyShift_X_sub_C] at h0
          exact sub_eq_zero.mp h0
        have hu_pow : ∀ n : ℕ, useq n = (r ^ n) • useq 0 := fun n ↦ by
          induction n with
          | zero => simp
          | succ k ihk => rw [hu_rec k, ihk, smul_smul, pow_succ']
        have hu_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖useq n‖ ≤ C := by
          refine ⟨‖useq 0‖, norm_nonneg _, fun n ↦ ?_⟩
          rw [hu_pow n, norm_smul, norm_pow, hr_norm, one_pow, one_mul]
        have hVu_bdd := bounded_polyShift Vpoly hu_bdd
        rcases hUz_bdd with ⟨C₁, hC₁0, hC₁⟩
        rcases hVu_bdd with ⟨C₂, hC₂0, hC₂⟩
        refine ⟨C₁ + C₂, add_nonneg hC₁0 hC₂0, fun n ↦ ?_⟩
        have hy_eq : y n = polyShift U zseq n + polyShift Vpoly useq n := by
          calc y n = polyShift 1 y n := (polyShift_one y n).symm
            _ = polyShift (U * (X - C r) + Vpoly * Q) y n := by rw [hbez]
            _ = polyShift (U * (X - C r)) y n + polyShift (Vpoly * Q) y n :=
                polyShift_add _ _ y n
            _ = polyShift U zseq n + polyShift Vpoly useq n := by
                rw [polyShift_mul, polyShift_mul]
        rw [hy_eq]
        exact (norm_add_le _ _).trans (add_le_add (hC₁ n) (hC₂ n))
      · have hstrict : ∀ z : ℂ, P.eval z = 0 → ‖z‖ < 1 := by
          intro z hz
          have hle := (hProot z hz).1
          exact lt_of_le_of_ne hle fun h1 ↦ hunit ⟨z, hz, h1⟩
        exact bounded_of_polyShift_roots_lt_one (d + 1) P hPne hPdeg hstrict y
          ⟨0, le_rfl, fun n ↦ by rw [hy n, norm_zero]⟩

private theorem bounded_of_real_dahlquist_rec {s m : ℕ} (M : ImExMultistepCoeffs s)
    (hroot : LinearMultistep.SatisfiesDahlquistRootCondition (coeffPolyA M))
    {w : ℕ → EuclideanSpace ℝ (Fin m)}
    (hw : ∀ n : ℕ, ∑ j : Fin (s + 1), M.a j • w (n + j) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖w n‖ ≤ C := by
  let P : ℂ[X] := (coeffPolyA M).map (algebraMap ℝ ℂ)
  have hPne : P ≠ 0 := by
    intro h0
    have h2 : aeval (2 : ℂ) (coeffPolyA M) = 0 := by
      rw [← eval_map_algebraMap]
      change P.eval 2 = 0
      rw [h0, eval_zero]
    have hnorm := (hroot 2 h2).1
    norm_num at hnorm
  have hProot : ∀ z : ℂ, P.eval z = 0 → ‖z‖ ≤ 1 ∧ (‖z‖ = 1 → P.derivative.eval z ≠ 0) := by
    intro z hz
    change ((coeffPolyA M).map (algebraMap ℝ ℂ)).eval z = 0 at hz
    rw [eval_map_algebraMap] at hz
    obtain ⟨hz1, hzd⟩ := hroot z hz
    refine ⟨hz1, fun h1 ↦ ?_⟩
    change ((coeffPolyA M).map (algebraMap ℝ ℂ)).derivative.eval z ≠ 0
    rw [derivative_map, eval_map_algebraMap]
    exact hzd h1
  let wC : ℕ → (Fin m → ℂ) := fun n i ↦ ((w n i : ℝ) : ℂ)
  have hwC_rec : ∀ n : ℕ, polyShift P wC n = 0 := by
    intro n
    have hdeg : P.natDegree ≤ s := by
      change ((coeffPolyA M).map (algebraMap ℝ ℂ)).natDegree ≤ s
      refine natDegree_map_le.trans ?_
      rw [natDegree_le_iff_coeff_eq_zero]
      exact fun k hk ↦ coeff_coeffPolyA_of_gt M hk
    have hsum_range : polyShift P wC n =
        ∑ j ∈ Finset.range (s + 1), P.coeff j • wC (n + j) := by
      rw [polyShift]
      exact sum_over_range' P (fun _ ↦ by simp) (s + 1) (Nat.lt_succ_of_le hdeg)
    rw [hsum_range, ← Fin.sum_univ_eq_sum_range]
    ext i
    have hwn := congr_arg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) (hw n)
    have hwn_sum : ∑ j : Fin (s + 1), M.a j * w (n + (j : ℕ)) i = 0 := by
      simpa [Finset.sum_apply, PiLp.smul_apply] using hwn
    have hPcoeff : ∀ j : Fin (s + 1), P.coeff (j : ℕ) = (M.a j : ℂ) := fun j ↦ by
      simp [P, coeff_map]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hsumC : (∑ j : Fin (s + 1), P.coeff (j : ℕ) * wC (n + (j : ℕ)) i) =
        (((∑ j : Fin (s + 1), M.a j * w (n + (j : ℕ)) i : ℝ) : ℂ)) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hPcoeff j]
      simp [wC]
    rw [hsumC, hwn_sum, Complex.ofReal_zero]
  obtain ⟨C, hC0, hC⟩ :=
    bounded_of_polyShift_rootCondition P.natDegree P hPne rfl hProot wC hwC_rec
  refine ⟨Real.sqrt m * C, mul_nonneg (Real.sqrt_nonneg _) hC0, fun n ↦ ?_⟩
  have hsq : ‖w n‖ ^ 2 ≤ (Real.sqrt m * C) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ i : Fin m, ‖w n i‖ ^ 2 ≤ C ^ 2 := fun i ↦ by
      have hi_le : ‖wC n i‖ ≤ ‖wC n‖ := norm_le_pi_norm (wC n) i
      have hwi : ‖w n i‖ = ‖wC n i‖ := by
        simp [wC, Complex.norm_real]
      have hnorm_le : ‖w n i‖ ≤ C := by rw [hwi]; exact hi_le.trans (hC n)
      exact sq_le_sq' (by linarith [norm_nonneg (w n i)]) hnorm_le
    calc ∑ i : Fin m, ‖w n i‖ ^ 2 ≤ ∑ _i : Fin m, C ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (m : ℝ) * C ^ 2 := by simp
      _ = (Real.sqrt m * C) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  have hnn : 0 ≤ Real.sqrt m * C := mul_nonneg (Real.sqrt_nonneg _) hC0
  exact le_of_sq_le_sq hsq hnn

private noncomputable def daeOpPoly {s : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (M : ImExMultistepCoeffs s) (B : Module.End ℂ V) (y : ℕ → V) (n : ℕ) : V :=
  ∑ j : Fin (s + 1), (M.c j : ℂ) • y (n + j) -
    ∑ j : Fin s, (M.b j : ℂ) • (y (n + j) - B (y (n + j)))

private theorem daeOpPoly_map {s : ℕ} {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (M : ImExMultistepCoeffs s) (B₁ : Module.End ℂ V)
    (B₂ : Module.End ℂ W) (T : V →ₗ[ℂ] W) (hcomm : T ∘ₗ B₁ = B₂ ∘ₗ T) (y : ℕ → V) (n : ℕ) :
    T (daeOpPoly M B₁ y n) = daeOpPoly M B₂ (fun k ↦ T (y k)) n := by
  simp only [daeOpPoly, map_sub, map_sum, map_smul]
  congr 1; congr 1; ext j; congr 1
  have hT := congr_arg (fun f : V →ₗ[ℂ] W ↦ f (y (n + j))) hcomm
  dsimp only [LinearMap.comp_apply] at hT
  rw [hT]

private theorem daeOpPoly_smul_eigenvector {s : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (M : ImExMultistepCoeffs s) (B : Module.End ℂ V) {v₀ : V} {lam : ℂ} (hv₀ : B v₀ = lam • v₀)
    (α : ℕ → ℂ) (n : ℕ) :
    daeOpPoly M B (fun k ↦ α k • v₀) n = (polyShift (charPolyDAE M lam) α n) • v₀ := by
  have hdeg : (charPolyDAE M lam).natDegree ≤ s := by
    rw [natDegree_le_iff_coeff_eq_zero]
    exact fun k hk ↦ coeff_charPolyDAE_of_gt M lam hk
  have hpoly : polyShift (charPolyDAE M lam) α n =
      (∑ j : Fin (s + 1), (M.c j : ℂ) * α (n + j)) -
        ∑ j : Fin s, (M.b j : ℂ) * (α (n + j) - lam * α (n + j)) := by
    have hsum := polyShift_eq_sum_range' (charPolyDAE M lam) α n (s + 1) (Nat.lt_succ_of_le hdeg)
    rw [hsum, ← Fin.sum_univ_eq_sum_range, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, coeff_charPolyDAE_castSucc, coeff_charPolyDAE_self,
      smul_eq_mul]
    rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  rw [hpoly, sub_smul, Finset.sum_smul, Finset.sum_smul]
  simp only [daeOpPoly]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [smul_smul]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.map_smul, hv₀, smul_smul, ← sub_smul, smul_smul]
    congr 1; ring

private theorem bounded_of_daeOpPoly_invariant {s : ℕ} (M : ImExMultistepCoeffs s)
    (hcs : M.c (Fin.last s) ≠ 0) :
    ∀ (d : ℕ) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
      (B : Module.End ℂ V), Module.finrank ℂ V = d →
      (∀ lam : ℂ, B.HasEigenvalue lam → lam ∈ zeroStabilityRegion M) →
      ∀ (y : ℕ → V), (∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖daeOpPoly M B y n‖ ≤ C) →
        ∃ C' : ℝ, 0 ≤ C' ∧ ∀ n : ℕ, ‖y n‖ ≤ C'
  | 0, V, _, _, _, B, hdim, _, y, _ => by
    have : Subsingleton V := (Module.finrank_eq_zero_iff_of_free (R := ℂ) (M := V)).mp hdim
    exact ⟨0, le_rfl, fun n ↦ by rw [Subsingleton.elim (y n) 0, norm_zero]⟩
  | d + 1, V, _, _, _, B, hdim, hreg, y, ⟨C, hC0, hy⟩ => by
    have : Nontrivial V := Module.nontrivial_of_finrank_pos (by rw [hdim]; exact Nat.zero_lt_succ d)
    obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue B
    obtain ⟨v₀, hv₀_mem⟩ := hlam.exists_hasEigenvector
    have hv₀ : B v₀ = lam • v₀ := hv₀_mem.apply_eq_smul
    have hv₀_ne : v₀ ≠ 0 := hv₀_mem.2
    have hlam_mem : lam ∈ zeroStabilityRegion M := hreg lam hlam
    let W₀ : Submodule ℂ V := Submodule.span ℂ {v₀}
    have hW₀_inv : W₀ ≤ W₀.comap B := by
      intro x hx
      change B x ∈ W₀
      rw [Submodule.mem_span_singleton] at hx ⊢
      rcases hx with ⟨c, rfl⟩
      exact ⟨c * lam, by rw [map_smul, hv₀, smul_smul]⟩
    have : IsClosed (W₀ : Set V) := W₀.isClosed_of_finiteDimensional
    let Q := V ⧸ W₀
    let Bq : Module.End ℂ Q := W₀.mapQ W₀ B hW₀_inv
    have hdim_Q : Module.finrank ℂ Q = d := by
      have hadd := Submodule.finrank_quotient_add_finrank W₀
      have h1 : Module.finrank ℂ W₀ = 1 := finrank_span_singleton hv₀_ne
      change Module.finrank ℂ Q + Module.finrank ℂ W₀ = Module.finrank ℂ V at hadd
      omega
    have hreg_Q : ∀ μ : ℂ, Bq.HasEigenvalue μ → μ ∈ zeroStabilityRegion M := by
      intro μ hμ
      rw [Module.End.hasEigenvalue_iff_isRoot_charpoly] at hμ
      have hmul := LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W₀ B hW₀_inv
      have hroot : B.charpoly.IsRoot μ := by
        rw [Polynomial.IsRoot, hmul, eval_mul, (Polynomial.IsRoot.def.mp hμ), mul_zero]
      exact hreg μ ((Module.End.hasEigenvalue_iff_isRoot_charpoly B μ).mpr hroot)
    let yQ : ℕ → Q := fun n ↦ W₀.mkQ (y n)
    have hcomm_mkQ : W₀.mkQ ∘ₗ B = Bq ∘ₗ W₀.mkQ := by
      ext x; rfl
    have hyQ_bdd : ∃ Cq : ℝ, 0 ≤ Cq ∧ ∀ n : ℕ, ‖daeOpPoly M Bq yQ n‖ ≤ Cq := by
      refine ⟨C, hC0, fun n ↦ ?_⟩
      have heq : daeOpPoly M Bq yQ n = W₀.mkQ (daeOpPoly M B y n) :=
        (daeOpPoly_map M B Bq W₀.mkQ hcomm_mkQ y n).symm
      rw [heq]
      exact (Submodule.Quotient.norm_mk_le W₀ (daeOpPoly M B y n)).trans (hy n)
    obtain ⟨Cq, hCq0, hCq⟩ :=
      bounded_of_daeOpPoly_invariant M hcs d Q Bq hdim_Q hreg_Q yQ hyQ_bdd
    obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective W₀.mkQ
      (LinearMap.range_eq_top.mpr W₀.mkQ_surjective)
    let σc : Q →L[ℂ] V := σ.toContinuousLinearMap
    let z : ℕ → V := fun n ↦ σc (yQ n)
    have hz_bdd : ∃ Cz : ℝ, 0 ≤ Cz ∧ ∀ n : ℕ, ‖z n‖ ≤ Cz := by
      refine ⟨‖σc‖ * Cq, mul_nonneg (norm_nonneg σc) hCq0, fun n ↦ ?_⟩
      exact (σc.le_opNorm (yQ n)).trans (mul_le_mul_of_nonneg_left (hCq n) (norm_nonneg σc))
    rcases hz_bdd with ⟨Cz, hCz0, hCz⟩
    have hdiff_mem : ∀ n : ℕ, y n - z n ∈ W₀ := fun n ↦ by
      rw [← Submodule.Quotient.mk_eq_zero W₀, Submodule.Quotient.mk_sub]
      change W₀.mkQ (y n) - W₀.mkQ (σ (W₀.mkQ (y n))) = 0
      have hσ_id := congr_arg (fun f : Q →ₗ[ℂ] Q ↦ f (W₀.mkQ (y n))) hσ
      dsimp only [LinearMap.comp_apply, LinearMap.id_apply] at hσ_id
      rw [hσ_id, sub_self]
    let α : ℕ → ℂ := fun n ↦ Classical.choose (Submodule.mem_span_singleton.mp (hdiff_mem n))
    have hα_eq : ∀ n : ℕ, y n = z n + α n • v₀ := fun n ↦ by
      have hspec : α n • v₀ = y n - z n :=
        Classical.choose_spec (Submodule.mem_span_singleton.mp (hdiff_mem n))
      rw [hspec]; abel
    have hDz_bdd : ∃ Cdz : ℝ, 0 ≤ Cdz ∧ ∀ n : ℕ, ‖daeOpPoly M B z n‖ ≤ Cdz := by
      let Bc : V →L[ℂ] V := LinearMap.toContinuousLinearMap B
      let D : ℝ := (∑ j : Fin (s + 1), ‖(M.c j : ℂ)‖ * Cz) +
        ∑ j : Fin s, ‖(M.b j : ℂ)‖ * (Cz + ‖Bc‖ * Cz)
      refine ⟨D, add_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) hCz0)
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _)
          (add_nonneg hCz0 (mul_nonneg (norm_nonneg _) hCz0))), fun n ↦ ?_⟩
      dsimp only [daeOpPoly]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hCz (n + j)) (norm_nonneg _)
      · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [norm_smul]
        refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hCz _) ?_))
          (norm_nonneg _)
        change ‖Bc (z (n + j))‖ ≤ ‖Bc‖ * Cz
        exact (Bc.le_opNorm (z (n + j))).trans (mul_le_mul_of_nonneg_left (hCz _) (norm_nonneg _))
    rcases hDz_bdd with ⟨Cdz, hCdz0, hCdz⟩
    have hα_rec_eq : ∀ n : ℕ,
        (polyShift (charPolyDAE M lam) α n) • v₀ = daeOpPoly M B y n - daeOpPoly M B z n := by
      intro n
      have hdecomp : y = fun k ↦ z k + α k • v₀ := funext hα_eq
      rw [← daeOpPoly_smul_eigenvector M B hv₀ α n]
      conv_rhs => rw [hdecomp]
      simp only [daeOpPoly, smul_add, map_add, add_sub_add_comm, Finset.sum_add_distrib]
      abel
    have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
    have hα_poly_bdd :
        ∃ Cα : ℝ, 0 ≤ Cα ∧ ∀ n : ℕ, ‖polyShift (charPolyDAE M lam) α n‖ ≤ Cα := by
      refine ⟨(C + Cdz) / ‖v₀‖, div_nonneg (add_nonneg hC0 hCdz0) hv₀_pos.le, fun n ↦ ?_⟩
      have hnorm : ‖(polyShift (charPolyDAE M lam) α n) • v₀‖ ≤ C + Cdz := by
        rw [hα_rec_eq n]
        exact (norm_sub_le _ _).trans (add_le_add (hy n) (hCdz n))
      rw [norm_smul] at hnorm
      exact (le_div_iff₀ hv₀_pos).mpr hnorm
    have hchar_ne : charPolyDAE M lam ≠ 0 := by
      intro h0
      have hc := coeff_charPolyDAE_self M lam
      rw [h0, coeff_zero] at hc
      exact hcs (Complex.ofReal_eq_zero.mp hc.symm)
    have hchar_roots : ∀ r : ℂ, (charPolyDAE M lam).eval r = 0 → ‖r‖ < 1 :=
      (mem_zeroStabilityRegion_iff.mp hlam_mem)
    obtain ⟨Cα, hCα0, hCα⟩ := bounded_of_polyShift_roots_lt_one (charPolyDAE M lam).natDegree
      (charPolyDAE M lam) hchar_ne rfl hchar_roots α hα_poly_bdd
    refine ⟨Cz + Cα * ‖v₀‖, add_nonneg hCz0 (mul_nonneg hCα0 (norm_nonneg _)), fun n ↦ ?_⟩
    rw [hα_eq n]
    refine (norm_add_le _ _).trans (add_le_add (hCz n) ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hCα n) (norm_nonneg _)

/-- **Sufficient Conditions for Zero-Stability of Linearly Implicit Index-1 DAEs**:
if `c_s ≠ 0`, `A` is invertible, `coeffPolyA M` satisfies the Dahlquist root condition, and every
generalized eigenvalue `lam` of `(A, G)` lies in `zeroStabilityRegion M`, then every coupled
`Δt = 0` trajectory `(w, p)` of `IsZeroStabilityTrajectory M A G w p` is uniformly bounded in
`EuclideanSpace ℝ (Fin m)`. -/
theorem zeroStability_of_rootCondition_and_mem_region {s m : ℕ}
    (M : ImExMultistepCoeffs s) (A G : Matrix (Fin m) (Fin m) ℝ)
    (hcs : M.c (Fin.last s) ≠ 0) (hA : IsUnit A)
    (hroot : LinearMultistep.SatisfiesDahlquistRootCondition (coeffPolyA M))
    (hreg : ∀ (pBar : Fin m → ℂ) (lam : ℂ),
      IsMatrixGenEigenpair A G pBar lam → lam ∈ zeroStabilityRegion M)
    {w p : ℕ → EuclideanSpace ℝ (Fin m)}
    (htraj : IsZeroStabilityTrajectory M A G w p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖w n‖ ≤ C ∧ ‖p n‖ ≤ C := by
  rw [isZeroStabilityTrajectory_iff] at htraj
  rcases htraj with ⟨hw_rec, hp_rec⟩
  obtain ⟨Cw, hCw0, hCw⟩ := bounded_of_real_dahlquist_rec M hroot hw_rec
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  let L : Matrix (Fin m) (Fin m) ℝ := A⁻¹ * G
  let LC : Matrix (Fin m) (Fin m) ℂ := L.map (algebraMap ℝ ℂ)
  let Bop : Module.End ℂ (Fin m → ℂ) := Matrix.toLin' LC
  have hBop_reg : ∀ lam : ℂ, Bop.HasEigenvalue lam → lam ∈ zeroStabilityRegion M := by
    intro lam hlam
    obtain ⟨pBar, hpBar_mem⟩ := hlam.exists_hasEigenvector
    have hpBar_eq : LC *ᵥ pBar = lam • pBar := by
      simpa [Bop] using hpBar_mem.apply_eq_smul
    have hpBar_ne : pBar ≠ 0 := hpBar_mem.2
    let AC : Matrix (Fin m) (Fin m) ℂ := A.map (algebraMap ℝ ℂ)
    let GC : Matrix (Fin m) (Fin m) ℂ := G.map (algebraMap ℝ ℂ)
    have hAC_mul : AC * LC = GC := by
      change (algebraMap ℝ ℂ).mapMatrix A * (algebraMap ℝ ℂ).mapMatrix (A⁻¹ * G) =
        (algebraMap ℝ ℂ).mapMatrix G
      rw [← map_mul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hAdet, Matrix.one_mul]
    have hAG : lam • (AC *ᵥ pBar) = GC *ᵥ pBar := by
      calc lam • (AC *ᵥ pBar) = AC *ᵥ (lam • pBar) := (Matrix.mulVec_smul AC lam pBar).symm
        _ = AC *ᵥ (LC *ᵥ pBar) := by rw [hpBar_eq]
        _ = (AC * LC) *ᵥ pBar := Matrix.mulVec_mulVec pBar AC LC
        _ = GC *ᵥ pBar := by rw [hAC_mul]
    have hAC_ne : AC *ᵥ pBar ≠ 0 := by
      intro hzero
      have hmul : A⁻¹.map (algebraMap ℝ ℂ) * AC = 1 := by
        change (algebraMap ℝ ℂ).mapMatrix A⁻¹ * (algebraMap ℝ ℂ).mapMatrix A = 1
        rw [← map_mul, Matrix.nonsing_inv_mul A hAdet, map_one]
      have hp0 : pBar = 0 := by
        calc pBar = (1 : Matrix (Fin m) (Fin m) ℂ) *ᵥ pBar := (Matrix.one_mulVec pBar).symm
          _ = (A⁻¹.map (algebraMap ℝ ℂ) * AC) *ᵥ pBar := by rw [hmul]
          _ = A⁻¹.map (algebraMap ℝ ℂ) *ᵥ (AC *ᵥ pBar) := (Matrix.mulVec_mulVec pBar _ _).symm
          _ = 0 := by rw [hzero, Matrix.mulVec_zero]
      exact hpBar_ne hp0
    exact hreg pBar lam (isMatrixGenEigenpair_iff.mpr ⟨hAG, hAC_ne⟩)
  let pC : ℕ → (Fin m → ℂ) := fun n i ↦ ((p n i : ℝ) : ℂ)
  let fReal : ℕ → (Fin m → ℝ) := fun n ↦ ∑ j : Fin s, M.b j • (A⁻¹ *ᵥ (w (n + j)).ofLp)
  let fC : ℕ → (Fin m → ℂ) := fun n i ↦ ((fReal n i : ℝ) : ℂ)
  have hrec_real : ∀ n : ℕ,
      ∑ j : Fin (s + 1), M.c j • (p (n + j)).ofLp -
        ∑ j : Fin s, M.b j • ((p (n + j)).ofLp - L *ᵥ (p (n + j)).ofLp) = fReal n := by
    intro n
    have hp_n := congr_arg (fun v : Fin m → ℝ ↦ A⁻¹ *ᵥ v) (hp_rec n)
    have hmul_sum : ∀ {k : ℕ} (u : Fin k → (Fin m → ℝ)),
        A⁻¹ *ᵥ (∑ j : Fin k, u j) = ∑ j : Fin k, A⁻¹ *ᵥ u j := by
      intro k u
      change A⁻¹.mulVecLin (∑ j : Fin k, u j) = ∑ j : Fin k, A⁻¹.mulVecLin (u j)
      exact map_sum A⁻¹.mulVecLin u Finset.univ
    have hinv_A : ∀ v : Fin m → ℝ, A⁻¹ *ᵥ (A *ᵥ v) = v := fun v ↦ by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hAdet, Matrix.one_mulVec]
    have hinv_G : ∀ v : Fin m → ℝ, A⁻¹ *ᵥ (G *ᵥ v) = L *ᵥ v := fun v ↦ by
      rw [Matrix.mulVec_mulVec]
    rw [hmul_sum, hmul_sum] at hp_n
    have hLhs : (∑ j : Fin (s + 1), A⁻¹ *ᵥ (M.c j • (A *ᵥ (p (n + j)).ofLp))) =
        ∑ j : Fin (s + 1), M.c j • (p (n + j)).ofLp := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mulVec_smul, hinv_A]
    have hRhs : (∑ j : Fin s, A⁻¹ *ᵥ (M.b j •
          (A *ᵥ (p (n + j)).ofLp - G *ᵥ (p (n + j)).ofLp + (w (n + j)).ofLp))) =
        (∑ j : Fin s, M.b j • ((p (n + j)).ofLp - L *ᵥ (p (n + j)).ofLp)) + fReal n := by
      calc ∑ j : Fin s, A⁻¹ *ᵥ (M.b j •
              (A *ᵥ (p (n + j)).ofLp - G *ᵥ (p (n + j)).ofLp + (w (n + j)).ofLp))
          = ∑ j : Fin s, (M.b j • ((p (n + j)).ofLp - L *ᵥ (p (n + j)).ofLp) +
              M.b j • (A⁻¹ *ᵥ (w (n + j)).ofLp)) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_sub, hinv_A, hinv_G,
                smul_add]
        _ = _ := Finset.sum_add_distrib
    rw [hLhs, hRhs] at hp_n
    rw [hp_n]; abel
  have hrec_C : ∀ n : ℕ, daeOpPoly M Bop pC n = fC n := by
    intro n
    ext i
    have hi := congr_arg (fun v : Fin m → ℝ ↦ v i) (hrec_real n)
    have hLC_apply : ∀ (u : Fin m → ℝ) (k : Fin m),
        (Bop (fun r ↦ (u r : ℂ))) k = (((L *ᵥ u) k : ℝ) : ℂ) := fun u k ↦ by
      change (LC *ᵥ (fun r ↦ (u r : ℂ))) k = (((L *ᵥ u) k : ℝ) : ℂ)
      simp only [LC, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap]
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Complex.ofReal_mul]
    simp only [daeOpPoly, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hBop_pC : ∀ j : Fin s, Bop (pC (n + j)) i = (((L *ᵥ (p (n + j)).ofLp) i : ℝ) : ℂ) :=
      fun j ↦ hLC_apply (p (n + j)).ofLp i
    simp_rw [hBop_pC]
    have hcast :
        (∑ x : Fin (s + 1), (M.c x : ℂ) * pC (n + x) i) -
          ∑ x : Fin s, (M.b x : ℂ) * (pC (n + x) i - ((L *ᵥ (p (n + x)).ofLp) i : ℂ)) =
        (((∑ x : Fin (s + 1), M.c x * (p (n + x)).ofLp i -
          ∑ x : Fin s, M.b x * ((p (n + x)).ofLp i - (L *ᵥ (p (n + x)).ofLp) i) : ℝ) : ℂ)) := by
      rw [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Complex.ofReal_mul]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Complex.ofReal_mul, Complex.ofReal_sub]
    rw [hcast]
    have hhi : (∑ x : Fin (s + 1), M.c x * (p (n + x)).ofLp i -
          ∑ x : Fin s, M.b x * ((p (n + x)).ofLp i - (L *ᵥ (p (n + x)).ofLp) i)) = fReal n i := by
      simpa [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hi
    rw [hhi]
  have hfC_bdd : ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ n : ℕ, ‖daeOpPoly M Bop pC n‖ ≤ Cf := by
    let AinvOp : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := A⁻¹.mulVecLin.toContinuousLinearMap
    let toPi : EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → ℝ) :=
      (EuclideanSpace.equiv (Fin m) ℝ).toContinuousLinearMap
    let Cf : ℝ := ∑ j : Fin s, |M.b j| * (‖AinvOp‖ * (‖toPi‖ * Cw))
    refine ⟨Cf, Finset.sum_nonneg fun _ _ ↦ by positivity, fun n ↦ ?_⟩
    rw [hrec_C n, pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    intro i
    have hfi : ‖fC n i‖ = ‖fReal n i‖ := by simp [fC, Complex.norm_real]
    rw [hfi]
    have hf_le : ‖fReal n‖ ≤ Cf := by
      dsimp only [fReal]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have h1 : A⁻¹ *ᵥ (w (n + j)).ofLp = AinvOp (toPi (w (n + j))) := rfl
      rw [h1]
      exact (AinvOp.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((toPi.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hCw _) (norm_nonneg _)))
        (norm_nonneg _))
    exact (norm_le_pi_norm (fReal n) i).trans hf_le
  obtain ⟨CpC, hCpC0, hCpC⟩ := bounded_of_daeOpPoly_invariant M hcs
    (Module.finrank ℂ (Fin m → ℂ)) (Fin m → ℂ) Bop rfl hBop_reg pC hfC_bdd
  let Cp : ℝ := Real.sqrt m * CpC
  have hCp0 : 0 ≤ Cp := mul_nonneg (Real.sqrt_nonneg _) hCpC0
  have hCp : ∀ n : ℕ, ‖p n‖ ≤ Cp := fun n ↦ by
    have hsq : ‖p n‖ ^ 2 ≤ Cp ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hcoord : ∀ i : Fin m, ‖p n i‖ ^ 2 ≤ CpC ^ 2 := fun i ↦ by
        have hi_le : ‖pC n i‖ ≤ ‖pC n‖ := norm_le_pi_norm (pC n) i
        have hpi : ‖p n i‖ = ‖pC n i‖ := by simp [pC, Complex.norm_real]
        have hnorm_le : ‖p n i‖ ≤ CpC := by rw [hpi]; exact hi_le.trans (hCpC n)
        exact sq_le_sq' (by linarith [norm_nonneg (p n i)]) hnorm_le
      calc ∑ i : Fin m, ‖p n i‖ ^ 2 ≤ ∑ _i : Fin m, CpC ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hcoord i
        _ = (m : ℝ) * CpC ^ 2 := by simp
        _ = Cp ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    exact le_of_sq_le_sq hsq hCp0
  exact ⟨max Cw Cp, le_max_of_le_left hCw0, fun n ↦
    ⟨(hCw n).trans (le_max_left _ _), (hCp n).trans (le_max_right _ _)⟩⟩

/-! ## Section 3: Counterexample and Degeneracy for the Literal `j = 1` Summation Index -/

/-- Counterexample demonstrating that under the literal `j = 1` lower summation index in
`IsLiteralZeroS2Trajectory`, `sbdf2Coeffs` with `A = I`, `G = (1 / 4) I`, `w_n = 0`, and
`p_n = (3 / 2)^n` satisfies invertibility, the Dahlquist root condition, and eigenvalue
containment in `zeroStabilityRegion sbdf2Coeffs` yet produces an unbounded algebraic trajectory.
-/
theorem exists_unbounded_literalZeroS2_sbdf2 :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)]]
    let G : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 / 4 : ℝ)]]
    let w : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let p : ℕ → EuclideanSpace ℝ (Fin 1) := fun n ↦ WithLp.toLp 2 ![(3 / 2 : ℝ) ^ n]
    A.PosDef ∧ G.PosDef ∧
      sbdf2Coeffs.c (Fin.last 2) ≠ 0 ∧
      LinearMultistep.SatisfiesDahlquistRootCondition (coeffPolyA sbdf2Coeffs) ∧
      (∀ (pBar : Fin 1 → ℂ) (lam : ℂ),
        IsMatrixGenEigenpair A G pBar lam → lam ∈ zeroStabilityRegion sbdf2Coeffs) ∧
      IsLiteralZeroS2Trajectory sbdf2Coeffs A G w p ∧
      ¬ ∃ C : ℝ, ∀ n : ℕ, ‖p n‖ ≤ C := by
  dsimp only
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)]]
  let G : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 / 4 : ℝ)]]
  let w : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let p : ℕ → EuclideanSpace ℝ (Fin 1) := fun n ↦ WithLp.toLp 2 ![(3 / 2 : ℝ) ^ n]
  have hApos : A.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (by ext i j; fin_cases i; fin_cases j; simp [A])
      fun x hx ↦ ?_
    have hx0 : x 0 ≠ 0 := fun h ↦ hx (by ext i; fin_cases i; exact h)
    simp [A, Matrix.mulVec, dotProduct, mul_self_pos.mpr hx0]
  have hGpos : G.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (by ext i j; fin_cases i; fin_cases j; simp [G])
      fun x hx ↦ ?_
    have hx0 : x 0 ≠ 0 := fun h ↦ hx (by ext i; fin_cases i; exact h)
    simp only [G, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.isValue, star_trivial,
      Matrix.of_apply, Matrix.cons_val_fin_one]
    have hxsq : 0 < x 0 * x 0 := mul_self_pos.mpr hx0
    nlinarith
  have hc2 : sbdf2Coeffs.c (Fin.last 2) ≠ 0 := by
    rw [show Fin.last 2 = (2 : Fin 3) from rfl, sbdf2Coeffs_c_2]; norm_num
  have hreg : ∀ (pBar : Fin 1 → ℂ) (lam : ℂ),
      IsMatrixGenEigenpair A G pBar lam → lam ∈ zeroStabilityRegion sbdf2Coeffs := by
    intro pBar lam heig
    rw [isMatrixGenEigenpair_iff] at heig
    rcases heig with ⟨hAG, hAne⟩
    have h0 := congr_fun hAG 0
    have hAne0 : pBar 0 ≠ 0 := by
      intro hp0
      apply hAne
      ext i; fin_cases i
      simp [A, Matrix.mulVec, dotProduct, hp0]
    have hlam : lam = 1 / 4 := by
      simp only [A, G, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
        Fin.isValue, Matrix.map_apply, Complex.coe_algebraMap, Matrix.of_apply,
        Matrix.cons_val_fin_one, Complex.ofReal_one, one_mul] at h0
      push_cast at h0
      exact mul_right_cancel₀ hAne0 (by linear_combination h0)
    rw [hlam, mem_zeroStabilityRegion_iff]
    intro z hz
    rw [eval_charPolyDAE, aeval_coeffPolyC, aeval_coeffPolyB, Fin.sum_univ_three,
      Fin.sum_univ_two] at hz
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, sbdf2Coeffs_c_0,
      sbdf2Coeffs_c_1, sbdf2Coeffs_c_2, sbdf2Coeffs_b_0, sbdf2Coeffs_b_1, pow_zero, pow_one] at hz
    push_cast at hz
    have hpoly : z ^ 2 - (3 / 2 : ℂ) * z + 3 / 4 = 0 := by linear_combination hz
    have hsq : (z - 3 / 4) ^ 2 = -(3 / 16 : ℂ) := by linear_combination hpoly
    have hre := congr_arg Complex.re hsq
    have him := congr_arg Complex.im hsq
    simp only [sq, Complex.sub_re, Complex.mul_re, Complex.sub_im, Complex.mul_im,
      Complex.neg_re, Complex.neg_im] at hre him
    norm_num at hre him
    have him0 : z.im ≠ 0 := by
      intro hz0
      rw [hz0, mul_zero, sub_zero] at hre
      nlinarith [sq_nonneg (z.re - 3 / 4)]
    have hzre : z.re = 3 / 4 := by
      have hmul : z.im * (2 * z.re - 3 / 2) = 0 := by linarith
      linarith [(mul_eq_zero.mp hmul).resolve_left him0]
    have hnormsq_z : z.re ^ 2 + z.im ^ 2 = 3 / 4 := by
      rw [hzre] at hre ⊢; linarith
    have hnorm2 : ‖z‖ ^ 2 < 1 := by
      rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg z), Complex.normSq_apply]
      nlinarith
    nlinarith [norm_nonneg z]
  have hlit : IsLiteralZeroS2Trajectory sbdf2Coeffs A G w p := by
    rw [isLiteralZeroS2Trajectory_iff]
    refine ⟨fun n ↦ by simp [w], fun n ↦ ?_⟩
    rw [Fin.sum_univ_three, Fin.sum_univ_two]
    ext i; fin_cases i
    simp [A, G, w, p, pow_succ]
    ring
  have hunbdd : ¬ ∃ C : ℝ, ∀ n : ℕ, ‖p n‖ ≤ C := by
    rintro ⟨C, hC⟩
    have hnorm : ∀ n : ℕ, ‖p n‖ = (3 / 2 : ℝ) ^ n := fun n ↦ by
      have hsq : ‖p n‖ ^ 2 = ((3 / 2 : ℝ) ^ n) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
        simp [p]
      have h0 : 0 ≤ (3 / 2 : ℝ) ^ n := by positivity
      have hn : 0 ≤ ‖p n‖ := norm_nonneg _
      nlinarith [sq_nonneg (‖p n‖ - (3 / 2 : ℝ) ^ n)]
    obtain ⟨n, hn⟩ := (tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1 : ℝ) < 3 / 2)).eventually_gt_atTop C |>.exists
    exact not_le_of_gt hn (hnorm n ▸ hC n)
  exact ⟨hApos, hGpos, hc2, satisfiesDahlquistRootCondition_coeffPolyA_sbdf2, hreg, hlit, hunbdd⟩

/-- Degeneracy of the literal `j = 1` lower summation index for `sbdf1Coeffs` (`s = 1`): the
explicit extrapolation sum over `1 ≤ j < 1` is empty, reducing the algebraic constraint recurrence
to `A p_{n+1} = 0` regardless of `G` and `w_n`. -/
theorem isLiteralZeroS2Trajectory_sbdf1_iff {m : ℕ}
    (A G : Matrix (Fin m) (Fin m) ℝ) (w p : ℕ → EuclideanSpace ℝ (Fin m)) :
    IsLiteralZeroS2Trajectory sbdf1Coeffs A G w p ↔
      (∀ n : ℕ, w (n + 1) - w n = 0) ∧
        (∀ n : ℕ, A *ᵥ (p (n + 1)).ofLp = 0) := by
  rw [isLiteralZeroS2Trajectory_iff]
  refine and_congr (forall_congr' fun n ↦ ?_) (forall_congr' fun n ↦ ?_)
  · rw [Fin.sum_univ_two]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, sbdf1Coeffs_a_0, sbdf1Coeffs_a_1,
      neg_one_smul, one_smul, add_zero]
    rw [add_comm, sub_eq_add_neg]
  · rw [Fin.sum_univ_two, Fin.sum_univ_one]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, sbdf1Coeffs_c_0, sbdf1Coeffs_c_1,
      zero_smul, one_smul, zero_add, add_zero, ↓reduceIte]

/-! ## Section 4: Exact Real Zero-Stability Intervals for SBDF1, SBDF2, and SBDF3 -/

private theorem sbdf1_charPoly_eval (lam z : ℂ) :
    (charPolyDAE sbdf1Coeffs lam).eval z = z - (1 - lam) := by
  rw [eval_charPolyDAE, aeval_coeffPolyC, aeval_coeffPolyB, Fin.sum_univ_two, Fin.sum_univ_one]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, sbdf1Coeffs_c_0, sbdf1Coeffs_c_1,
    sbdf1Coeffs_b_0, pow_zero, pow_one, Complex.ofReal_zero, Complex.ofReal_one]
  ring

/-- Real slice of `zeroStabilityRegion sbdf1Coeffs`: `(μ : ℂ) ∈ 𝒟(SBDF1) ↔ μ ∈ (0, 2)`. -/
theorem mem_zeroStabilityRegion_sbdf1_real_iff (μ : ℝ) :
    (μ : ℂ) ∈ zeroStabilityRegion sbdf1Coeffs ↔ μ ∈ Set.Ioo (0 : ℝ) 2 := by
  rw [mem_zeroStabilityRegion_iff, Set.mem_Ioo]
  simp_rw [sbdf1_charPoly_eval]
  constructor
  · intro h
    have hz : ‖((1 - μ : ℝ) : ℂ)‖ < 1 := h ((1 - μ : ℝ) : ℂ) (by push_cast; ring)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt] at hz
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h2⟩ z hz
    have hz_eq : z = ((1 - μ : ℝ) : ℂ) := by push_cast; linear_combination hz
    rw [hz_eq, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith, by linarith⟩

/-- Every generalized eigenvalue `μ ∈ (0, 1]` of `A⁻¹ G` lies inside `zeroStabilityRegion`
for `SBDF1`. -/
theorem Ioc_zero_one_subset_zeroStabilityRegion_sbdf1 :
    ∀ μ ∈ Set.Ioc (0 : ℝ) 1, (μ : ℂ) ∈ zeroStabilityRegion sbdf1Coeffs := fun μ hμ ↦
  (mem_zeroStabilityRegion_sbdf1_real_iff μ).mpr ⟨hμ.1, hμ.2.trans_lt one_lt_two⟩

private theorem sbdf2_charPoly_eval (lam z : ℂ) :
    (charPolyDAE sbdf2Coeffs lam).eval z = z ^ 2 - 2 * (1 - lam) * z + (1 - lam) := by
  rw [eval_charPolyDAE, aeval_coeffPolyC, aeval_coeffPolyB, Fin.sum_univ_three,
    Fin.sum_univ_two]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, sbdf2Coeffs_c_0,
    sbdf2Coeffs_c_1, sbdf2Coeffs_c_2, sbdf2Coeffs_b_0, sbdf2Coeffs_b_1]
  push_cast
  ring

private lemma real_quadratic_roots_norm_lt_one {b c : ℝ} :
    (∀ z : ℂ, z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0 → ‖z‖ < 1) ↔
      |b| < 1 + c ∧ c < 1 := by
  let P : ℂ[X] := X ^ 2 + C (b : ℂ) * X + C (c : ℂ)
  have hP_eval : ∀ z : ℂ, P.eval z = z ^ 2 + (b : ℂ) * z + (c : ℂ) := fun z ↦ by
    simp [P]
  have hP_splits : P.Splits := IsAlgClosed.splits P
  have hP_monic : P.Monic := by
    have hdeg1 : (C (b : ℂ) * X + C (c : ℂ)).degree < (X ^ 2 : ℂ[X]).degree := by
      compute_degree!
    have heq : P = X ^ 2 + (C (b : ℂ) * X + C (c : ℂ)) := by simp [P, add_assoc]
    rw [heq]
    exact (monic_X_pow 2).add_of_left hdeg1
  have hP_deg : P.natDegree = 2 := by
    have heq : P = X ^ 2 + (C (b : ℂ) * X + C (c : ℂ)) := by simp [P, add_assoc]
    rw [heq]; compute_degree!
  have hcard : P.roots.card = 2 := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hP_splits, hP_deg]
  obtain ⟨r₁, r₂, hroots⟩ := Multiset.card_eq_two.mp hcard
  have hprod : P = (X - C r₁) * (X - C r₂) := by
    have hs := hP_splits.eq_prod_roots_of_monic hP_monic
    rw [hroots] at hs
    simpa [Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, mul_one] using hs
  have hprod_expand : (X - C r₁) * (X - C r₂) = X ^ 2 + C (-(r₁ + r₂)) * X + C (r₁ * r₂) := by
    simp only [C_neg, C_add, C_mul]; ring
  have hvieta_sum : r₁ + r₂ = -(b : ℂ) := by
    have h1 := congr_arg (fun q : ℂ[X] ↦ q.coeff 1) (hprod.trans hprod_expand)
    simp only [P, coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_C] at h1
    norm_num at h1
    rw [h1]; ring
  have hvieta_prod : r₁ * r₂ = (c : ℂ) := by
    have h0 := congr_arg (fun q : ℂ[X] ↦ q.coeff 0) (hprod.trans hprod_expand)
    simp only [P, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X_zero, mul_zero, coeff_C] at h0
    norm_num at h0
    exact h0.symm
  have hroots_iff : (∀ z : ℂ, z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0 → ‖z‖ < 1) ↔
      ‖r₁‖ < 1 ∧ ‖r₂‖ < 1 := by
    constructor
    · intro h
      refine ⟨h r₁ ?_, h r₂ ?_⟩
      · rw [← hP_eval r₁, hprod]; simp
      · rw [← hP_eval r₂, hprod]; simp
    · rintro ⟨hr₁, hr₂⟩ z hz
      rw [← hP_eval z, hprod, eval_mul, mul_eq_zero, eval_sub, eval_sub, eval_X, eval_C,
        eval_C, sub_eq_zero, sub_eq_zero] at hz
      rcases hz with rfl | rfl <;> assumption
  rw [hroots_iff]
  constructor
  · rintro ⟨hr₁, hr₂⟩
    have hc_lt : c < 1 := by
      have hnorm : ‖(c : ℂ)‖ = ‖r₁‖ * ‖r₂‖ := by rw [← hvieta_prod, norm_mul]
      rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
      have hmul_lt : ‖r₁‖ * ‖r₂‖ < 1 := by nlinarith [norm_nonneg r₁, norm_nonneg r₂]
      exact (abs_lt.mp (hnorm ▸ hmul_lt)).2
    have hP1 : 0 < 1 + b + c := by
      have hnorm : ((1 - r₁) * (1 - r₂) : ℂ) = ((1 + b + c : ℝ) : ℂ) := by
        push_cast; linear_combination -hvieta_sum + hvieta_prod
      have him_mul : (r₁.im = 0 ∧ r₂.im = 0) ∨ (r₂ = star r₁) := by
        have hsum_im := congr_arg Complex.im hvieta_sum
        have hprod_im := congr_arg Complex.im hvieta_prod
        simp only [Complex.add_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_im,
          neg_zero] at hsum_im hprod_im
        have hr2_im : r₂.im = -r₁.im := by linarith
        rw [hr2_im] at hprod_im
        by_cases h0 : r₁.im = 0
        · left; exact ⟨h0, by rw [hr2_im, h0, neg_zero]⟩
        · right
          have hr1_re : r₂.re = r₁.re := by
            have hmul : r₁.im * (r₂.re - r₁.re) = 0 := by linarith
            linarith [(mul_eq_zero.mp hmul).resolve_left h0]
          exact Complex.ext hr1_re (by simp [hr2_im])
      rcases him_mul with ⟨h1im, h2im⟩ | hconj
      · have hr1_lt : r₁.re < 1 := by
          have h : |r₁.re| < 1 := by
            simpa [Complex.norm_def, Complex.normSq_apply, h1im,
              Real.sqrt_mul_self_eq_abs] using hr₁
          exact (abs_lt.mp h).2
        have hr2_lt : r₂.re < 1 := by
          have h : |r₂.re| < 1 := by
            simpa [Complex.norm_def, Complex.normSq_apply, h2im,
              Real.sqrt_mul_self_eq_abs] using hr₂
          exact (abs_lt.mp h).2
        have hre := congr_arg Complex.re hnorm
        simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
          h1im, h2im, mul_zero, sub_zero, Complex.ofReal_re] at hre
        nlinarith
      · have hnorm_pos : 0 < Complex.normSq (1 - r₁) :=
          Complex.normSq_pos.mpr (sub_ne_zero.mpr fun h1 ↦ by rw [← h1] at hr₁; norm_num at hr₁)
        have h1mr : (1 - r₁) * (1 - r₂) = ((Complex.normSq (1 - r₁) : ℝ) : ℂ) := by
          rw [hconj, Complex.star_def]
          have hc : (1 - (starRingEnd ℂ) r₁) = (starRingEnd ℂ) (1 - r₁) := by
            simp only [map_sub, map_one]
          rw [hc]
          exact Complex.mul_conj (1 - r₁)
        rw [h1mr] at hnorm
        exact_mod_cast (Complex.ofReal_injective hnorm) ▸ hnorm_pos
    have hPm1 : 0 < 1 - b + c := by
      have hnorm : ((1 + r₁) * (1 + r₂) : ℂ) = ((1 - b + c : ℝ) : ℂ) := by
        push_cast; linear_combination hvieta_sum + hvieta_prod
      have him_mul : (r₁.im = 0 ∧ r₂.im = 0) ∨ (r₂ = star r₁) := by
        have hsum_im := congr_arg Complex.im hvieta_sum
        have hprod_im := congr_arg Complex.im hvieta_prod
        simp only [Complex.add_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_im,
          neg_zero] at hsum_im hprod_im
        have hr2_im : r₂.im = -r₁.im := by linarith
        rw [hr2_im] at hprod_im
        by_cases h0 : r₁.im = 0
        · left; exact ⟨h0, by rw [hr2_im, h0, neg_zero]⟩
        · right
          have hr1_re : r₂.re = r₁.re := by
            have hmul : r₁.im * (r₂.re - r₁.re) = 0 := by linarith
            linarith [(mul_eq_zero.mp hmul).resolve_left h0]
          exact Complex.ext hr1_re (by simp [hr2_im])
      rcases him_mul with ⟨h1im, h2im⟩ | hconj
      · have hr1_gt : -1 < r₁.re := by
          have h : |r₁.re| < 1 := by
            simpa [Complex.norm_def, Complex.normSq_apply, h1im,
              Real.sqrt_mul_self_eq_abs] using hr₁
          exact (abs_lt.mp h).1
        have hr2_gt : -1 < r₂.re := by
          have h : |r₂.re| < 1 := by
            simpa [Complex.norm_def, Complex.normSq_apply, h2im,
              Real.sqrt_mul_self_eq_abs] using hr₂
          exact (abs_lt.mp h).1
        have hre := congr_arg Complex.re hnorm
        simp only [Complex.mul_re, Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
          zero_add, h1im, h2im, mul_zero, sub_zero, Complex.ofReal_re] at hre
        nlinarith
      · have hnorm_pos : 0 < Complex.normSq (1 + r₁) :=
          Complex.normSq_pos.mpr fun h1 ↦ by
            have hr_eq : r₁ = -1 := eq_neg_of_add_eq_zero_right h1
            rw [hr_eq] at hr₁; norm_num at hr₁
        have h1pr : (1 + r₁) * (1 + r₂) = ((Complex.normSq (1 + r₁) : ℝ) : ℂ) := by
          rw [hconj, Complex.star_def]
          have hc : (1 + (starRingEnd ℂ) r₁) = (starRingEnd ℂ) (1 + r₁) := by
            simp only [map_add, map_one]
          rw [hc]
          exact Complex.mul_conj (1 + r₁)
        rw [h1pr] at hnorm
        exact_mod_cast (Complex.ofReal_injective hnorm) ▸ hnorm_pos
    exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, hc_lt⟩
  · rintro ⟨hb_abs, hc_lt⟩
    obtain ⟨hb1, hb2⟩ := abs_lt.mp hb_abs
    have hroot_lt : ∀ r : ℂ, r ^ 2 + (b : ℂ) * r + (c : ℂ) = 0 → ‖r‖ < 1 := by
      intro r hr
      have hre := congr_arg Complex.re hr
      have him := congr_arg Complex.im hr
      simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero, Complex.zero_re,
        Complex.zero_im] at hre him
      by_cases him0 : r.im = 0
      · rw [him0, mul_zero, sub_zero] at hre
        have hnorm_eq : ‖r‖ = |r.re| := by
          rw [Complex.norm_def, Complex.normSq_apply, him0, mul_zero, add_zero,
            Real.sqrt_mul_self_eq_abs]
        rw [hnorm_eq, abs_lt]
        constructor
        · by_contra! hle
          have h1 : (r.re + 1) * (r.re - 1) ≥ 0 := by nlinarith
          nlinarith
        · by_contra! hle
          have h1 : (r.re - 1) ^ 2 ≥ 0 := sq_nonneg _
          nlinarith
      · have hr_re : r.re = -b / 2 := by
          have hmul : r.im * (2 * r.re + b) = 0 := by linarith
          linarith [(mul_eq_zero.mp hmul).resolve_left him0]
        have hnorm_sq : r.re ^ 2 + r.im ^ 2 = c := by
          rw [hr_re] at hre ⊢; linarith
        have hlt : ‖r‖ ^ 2 < 1 := by
          rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg r), Complex.normSq_apply]
          nlinarith
        nlinarith [norm_nonneg r]
    exact ⟨hroot_lt r₁ (by rw [← hP_eval r₁, hprod]; simp),
      hroot_lt r₂ (by rw [← hP_eval r₂, hprod]; simp)⟩

/-- Real slice of `zeroStabilityRegion sbdf2Coeffs`: `(μ : ℂ) ∈ 𝒟(SBDF2) ↔ μ ∈ (0, 4 / 3)`. -/
theorem mem_zeroStabilityRegion_sbdf2_real_iff (μ : ℝ) :
    (μ : ℂ) ∈ zeroStabilityRegion sbdf2Coeffs ↔ μ ∈ Set.Ioo (0 : ℝ) (4 / 3) := by
  rw [mem_zeroStabilityRegion_iff, Set.mem_Ioo]
  have heq : ∀ z : ℂ, (charPolyDAE sbdf2Coeffs (μ : ℂ)).eval z =
      z ^ 2 + ((-2 * (1 - μ) : ℝ) : ℂ) * z + ((1 - μ : ℝ) : ℂ) := fun z ↦ by
    rw [sbdf2_charPoly_eval]; push_cast; ring
  simp_rw [heq]
  rw [real_quadratic_roots_norm_lt_one]
  constructor
  · rintro ⟨habs, hlt⟩
    obtain ⟨h1, h2⟩ := abs_lt.mp habs
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h43⟩
    exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, by linarith⟩

/-- Every generalized eigenvalue `μ ∈ (0, 1]` of `A⁻¹ G` lies inside `zeroStabilityRegion`
for `SBDF2`. -/
theorem Ioc_zero_one_subset_zeroStabilityRegion_sbdf2 :
    ∀ μ ∈ Set.Ioc (0 : ℝ) 1, (μ : ℂ) ∈ zeroStabilityRegion sbdf2Coeffs := fun μ hμ ↦
  (mem_zeroStabilityRegion_sbdf2_real_iff μ).mpr ⟨hμ.1, hμ.2.trans_lt (by norm_num)⟩

/-- Closed-form polynomial factorization `λ z³ + (1 - λ) (z - 1)³` for
`charPolyDAE sbdf3Coeffs λ`. -/
theorem charPolyDAE_sbdf3_eq (lam : ℂ) :
    charPolyDAE sbdf3Coeffs lam =
      Polynomial.C lam * Polynomial.X ^ 3 + Polynomial.C (1 - lam) * (Polynomial.X - 1) ^ 3 := by
  apply Polynomial.funext; intro z
  rw [eval_charPolyDAE, aeval_coeffPolyC, aeval_coeffPolyB, Fin.sum_univ_four, Fin.sum_univ_three]
  simp [sbdf3Coeffs_c_0, sbdf3Coeffs_c_1, sbdf3Coeffs_c_2, sbdf3Coeffs_c_3,
    sbdf3Coeffs_b_0, sbdf3Coeffs_b_1, sbdf3Coeffs_b_2]
  ring

private lemma sbdf3_charPoly_eval_eq (lam z : ℂ) :
    (charPolyDAE sbdf3Coeffs lam).eval z = lam * z ^ 3 + (1 - lam) * (z - 1) ^ 3 := by
  rw [charPolyDAE_sbdf3_eq]
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one]

private lemma sbdf3_real_cubic_norm_lt_one_of_mem_Ioo {μ : ℝ}
    (hμ : μ ∈ Set.Ioo (1 / 2 : ℝ) (8 / 7)) (z : ℂ)
    (hz : (charPolyDAE sbdf3Coeffs (μ : ℂ)).eval z = 0) : ‖z‖ < 1 := by
  rw [sbdf3_charPoly_eval_eq] at hz
  obtain ⟨hlow, hhigh⟩ := hμ
  have hμ0 : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hz1_ne : z - 1 ≠ 0 := by
    intro h1
    rw [h1, zero_pow (by decide), mul_zero, add_zero] at hz
    have hz1 : z = 1 := sub_eq_zero.mp h1
    rw [hz1, one_pow, mul_one] at hz
    exact hμ0 hz
  have hdiv : (z / (z - 1)) ^ 3 = (((μ - 1) / μ : ℝ) : ℂ) := by
    rw [div_pow, div_eq_iff (pow_ne_zero 3 hz1_ne)]
    push_cast
    rw [div_mul_eq_mul_div, eq_div_iff hμ0]
    linear_combination hz
  let w : ℂ := z / (z - 1)
  let c : ℝ := (μ - 1) / μ
  have hw3 : w ^ 3 = (c : ℂ) := hdiv
  have hw_ne1 : w ≠ 1 := by
    intro hw1
    have hzz : z = z - 1 := by simpa [w] using (div_eq_one_iff_eq hz1_ne).mp hw1
    have h10 : (1 : ℂ) = 0 := by
      calc (1 : ℂ) = z - (z - 1) := by ring
        _ = z - z := by rw [← hzz]
        _ = 0 := sub_self z
    exact one_ne_zero h10
  have hz_w : z = w / (w - 1) := by
    dsimp [w]
    have hwsub : z / (z - 1) - 1 = 1 / (z - 1) := by field_simp [hz1_ne]; ring
    rw [hwsub]
    field_simp [hz1_ne]
  have hnorm_lt_iff : ‖z‖ < 1 ↔ w.re < 1 / 2 := by
    rw [hz_w, norm_div, div_lt_one (norm_pos_iff.mpr (sub_ne_zero.mpr hw_ne1))]
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.norm_def, Complex.norm_def,
      Real.sq_sqrt (Complex.normSq_nonneg _), Real.sq_sqrt (Complex.normSq_nonneg _),
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
    constructor <;> intro h <;> linarith
  rw [hnorm_lt_iff]
  have hc_bounds : -1 < c ∧ c < 1 / 8 := by
    dsimp [c]
    have hμ_pos : 0 < μ := by linarith
    constructor
    · rw [lt_div_iff₀ hμ_pos]; linarith
    · rw [div_lt_iff₀ hμ_pos]; linarith
  have hw_im_cases : w.im = 0 ∨ w.im ^ 2 = 3 * w.re ^ 2 := by
    have him := congr_arg Complex.im hw3
    simp only [show w ^ 3 = w * w * w by ring, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_im] at him
    have him_fac : w.im * (3 * w.re ^ 2 - w.im ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp him_fac with h0 | hsq
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  rcases hw_im_cases with h0 | h3
  · have hre : w.re ^ 3 = c := by
      have h1 := congr_arg Complex.re hw3
      simp only [show w ^ 3 = w * w * w by ring, Complex.mul_re, Complex.mul_im, h0, mul_zero,
        sub_zero, Complex.ofReal_re] at h1
      linarith
    by_contra! hle
    have hpow : (1 / 2 : ℝ) ^ 3 ≤ w.re ^ 3 := pow_le_pow_left₀ (by norm_num) hle 3
    linarith [hc_bounds.2]
  · have hre : w.re ^ 3 - 3 * w.re * w.im ^ 2 = c := by
      have h1 := congr_arg Complex.re hw3
      simp only [show w ^ 3 = w * w * w by ring, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re] at h1
      linarith
    have hre8 : -8 * w.re ^ 3 = c := by
      rw [h3] at hre; linarith
    by_contra! hle
    have hpow : (1 / 2 : ℝ) ^ 3 ≤ w.re ^ 3 := pow_le_pow_left₀ (by norm_num) hle 3
    linarith [hc_bounds.1]

private lemma exists_cube_root_pos {a : ℝ} (ha : 0 < a) : ∃ r : ℝ, 0 < r ∧ r ^ 3 = a := by
  refine ⟨a ^ ((3 : ℝ)⁻¹), Real.rpow_pos_of_pos ha _, ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
  norm_num

private lemma sbdf3_root_from_w {μ : ℝ} (hμ : μ ≠ 0) {w : ℂ} (hw_ne1 : w ≠ 1)
    (hw3 : w ^ 3 = (((μ - 1) / μ : ℝ) : ℂ)) (hwre : 1 / 2 ≤ w.re) :
    ∃ z : ℂ, (charPolyDAE sbdf3Coeffs (μ : ℂ)).eval z = 0 ∧ 1 ≤ ‖z‖ := by
  let z : ℂ := w / (w - 1)
  have hw1_ne : w - 1 ≠ 0 := sub_ne_zero.mpr hw_ne1
  have hz1 : z - 1 = 1 / (w - 1) := by
    dsimp [z]; field_simp [hw1_ne]; ring
  have hμC : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
  refine ⟨z, ?_, ?_⟩
  · rw [sbdf3_charPoly_eval_eq]
    have hz_eq : (z : ℂ) ^ 3 = w ^ 3 / (w - 1) ^ 3 := by dsimp [z]; rw [div_pow]
    have hz1_eq : (z - 1 : ℂ) ^ 3 = 1 / (w - 1) ^ 3 := by rw [hz1, div_pow, one_pow]
    rw [hz_eq, hz1_eq, hw3]
    push_cast
    field_simp [hw1_ne, hμC]
    ring
  · rw [show z = w / (w - 1) from rfl, norm_div, one_le_div (norm_pos_iff.mpr hw1_ne)]
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.norm_def, Complex.norm_def,
      Real.sq_sqrt (Complex.normSq_nonneg _), Real.sq_sqrt (Complex.normSq_nonneg _),
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
    linarith

/-- Real slice of `zeroStabilityRegion sbdf3Coeffs`: `(μ : ℂ) ∈ 𝒟(SBDF3) ↔ μ ∈ (1 / 2, 8 / 7)`. -/
theorem mem_zeroStabilityRegion_sbdf3_real_iff (μ : ℝ) :
    (μ : ℂ) ∈ zeroStabilityRegion sbdf3Coeffs ↔ μ ∈ Set.Ioo (1 / 2 : ℝ) (8 / 7) := by
  constructor
  · intro hmem
    rw [mem_zeroStabilityRegion_iff] at hmem
    by_contra hnot
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hnot
    rcases hnot with hle | hge
    · by_cases hμ0 : μ = 0
      · have hz := hmem 1 (by rw [hμ0, sbdf3_charPoly_eval_eq]; simp)
        norm_num at hz
      · by_cases hμ_neg : μ < 0
        · let c : ℝ := (μ - 1) / μ
          have hc : 1 < c := by
            dsimp [c]; rw [lt_div_iff_of_neg hμ_neg]; linarith
          obtain ⟨r, hr0, hr3⟩ := exists_cube_root_pos (by linarith : 0 < c)
          have hr_gt1 : 1 < r := by
            by_contra! hr1
            have : r ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ hr0.le hr1 3
            linarith
          have hw_ne1 : (r : ℂ) ≠ 1 := Complex.ofReal_ne_one.mpr hr_gt1.ne'
          obtain ⟨z, hz_eval, hz_norm⟩ := sbdf3_root_from_w hμ0 hw_ne1
            (by push_cast; exact_mod_cast hr3) (by simp; linarith)
          exact not_lt_of_ge hz_norm (hmem z hz_eval)
        · have hμ_pos : 0 < μ := lt_of_le_of_ne (not_lt.mp hμ_neg) (Ne.symm hμ0)
          let c : ℝ := (μ - 1) / μ
          have hc_le : c ≤ -1 := by
            dsimp [c]; rw [div_le_iff₀ hμ_pos]; linarith
          have ha : 0 < -c / 8 := by linarith
          obtain ⟨r, hr0, hr3⟩ := exists_cube_root_pos ha
          have hr_ge : 1 / 2 ≤ r := by
            by_contra! hlt
            have : r ^ 3 < (1 / 2 : ℝ) ^ 3 := pow_lt_pow_left₀ hlt hr0.le (by decide)
            linarith
          let w : ℂ := ⟨r, Real.sqrt 3 * r⟩
          have hw_ne1 : w ≠ 1 := by
            intro hw1
            have him := congr_arg Complex.im hw1
            simp only [w, Complex.one_im] at him
            have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
            linarith [mul_pos hsqrt hr0]
          have hw3 : w ^ 3 = (c : ℂ) := by
            apply Complex.ext
            · simp only [w, show (⟨r, Real.sqrt 3 * r⟩ : ℂ) ^ 3 =
                ⟨r, Real.sqrt 3 * r⟩ * ⟨r, Real.sqrt 3 * r⟩ * ⟨r, Real.sqrt 3 * r⟩ by ring,
                Complex.mul_re, Complex.mul_im, Complex.ofReal_re]
              have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
              nlinarith
            · simp only [w, show (⟨r, Real.sqrt 3 * r⟩ : ℂ) ^ 3 =
                ⟨r, Real.sqrt 3 * r⟩ * ⟨r, Real.sqrt 3 * r⟩ * ⟨r, Real.sqrt 3 * r⟩ by ring,
                Complex.mul_im, Complex.mul_re, Complex.ofReal_im]
              have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
              calc (r * r - √3 * r * (√3 * r)) * (√3 * r) + (r * (√3 * r) + √3 * r * r) * r
                  = √3 * r ^ 3 * (3 - √3 ^ 2) := by ring
                _ = 0 := by rw [hsq3]; ring
          obtain ⟨z, hz_eval, hz_norm⟩ :=
            sbdf3_root_from_w hμ0 hw_ne1 hw3 (by simpa [w] using hr_ge)
          exact not_lt_of_ge hz_norm (hmem z hz_eval)
    · have hμ_pos : 0 < μ := by linarith
      have hμ0 : μ ≠ 0 := hμ_pos.ne'
      let c : ℝ := (μ - 1) / μ
      have hc_ge : 1 / 8 ≤ c := by
        dsimp [c]; rw [le_div_iff₀ hμ_pos]; linarith
      have hc_lt1 : c < 1 := by
        dsimp [c]; rw [div_lt_one hμ_pos]; linarith
      obtain ⟨r, hr0, hr3⟩ := exists_cube_root_pos (by linarith : 0 < c)
      have hr_ge : 1 / 2 ≤ r := by
        by_contra! hlt
        have : r ^ 3 < (1 / 2 : ℝ) ^ 3 := pow_lt_pow_left₀ hlt hr0.le (by decide)
        linarith
      have hr_lt1 : r < 1 := by
        by_contra! hle1
        have : 1 ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (by norm_num) hle1 3
        linarith
      have hw_ne1 : (r : ℂ) ≠ 1 := Complex.ofReal_ne_one.mpr hr_lt1.ne
      obtain ⟨z, hz_eval, hz_norm⟩ := sbdf3_root_from_w hμ0 hw_ne1
        (by push_cast; exact_mod_cast hr3) (by simpa using hr_ge)
      exact not_lt_of_ge hz_norm (hmem z hz_eval)
  · intro hμ
    rw [mem_zeroStabilityRegion_iff]
    exact sbdf3_real_cubic_norm_lt_one_of_mem_Ioo hμ

/-- For `μ > 2`, `(μ : ℂ)` lies outside `zeroStabilityRegion sbdf3Coeffs`. -/
theorem not_mem_zeroStabilityRegion_sbdf3_of_gt_two {μ : ℝ} (hμ : 2 < μ) :
    (μ : ℂ) ∉ zeroStabilityRegion sbdf3Coeffs := fun h ↦ by
  have hmem := (mem_zeroStabilityRegion_sbdf3_real_iff μ).mp h
  linarith [hmem.2]

/-- For `μ ≤ 1 / 2`, `(μ : ℂ)` lies outside `zeroStabilityRegion sbdf3Coeffs` (showing that the
lower portion `(0, 1 / 2]` of the SGN eigenvalue interval `(0, 1]` falls outside the SBDF3
zero-stability region). -/
theorem not_mem_zeroStabilityRegion_sbdf3_of_le_half {μ : ℝ} (hμ : μ ≤ 1 / 2) :
    (μ : ℂ) ∉ zeroStabilityRegion sbdf3Coeffs := fun h ↦ by
  have hmem := (mem_zeroStabilityRegion_sbdf3_real_iff μ).mp h
  linarith [hmem.1]

/-- Non-degenerate `2 × 2` joint-hypothesis witness for `IsZeroStabilityTrajectory` and
`zeroStability_of_rootCondition_and_mem_region` using `sbdf2Coeffs`, `A = diag(2, 1)`, `G = I`,
and nonzero constant trajectories `w` and `p`. -/
theorem zeroStability_sbdf2_nondegenerate_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let G : Matrix (Fin 2) (Fin 2) ℝ := 1
    let w : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 2]
    let p : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 2]
    w 0 ≠ 0 ∧ p 0 ≠ 0 ∧
      sbdf2Coeffs.c (Fin.last 2) ≠ 0 ∧ IsUnit A ∧
      LinearMultistep.SatisfiesDahlquistRootCondition (coeffPolyA sbdf2Coeffs) ∧
      (∀ (pBar : Fin 2 → ℂ) (lam : ℂ),
        IsMatrixGenEigenpair A G pBar lam → lam ∈ zeroStabilityRegion sbdf2Coeffs) ∧
      IsZeroStabilityTrajectory sbdf2Coeffs A G w p ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖w n‖ ≤ C ∧ ‖p n‖ ≤ C := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  let G : Matrix (Fin 2) (Fin 2) ℝ := 1
  let w : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 2]
  let p : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 2]
  have hw0 : w 0 ≠ 0 := fun h ↦ by
    simpa [w] using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
  have hp0 : p 0 ≠ 0 := hw0
  have hcs : sbdf2Coeffs.c (Fin.last 2) ≠ 0 := by
    rw [show Fin.last 2 = (2 : Fin 3) from rfl, sbdf2Coeffs_c_2]; norm_num
  have hA : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (by
    rw [show A.det = 2 by simp [A, Matrix.det_diagonal]]; exact IsUnit.mk0 2 (by norm_num))
  have hroot := satisfiesDahlquistRootCondition_coeffPolyA_sbdf2
  have hreg : ∀ (pBar : Fin 2 → ℂ) (lam : ℂ),
      IsMatrixGenEigenpair A G pBar lam → lam ∈ zeroStabilityRegion sbdf2Coeffs := by
    intro pBar lam heig
    rw [isMatrixGenEigenpair_iff] at heig
    rcases heig with ⟨hAG, hAne⟩
    have hpBar_ne : pBar ≠ 0 := fun h0 ↦ hAne (by rw [h0, Matrix.mulVec_zero])
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hpBar_ne
    have hrow := congr_fun hAG i
    fin_cases i
    · have hlam : lam = ((1 / 2 : ℝ) : ℂ) := by
        simp [A, G, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hrow
        apply mul_right_cancel₀ (show pBar 0 ≠ 0 from hi)
        push_cast; linear_combination (1 / 2 : ℂ) * hrow
      rw [hlam]
      exact Ioc_zero_one_subset_zeroStabilityRegion_sbdf2 (1 / 2) (by norm_num)
    · have hlam : lam = ((1 : ℝ) : ℂ) := by
        simp [A, G, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hrow
        apply mul_right_cancel₀ (show pBar 1 ≠ 0 from hi)
        push_cast; linear_combination hrow
      rw [hlam]
      exact Ioc_zero_one_subset_zeroStabilityRegion_sbdf2 1 (by norm_num)
  have htraj : IsZeroStabilityTrajectory sbdf2Coeffs A G w p := by
    rw [isZeroStabilityTrajectory_iff]
    refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
    · have ha0 : ∑ j : Fin 3, sbdf2Coeffs.a j = 0 := by simp [Fin.sum_univ_three]; norm_num
      simp_rw [show ∀ k, w k = w 0 from fun _ ↦ rfl]
      change (∑ j : Fin 3, sbdf2Coeffs.a j • w 0) = 0
      rw [← Finset.sum_smul, ha0, zero_smul]
    · have hc1 : ∑ j : Fin 3, sbdf2Coeffs.c j = 1 := by simp [Fin.sum_univ_three]
      have hb1 : ∑ j : Fin 2, sbdf2Coeffs.b j = 1 := by simp [Fin.sum_univ_two]; norm_num
      have hGp : G *ᵥ (p 0).ofLp = (w 0).ofLp := by simp [G, p, w]
      simp_rw [show ∀ k, p k = p 0 from fun _ ↦ rfl, show ∀ k, w k = w 0 from fun _ ↦ rfl,
        hGp, sub_add_cancel]
      change (∑ j : Fin 3, sbdf2Coeffs.c j • (A *ᵥ (p 0).ofLp)) =
        ∑ j : Fin 2, sbdf2Coeffs.b j • (A *ᵥ (p 0).ofLp)
      rw [← Finset.sum_smul, hc1, one_smul, ← Finset.sum_smul, hb1, one_smul]
  exact ⟨hw0, hp0, hcs, hA, hroot, hreg, htraj,
    zeroStability_of_rootCondition_and_mem_region sbdf2Coeffs A G hcs hA hroot hreg htraj⟩

end Papers.arxiv_2506_16045

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Adelman, Christiane Barz, Alba V.
   Olivares-Nadal, "Dynamic Basis Function Generation for Network Revenue Management",
   arXiv:2502.16830 (v1), https://arxiv.org/abs/2502.16830. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Basic
public import «Papers».arxiv_2502_16830.MasterDuality

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Flow-Imbalance Basis Refinement and Column-Generation Guarantees

Basis-collection extension, monotonic non-increase of the linearized Approximate Program upper
bound, zero-flow-imbalance dual invariance, strict upper-bound reduction under a unique dual
optimal solution and violated flow-imbalance constraint, and guaranteed existence of strictly
positive-period flow-imbalance violations whenever an optimality gap remains under finite basis
representability of the optimal value function, from Section 3.4 and Appendix A.3 of
`arXiv:2502.16830v1` (Daniel Adelman, Christiane Barz, and Alba V. Olivares-Nadal, *Dynamic Basis
Function Generation for Network Revenue Management*).

## Main declarations

- `Papers.«arxiv-2502.16830».extendBeta`, `extendBeta_castSucc`, `extendBeta_last`,
  `extendWeightsZero`, `discreteApproxValue_extendBeta_zero`, `apObj_extendBeta_zero`,
  `isAPFeasible_extendBeta_zero`, `isDualFeasible_extendBeta_iff`
- `Papers.«arxiv-2502.16830».apObj_extendBeta_le`, `sInf_apObj_extendBeta_le`,
  `isDualOptimal_extendBeta_of_flowImbalance_eq_zero`,
  `apObj_extendBeta_eq_of_flowImbalance_eq_zero`,
  `sInf_apObj_extendBeta_eq_of_flowImbalance_eq_zero`,
  `strict_apObj_reduction_of_unique_dual_opt`, `sInf_apObj_extendBeta_lt_of_unique_dual_opt`
- `Papers.«arxiv-2502.16830».isAPFeasible_of_eq_optValue_on_stateGrid`,
  `isAPFeasible_of_eq_optValue`, `flowImbalance_weighted_sum_ge_gap_on_stateGrid`,
  `flowImbalance_pos_period_sum_ge_gap_on_stateGrid`, `flowImbalance_weighted_sum_ge_gap`,
  `flowImbalance_pos_period_sum_ge_gap`, `exists_pos_period_flowImbalance_pos_of_gap_on_stateGrid`,
  `exists_pos_period_flowImbalance_pos_of_gap`, `exists_flowImbalance_pos_of_gap_on_stateGrid`,
  `exists_flowImbalance_pos_of_gap`

## Source correspondence

Compiled source `Working_paper_version.tex` (`arXiv:2502.16830v1`):
- Section 3.4 & Appendix A.3 (Proposition 1, `\label{lemma:reducebound}`, lines 467–471 &
  1127–1155): `extendBeta`, `apObj_extendBeta_le`,
  `isDualOptimal_extendBeta_of_flowImbalance_eq_zero`,
  `apObj_extendBeta_eq_of_flowImbalance_eq_zero`, `strict_apObj_reduction_of_unique_dual_opt`,
  `sInf_apObj_extendBeta_lt_of_unique_dual_opt`.
- Section 3.4 & Appendix A.3 (Theorem 1, `\label{lemma:column_generation}`, lines 476–482 &
  1158–1190): `flowImbalance_weighted_sum_ge_gap_on_stateGrid`,
  `flowImbalance_pos_period_sum_ge_gap_on_stateGrid`, `flowImbalance_weighted_sum_ge_gap`,
  `exists_pos_period_flowImbalance_pos_of_gap_on_stateGrid`,
  `exists_pos_period_flowImbalance_pos_of_gap`, `exists_flowImbalance_pos_of_gap_on_stateGrid`,
  `exists_flowImbalance_pos_of_gap`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2502_16830

/-! ### 1. Basis Extension, Zero-Imbalance Invariance, and Strict Bound Reduction -/

section BasisRefinement

variable {ιRes ιProd : Type*} {τ K : ℕ}

/-- Appends a new basis parameter vector `βNew` at index `Fin.last K` to an existing `K`-element
basis collection `β`. -/
def extendBeta (β : Fin K → ιRes → ℝ) (βNew : ιRes → ℝ) : Fin (K + 1) → ιRes → ℝ :=
  Fin.snoc (α := fun _ : Fin (K + 1) ↦ ιRes → ℝ) β βNew

lemma extendBeta_def (β : Fin K → ιRes → ℝ) (βNew : ιRes → ℝ) :
    extendBeta β βNew = Fin.snoc (α := fun _ : Fin (K + 1) ↦ ιRes → ℝ) β βNew := by rfl

@[simp, grind =]
lemma extendBeta_castSucc (β : Fin K → ιRes → ℝ) (βNew : ιRes → ℝ) (k : Fin K) :
    extendBeta β βNew k.castSucc = β k :=
  Fin.snoc_castSucc (α := fun _ : Fin (K + 1) ↦ ιRes → ℝ) βNew β k

@[simp, grind =]
lemma extendBeta_last (β : Fin K → ιRes → ℝ) (βNew : ιRes → ℝ) :
    extendBeta β βNew (Fin.last K) = βNew :=
  Fin.snoc_last (α := fun _ : Fin (K + 1) ↦ ιRes → ℝ) βNew β

/-- Extends basis weight parameters `V : Fin τ → Fin K → ℝ` to `Fin (K + 1)` by assigning weight
`0` to the newly appended basis function at every period. -/
def extendWeightsZero (V : Fin τ → Fin K → ℝ) : Fin τ → Fin (K + 1) → ℝ :=
  fun t ↦ Fin.snoc (α := fun _ : Fin (K + 1) ↦ ℝ) (V t) 0

@[simp, grind =]
lemma extendWeightsZero_castSucc (V : Fin τ → Fin K → ℝ) (t : Fin τ) (k : Fin K) :
    extendWeightsZero V t k.castSucc = V t k :=
  Fin.snoc_castSucc (α := fun _ : Fin (K + 1) ↦ ℝ) 0 (V t) k

@[simp, grind =]
lemma extendWeightsZero_last (V : Fin τ → Fin K → ℝ) (t : Fin τ) :
    extendWeightsZero V t (Fin.last K) = 0 :=
  Fin.snoc_last (α := fun _ : Fin (K + 1) ↦ ℝ) 0 (V t)

/-- Assigning weight zero to an appended basis parameter `βNew` leaves `discreteApproxValue`
unchanged at every period and state. -/
theorem discreteApproxValue_extendBeta_zero
    (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ)
    (β : Fin K → ιRes → ℝ) (βNew : ιRes → ℝ) (t : Fin τ) (x : ιRes → ℕ) :
    discreteApproxValue ψ φ ξ (extendWeightsZero V) (extendBeta β βNew) t x =
      discreteApproxValue ψ φ ξ V β t x := by
  simp [discreteApproxValue_apply, Fin.sum_univ_castSucc]

/-- Assigning weight zero to an appended basis parameter `βNew` leaves the master objective `apObj`
unchanged. -/
theorem apObj_extendBeta_zero [NeZero τ] (N : NRMNetwork ιRes ιProd τ)
    (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ)
    (β : Fin K → ιRes → ℝ) (βNew : ιRes → ℝ) :
    apObj N ψ φ ξ (extendWeightsZero V) (extendBeta β βNew) = apObj N ψ φ ξ V β := by
  rw [apObj_def, apObj_def, discreteApproxValue_extendBeta_zero]

/-- Any primal-feasible solution `(ξ, V)` for `β` embeds via `extendWeightsZero V` as a
primal-feasible solution for `extendBeta β βNew`. -/
theorem isAPFeasible_extendBeta_zero [Fintype ιRes] [Fintype ιProd]
    {N : NRMNetwork ιRes ιProd τ} {ψ : Fin τ → (ιRes → ℝ) → ℝ}
    {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ} {ξ : Fin τ → ℝ}
    {V : Fin τ → Fin K → ℝ} {β : Fin K → ιRes → ℝ}
    (hFeas : IsAPFeasible N ψ φ ξ V β) (βNew : ιRes → ℝ) :
    IsAPFeasible N ψ φ ξ (extendWeightsZero V) (extendBeta β βNew) := by
  rw [isAPFeasible_iff_isLPFeasible] at hFeas ⊢
  have heq : discreteApproxValue ψ φ ξ (extendWeightsZero V) (extendBeta β βNew) =
      discreteApproxValue ψ φ ξ V β := by
    ext t x; exact discreteApproxValue_extendBeta_zero ψ φ ξ V β βNew t x
  rwa [heq]

/-- Dual feasibility for an extended basis collection `extendBeta β βNew` is equivalent to dual
feasibility for `β` together with vanishing flow imbalance for `βNew` across all periods. -/
theorem isDualFeasible_extendBeta_iff [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    {N : NRMNetwork ιRes ιProd τ} {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ}
    {β : Fin K → ιRes → ℝ} {βNew : ιRes → ℝ}
    {lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ} :
    IsDualFeasible N φ (extendBeta β βNew) lam ↔
      IsDualFeasible N φ β lam ∧ ∀ t : Fin τ, flowImbalance N φ lam t βNew = 0 := by
  simp only [isDualFeasible_iff, isDualFlowBalanced_iff]
  constructor
  · rintro ⟨h0, hm, hfb⟩
    refine ⟨⟨h0, hm, fun t k ↦ ?_⟩, fun t ↦ ?_⟩
    · simpa using hfb t k.castSucc
    · simpa using hfb t (Fin.last K)
  · rintro ⟨⟨h0, hm, hfb⟩, hnew⟩
    refine ⟨h0, hm, fun t ↦ Fin.lastCases ?_ fun k ↦ ?_⟩
    · simpa using hnew t
    · simpa using hfb t k

/-- Appending any basis parameter `βNew` never increases the optimal objective value of the
linearized Approximate Program. -/
theorem apObj_extendBeta_le [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    {N : NRMNetwork ιRes ιProd τ} {ψ : Fin τ → (ιRes → ℝ) → ℝ}
    {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ} {β : Fin K → ιRes → ℝ} {βNew : ιRes → ℝ}
    {ξK ξNext : Fin τ → ℝ} {VK : Fin τ → Fin K → ℝ} {VNext : Fin τ → Fin (K + 1) → ℝ}
    (hOptK : IsLinearizedAPOptimal N ψ φ β ξK VK)
    (hOptNext : IsLinearizedAPOptimal N ψ φ (extendBeta β βNew) ξNext VNext) :
    apObj N ψ φ ξNext VNext (extendBeta β βNew) ≤ apObj N ψ φ ξK VK β := by
  have hEmbed := isAPFeasible_extendBeta_zero (isLinearizedAPOptimal_iff.mp hOptK).1 βNew
  calc
    apObj N ψ φ ξNext VNext (extendBeta β βNew) ≤
        apObj N ψ φ ξK (extendWeightsZero VK) (extendBeta β βNew) :=
      (isLinearizedAPOptimal_iff.mp hOptNext).2 ξK (extendWeightsZero VK) hEmbed
    _ = apObj N ψ φ ξK VK β := apObj_extendBeta_zero N ψ φ ξK VK β βNew

/-- Infimal-value form of upper-bound monotonicity under basis extension `extendBeta β βNew`. -/
theorem sInf_apObj_extendBeta_le [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (ψ : Fin τ → (ιRes → ℝ) → ℝ)
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ) (β : Fin K → ιRes → ℝ) (βNew : ιRes → ℝ) :
    sInf {z : ℝ | ∃ ξ V, IsAPFeasible N ψ φ ξ V (extendBeta β βNew) ∧
        apObj N ψ φ ξ V (extendBeta β βNew) = z} ≤
      sInf {z : ℝ | ∃ ξ V, IsAPFeasible N ψ φ ξ V β ∧ apObj N ψ φ ξ V β = z} := by
  obtain ⟨ξK, VK, _, hOptK, _, -⟩ := exists_isLinearizedAPOptimal_and_isDualOptimal N ψ φ β
  obtain ⟨ξNext, VNext, _, hOptNext, _, -⟩ :=
    exists_isLinearizedAPOptimal_and_isDualOptimal N ψ φ (extendBeta β βNew)
  rw [← hOptNext.apObj_eq_sInf, ← hOptK.apObj_eq_sInf]
  exact apObj_extendBeta_le hOptK hOptNext

/-- Adding a basis parameter `βNew` whose flow imbalance vanishes at all periods under a
dual-optimal `lam` preserves dual optimality of `lam` for the extended dual problem. -/
theorem isDualOptimal_extendBeta_of_flowImbalance_eq_zero
    [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    {N : NRMNetwork ιRes ιProd τ} {ψ : Fin τ → (ιRes → ℝ) → ℝ}
    {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ} {β : Fin K → ιRes → ℝ} {βNew : ιRes → ℝ}
    {lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ}
    (hDualOpt : IsDualOptimal N ψ φ β lam)
    (hZero : ∀ t : Fin τ, flowImbalance N φ lam t βNew = 0) :
    IsDualOptimal N ψ φ (extendBeta β βNew) lam := by
  rw [isDualOptimal_iff] at hDualOpt ⊢
  refine ⟨isDualFeasible_extendBeta_iff.mpr ⟨hDualOpt.1, hZero⟩, fun lam' h' ↦ ?_⟩
  exact hDualOpt.2 lam' (isDualFeasible_extendBeta_iff.mp h').1

/-- Adding a basis parameter `βNew` with zero flow imbalance across all periods under a
dual-optimal `lam` leaves the optimal objective value of the linearized Approximate Program
unchanged. -/
theorem apObj_extendBeta_eq_of_flowImbalance_eq_zero
    [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    {N : NRMNetwork ιRes ιProd τ} {ψ : Fin τ → (ιRes → ℝ) → ℝ}
    {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ} {β : Fin K → ιRes → ℝ} {βNew : ιRes → ℝ}
    {lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ}
    {ξK ξNext : Fin τ → ℝ} {VK : Fin τ → Fin K → ℝ} {VNext : Fin τ → Fin (K + 1) → ℝ}
    (hDualOpt : IsDualOptimal N ψ φ β lam)
    (hZero : ∀ t : Fin τ, flowImbalance N φ lam t βNew = 0)
    (hOptK : IsLinearizedAPOptimal N ψ φ β ξK VK)
    (hOptNext : IsLinearizedAPOptimal N ψ φ (extendBeta β βNew) ξNext VNext) :
    apObj N ψ φ ξNext VNext (extendBeta β βNew) = apObj N ψ φ ξK VK β := by
  have hDualNext := isDualOptimal_extendBeta_of_flowImbalance_eq_zero hDualOpt hZero
  linarith [apObj_eq_psi_add_dualObj_of_optimal hOptK hDualOpt,
    apObj_eq_psi_add_dualObj_of_optimal hOptNext hDualNext]

/-- Infimal-value form of objective invariance when appending a basis parameter `βNew` with zero
flow imbalance across all periods under a dual-optimal `lam`. -/
theorem sInf_apObj_extendBeta_eq_of_flowImbalance_eq_zero
    [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    {N : NRMNetwork ιRes ιProd τ} {ψ : Fin τ → (ιRes → ℝ) → ℝ}
    {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ} {β : Fin K → ιRes → ℝ} {βNew : ιRes → ℝ}
    {lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ}
    (hDualOpt : IsDualOptimal N ψ φ β lam)
    (hZero : ∀ t : Fin τ, flowImbalance N φ lam t βNew = 0) :
    sInf {z : ℝ | ∃ ξ V, IsAPFeasible N ψ φ ξ V (extendBeta β βNew) ∧
        apObj N ψ φ ξ V (extendBeta β βNew) = z} =
      sInf {z : ℝ | ∃ ξ V, IsAPFeasible N ψ φ ξ V β ∧ apObj N ψ φ ξ V β = z} := by
  obtain ⟨ξK, VK, _, hOptK, _, -⟩ := exists_isLinearizedAPOptimal_and_isDualOptimal N ψ φ β
  obtain ⟨ξNext, VNext, _, hOptNext, _, -⟩ :=
    exists_isLinearizedAPOptimal_and_isDualOptimal N ψ φ (extendBeta β βNew)
  rw [← hOptNext.apObj_eq_sInf, ← hOptK.apObj_eq_sInf]
  exact apObj_extendBeta_eq_of_flowImbalance_eq_zero hDualOpt hZero hOptK hOptNext

/-- If the dual linear program has a unique optimal solution `lamStar` on `N.feasiblePairs` and a
new basis parameter `βNew` satisfies `|flowImbalance N φ lamStar t βNew| > 0` at some period `t`,
then appending `βNew` strictly reduces the optimal objective value of the linearized Approximate
Program. -/
theorem strict_apObj_reduction_of_unique_dual_opt
    [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    {N : NRMNetwork ιRes ιProd τ} {ψ : Fin τ → (ιRes → ℝ) → ℝ}
    {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ} {β : Fin K → ιRes → ℝ} {βNew : ιRes → ℝ}
    {lamStar : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ}
    (hDualOpt : IsDualOptimal N ψ φ β lamStar)
    (hUnique : ∀ lam', IsDualOptimal N ψ φ β lam' →
      ∀ t : Fin τ, ∀ p ∈ N.feasiblePairs t, lam' t p = lamStar t p)
    (hViol : ∃ t : Fin τ, |flowImbalance N φ lamStar t βNew| > 0)
    {ξK ξNext : Fin τ → ℝ} {VK : Fin τ → Fin K → ℝ} {VNext : Fin τ → Fin (K + 1) → ℝ}
    (hOptK : IsLinearizedAPOptimal N ψ φ β ξK VK)
    (hOptNext : IsLinearizedAPOptimal N ψ φ (extendBeta β βNew) ξNext VNext) :
    apObj N ψ φ ξNext VNext (extendBeta β βNew) < apObj N ψ φ ξK VK β := by
  obtain ⟨lamNext, hDNext, hEqNext⟩ := exists_isDualOptimal_of_isLinearizedAPOptimal hOptNext
  have hEqK := apObj_eq_psi_add_dualObj_of_optimal hOptK hDualOpt
  obtain ⟨hFeasNextK, hZeroNext⟩ :=
    isDualFeasible_extendBeta_iff.mp (isDualOptimal_iff.mp hDNext).1
  have hle : dualObj N ψ lamNext ≤ dualObj N ψ lamStar :=
    (isDualOptimal_iff.mp hDualOpt).2 lamNext hFeasNextK
  have hne : dualObj N ψ lamNext ≠ dualObj N ψ lamStar := by
    intro heq
    have hOptNextK : IsDualOptimal N ψ φ β lamNext :=
      isDualOptimal_iff.mpr ⟨hFeasNextK, fun lam' h' ↦
        ((isDualOptimal_iff.mp hDualOpt).2 lam' h').trans_eq heq.symm⟩
    have hSame := hUnique lamNext hOptNextK
    rcases hViol with ⟨t, ht⟩
    have hcongr := flowImbalance_congr N φ hSame t βNew
    rw [hZeroNext t] at hcongr
    rw [← hcongr, abs_zero] at ht
    exact lt_irrefl 0 ht
  have hlt : dualObj N ψ lamNext < dualObj N ψ lamStar := lt_of_le_of_ne hle hne
  linarith

/-- Infimal-value form of strict upper-bound reduction under a unique dual optimal solution and
violated flow-imbalance constraint. -/
theorem sInf_apObj_extendBeta_lt_of_unique_dual_opt
    [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    {N : NRMNetwork ιRes ιProd τ} {ψ : Fin τ → (ιRes → ℝ) → ℝ}
    {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ} {β : Fin K → ιRes → ℝ} {βNew : ιRes → ℝ}
    {lamStar : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ}
    (hDualOpt : IsDualOptimal N ψ φ β lamStar)
    (hUnique : ∀ lam', IsDualOptimal N ψ φ β lam' →
      ∀ t : Fin τ, ∀ p ∈ N.feasiblePairs t, lam' t p = lamStar t p)
    (hViol : ∃ t : Fin τ, |flowImbalance N φ lamStar t βNew| > 0) :
    sInf {z : ℝ | ∃ ξ V, IsAPFeasible N ψ φ ξ V (extendBeta β βNew) ∧
        apObj N ψ φ ξ V (extendBeta β βNew) = z} <
      sInf {z : ℝ | ∃ ξ V, IsAPFeasible N ψ φ ξ V β ∧ apObj N ψ φ ξ V β = z} := by
  obtain ⟨ξK, VK, _, hOptK, _, -⟩ := exists_isLinearizedAPOptimal_and_isDualOptimal N ψ φ β
  obtain ⟨ξNext, VNext, _, hOptNext, _, -⟩ :=
    exists_isLinearizedAPOptimal_and_isDualOptimal N ψ φ (extendBeta β βNew)
  rw [← hOptNext.apObj_eq_sInf, ← hOptK.apObj_eq_sInf]
  exact strict_apObj_reduction_of_unique_dual_opt hDualOpt hUnique hViol hOptK hOptNext

end BasisRefinement

/-! ### 2. Column-Generation Optimality Gap and Violated Flow Balance -/

section ColumnGenerationTheorem

variable {ιRes ιProd : Type*} {τ : ℕ}

/-- Any finite basis representation `(ξStar, VStar, βStar)` matching `N.optValue` across
`N.stateGrid` is feasible for the full Approximate Program. -/
theorem isAPFeasible_of_eq_optValue_on_stateGrid [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (ψ : Fin τ → (ιRes → ℝ) → ℝ)
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    {KStar : ℕ} {ξStar : Fin τ → ℝ} {VStar : Fin τ → Fin KStar → ℝ}
    {βStar : Fin KStar → ιRes → ℝ}
    (hStar : ∀ (t : Fin τ), ∀ x ∈ N.stateGrid,
      N.optValue t x = discreteApproxValue ψ φ ξStar VStar βStar t x) :
    IsAPFeasible N ψ φ ξStar VStar βStar := by
  rw [isAPFeasible_iff]
  intro t p hp
  have hp1_grid : p.1 ∈ N.stateGrid :=
    N.stateSpace_subset_stateGrid t (N.mem_feasiblePairs_iff.mp hp).1
  have hp2_act : p.2 ∈ N.feasibleActions p.1 :=
    N.mem_feasibleActions_iff.mpr (N.mem_feasiblePairs_iff.mp hp).2
  have hbellman_eq :
      N.bellmanRHS (discreteApproxValue ψ φ ξStar VStar βStar) t p.1 p.2 =
        N.bellmanRHS N.optValue t p.1 p.2 := by
    by_cases h : t.val + 1 < τ
    · rw [N.bellmanRHS_of_lt _ h, N.bellmanRHS_of_lt _ h,
        hStar ⟨t.val + 1, h⟩ p.1 hp1_grid]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hStar ⟨t.val + 1, h⟩ (N.postSaleState p.1 j p.2)
        (N.postSaleState_mem_stateGrid hp1_grid j p.2)]
    · rw [N.bellmanRHS_of_not_lt _ h, N.bellmanRHS_of_not_lt _ h]
  have hbellman_le : N.bellmanRHS N.optValue t p.1 p.2 ≤ N.optValue t p.1 := by
    rw [N.optValue_eq_sup' t p.1]
    exact Finset.le_sup' (f := N.bellmanRHS N.optValue t p.1) hp2_act
  rw [apSlack_def, ← hStar t p.1 hp1_grid, hbellman_eq]
  linarith

/-- Any global finite basis representation `(ξStar, VStar, βStar)` of `N.optValue` is feasible for
the full Approximate Program. -/
theorem isAPFeasible_of_eq_optValue [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (ψ : Fin τ → (ιRes → ℝ) → ℝ)
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    {KStar : ℕ} {ξStar : Fin τ → ℝ} {VStar : Fin τ → Fin KStar → ℝ}
    {βStar : Fin KStar → ιRes → ℝ}
    (hStar : ∀ (t : Fin τ) (x : ιRes → ℕ),
      N.optValue t x = discreteApproxValue ψ φ ξStar VStar βStar t x) :
    IsAPFeasible N ψ φ ξStar VStar βStar :=
  isAPFeasible_of_eq_optValue_on_stateGrid N ψ φ fun t x _ ↦ hStar t x

/-- Quantitative lower bound on the `VStar`-weighted flow imbalance in terms of the initial-state
optimality gap when `N.optValue` admits a finite basis representation on `N.stateGrid`. -/
theorem flowImbalance_weighted_sum_ge_gap_on_stateGrid
    [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (ψ : Fin τ → (ιRes → ℝ) → ℝ)
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    {KStar : ℕ} {ξStar : Fin τ → ℝ} {VStar : Fin τ → Fin KStar → ℝ}
    {βStar : Fin KStar → ιRes → ℝ}
    (hStar : ∀ (t : Fin τ), ∀ x ∈ N.stateGrid,
      N.optValue t x = discreteApproxValue ψ φ ξStar VStar βStar t x)
    {KHat : ℕ} {βHat : Fin KHat → ιRes → ℝ} {ξHat : Fin τ → ℝ}
    {VHat : Fin τ → Fin KHat → ℝ} {lamHat : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ}
    (hPrimalHat : IsLinearizedAPOptimal N ψ φ βHat ξHat VHat)
    (hDualHat : IsDualOptimal N ψ φ βHat lamHat) :
    discreteApproxValue ψ φ ξHat VHat βHat 0 N.cap - N.optValue 0 N.cap ≤
      -(∑ t : Fin τ, ∑ k : Fin KStar, VStar t k * flowImbalance N φ lamHat t (βStar k)) := by
  have hFeasStar := isAPFeasible_of_eq_optValue_on_stateGrid N ψ φ hStar
  obtain ⟨hlam0, hmass, -⟩ := isDualFeasible_iff.mp (isDualOptimal_iff.mp hDualHat).1
  have hStrongHat := apObj_eq_psi_add_dualObj_of_optimal hPrimalHat hDualHat
  have hGapStar := sum_mul_apSlack_eq_duality_gap N ψ φ ξStar VStar βStar hmass
  have hNonnegStar :
      0 ≤ ∑ t : Fin τ, ∑ p ∈ N.feasiblePairs t,
          lamHat t p * apSlack N ψ φ ξStar VStar βStar t p.1 p.2 :=
    Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun p hp ↦
      mul_nonneg (hlam0 t p hp) (isAPFeasible_iff.mp hFeasStar t p hp)
  have hCapStar : apObj N ψ φ ξStar VStar βStar = N.optValue 0 N.cap := by
    rw [apObj_def, ← hStar 0 N.cap N.cap_mem_stateGrid]
  rw [apObj_def] at hStrongHat
  linarith

/-- Positive-period (`0 < t.val`) form of the quantitative `VStar`-weighted flow-imbalance lower
bound on `N.stateGrid`, eliminating `t = 0` via
`flowImbalance_zero_eq_zero_of_isDualMassConserved`. -/
theorem flowImbalance_pos_period_sum_ge_gap_on_stateGrid
    [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (ψ : Fin τ → (ιRes → ℝ) → ℝ)
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    {KStar : ℕ} {ξStar : Fin τ → ℝ} {VStar : Fin τ → Fin KStar → ℝ}
    {βStar : Fin KStar → ιRes → ℝ}
    (hStar : ∀ (t : Fin τ), ∀ x ∈ N.stateGrid,
      N.optValue t x = discreteApproxValue ψ φ ξStar VStar βStar t x)
    {KHat : ℕ} {βHat : Fin KHat → ιRes → ℝ} {ξHat : Fin τ → ℝ}
    {VHat : Fin τ → Fin KHat → ℝ} {lamHat : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ}
    (hPrimalHat : IsLinearizedAPOptimal N ψ φ βHat ξHat VHat)
    (hDualHat : IsDualOptimal N ψ φ βHat lamHat) :
    discreteApproxValue ψ φ ξHat VHat βHat 0 N.cap - N.optValue 0 N.cap ≤
      -(∑ t ∈ Finset.univ.filter (fun t : Fin τ ↦ 0 < t.val),
          ∑ k : Fin KStar, VStar t k * flowImbalance N φ lamHat t (βStar k)) := by
  have hBound := flowImbalance_weighted_sum_ge_gap_on_stateGrid N ψ φ hStar hPrimalHat hDualHat
  obtain ⟨_, hmass, -⟩ := isDualFeasible_iff.mp (isDualOptimal_iff.mp hDualHat).1
  have hSub :
      (∑ t ∈ Finset.univ.filter (fun t : Fin τ ↦ 0 < t.val),
          ∑ k : Fin KStar, VStar t k * flowImbalance N φ lamHat t (βStar k)) =
        ∑ t : Fin τ, ∑ k : Fin KStar, VStar t k * flowImbalance N φ lamHat t (βStar k) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun t _ hnot ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hnot
    have ht0 : t = 0 := Fin.ext hnot
    subst ht0
    simp [flowImbalance_zero_eq_zero_of_isDualMassConserved hmass]
  linarith

/-- Quantitative lower bound on the `VStar`-weighted flow imbalance in terms of the initial-state
optimality gap under global finite basis representability of `N.optValue`. -/
theorem flowImbalance_weighted_sum_ge_gap [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (ψ : Fin τ → (ιRes → ℝ) → ℝ)
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    {KStar : ℕ} {ξStar : Fin τ → ℝ} {VStar : Fin τ → Fin KStar → ℝ}
    {βStar : Fin KStar → ιRes → ℝ}
    (hStar : ∀ (t : Fin τ) (x : ιRes → ℕ),
      N.optValue t x = discreteApproxValue ψ φ ξStar VStar βStar t x)
    {KHat : ℕ} {βHat : Fin KHat → ιRes → ℝ} {ξHat : Fin τ → ℝ}
    {VHat : Fin τ → Fin KHat → ℝ} {lamHat : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ}
    (hPrimalHat : IsLinearizedAPOptimal N ψ φ βHat ξHat VHat)
    (hDualHat : IsDualOptimal N ψ φ βHat lamHat) :
    discreteApproxValue ψ φ ξHat VHat βHat 0 N.cap - N.optValue 0 N.cap ≤
      -(∑ t : Fin τ, ∑ k : Fin KStar, VStar t k * flowImbalance N φ lamHat t (βStar k)) :=
  flowImbalance_weighted_sum_ge_gap_on_stateGrid N ψ φ (fun t x _ ↦ hStar t x) hPrimalHat hDualHat

/-- Positive-period (`0 < t.val`) quantitative lower bound on the `VStar`-weighted flow imbalance
under global finite basis representability of `N.optValue`. -/
theorem flowImbalance_pos_period_sum_ge_gap [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (ψ : Fin τ → (ιRes → ℝ) → ℝ)
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    {KStar : ℕ} {ξStar : Fin τ → ℝ} {VStar : Fin τ → Fin KStar → ℝ}
    {βStar : Fin KStar → ιRes → ℝ}
    (hStar : ∀ (t : Fin τ) (x : ιRes → ℕ),
      N.optValue t x = discreteApproxValue ψ φ ξStar VStar βStar t x)
    {KHat : ℕ} {βHat : Fin KHat → ιRes → ℝ} {ξHat : Fin τ → ℝ}
    {VHat : Fin τ → Fin KHat → ℝ} {lamHat : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ}
    (hPrimalHat : IsLinearizedAPOptimal N ψ φ βHat ξHat VHat)
    (hDualHat : IsDualOptimal N ψ φ βHat lamHat) :
    discreteApproxValue ψ φ ξHat VHat βHat 0 N.cap - N.optValue 0 N.cap ≤
      -(∑ t ∈ Finset.univ.filter (fun t : Fin τ ↦ 0 < t.val),
          ∑ k : Fin KStar, VStar t k * flowImbalance N φ lamHat t (βStar k)) :=
  flowImbalance_pos_period_sum_ge_gap_on_stateGrid N ψ φ (fun t x _ ↦ hStar t x)
    hPrimalHat hDualHat

/-- Strengthened column-generation guarantee on `N.stateGrid`: whenever a strict initial-state
optimality gap remains under finite basis representability on `N.stateGrid`, at least one target
basis parameter `βStar k` has strictly positive `|flowImbalance|` at a period `t` with `0 < t.val`
(since initial-period flow imbalance vanishes identically under dual mass conservation). -/
theorem exists_pos_period_flowImbalance_pos_of_gap_on_stateGrid
    [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (ψ : Fin τ → (ιRes → ℝ) → ℝ)
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    {KStar : ℕ} {ξStar : Fin τ → ℝ} {VStar : Fin τ → Fin KStar → ℝ}
    {βStar : Fin KStar → ιRes → ℝ}
    (hStar : ∀ (t : Fin τ), ∀ x ∈ N.stateGrid,
      N.optValue t x = discreteApproxValue ψ φ ξStar VStar βStar t x)
    {KHat : ℕ} {βHat : Fin KHat → ιRes → ℝ} {ξHat : Fin τ → ℝ}
    {VHat : Fin τ → Fin KHat → ℝ} {lamHat : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ}
    (hPrimalHat : IsLinearizedAPOptimal N ψ φ βHat ξHat VHat)
    (hDualHat : IsDualOptimal N ψ φ βHat lamHat)
    (hGap : N.optValue 0 N.cap < discreteApproxValue ψ φ ξHat VHat βHat 0 N.cap) :
    ∃ (k : Fin KStar) (t : Fin τ), 0 < t.val ∧ |flowImbalance N φ lamHat t (βStar k)| > 0 := by
  by_contra hAll
  push Not at hAll
  have hBound := flowImbalance_pos_period_sum_ge_gap_on_stateGrid N ψ φ hStar hPrimalHat hDualHat
  have hSumZero :
      (∑ t ∈ Finset.univ.filter (fun t : Fin τ ↦ 0 < t.val),
          ∑ k : Fin KStar, VStar t k * flowImbalance N φ lamHat t (βStar k)) = 0 := by
    refine Finset.sum_eq_zero fun t ht ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    have hpos : 0 < t.val := (Finset.mem_filter.mp ht).2
    rw [abs_nonpos_iff.mp (hAll k t hpos), mul_zero]
  linarith

/-- Strengthened column-generation guarantee under global finite basis representability: whenever a
strict initial-state optimality gap remains, some target basis parameter `βStar k` and positive
period `0 < t.val` satisfy `|flowImbalance N φ lamHat t (βStar k)| > 0`. -/
theorem exists_pos_period_flowImbalance_pos_of_gap
    [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (ψ : Fin τ → (ιRes → ℝ) → ℝ)
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    {KStar : ℕ} {ξStar : Fin τ → ℝ} {VStar : Fin τ → Fin KStar → ℝ}
    {βStar : Fin KStar → ιRes → ℝ}
    (hStar : ∀ (t : Fin τ) (x : ιRes → ℕ),
      N.optValue t x = discreteApproxValue ψ φ ξStar VStar βStar t x)
    {KHat : ℕ} {βHat : Fin KHat → ιRes → ℝ} {ξHat : Fin τ → ℝ}
    {VHat : Fin τ → Fin KHat → ℝ} {lamHat : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ}
    (hPrimalHat : IsLinearizedAPOptimal N ψ φ βHat ξHat VHat)
    (hDualHat : IsDualOptimal N ψ φ βHat lamHat)
    (hGap : N.optValue 0 N.cap < discreteApproxValue ψ φ ξHat VHat βHat 0 N.cap) :
    ∃ (k : Fin KStar) (t : Fin τ), 0 < t.val ∧ |flowImbalance N φ lamHat t (βStar k)| > 0 :=
  exists_pos_period_flowImbalance_pos_of_gap_on_stateGrid N ψ φ (fun t x _ ↦ hStar t x)
    hPrimalHat hDualHat hGap

/-- If `N.optValue` admits a finite basis representation on `N.stateGrid` and an optimal
primal-dual pair `((ξHat, VHat), lamHat)` of the current approximation has strictly larger
initial-state value than `N.optValue 0 N.cap`, then at least one target basis parameter `βStar k`
has nonzero flow imbalance at some period `t`. -/
theorem exists_flowImbalance_pos_of_gap_on_stateGrid
    [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (ψ : Fin τ → (ιRes → ℝ) → ℝ)
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    {KStar : ℕ} {ξStar : Fin τ → ℝ} {VStar : Fin τ → Fin KStar → ℝ}
    {βStar : Fin KStar → ιRes → ℝ}
    (hStar : ∀ (t : Fin τ), ∀ x ∈ N.stateGrid,
      N.optValue t x = discreteApproxValue ψ φ ξStar VStar βStar t x)
    {KHat : ℕ} {βHat : Fin KHat → ιRes → ℝ} {ξHat : Fin τ → ℝ}
    {VHat : Fin τ → Fin KHat → ℝ} {lamHat : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ}
    (hPrimalHat : IsLinearizedAPOptimal N ψ φ βHat ξHat VHat)
    (hDualHat : IsDualOptimal N ψ φ βHat lamHat)
    (hGap : N.optValue 0 N.cap < discreteApproxValue ψ φ ξHat VHat βHat 0 N.cap) :
    ∃ (k : Fin KStar) (t : Fin τ), |flowImbalance N φ lamHat t (βStar k)| > 0 := by
  obtain ⟨k, t, _, hpos⟩ :=
    exists_pos_period_flowImbalance_pos_of_gap_on_stateGrid N ψ φ hStar hPrimalHat hDualHat hGap
  exact ⟨k, t, hpos⟩

/-- If `N.optValue` admits a finite basis representation `(ξStar, VStar, βStar)` and an optimal
primal-dual pair `((ξHat, VHat), lamHat)` of the current linearized approximation leaves a strict
optimality gap `N.optValue 0 N.cap < discreteApproxValue ψ φ ξHat VHat βHat 0 N.cap`, then some
basis parameter `βStar k` and period `t` satisfy `|flowImbalance N φ lamHat t (βStar k)| > 0`. -/
theorem exists_flowImbalance_pos_of_gap [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (ψ : Fin τ → (ιRes → ℝ) → ℝ)
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    {KStar : ℕ} {ξStar : Fin τ → ℝ} {VStar : Fin τ → Fin KStar → ℝ}
    {βStar : Fin KStar → ιRes → ℝ}
    (hStar : ∀ (t : Fin τ) (x : ιRes → ℕ),
      N.optValue t x = discreteApproxValue ψ φ ξStar VStar βStar t x)
    {KHat : ℕ} {βHat : Fin KHat → ιRes → ℝ} {ξHat : Fin τ → ℝ}
    {VHat : Fin τ → Fin KHat → ℝ} {lamHat : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ}
    (hPrimalHat : IsLinearizedAPOptimal N ψ φ βHat ξHat VHat)
    (hDualHat : IsDualOptimal N ψ φ βHat lamHat)
    (hGap : N.optValue 0 N.cap < discreteApproxValue ψ φ ξHat VHat βHat 0 N.cap) :
    ∃ (k : Fin KStar) (t : Fin τ), |flowImbalance N φ lamHat t (βStar k)| > 0 :=
  exists_flowImbalance_pos_of_gap_on_stateGrid N ψ φ (fun t x _ ↦ hStar t x)
    hPrimalHat hDualHat hGap

end ColumnGenerationTheorem

end Papers.arxiv_2502_16830

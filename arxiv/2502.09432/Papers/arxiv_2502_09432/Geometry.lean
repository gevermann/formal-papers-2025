module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Navdeep Kumar, Adarsh Gupta, Maxence
   Mohamed Elfatihi, Giorgia Ramponi, Kfir Yehuda Levy, Shie Mannor, "Dual Formulation for
   Non-Rectangular Lp Robust Markov Decision Processes", arXiv:2502.09432,
   https://arxiv.org/abs/2502.09432. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2502_09432.Defs

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Topology, Convexity, and Decomposition of $L_p$ Uncertainty Sets

This module establishes the topological, convex-analytic, and decompositional properties of
`sa`-rectangular, `s`-rectangular, and non-rectangular $L_p$ uncertainty sets from Section 3 and
Appendix C of
*Dual Formulation for Non-Rectangular $L_p$ Robust Markov Decision Processes* (`arXiv:2502.09432`).

## Main results

- `isCompact_pertDirSet`, `isCompact_radiusBallSet`, `isCompact_sRadiusBallSet`,
  `isCompact_policySet`, `convex_policySet`, `isCompact_saRectSet`, `isCompact_sRectSet`,
  `isCompact_nonRectSet`: compactness, nonemptiness, and convexity of the standing feasible sets.
- `continuousAt_matrix_inv`, `continuousAt_returnVal_kernel`, `continuousAt_returnVal_policy`:
  continuity of matrix inversion and discounted returns on valid kernels and policies.
- `nonRectSet_eq_iUnion_saRectSet`, `sRectSet_eq_iUnion_saRectSet`: Proposition
  `main:rs:Set:sa2nr` / `app:rs:Set:sa2nr` decomposing $\mathcal{U}_p$ and
  $\mathcal{U}^{\texttt{s}}_p$ into unions of `sa`-rectangular sets $\mathcal{U}^{\texttt{sa}}_p$.
- `robustReturn_nonRectSet_eq_iInf`, `robustReturn_sRectSet_eq_iInf`: Equation `main:eq:rr:BU`
  decomposing robust policy evaluation across `sa`-rectangular slices.
- `one_constraint_zeroOne_ip_iff`, `one_constraint_zeroOne_ip_literal_counterexample`: exact
  feasibility characterization for the single-constraint 0/1 integer program in Appendix C.2.
-/

public section

open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2502_09432

section TopologyAndCompactness

variable {ι S A : Type*}

/-- A coordinatewise bounded set in `ι → ℝ` is contained in `Metric.closedBall`. -/
private theorem subset_closedBall_of_lpNorm_le [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)] {β : ℝ}
    {T : Set (ι → ℝ)} (hT : ∀ v ∈ T, lpNorm p v ≤ β) :
    T ⊆ Metric.closedBall (0 : ι → ℝ) (max β 0) := by
  intro v hv
  rw [Metric.mem_closedBall, dist_zero_right]
  rw [pi_norm_le_iff_of_nonneg (le_max_right β 0)]
  intro i
  rw [Real.norm_eq_abs]
  exact (abs_le_lpNorm v i).trans ((hT v hv).trans (le_max_left β 0))

/-- Helper: `lpNorm p` of a zero function vanishes. -/
private theorem lpNorm_const_zero [Fintype ι] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    lpNorm p (fun _ : ι ↦ (0 : ℝ)) = 0 :=
  lpNorm_zero p

/-- The perturbation direction set `K_p = {k | ‖k‖_p ≤ 1 ∧ ∑ s, k s = 0}` is nonempty. -/
theorem nonempty_pertDirSet [Fintype S] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (pertDirSet (S := S) p).Nonempty := by
  refine ⟨0, ?_⟩
  rw [mem_pertDirSet]
  simp [lpNorm_zero]

/-- The perturbation direction set `K_p` is compact for `1 ≤ p`. -/
theorem isCompact_pertDirSet [Fintype S] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsCompact (pertDirSet (S := S) p) := by
  have hEq : pertDirSet (S := S) p =
      {k : S → ℝ | lpNorm p k ≤ 1} ∩ {k : S → ℝ | ∑ s, k s = 0} := by
    ext k; simp [mem_pertDirSet]
  have hclosed : IsClosed (pertDirSet (S := S) p) := by
    rw [hEq]
    have h1 : IsClosed {k : S → ℝ | lpNorm p k ≤ 1} :=
      isClosed_le (continuous_lpNorm p) continuous_const
    have h2 : IsClosed {k : S → ℝ | ∑ s, k s = 0} :=
      isClosed_eq (by fun_prop) continuous_const
    exact h1.inter h2
  have hsub : pertDirSet (S := S) p ⊆ Metric.closedBall (0 : S → ℝ) 1 := by
    have h := subset_closedBall_of_lpNorm_le (T := pertDirSet (S := S) p) (p := p) (β := 1)
      (fun k hk ↦ (mem_pertDirSet.mp hk).1)
    simpa using h
  exact (isCompact_closedBall (0 : S → ℝ) 1).of_isClosed_subset hclosed hsub

/-- The nonnegative radius ball `B_p(β)` is nonempty whenever `0 ≤ β`. -/
theorem nonempty_radiusBallSet [Fintype S] [Fintype A] {p : ℝ≥0∞} [Fact (1 ≤ p)] {β : ℝ}
    (hβ : 0 ≤ β) : (radiusBallSet (S := S) (A := A) p β).Nonempty := by
  refine ⟨fun _ _ ↦ 0, ?_⟩
  rw [mem_radiusBallSet]
  exact ⟨fun _ _ ↦ le_rfl, by rw [lpNorm_const_zero p]; exact hβ⟩

/-- The nonnegative radius ball `B_p(β)` is compact for `1 ≤ p`. -/
theorem isCompact_radiusBallSet [Fintype S] [Fintype A] (p : ℝ≥0∞) [Fact (1 ≤ p)] (β : ℝ) :
    IsCompact (radiusBallSet (S := S) (A := A) p β) := by
  have hEq : radiusBallSet (S := S) (A := A) p β =
      (⋂ s, ⋂ a, {b : S → A → ℝ | 0 ≤ b s a}) ∩
      {b : S → A → ℝ | lpNorm p (fun sa : S × A ↦ b sa.1 sa.2) ≤ β} := by
    ext b; simp [mem_radiusBallSet]
  have hclosed : IsClosed (radiusBallSet (S := S) (A := A) p β) := by
    rw [hEq]
    refine (isClosed_iInter fun s ↦ isClosed_iInter fun a ↦
      isClosed_le continuous_const (by fun_prop)).inter ?_
    exact isClosed_le (by fun_prop) continuous_const
  have hsub : radiusBallSet (S := S) (A := A) p β ⊆ Metric.closedBall 0 (max β 0) := by
    intro b hb
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [pi_norm_le_iff_of_nonneg (le_max_right β 0)]
    intro s
    rw [pi_norm_le_iff_of_nonneg (le_max_right β 0)]
    intro a
    rw [Real.norm_eq_abs]
    have hle := abs_le_lpNorm (p := p) (fun sa : S × A ↦ b sa.1 sa.2) (s, a)
    exact hle.trans ((mem_radiusBallSet.mp hb).2.trans (le_max_left β 0))
  exact (isCompact_closedBall (0 : S → A → ℝ) (max β 0)).of_isClosed_subset hclosed hsub

/-- The `s`-rectangular nonnegative radius set `B^s_p(β)` is nonempty whenever `∀ s, 0 ≤ β s`. -/
theorem nonempty_sRadiusBallSet [Fintype A] {p : ℝ≥0∞} [Fact (1 ≤ p)] {β : S → ℝ}
    (hβ : ∀ s, 0 ≤ β s) : (sRadiusBallSet (S := S) (A := A) p β).Nonempty := by
  refine ⟨fun _ _ ↦ 0, ?_⟩
  rw [mem_sRadiusBallSet]
  exact ⟨fun _ _ ↦ le_rfl, fun s ↦ by rw [lpNorm_const_zero p]; exact hβ s⟩

/-- The `s`-rectangular nonnegative radius set `B^s_p(β)` is compact for `1 ≤ p`. -/
theorem isCompact_sRadiusBallSet [Finite S] [Fintype A] (p : ℝ≥0∞) [Fact (1 ≤ p)] (β : S → ℝ) :
    IsCompact (sRadiusBallSet (S := S) (A := A) p β) := by
  have := Fintype.ofFinite S
  have hEq : sRadiusBallSet (S := S) (A := A) p β =
      (⋂ s, ⋂ a, {b : S → A → ℝ | 0 ≤ b s a}) ∩
      (⋂ s, {b : S → A → ℝ | lpNorm p (b s) ≤ β s}) := by
    ext b; simp [mem_sRadiusBallSet]
  have hclosed : IsClosed (sRadiusBallSet (S := S) (A := A) p β) := by
    rw [hEq]
    refine (isClosed_iInter fun s ↦ isClosed_iInter fun a ↦
      isClosed_le continuous_const (by fun_prop)).inter ?_
    exact isClosed_iInter fun s ↦ isClosed_le (by fun_prop) continuous_const
  let M : ℝ := ∑ s, max (β s) 0
  have hM : 0 ≤ M := Finset.sum_nonneg fun s _ ↦ le_max_right _ _
  have hsub : sRadiusBallSet (S := S) (A := A) p β ⊆ Metric.closedBall 0 M := by
    intro b hb
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [pi_norm_le_iff_of_nonneg hM]
    intro s
    rw [pi_norm_le_iff_of_nonneg hM]
    intro a
    rw [Real.norm_eq_abs]
    have hle := abs_le_lpNorm (p := p) (b s) a
    have hβs : β s ≤ M :=
      (le_max_left (β s) 0).trans
        (Finset.single_le_sum (fun s' _ ↦ le_max_right (β s') 0) (Finset.mem_univ s))
    exact hle.trans (((mem_sRadiusBallSet.mp hb).2 s).trans hβs)
  exact (isCompact_closedBall (0 : S → A → ℝ) M).of_isClosed_subset hclosed hsub

/-- The policy simplex `policySet S A` is nonempty whenever `A` is nonempty. -/
theorem nonempty_policySet [Fintype A] [Nonempty A] : (policySet S A).Nonempty := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty A›
  refine ⟨fun _ a ↦ if a = a₀ then 1 else 0, ?_⟩
  rw [mem_policySet, isPolicy_iff]
  intro s
  rw [isProbDist_iff]
  refine ⟨fun a ↦ by split_ifs <;> norm_num, ?_⟩
  simp

/-- The policy simplex `policySet S A` is compact. -/
theorem isCompact_policySet [Finite S] [Fintype A] : IsCompact (policySet S A) := by
  have := Fintype.ofFinite S
  have hclosed : IsClosed (policySet S A) := by
    have : policySet S A =
        (⋂ s, ⋂ a, {π : S → A → ℝ | 0 ≤ π s a}) ∩
        (⋂ s, {π : S → A → ℝ | ∑ a, π s a = 1}) := by
      ext π
      simp only [mem_policySet, isPolicy_iff, isProbDist_iff, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨fun s a ↦ (h s).1 a, fun s ↦ (h s).2⟩, fun ⟨h1, h2⟩ s ↦ ⟨h1 s, h2 s⟩⟩
    rw [this]
    refine (isClosed_iInter fun s ↦ isClosed_iInter fun a ↦
      isClosed_le continuous_const (by fun_prop)).inter ?_
    exact isClosed_iInter fun s ↦ isClosed_eq (by fun_prop) continuous_const
  have hsub : policySet S A ⊆ Metric.closedBall 0 1 := by
    intro π hπ
    have hpol := isPolicy_iff.mp (mem_policySet.mp hπ)
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro s
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro a
    rw [Real.norm_eq_abs, abs_of_nonneg ((isProbDist_iff.mp (hpol s)).1 a)]
    exact (hpol s).le_one a
  exact (isCompact_closedBall (0 : S → A → ℝ) 1).of_isClosed_subset hclosed hsub

/-- The policy simplex `policySet S A` is convex. -/
theorem convex_policySet [Fintype A] : Convex ℝ (policySet S A) := by
  intro π₁ hπ₁ π₂ hπ₂ a b ha hb hab
  rw [mem_policySet, isPolicy_iff] at hπ₁ hπ₂ ⊢
  intro s
  have h1 := isProbDist_iff.mp (hπ₁ s)
  have h2 := isProbDist_iff.mp (hπ₂ s)
  rw [isProbDist_iff]
  refine ⟨fun act ↦ add_nonneg (mul_nonneg ha (h1.1 act)) (mul_nonneg hb (h2.1 act)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h1.2, h2.2]
  linarith

/-- The nominal kernel belongs to `saRectSet Phat p β` whenever `HasUnitRowSums Phat` and
`∀ s a, 0 ≤ β s a`. -/
theorem self_mem_saRectSet [Fintype S] {Phat : S → A → S → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {β : S → A → ℝ} (hPhat : HasUnitRowSums Phat) (hβ : ∀ s a, 0 ≤ β s a) :
    Phat ∈ saRectSet Phat p β := by
  rw [mem_saRectSet]
  refine ⟨hPhat, fun s a ↦ ?_⟩
  simp only [sub_self]
  rw [lpNorm_const_zero p]
  exact hβ s a

/-- The nominal kernel belongs to `sRectSet Phat p β` whenever `HasUnitRowSums Phat` and
`∀ s, 0 ≤ β s`. -/
theorem self_mem_sRectSet [Fintype S] [Fintype A] {Phat : S → A → S → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {β : S → ℝ} (hPhat : HasUnitRowSums Phat) (hβ : ∀ s, 0 ≤ β s) :
    Phat ∈ sRectSet Phat p β := by
  rw [mem_sRectSet]
  refine ⟨hPhat, fun s ↦ ?_⟩
  simp only [sub_self]
  rw [lpNorm_const_zero p]
  exact hβ s

/-- The nominal kernel belongs to `nonRectSet Phat p β` whenever `HasUnitRowSums Phat` and
`0 ≤ β`. -/
theorem self_mem_nonRectSet [Fintype S] [Fintype A] {Phat : S → A → S → ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {β : ℝ} (hPhat : HasUnitRowSums Phat) (hβ : 0 ≤ β) :
    Phat ∈ nonRectSet Phat p β := by
  rw [mem_nonRectSet]
  refine ⟨hPhat, ?_⟩
  simp only [sub_self]
  rw [lpNorm_const_zero p]
  exact hβ

/-- Helper: any kernel within uniform coordinate distance `B ≥ 0` of `Phat` lies in the closed
ball of radius `‖Phat‖ + B` around `0`. -/
private theorem mem_closedBall_of_sub_le [Fintype S] [Fintype A]
    {P Phat : S → A → S → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hdiff : ∀ s a s', |P s a s' - Phat s a s'| ≤ B) :
    P ∈ Metric.closedBall (0 : S → A → S → ℝ) (‖Phat‖ + B) := by
  have hM : 0 ≤ ‖Phat‖ + B := add_nonneg (norm_nonneg _) hB
  rw [Metric.mem_closedBall, dist_zero_right]
  rw [pi_norm_le_iff_of_nonneg hM]; intro s
  rw [pi_norm_le_iff_of_nonneg hM]; intro a
  rw [pi_norm_le_iff_of_nonneg hM]; intro s'
  rw [Real.norm_eq_abs]
  have hPhat_le : |Phat s a s'| ≤ ‖Phat‖ := by
    calc |Phat s a s'| = ‖Phat s a s'‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖Phat s a‖ := norm_le_pi_norm (Phat s a) s'
      _ ≤ ‖Phat s‖ := norm_le_pi_norm (Phat s) a
      _ ≤ ‖Phat‖ := norm_le_pi_norm Phat s
  have htri : |P s a s'| ≤ |Phat s a s'| + |P s a s' - Phat s a s'| := by
    simpa using abs_add_le (Phat s a s') (P s a s' - Phat s a s')
  linarith [hdiff s a s']

/-- The `sa`-rectangular uncertainty set `saRectSet Phat p β` is compact for `1 ≤ p`. -/
theorem isCompact_saRectSet [Fintype S] [Finite A] (Phat : S → A → S → ℝ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (β : S → A → ℝ) :
    IsCompact (saRectSet Phat p β) := by
  have := Fintype.ofFinite A
  have hclosed : IsClosed (saRectSet Phat p β) := by
    have : saRectSet Phat p β =
        (⋂ s, ⋂ a, {P : S → A → S → ℝ | ∑ s', P s a s' = 1}) ∩
        (⋂ s, ⋂ a, {P : S → A → S → ℝ | lpNorm p (fun s' ↦ P s a s' - Phat s a s') ≤ β s a}) := by
      ext P
      simp [mem_saRectSet, hasUnitRowSums_iff]
    rw [this]
    refine (isClosed_iInter fun s ↦ isClosed_iInter fun a ↦
      isClosed_eq (by fun_prop) continuous_const).inter ?_
    exact isClosed_iInter fun s ↦ isClosed_iInter fun a ↦
      isClosed_le (by fun_prop) continuous_const
  let B : ℝ := ∑ s, ∑ a, max (β s a) 0
  have hB : 0 ≤ B := Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun a _ ↦ le_max_right _ _
  have hsub : saRectSet Phat p β ⊆ Metric.closedBall 0 (‖Phat‖ + B) := fun P hP ↦
    mem_closedBall_of_sub_le hB fun s a s' ↦ by
      have hdiff : |P s a s' - Phat s a s'| ≤ β s a :=
        (abs_le_lpNorm (p := p) (fun t ↦ P s a t - Phat s a t) s').trans
          ((mem_saRectSet.mp hP).2 s a)
      have hβ_le : β s a ≤ B :=
        calc β s a ≤ max (β s a) 0 := le_max_left _ _
          _ ≤ ∑ a₁, max (β s a₁) 0 :=
              Finset.single_le_sum (fun a₁ _ ↦ le_max_right _ _) (Finset.mem_univ a)
          _ ≤ B := Finset.single_le_sum (fun s₁ _ ↦ Finset.sum_nonneg fun a₁ _ ↦ le_max_right _ _)
              (Finset.mem_univ s)
      exact hdiff.trans hβ_le
  exact (isCompact_closedBall (0 : S → A → S → ℝ) (‖Phat‖ + B)).of_isClosed_subset hclosed hsub

/-- The `s`-rectangular uncertainty set `sRectSet Phat p β` is compact for `1 ≤ p`. -/
theorem isCompact_sRectSet [Fintype S] [Fintype A] (Phat : S → A → S → ℝ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (β : S → ℝ) :
    IsCompact (sRectSet Phat p β) := by
  have hclosed : IsClosed (sRectSet Phat p β) := by
    have : sRectSet Phat p β =
        (⋂ s, ⋂ a, {P : S → A → S → ℝ | ∑ s', P s a s' = 1}) ∩
        (⋂ s, {P : S → A → S → ℝ |
          lpNorm p (fun as' : A × S ↦ P s as'.1 as'.2 - Phat s as'.1 as'.2) ≤ β s}) := by
      ext P
      simp [mem_sRectSet, hasUnitRowSums_iff]
    rw [this]
    refine (isClosed_iInter fun s ↦ isClosed_iInter fun a ↦
      isClosed_eq (by fun_prop) continuous_const).inter ?_
    exact isClosed_iInter fun s ↦ isClosed_le (by fun_prop) continuous_const
  let B : ℝ := ∑ s, max (β s) 0
  have hB : 0 ≤ B := Finset.sum_nonneg fun s _ ↦ le_max_right _ _
  have hsub : sRectSet Phat p β ⊆ Metric.closedBall 0 (‖Phat‖ + B) := fun P hP ↦
    mem_closedBall_of_sub_le hB fun s a s' ↦ by
      have hdiff : |P s a s' - Phat s a s'| ≤ β s :=
        (abs_le_lpNorm (p := p)
          (fun as' : A × S ↦ P s as'.1 as'.2 - Phat s as'.1 as'.2) (a, s')).trans
          ((mem_sRectSet.mp hP).2 s)
      have hβ_le : β s ≤ B :=
        (le_max_left _ _).trans
          (Finset.single_le_sum (fun s₁ _ ↦ le_max_right _ _) (Finset.mem_univ s))
      exact hdiff.trans hβ_le
  exact (isCompact_closedBall (0 : S → A → S → ℝ) (‖Phat‖ + B)).of_isClosed_subset hclosed hsub

/-- The non-rectangular uncertainty set `nonRectSet Phat p β` is compact for `1 ≤ p`. -/
theorem isCompact_nonRectSet [Fintype S] [Fintype A] (Phat : S → A → S → ℝ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (β : ℝ) :
    IsCompact (nonRectSet Phat p β) := by
  have hclosed : IsClosed (nonRectSet Phat p β) := by
    have : nonRectSet Phat p β =
        (⋂ s, ⋂ a, {P : S → A → S → ℝ | ∑ s', P s a s' = 1}) ∩
        {P : S → A → S → ℝ |
          lpNorm p (fun sas' : (S × A) × S ↦
            P sas'.1.1 sas'.1.2 sas'.2 - Phat sas'.1.1 sas'.1.2 sas'.2) ≤ β} := by
      ext P
      simp [mem_nonRectSet, hasUnitRowSums_iff]
    rw [this]
    refine (isClosed_iInter fun s ↦ isClosed_iInter fun a ↦
      isClosed_eq (by fun_prop) continuous_const).inter ?_
    exact isClosed_le (by fun_prop) continuous_const
  have hsub : nonRectSet Phat p β ⊆ Metric.closedBall 0 (‖Phat‖ + max β 0) := fun P hP ↦
    mem_closedBall_of_sub_le (le_max_right β 0) fun s a s' ↦
      ((abs_le_lpNorm (p := p)
        (fun sas' : (S × A) × S ↦ P sas'.1.1 sas'.1.2 sas'.2 - Phat sas'.1.1 sas'.1.2 sas'.2)
        ((s, a), s')).trans (mem_nonRectSet.mp hP).2).trans (le_max_left β 0)
  exact (isCompact_closedBall (0 : S → A → S → ℝ) (‖Phat‖ + max β 0)).of_isClosed_subset hclosed
    hsub

/-- Convex combination of kernels with unit row sums has unit row sums. -/
private theorem hasUnitRowSums_convex [Fintype S] {P₁ P₂ : S → A → S → ℝ}
    (h1 : HasUnitRowSums P₁) (h2 : HasUnitRowSums P₂) {u v : ℝ} (huv : u + v = 1) :
    HasUnitRowSums (u • P₁ + v • P₂) := by
  rw [hasUnitRowSums_iff] at h1 h2 ⊢
  intro s a
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h1 s a, h2 s a]
  linarith

/-- Convexity of `saRectSet Phat p β` for `1 ≤ p`. -/
theorem convex_saRectSet [Fintype S] (Phat : S → A → S → ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (β : S → A → ℝ) : Convex ℝ (saRectSet Phat p β) := by
  intro P₁ hP₁ P₂ hP₂ u v hu hv huv
  rw [mem_saRectSet] at hP₁ hP₂ ⊢
  refine ⟨hasUnitRowSums_convex hP₁.1 hP₂.1 huv, fun s a ↦ ?_⟩
  have hEq : (fun s' ↦ (u • P₁ + v • P₂) s a s' - Phat s a s') =
      u • (fun s' ↦ P₁ s a s' - Phat s a s') + v • (fun s' ↦ P₂ s a s' - Phat s a s') := by
    ext s'
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc u * P₁ s a s' + v * P₂ s a s' - Phat s a s'
        = u * P₁ s a s' + v * P₂ s a s' - (u + v) * Phat s a s' := by rw [huv, one_mul]
      _ = u * (P₁ s a s' - Phat s a s') + v * (P₂ s a s' - Phat s a s') := by ring
  rw [hEq]
  calc lpNorm p (u • (fun s' ↦ P₁ s a s' - Phat s a s') +
          v • (fun s' ↦ P₂ s a s' - Phat s a s'))
      ≤ lpNorm p (u • (fun s' ↦ P₁ s a s' - Phat s a s')) +
          lpNorm p (v • (fun s' ↦ P₂ s a s' - Phat s a s')) := lpNorm_add_le _ _
    _ = u * lpNorm p (fun s' ↦ P₁ s a s' - Phat s a s') +
          v * lpNorm p (fun s' ↦ P₂ s a s' - Phat s a s') := by
          rw [lpNorm_smul, lpNorm_smul, abs_of_nonneg hu, abs_of_nonneg hv]
    _ ≤ u * β s a + v * β s a :=
          add_le_add (mul_le_mul_of_nonneg_left (hP₁.2 s a) hu)
            (mul_le_mul_of_nonneg_left (hP₂.2 s a) hv)
    _ = β s a := by rw [← add_mul, huv, one_mul]

/-- Convexity of `sRectSet Phat p β` for `1 ≤ p`. -/
theorem convex_sRectSet [Fintype S] [Fintype A] (Phat : S → A → S → ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (β : S → ℝ) : Convex ℝ (sRectSet Phat p β) := by
  intro P₁ hP₁ P₂ hP₂ u v hu hv huv
  rw [mem_sRectSet] at hP₁ hP₂ ⊢
  refine ⟨hasUnitRowSums_convex hP₁.1 hP₂.1 huv, fun s ↦ ?_⟩
  have hEq : (fun as' : A × S ↦ (u • P₁ + v • P₂) s as'.1 as'.2 - Phat s as'.1 as'.2) =
      u • (fun as' : A × S ↦ P₁ s as'.1 as'.2 - Phat s as'.1 as'.2) +
      v • (fun as' : A × S ↦ P₂ s as'.1 as'.2 - Phat s as'.1 as'.2) := by
    ext ⟨a, s'⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc u * P₁ s a s' + v * P₂ s a s' - Phat s a s'
        = u * P₁ s a s' + v * P₂ s a s' - (u + v) * Phat s a s' := by rw [huv, one_mul]
      _ = u * (P₁ s a s' - Phat s a s') + v * (P₂ s a s' - Phat s a s') := by ring
  rw [hEq]
  calc lpNorm p (u • (fun as' : A × S ↦ P₁ s as'.1 as'.2 - Phat s as'.1 as'.2) +
          v • (fun as' : A × S ↦ P₂ s as'.1 as'.2 - Phat s as'.1 as'.2))
      ≤ lpNorm p (u • (fun as' : A × S ↦ P₁ s as'.1 as'.2 - Phat s as'.1 as'.2)) +
          lpNorm p (v • (fun as' : A × S ↦ P₂ s as'.1 as'.2 - Phat s as'.1 as'.2)) :=
          lpNorm_add_le _ _
    _ = u * lpNorm p (fun as' : A × S ↦ P₁ s as'.1 as'.2 - Phat s as'.1 as'.2) +
          v * lpNorm p (fun as' : A × S ↦ P₂ s as'.1 as'.2 - Phat s as'.1 as'.2) := by
          rw [lpNorm_smul, lpNorm_smul, abs_of_nonneg hu, abs_of_nonneg hv]
    _ ≤ u * β s + v * β s :=
          add_le_add (mul_le_mul_of_nonneg_left (hP₁.2 s) hu)
            (mul_le_mul_of_nonneg_left (hP₂.2 s) hv)
    _ = β s := by rw [← add_mul, huv, one_mul]

/-- Convexity of `nonRectSet Phat p β` for `1 ≤ p`. -/
theorem convex_nonRectSet [Fintype S] [Fintype A] (Phat : S → A → S → ℝ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (β : ℝ) : Convex ℝ (nonRectSet Phat p β) := by
  intro P₁ hP₁ P₂ hP₂ u v hu hv huv
  rw [mem_nonRectSet] at hP₁ hP₂ ⊢
  refine ⟨hasUnitRowSums_convex hP₁.1 hP₂.1 huv, ?_⟩
  have hEq : (fun sas' : (S × A) × S ↦
        (u • P₁ + v • P₂) sas'.1.1 sas'.1.2 sas'.2 - Phat sas'.1.1 sas'.1.2 sas'.2) =
      u • (fun sas' : (S × A) × S ↦
        P₁ sas'.1.1 sas'.1.2 sas'.2 - Phat sas'.1.1 sas'.1.2 sas'.2) +
      v • (fun sas' : (S × A) × S ↦
        P₂ sas'.1.1 sas'.1.2 sas'.2 - Phat sas'.1.1 sas'.1.2 sas'.2) := by
    ext ⟨⟨s, a⟩, s'⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc u * P₁ s a s' + v * P₂ s a s' - Phat s a s'
        = u * P₁ s a s' + v * P₂ s a s' - (u + v) * Phat s a s' := by rw [huv, one_mul]
      _ = u * (P₁ s a s' - Phat s a s') + v * (P₂ s a s' - Phat s a s') := by ring
  rw [hEq]
  calc lpNorm p _
      ≤ lpNorm p (u • (fun sas' : (S × A) × S ↦
            P₁ sas'.1.1 sas'.1.2 sas'.2 - Phat sas'.1.1 sas'.1.2 sas'.2)) +
          lpNorm p (v • (fun sas' : (S × A) × S ↦
            P₂ sas'.1.1 sas'.1.2 sas'.2 - Phat sas'.1.1 sas'.1.2 sas'.2)) :=
          lpNorm_add_le _ _
    _ = u * lpNorm p (fun sas' : (S × A) × S ↦
            P₁ sas'.1.1 sas'.1.2 sas'.2 - Phat sas'.1.1 sas'.1.2 sas'.2) +
          v * lpNorm p (fun sas' : (S × A) × S ↦
            P₂ sas'.1.1 sas'.1.2 sas'.2 - Phat sas'.1.1 sas'.1.2 sas'.2) := by
          rw [lpNorm_smul, lpNorm_smul, abs_of_nonneg hu, abs_of_nonneg hv]
    _ ≤ u * β + v * β :=
          add_le_add (mul_le_mul_of_nonneg_left hP₁.2 hu) (mul_le_mul_of_nonneg_left hP₂.2 hv)
    _ = β := by rw [← add_mul, huv, one_mul]

/-- The matrix inverse `M ↦ M⁻¹` is continuous at every invertible finite real matrix. -/
theorem continuousAt_matrix_inv [Fintype S] [DecidableEq S] {M : Matrix S S ℝ}
    (hM : IsUnit M) : ContinuousAt (fun N : Matrix S S ℝ ↦ N⁻¹) M := by
  have hdet : M.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  have hcont_det : Continuous (fun N : Matrix S S ℝ ↦ N.det) :=
    Continuous.matrix_det continuous_id
  have hcont_adj : Continuous (fun N : Matrix S S ℝ ↦ N.adjugate) := by
    refine continuous_matrix fun i j ↦ ?_
    simp only [Matrix.adjugate_apply]
    refine Continuous.matrix_det (continuous_matrix fun r c ↦ ?_)
    by_cases h : r = j
    · subst h; simp only [Matrix.updateRow_self]; exact continuous_const
    · simp only [Matrix.updateRow_ne h]; exact (continuous_apply c).comp (continuous_apply r)
  have hfn : (fun N : Matrix S S ℝ ↦ N⁻¹) = fun N ↦ (N.det)⁻¹ • N.adjugate := by
    ext N i j
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hfn]
  have hinv_cont : ContinuousAt (fun N : Matrix S S ℝ ↦ (N.det)⁻¹) M :=
    (continuousAt_inv₀ hdet).comp hcont_det.continuousAt
  exact hinv_cont.smul hcont_adj.continuousAt

/-- `returnVal P R π γ μ` is continuous in `P` at every valid transition kernel `P`. -/
theorem continuousAt_returnVal_kernel [Fintype S] [DecidableEq S] [Fintype A]
    {P : S → A → S → ℝ} {R : S → A → ℝ} {π : S → A → ℝ} {γ : ℝ} {μ : S → ℝ}
    (hP : IsTransitionKernel P) (hπ : IsPolicy π) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ContinuousAt (fun Q ↦ returnVal Q R π γ μ) P := by
  have hunit : IsUnit (1 - γ • policyKernel P π) :=
    isUnit_one_sub_smul_of_rowStochastic (policyKernel_mem_rowStochastic hP hπ) hγ0 hγ1
  have hPker : Continuous (fun Q : S → A → S → ℝ ↦ 1 - γ • policyKernel Q π) := by
    refine continuous_matrix fun s s' ↦ ?_
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      policyKernel_apply]
    fun_prop
  have hD : ContinuousAt (fun Q ↦ occupancyMatrix Q π γ) P := by
    have hEq : (fun Q ↦ occupancyMatrix Q π γ) = fun Q ↦ (1 - γ • policyKernel Q π)⁻¹ :=
      funext fun Q ↦ occupancyMatrix_eq_inv Q π γ
    rw [hEq]
    exact ContinuousAt.comp (g := fun N : Matrix S S ℝ ↦ N⁻¹)
      (f := fun Q : S → A → S → ℝ ↦ 1 - γ • policyKernel Q π)
      (continuousAt_matrix_inv hunit) hPker.continuousAt
  let g : Matrix S S ℝ → ℝ := fun D ↦ ∑ s, μ s * ∑ s', D s s' * policyAvg π R s'
  have hg : Continuous g := by fun_prop
  have hEq_ret : (fun Q ↦ returnVal Q R π γ μ) = fun Q ↦ g (occupancyMatrix Q π γ) := by
    funext Q
    rw [returnVal_eq_dot, valueFn_eq_mulVec]
    simp only [g, dotProduct, Matrix.mulVec]
  rw [hEq_ret]
  exact hg.continuousAt.comp hD

/-- `returnVal P R π γ μ` is continuous in `π` at every valid policy `π`. -/
theorem continuousAt_returnVal_policy [Fintype S] [DecidableEq S] [Fintype A]
    {P : S → A → S → ℝ} {R : S → A → ℝ} {π : S → A → ℝ} {γ : ℝ} {μ : S → ℝ}
    (hP : IsTransitionKernel P) (hπ : IsPolicy π) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ContinuousAt (fun π' ↦ returnVal P R π' γ μ) π := by
  have hunit : IsUnit (1 - γ • policyKernel P π) :=
    isUnit_one_sub_smul_of_rowStochastic (policyKernel_mem_rowStochastic hP hπ) hγ0 hγ1
  have hPker : Continuous (fun π' : S → A → ℝ ↦ 1 - γ • policyKernel P π') := by
    refine continuous_matrix fun s s' ↦ ?_
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      policyKernel_apply]
    fun_prop
  have hD : ContinuousAt (fun π' ↦ occupancyMatrix P π' γ) π := by
    have hEq : (fun π' ↦ occupancyMatrix P π' γ) = fun π' ↦ (1 - γ • policyKernel P π')⁻¹ :=
      funext fun π' ↦ occupancyMatrix_eq_inv P π' γ
    rw [hEq]
    exact ContinuousAt.comp (g := fun N : Matrix S S ℝ ↦ N⁻¹)
      (f := fun π' : S → A → ℝ ↦ 1 - γ • policyKernel P π')
      (continuousAt_matrix_inv hunit) hPker.continuousAt
  let g : Matrix S S ℝ × (S → A → ℝ) → ℝ :=
    fun p ↦ ∑ s, μ s * ∑ s', p.1 s s' * ∑ a, p.2 s' a * R s' a
  have hg : Continuous g := by fun_prop
  have hEq_ret : (fun π' ↦ returnVal P R π' γ μ) =
      fun π' ↦ g (occupancyMatrix P π' γ, π') := by
    funext π'
    rw [returnVal_eq_dot, valueFn_eq_mulVec]
    simp only [g, dotProduct, Matrix.mulVec, policyAvg_apply]
  rw [hEq_ret]
  exact hg.continuousAt.comp (hD.prodMk continuousAt_id)

end TopologyAndCompactness

section Decomposition

variable {S A : Type*}

/-- Block `L_p` norm identity: the `L_p` norm of a vector indexed by `ι × κ` equals the `L_p`
norm of the vector of slice `L_p` norms. -/
theorem lpNorm_prod_eq_lpNorm_slices {ι κ : Type*} [Fintype ι] [Fintype κ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : ι × κ → ℝ) :
    lpNorm p f = lpNorm p (fun i : ι ↦ lpNorm p (fun k : κ ↦ f (i, k))) := by
  by_cases hp : p = ∞
  · subst hp
    rw [lpNorm_top, lpNorm_top]
    simp only [lpNorm_top]
    have hnonneg : ∀ i : ι, 0 ≤ ⨆ k : κ, |f (i, k)| := fun i ↦ by
      by_cases hκ : Nonempty κ
      · obtain ⟨k⟩ := hκ
        exact le_trans (abs_nonneg (f (i, k)))
          (le_ciSup (f := fun k' : κ ↦ |f (i, k')|) (Set.finite_range _).bddAbove k)
      · rw [not_nonempty_iff] at hκ
        simp
    simp_rw [abs_of_nonneg (hnonneg _)]
    by_cases hι : Nonempty ι
    · by_cases hκ : Nonempty κ
      · apply le_antisymm
        · refine ciSup_le fun ⟨i, k⟩ ↦ ?_
          exact (le_ciSup (f := fun k' : κ ↦ |f (i, k')|) (Set.finite_range _).bddAbove k).trans
            (le_ciSup (Set.finite_range (fun j : ι ↦ ⨆ k' : κ, |f (j, k')|)).bddAbove i)
        · refine ciSup_le fun i ↦ ciSup_le fun k ↦ ?_
          exact le_ciSup (Set.finite_range (fun x : ι × κ ↦ |f x|)).bddAbove (i, k)
      · rw [not_nonempty_iff] at hκ
        have : IsEmpty (ι × κ) := inferInstance
        simp
    · rw [not_nonempty_iff] at hι
      have : IsEmpty (ι × κ) := inferInstance
      simp
  · have hp_pos : 0 < p.toReal := by
      have h1 : (1 : ℝ≥0∞) ≤ p := Fact.out
      exact ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one h1)) hp
    rw [lpNorm_eq_sum hp_pos, lpNorm_eq_sum hp_pos]
    congr 1
    calc ∑ x : ι × κ, |f x| ^ p.toReal
        = ∑ i : ι, ∑ k : κ, |f (i, k)| ^ p.toReal := Fintype.sum_prod_type _
      _ = ∑ i : ι, |lpNorm p (fun k : κ ↦ f (i, k))| ^ p.toReal := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [abs_of_nonneg (lpNorm_nonneg p _), lpNorm_eq_sum hp_pos]
          rw [← Real.rpow_mul (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
          rw [one_div_mul_cancel (ne_of_gt hp_pos), Real.rpow_one]

/-- Monotonicity of `lpNorm p` for nonnegative entrywise bounds when `1 ≤ p`. -/
theorem lpNorm_le_lpNorm_of_abs_le {ι : Type*} [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u v : ι → ℝ} (h : ∀ i, |u i| ≤ |v i|) : lpNorm p u ≤ lpNorm p v := by
  by_cases hp : p = ∞
  · subst hp
    rw [lpNorm_top, lpNorm_top]
    by_cases hι : Nonempty ι
    · exact ciSup_mono (Set.finite_range _).bddAbove h
    · rw [not_nonempty_iff] at hι; simp
  · have hp_pos : 0 < p.toReal := by
      have h1 : (1 : ℝ≥0∞) ≤ p := Fact.out
      exact ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one h1)) hp
    rw [lpNorm_eq_sum hp_pos, lpNorm_eq_sum hp_pos]
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) ?_
      (by positivity)
    exact Finset.sum_le_sum fun i _ ↦
      Real.rpow_le_rpow (abs_nonneg _) (h i) (le_of_lt hp_pos)

/-- Proposition `main:rs:Set:sa2nr` / `app:rs:Set:sa2nr` (`main.tex:365–368, 945–959`):
Every non-rectangular `L_p` uncertainty set equals the union of `sa`-rectangular `L_p` uncertainty
sets over all nonnegative radius allocations `b ∈ B_p(β)`. -/
theorem nonRectSet_eq_iUnion_saRectSet [Fintype S] [Fintype A]
    (Phat : S → A → S → ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (β : ℝ) :
    nonRectSet Phat p β = ⋃ b ∈ radiusBallSet (S := S) (A := A) p β, saRectSet Phat p b := by
  ext P
  simp only [Set.mem_iUnion, exists_prop, mem_nonRectSet, mem_radiusBallSet, mem_saRectSet]
  constructor
  · rintro ⟨hunit, hnorm⟩
    let b : S → A → ℝ := fun s a ↦ lpNorm p (fun s' ↦ P s a s' - Phat s a s')
    refine ⟨b, ⟨fun s a ↦ lpNorm_nonneg p _, ?_⟩, hunit, fun s a ↦ le_rfl⟩
    have hblock := lpNorm_prod_eq_lpNorm_slices (p := p)
      (fun sas' : (S × A) × S ↦ P sas'.1.1 sas'.1.2 sas'.2 - Phat sas'.1.1 sas'.1.2 sas'.2)
    simpa [b, hblock] using hnorm
  · rintro ⟨b, ⟨hb0, hbnorm⟩, hunit, hslice⟩
    refine ⟨hunit, ?_⟩
    rw [lpNorm_prod_eq_lpNorm_slices (p := p)]
    refine (lpNorm_le_lpNorm_of_abs_le (p := p) (u := fun sa : S × A ↦
      lpNorm p (fun s' ↦ P sa.1 sa.2 s' - Phat sa.1 sa.2 s'))
      (v := fun sa : S × A ↦ b sa.1 sa.2) fun ⟨s, a⟩ ↦ ?_).trans hbnorm
    rw [abs_of_nonneg (lpNorm_nonneg p _), abs_of_nonneg (hb0 s a)]
    exact hslice s a

/-- `s`-rectangular decomposition (Appendix D, `main.tex:1135, 1176`): every `s`-rectangular `L_p`
uncertainty set equals the union of `sa`-rectangular sets over `b ∈ B^s_p(β)`. -/
theorem sRectSet_eq_iUnion_saRectSet [Fintype S] [Fintype A]
    (Phat : S → A → S → ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (β : S → ℝ) :
    sRectSet Phat p β = ⋃ b ∈ sRadiusBallSet (S := S) (A := A) p β, saRectSet Phat p b := by
  ext P
  simp only [Set.mem_iUnion, exists_prop, mem_sRectSet, mem_sRadiusBallSet, mem_saRectSet]
  constructor
  · rintro ⟨hunit, hnorm⟩
    let b : S → A → ℝ := fun s a ↦ lpNorm p (fun s' ↦ P s a s' - Phat s a s')
    refine ⟨b, ⟨fun s a ↦ lpNorm_nonneg p _, fun s ↦ ?_⟩, hunit, fun s a ↦ le_rfl⟩
    have hblock := lpNorm_prod_eq_lpNorm_slices (p := p)
      (fun as' : A × S ↦ P s as'.1 as'.2 - Phat s as'.1 as'.2)
    simpa [b, hblock] using hnorm s
  · rintro ⟨b, ⟨hb0, hbnorm⟩, hunit, hslice⟩
    refine ⟨hunit, fun s ↦ ?_⟩
    rw [lpNorm_prod_eq_lpNorm_slices (p := p)]
    refine (lpNorm_le_lpNorm_of_abs_le (p := p) (u := fun a : A ↦
      lpNorm p (fun s' ↦ P s a s' - Phat s a s'))
      (v := b s) fun a ↦ ?_).trans (hbnorm s)
    rw [abs_of_nonneg (lpNorm_nonneg p _), abs_of_nonneg (hb0 s a)]
    exact hslice s a

/-- Helper: infimum over a nonempty union equals the iterated infimum when uniformly bounded
below. -/
private theorem sInf_image_biUnion_eq {α β : Type*} {I : Set α} {F : α → Set β} {f : β → ℝ}
    {M : ℝ} (hI : I.Nonempty) (hF : ∀ i ∈ I, (F i).Nonempty)
    (hM : ∀ i ∈ I, ∀ x ∈ F i, M ≤ f x) :
    sInf (f '' (⋃ i ∈ I, F i)) = sInf ((fun i ↦ sInf (f '' F i)) '' I) := by
  have hBddAll : BddBelow (f '' (⋃ i ∈ I, F i)) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rcases Set.mem_iUnion₂.mp hx with ⟨i, hi, hxi⟩
    exact hM i hi x hxi
  have hBddSlice : ∀ i ∈ I, BddBelow (f '' F i) := fun i hi ↦
    ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact hM i hi x hx⟩
  have hBddOuter : BddBelow ((fun i ↦ sInf (f '' F i)) '' I) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨i, hi, rfl⟩
    exact le_csInf ((hF i hi).image f) (by rintro _ ⟨x, hx, rfl⟩; exact hM i hi x hx)
  apply le_antisymm
  · refine le_csInf (hI.image _) ?_
    rintro _ ⟨i, hi, rfl⟩
    exact csInf_le_csInf hBddAll ((hF i hi).image f)
      (Set.image_mono (Set.subset_biUnion_of_mem hi))
  · obtain ⟨i₀, hi₀⟩ := hI
    have hNE : (f '' (⋃ i ∈ I, F i)).Nonempty :=
      ((hF i₀ hi₀).mono (Set.subset_biUnion_of_mem hi₀)).image f
    refine le_csInf hNE ?_
    rintro _ ⟨x, hx, rfl⟩
    rcases Set.mem_iUnion₂.mp hx with ⟨i, hi, hxi⟩
    exact (csInf_le hBddOuter ⟨i, hi, rfl⟩).trans
      (csInf_le (hBddSlice i hi) ⟨x, hxi, rfl⟩)

/-- Helper: every entry of `R` is bounded in absolute value by `∑ s, ∑ a, |R s a|`. -/
private theorem abs_reward_le_sum [Fintype S] [Fintype A] (R : S → A → ℝ) (s : S) (a : A) :
    |R s a| ≤ ∑ s', ∑ a', |R s' a'| := by
  have h1 : |R s a| ≤ ∑ a', |R s a'| :=
    Finset.single_le_sum (f := fun a' ↦ |R s a'|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)
  have h2 : ∑ a', |R s a'| ≤ ∑ s', ∑ a', |R s' a'| :=
    Finset.single_le_sum (f := fun s' ↦ ∑ a', |R s' a'|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ s)
  exact h1.trans h2

/-- Equation `main:eq:rr:BU` (`main.tex:371`): robust policy evaluation over a non-rectangular `L_p`
uncertainty set decomposes into an infimum over `sa`-rectangular slices `b ∈ B_p(β)`. -/
theorem robustReturn_nonRectSet_eq_iInf [Fintype S] [DecidableEq S] [Fintype A]
    {Phat : S → A → S → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {β : ℝ}
    {R : S → A → ℝ} {π : S → A → ℝ} {γ : ℝ} {μ : S → ℝ}
    (hPhat : HasUnitRowSums Phat) (hβ : 0 ≤ β)
    (hValid : ValidUncertaintySet (nonRectSet Phat p β))
    (hπ : IsPolicy π) (hμ : IsProbDist μ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    robustReturn (nonRectSet Phat p β) R π γ μ =
      sInf ((fun b ↦ robustReturn (saRectSet Phat p b) R π γ μ) '' radiusBallSet p β) := by
  rw [robustReturn_eq_sInf, nonRectSet_eq_iUnion_saRectSet]
  simp_rw [robustReturn_eq_sInf]
  let B : ℝ := ∑ s, ∑ a, |R s a|
  refine sInf_image_biUnion_eq (M := (-B) / (1 - γ)) (nonempty_radiusBallSet hβ)
    (fun b hb ↦ ⟨Phat, self_mem_saRectSet hPhat (mem_radiusBallSet.mp hb).1⟩) ?_
  intro b hb P hP
  have hP_nr : P ∈ nonRectSet Phat p β := by
    rw [nonRectSet_eq_iUnion_saRectSet]
    exact Set.mem_biUnion hb hP
  have hbound := returnVal_bounds (validUncertaintySet_iff.mp hValid P hP_nr) hπ hμ
    (R := R) (m := -B) (M := B)
    (fun s a ↦ by linarith [neg_abs_le (R s a), abs_reward_le_sum R s a])
    (fun s a ↦ (le_abs_self (R s a)).trans (abs_reward_le_sum R s a)) hγ0 hγ1
  exact hbound.1

/-- `s`-rectangular robust policy evaluation decomposes into an infimum over `sa`-rectangular slices
`b ∈ B^s_p(β)`. -/
theorem robustReturn_sRectSet_eq_iInf [Fintype S] [DecidableEq S] [Fintype A]
    {Phat : S → A → S → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {β : S → ℝ}
    {R : S → A → ℝ} {π : S → A → ℝ} {γ : ℝ} {μ : S → ℝ}
    (hPhat : HasUnitRowSums Phat) (hβ : ∀ s, 0 ≤ β s)
    (hValid : ValidUncertaintySet (sRectSet Phat p β))
    (hπ : IsPolicy π) (hμ : IsProbDist μ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    robustReturn (sRectSet Phat p β) R π γ μ =
      sInf ((fun b ↦ robustReturn (saRectSet Phat p b) R π γ μ) '' sRadiusBallSet p β) := by
  rw [robustReturn_eq_sInf, sRectSet_eq_iUnion_saRectSet]
  simp_rw [robustReturn_eq_sInf]
  let B : ℝ := ∑ s, ∑ a, |R s a|
  refine sInf_image_biUnion_eq (M := (-B) / (1 - γ)) (nonempty_sRadiusBallSet hβ)
    (fun b hb ↦ ⟨Phat, self_mem_saRectSet hPhat (mem_sRadiusBallSet.mp hb).1⟩) ?_
  intro b hb P hP
  have hP_sr : P ∈ sRectSet Phat p β := by
    rw [sRectSet_eq_iUnion_saRectSet]
    exact Set.mem_biUnion hb hP
  have hbound := returnVal_bounds (validUncertaintySet_iff.mp hValid P hP_sr) hπ hμ
    (R := R) (m := -B) (M := B)
    (fun s a ↦ by linarith [neg_abs_le (R s a), abs_reward_le_sum R s a])
    (fun s a ↦ (le_abs_self (R s a)).trans (abs_reward_le_sum R s a)) hγ0 hγ1
  exact hbound.1

end Decomposition

section SingleConstraintIP

/-- Exact feasibility characterization of the single-constraint 0/1 integer program from
Appendix C.2 (`main.tex:1043–1050`):
`∃ x ∈ {0, 1}^n, ∑ i, x i ≤ g ∧ ∑ i, c i * x i ≤ ζ` holds iff `0 ≤ g` and there is a subset `I`
of at most `g.toNat` negative coordinates of `c` with `∑ i ∈ I, c i ≤ ζ`. -/
theorem one_constraint_zeroOne_ip_iff {n : ℕ} (c : Fin n → ℤ) (g ζ : ℤ) :
    (∃ x : Fin n → ℤ, (∀ i, x i = 0 ∨ x i = 1) ∧ (∑ i, x i) ≤ g ∧ (∑ i, c i * x i) ≤ ζ) ↔
      0 ≤ g ∧ ∃ I : Finset (Fin n),
        (∀ i ∈ I, c i < 0) ∧ (I.card : ℤ) ≤ g ∧ (∑ i ∈ I, c i) ≤ ζ := by
  classical
  constructor
  · rintro ⟨x, hx01, hxg, hxζ⟩
    have hx_nn : ∀ i, 0 ≤ x i := fun i ↦ by rcases hx01 i with h | h <;> omega
    have hg0 : 0 ≤ g := (Finset.sum_nonneg fun i _ ↦ hx_nn i).trans hxg
    let I : Finset (Fin n) := Finset.univ.filter fun i ↦ x i = 1 ∧ c i < 0
    refine ⟨hg0, I, fun i hi ↦ (Finset.mem_filter.mp hi).2.2, ?_, ?_⟩
    · calc (I.card : ℤ) = ∑ i ∈ I, (1 : ℤ) := by simp
        _ = ∑ i ∈ I, x i := Finset.sum_congr rfl fun i hi ↦ ((Finset.mem_filter.mp hi).2.1).symm
        _ ≤ ∑ i : Fin n, x i :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun i _ _ ↦ hx_nn i
        _ ≤ g := hxg
    · have hsum_split : ∑ i : Fin n, c i * x i =
          (∑ i ∈ I, c i * x i) + ∑ i ∈ Finset.univ \ I, c i * x i :=
        (Finset.sum_sdiff (Finset.subset_univ I)).symm.trans (add_comm _ _)
      have hI : ∑ i ∈ I, c i * x i = ∑ i ∈ I, c i :=
        Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2.1, mul_one]
      have hrest : 0 ≤ ∑ i ∈ Finset.univ \ I, c i * x i := by
        refine Finset.sum_nonneg fun i hi ↦ ?_
        have hnotI : ¬(x i = 1 ∧ c i < 0) := by
          have := (Finset.mem_sdiff.mp hi).2
          simpa [I] using this
        rcases hx01 i with h0 | h1
        · simp [h0]
        · have hc : 0 ≤ c i := by omega
          rw [h1, mul_one]; exact hc
      linarith
  · rintro ⟨_, I, _, hIcard, hIζ⟩
    refine ⟨fun i ↦ if i ∈ I then 1 else 0, fun i ↦ by dsimp only; split_ifs <;> simp, ?_, ?_⟩
    · simpa using hIcard
    · simpa [Finset.sum_ite, Finset.filter_mem_eq_inter] using hIζ

/-- Counterexample to the two typos in Appendix C.2 (`main.tex:1048–1049`):
(1) for `g = 0, ζ = -1`, the problem is infeasible (not "yes");
(2) for `g = 1, c = (1, 1), ζ = 0`, `x = (0, 0)` is feasible even though the sum of the `g = 1`
smallest coordinate of `c` is `1 > 0`. -/
theorem one_constraint_zeroOne_ip_literal_counterexample :
    (¬ ∃ x : Fin 2 → ℤ, (∀ i, x i = 0 ∨ x i = 1) ∧ (∑ i, x i) ≤ 0 ∧
        (∑ i, (fun _ : Fin 2 ↦ (1 : ℤ)) i * x i) ≤ -1) ∧
    (∃ x : Fin 2 → ℤ, (∀ i, x i = 0 ∨ x i = 1) ∧ (∑ i, x i) ≤ 1 ∧
        (∑ i, (fun _ : Fin 2 ↦ (1 : ℤ)) i * x i) ≤ 0) := by
  constructor
  · rintro ⟨x, hx01, _, hxζ⟩
    have h0 : 0 ≤ x 0 := by rcases hx01 0 with h | h <;> omega
    have h1 : 0 ≤ x 1 := by rcases hx01 1 with h | h <;> omega
    simp [Fin.sum_univ_two] at hxζ
    omega
  · refine ⟨fun _ ↦ 0, fun _ ↦ Or.inl rfl, ?_, ?_⟩ <;> simp

end SingleConstraintIP

end Papers.arxiv_2502_09432

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danial Davarnia, Mohammadreza Kiaghadi, "A
   Graphical Global Optimization Framework for Parameter Estimation of Statistical Models with
   Nonconvex Regularization Functions", arXiv:2505.03899, https://arxiv.org/abs/2505.03899v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03899.AlgorithmDD
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Spatial Branch-and-Cut: Monotonicity and Hausdorff Convergence

This module formalizes the spatial branch-and-cut (SB&C) monotonicity and Hausdorff convergence
results for unit-width decision diagram relaxations from Danial Davarnia and Mohammadreza Kiaghadi,
*A Graphical Global Optimization Framework for Parameter Estimation of Statistical Models with
Nonconvex Regularization Functions* (`arXiv:2505.03899v1`), under standard Lean axioms.

For a single sub-interval `[l i, u i]` in every coordinate, the top-down decision diagram
`singleIntervalDD` has width `1`, and its solution set is either empty (when the total lower-bound
step sum exceeds `β`) or precisely the $2^n$ corners of the box `boxSet l u`. Under spatial
branching ($P_2 \subseteq P_1$), the convex hull of the solution set shrinks monotonically. As
nested boxes $P_j$ converge in Hausdorff distance to a singleton $\{\tilde{x}\}$, the convex hulls
$\mathrm{conv}(\mathrm{Sol}(\mathcal{D}_j))$ converge in Hausdorff distance to $\{\tilde{x}\}$
when $\tilde{x}$ is feasible, and when every coordinate component $\eta_i$ is lower semicontinuous
and $\eta(\tilde{x}) > \beta$, all solution sets $\mathrm{Sol}(\mathcal{D}_j)$ vanish from some
index onward.

## Main declarations

* `Papers.arxiv_2505_03899.singleIntervalDD`, `Papers.arxiv_2505_03899.totalStateStep`:
  single-interval specialization of `algDD` and its total lower-bound state increment across all
  coordinates.
* `Papers.arxiv_2505_03899.singleIntervalDD_stateSet_eq`,
  `Papers.arxiv_2505_03899.singleIntervalDD_width`,
  `Papers.arxiv_2505_03899.singleIntervalDD_solSet_eq_empty_of_gt`,
  `Papers.arxiv_2505_03899.singleIntervalDD_solSet_eq_boxCorners_of_le`,
  `Papers.arxiv_2505_03899.convexHull_singleIntervalDD_solSet_eq_boxSet_of_le`,
  `Papers.arxiv_2505_03899.convexHull_singleIntervalDD_solSet_subset_boxSet`: exact width-1
  characterization and solution-set / convex-hull dichotomy for `singleIntervalDD`.
* `Papers.arxiv_2505_03899.prop_spatialBB`,
  `Papers.arxiv_2505_03899.prop_spatialBB_of_bounds`: monotonicity of
  `convexHull ℝ ((singleIntervalDD n η β l u).solSet hn)` under box inclusion $P_2 \subseteq P_1$.
* `Papers.arxiv_2505_03899.tendsto_bounds_of_hausdorffDist_singleton`,
  `Papers.arxiv_2505_03899.mem_boxSet_of_hausdorffDist_tendsto`: convergence of lower and upper
  box endpoints and limit-point membership from Hausdorff convergence to a singleton.
* `Papers.arxiv_2505_03899.prop_convergence_mem`,
  `Papers.arxiv_2505_03899.prop_convergence_notMem`,
  `Papers.arxiv_2505_03899.prop_convergence`: Hausdorff convergence to $\{\tilde{x}\}$ on feasible
  limits and finite-step pruning on infeasible limits under coordinatewise lower semicontinuity,
  together with `prop_convergence_scad`, `prop_convergence_l0`, `prop_convergence_lp`, and
  `prop_convergence_mcp`.
* `Papers.arxiv_2505_03899.shrinkOrigin_prop_convergence_mem`,
  `Papers.arxiv_2505_03899.shrinkOne_prop_convergence_notMem_l0`,
  `Papers.arxiv_2505_03899.shrinkOne_prop_convergence_notMem_scad`: concrete 2D nested-box
  non-vacuity witnesses for $\ell_0$ and SCAD $(1, 3)$ penalties.

## Source correspondence

Corresponds to `sample_paper.tex` (`arXiv:2505.03899v1`):
* Section 5, Proposition 6 and Supplementary
  Section 7.4: `singleIntervalDD`, `totalStateStep`, `singleIntervalDD_width`,
  `singleIntervalDD_solSet_eq_empty_of_gt`, `singleIntervalDD_solSet_eq_boxCorners_of_le`,
  `prop_spatialBB`, `prop_spatialBB_of_bounds`.
* Section 5, Proposition 7 and Supplementary
  Section 7.5: `tendsto_bounds_of_hausdorffDist_singleton`, `mem_boxSet_of_hausdorffDist_tendsto`,
  `prop_convergence_mem`, `prop_convergence_notMem`, `prop_convergence`, `prop_convergence_scad`,
  `prop_convergence_l0`, `prop_convergence_lp`, `prop_convergence_mcp`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace Papers.arxiv_2505_03899

/-! ### 1. Single-interval decision diagrams and width-one dichotomy -/

section SingleIntervalDD

/-- The top-down decision diagram constructed using a single interval `[l i, u i]` in every
coordinate `i : Fin n`. -/
noncomputable def singleIntervalDD (n : ℕ) (η : Fin n → ℝ → ℝ) (β : ℝ) (l u : Fin n → ℝ) :
    DecisionDiagram n :=
  algDD n η β (fun _ ↦ Unit) (fun i _ ↦ l i) (fun i _ ↦ u i)

lemma singleIntervalDD_def (n : ℕ) (η : Fin n → ℝ → ℝ) (β : ℝ) (l u : Fin n → ℝ) :
    singleIntervalDD n η β l u = algDD n η β (fun _ ↦ Unit) (fun i _ ↦ l i) (fun i _ ↦ u i) :=
  rfl

/-- The total lower-bound state increment across all `n` coordinates on the box `[l, u]`. -/
noncomputable def totalStateStep {n : ℕ} (η : Fin n → ℝ → ℝ) (l u : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, stateStep (η i) (l i) (u i)

lemma totalStateStep_def {n : ℕ} (η : Fin n → ℝ → ℝ) (l u : Fin n → ℝ) :
    totalStateStep η l u = ∑ i : Fin n, stateStep (η i) (l i) (u i) :=
  rfl

/-- For any scale family `η`, `totalStateStep η l u` is nonnegative. -/
theorem totalStateStep_nonneg {n : ℕ} {η : Fin n → ℝ → ℝ} (hη : IsScaleFamily η)
    (l u : Fin n → ℝ) : 0 ≤ totalStateStep η l u :=
  Finset.sum_nonneg fun i _ ↦ stateStep_nonneg (hη i) (l i) (u i)

/-- Underestimation property of `totalStateStep`: for any `x ∈ boxSet l u`,
`totalStateStep η l u ≤ scaleEval η x`. -/
theorem totalStateStep_le_scaleEval_of_mem_boxSet {n : ℕ} {η : Fin n → ℝ → ℝ}
    (hη : IsScaleFamily η) {l u x : Fin n → ℝ} (hx : x ∈ boxSet l u) :
    totalStateStep η l u ≤ scaleEval η x :=
  Finset.sum_le_sum fun i _ ↦ stateStep_le_of_mem_Icc (hη i) (hx i)

/-- Monotonicity of `totalStateStep` under coordinatewise interval inclusion
`[l₂ i, u₂ i] ⊆ [l₁ i, u₁ i]` with `l₂ i ≤ u₂ i`. -/
theorem totalStateStep_le_of_bounds {n : ℕ} {η : Fin n → ℝ → ℝ} (hη : IsScaleFamily η)
    {l₁ u₁ l₂ u₂ : Fin n → ℝ} (hbounds : ∀ i, l₁ i ≤ l₂ i ∧ u₂ i ≤ u₁ i)
    (hlu₂ : ∀ i, l₂ i ≤ u₂ i) :
    totalStateStep η l₁ u₁ ≤ totalStateStep η l₂ u₂ :=
  Finset.sum_le_sum fun i _ ↦
    stateStep_le_of_subset (hη i) (hbounds i).1 (hbounds i).2 (hlu₂ i)

/-- Monotonicity of `totalStateStep` under nonempty box inclusion `boxSet l₂ u₂ ⊆ boxSet l₁ u₁`. -/
theorem totalStateStep_le_of_subset {n : ℕ} {η : Fin n → ℝ → ℝ} (hη : IsScaleFamily η)
    {l₁ u₁ l₂ u₂ : Fin n → ℝ} (hlu₂ : ∀ i, l₂ i ≤ u₂ i)
    (hsub : boxSet l₂ u₂ ⊆ boxSet l₁ u₁) :
    totalStateStep η l₁ u₁ ≤ totalStateStep η l₂ u₂ :=
  totalStateStep_le_of_bounds hη ((boxSet_subset_boxSet_iff hlu₂).mp hsub) hlu₂

/-- In `singleIntervalDD`, every layer `k ≤ n` has a singleton state set containing the partial sum
of the first `k` univariate `stateStep` values. -/
theorem singleIntervalDD_stateSet_eq {n : ℕ} (η : Fin n → ℝ → ℝ) (l u : Fin n → ℝ) :
    ∀ {k : ℕ} (hk : k ≤ n),
      algDDStateSet η (fun _ ↦ Unit) (fun i _ ↦ l i) (fun i _ ↦ u i) k =
        {∑ i : Fin k, stateStep (η ⟨i.1, lt_of_lt_of_le i.isLt hk⟩)
          (l ⟨i.1, lt_of_lt_of_le i.isLt hk⟩) (u ⟨i.1, lt_of_lt_of_le i.isLt hk⟩)}
  | 0, _ => by simp
  | k + 1, hk => by
      have hk' : k < n := Nat.lt_of_succ_le hk
      have ih := singleIntervalDD_stateSet_eq η l u hk'.le
      ext t
      rw [mem_algDDStateSet_succ_iff hk', ih]
      simp only [Finset.mem_singleton, exists_eq_left, exists_const, Fin.sum_univ_castSucc,
        Fin.val_castSucc, Fin.val_last]
      exact eq_comm

/-- Every layer of `singleIntervalDD n η β l u` has width `1` when `0 < n`. -/
theorem singleIntervalDD_layerWidth {n : ℕ} (hn : 0 < n) (η : Fin n → ℝ → ℝ) (β : ℝ)
    (l u : Fin n → ℝ) (i : Fin (n + 1)) :
    (singleIntervalDD n η β l u).layerWidth i = 1 := by
  refine Fin.lastCases ?_ ?_ i
  · rw [singleIntervalDD_def, algDD_layerWidth_last hn]
  · intro k
    rw [singleIntervalDD_def, algDD_layerWidth_eq_card_stateSet hn,
      singleIntervalDD_stateSet_eq _ _ _ k.isLt.le, Finset.card_singleton]

/-- A single-interval decision diagram `singleIntervalDD n η β l u` has width `1` whenever
`0 < n`. -/
theorem singleIntervalDD_width {n : ℕ} (hn : 0 < n) (η : Fin n → ℝ → ℝ) (β : ℝ)
    (l u : Fin n → ℝ) : (singleIntervalDD n η β l u).width = 1 := by
  apply le_antisymm
  · rw [DecisionDiagram.width_le_iff]
    intro i
    rw [singleIntervalDD_layerWidth hn η β l u i]
  · calc 1 = (singleIntervalDD n η β l u).layerWidth 0 :=
          (singleIntervalDD_layerWidth hn η β l u 0).symm
      _ ≤ (singleIntervalDD n η β l u).width :=
          DecisionDiagram.layerWidth_le_width _ 0

private lemma sum_pred_add_last_eq_totalStateStep {n : ℕ} (hn : 0 < n) (η : Fin n → ℝ → ℝ)
    (l u : Fin n → ℝ) :
    (∑ i : Fin (n - 1), stateStep (η ⟨i.1, by omega⟩) (l ⟨i.1, by omega⟩) (u ⟨i.1, by omega⟩)) +
      stateStep (η ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) (l ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
        (u ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) = totalStateStep η l u := by
  rw [totalStateStep_def]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Fin.sum_univ_castSucc]
  rfl

private lemma singleIntervalDD_arcLayer_step {n : ℕ} {η : Fin n → ℝ → ℝ} {β : ℝ}
    {l u : Fin n → ℝ} (k : Fin n) (hk : k.1 + 1 < n)
    (s : { s : ℝ // s ∈ algDDStateSet η (fun _ ↦ Unit) (fun i _ ↦ l i) (fun i _ ↦ u i) k.1 })
    (j : Unit) (isUpper : Bool) :
    (singleIntervalDD n η β l u).arcLayer (AlgDDArc.step k hk s j isUpper) = k :=
  rfl

private lemma singleIntervalDD_arcLayer_term {n : ℕ} {η : Fin n → ℝ → ℝ} {β : ℝ}
    {l u : Fin n → ℝ} (hn' : 0 < n)
    (s : { s : ℝ // s ∈ algDDStateSet η (fun _ ↦ Unit) (fun i _ ↦ l i) (fun i _ ↦ u i) (n - 1) })
    (j : Unit) (isUpper : Bool)
    (hβ : s.1 + stateStep (η ⟨n - 1, Nat.sub_lt hn' zero_lt_one⟩)
      (l ⟨n - 1, Nat.sub_lt hn' zero_lt_one⟩)
      (u ⟨n - 1, Nat.sub_lt hn' zero_lt_one⟩) ≤ β) :
    (singleIntervalDD n η β l u).arcLayer (AlgDDArc.term hn' s j isUpper hβ) =
      ⟨n - 1, Nat.sub_lt hn' zero_lt_one⟩ :=
  rfl

private lemma singleIntervalDD_label_step {n : ℕ} {η : Fin n → ℝ → ℝ} {β : ℝ}
    {l u : Fin n → ℝ} (k : Fin n) (hk : k.1 + 1 < n)
    (s : { s : ℝ // s ∈ algDDStateSet η (fun _ ↦ Unit) (fun i _ ↦ l i) (fun i _ ↦ u i) k.1 })
    (j : Unit) (isUpper : Bool) :
    (singleIntervalDD n η β l u).label (AlgDDArc.step k hk s j isUpper) =
      if isUpper then u k else l k :=
  rfl

private lemma singleIntervalDD_label_term {n : ℕ} {η : Fin n → ℝ → ℝ} {β : ℝ}
    {l u : Fin n → ℝ} (hn' : 0 < n)
    (s : { s : ℝ // s ∈ algDDStateSet η (fun _ ↦ Unit) (fun i _ ↦ l i) (fun i _ ↦ u i) (n - 1) })
    (j : Unit) (isUpper : Bool)
    (hβ : s.1 + stateStep (η ⟨n - 1, Nat.sub_lt hn' zero_lt_one⟩)
      (l ⟨n - 1, Nat.sub_lt hn' zero_lt_one⟩)
      (u ⟨n - 1, Nat.sub_lt hn' zero_lt_one⟩) ≤ β) :
    (singleIntervalDD n η β l u).label (AlgDDArc.term hn' s j isUpper hβ) =
      if isUpper then u ⟨n - 1, Nat.sub_lt hn' zero_lt_one⟩
      else l ⟨n - 1, Nat.sub_lt hn' zero_lt_one⟩ :=
  rfl

private lemma singleIntervalDD_tail_step {n : ℕ} {η : Fin n → ℝ → ℝ} {β : ℝ}
    {l u : Fin n → ℝ} (k : Fin n) (hk : k.1 + 1 < n)
    (s : { s : ℝ // s ∈ algDDStateSet η (fun _ ↦ Unit) (fun i _ ↦ l i) (fun i _ ↦ u i) k.1 })
    (j : Unit) (isUpper : Bool) :
    (singleIntervalDD n η β l u).tail (AlgDDArc.step k hk s j isUpper) =
      algDDMkLayerNode k s.1 s.2 :=
  rfl

private lemma singleIntervalDD_tail_term {n : ℕ} {η : Fin n → ℝ → ℝ} {β : ℝ}
    {l u : Fin n → ℝ} (hn' : 0 < n)
    (s : { s : ℝ // s ∈ algDDStateSet η (fun _ ↦ Unit) (fun i _ ↦ l i) (fun i _ ↦ u i) (n - 1) })
    (j : Unit) (isUpper : Bool)
    (hβ : s.1 + stateStep (η ⟨n - 1, Nat.sub_lt hn' zero_lt_one⟩)
      (l ⟨n - 1, Nat.sub_lt hn' zero_lt_one⟩)
      (u ⟨n - 1, Nat.sub_lt hn' zero_lt_one⟩) ≤ β) :
    (singleIntervalDD n η β l u).tail (AlgDDArc.term hn' s j isUpper hβ) =
      algDDMkLayerNode ⟨n - 1, Nat.sub_lt hn' zero_lt_one⟩ s.1 s.2 :=
  rfl

private lemma singleIntervalDD_head_step {n : ℕ} {η : Fin n → ℝ → ℝ} {β : ℝ}
    {l u : Fin n → ℝ} (k : Fin n) (hk : k.1 + 1 < n)
    (s : { s : ℝ // s ∈ algDDStateSet η (fun _ ↦ Unit) (fun i _ ↦ l i) (fun i _ ↦ u i) k.1 })
    (j : Unit) (isUpper : Bool) :
    (singleIntervalDD n η β l u).head (AlgDDArc.step k hk s j isUpper) =
      AlgDDNode.inner ⟨k.1 + 1, hk⟩ (Nat.succ_pos k.1)
        ⟨s.1 + stateStep (η k) (l k) (u k),
          (mem_algDDStateSet_succ_iff k.isLt).mpr ⟨s.1, s.2, j, rfl⟩⟩ :=
  rfl

private lemma singleIntervalDD_head_term {n : ℕ} {η : Fin n → ℝ → ℝ} {β : ℝ}
    {l u : Fin n → ℝ} (hn' : 0 < n)
    (s : { s : ℝ // s ∈ algDDStateSet η (fun _ ↦ Unit) (fun i _ ↦ l i) (fun i _ ↦ u i) (n - 1) })
    (j : Unit) (isUpper : Bool)
    (hβ : s.1 + stateStep (η ⟨n - 1, Nat.sub_lt hn' zero_lt_one⟩)
      (l ⟨n - 1, Nat.sub_lt hn' zero_lt_one⟩)
      (u ⟨n - 1, Nat.sub_lt hn' zero_lt_one⟩) ≤ β) :
    (singleIntervalDD n η β l u).head (AlgDDArc.term hn' s j isUpper hβ) =
      AlgDDNode.terminal :=
  rfl

private lemma algDDMkLayerNode_zero_eq {n : ℕ} (hn : 0 < n) {η : Fin n → ℝ → ℝ}
    {l u : Fin n → ℝ} {s : ℝ}
    (hs : s ∈ algDDStateSet η (fun _ ↦ Unit) (fun i _ ↦ l i) (fun i _ ↦ u i) 0) :
    algDDMkLayerNode ⟨0, hn⟩ s hs = AlgDDNode.root :=
  rfl

private lemma algDDMkLayerNode_succ_eq {n : ℕ} {η : Fin n → ℝ → ℝ} {l u : Fin n → ℝ}
    (k : Fin n) (hk : k.1 + 1 < n) {s : ℝ}
    (hs : s ∈ algDDStateSet η (fun _ ↦ Unit) (fun i _ ↦ l i) (fun i _ ↦ u i) (k.1 + 1)) :
    algDDMkLayerNode ⟨k.1 + 1, hk⟩ s hs =
      AlgDDNode.inner ⟨k.1 + 1, hk⟩ (Nat.succ_pos k.1) ⟨s, hs⟩ :=
  rfl

/-- If the total lower-bound state step `totalStateStep η l u` strictly exceeds `β`, then the
terminal layer is disconnected and `singleIntervalDD` has empty solution set. -/
theorem singleIntervalDD_solSet_eq_empty_of_gt {n : ℕ} (hn : 0 < n) {η : Fin n → ℝ → ℝ}
    {β : ℝ} {l u : Fin n → ℝ} (hgt : β < totalStateStep η l u) :
    (singleIntervalDD n η β l u).solSet hn = ∅ := by
  rw [DecisionDiagram.solSet_eq_empty_iff]
  refine ⟨fun p ↦ ?_⟩
  let klast : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hal : (singleIntervalDD n η β l u).arcLayer (p.arc klast) = klast := p.arcLayer_eq klast
  cases ha : p.arc klast with
  | step k hk s j isUpper =>
      rw [ha, singleIntervalDD_arcLayer_step] at hal
      have hk_eq : k.1 = n - 1 := congrArg Fin.val hal
      omega
  | term hn' s j isUpper hβ =>
      have hs_eq : s.1 = ∑ i : Fin (n - 1), stateStep (η ⟨i.1, by omega⟩)
          (l ⟨i.1, by omega⟩) (u ⟨i.1, by omega⟩) :=
        Finset.mem_singleton.mp (singleIntervalDD_stateSet_eq η l u (Nat.sub_le n 1) ▸ s.2)
      rw [hs_eq, sum_pred_add_last_eq_totalStateStep hn η l u] at hβ
      linarith

private def algDDArcIsUpper {n : ℕ} {η : Fin n → ℝ → ℝ} {β : ℝ} {L : Fin n → Type}
    [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] {lSub uSub : ∀ i, L i → ℝ} :
    AlgDDArc η β L lSub uSub → Bool
  | .step _ _ _ _ isUpper => isUpper
  | .term _ _ _ isUpper _ => isUpper

/-- Every encoded point in `(singleIntervalDD n η β l u).solSet hn` is a corner point in
`boxCorners l u`. -/
theorem singleIntervalDD_solSet_subset_boxCorners {n : ℕ} (hn : 0 < n) (η : Fin n → ℝ → ℝ)
    (β : ℝ) (l u : Fin n → ℝ) :
    (singleIntervalDD n η β l u).solSet hn ⊆ boxCorners l u := by
  rintro x ⟨p, rfl⟩
  refine ⟨fun k ↦ algDDArcIsUpper (p.arc k), fun k ↦ ?_⟩
  rw [RTPath.point_apply]
  have hal : (singleIntervalDD n η β l u).arcLayer (p.arc k) = k := p.arcLayer_eq k
  cases ha : p.arc k with
  | step k' hk' s j isUpper =>
      rw [ha, singleIntervalDD_arcLayer_step] at hal
      subst hal
      rw [singleIntervalDD_label_step]
      simp only [ha, algDDArcIsUpper]
  | term hn' s j isUpper hβ =>
      rw [ha, singleIntervalDD_arcLayer_term] at hal
      subst hal
      rw [singleIntervalDD_label_term]
      simp only [ha, algDDArcIsUpper]

/-- If `totalStateStep η l u ≤ β`, then every corner point in `boxCorners l u` belongs to
`(singleIntervalDD n η β l u).solSet hn`. -/
theorem boxCorners_subset_singleIntervalDD_solSet_of_le {n : ℕ} (hn : 0 < n)
    {η : Fin n → ℝ → ℝ} {β : ℝ} {l u : Fin n → ℝ} (hle : totalStateStep η l u ≤ β) :
    boxCorners l u ⊆ (singleIntervalDD n η β l u).solSet hn := by
  let dd := singleIntervalDD n η β l u
  let sPref : ∀ m : ℕ, m ≤ n → ℝ := fun m hm ↦
    ∑ i : Fin m, stateStep (η ⟨i.1, lt_of_lt_of_le i.isLt hm⟩)
      (l ⟨i.1, lt_of_lt_of_le i.isLt hm⟩) (u ⟨i.1, lt_of_lt_of_le i.isLt hm⟩)
  have hsPref : ∀ (m : ℕ) (hm : m ≤ n),
      sPref m hm ∈ algDDStateSet η (fun _ ↦ Unit) (fun i _ ↦ l i) (fun i _ ↦ u i) m :=
    fun m hm ↦ by rw [singleIntervalDD_stateSet_eq η l u hm, Finset.mem_singleton]
  let v : Fin (n + 1) → dd.Node := fun m ↦
    if hm : m.1 < n then algDDMkLayerNode ⟨m.1, hm⟩ (sPref m.1 hm.le) (hsPref m.1 hm.le)
    else AlgDDNode.terminal
  have hv0 : v 0 = dd.root := by
    simp only [v, Fin.val_zero, hn, ↓reduceDIte]
    exact algDDMkLayerNode_zero_eq hn (hsPref 0 hn.le)
  have hvn : v (Fin.last n) = dd.terminal := by
    simp only [v, Fin.val_last, lt_irrefl, ↓reduceDIte]
    rfl
  have hterm_le :
      sPref (n - 1) (Nat.sub_le n 1) +
        stateStep (η ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) (l ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
          (u ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) ≤ β := by
    dsimp only [sPref]
    rwa [sum_pred_add_last_eq_totalStateStep hn η l u]
  let mkArc : Fin n → Bool → dd.Arc := fun k isUpper ↦
    if hk : k.1 + 1 < n then
      AlgDDArc.step k hk ⟨sPref k.1 k.isLt.le, hsPref k.1 k.isLt.le⟩ () isUpper
    else
      AlgDDArc.term hn ⟨sPref (n - 1) (Nat.sub_le n 1), hsPref (n - 1) (Nat.sub_le n 1)⟩
        () isUpper hterm_le
  have hmk_step : ∀ k (hk : k.1 + 1 < n) b,
      mkArc k b = AlgDDArc.step k hk ⟨sPref k.1 k.isLt.le, hsPref k.1 k.isLt.le⟩ () b :=
    fun k hk b ↦ by simp only [mkArc, hk, ↓reduceDIte]; rfl
  have hmk_term : ∀ k (hk : ¬ k.1 + 1 < n) b,
      mkArc k b = AlgDDArc.term hn
        ⟨sPref (n - 1) (Nat.sub_le n 1), hsPref (n - 1) (Nat.sub_le n 1)⟩ () b hterm_le :=
    fun k hk b ↦ by simp only [mkArc, hk, ↓reduceDIte]; rfl
  have hmkArc_layer : ∀ k b, dd.arcLayer (mkArc k b) = k := by
    intro k b
    by_cases hk : k.1 + 1 < n
    · rw [hmk_step k hk b, singleIntervalDD_arcLayer_step]
    · rw [hmk_term k hk b, singleIntervalDD_arcLayer_term]
      ext
      have := k.isLt
      simp only
      omega
  have hmkArc_tail : ∀ k b, dd.tail (mkArc k b) = v k.castSucc := by
    intro k b
    by_cases hk : k.1 + 1 < n
    · rw [hmk_step k hk b, singleIntervalDD_tail_step]
      simp only [v, Fin.val_castSucc, k.isLt, ↓reduceDIte]
      rfl
    · rw [hmk_term k hk b, singleIntervalDD_tail_term]
      have hk_eq : k = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
        ext; have := k.isLt; simp; omega
      subst hk_eq
      simp only [v, Fin.val_castSucc, Nat.sub_lt hn zero_lt_one, ↓reduceDIte]
      rfl
  have hmkArc_head : ∀ k b, dd.head (mkArc k b) = v k.succ := by
    intro k b
    by_cases hk : k.1 + 1 < n
    · rw [hmk_step k hk b, singleIntervalDD_head_step]
      simp only [v, Fin.val_succ, hk, ↓reduceDIte]
      rw [algDDMkLayerNode_succ_eq k hk]
      congr 1
      apply Subtype.ext
      dsimp only [sPref]
      rw [Fin.sum_univ_castSucc]
      rfl
    · rw [hmk_term k hk b, singleIntervalDD_head_term]
      simp only [v, Fin.val_succ, hk, ↓reduceDIte]
      rfl
  have hmkArc_label : ∀ k b, dd.label (mkArc k b) = if b then u k else l k := by
    intro k b
    by_cases hk : k.1 + 1 < n
    · rw [hmk_step k hk b, singleIntervalDD_label_step]
    · rw [hmk_term k hk b, singleIntervalDD_label_term]
      have hk_eq : (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n) = k := by
        ext; have := k.isLt; simp; omega
      rw [hk_eq]
  exact dd.boxCorners_subset_solSet_of_nodeSeq hn hv0 hvn
    (fun k ↦ hmkArc_layer k false) (fun k ↦ hmkArc_layer k true)
    (fun k ↦ hmkArc_tail k false) (fun k ↦ hmkArc_tail k true)
    (fun k ↦ hmkArc_head k false) (fun k ↦ hmkArc_head k true)
    (fun k ↦ by simpa using hmkArc_label k false)
    (fun k ↦ by simpa using hmkArc_label k true)

/-- Exact characterization of the solution set of `singleIntervalDD`: when `totalStateStep η l u ≤
β`, `(singleIntervalDD n η β l u).solSet hn` equals `boxCorners l u`. -/
theorem singleIntervalDD_solSet_eq_boxCorners_of_le {n : ℕ} (hn : 0 < n)
    {η : Fin n → ℝ → ℝ} {β : ℝ} {l u : Fin n → ℝ} (hle : totalStateStep η l u ≤ β) :
    (singleIntervalDD n η β l u).solSet hn = boxCorners l u :=
  Set.Subset.antisymm (singleIntervalDD_solSet_subset_boxCorners hn η β l u)
    (boxCorners_subset_singleIntervalDD_solSet_of_le hn hle)

/-- When `l i ≤ u i` for all `i` and `totalStateStep η l u ≤ β`, the convex hull of the solution
set of `singleIntervalDD n η β l u` equals the full box `boxSet l u`. -/
theorem convexHull_singleIntervalDD_solSet_eq_boxSet_of_le {n : ℕ} (hn : 0 < n)
    {η : Fin n → ℝ → ℝ} {β : ℝ} {l u : Fin n → ℝ} (hlu : ∀ i, l i ≤ u i)
    (hle : totalStateStep η l u ≤ β) :
    convexHull ℝ ((singleIntervalDD n η β l u).solSet hn) = boxSet l u := by
  rw [singleIntervalDD_solSet_eq_boxCorners_of_le hn hle, convexHull_boxCorners_eq_boxSet hlu]

/-- For any box with `l i ≤ u i`, the convex hull of `(singleIntervalDD n η β l u).solSet hn`
is contained in `boxSet l u`. -/
theorem convexHull_singleIntervalDD_solSet_subset_boxSet {n : ℕ} (hn : 0 < n)
    (η : Fin n → ℝ → ℝ) (β : ℝ) {l u : Fin n → ℝ} (hlu : ∀ i, l i ≤ u i) :
    convexHull ℝ ((singleIntervalDD n η β l u).solSet hn) ⊆ boxSet l u :=
  convexHull_min
    (algDD_solSet_subset_boxSet_of_Icc hn η β (fun _ ↦ Unit) (fun i _ ↦ hlu i) fun _ _ ↦
      Set.Subset.rfl)
    (convex_boxSet l u)

/-- Every point of `feasibleSet l u η β` belongs to the convex hull of the single-interval
decision diagram's solution set. -/
theorem feasibleSet_subset_convexHull_singleIntervalDD {n : ℕ} (hn : 0 < n)
    {η : Fin n → ℝ → ℝ} (hη : IsScaleFamily η) (l u : Fin n → ℝ) (β : ℝ) :
    feasibleSet l u η β ⊆ convexHull ℝ ((singleIntervalDD n η β l u).solSet hn) :=
  (subset_convexHull ℝ _).trans
    (prop_convexHull hn hη l u β (fun _ ↦ Unit) (fun i _ ↦ l i) (fun i _ ↦ u i) fun _ ↦ by
      simp [Set.iUnion_const])

end SingleIntervalDD

/-! ### 2. Spatial branch-and-bound monotonicity -/

section SpatialBranchAndBound

/-- Monotonicity of single-interval decision diagram relaxations under coordinatewise box
shrinking: if `l₂ i ≤ u₂ i` and `l₁ i ≤ l₂ i`, `u₂ i ≤ u₁ i` for all `i`, then the convex hull of
the solution set on `[l₂, u₂]` is contained in that on `[l₁, u₁]`. -/
theorem prop_spatialBB_of_bounds {n : ℕ} (hn : 0 < n) {η : Fin n → ℝ → ℝ}
    (hη : IsScaleFamily η) {β : ℝ} {l₁ u₁ l₂ u₂ : Fin n → ℝ} (hlu₂ : ∀ i, l₂ i ≤ u₂ i)
    (hbounds : ∀ i, l₁ i ≤ l₂ i ∧ u₂ i ≤ u₁ i) :
    convexHull ℝ ((singleIntervalDD n η β l₂ u₂).solSet hn) ⊆
      convexHull ℝ ((singleIntervalDD n η β l₁ u₁).solSet hn) := by
  rcases le_or_gt (totalStateStep η l₂ u₂) β with hle₂ | hgt₂
  · have hle₁ : totalStateStep η l₁ u₁ ≤ β :=
      (totalStateStep_le_of_bounds hη hbounds hlu₂).trans hle₂
    have hlu₁ : ∀ i, l₁ i ≤ u₁ i := fun i ↦
      (hbounds i).1.trans ((hlu₂ i).trans (hbounds i).2)
    rw [convexHull_singleIntervalDD_solSet_eq_boxSet_of_le hn hlu₂ hle₂,
      convexHull_singleIntervalDD_solSet_eq_boxSet_of_le hn hlu₁ hle₁]
    exact (boxSet_subset_boxSet_iff hlu₂).mpr hbounds
  · rw [singleIntervalDD_solSet_eq_empty_of_gt hn hgt₂, convexHull_empty]
    exact Set.empty_subset _

/-- Spatial branch-and-bound monotonicity: for a scale family `η` and nonempty sub-box
`boxSet l₂ u₂ ⊆ boxSet l₁ u₁`, the convex hull of the single-interval decision diagram solution
set for `[l₂, u₂]` is a subset of that for `[l₁, u₁]`. -/
theorem prop_spatialBB {n : ℕ} (hn : 0 < n) {η : Fin n → ℝ → ℝ} (hη : IsScaleFamily η)
    {β : ℝ} {l₁ u₁ l₂ u₂ : Fin n → ℝ} (hlu₂ : ∀ i, l₂ i ≤ u₂ i)
    (hsub : boxSet l₂ u₂ ⊆ boxSet l₁ u₁) :
    convexHull ℝ ((singleIntervalDD n η β l₂ u₂).solSet hn) ⊆
      convexHull ℝ ((singleIntervalDD n η β l₁ u₁).solSet hn) :=
  prop_spatialBB_of_bounds hn hη hlu₂ ((boxSet_subset_boxSet_iff hlu₂).mp hsub)

end SpatialBranchAndBound

/-! ### 3. Hausdorff convergence of nested boxes and SB&C relaxations -/

section SpatialConvergence

/-- A step-nested sequence of boxes is antitone on `ℕ`. -/
theorem boxSet_antitone_of_succ {n : ℕ} {l u : ℕ → Fin n → ℝ}
    (hmono : ∀ j, boxSet (l (j + 1)) (u (j + 1)) ⊆ boxSet (l j) (u j)) :
    Antitone (fun j ↦ boxSet (l j) (u j)) :=
  antitone_nat_of_succ_le fun j ↦ hmono j

/-- Along a nested sequence of nonempty boxes, lower bounds are monotone non-decreasing and upper
bounds are antitone non-increasing in every coordinate. -/
theorem monotone_lower_antitone_upper_of_boxSet {n : ℕ} {l u : ℕ → Fin n → ℝ}
    (hlu : ∀ j i, l j i ≤ u j i)
    (hmono : ∀ j, boxSet (l (j + 1)) (u (j + 1)) ⊆ boxSet (l j) (u j)) :
    (∀ i, Monotone (fun j ↦ l j i)) ∧ (∀ i, Antitone (fun j ↦ u j i)) := by
  have hstep : ∀ j i, l j i ≤ l (j + 1) i ∧ u (j + 1) i ≤ u j i := fun j ↦
    (boxSet_subset_boxSet_iff (hlu (j + 1))).mp (hmono j)
  exact ⟨fun i ↦ monotone_nat_of_le_succ fun j ↦ (hstep j i).1,
    fun i ↦ antitone_nat_of_succ_le fun j ↦ (hstep j i).2⟩

private lemma boxSet_hausdorffEDist_ne_top {n : ℕ} {l u : Fin n → ℝ}
    (hlu : ∀ i, l i ≤ u i) (x : Fin n → ℝ) :
    Metric.hausdorffEDist (boxSet l u) {x} ≠ ⊤ :=
  Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    (boxSet_nonempty_iff.mpr hlu) (Set.singleton_nonempty x)
    (isCompact_boxSet l u).isBounded Bornology.isBounded_singleton

/-- If a sequence of nonempty boxes `boxSet (l j) (u j)` converges in Hausdorff distance to a
singleton `{xLim}`, then in every coordinate both the lower endpoints `l j i` and the upper
endpoints `u j i` converge to `xLim i`. -/
theorem tendsto_bounds_of_hausdorffDist_singleton {n : ℕ} {l u : ℕ → Fin n → ℝ}
    {xLim : Fin n → ℝ} (hlu : ∀ j i, l j i ≤ u j i)
    (hlim : Tendsto (fun j ↦ Metric.hausdorffDist (boxSet (l j) (u j)) {xLim}) atTop (𝓝 0)) :
    (∀ i, Tendsto (fun j ↦ l j i) atTop (𝓝 (xLim i))) ∧
      (∀ i, Tendsto (fun j ↦ u j i) atTop (𝓝 (xLim i))) := by
  have hdist_le : ∀ (j : ℕ) {y : Fin n → ℝ}, y ∈ boxSet (l j) (u j) →
      ∀ i, dist (y i) (xLim i) ≤ Metric.hausdorffDist (boxSet (l j) (u j)) {xLim} := by
    intro j y hy i
    calc dist (y i) (xLim i) ≤ dist y xLim := dist_le_pi_dist y xLim i
      _ = Metric.infDist y {xLim} := Metric.infDist_singleton.symm
      _ ≤ Metric.hausdorffDist (boxSet (l j) (u j)) {xLim} :=
          Metric.infDist_le_hausdorffDist_of_mem hy (boxSet_hausdorffEDist_ne_top (hlu j) xLim)
  constructor
  · intro i
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun j ↦ hdist_le j ?_ i) hlim
    exact fun k ↦ ⟨le_rfl, hlu j k⟩
  · intro i
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun j ↦ hdist_le j ?_ i) hlim
    exact fun k ↦ ⟨hlu j k, le_rfl⟩

/-- If a nested sequence of nonempty boxes `boxSet (l j) (u j)` converges in Hausdorff distance to
`{xLim}`, then `xLim` belongs to every box `boxSet (l j) (u j)`. -/
theorem mem_boxSet_of_hausdorffDist_tendsto {n : ℕ} {l u : ℕ → Fin n → ℝ} {xLim : Fin n → ℝ}
    (hlu : ∀ j i, l j i ≤ u j i)
    (hmono : ∀ j, boxSet (l (j + 1)) (u (j + 1)) ⊆ boxSet (l j) (u j))
    (hlim : Tendsto (fun j ↦ Metric.hausdorffDist (boxSet (l j) (u j)) {xLim}) atTop (𝓝 0)) :
    ∀ j, xLim ∈ boxSet (l j) (u j) := by
  obtain ⟨hl_mono, hu_anti⟩ := monotone_lower_antitone_upper_of_boxSet hlu hmono
  obtain ⟨hl_lim, hu_lim⟩ := tendsto_bounds_of_hausdorffDist_singleton hlu hlim
  intro j i
  exact ⟨(hl_mono i).ge_of_tendsto (hl_lim i) j, (hu_anti i).le_of_tendsto (hu_lim i) j⟩

/-- Convergence of SB&C convex-hull relaxations on feasible limit points: if nested nonempty boxes
`boxSet (l j) (u j)` converge in Hausdorff distance to `{xLim}` and `scaleEval η xLim ≤ β`, then the
single-interval DD convex hulls shrink monotonically and converge in Hausdorff distance to `{xLim}`.
-/
theorem prop_convergence_mem {n : ℕ} (hn : 0 < n) {η : Fin n → ℝ → ℝ} (hη : IsScaleFamily η)
    {β : ℝ} {l u : ℕ → Fin n → ℝ} {xLim : Fin n → ℝ} (hlu : ∀ j i, l j i ≤ u j i)
    (hmono : ∀ j, boxSet (l (j + 1)) (u (j + 1)) ⊆ boxSet (l j) (u j))
    (hlim : Tendsto (fun j ↦ Metric.hausdorffDist (boxSet (l j) (u j)) {xLim}) atTop (𝓝 0))
    (hx : scaleEval η xLim ≤ β) :
    (∀ j, convexHull ℝ ((singleIntervalDD n η β (l (j + 1)) (u (j + 1))).solSet hn) ⊆
        convexHull ℝ ((singleIntervalDD n η β (l j) (u j)).solSet hn)) ∧
      Tendsto (fun j ↦ Metric.hausdorffDist
        (convexHull ℝ ((singleIntervalDD n η β (l j) (u j)).solSet hn)) {xLim}) atTop (𝓝 0) := by
  refine ⟨fun j ↦ prop_spatialBB hn hη (hlu (j + 1)) (hmono j), ?_⟩
  have hx_mem := mem_boxSet_of_hausdorffDist_tendsto hlu hmono hlim
  have hCeq : ∀ j, convexHull ℝ ((singleIntervalDD n η β (l j) (u j)).solSet hn) =
      boxSet (l j) (u j) := fun j ↦
    convexHull_singleIntervalDD_solSet_eq_boxSet_of_le hn (hlu j)
      ((totalStateStep_le_scaleEval_of_mem_boxSet hη (hx_mem j)).trans hx)
  simpa only [hCeq] using hlim

/-- Finite-step pruning of SB&C relaxations on infeasible limit points: if every coordinate
component `η i` is lower semicontinuous, nested nonempty boxes `boxSet (l j) (u j)` converge in
Hausdorff distance to `{xLim}`, and `β < scaleEval η xLim`, then there exists `m : ℕ` such that the
single-interval DD solution set is empty for every `j ≥ m`. -/
theorem prop_convergence_notMem {n : ℕ} (hn : 0 < n) {η : Fin n → ℝ → ℝ}
    (hη : IsScaleFamily η) (hlsc : ∀ i, LowerSemicontinuous (η i))
    {β : ℝ} {l u : ℕ → Fin n → ℝ} {xLim : Fin n → ℝ} (hlu : ∀ j i, l j i ≤ u j i)
    (hmono : ∀ j, boxSet (l (j + 1)) (u (j + 1)) ⊆ boxSet (l j) (u j))
    (hlim : Tendsto (fun j ↦ Metric.hausdorffDist (boxSet (l j) (u j)) {xLim}) atTop (𝓝 0))
    (hx : β < scaleEval η xLim) :
    ∃ m : ℕ, ∀ j ≥ m, (singleIntervalDD n η β (l j) (u j)).solSet hn = ∅ := by
  let ε : ℝ := (scaleEval η xLim - β) / n
  have hε : 0 < ε := div_pos (sub_pos.mpr hx) (Nat.cast_pos.mpr hn)
  obtain ⟨hl_lim, hu_lim⟩ := tendsto_bounds_of_hausdorffDist_singleton hlu hlim
  have hcoord : ∀ i : Fin n, ∃ mᵢ : ℕ,
      η i (xLim i) - ε < stateStep (η i) (l mᵢ i) (u mᵢ i) := by
    intro i
    have hev : ∀ᶠ z in 𝓝 (xLim i), η i (xLim i) - ε < η i z :=
      hlsc i (xLim i) (η i (xLim i) - ε) (sub_lt_self _ hε)
    rw [Metric.eventually_nhds_iff_ball] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    have hmem_l : ∀ᶠ j in atTop, l j i ∈ Metric.ball (xLim i) δ :=
      (hl_lim i).eventually (Metric.ball_mem_nhds (xLim i) hδ)
    have hmem_u : ∀ᶠ j in atTop, u j i ∈ Metric.ball (xLim i) δ :=
      (hu_lim i).eventually (Metric.ball_mem_nhds (xLim i) hδ)
    obtain ⟨mᵢ, hmᵢl, hmᵢu⟩ := (hmem_l.and hmem_u).exists
    refine ⟨mᵢ, ?_⟩
    have hmᵢ_ball : ∀ z ∈ Set.Icc (l mᵢ i) (u mᵢ i), z ∈ Metric.ball (xLim i) δ := by
      intro z hz
      rw [Metric.mem_ball, Real.dist_eq] at hmᵢl hmᵢu ⊢
      rw [abs_sub_lt_iff] at hmᵢl hmᵢu ⊢
      exact ⟨by linarith [hmᵢl.1, hmᵢu.1, hz.1, hz.2],
        by linarith [hmᵢl.2, hmᵢu.2, hz.1, hz.2]⟩
    have hstep_mem : stateStep (η i) (l mᵢ i) (u mᵢ i) = η i (u mᵢ i) ∨
        stateStep (η i) (l mᵢ i) (u mᵢ i) = η i (l mᵢ i) ∨
        (l mᵢ i < 0 ∧ 0 < u mᵢ i ∧ stateStep (η i) (l mᵢ i) (u mᵢ i) = η i 0) := by
      rw [stateStep_def]
      split_ifs with hhi hlo
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨not_le.mp hlo, not_le.mp hhi, (hη i).map_zero.symm⟩)
    rcases hstep_mem with heq | heq | ⟨hlo, hhi, heq⟩
    · rw [heq]
      exact hball _ (hmᵢ_ball _ ⟨hlu mᵢ i, le_rfl⟩)
    · rw [heq]
      exact hball _ (hmᵢ_ball _ ⟨le_rfl, hlu mᵢ i⟩)
    · rw [heq]
      exact hball _ (hmᵢ_ball _ ⟨hlo.le, hhi.le⟩)
  choose mᵢ hmᵢ using hcoord
  let m : ℕ := Finset.univ.sup mᵢ
  have hanti : Antitone (fun j ↦ boxSet (l j) (u j)) := boxSet_antitone_of_succ hmono
  have hm_sub : ∀ i : Fin n, boxSet (l m) (u m) ⊆ boxSet (l (mᵢ i)) (u (mᵢ i)) := fun i ↦
    hanti (Finset.le_sup (f := mᵢ) (Finset.mem_univ i))
  have hm_lt : β < totalStateStep η (l m) (u m) := by
    have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hsum_lt : (∑ i : Fin n, (η i (xLim i) - ε)) <
        ∑ i : Fin n, stateStep (η i) (l m i) (u m i) := by
      refine Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ ?_
      have hle_step : stateStep (η i) (l (mᵢ i) i) (u (mᵢ i) i) ≤
          stateStep (η i) (l m i) (u m i) := by
        have hbounds := (boxSet_subset_boxSet_iff (hlu m)).mp (hm_sub i) i
        exact stateStep_le_of_subset (hη i) hbounds.1 hbounds.2 (hlu m i)
      exact (hmᵢ i).trans_le hle_step
    have hsum_eq : (∑ i : Fin n, (η i (xLim i) - ε)) = β := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      change scaleEval η xLim - (n : ℝ) * ((scaleEval η xLim - β) / n) = β
      have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
      field_simp [hn_ne]
      ring
    rwa [hsum_eq] at hsum_lt
  have hempty_m : (singleIntervalDD n η β (l m) (u m)).solSet hn = ∅ :=
    singleIntervalDD_solSet_eq_empty_of_gt hn hm_lt
  refine ⟨m, fun j hj ↦ ?_⟩
  have hconv_sub : convexHull ℝ ((singleIntervalDD n η β (l j) (u j)).solSet hn) ⊆
      convexHull ℝ ((singleIntervalDD n η β (l m) (u m)).solSet hn) :=
    prop_spatialBB hn hη (hlu j) (hanti hj)
  rw [hempty_m, convexHull_empty] at hconv_sub
  exact Set.eq_empty_of_subset ((subset_convexHull ℝ _).trans hconv_sub) rfl

/-- Full spatial branch-and-cut convergence dichotomy under coordinatewise lower semicontinuity
and nested box partitions shrinking in Hausdorff distance to `{xLim}`. -/
theorem prop_convergence {n : ℕ} (hn : 0 < n) {η : Fin n → ℝ → ℝ}
    (hη : IsScaleFamily η) (hlsc : ∀ i, LowerSemicontinuous (η i))
    {β : ℝ} {l u : ℕ → Fin n → ℝ} {xLim : Fin n → ℝ} (hlu : ∀ j i, l j i ≤ u j i)
    (hmono : ∀ j, boxSet (l (j + 1)) (u (j + 1)) ⊆ boxSet (l j) (u j))
    (hlim : Tendsto (fun j ↦ Metric.hausdorffDist (boxSet (l j) (u j)) {xLim}) atTop (𝓝 0)) :
    (scaleEval η xLim ≤ β →
      (∀ j, convexHull ℝ ((singleIntervalDD n η β (l (j + 1)) (u (j + 1))).solSet hn) ⊆
          convexHull ℝ ((singleIntervalDD n η β (l j) (u j)).solSet hn)) ∧
        Tendsto (fun j ↦ Metric.hausdorffDist
          (convexHull ℝ ((singleIntervalDD n η β (l j) (u j)).solSet hn)) {xLim}) atTop (𝓝 0)) ∧
      (β < scaleEval η xLim →
        ∃ m : ℕ, ∀ j ≥ m, (singleIntervalDD n η β (l j) (u j)).solSet hn = ∅) :=
  ⟨fun hx ↦ prop_convergence_mem hn hη hlu hmono hlim hx,
    fun hx ↦ prop_convergence_notMem hn hη hlsc hlu hmono hlim hx⟩

/-- Specialization of spatial branch-and-cut convergence to the SCAD integral penalty
`scadIntegralPenalty lam γ` for parameters `lam i > 0` and `γ i > 2`. -/
theorem prop_convergence_scad {n : ℕ} (hn : 0 < n) {lam γ : Fin n → ℝ}
    (hlam : ∀ i, 0 < lam i) (hγ : ∀ i, 2 < γ i)
    {β : ℝ} {l u : ℕ → Fin n → ℝ} {xLim : Fin n → ℝ} (hlu : ∀ j i, l j i ≤ u j i)
    (hmono : ∀ j, boxSet (l (j + 1)) (u (j + 1)) ⊆ boxSet (l j) (u j))
    (hlim : Tendsto (fun j ↦ Metric.hausdorffDist (boxSet (l j) (u j)) {xLim}) atTop (𝓝 0)) :
    (scadIntegralPenalty lam γ xLim ≤ β →
      (∀ j, convexHull ℝ ((singleIntervalDD n
          (fun i ↦ scadIntegralComponent (lam i) (γ i)) β (l (j + 1)) (u (j + 1))).solSet hn) ⊆
          convexHull ℝ ((singleIntervalDD n
            (fun i ↦ scadIntegralComponent (lam i) (γ i)) β (l j) (u j)).solSet hn)) ∧
        Tendsto (fun j ↦ Metric.hausdorffDist
          (convexHull ℝ ((singleIntervalDD n
            (fun i ↦ scadIntegralComponent (lam i) (γ i)) β (l j) (u j)).solSet hn)) {xLim})
          atTop (𝓝 0)) ∧
      (β < scadIntegralPenalty lam γ xLim →
        ∃ m : ℕ, ∀ j ≥ m, (singleIntervalDD n
          (fun i ↦ scadIntegralComponent (lam i) (γ i)) β (l j) (u j)).solSet hn = ∅) :=
  prop_convergence hn (isScaleFamily_scadIntegral hlam hγ)
    (fun i ↦ lowerSemicontinuous_scadIntegralComponent (lam i) (γ i)) hlu hmono hlim

/-- Specialization of spatial branch-and-cut convergence to the discontinuous $\ell_0$ sparsity
functional `l0Norm`. -/
theorem prop_convergence_l0 {n : ℕ} (hn : 0 < n)
    {β : ℝ} {l u : ℕ → Fin n → ℝ} {xLim : Fin n → ℝ} (hlu : ∀ j i, l j i ≤ u j i)
    (hmono : ∀ j, boxSet (l (j + 1)) (u (j + 1)) ⊆ boxSet (l j) (u j))
    (hlim : Tendsto (fun j ↦ Metric.hausdorffDist (boxSet (l j) (u j)) {xLim}) atTop (𝓝 0)) :
    (l0Norm xLim ≤ β →
      (∀ j, convexHull ℝ ((singleIntervalDD n
          (fun _ ↦ l0ScaleComponent) β (l (j + 1)) (u (j + 1))).solSet hn) ⊆
          convexHull ℝ ((singleIntervalDD n
            (fun _ ↦ l0ScaleComponent) β (l j) (u j)).solSet hn)) ∧
        Tendsto (fun j ↦ Metric.hausdorffDist
          (convexHull ℝ ((singleIntervalDD n
            (fun _ ↦ l0ScaleComponent) β (l j) (u j)).solSet hn)) {xLim})
          atTop (𝓝 0)) ∧
      (β < l0Norm xLim →
        ∃ m : ℕ, ∀ j ≥ m, (singleIntervalDD n
          (fun _ ↦ l0ScaleComponent) β (l j) (u j)).solSet hn = ∅) :=
  prop_convergence hn isScaleFamily_l0ScaleComponent
    (fun _ ↦ lowerSemicontinuous_l0ScaleComponent) hlu hmono hlim

/-- Specialization of spatial branch-and-cut convergence to the $\ell_p$ scale functional for
$p > 0$. -/
theorem prop_convergence_lp {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 0 < p)
    {β : ℝ} {l u : ℕ → Fin n → ℝ} {xLim : Fin n → ℝ} (hlu : ∀ j i, l j i ≤ u j i)
    (hmono : ∀ j, boxSet (l (j + 1)) (u (j + 1)) ⊆ boxSet (l j) (u j))
    (hlim : Tendsto (fun j ↦ Metric.hausdorffDist (boxSet (l j) (u j)) {xLim}) atTop (𝓝 0)) :
    (scaleEval (fun _ ↦ lpScaleComponent p) xLim ≤ β →
      (∀ j, convexHull ℝ ((singleIntervalDD n
          (fun _ ↦ lpScaleComponent p) β (l (j + 1)) (u (j + 1))).solSet hn) ⊆
          convexHull ℝ ((singleIntervalDD n
            (fun _ ↦ lpScaleComponent p) β (l j) (u j)).solSet hn)) ∧
        Tendsto (fun j ↦ Metric.hausdorffDist
          (convexHull ℝ ((singleIntervalDD n
            (fun _ ↦ lpScaleComponent p) β (l j) (u j)).solSet hn)) {xLim})
          atTop (𝓝 0)) ∧
      (β < scaleEval (fun _ ↦ lpScaleComponent p) xLim →
        ∃ m : ℕ, ∀ j ≥ m, (singleIntervalDD n
          (fun _ ↦ lpScaleComponent p) β (l j) (u j)).solSet hn = ∅) :=
  prop_convergence hn (isScaleFamily_lpScaleComponent hp)
    (fun _ ↦ lowerSemicontinuous_lpScaleComponent hp) hlu hmono hlim

/-- Specialization of spatial branch-and-cut convergence to the MCP integral penalty
`mcpIntegralPenalty lam γ` for parameters `lam i > 0` and `γ i > 0`. -/
theorem prop_convergence_mcp {n : ℕ} (hn : 0 < n) {lam γ : Fin n → ℝ}
    (hlam : ∀ i, 0 < lam i) (hγ : ∀ i, 0 < γ i)
    {β : ℝ} {l u : ℕ → Fin n → ℝ} {xLim : Fin n → ℝ} (hlu : ∀ j i, l j i ≤ u j i)
    (hmono : ∀ j, boxSet (l (j + 1)) (u (j + 1)) ⊆ boxSet (l j) (u j))
    (hlim : Tendsto (fun j ↦ Metric.hausdorffDist (boxSet (l j) (u j)) {xLim}) atTop (𝓝 0)) :
    (mcpIntegralPenalty lam γ xLim ≤ β →
      (∀ j, convexHull ℝ ((singleIntervalDD n
          (fun i ↦ mcpIntegralComponent (lam i) (γ i)) β (l (j + 1)) (u (j + 1))).solSet hn) ⊆
          convexHull ℝ ((singleIntervalDD n
            (fun i ↦ mcpIntegralComponent (lam i) (γ i)) β (l j) (u j)).solSet hn)) ∧
        Tendsto (fun j ↦ Metric.hausdorffDist
          (convexHull ℝ ((singleIntervalDD n
            (fun i ↦ mcpIntegralComponent (lam i) (γ i)) β (l j) (u j)).solSet hn)) {xLim})
          atTop (𝓝 0)) ∧
      (β < mcpIntegralPenalty lam γ xLim →
        ∃ m : ℕ, ∀ j ≥ m, (singleIntervalDD n
          (fun i ↦ mcpIntegralComponent (lam i) (γ i)) β (l j) (u j)).solSet hn = ∅) :=
  prop_convergence hn (isScaleFamily_mcpIntegral hlam hγ)
    (fun i ↦ lowerSemicontinuous_mcpIntegralComponent (lam i) (γ i)) hlu hmono hlim

end SpatialConvergence

/-! ### 4. Concrete two-dimensional non-vacuity witnesses -/

section NonVacuityWitnesses

private lemma two_pos : 0 < 2 := by decide

/-- Symmetric nested 2D box lower bounds `[-1 / (j + 1), -1 / (j + 1)]` shrinking to `{0}`. -/
noncomputable def shrinkOriginLower (j : ℕ) : Fin 2 → ℝ :=
  fun _ ↦ -(1 / ((j : ℝ) + 1))

/-- Symmetric nested 2D box upper bounds `[1 / (j + 1), 1 / (j + 1)]` shrinking to `{0}`. -/
noncomputable def shrinkOriginUpper (j : ℕ) : Fin 2 → ℝ :=
  fun _ ↦ 1 / ((j : ℝ) + 1)

/-- Each box in the origin-centered sequence has strictly positive coordinate width. -/
theorem shrinkOrigin_lt (j : ℕ) (i : Fin 2) : shrinkOriginLower j i < shrinkOriginUpper j i := by
  have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
  change -(1 / ((j : ℝ) + 1)) < 1 / ((j : ℝ) + 1)
  linarith

/-- The origin-centered 2D box sequence is nested (`P_{j+1} ⊆ P_j`). -/
theorem shrinkOrigin_mono (j : ℕ) :
    boxSet (shrinkOriginLower (j + 1)) (shrinkOriginUpper (j + 1)) ⊆
      boxSet (shrinkOriginLower j) (shrinkOriginUpper j) := by
  rw [boxSet_subset_boxSet_iff fun i ↦ (shrinkOrigin_lt (j + 1) i).le]
  intro i
  have hden : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hdiv : 1 / (((j + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact one_div_le_one_div_of_le hden (by linarith)
  exact ⟨neg_le_neg hdiv, hdiv⟩

/-- The origin-centered 2D box sequence converges in Hausdorff distance to `{0}`. -/
theorem shrinkOrigin_hausdorff_tendsto :
    Tendsto (fun j ↦ Metric.hausdorffDist (boxSet (shrinkOriginLower j) (shrinkOriginUpper j))
      {0}) atTop (𝓝 0) := by
  have hbound : ∀ j,
      Metric.hausdorffDist (boxSet (shrinkOriginLower j) (shrinkOriginUpper j)) {0} ≤
        1 / ((j : ℝ) + 1) := by
    intro j
    have hr : (0 : ℝ) ≤ 1 / ((j : ℝ) + 1) := by positivity
    refine Metric.hausdorffDist_le_of_mem_dist hr ?_ ?_
    · intro y hy
      refine ⟨0, rfl, ?_⟩
      rw [dist_pi_le_iff hr]
      intro i
      rw [Pi.zero_apply, Real.dist_eq, sub_zero, abs_le]
      exact hy i
    · intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      refine ⟨0, fun i ↦ ?_, by simpa using hr⟩
      exact ⟨neg_nonpos.mpr hr, hr⟩
  exact squeeze_zero (fun _ ↦ Metric.hausdorffDist_nonneg) hbound
    tendsto_one_div_add_atTop_nhds_zero_nat

/-- Verification of spatial branch-and-bound monotonicity and strict tightening on the
origin-centered 2D $\ell_0$ witness (`j = 1 ⊆ j = 0`, `β = 1`). -/
theorem shrinkOrigin_prop_spatialBB :
    convexHull ℝ ((singleIntervalDD 2 (fun _ ↦ l0ScaleComponent) 1
        (shrinkOriginLower 1) (shrinkOriginUpper 1)).solSet two_pos) ⊆
      convexHull ℝ ((singleIntervalDD 2 (fun _ ↦ l0ScaleComponent) 1
        (shrinkOriginLower 0) (shrinkOriginUpper 0)).solSet two_pos) ∧
      ![(1 : ℝ), 1] ∈ convexHull ℝ ((singleIntervalDD 2 (fun _ ↦ l0ScaleComponent) 1
        (shrinkOriginLower 0) (shrinkOriginUpper 0)).solSet two_pos) ∧
      ![(1 : ℝ), 1] ∉ convexHull ℝ ((singleIntervalDD 2 (fun _ ↦ l0ScaleComponent) 1
        (shrinkOriginLower 1) (shrinkOriginUpper 1)).solSet two_pos) := by
  have hsub := prop_spatialBB two_pos isScaleFamily_l0ScaleComponent (β := (1 : ℝ))
    (fun i ↦ (shrinkOrigin_lt 1 i).le) (shrinkOrigin_mono 0)
  have hmem0 : ![(1 : ℝ), 1] ∈ convexHull ℝ ((singleIntervalDD 2 (fun _ ↦ l0ScaleComponent) 1
      (shrinkOriginLower 0) (shrinkOriginUpper 0)).solSet two_pos) := by
    have h0 : (0 : Fin 2 → ℝ) ∈ boxSet (shrinkOriginLower 0) (shrinkOriginUpper 0) := fun i ↦ by
      simp [shrinkOriginLower, shrinkOriginUpper]
    have htot0 : totalStateStep (fun _ : Fin 2 ↦ l0ScaleComponent)
        (shrinkOriginLower 0) (shrinkOriginUpper 0) ≤ 1 := by
      have hle := totalStateStep_le_scaleEval_of_mem_boxSet
        (isScaleFamily_l0ScaleComponent (n := 2)) h0
      rw [(isScaleFamily_l0ScaleComponent (n := 2)).scaleEval_zero] at hle
      exact hle.trans zero_le_one
    rw [convexHull_singleIntervalDD_solSet_eq_boxSet_of_le two_pos
      (fun i ↦ (shrinkOrigin_lt 0 i).le) htot0]
    intro i
    fin_cases i <;> simp [shrinkOriginLower, shrinkOriginUpper]
  have hnot1 : ![(1 : ℝ), 1] ∉ convexHull ℝ ((singleIntervalDD 2 (fun _ ↦ l0ScaleComponent) 1
      (shrinkOriginLower 1) (shrinkOriginUpper 1)).solSet two_pos) := by
    intro hmem
    have hbox := convexHull_singleIntervalDD_solSet_subset_boxSet two_pos
      (fun _ : Fin 2 ↦ l0ScaleComponent) 1 (fun i ↦ (shrinkOrigin_lt 1 i).le) hmem 0
    simp only [shrinkOriginLower, shrinkOriginUpper, Nat.cast_one, Matrix.cons_val_zero] at hbox
    linarith [hbox.2]
  exact ⟨hsub, hmem0, hnot1⟩

/-- Instantiation of feasible-limit Hausdorff convergence (`prop_convergence_mem` /
`prop_convergence_l0`) on the 2D origin-centered box sequence with `l0Norm 0 = 0 ≤ 1`. -/
theorem shrinkOrigin_prop_convergence_mem :
    (∀ j, convexHull ℝ ((singleIntervalDD 2 (fun _ ↦ l0ScaleComponent) 1
        (shrinkOriginLower (j + 1)) (shrinkOriginUpper (j + 1))).solSet two_pos) ⊆
      convexHull ℝ ((singleIntervalDD 2 (fun _ ↦ l0ScaleComponent) 1
        (shrinkOriginLower j) (shrinkOriginUpper j)).solSet two_pos)) ∧
      Tendsto (fun j ↦ Metric.hausdorffDist
        (convexHull ℝ ((singleIntervalDD 2 (fun _ ↦ l0ScaleComponent) 1
          (shrinkOriginLower j) (shrinkOriginUpper j)).solSet two_pos)) {0}) atTop (𝓝 0) :=
  (prop_convergence_l0 two_pos (fun j i ↦ (shrinkOrigin_lt j i).le)
    shrinkOrigin_mono shrinkOrigin_hausdorff_tendsto).1 (by rw [l0Norm_zero]; exact zero_le_one)

/-- Nested 2D box lower bounds `[1 - 2 / (j + 1), 1 - 2 / (j + 1)]` shrinking to `![1, 1]`. -/
noncomputable def shrinkOneLower (j : ℕ) : Fin 2 → ℝ :=
  fun _ ↦ 1 - 2 / ((j : ℝ) + 1)

/-- Nested 2D box upper bounds `[1 + 2 / (j + 1), 1 + 2 / (j + 1)]` shrinking to `![1, 1]`. -/
noncomputable def shrinkOneUpper (j : ℕ) : Fin 2 → ℝ :=
  fun _ ↦ 1 + 2 / ((j : ℝ) + 1)

/-- Each box in the `(1, 1)`-centered sequence has strictly positive coordinate width. -/
theorem shrinkOne_lt (j : ℕ) (i : Fin 2) : shrinkOneLower j i < shrinkOneUpper j i := by
  have hpos : (0 : ℝ) < 2 / ((j : ℝ) + 1) := by positivity
  change 1 - 2 / ((j : ℝ) + 1) < 1 + 2 / ((j : ℝ) + 1)
  linarith

/-- The `(1, 1)`-centered 2D box sequence is nested (`P_{j+1} ⊆ P_j`). -/
theorem shrinkOne_mono (j : ℕ) :
    boxSet (shrinkOneLower (j + 1)) (shrinkOneUpper (j + 1)) ⊆
      boxSet (shrinkOneLower j) (shrinkOneUpper j) := by
  rw [boxSet_subset_boxSet_iff fun i ↦ (shrinkOne_lt (j + 1) i).le]
  intro i
  have hden : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hdiv : 2 / (((j + 1 : ℕ) : ℝ) + 1) ≤ 2 / ((j : ℝ) + 1) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact div_le_div_of_nonneg_left (by norm_num) hden (by linarith)
  exact ⟨by dsimp [shrinkOneLower]; linarith, by dsimp [shrinkOneUpper]; linarith⟩

/-- The `(1, 1)`-centered 2D box sequence converges in Hausdorff distance to `{![1, 1]}`. -/
theorem shrinkOne_hausdorff_tendsto :
    Tendsto (fun j ↦ Metric.hausdorffDist (boxSet (shrinkOneLower j) (shrinkOneUpper j))
      {![(1 : ℝ), 1]}) atTop (𝓝 0) := by
  have hbound : ∀ j,
      Metric.hausdorffDist (boxSet (shrinkOneLower j) (shrinkOneUpper j)) {![(1 : ℝ), 1]} ≤
        2 / ((j : ℝ) + 1) := by
    intro j
    have hr : (0 : ℝ) ≤ 2 / ((j : ℝ) + 1) := by positivity
    refine Metric.hausdorffDist_le_of_mem_dist hr ?_ ?_
    · intro y hy
      refine ⟨![(1 : ℝ), 1], rfl, ?_⟩
      rw [dist_pi_le_iff hr]
      intro i
      have h1 : (![(1 : ℝ), 1] : Fin 2 → ℝ) i = 1 := by fin_cases i <;> rfl
      rw [h1, Real.dist_eq, abs_le]
      have hyi := hy i
      dsimp [shrinkOneLower, shrinkOneUpper] at hyi
      exact ⟨by linarith [hyi.1], by linarith [hyi.2]⟩
    · intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      refine ⟨![(1 : ℝ), 1], fun i ↦ ?_, by simpa using hr⟩
      have h1 : (![(1 : ℝ), 1] : Fin 2 → ℝ) i = 1 := by fin_cases i <;> rfl
      rw [h1]
      dsimp [shrinkOneLower, shrinkOneUpper]
      exact ⟨by linarith, by linarith⟩
  have hlim2 : Tendsto (fun j : ℕ ↦ 2 / ((j : ℝ) + 1)) atTop (𝓝 0) := by
    rw [show (fun j : ℕ ↦ 2 / ((j : ℝ) + 1)) = fun j : ℕ ↦ 2 * (1 / ((j : ℝ) + 1)) from
      funext fun j ↦ div_eq_mul_one_div _ _]
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat
  exact squeeze_zero (fun _ ↦ Metric.hausdorffDist_nonneg) hbound hlim2

/-- The limit point `![1, 1]` violates both the $\ell_0$ budget `1` and the SCAD $(1, 3)$ budget
`1`. -/
theorem shrinkOne_penalties_gt_one :
    (1 : ℝ) < l0Norm ![(1 : ℝ), 1] ∧
      (1 : ℝ) < scadIntegralPenalty (fun _ : Fin 2 ↦ 1) (fun _ ↦ 3) ![(1 : ℝ), 1] := by
  constructor
  · simp [l0Norm_def, Fin.sum_univ_two]
  · rw [scadIntegralPenalty_def, Fin.sum_univ_two]
    have h1 : scadIntegralComponent 1 3 1 = 1 := by
      rw [scadIntegralComponent_eq_scadPenalty (by norm_num) (by norm_num),
        Real.scadPenalty_eq_mul_abs_of_le (by norm_num)]
      norm_num
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h1]
    norm_num

/-- Nonemptiness and spatial monotonicity on the first two steps (`j = 0, 1`) of the
`(1, 1)`-centered $\ell_0$ witness (`[-1, 3]^2` and `[0, 2]^2`) before pruning occurs. -/
theorem shrinkOne_l0_nonempty_initial :
    ((singleIntervalDD 2 (fun _ ↦ l0ScaleComponent) 1
        (shrinkOneLower 0) (shrinkOneUpper 0)).solSet two_pos).Nonempty ∧
      ((singleIntervalDD 2 (fun _ ↦ l0ScaleComponent) 1
        (shrinkOneLower 1) (shrinkOneUpper 1)).solSet two_pos).Nonempty ∧
      convexHull ℝ ((singleIntervalDD 2 (fun _ ↦ l0ScaleComponent) 1
        (shrinkOneLower 1) (shrinkOneUpper 1)).solSet two_pos) ⊆
      convexHull ℝ ((singleIntervalDD 2 (fun _ ↦ l0ScaleComponent) 1
        (shrinkOneLower 0) (shrinkOneUpper 0)).solSet two_pos) := by
  have hmem0 : (0 : Fin 2 → ℝ) ∈ boxSet (shrinkOneLower 0) (shrinkOneUpper 0) := fun i ↦ by
    simp [shrinkOneLower, shrinkOneUpper]
    norm_num
  have htot0 : totalStateStep (fun _ : Fin 2 ↦ l0ScaleComponent)
      (shrinkOneLower 0) (shrinkOneUpper 0) ≤ 1 := by
    have hle := totalStateStep_le_scaleEval_of_mem_boxSet
      (isScaleFamily_l0ScaleComponent (n := 2)) hmem0
    rw [(isScaleFamily_l0ScaleComponent (n := 2)).scaleEval_zero] at hle
    exact hle.trans zero_le_one
  have hmem1 : (0 : Fin 2 → ℝ) ∈ boxSet (shrinkOneLower 1) (shrinkOneUpper 1) := fun i ↦ by
    simp [shrinkOneLower, shrinkOneUpper]
    norm_num
  have htot1 : totalStateStep (fun _ : Fin 2 ↦ l0ScaleComponent)
      (shrinkOneLower 1) (shrinkOneUpper 1) ≤ 1 := by
    have hle := totalStateStep_le_scaleEval_of_mem_boxSet
      (isScaleFamily_l0ScaleComponent (n := 2)) hmem1
    rw [(isScaleFamily_l0ScaleComponent (n := 2)).scaleEval_zero] at hle
    exact hle.trans zero_le_one
  refine ⟨?_, ?_, prop_spatialBB two_pos isScaleFamily_l0ScaleComponent
    (fun i ↦ (shrinkOne_lt 1 i).le) (shrinkOne_mono 0)⟩
  · rw [singleIntervalDD_solSet_eq_boxCorners_of_le two_pos htot0]
    exact boxCorners_nonempty _ _
  · rw [singleIntervalDD_solSet_eq_boxCorners_of_le two_pos htot1]
    exact boxCorners_nonempty _ _

/-- Instantiation of infeasible-limit finite-step pruning (`prop_convergence_notMem` /
`prop_convergence_l0`) on the 2D `(1, 1)`-centered box sequence with `l0Norm ![1, 1] = 2 > 1`,
together with explicit pruning for all `j ≥ 2`. -/
theorem shrinkOne_prop_convergence_notMem_l0 :
    (∃ m : ℕ, ∀ j ≥ m, (singleIntervalDD 2 (fun _ ↦ l0ScaleComponent) 1
        (shrinkOneLower j) (shrinkOneUpper j)).solSet two_pos = ∅) ∧
      (∀ j ≥ 2, (singleIntervalDD 2 (fun _ ↦ l0ScaleComponent) 1
        (shrinkOneLower j) (shrinkOneUpper j)).solSet two_pos = ∅) := by
  refine ⟨(prop_convergence_l0 two_pos (fun j i ↦ (shrinkOne_lt j i).le)
    shrinkOne_mono shrinkOne_hausdorff_tendsto).2 shrinkOne_penalties_gt_one.1, ?_⟩
  intro j hj
  refine singleIntervalDD_solSet_eq_empty_of_gt two_pos ?_
  have hjpos : ∀ i : Fin 2, 0 < shrinkOneLower j i := fun i ↦ by
    dsimp [shrinkOneLower]
    have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
    have hden : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    rw [sub_pos, div_lt_one hden]
    linarith
  have hstep : ∀ i : Fin 2, stateStep l0ScaleComponent (shrinkOneLower j i) (shrinkOneUpper j i) =
      1 := fun i ↦ by
    rw [stateStep_of_nonneg ((hjpos i).trans (shrinkOne_lt j i)) (hjpos i).le,
      l0ScaleComponent_of_ne_zero (hjpos i).ne']
  simp only [totalStateStep_def, hstep, Fin.sum_univ_two]
  norm_num

/-- Instantiation of infeasible-limit finite-step pruning (`prop_convergence_notMem` /
`prop_convergence_scad`) on the 2D `(1, 1)`-centered box sequence for the SCAD $(1, 3)$ penalty
with `scadIntegralPenalty ![1, 1] = 2 > 1`, starting from a nonempty initial box `[-1, 3]^2`. -/
theorem shrinkOne_prop_convergence_notMem_scad :
    ((singleIntervalDD 2 (fun _ ↦ scadIntegralComponent 1 3) 1
        (shrinkOneLower 0) (shrinkOneUpper 0)).solSet two_pos).Nonempty ∧
      ∃ m : ℕ, ∀ j ≥ m, (singleIntervalDD 2 (fun _ ↦ scadIntegralComponent 1 3) 1
        (shrinkOneLower j) (shrinkOneUpper j)).solSet two_pos = ∅ := by
  have hlam : ∀ _ : Fin 2, (0 : ℝ) < 1 := fun _ ↦ by norm_num
  have hγ : ∀ _ : Fin 2, (2 : ℝ) < 3 := fun _ ↦ by norm_num
  have hmem0 : (0 : Fin 2 → ℝ) ∈ boxSet (shrinkOneLower 0) (shrinkOneUpper 0) := fun i ↦ by
    simp [shrinkOneLower, shrinkOneUpper]
    norm_num
  have htot0 : totalStateStep (fun _ : Fin 2 ↦ scadIntegralComponent 1 3)
      (shrinkOneLower 0) (shrinkOneUpper 0) ≤ 1 := by
    have hle := totalStateStep_le_scaleEval_of_mem_boxSet (isScaleFamily_scadIntegral hlam hγ) hmem0
    rw [(isScaleFamily_scadIntegral hlam hγ).scaleEval_zero] at hle
    exact hle.trans zero_le_one
  refine ⟨?_, (prop_convergence_scad two_pos hlam hγ (fun j i ↦ (shrinkOne_lt j i).le)
    shrinkOne_mono shrinkOne_hausdorff_tendsto).2 shrinkOne_penalties_gt_one.2⟩
  rw [singleIntervalDD_solSet_eq_boxCorners_of_le two_pos htot0]
  exact boxCorners_nonempty _ _

end NonVacuityWitnesses

end Papers.arxiv_2505_03899

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enide Andrade, Geir Dahl, "Doubly
   Stochastic Matrices and Modified Laplacian Matrices of Graphs", arXiv:2509.18773 (v1),
   https://arxiv.org/abs/2509.18773. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2509_18773.Basic

/-!
# Linear-Time Tree Algorithm, Multiplier Bounds, and Degree-Three Trees

This module formalizes the tree algorithm $B_T$, its shifted implicit-Euler extension, sharp edge
multiplier bounds, and entrywise bounds for degree-`3` chemical trees $\mathcal{T}^{(3)}_n$ from
Section 4 and Section 5 of Enide Andrade and Geir Dahl, *Doubly Stochastic Matrices and Modified
Laplacian Matrices of Graphs* (`arXiv:2509.18773v1`).

## Main declarations

- **Tree algorithm $B_T$ and shifted extension**: `isTree_shiftedAlgMult`, `isTree_algMult`,
  `isTree_algMult_def`, `isTree_shiftedAlgMult_eq`, `isTree_algMult_eq`,
  `isTree_shiftedAlgMult_of_isPendant`, `isTree_algMult_of_isPendant`, `isTree_shiftedAlgColumn`,
  `isTree_algColumn`, `isTree_algColumn_def`, `isTree_shiftedAlgColumn_self`,
  `isTree_shiftedAlgColumn_root`, `isTree_algColumn_root`, `isTree_shiftedAlgColumn_of_isChild`,
  `isTree_algColumn_of_isChild`, `isTree_sum_card_childrenFinset`, `isTree_shiftedAlgMult_eq_div`,
  `isTree_algMult_eq_div`, `isTree_inv_shiftedAlgMult_root_eq`,
  `isTree_inv_shiftedAlgMult_root_eq_diag_iff`, `inv_shiftedAlgMult_starGraph_fin_two_ne`,
  `isTree_shiftedAlgColumn_eq`, `isTree_algColumn_eq`.
- **Multiplier bounds and degree-`3` trees $\mathcal{T}^{(3)}_n$**: `isTree_shiftedAlgMult_bounds`,
  `isTree_algMult_bounds`, `isTree_algMult_bounds_eq_two_of_isPendant`,
  `isTree_algMult_eq_lower_bound_iff`, `isTree_algMult_ge_of_forall_le_children`,
  `isTree_algMult_ge_of_children_nonempty`, `IsDegreeThreeTree`, `isDegreeThreeTree_def`,
  `isDegreeThreeTree_iff`, `etaTilde`, `etaTilde_def`, `etaHat`, `etaHat_def`,
  `isDegreeThreeTree_doublyStochMatrix_diag_bounds`,
  `isDegreeThreeTree_doublyStochMatrix_offDiag_bounds`, `isDegreeThreeTree_starGraph_fin_four`.

## Source correspondence

- `DoublyStoch_ModLaplacianGraphs_V1.tex`:
  - Sec. 4, Algorithm $B_T$ (`\label{thm:tree_alg_BT}`, lines 998–1069): `isTree_algMult`,
    `isTree_algColumn`, `isTree_algMult_eq_div`, `isTree_algColumn_eq`,
    `isTree_sum_card_childrenFinset`.
  - Sec. 4, Multiplier bounds (`\label{thm:mult-prop}`, lines 1278–1343): `isTree_algMult_bounds`,
    `isTree_algMult_bounds_eq_two_of_isPendant`, `isTree_algMult_eq_lower_bound_iff`,
    `isTree_algMult_ge_of_forall_le_children`, `isTree_algMult_ge_of_children_nonempty`.
  - Sec. 4, Degree-`3` trees (`\label{eq:deg3-bd}`, lines 1349–1417): `IsDegreeThreeTree`,
    `etaTilde`, `etaHat`,
    `isDegreeThreeTree_doublyStochMatrix_diag_bounds`,
    `isDegreeThreeTree_doublyStochMatrix_offDiag_bounds`, `isDegreeThreeTree_starGraph_fin_four`.
  - Sec. 5, Shifted tree algorithm (lines 1531–1548): `isTree_shiftedAlgMult`,
    `isTree_shiftedAlgColumn`, `isTree_shiftedAlgMult_eq_div`, `isTree_shiftedAlgColumn_eq`,
    `isTree_shiftedAlgMult_bounds`.

## Formalization notes

1. Line 1385: `\bar{\eta}(i,k)` is a typo for `\hat{\eta}(i,k)` (never
   defined; follows from $b_{ij} \ge \tilde{\eta}(i,j) b_{ii}$ and
   $b_{ii} \ge (1 + \sum_{k \neq i} \hat{\eta}(i,k))^{-1}$), formalized via `etaHat` in
   `isDegreeThreeTree_doublyStochMatrix_offDiag_bounds` (with sharp equality and counterexample
   witnesses in `Papers.arxiv_2509_18773.CentralityBenchmarks`).
2. Line 1539 (Sec. 5, Step 3(a) for $\tilde{L}_T^h = I + h L_T$):
   $(1/h + d_i - \sum_{j \in \delta^+(v_i)} 1/m_{ij})^{-1}$ omits a factor of $h$ inside the
   inverse; the true root value is $(1 + h d_i - h \sum_{j \in \delta^+(v_i)} 1/m_{ij})^{-1}$, and
   the unscaled inverse equals $h \cdot (\tilde{L}_T^h)^{-1}_{ii}$ (disagreeing whenever
   $h \neq 1$), proved in `isTree_inv_shiftedAlgMult_root_eq`,
   `isTree_inv_shiftedAlgMult_root_eq_diag_iff`, and `inv_shiftedAlgMult_starGraph_fin_two_ne`.
-/

public section

namespace Papers.arxiv_2509_18773

open Finset Matrix SimpleGraph

/-! ### Rooted-tree degree, neighbor, and recursive algorithm definitions -/

section TreeAlgorithmDefs
variable {V : Type*} [Fintype V] {T : SimpleGraph V}
private lemma dist_lt_card_of_isTree (hT : T.IsTree) (i j : V) : T.dist i j < Fintype.card V := by
  have hle := (hT.uniquePath_isPath i j).support_nodup.length_le_card
  rw [Walk.length_support, hT.uniquePath_length_eq_dist] at hle; omega
variable [DecidableRel T.Adj]
private lemma neighborFinset_root_eq_childrenFinset (hT : T.IsTree) (i : V) :
    T.neighborFinset i = hT.childrenFinset i i := by
  ext u
  rw [mem_neighborFinset, hT.mem_childrenFinset_iff, hT.adj_iff_isChild_or_isChild (o := i)]
  exact ⟨fun h ↦ h.resolve_right fun hup ↦ hup.ne_root rfl, fun h ↦ Or.inl h⟩

private lemma neighborFinset_eq_insert_childrenFinset (hT : T.IsTree) [DecidableEq V] {i p k : V}
    (hp : hT.IsChild i p k) :
    T.neighborFinset k = insert p (hT.childrenFinset i k) ∧ p ∉ hT.childrenFinset i k := by
  refine ⟨?_, ?_⟩
  · ext u
    rw [mem_neighborFinset, mem_insert, hT.mem_childrenFinset_iff,
      hT.adj_iff_isChild_or_isChild (o := i)]
    exact ⟨fun h ↦ h.elim Or.inr fun huk ↦ Or.inl (huk.unique_parent hp),
      fun h ↦ h.elim (fun hup ↦ Or.inr (hup ▸ hp)) Or.inl⟩
  · rw [hT.mem_childrenFinset_iff]
    intro hkp
    have h1 := (hT.isChild_iff_adj_and_dist_eq.mp hp).2
    have h2 := (hT.isChild_iff_adj_and_dist_eq.mp hkp).2
    omega

private lemma card_childrenFinset_add_one_of_isChild (hT : T.IsTree) {i p k : V}
    (hp : hT.IsChild i p k) :
    (hT.childrenFinset i k).card + 1 = T.degree k := by
  classical
  obtain ⟨hnb, hp_notMem⟩ := neighborFinset_eq_insert_childrenFinset hT hp
  rw [← card_neighborFinset_eq_degree, hnb, card_insert_of_notMem hp_notMem, add_comm]

private lemma card_childrenFinset_real_of_isChild (hT : T.IsTree) {i p k : V}
    (hp : hT.IsChild i p k) :
    ((hT.childrenFinset i k).card : ℝ) = (T.degree k : ℝ) - 1 := by
  have hcast : ((hT.childrenFinset i k).card : ℝ) + 1 = (T.degree k : ℝ) := by
    exact_mod_cast card_childrenFinset_add_one_of_isChild hT hp
  linarith

/-- Bottom-up shifted multiplier at vertex `k` in `(T, i)` with step parameter `h : ℝ`:
$m_{pk}^h = 1/h + d_k - \sum_{j \in \delta^+(v_k)} 1 / m_{kj}^h$. -/
noncomputable def isTree_shiftedAlgMult (hT : T.IsTree) (h : ℝ) (i k : V) : ℝ :=
  1 / h + (T.degree k : ℝ) -
    ∑ j ∈ (hT.childrenFinset i k).attach, 1 / isTree_shiftedAlgMult hT h i j.1
termination_by Fintype.card V - T.dist i k
decreasing_by
  have hdist : T.dist i j.1 = T.dist i k + 1 :=
    (hT.isChild_iff_adj_and_dist_eq.mp ((hT.mem_childrenFinset_iff).mp j.2)).2
  have hlt := dist_lt_card_of_isTree hT i j.1
  omega

/-- Bottom-up multiplier at vertex `k` in Algorithm $B_T$ on `(T, i)` ($m_{pk}$ on `p → k`). -/
noncomputable def isTree_algMult (hT : T.IsTree) (i k : V) : ℝ :=
  isTree_shiftedAlgMult hT 1 i k

/-- Definitional specialization `isTree_algMult = isTree_shiftedAlgMult · 1`. -/
theorem isTree_algMult_def (hT : T.IsTree) (i k : V) :
    isTree_algMult hT i k = isTree_shiftedAlgMult hT 1 i k := by rfl

/-- Step 2(a) recurrence equation for `isTree_shiftedAlgMult`. -/
theorem isTree_shiftedAlgMult_eq (hT : T.IsTree) (h : ℝ) (i k : V) :
    isTree_shiftedAlgMult hT h i k =
      1 / h + (T.degree k : ℝ) -
        ∑ j ∈ hT.childrenFinset i k, 1 / isTree_shiftedAlgMult hT h i j := by
  conv_lhs => rw [isTree_shiftedAlgMult]
  rw [sum_attach (hT.childrenFinset i k) fun j ↦ 1 / isTree_shiftedAlgMult hT h i j]

/-- Step 2(a) recurrence equation for `isTree_algMult`. -/
theorem isTree_algMult_eq (hT : T.IsTree) (i k : V) :
    isTree_algMult hT i k =
      (T.degree k : ℝ) + 1 - ∑ j ∈ hT.childrenFinset i k, 1 / isTree_algMult hT i j := by
  rw [isTree_algMult_def, isTree_shiftedAlgMult_eq]; simp only [div_one, isTree_algMult_def]; ring

/-- Step 1 base case for the shifted tree algorithm: every non-root pendant vertex `k ≠ i` has
shifted multiplier `(1 + h) / h` when `h ≠ 0`. -/
theorem isTree_shiftedAlgMult_of_isPendant (hT : T.IsTree) {h : ℝ} (hh : h ≠ 0) {i k : V}
    (hk : k ≠ i) (hp : T.IsPendant k) :
    isTree_shiftedAlgMult hT h i k = (1 + h) / h := by
  have hdeg : T.degree k = 1 := isPendant_iff.mp hp
  have hcard := card_childrenFinset_add_one_of_isChild hT (hT.isChild_treeParent hk)
  have hempty : hT.childrenFinset i k = ∅ := card_eq_zero.mp (by omega)
  rw [isTree_shiftedAlgMult_eq, hempty, sum_empty, hdeg, Nat.cast_one, sub_zero, add_div,
    div_self hh]

/-- Step 1 base case of Algorithm $B_T$: every non-root pendant vertex `k ≠ i` has multiplier
`2`. -/
theorem isTree_algMult_of_isPendant (hT : T.IsTree) {i k : V} (hk : k ≠ i) (hp : T.IsPendant k) :
    isTree_algMult hT i k = 2 := by
  rw [isTree_algMult_def, isTree_shiftedAlgMult_of_isPendant hT one_ne_zero hk hp]; norm_num

/-- Top-down column vector of the shifted tree algorithm on `(T, i)` with step parameter `h : ℝ`.
-/
noncomputable def isTree_shiftedAlgColumn (hT : T.IsTree) (h : ℝ) (i k : V) : ℝ :=
  @dite ℝ (k = i) (Classical.propDecidable (k = i))
    (fun _ ↦ (h * isTree_shiftedAlgMult hT h i i)⁻¹)
    (fun _ ↦ isTree_shiftedAlgColumn hT h i (hT.treeParent i k) / isTree_shiftedAlgMult hT h i k)
termination_by T.dist i k
decreasing_by
  have hlen := hT.vertexLength_treeParent_add_one ‹¬k = i›
  rw [vertexLength_def, vertexLength_def] at hlen
  omega

/-- Top-down `i`-th column vector computed by Algorithm $B_T$ on a finite tree `T`. -/
noncomputable def isTree_algColumn (hT : T.IsTree) (i : V) : V → ℝ :=
  isTree_shiftedAlgColumn hT 1 i

/-- Definitional specialization `isTree_algColumn = isTree_shiftedAlgColumn · 1`. -/
theorem isTree_algColumn_def (hT : T.IsTree) (i k : V) :
    isTree_algColumn hT i k = isTree_shiftedAlgColumn hT 1 i k := by rfl

/-- Evaluation of `isTree_shiftedAlgColumn` at the root `i`. -/
@[simp]
theorem isTree_shiftedAlgColumn_self (hT : T.IsTree) (h : ℝ) (i : V) :
    isTree_shiftedAlgColumn hT h i i = (h * isTree_shiftedAlgMult hT h i i)⁻¹ := by
  rw [isTree_shiftedAlgColumn, dite_eq_left rfl]

/-- Step 3(a) root formula for the shifted tree algorithm when `h ≠ 0`. -/
theorem isTree_shiftedAlgColumn_root (hT : T.IsTree) {h : ℝ} (hh : h ≠ 0) (i : V) :
    isTree_shiftedAlgColumn hT h i i =
      (1 + h * (T.degree i : ℝ) -
        h * ∑ j ∈ hT.childrenFinset i i, 1 / isTree_shiftedAlgMult hT h i j)⁻¹ := by
  rw [isTree_shiftedAlgColumn_self, isTree_shiftedAlgMult_eq]; congr 1
  have hh0 : h * (1 / h) = 1 := mul_one_div_cancel hh
  linear_combination hh0

/-- Step 3(a) root formula of Algorithm $B_T$. -/
theorem isTree_algColumn_root (hT : T.IsTree) (i : V) :
    isTree_algColumn hT i i =
      ((T.degree i : ℝ) + 1 - ∑ j ∈ hT.childrenFinset i i, 1 / isTree_algMult hT i j)⁻¹ := by
  rw [isTree_algColumn_def, isTree_shiftedAlgColumn_self, one_mul, ← isTree_algMult_def,
    isTree_algMult_eq]

/-- Step 3(b) parent-to-child recurrence for `isTree_shiftedAlgColumn`. -/
theorem isTree_shiftedAlgColumn_of_isChild (hT : T.IsTree) (h : ℝ) {i p k : V}
    (hp : hT.IsChild i p k) :
    isTree_shiftedAlgColumn hT h i k =
      isTree_shiftedAlgColumn hT h i p / isTree_shiftedAlgMult hT h i k := by
  conv_lhs => rw [isTree_shiftedAlgColumn]
  rw [dite_eq_right hp.ne_root, hT.isAncestor_treeParent_of_isChild hp]

/-- Step 3(b) parent-to-child recurrence for `isTree_algColumn`. -/
theorem isTree_algColumn_of_isChild (hT : T.IsTree) {i p k : V} (hp : hT.IsChild i p k) :
    isTree_algColumn hT i k = isTree_algColumn hT i p / isTree_algMult hT i k := by
  rw [isTree_algColumn_def, isTree_shiftedAlgColumn_of_isChild hT 1 hp, isTree_algColumn_def,
    isTree_algMult_def]

/-- Exact linear edge-traversal count of Algorithm $B_T$: the total number of outgoing child edges
across all vertices of `(T, i)` equals `|V| - 1`. -/
theorem isTree_sum_card_childrenFinset (hT : T.IsTree) (i : V) :
    ∑ k : V, (hT.childrenFinset i k).card = Fintype.card V - 1 := by
  classical
  have hdisj : (↑(univ : Finset V) : Set V).PairwiseDisjoint (fun k ↦ hT.childrenFinset i k) := by
    intro k₁ _ k₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    exact hne (((hT.mem_childrenFinset_iff).mp hv₁).unique_parent
      ((hT.mem_childrenFinset_iff).mp hv₂))
  have hbiUnion : univ.biUnion (fun k ↦ hT.childrenFinset i k) = univ.erase i := by
    ext v
    simp only [mem_biUnion, mem_univ, true_and, hT.mem_childrenFinset_iff, mem_erase, ne_eq,
      and_true]
    exact ⟨fun ⟨k, hk⟩ ↦ hk.ne_root, fun hv ↦ ⟨hT.treeParent i v, hT.isChild_treeParent hv⟩⟩
  rw [← card_biUnion hdisj, hbiUnion, card_erase_of_mem (mem_univ i), card_univ]

end TreeAlgorithmDefs

/-! ### Correctness of Algorithm $B_T$ and shifted extension -/

section TreeAlgorithmCorrectness

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]

/-- For `0 < h` and every directed edge `p → k` in `(T, i)`, `isTree_shiftedAlgMult hT h i k`
equals `T.shiftedDoublyStochMatrix h p i / T.shiftedDoublyStochMatrix h k i`. -/
theorem isTree_shiftedAlgMult_eq_div (hT : T.IsTree) {h : ℝ} (hh : 0 < h) {i p k : V}
    (hp : hT.IsChild i p k) :
    isTree_shiftedAlgMult hT h i k =
      T.shiftedDoublyStochMatrix h p i / T.shiftedDoublyStochMatrix h k i := by
  suffices ∀ n : ℕ, ∀ {p k : V}, Fintype.card V - T.dist i k = n → hT.IsChild i p k →
      isTree_shiftedAlgMult hT h i k =
        T.shiftedDoublyStochMatrix h p i / T.shiftedDoublyStochMatrix h k i from
    this (Fintype.card V - T.dist i k) rfl hp
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p k hn hp
    have hlap := T.shiftedDoublyStochMatrix_laplace_eq hh i k
    rw [ite_eq_right hp.ne_root.symm, T.shiftedDoublyStochMatrix_comm hh i k] at hlap
    obtain ⟨hnb, hp_notMem⟩ := neighborFinset_eq_insert_childrenFinset hT hp
    have hsum_comm :
        ∑ u ∈ T.neighborFinset k, T.shiftedDoublyStochMatrix h i u =
          T.shiftedDoublyStochMatrix h p i +
            ∑ j ∈ hT.childrenFinset i k, T.shiftedDoublyStochMatrix h j i := by
      rw [hnb, sum_insert hp_notMem, T.shiftedDoublyStochMatrix_comm hh i p]
      exact congrArg _ (sum_congr rfl fun j _ ↦ T.shiftedDoublyStochMatrix_comm hh i j)
    rw [hsum_comm] at hlap
    have hbki_pos : 0 < T.shiftedDoublyStochMatrix h k i :=
      hT.connected.shiftedDoublyStochMatrix_pos hh k i
    have hchild_sum :
        ∑ j ∈ hT.childrenFinset i k, T.shiftedDoublyStochMatrix h j i =
          (∑ j ∈ hT.childrenFinset i k, 1 / isTree_shiftedAlgMult hT h i j) *
            T.shiftedDoublyStochMatrix h k i := by
      rw [sum_mul]; refine sum_congr rfl fun j hj ↦ ?_
      have hkj : hT.IsChild i k j := (hT.mem_childrenFinset_iff).mp hj
      have hdist : T.dist i j = T.dist i k + 1 := (hT.isChild_iff_adj_and_dist_eq.mp hkj).2
      have hlt := dist_lt_card_of_isTree hT i j
      rw [ih (Fintype.card V - T.dist i j) (by omega) rfl hkj, one_div_div,
        div_mul_cancel₀ _ hbki_pos.ne']
    rw [hchild_sum] at hlap
    have hprod :
        h * (isTree_shiftedAlgMult hT h i k * T.shiftedDoublyStochMatrix h k i -
          T.shiftedDoublyStochMatrix h p i) = 0 := by
      rw [isTree_shiftedAlgMult_eq]
      have hh0 : h * (1 / h) = 1 := mul_one_div_cancel hh.ne'
      linear_combination hlap + T.shiftedDoublyStochMatrix h k i * hh0
    rw [eq_div_iff hbki_pos.ne']; linarith [(mul_eq_zero.mp hprod).resolve_left hh.ne']

/-- In Algorithm $B_T$, the multiplier on every directed edge `p → k` in `(T, i)` equals the exact
ratio `b_{pi} / b_{ki}` of entries in the `i`-th column of `T.doublyStochMatrix`. -/
theorem isTree_algMult_eq_div (hT : T.IsTree) {i p k : V} (hp : hT.IsChild i p k) :
    isTree_algMult hT i k = T.doublyStochMatrix p i / T.doublyStochMatrix k i := by
  rw [isTree_algMult_def, isTree_shiftedAlgMult_eq_div hT zero_lt_one hp,
    shiftedDoublyStochMatrix_one]

/-- Exact relationship at the root `i`: for `0 < h`, `(h * isTree_shiftedAlgMult hT h i i) *
B^h_{ii} = 1`, so `(isTree_shiftedAlgMult hT h i i)⁻¹ = h * B^h_{ii}`. -/
theorem isTree_inv_shiftedAlgMult_root_eq (hT : T.IsTree) {h : ℝ} (hh : 0 < h) (i : V) :
    (isTree_shiftedAlgMult hT h i i)⁻¹ = h * T.shiftedDoublyStochMatrix h i i := by
  have hlap := T.shiftedDoublyStochMatrix_laplace_eq hh i i
  rw [ite_eq_left rfl, neighborFinset_root_eq_childrenFinset hT i] at hlap
  have hbii_pos : 0 < T.shiftedDoublyStochMatrix h i i := T.shiftedDoublyStochMatrix_diag_pos hh i
  have hchild_sum :
      ∑ j ∈ hT.childrenFinset i i, T.shiftedDoublyStochMatrix h i j =
        (∑ j ∈ hT.childrenFinset i i, 1 / isTree_shiftedAlgMult hT h i j) *
          T.shiftedDoublyStochMatrix h i i := by
    rw [sum_mul]
    refine sum_congr rfl fun j hj ↦ ?_
    have hij : hT.IsChild i i j := (hT.mem_childrenFinset_iff).mp hj
    rw [T.shiftedDoublyStochMatrix_comm hh i j, isTree_shiftedAlgMult_eq_div hT hh hij,
      one_div_div, div_mul_cancel₀ _ hbii_pos.ne']
  rw [hchild_sum] at hlap
  have hprod : isTree_shiftedAlgMult hT h i i * (h * T.shiftedDoublyStochMatrix h i i) = 1 := by
    rw [isTree_shiftedAlgMult_eq]
    have hh0 : h * (1 / h) = 1 := mul_one_div_cancel hh.ne'
    linear_combination hlap + T.shiftedDoublyStochMatrix h i i * hh0
  exact inv_eq_of_mul_eq_one_right hprod

/-- For any finite tree `T`, root `i`, and `0 < h`, `(isTree_shiftedAlgMult hT h i i)⁻¹ =
T.shiftedDoublyStochMatrix h i i` holds if and only if `h = 1`. -/
theorem isTree_inv_shiftedAlgMult_root_eq_diag_iff (hT : T.IsTree) {h : ℝ} (hh : 0 < h) (i : V) :
    (isTree_shiftedAlgMult hT h i i)⁻¹ = T.shiftedDoublyStochMatrix h i i ↔ h = 1 := by
  rw [isTree_inv_shiftedAlgMult_root_eq hT hh i]
  have hbii_pos : 0 < T.shiftedDoublyStochMatrix h i i := T.shiftedDoublyStochMatrix_diag_pos hh i
  exact ⟨fun heq ↦ mul_right_cancel₀ hbii_pos.ne' (heq.trans (one_mul _).symm),
    fun h1 ↦ h1 ▸ one_mul _⟩

/-- Concrete refutation on `starGraph (0 : Fin 2)` at step `h = 2`: the unscaled root formula
`(isTree_shiftedAlgMult · 2 0 0)⁻¹` does not equal `shiftedDoublyStochMatrix 2 0 0`. -/
theorem inv_shiftedAlgMult_starGraph_fin_two_ne :
    (isTree_shiftedAlgMult (isTree_starGraph (0 : Fin 2)) 2 0 0)⁻¹ ≠
      (starGraph (0 : Fin 2)).shiftedDoublyStochMatrix 2 0 0 := by
  intro heq
  have h21 : (2 : ℝ) = 1 :=
    (isTree_inv_shiftedAlgMult_root_eq_diag_iff (isTree_starGraph (0 : Fin 2)) zero_lt_two 0).mp heq
  norm_num at h21

/-- Correctness of the shifted tree algorithm: for `0 < h`, `isTree_shiftedAlgColumn hT h i` equals
the `i`-th column of `T.shiftedDoublyStochMatrix h`. -/
theorem isTree_shiftedAlgColumn_eq (hT : T.IsTree) {h : ℝ} (hh : 0 < h) (i k : V) :
    isTree_shiftedAlgColumn hT h i k = T.shiftedDoublyStochMatrix h k i := by
  suffices ∀ d : ℕ, ∀ u : V, T.dist i u = d →
      isTree_shiftedAlgColumn hT h i u = T.shiftedDoublyStochMatrix h u i from
    this (T.dist i k) k rfl
  intro d
  induction d with
  | zero =>
    intro u hd
    obtain rfl : u = i := (hT.connected.dist_eq_zero_iff.mp hd).symm
    rw [isTree_shiftedAlgColumn_self, mul_inv, isTree_inv_shiftedAlgMult_root_eq hT hh u,
      inv_mul_cancel_left₀ hh.ne']
  | succ d ih =>
    intro u hd
    have hui : u ≠ i := by rintro rfl; simp at hd
    have hp : hT.IsChild i (hT.treeParent i u) u := hT.isChild_treeParent hui
    have hdp : T.dist i (hT.treeParent i u) = d := by
      have := hp.vertexLength_eq; rw [vertexLength_def, vertexLength_def] at this; omega
    have hbp : 0 < T.shiftedDoublyStochMatrix h (hT.treeParent i u) i :=
      hT.connected.shiftedDoublyStochMatrix_pos hh (hT.treeParent i u) i
    rw [isTree_shiftedAlgColumn_of_isChild hT h hp, ih (hT.treeParent i u) hdp,
      isTree_shiftedAlgMult_eq_div hT hh hp, div_div_eq_mul_div, mul_comm,
      mul_div_cancel_right₀ _ hbp.ne']

/-- Correctness of Algorithm $B_T$: `isTree_algColumn hT i` equals the `i`-th column of
`T.doublyStochMatrix`. -/
theorem isTree_algColumn_eq (hT : T.IsTree) (i k : V) :
    isTree_algColumn hT i k = T.doublyStochMatrix k i := by
  rw [isTree_algColumn_def, isTree_shiftedAlgColumn_eq hT zero_lt_one i k,
    shiftedDoublyStochMatrix_one]

end TreeAlgorithmCorrectness

/-! ### Multiplier bounds, tightness characterization, and minimum-child lower bound -/

section MultiplierBounds

variable {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]

/-- Shifted multiplier inequalities: for `0 < h` and any directed edge `p → k` in `(T, i)`,
`1 + 1/h ≤ (1 - h/(h + 1)) d_k + h/(h + 1) + 1/h ≤ m^h_{pk} ≤ d_k + 1/h`. -/
theorem isTree_shiftedAlgMult_bounds (hT : T.IsTree) {h : ℝ} (hh : 0 < h) {i p k : V}
    (hp : hT.IsChild i p k) :
    1 + 1 / h ≤ (1 - h / (h + 1)) * (T.degree k : ℝ) + h / (h + 1) + 1 / h ∧
      (1 - h / (h + 1)) * (T.degree k : ℝ) + h / (h + 1) + 1 / h ≤
        isTree_shiftedAlgMult hT h i k ∧
      isTree_shiftedAlgMult hT h i k ≤ (T.degree k : ℝ) + 1 / h := by
  suffices ∀ n : ℕ, ∀ {p k : V}, Fintype.card V - T.dist i k = n → hT.IsChild i p k →
      1 + 1 / h ≤ (1 - h / (h + 1)) * (T.degree k : ℝ) + h / (h + 1) + 1 / h ∧
        (1 - h / (h + 1)) * (T.degree k : ℝ) + h / (h + 1) + 1 / h ≤
          isTree_shiftedAlgMult hT h i k ∧
        isTree_shiftedAlgMult hT h i k ≤ (T.degree k : ℝ) + 1 / h from
    this (Fintype.card V - T.dist i k) rfl hp
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p k hn hp
    have hcard_nat := card_childrenFinset_add_one_of_isChild hT hp
    have hdeg_ge_one : (1 : ℝ) ≤ (T.degree k : ℝ) := by exact_mod_cast (by omega : 1 ≤ T.degree k)
    have hcard_real := card_childrenFinset_real_of_isChild hT hp
    have hcoeff_nonneg : 0 ≤ 1 - h / (h + 1) := by
      have : 1 - h / (h + 1) = 1 / (h + 1) := by field_simp; ring
      rw [this]; positivity
    have hleft : 1 + 1 / h ≤ (1 - h / (h + 1)) * (T.degree k : ℝ) + h / (h + 1) + 1 / h := by
      have := mul_le_mul_of_nonneg_left hdeg_ge_one hcoeff_nonneg; linarith
    have hchild_bounds :
        ∀ j ∈ hT.childrenFinset i k,
          0 ≤ 1 / isTree_shiftedAlgMult hT h i j ∧
            1 / isTree_shiftedAlgMult hT h i j ≤ h / (h + 1) := by
      intro j hj
      have hkj : hT.IsChild i k j := (hT.mem_childrenFinset_iff).mp hj
      have hdist : T.dist i j = T.dist i k + 1 := (hT.isChild_iff_adj_and_dist_eq.mp hkj).2
      have hlt := dist_lt_card_of_isTree hT i j
      obtain ⟨h1, h2, -⟩ := ih (Fintype.card V - T.dist i j) (by omega) rfl hkj
      have hbase_pos : 0 < 1 + 1 / h := by positivity
      have hmj_ge : 1 + 1 / h ≤ isTree_shiftedAlgMult hT h i j := h1.trans h2
      have hmj_pos : 0 < isTree_shiftedAlgMult hT h i j := hbase_pos.trans_le hmj_ge
      refine ⟨by positivity, ?_⟩
      have hinv := one_div_le_one_div_of_le hbase_pos hmj_ge
      have hsimp : 1 / (1 + 1 / h) = h / (h + 1) := by field_simp
      rwa [hsimp] at hinv
    have hsum_nonneg : 0 ≤ ∑ j ∈ hT.childrenFinset i k, 1 / isTree_shiftedAlgMult hT h i j :=
      sum_nonneg fun j hj ↦ (hchild_bounds j hj).1
    have hsum_le : ∑ j ∈ hT.childrenFinset i k, 1 / isTree_shiftedAlgMult hT h i j ≤
        ((T.degree k : ℝ) - 1) * (h / (h + 1)) :=
      (sum_le_sum fun j hj ↦ (hchild_bounds j hj).2).trans (by simp [hcard_real])
    rw [isTree_shiftedAlgMult_eq]; exact ⟨hleft, by linarith, by linarith⟩

/-- Multiplier bounds in Algorithm $B_T$: for every directed edge `p → k` in `(T, i)`,
`2 ≤ (1/2) d_k + 3/2 ≤ m_{pk} ≤ d_k + 1`. -/
theorem isTree_algMult_bounds (hT : T.IsTree) {i p k : V} (hp : hT.IsChild i p k) :
    2 ≤ (1 / 2 : ℝ) * (T.degree k : ℝ) + 3 / 2 ∧
      (1 / 2 : ℝ) * (T.degree k : ℝ) + 3 / 2 ≤ isTree_algMult hT i k ∧
      isTree_algMult hT i k ≤ (T.degree k : ℝ) + 1 := by
  obtain ⟨h1, h2, h3⟩ := isTree_shiftedAlgMult_bounds hT zero_lt_one hp
  rw [← isTree_algMult_def] at h2 h3; exact ⟨by linarith, by linarith, by linarith⟩

/-- On any pendant edge `p → k` (`T.IsPendant k`), equality holds throughout the multiplier bounds
and every term equals `2`. -/
theorem isTree_algMult_bounds_eq_two_of_isPendant (hT : T.IsTree) {i p k : V}
    (hp : hT.IsChild i p k) (hk : T.IsPendant k) :
    (1 / 2 : ℝ) * (T.degree k : ℝ) + 3 / 2 = 2 ∧
      isTree_algMult hT i k = 2 ∧
      (T.degree k : ℝ) + 1 = 2 := by
  have hdeg : T.degree k = 1 := isPendant_iff.mp hk
  exact ⟨by rw [hdeg]; norm_num, isTree_algMult_of_isPendant hT hp.ne_root hk,
    by rw [hdeg]; norm_num⟩

/-- Tightness of the lower bound in `isTree_algMult_bounds`: for any directed edge `p → k` in
`(T, i)`, `m_{pk} = (1/2) d_k + 3/2` holds if and only if every child of `k` is a pendant vertex in
`T`. -/
theorem isTree_algMult_eq_lower_bound_iff (hT : T.IsTree) {i p k : V}
    (hp : hT.IsChild i p k) :
    isTree_algMult hT i k = (1 / 2 : ℝ) * (T.degree k : ℝ) + 3 / 2 ↔
      ∀ j ∈ hT.childrenFinset i k, T.IsPendant j := by
  have hcard_real := card_childrenFinset_real_of_isChild hT hp
  have hdiff : isTree_algMult hT i k - ((1 / 2 : ℝ) * (T.degree k : ℝ) + 3 / 2) =
      ∑ j ∈ hT.childrenFinset i k, ((1 / 2 : ℝ) - 1 / isTree_algMult hT i j) := by
    rw [isTree_algMult_eq, sum_sub_distrib, sum_const, nsmul_eq_mul, hcard_real]; ring
  have hterm_nonneg : ∀ j ∈ hT.childrenFinset i k, 0 ≤ (1 / 2 : ℝ) - 1 / isTree_algMult hT i j := by
    intro j hj
    obtain ⟨h1, h2, -⟩ := isTree_algMult_bounds hT ((hT.mem_childrenFinset_iff).mp hj)
    have := one_div_le_one_div_of_le zero_lt_two (h1.trans h2); linarith
  rw [← sub_eq_zero, hdiff, sum_eq_zero_iff_of_nonneg hterm_nonneg]
  refine forall₂_congr fun j hj ↦ ?_
  have hkj : hT.IsChild i k j := (hT.mem_childrenFinset_iff).mp hj
  constructor
  · intro hzero
    obtain ⟨h1, hmid, -⟩ := isTree_algMult_bounds hT hkj
    have hne : isTree_algMult hT i j ≠ 0 := by linarith
    have hinv : 1 / isTree_algMult hT i j = (1 / 2 : ℝ) := by linarith
    have hm2 : isTree_algMult hT i j = 2 := by field_simp at hinv; linarith
    rw [hm2] at hmid
    have hdeg_le : T.degree j ≤ 1 := by exact_mod_cast (by linarith : (T.degree j : ℝ) ≤ 1)
    have hcard_j := card_childrenFinset_add_one_of_isChild hT hkj
    exact isPendant_iff.mpr (by omega)
  · intro hj_pend; rw [isTree_algMult_of_isPendant hT hkj.ne_root hj_pend, sub_self]

/-- Universal lower bound on `isTree_algMult hT i k` in terms of any positive uniform lower bound
`mStar` for the outgoing child multipliers `{isTree_algMult hT i j | j ∈ hT.childrenFinset i k}`.
-/
theorem isTree_algMult_ge_of_forall_le_children (hT : T.IsTree) {i p k : V}
    (hp : hT.IsChild i p k) {mStar : ℝ} (hm : 0 < mStar)
    (hle : ∀ j ∈ hT.childrenFinset i k, mStar ≤ isTree_algMult hT i j) :
    (1 - 1 / mStar) * (T.degree k : ℝ) + 1 + 1 / mStar ≤ isTree_algMult hT i k := by
  have hcard_real := card_childrenFinset_real_of_isChild hT hp
  have hsum_le : ∑ j ∈ hT.childrenFinset i k, 1 / isTree_algMult hT i j ≤
      ((T.degree k : ℝ) - 1) * (1 / mStar) :=
    (sum_le_sum fun j hj ↦ one_div_le_one_div_of_le hm (hle j hj)).trans (by simp [hcard_real])
  rw [isTree_algMult_eq]
  have hid : (T.degree k : ℝ) + 1 - ((T.degree k : ℝ) - 1) * (1 / mStar) =
      (1 - 1 / mStar) * (T.degree k : ℝ) + 1 + 1 / mStar := by ring
  linarith

/-- Minimum-child multiplier bound: when `k` has at least one child in `(T, i)` and `mStar` is the
minimum of `isTree_algMult hT i` over `hT.childrenFinset i k`,
`(1 - 1 / mStar) d_k + 1 + 1 / mStar ≤ m_{pk}`. -/
theorem isTree_algMult_ge_of_children_nonempty (hT : T.IsTree) {i p k : V}
    (hp : hT.IsChild i p k) (hch : (hT.childrenFinset i k).Nonempty) :
    let mStar := ((hT.childrenFinset i k).image (isTree_algMult hT i)).min' (hch.image _)
    (1 - 1 / mStar) * (T.degree k : ℝ) + 1 + 1 / mStar ≤ isTree_algMult hT i k := by
  intro mStar
  obtain ⟨j₀, hj₀, hmj₀⟩ := mem_image.mp (min'_mem _ (hch.image (isTree_algMult hT i)))
  obtain ⟨h1, h2, -⟩ := isTree_algMult_bounds hT ((hT.mem_childrenFinset_iff).mp hj₀)
  exact isTree_algMult_ge_of_forall_le_children hT hp (by linarith) fun j hj ↦
    min'_le _ _ (mem_image_of_mem _ hj)

end MultiplierBounds

/-! ### Degree-`3` trees $\mathcal{T}^{(3)}_n$ and entrywise bounds on $B_T$ -/

section DegreeThreeTrees

variable {V : Type*} [Fintype V]

/-- A finite simple graph `T` belongs to the class $\mathcal{T}^{(3)}$ of degree-`3` trees if `T`
is a tree and every non-pendant vertex of `T` has degree `3`. -/
@[expose]
def IsDegreeThreeTree (T : SimpleGraph V) [DecidableRel T.Adj] : Prop :=
  T.IsTree ∧ ∀ v : V, ¬ T.IsPendant v → T.degree v = 3

/-- Definitional formula for `IsDegreeThreeTree`. -/
theorem isDegreeThreeTree_def (T : SimpleGraph V) [DecidableRel T.Adj] :
    IsDegreeThreeTree T ↔ T.IsTree ∧ ∀ v : V, ¬ T.IsPendant v → T.degree v = 3 := Iff.rfl

@[simp, grind =]
theorem isDegreeThreeTree_iff {T : SimpleGraph V} [DecidableRel T.Adj] :
    IsDegreeThreeTree T ↔ T.IsTree ∧ ∀ v : V, ¬ T.IsPendant v → T.degree v = 3 := Iff.rfl

/-- Lower-bound path-decay weight $\tilde{\eta}(i, j)$ for degree-`3` trees:
`(1 / 2) * (1 / 4) ^ (T.dist i j - 1)` if `j` is pendant, and `(1 / 4) ^ T.dist i j` otherwise. -/
noncomputable def etaTilde (T : SimpleGraph V) [DecidableRel T.Adj] (i j : V) : ℝ :=
  if T.IsPendant j then (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (T.dist i j - 1) else (1 / 4 : ℝ) ^ T.dist i j

/-- Definitional formula for `etaTilde`. -/
theorem etaTilde_def (T : SimpleGraph V) [DecidableRel T.Adj] (i j : V) :
    etaTilde T i j =
      if T.IsPendant j then (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (T.dist i j - 1)
      else (1 / 4 : ℝ) ^ T.dist i j := by rfl

/-- Upper-bound path-decay weight $\hat{\eta}(i, j)$ for degree-`3` trees:
`(1 / 2) * (1 / 3) ^ (T.dist i j - 1)` if `j` is pendant, and `(1 / 3) ^ T.dist i j` otherwise. -/
noncomputable def etaHat (T : SimpleGraph V) [DecidableRel T.Adj] (i j : V) : ℝ :=
  if T.IsPendant j then (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ (T.dist i j - 1) else (1 / 3 : ℝ) ^ T.dist i j

/-- Definitional formula for `etaHat`. -/
theorem etaHat_def (T : SimpleGraph V) [DecidableRel T.Adj] (i j : V) :
    etaHat T i j =
      if T.IsPendant j then (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ (T.dist i j - 1)
      else (1 / 3 : ℝ) ^ T.dist i j := by rfl

private lemma etaTilde_nonneg (T : SimpleGraph V) [DecidableRel T.Adj] (i j : V) :
    0 ≤ etaTilde T i j := by rw [etaTilde_def]; split_ifs <;> positivity

private lemma etaHat_nonneg (T : SimpleGraph V) [DecidableRel T.Adj] (i j : V) :
    0 ≤ etaHat T i j := by rw [etaHat_def]; split_ifs <;> positivity

private lemma not_isPendant_parent_of_ne_root {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {i p k : V} (hp : hT.IsChild i p k) (hpi : p ≠ i) :
    ¬ T.IsPendant p := by
  have := card_childrenFinset_add_one_of_isChild hT (hT.isChild_treeParent hpi)
  have : 1 ≤ (hT.childrenFinset i p).card := card_pos.mpr ⟨k, (hT.mem_childrenFinset_iff).mpr hp⟩
  rw [isPendant_iff]; omega

private lemma degreeThree_nonPendant_step {T : SimpleGraph V} [DecidableEq V] [DecidableRel T.Adj]
    (hT : IsDegreeThreeTree T) {i p u : V} (hp : hT.1.IsChild i p u) (hu : ¬ T.IsPendant u) :
    (1 / 4 : ℝ) * T.doublyStochMatrix i p ≤ T.doublyStochMatrix i u ∧
      T.doublyStochMatrix i u ≤ (1 / 3 : ℝ) * T.doublyStochMatrix i p := by
  obtain ⟨-, hlo, hhi⟩ := isTree_algMult_bounds hT.1 hp
  rw [hT.2 u hu, Nat.cast_ofNat] at hlo hhi
  have hbu_pos := hT.1.connected.doublyStochMatrix_pos u i
  have hbiu_pos := hT.1.connected.doublyStochMatrix_pos i u
  have hrel : T.doublyStochMatrix i p = isTree_algMult hT.1 i u * T.doublyStochMatrix i u := by
    rw [T.doublyStochMatrix_comm i p, T.doublyStochMatrix_comm i u,
      isTree_algMult_eq_div hT.1 hp, div_mul_cancel₀ _ hbu_pos.ne']
  exact ⟨by nlinarith, by nlinarith⟩

private lemma degreeThree_chain_bounds {T : SimpleGraph V} [DecidableEq V] [DecidableRel T.Adj]
    (hT : IsDegreeThreeTree T) (i : V) :
    ∀ n : ℕ, ∀ u : V, T.dist i u = n → (u = i ∨ ¬ T.IsPendant u) →
      (1 / 4 : ℝ) ^ n * T.doublyStochMatrix i i ≤ T.doublyStochMatrix i u ∧
        T.doublyStochMatrix i u ≤ (1 / 3 : ℝ) ^ n * T.doublyStochMatrix i i := by
  intro n; induction n with
  | zero => intro u hd _; obtain rfl : u = i := (hT.1.connected.dist_eq_zero_iff.mp hd).symm; simp
  | succ n ih =>
    intro u hd hcond; have hui : u ≠ i := by rintro rfl; simp at hd
    have hp := hT.1.isChild_treeParent hui
    have hdp : T.dist i (hT.1.treeParent i u) = n := by
      have := hp.vertexLength_eq; rw [vertexLength_def, vertexLength_def] at this; omega
    obtain ⟨ih_lo, ih_hi⟩ :=
      ih _ hdp (or_iff_not_imp_left.mpr (not_isPendant_parent_of_ne_root hT.1 hp))
    obtain ⟨step_lo, step_hi⟩ := degreeThree_nonPendant_step hT hp (hcond.resolve_left hui)
    rw [pow_succ', mul_assoc, pow_succ', mul_assoc]
    exact ⟨(mul_le_mul_of_nonneg_left ih_lo (by norm_num)).trans step_lo,
      step_hi.trans (mul_le_mul_of_nonneg_left ih_hi (by norm_num))⟩

private lemma degreeThree_entry_ratio_bounds {T : SimpleGraph V} [DecidableEq V]
    [DecidableRel T.Adj] (hT : IsDegreeThreeTree T) {i j : V} (hij : j ≠ i) :
    etaTilde T i j * T.doublyStochMatrix i i ≤ T.doublyStochMatrix i j ∧
      T.doublyStochMatrix i j ≤ etaHat T i j * T.doublyStochMatrix i i := by
  by_cases hj : T.IsPendant j
  · have hp := hT.1.isChild_treeParent hij
    have hdp : T.dist i j - 1 = T.dist i (hT.1.treeParent i j) := by
      have := hp.vertexLength_eq; rw [vertexLength_def, vertexLength_def] at this; omega
    obtain ⟨hlo, hhi⟩ := degreeThree_chain_bounds hT i (T.dist i (hT.1.treeParent i j)) _ rfl
      (or_iff_not_imp_left.mpr (not_isPendant_parent_of_ne_root hT.1 hp))
    have hrel : T.doublyStochMatrix i (hT.1.treeParent i j) = 2 * T.doublyStochMatrix i j := by
      rw [T.doublyStochMatrix_comm i _, T.doublyStochMatrix_comm i j,
        ← div_mul_cancel₀ (T.doublyStochMatrix _ i) (hT.1.connected.doublyStochMatrix_pos j i).ne',
        ← isTree_algMult_eq_div hT.1 hp, isTree_algMult_of_isPendant hT.1 hij hj]
    rw [etaTilde_def, etaHat_def, ite_eq_left hj, ite_eq_left hj, hdp]
    exact ⟨by linarith, by linarith⟩
  · rw [etaTilde_def, etaHat_def, ite_eq_right hj, ite_eq_right hj]
    exact degreeThree_chain_bounds hT i (T.dist i j) j rfl (Or.inr hj)

/-- Diagonal bounds on $B_T$ for any degree-`3` tree $T \in \mathcal{T}^{(3)}$:
`(1 + ∑_{j ≠ i} \hat{\eta}(i, j))⁻¹ ≤ b_{ii} ≤ (1 + ∑_{j ≠ i} \tilde{\eta}(i, j))⁻¹`. -/
theorem isDegreeThreeTree_doublyStochMatrix_diag_bounds {T : SimpleGraph V} [DecidableEq V]
    [DecidableRel T.Adj] (hT : IsDegreeThreeTree T) (i : V) :
    (1 + ∑ j ∈ Finset.univ.erase i, etaHat T i j)⁻¹ ≤ T.doublyStochMatrix i i ∧
      T.doublyStochMatrix i i ≤ (1 + ∑ j ∈ Finset.univ.erase i, etaTilde T i j)⁻¹ := by
  have hrow : T.doublyStochMatrix i i + ∑ j ∈ univ.erase i, T.doublyStochMatrix i j = 1 := by
    rw [add_sum_erase _ _ (mem_univ i), T.sum_row_doublyStochMatrix i]
  have hsum_lo : (∑ j ∈ univ.erase i, etaTilde T i j) * T.doublyStochMatrix i i ≤
      ∑ j ∈ univ.erase i, T.doublyStochMatrix i j := by
    rw [sum_mul]
    exact sum_le_sum fun j hj ↦ (degreeThree_entry_ratio_bounds hT (ne_of_mem_erase hj)).1
  have hsum_hi : ∑ j ∈ univ.erase i, T.doublyStochMatrix i j ≤
      (∑ j ∈ univ.erase i, etaHat T i j) * T.doublyStochMatrix i i := by
    rw [sum_mul]
    exact sum_le_sum fun j hj ↦ (degreeThree_entry_ratio_bounds hT (ne_of_mem_erase hj)).2
  have hhat_pos : 0 < 1 + ∑ j ∈ univ.erase i, etaHat T i j := by
    have := sum_nonneg (s := univ.erase i) fun j _ ↦ etaHat_nonneg T i j; linarith
  have htilde_pos : 0 < 1 + ∑ j ∈ univ.erase i, etaTilde T i j := by
    have := sum_nonneg (s := univ.erase i) fun j _ ↦ etaTilde_nonneg T i j; linarith
  exact ⟨by rw [inv_eq_one_div, div_le_iff₀ hhat_pos]; linarith,
    by rw [inv_eq_one_div, le_div_iff₀ htilde_pos]; linarith⟩

/-- Off-diagonal bounds on $B_T$ for any degree-`3` tree $T \in \mathcal{T}^{(3)}$ and `j ≠ i`:
$\tilde{\eta}(i, j) (1 + \sum_{k \neq i} \hat{\eta}(i, k))^{-1} \le b_{ij} \le
\hat{\eta}(i, j) (1 + \sum_{k \neq i} \tilde{\eta}(i, k))^{-1}$. -/
theorem isDegreeThreeTree_doublyStochMatrix_offDiag_bounds {T : SimpleGraph V} [DecidableEq V]
    [DecidableRel T.Adj] (hT : IsDegreeThreeTree T) {i j : V} (hij : j ≠ i) :
    etaTilde T i j * (1 + ∑ k ∈ Finset.univ.erase i, etaHat T i k)⁻¹ ≤
        T.doublyStochMatrix i j ∧
      T.doublyStochMatrix i j ≤
        etaHat T i j * (1 + ∑ k ∈ Finset.univ.erase i, etaTilde T i k)⁻¹ := by
  obtain ⟨hlo, hhi⟩ := isDegreeThreeTree_doublyStochMatrix_diag_bounds hT i
  obtain ⟨rlo, rhi⟩ := degreeThree_entry_ratio_bounds hT hij
  exact ⟨(mul_le_mul_of_nonneg_left hlo (etaTilde_nonneg T i j)).trans rlo,
    rhi.trans (mul_le_mul_of_nonneg_left hhi (etaHat_nonneg T i j))⟩
end DegreeThreeTrees

/-- The `4`-vertex star graph `starGraph (3 : Fin 4)` is a non-degenerate witness of
`IsDegreeThreeTree`: its center `3` has degree `3` and its leaves `0, 1, 2` are pendant. -/
theorem isDegreeThreeTree_starGraph_fin_four : IsDegreeThreeTree (starGraph (3 : Fin 4)) := by
  refine ⟨isTree_starGraph (3 : Fin 4), fun v hv ↦ ?_⟩
  rcases eq_or_ne v 3 with rfl | hne
  · simp [degree_starGraph_center]
  · exact absurd (isPendant_iff.mpr (degree_starGraph_of_ne_center hne)) hv
end Papers.arxiv_2509_18773

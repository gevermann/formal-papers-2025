module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruixi Luo, Taikun Zhu, Kai Jin, "Sum-of-Max
   Chain Partition of a Tree", arXiv:2503.11526, https://arxiv.org/abs/2503.11526. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11526.DPOptimality
public import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel

/-!
# Structural Lemmas for Sum-of-Max and Generalized Chain Partition

This module proves the core structural lemmas underlying the `O(n log n)` heap-over-heap
algorithm of Ruixi Luo, Taikun Zhu, and Kai Jin, *Sum-of-Max Chain Partition of a Tree*
(`arXiv:2503.11526`):

* **Lemma 1 (`lem:cost substract`, `main.tex:280-291`)**: cost-difference invariance along
  buckets (`mem_winMinus_and_nextRankMax_eq_self`, `dpCost_sub_eq_dpCost_sub_self`,
  `dpCost_sub_eq_of_inBucket`).
* **Lemma 2 (`lem:findmin`, `main.tex:396-399`)**: heap-over-heap minimization reduces `F[v]`
  to taking the minimum over the per-bucket minima (`dpVal_eq_min_bucket_mins`).
* **Lemma 5 (`lem:once`, `main.tex:710-719`)**: monotonicity of windows and maximality sets
  along ancestor chains (`notMem_window_of_notMem_window_descendant`,
  `notMem_winStar_of_notMem_winStar_descendant`) and global "at-most-once" counting bounds
  (`sum_card_exitingWindow_le`, `sum_card_losingMaximal_le`).
* **Lemma 6 (`lem:s_v geq s_x`, `main.tex:773-776`)**:
  - `not_literal_lemma_s_v_geq_s_x`: compiling counterexample (under standard Lean axioms and
    all standing hypotheses `0 ≤ w ≤ w₀`) showing the literal statement omitting `x ∈ win_v`
    fails when `x` exits `win_v`.
  - `rk_le_of_mem_winStar_inter_window_sdiff`, `nextRankMax_eq_parent_of_lost_maximal`: sharp
    repaired Lemma 6 under `x ∈ win*_c ∩ win_v \ win*_v`, plus the transitivity remark
    (`main.tex:808-810`) and the `Update-s-maximal` key-shift identity (`main.tex:796-801`).
-/

public section

namespace Papers.arxiv_2503_11526

open SimpleGraph

/-! ### Chain weight and boundary decomposition identities -/

section ChainIdentities

variable {V W S R : Type*} [Fintype V] {T : SimpleGraph V}

/-- For `x ≠ v` with `v` an ancestor of `x`, `T[v, x) = T[v, parent(x)]`. -/
theorem properChainVertices_eq_chainVertices_treeParent (hT : T.IsTree) {r v x : V}
    (hvx : hT.IsAncestor r v x) (hxv : x ≠ v) :
    properChainVertices hT r v x = chainVertices hT r v (hT.treeParent r x) := by
  have hxr : x ≠ r := by
    rintro rfl
    exact hxv (hT.isAncestor_root_iff.mp hvx).symm
  ext p
  simp only [mem_properChainVertices, mem_chainVertices]
  constructor
  · rintro ⟨hpx_ne, hvp, hpx⟩
    rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hxr).mp hpx with rfl | h
    · exact (hpx_ne rfl).elim
    · exact ⟨hvp, h⟩
  · rintro ⟨hvp, hppar⟩
    refine ⟨?_, hvp, hT.isAncestor_trans hppar (hT.treeParent_isAncestor hxr)⟩
    rintro rfl
    exact (hT.isChild_treeParent hxr).ne
      (hT.isAncestor_antisymm (hT.treeParent_isAncestor hxr) hppar)

/-- Chain weights split additively at any intermediate vertex `x ∈ T[v, u]`. -/
theorem chainWeight_eq_add_of_isAncestor (hT : T.IsTree) {r v x u : V} [AddCommMonoid W]
    (w : V → W) (hvx : hT.IsAncestor r v x) (hxu : hT.IsAncestor r x u) :
    chainWeight hT r w v u =
      (∑ j ∈ properChainVertices hT r v x, w j) + chainWeight hT r w x u := by
  classical
  rw [chainWeight_eq_sum, chainWeight_eq_sum, chainVertices_eq_proper_union hvx hxu,
    Finset.sum_union disjoint_properChain_chain]

/-- For a child `c` of `v` and `u ∈ T_c`, `chainWeight v u = w v + chainWeight c u`. -/
theorem chainWeight_child (hT : T.IsTree) {r v c u : V} [AddCommMonoid W] (w : V → W)
    (hc : hT.IsChild r v c) (hcu : hT.IsAncestor r c u) :
    chainWeight hT r w v u = w v + chainWeight hT r w c u := by
  rw [chainWeight_eq_add_of_isAncestor hT w hc.isAncestor hcu,
    properChainVertices_eq_chainVertices_treeParent hT hc.isAncestor hc.ne.symm,
    hT.isAncestor_treeParent_of_isChild hc, chainVertices_self, Finset.sum_singleton]

/-- Nonnegative weights imply `chainWeight x u ≤ chainWeight v u` whenever `v ≤ x ≤ u`. -/
theorem chainWeight_le_of_isAncestor (hT : T.IsTree) {r v x u : V}
    [AddCommMonoid W] [Preorder W] [IsOrderedAddMonoid W]
    {w : V → W} (hw0 : ∀ j, 0 ≤ w j)
    (hvx : hT.IsAncestor r v x) (hxu : hT.IsAncestor r x u) :
    chainWeight hT r w x u ≤ chainWeight hT r w v u := by
  rw [chainWeight_eq_add_of_isAncestor hT w hvx hxu]
  have hnonneg : 0 ≤ ∑ j ∈ properChainVertices hT r v x, w j :=
    Finset.sum_nonneg fun j _ ↦ hw0 j
  calc chainWeight hT r w x u = 0 + chainWeight hT r w x u := (zero_add _).symm
    _ ≤ (∑ j ∈ properChainVertices hT r v x, w j) + chainWeight hT r w x u := by gcongr

/-- Nonnegative weights imply `chainWeight v x ≤ chainWeight v u` whenever `x` is an ancestor
of `u`. -/
theorem chainWeight_le_of_prefix (hT : T.IsTree) {r v x u : V}
    [AddCommMonoid W] [Preorder W] [IsOrderedAddMonoid W]
    {w : V → W} (hw0 : ∀ j, 0 ≤ w j) (hxu : hT.IsAncestor r x u) :
    chainWeight hT r w v x ≤ chainWeight hT r w v u := by
  rw [chainWeight_eq_sum, chainWeight_eq_sum]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) (fun j _ _ ↦ hw0 j)
  obtain ⟨hvp, hpx⟩ := mem_chainVertices.mp hp
  exact mem_chainVertices.mpr ⟨hvp, hT.isAncestor_trans hpx hxu⟩

/-- Boundary decomposition: for `v ≤ x ≤ i` with `x ≠ v`, `chainBoundary v i` is the disjoint
union of `(chainBoundary v (parent x)).erase x` and `chainBoundary x i`, with `x` lying in
`chainBoundary v (parent x)`. -/
theorem chainBoundary_split [DecidableEq V] (hT : T.IsTree) {r v x i : V}
    (hvx : hT.IsAncestor r v x) (hxi : hT.IsAncestor r x i) (hxv : x ≠ v) :
    x ∈ chainBoundary hT r v (hT.treeParent r x) ∧
    Disjoint ((chainBoundary hT r v (hT.treeParent r x)).erase x) (chainBoundary hT r x i) ∧
    chainBoundary hT r v i =
      (chainBoundary hT r v (hT.treeParent r x)).erase x ∪ chainBoundary hT r x i := by
  have hxr : x ≠ r := by
    rintro rfl
    exact hxv (hT.isAncestor_root_iff.mp hvx).symm
  have hvpx : hT.IsAncestor r v (hT.treeParent r x) := by
    rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hxr).mp hvx with rfl | h
    · exact (hxv rfl).elim
    · exact h
  have hsplit : chainVertices hT r v i =
      chainVertices hT r v (hT.treeParent r x) ∪ chainVertices hT r x i := by
    rw [chainVertices_eq_proper_union hvx hxi,
      properChainVertices_eq_chainVertices_treeParent hT hvx hxv]
  have hdisj_chains : Disjoint (chainVertices hT r v (hT.treeParent r x))
      (chainVertices hT r x i) := by
    rw [← properChainVertices_eq_chainVertices_treeParent hT hvx hxv]
    exact disjoint_properChain_chain
  have hx_mem : x ∈ chainBoundary hT r v (hT.treeParent r x) := by
    refine mem_chainBoundary.mpr ⟨?_, hxr, right_mem_chainVertices hvpx⟩
    intro hx_in
    exact (hT.isChild_treeParent hxr).ne
      (hT.isAncestor_antisymm (hT.treeParent_isAncestor hxr) (mem_chainVertices.mp hx_in).2)
  have hdisj_b : Disjoint ((chainBoundary hT r v (hT.treeParent r x)).erase x)
      (chainBoundary hT r x i) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have hpar1 := (mem_chainBoundary.mp (Finset.mem_of_mem_erase hj1)).2.2
    have hpar2 := (mem_chainBoundary.mp hj2).2.2
    exact Finset.disjoint_left.mp hdisj_chains hpar1 hpar2
  refine ⟨hx_mem, hdisj_b, ?_⟩
  ext j
  simp only [Finset.mem_union, Finset.mem_erase, mem_chainBoundary, hsplit]
  constructor
  · rintro ⟨hj_not, hjr, hpar1 | hpar2⟩
    · refine Or.inl ⟨?_, fun h ↦ hj_not (Or.inl h), hjr, hpar1⟩
      rintro rfl
      exact hj_not (Or.inr (left_mem_chainVertices hxi))
    · exact Or.inr ⟨fun h ↦ hj_not (Or.inr h), hjr, hpar2⟩
  · rintro (⟨hjx, hj_not1, hjr, hpar1⟩ | ⟨hj_not2, hjr, hpar2⟩)
    · refine ⟨?_, hjr, Or.inl hpar1⟩
      rintro (h1 | h2)
      · exact hj_not1 h1
      · have hxj : hT.IsAncestor r x j := (mem_chainVertices.mp h2).1
        rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hjr).mp hxj with rfl | hxpar
        · exact hjx rfl
        · have hpar_x : hT.IsAncestor r x (hT.treeParent r x) :=
            hT.isAncestor_trans hxpar (mem_chainVertices.mp hpar1).2
          exact (hT.isChild_treeParent hxr).ne
            (hT.isAncestor_antisymm (hT.treeParent_isAncestor hxr) hpar_x)
    · refine ⟨?_, hjr, Or.inr hpar2⟩
      rintro (h1 | h2)
      · have h1len := hT.vertexLength_le_of_isAncestor (mem_chainVertices.mp h1).2
        have h2len := hT.vertexLength_le_of_isAncestor (mem_chainVertices.mp hpar2).1
        have hpxlen := hT.vertexLength_treeParent_add_one hxr
        have hjlen := hT.vertexLength_treeParent_add_one hjr
        omega
      · exact hj_not2 h2

/-- Exact `chainsum` splitting identity (`eq:cost-cost`, `main.tex:314`):
for `v ≤ x ≤ i` with `x ≠ v`, `sum(v, i) - sum(x, i) = sum(v, parent x) - F[x]`. -/
theorem chainsum_sub_eq_treeParent_sub [DecidableEq V] (hT : T.IsTree) {r v x i : V}
    [AddCommMonoid W] [Preorder W] (w : V → W) (w₀ : W) (hw : ∀ u, w u ≤ w₀)
    [AddCommGroup S] [LinearOrder S] [LinearOrder R] (s : V → S) (rk : V → R)
    (hvx : hT.IsAncestor r v x) (hxi : hT.IsAncestor r x i) (hxv : x ≠ v) :
    chainsum hT r w w₀ hw s rk v i - chainsum hT r w w₀ hw s rk x i =
      chainsum hT r w w₀ hw s rk v (hT.treeParent r x) - dpVal hT r w w₀ hw s rk x := by
  obtain ⟨hx_mem, hdisj, heq⟩ := chainBoundary_split hT hvx hxi hxv
  rw [chainsum_eq_sum, chainsum_eq_sum, chainsum_eq_sum, heq, Finset.sum_union hdisj]
  have herase : ∑ j ∈ (chainBoundary hT r v (hT.treeParent r x)).erase x,
        dpVal hT r w w₀ hw s rk j + dpVal hT r w w₀ hw s rk x =
      ∑ j ∈ chainBoundary hT r v (hT.treeParent r x), dpVal hT r w w₀ hw s rk j :=
    Finset.sum_erase_add _ _ hx_mem
  rw [← herase]
  abel

/-- Child-to-parent `chainsum` shift used in `compute_F(v)` (`main.tex:518-520`):
for `c ∈ Child(v)` and `i ∈ T_c`, `sum(v, i) = sum(c, i) + (sum(v, v) - F[c])`. -/
theorem chainsum_child_shift [DecidableEq V] (hT : T.IsTree) {r v c i : V}
    [AddCommMonoid W] [Preorder W] (w : V → W) (w₀ : W) (hw : ∀ u, w u ≤ w₀)
    [AddCommGroup S] [LinearOrder S] [LinearOrder R] (s : V → S) (rk : V → R)
    (hc : hT.IsChild r v c) (hci : hT.IsAncestor r c i) :
    chainsum hT r w w₀ hw s rk v i =
      chainsum hT r w w₀ hw s rk c i +
        (chainsum hT r w w₀ hw s rk v v - dpVal hT r w w₀ hw s rk c) := by
  have hsub := chainsum_sub_eq_treeParent_sub hT w w₀ hw s rk hc.isAncestor hci hc.ne.symm
  rw [hT.isAncestor_treeParent_of_isChild hc] at hsub
  have heq : chainsum hT r w w₀ hw s rk v i =
      (chainsum hT r w w₀ hw s rk v i - chainsum hT r w w₀ hw s rk c i) +
        chainsum hT r w w₀ hw s rk c i := by abel
  rw [heq, hsub, add_comm]

end ChainIdentities

/-! ### Lemma 5 (`lem:once`): Monotonicity and global at-most-once counting bounds -/

section LemmaOnce

variable {V W R : Type*} [Fintype V] {T : SimpleGraph V}

/-- **Lemma 5(i)** (`lem:once`, `main.tex:713`): if `u` is an ancestor of `v`, `i` is a
descendant of `v`, and `i ∉ win_v`, then `i ∉ win_u`. -/
theorem notMem_window_of_notMem_window_descendant (hT : T.IsTree) {r u v i : V}
    [AddCommMonoid W] [Preorder W] [IsOrderedAddMonoid W]
    {w : V → W} (hw0 : ∀ j, 0 ≤ w j) (w₀ : W)
    (huv : hT.IsAncestor r u v) (hvi : hT.IsAncestor r v i)
    (hi : i ∉ window hT r w w₀ v) : i ∉ window hT r w w₀ u := by
  intro hiu
  apply hi
  refine mem_window.mpr ⟨hvi, le_trans ?_ (mem_window.mp hiu).2⟩
  exact chainWeight_le_of_isAncestor hT hw0 huv hvi

/-- Contrapositive of Lemma 5(i): `i ∈ win_u` and `u ≤ v ≤ i` implies `i ∈ win_v`. -/
theorem mem_window_of_mem_window_ancestor (hT : T.IsTree) {r u v i : V}
    [AddCommMonoid W] [Preorder W] [IsOrderedAddMonoid W]
    {w : V → W} (hw0 : ∀ j, 0 ≤ w j) (w₀ : W)
    (huv : hT.IsAncestor r u v) (hvi : hT.IsAncestor r v i)
    (hiu : i ∈ window hT r w w₀ u) : i ∈ window hT r w w₀ v := by
  by_contra hi
  exact notMem_window_of_notMem_window_descendant hT hw0 w₀ huv hvi hi hiu

/-- Any ancestor `x ∈ T[v, i]` of a vertex `i ∈ win_v` also lies in `win_v`. -/
theorem mem_window_of_isAncestor_mem_window (hT : T.IsTree) {r v x i : V}
    [AddCommMonoid W] [Preorder W] [IsOrderedAddMonoid W]
    {w : V → W} (hw0 : ∀ j, 0 ≤ w j) (w₀ : W)
    (hvx : hT.IsAncestor r v x) (hxi : hT.IsAncestor r x i)
    (hi : i ∈ window hT r w w₀ v) : x ∈ window hT r w w₀ v :=
  mem_window.mpr ⟨hvx, le_trans (chainWeight_le_of_prefix hT hw0 hxi) (mem_window.mp hi).2⟩

/-- **Lemma 5(ii)** (`lem:once`, `main.tex:714`): if `u` is an ancestor of `v`, `i` is a
descendant of `v`, and `i ∉ win*_v`, then `i ∉ win*_u`. -/
theorem notMem_winStar_of_notMem_winStar_descendant (hT : T.IsTree) {r u v i : V}
    [AddCommMonoid W] [Preorder W] [IsOrderedAddMonoid W] [LT R]
    {w : V → W} (hw0 : ∀ j, 0 ≤ w j) (w₀ : W) (rk : V → R)
    (huv : hT.IsAncestor r u v) (hvi : hT.IsAncestor r v i)
    (hi : i ∉ winStar hT r w w₀ rk v) : i ∉ winStar hT r w w₀ rk u := by
  intro hiu
  obtain ⟨hiu_win, hiu_max⟩ := mem_winStar.mp hiu
  have hiv_win : i ∈ window hT r w w₀ v :=
    mem_window_of_mem_window_ancestor hT hw0 w₀ huv hvi hiu_win
  apply hi
  refine mem_winStar.mpr ⟨hiv_win, isRankMaximal_iff.mpr ⟨hvi, fun p hp ↦ ?_⟩⟩
  obtain ⟨hpi_ne, hvp, hpi⟩ := mem_properChainVertices.mp hp
  exact hiu_max.lt_of_mem_properChain
    (mem_properChainVertices.mpr ⟨hpi_ne, hT.isAncestor_trans huv hvp, hpi⟩)

/-- Helper for bottom-up at-most-once counting: if a family of sets `S v` is downward-monotone
along ancestors (`i ∈ S u` with `u ≤ v ≤ i` implies `i ∈ S v`), then the sets `S c \ S v`
across all parent-child edges `(v, c)` are pairwise disjoint, so their cardinalities sum to at
most `|V|`. -/
theorem sum_card_edge_diff_le_card [DecidableEq V] (hT : T.IsTree) (r : V) (S : V → Finset V)
    (hsub : ∀ v, S v ⊆ subtreeFinset hT r v)
    (hmono : ∀ {u v i}, hT.IsAncestor r u v → hT.IsAncestor r v i → i ∈ S u → i ∈ S v) :
    (∑ v : V, ∑ c ∈ childrenOf hT r v, (S c \ S v).card) ≤ Fintype.card V := by
  classical
  have hchild_eq :
      (∑ v : V, ∑ c ∈ childrenOf hT r v, (S c \ S v).card) =
        ∑ c ∈ Finset.univ.erase r, (S c \ S (hT.treeParent r c)).card := by
    have h1 : (∑ c ∈ Finset.univ.erase r, (S c \ S (hT.treeParent r c)).card) =
        ∑ v : V, ∑ c ∈ (Finset.univ.erase r).filter (fun c ↦ hT.treeParent r c = v),
          (S c \ S (hT.treeParent r c)).card :=
      (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
    rw [h1]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hfilt : (Finset.univ.erase r).filter (fun c ↦ hT.treeParent r c = v) =
        childrenOf hT r v := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, mem_childrenOf]
      constructor
      · rintro ⟨hcr, hpar⟩
        exact (hT.treeParent_eq_iff hcr).mp hpar
      · intro hc
        exact ⟨hc.ne_root, hT.isAncestor_treeParent_of_isChild hc⟩
    rw [hfilt]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [hT.isAncestor_treeParent_of_isChild (mem_childrenOf.mp hc)]
  rw [hchild_eq]
  have hdisj : ((Finset.univ.erase r : Finset V) : Set V).PairwiseDisjoint
      (fun c ↦ S c \ S (hT.treeParent r c)) := by
    intro c₁ hc₁ c₂ hc₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    have hc₁r : c₁ ≠ r := (Finset.mem_erase.mp (Finset.mem_coe.mp hc₁)).1
    have hc₂r : c₂ ≠ r := (Finset.mem_erase.mp (Finset.mem_coe.mp hc₂)).1
    obtain ⟨hi_c1, hi_not_p1⟩ := Finset.mem_sdiff.mp hi₁
    obtain ⟨hi_c2, hi_not_p2⟩ := Finset.mem_sdiff.mp hi₂
    have h1i : hT.IsAncestor r c₁ i := mem_subtreeFinset.mp (hsub c₁ hi_c1)
    have h2i : hT.IsAncestor r c₂ i := mem_subtreeFinset.mp (hsub c₂ hi_c2)
    rcases isAncestor_total_of_isAncestor hT h1i h2i with h12 | h21
    · rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hc₂r).mp h12 with rfl | h1p2
      · exact hne rfl
      · exact hi_not_p2 (hmono h1p2
          (hT.isAncestor_trans (hT.treeParent_isAncestor hc₂r) h2i) hi_c1)
    · rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hc₁r).mp h21 with rfl | h2p1
      · exact hne rfl
      · exact hi_not_p1 (hmono h2p1
          (hT.isAncestor_trans (hT.treeParent_isAncestor hc₁r) h1i) hi_c2)
  rw [← Finset.card_biUnion hdisj]
  exact Finset.card_le_univ _

/-- **Corollary of Lemma 5(i)** (`main.tex:716`): across the entire bottom-up traversal, at most
`n` vertex-exits from windows occur (`∑_v ∑_{c ∈ Child(v)} |win_c \ win_v| ≤ |V|`). -/
theorem sum_card_exitingWindow_le [DecidableEq V] (hT : T.IsTree) (r : V)
    [AddCommMonoid W] [Preorder W] [IsOrderedAddMonoid W]
    {w : V → W} (hw0 : ∀ j, 0 ≤ w j) (w₀ : W) :
    (∑ v : V, ∑ c ∈ childrenOf hT r v, (window hT r w w₀ c \ window hT r w w₀ v).card) ≤
      Fintype.card V :=
  sum_card_edge_diff_le_card hT r (window hT r w w₀)
    (fun _ _ hu ↦ mem_subtreeFinset.mpr (mem_window.mp hu).1)
    (fun huv hvi hiu ↦ mem_window_of_mem_window_ancestor hT hw0 w₀ huv hvi hiu)

/-- **Corollary of Lemma 5(ii)** (`main.tex:718`): across the entire bottom-up traversal, at most
`n` vertices lose `rk`-maximality (`∑_v ∑_{c ∈ Child(v)} |win*_c \ win*_v| ≤ |V|`). -/
theorem sum_card_losingMaximal_le [DecidableEq V] (hT : T.IsTree) (r : V)
    [AddCommMonoid W] [Preorder W] [IsOrderedAddMonoid W] [LT R]
    {w : V → W} (hw0 : ∀ j, 0 ≤ w j) (w₀ : W) (rk : V → R) :
    (∑ v : V, ∑ c ∈ childrenOf hT r v,
        (winStar hT r w w₀ rk c \ winStar hT r w w₀ rk v).card) ≤
      Fintype.card V :=
  sum_card_edge_diff_le_card hT r (winStar hT r w w₀ rk)
    (fun _ _ hu ↦ mem_subtreeFinset.mpr (mem_window.mp (mem_winStar.mp hu).1).1)
    (fun huv hvi hiu ↦ by
      by_contra hnot
      exact notMem_winStar_of_notMem_winStar_descendant hT hw0 w₀ rk huv hvi hnot hiu)

end LemmaOnce

/-! ### Lemma 1 (`lem:cost substract`) and Lemma 2 (`lem:findmin`) -/

section CostSubstractAndFindMin

variable {V W S R : Type*} [Fintype V] {T : SimpleGraph V}

/-- **Lemma 1, part 1** (`eqn:cost_substract_1`, `main.tex:284`): if `i ∈ win⁻_v` and
`x = next_v(i)`, then `x ∈ win*_v`, `i ∈ win⁻_x`, and `next_x(i) = x`. -/
theorem mem_winMinus_and_nextRankMax_eq_self (hT : T.IsTree) {r v i : V}
    [AddCommMonoid W] [Preorder W] [IsOrderedAddMonoid W] [LinearOrder R]
    {w : V → W} (hw0 : ∀ j, 0 ≤ w j) (w₀ : W) (rk : V → R)
    (hi : i ∈ winMinus hT r w w₀ rk v) :
    let x := nextRankMax hT r rk v i
    x ∈ winStar hT r w w₀ rk v ∧
      i ∈ winMinus hT r w w₀ rk x ∧
      nextRankMax hT r rk x i = x := by
  intro x
  obtain ⟨hi_win, hi_not⟩ := mem_winMinus.mp hi
  have hvi : hT.IsAncestor r v i := (mem_window.mp hi_win).1
  have hne : i ≠ v := ne_of_mem_winMinus hi
  have hx_prop : x ∈ properChainVertices hT r v i := nextRankMax_mem_properChain rk hvi hne
  obtain ⟨hxi_ne, hvx, hxi⟩ := mem_properChainVertices.mp hx_prop
  have hx_max : IsRankMaximal hT r rk v x := nextRankMax_isRankMaximal rk hvi hne
  have hx_star : x ∈ winStar hT r w w₀ rk v :=
    mem_winStar.mpr ⟨mem_window_of_isAncestor_mem_window hT hw0 w₀ hvx hxi hi_win, hx_max⟩
  have hi_win_x : i ∈ window hT r w w₀ x :=
    mem_window_of_mem_window_ancestor hT hw0 w₀ hvx hxi hi_win
  have hle_x : ∀ p ∈ chainVertices hT r x i, rk p ≤ rk x := by
    intro p hp
    by_cases hpi : p = i
    · exact hpi ▸ rk_le_rk_nextRankMax_of_not_isRankMaximal rk hvi hi_not
    · obtain ⟨hxp, hpi'⟩ := mem_chainVertices.mp hp
      exact rk_le_rk_nextRankMax_of_mem_properChain rk hvi hne
        (mem_properChainVertices.mpr ⟨hpi, hT.isAncestor_trans hvx hxp, hpi'⟩)
  have hi_not_x : ¬IsRankMaximal hT r rk x i := by
    intro hmax_x
    have hx_in_prop : x ∈ properChainVertices hT r x i :=
      mem_properChainVertices.mpr ⟨hxi_ne, hT.isAncestor_refl r x, hxi⟩
    exact not_lt_of_ge (hle_x i (right_mem_chainVertices hxi))
      (hmax_x.lt_of_mem_properChain hx_in_prop)
  have hnext_x : nextRankMax hT r rk x i = x := by
    refine nextRankMax_eq_of_spec
      (mem_properChainVertices.mpr ⟨hxi_ne, hT.isAncestor_refl r x, hxi⟩)
      (isRankMaximal_self hT r rk x) ?_
    intro p hp hp_max
    obtain ⟨_, hxp, hpi⟩ := mem_properChainVertices.mp hp
    by_contra hnot_px
    have hpx_ne : x ≠ p := fun h ↦ hnot_px (h ▸ hT.isAncestor_refl r p)
    have hx_prop_p : x ∈ properChainVertices hT r x p :=
      mem_properChainVertices.mpr ⟨hpx_ne, hT.isAncestor_refl r x, hxp⟩
    exact not_lt_of_ge (hle_x p (mem_chainVertices.mpr ⟨hxp, hpi⟩))
      (hp_max.lt_of_mem_properChain hx_prop_p)
  exact ⟨hx_star, mem_winMinus.mpr ⟨hi_win_x, hi_not_x⟩, hnext_x⟩

/-- **Lemma 1, part 2** (`eqn:cost_substract`, `main.tex:288`): if `i ∈ win⁻_v` and
`x = next_v(i)`, then `cost(v, i) - cost(x, i) = cost(v, x) - cost(x, x)`. -/
theorem dpCost_sub_eq_dpCost_sub_self [DecidableEq V] (hT : T.IsTree) {r v i : V}
    [AddCommMonoid W] [Preorder W] [IsOrderedAddMonoid W]
    {w : V → W} (hw0 : ∀ j, 0 ≤ w j) (w₀ : W) (hw : ∀ u, w u ≤ w₀)
    [AddCommGroup S] [LinearOrder S] [IsOrderedAddMonoid S] [LinearOrder R]
    (s : V → S) (rk : V → R) (hi : i ∈ winMinus hT r w w₀ rk v) :
    let x := nextRankMax hT r rk v i
    dpCost hT r w w₀ hw s rk v i - dpCost hT r w w₀ hw s rk x i =
      dpCost hT r w w₀ hw s rk v x - dpCost hT r w w₀ hw s rk x x := by
  intro x
  by_cases hxv : x = v
  · rw [hxv]
    abel
  · obtain ⟨hx_star, hi_minus_x, hnext_x⟩ :=
      mem_winMinus_and_nextRankMax_eq_self hT hw0 w₀ rk hi
    have hvi : hT.IsAncestor r v i := (mem_window.mp (mem_winMinus.mp hi).1).1
    have hne : i ≠ v := ne_of_mem_winMinus hi
    obtain ⟨_, hvx, hxi⟩ := mem_properChainVertices.mp (nextRankMax_mem_properChain rk hvi hne)
    rw [dpCost_of_mem_winMinus hw s rk hi,
      dpCost_of_mem_winMinus hw s rk hi_minus_x, hnext_x,
      dpCost_of_mem_winStar hw s rk hx_star,
      dpCost_of_mem_winStar hw s rk (self_mem_winStar (hw x))]
    have h1 := chainsum_sub_eq_treeParent_sub hT w w₀ hw s rk hvx hxi hxv
    have h2 := chainsum_sub_eq_treeParent_sub hT w w₀ hw s rk hvx (hT.isAncestor_refl r x) hxv
    calc (chainsum hT r w w₀ hw s rk v i + s x) - (chainsum hT r w w₀ hw s rk x i + s x)
        = chainsum hT r w w₀ hw s rk v i - chainsum hT r w w₀ hw s rk x i := by abel
      _ = chainsum hT r w w₀ hw s rk v (hT.treeParent r x) - dpVal hT r w w₀ hw s rk x := h1
      _ = chainsum hT r w w₀ hw s rk v x - chainsum hT r w w₀ hw s rk x x := h2.symm
      _ = (chainsum hT r w w₀ hw s rk v x + s x) - (chainsum hT r w w₀ hw s rk x x + s x) := by
          abel

/-- Bucket predicate for the first-layer heap `H_x^{(v)}` (`main.tex:375`):
`i ∈ H_x^{(v)}` iff `i = x` or (`i ∈ win⁻_v` and `next_v(i) = x`). -/
def InBucket (hT : T.IsTree) (r : V) [AddCommMonoid W] [Preorder W] [LT R]
    (w : V → W) (w₀ : W) (rk : V → R) (v x i : V) : Prop :=
  (x ∈ winStar hT r w w₀ rk v) ∧
    (i = x ∨ (i ∈ winMinus hT r w w₀ rk v ∧ nextRankMax hT r rk v i = x))

/-- Semantic characterization of `InBucket`. -/
theorem inBucket_iff {hT : T.IsTree} {r : V} [AddCommMonoid W] [Preorder W] [LT R]
    {w : V → W} {w₀ : W} {rk : V → R} {v x i : V} :
    InBucket hT r w w₀ rk v x i ↔
      x ∈ winStar hT r w w₀ rk v ∧
        (i = x ∨ (i ∈ winMinus hT r w w₀ rk v ∧ nextRankMax hT r rk v i = x)) := by rfl

/-- Every `i ∈ H_x^{(v)}` satisfies `cost(v, i) - cost(x, i) = cost(v, x) - cost(x, x)`. -/
theorem dpCost_sub_eq_of_inBucket [DecidableEq V] (hT : T.IsTree) {r v x i : V}
    [AddCommMonoid W] [Preorder W] [IsOrderedAddMonoid W]
    {w : V → W} (hw0 : ∀ j, 0 ≤ w j) (w₀ : W) (hw : ∀ u, w u ≤ w₀)
    [AddCommGroup S] [LinearOrder S] [IsOrderedAddMonoid S] [LinearOrder R]
    (s : V → S) (rk : V → R) (hi : InBucket hT r w w₀ rk v x i) :
    dpCost hT r w w₀ hw s rk v i - dpCost hT r w w₀ hw s rk x i =
      dpCost hT r w w₀ hw s rk v x - dpCost hT r w w₀ hw s rk x x := by
  rcases hi.2 with rfl | ⟨hi_minus, rfl⟩
  · rfl
  · exact dpCost_sub_eq_dpCost_sub_self hT hw0 w₀ hw s rk hi_minus

/-- Every vertex `i ∈ win_v` belongs to a unique bucket `H_x^{(v)}` (`main.tex:381`). -/
theorem existsUnique_bucket_of_mem_window (hT : T.IsTree) {r v i : V}
    [AddCommMonoid W] [Preorder W] [IsOrderedAddMonoid W] [LinearOrder R]
    {w : V → W} (hw0 : ∀ j, 0 ≤ w j) (w₀ : W) (rk : V → R)
    (hi : i ∈ window hT r w w₀ v) :
    ∃! x, InBucket hT r w w₀ rk v x i := by
  by_cases hmax : IsRankMaximal hT r rk v i
  · refine ⟨i, ⟨mem_winStar.mpr ⟨hi, hmax⟩, Or.inl rfl⟩, ?_⟩
    rintro x ⟨_, rfl | ⟨hi_minus, _⟩⟩
    · rfl
    · exact ((mem_winMinus.mp hi_minus).2 hmax).elim
  · have hi_minus : i ∈ winMinus hT r w w₀ rk v := mem_winMinus.mpr ⟨hi, hmax⟩
    have hx_star := (mem_winMinus_and_nextRankMax_eq_self hT hw0 w₀ rk hi_minus).1
    refine ⟨nextRankMax hT r rk v i, ⟨hx_star, Or.inr ⟨hi_minus, rfl⟩⟩, ?_⟩
    rintro x ⟨hx_st, rfl | ⟨_, hnx⟩⟩
    · exact (hmax (mem_winStar.mp hx_st).2).elim
    · exact hnx.symm

/-- **Lemma 2 (`lem:findmin`, `main.tex:396-399`)**: if `m x` minimizes `cost(x, ·)` over bucket
`H_x^{(v)}` for every `x ∈ win*_v`, and `a` minimizes `cost(v, ·)` over `{m x | x ∈ win*_v}`,
then `a ∈ win_v`, `cost(v, a) ≤ cost(v, i)` for every `i ∈ win_v`, and `cost(v, a) = F[v]`. -/
theorem dpVal_eq_min_bucket_mins [DecidableEq V] (hT : T.IsTree) {r v : V}
    [AddCommMonoid W] [Preorder W] [IsOrderedAddMonoid W]
    {w : V → W} (hw0 : ∀ j, 0 ≤ w j) (w₀ : W) (hw : ∀ u, w u ≤ w₀)
    [AddCommGroup S] [LinearOrder S] [IsOrderedAddMonoid S] [LinearOrder R]
    (s : V → S) (rk : V → R)
    (m : V → V)
    (hm_in : ∀ x ∈ winStar hT r w w₀ rk v, InBucket hT r w w₀ rk v x (m x))
    (hm_min : ∀ x ∈ winStar hT r w w₀ rk v, ∀ i, InBucket hT r w w₀ rk v x i →
      dpCost hT r w w₀ hw s rk x (m x) ≤ dpCost hT r w w₀ hw s rk x i)
    (a : V) (ha_mem : ∃ x ∈ winStar hT r w w₀ rk v, a = m x)
    (ha_min : ∀ x ∈ winStar hT r w w₀ rk v,
      dpCost hT r w w₀ hw s rk v a ≤ dpCost hT r w w₀ hw s rk v (m x)) :
    a ∈ window hT r w w₀ v ∧
      (∀ i ∈ window hT r w w₀ v, dpCost hT r w w₀ hw s rk v a ≤ dpCost hT r w w₀ hw s rk v i) ∧
      dpCost hT r w w₀ hw s rk v a = dpVal hT r w w₀ hw s rk v := by
  have ha_win : a ∈ window hT r w w₀ v := by
    obtain ⟨x, hx, rfl⟩ := ha_mem
    rcases (hm_in x hx).2 with hm_eq | ⟨hm_minus, _⟩
    · rw [hm_eq]
      exact (mem_winStar.mp hx).1
    · exact (mem_winMinus.mp hm_minus).1
  have hle_all : ∀ i ∈ window hT r w w₀ v,
      dpCost hT r w w₀ hw s rk v a ≤ dpCost hT r w w₀ hw s rk v i := by
    intro i hi
    obtain ⟨x, hbucket, _⟩ := existsUnique_bucket_of_mem_window hT hw0 w₀ rk hi
    have hx : x ∈ winStar hT r w w₀ rk v := hbucket.1
    have hdiff_i := dpCost_sub_eq_of_inBucket hT hw0 w₀ hw s rk hbucket
    have hdiff_m := dpCost_sub_eq_of_inBucket hT hw0 w₀ hw s rk (hm_in x hx)
    have hcm : dpCost hT r w w₀ hw s rk x (m x) ≤ dpCost hT r w w₀ hw s rk x i :=
      hm_min x hx i hbucket
    have hmv : dpCost hT r w w₀ hw s rk v (m x) ≤ dpCost hT r w w₀ hw s rk v i := by
      have heq_m : dpCost hT r w w₀ hw s rk v (m x) =
          dpCost hT r w w₀ hw s rk x (m x) +
            (dpCost hT r w w₀ hw s rk v x - dpCost hT r w w₀ hw s rk x x) := by
        rw [← hdiff_m]
        abel
      have heq_i : dpCost hT r w w₀ hw s rk v i =
          dpCost hT r w w₀ hw s rk x i +
            (dpCost hT r w w₀ hw s rk v x - dpCost hT r w w₀ hw s rk x x) := by
        rw [← hdiff_i]
        abel
      rw [heq_m, heq_i]
      gcongr
    exact le_trans (ha_min x hx) hmv
  refine ⟨ha_win, hle_all, ?_⟩
  rw [dpVal_eq_inf_dpCost]
  exact le_antisymm (Finset.le_inf' _ _ hle_all) (Finset.inf'_le _ ha_win)

end CostSubstractAndFindMin

/-! ### Lemma 6 (`lem:s_v geq s_x`): Literal Counterexample, Sharp Repair, and Key-Shift Identity -/

section LemmaLostMaximal

variable {V W S R : Type*} [Fintype V] {T : SimpleGraph V}

/-- **Counterexample to the literal statement of Lemma 6 (`lem:s_v geq s_x`, `main.tex:773-776`)**:
On the 2-vertex tree `⊤ : SimpleGraph (Fin 2)` rooted at `0` with child `1`, weights
`w 0 = w 1 = 3`, threshold `w₀ = 5` (satisfying all standing hypotheses `0 ≤ w i ≤ w₀`), and
costs `s 0 = 1`, `s 1 = 10`, we have `1 ∈ win*_1` and `1 ∉ win*_0` (because `1` exits `win_0`
since `w 0 + w 1 = 6 > 5`), yet `¬(s 0 ≥ s 1)`. Adding the intended hypothesis `x ∈ win_v`
(matching `main.tex:769`, after `Over-weight`) repairs the lemma cleanly. -/
theorem not_literal_lemma_s_v_geq_s_x :
    ∃ (T : SimpleGraph (Fin 2)) (hT : T.IsTree) (r v c x : Fin 2)
      (w : Fin 2 → ℤ) (w₀ : ℤ) (s : Fin 2 → ℤ),
      (∀ u, 0 ≤ w u) ∧ (∀ u, w u ≤ w₀) ∧
      hT.IsChild r v c ∧
      x ∈ winStar hT r w w₀ s c ∧
      x ∉ winStar hT r w w₀ s v ∧
      ¬(s x ≤ s v) := by
  let T : SimpleGraph (Fin 2) := ⊤
  have hconn : T.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    by_cases h : u = v
    · exact h ▸ Reachable.refl u
    · exact Adj.reachable (by simp [T, h])
  have hacyc : T.IsAcyclic := by
    intro v p hp
    have hlen : 3 ≤ p.length := hp.three_le_length
    have hnodup : p.support.tail.Nodup := hp.support_nodup
    have hcard : p.support.tail.length ≤ 2 := by
      simpa using hnodup.length_le_card
    have hsupp : p.support.tail.length = p.length := by
      simp [Walk.length_support]
    omega
  have hT : T.IsTree := ⟨hconn, hacyc⟩
  let w : Fin 2 → ℤ := fun _ ↦ 3
  let w₀ : ℤ := 5
  let s : Fin 2 → ℤ := fun u ↦ if u = 0 then 1 else 10
  have hadj : T.Adj 0 1 := by simp [T]
  have hchild : hT.IsChild 0 0 1 := ⟨hadj, hT.isAncestor_root 0 1⟩
  have h1_star_c : (1 : Fin 2) ∈ winStar hT 0 w w₀ s 1 :=
    self_mem_winStar (by decide)
  have h1_not_star_v : (1 : Fin 2) ∉ winStar hT 0 w w₀ s 0 := by
    intro hmem
    have hwin := (mem_winStar.mp hmem).1
    have hwt : chainWeight hT 0 w 0 1 ≤ w₀ := (mem_window.mp hwin).2
    have hchain_eq : chainVertices hT 0 0 1 = {0, 1} := by
      ext p
      fin_cases p
      · simp [left_mem_chainVertices (hT.isAncestor_root 0 1)]
      · simp [right_mem_chainVertices (hT.isAncestor_root 0 1)]
    rw [chainWeight_eq_sum, hchain_eq] at hwt
    have hsum : (∑ j ∈ ({0, 1} : Finset (Fin 2)), w j) = 6 := by decide
    omega
  refine ⟨T, hT, 0, 0, 1, 1, w, w₀, s, ?_, ?_, hchild, h1_star_c, h1_not_star_v, by decide⟩
  · intro u; fin_cases u <;> decide
  · intro u; fin_cases u <;> decide

/-- **Sharp Repaired Lemma 6(i)** (`lem:s_v geq s_x`, `main.tex:774-775`):
for `c ∈ Child(v)`, if `x ∈ win*_c ∩ win_v` and `x ∉ win*_v`, then `rk x ≤ rk v`. -/
theorem rk_le_of_mem_winStar_inter_window_sdiff (hT : T.IsTree) {r v c x : V}
    [AddCommMonoid W] [Preorder W] [LinearOrder R]
    (w : V → W) (w₀ : W) (rk : V → R)
    (hc : hT.IsChild r v c)
    (hx_c : x ∈ winStar hT r w w₀ rk c)
    (hx_v : x ∈ window hT r w w₀ v)
    (hx_not : x ∉ winStar hT r w w₀ rk v) :
    rk x ≤ rk v := by
  classical
  have hx_max_c : IsRankMaximal hT r rk c x := (mem_winStar.mp hx_c).2
  have hx_not_max_v : ¬IsRankMaximal hT r rk v x := fun h ↦ hx_not (mem_winStar.mpr ⟨hx_v, h⟩)
  have hvx : hT.IsAncestor r v x := (mem_window.mp hx_v).1
  have hnot_all : ¬∀ p ∈ properChainVertices hT r v x, rk p < rk x :=
    fun hall ↦ hx_not_max_v (isRankMaximal_iff.mpr ⟨hvx, hall⟩)
  push Not at hnot_all
  obtain ⟨q, hq_prop, hxq⟩ := hnot_all
  obtain ⟨hq_ne, hvq, hqx⟩ := mem_properChainVertices.mp hq_prop
  by_cases hqv : q = v
  · exact hqv ▸ hxq
  · exfalso
    have hq_in_c : hT.IsAncestor r c q := by
      have hsub : q ∈ chainVertices hT r v x := properChainVertices_subset_chainVertices hq_prop
      rw [chainVertices_eq_proper_union hc.isAncestor hx_max_c.isAncestor,
        properChainVertices_eq_chainVertices_treeParent hT hc.isAncestor hc.ne.symm,
        hT.isAncestor_treeParent_of_isChild hc, chainVertices_self] at hsub
      rcases Finset.mem_union.mp hsub with h1 | h2
      · exact (hqv (Finset.mem_singleton.mp h1)).elim
      · exact (mem_chainVertices.mp h2).1
    have hq_prop_c : q ∈ properChainVertices hT r c x :=
      mem_properChainVertices.mpr ⟨hq_ne, hq_in_c, hqx⟩
    exact not_lt_of_ge hxq (hx_max_c.lt_of_mem_properChain hq_prop_c)

/-- **Sharp Repaired Lemma 6(ii)** (`lem:s_v geq s_x`, `main.tex:775`):
for `c ∈ Child(v)`, if `x ∈ win*_c ∩ win_v \ win*_v`, then:
1. `next_v(x) = v`, and
2. for every `i ∈ T_c \ {c}` with `next_c(i) = x`, we have `next_v(i) = v`. -/
theorem nextRankMax_eq_parent_of_lost_maximal (hT : T.IsTree) {r v c x : V}
    [AddCommMonoid W] [Preorder W] [LinearOrder R]
    (w : V → W) (w₀ : W) (rk : V → R)
    (hc : hT.IsChild r v c)
    (hx_c : x ∈ winStar hT r w w₀ rk c)
    (hx_v : x ∈ window hT r w w₀ v)
    (hx_not : x ∉ winStar hT r w w₀ rk v) :
    nextRankMax hT r rk v x = v ∧
      ∀ i, hT.IsAncestor r c i → i ≠ c → nextRankMax hT r rk c i = x →
        nextRankMax hT r rk v i = v := by
  classical
  have hle_vx : rk x ≤ rk v :=
    rk_le_of_mem_winStar_inter_window_sdiff hT w w₀ rk hc hx_c hx_v hx_not
  have hx_max_c : IsRankMaximal hT r rk c x := (mem_winStar.mp hx_c).2
  have hno_max_in_c : ∀ {u}, hT.IsAncestor r c u →
      (∀ p ∈ properChainVertices hT r c u, rk p ≤ rk v) →
      nextRankMax hT r rk v u = v := by
    intro u hcu hbound
    have hvu : hT.IsAncestor r v u := hT.isAncestor_trans hc.isAncestor hcu
    have hvu_ne : v ≠ u := fun h ↦
      hc.ne (hT.isAncestor_antisymm hc.isAncestor (h ▸ hcu))
    refine nextRankMax_eq_of_spec
      (mem_properChainVertices.mpr ⟨hvu_ne, hT.isAncestor_refl r v, hvu⟩)
      (isRankMaximal_self hT r rk v) ?_
    intro p hp hp_max
    obtain ⟨hpu_ne, hvp, hpu⟩ := mem_properChainVertices.mp hp
    by_cases hpv : p = v
    · exact hpv ▸ hT.isAncestor_refl r v
    · exfalso
      have hpc : hT.IsAncestor r c p := by
        have hsub : p ∈ chainVertices hT r v u := properChainVertices_subset_chainVertices hp
        rw [chainVertices_eq_proper_union hc.isAncestor hcu,
          properChainVertices_eq_chainVertices_treeParent hT hc.isAncestor hc.ne.symm,
          hT.isAncestor_treeParent_of_isChild hc, chainVertices_self] at hsub
        rcases Finset.mem_union.mp hsub with h1 | h2
        · exact (hpv (Finset.mem_singleton.mp h1)).elim
        · exact (mem_chainVertices.mp h2).1
      have hvp_prop : v ∈ properChainVertices hT r v p :=
        mem_properChainVertices.mpr ⟨Ne.symm hpv, hT.isAncestor_refl r v, hvp⟩
      exact not_lt_of_ge (hbound p (mem_properChainVertices.mpr ⟨hpu_ne, hpc, hpu⟩))
        (hp_max.lt_of_mem_properChain hvp_prop)
  refine ⟨?_, ?_⟩
  · refine hno_max_in_c hx_max_c.isAncestor fun p hp ↦ ?_
    exact le_trans (le_of_lt (hx_max_c.lt_of_mem_properChain hp)) hle_vx
  · intro i hci hic hnext
    refine hno_max_in_c hci fun p hp ↦ ?_
    have hle := rk_le_rk_nextRankMax_of_mem_properChain rk hci hic hp
    rw [hnext] at hle
    exact le_trans hle hle_vx

/-- **Transitivity Remark** (`main.tex:808-810`): if `x ∈ (win*_c ∩ win_v) \ win*_v` and `x ≠ c`,
then `next_c(x)` also belongs to `(win*_c ∩ win_v) \ win*_v` (so `Update-s-maximal(v)` visits
`next_c(x)` before `x` and melds `S_{next_c(x)}` into `S_v`). -/
theorem nextRankMax_lost_maximal_of_lost_maximal (hT : T.IsTree) {r v c x : V}
    [AddCommMonoid W] [Preorder W] [IsOrderedAddMonoid W] [LinearOrder R]
    {w : V → W} (hw0 : ∀ j, 0 ≤ w j) (w₀ : W) (rk : V → R)
    (hc : hT.IsChild r v c)
    (hx_c : x ∈ winStar hT r w w₀ rk c)
    (hx_v : x ∈ window hT r w w₀ v)
    (hx_not : x ∉ winStar hT r w w₀ rk v)
    (hxc : x ≠ c) :
    let y := nextRankMax hT r rk c x
    y ∈ winStar hT r w w₀ rk c ∧
      y ∈ window hT r w w₀ v ∧
      y ∉ winStar hT r w w₀ rk v := by
  intro y
  have hx_max_c := (mem_winStar.mp hx_c).2
  have hcx : hT.IsAncestor r c x := hx_max_c.isAncestor
  have hy_prop := nextRankMax_mem_properChain rk hcx hxc
  obtain ⟨_, hcy, hyx⟩ := mem_properChainVertices.mp hy_prop
  have hy_max_c := nextRankMax_isRankMaximal rk hcx hxc
  have hy_win_v : y ∈ window hT r w w₀ v :=
    mem_window_of_isAncestor_mem_window hT hw0 w₀
      (hT.isAncestor_trans hc.isAncestor hcy) hyx hx_v
  have hy_win_c : y ∈ window hT r w w₀ c :=
    mem_window_of_mem_window_ancestor hT hw0 w₀ hc.isAncestor hcy hy_win_v
  have hle_vx : rk x ≤ rk v :=
    rk_le_of_mem_winStar_inter_window_sdiff hT w w₀ rk hc hx_c hx_v hx_not
  have hlt_yx : rk y < rk x := hx_max_c.lt_of_mem_properChain hy_prop
  have hy_not_v : y ∉ winStar hT r w w₀ rk v := by
    intro hy_star_v
    have hv_prop_y : v ∈ properChainVertices hT r v y := by
      refine mem_properChainVertices.mpr ⟨?_, hT.isAncestor_refl r v,
        hT.isAncestor_trans hc.isAncestor hcy⟩
      rintro rfl
      exact hc.ne (hT.isAncestor_antisymm hc.isAncestor hcy)
    have hlt_vy : rk v < rk y := (mem_winStar.mp hy_star_v).2.lt_of_mem_properChain hv_prop_y
    exact not_lt_of_ge (le_trans (le_of_lt hlt_yx) hle_vx) hlt_vy
  exact ⟨mem_winStar.mpr ⟨hy_win_c, hy_max_c⟩, hy_win_v, hy_not_v⟩

/-- **Key-shift identity for `Update-s-maximal(v)`** (`main.tex:796-801`):
for `c ∈ Child(v)`, `x ∈ (win*_c ∩ win_v) \ win*_v`, and any `z, i ∈ H_x^{(c)} ∩ win_v`,
shifting `cost(x, i)` by `g = (cost(c, z) + (sum(v, v) - F[c])) - cost(x, z) + s_v - s_x`
yields `cost(v, i)` exactly. -/
theorem dpCost_updateMaximal_shift [DecidableEq V] (hT : T.IsTree) {r v c x z i : V}
    [AddCommMonoid W] [Preorder W] [IsOrderedAddMonoid W]
    {w : V → W} (hw0 : ∀ j, 0 ≤ w j) (w₀ : W) (hw : ∀ u, w u ≤ w₀)
    [AddCommGroup S] [LinearOrder S] [IsOrderedAddMonoid S] [LinearOrder R]
    (s : V → S) (rk : V → R)
    (hc : hT.IsChild r v c)
    (hx_c : x ∈ winStar hT r w w₀ rk c)
    (hx_v : x ∈ window hT r w w₀ v)
    (hx_not : x ∉ winStar hT r w w₀ rk v)
    (hz_b : InBucket hT r w w₀ rk c x z) (hz_v : z ∈ window hT r w w₀ v)
    (hi_b : InBucket hT r w w₀ rk c x i) (hi_v : i ∈ window hT r w w₀ v) :
    dpCost hT r w w₀ hw s rk x i +
      ((dpCost hT r w w₀ hw s rk c z +
          (chainsum hT r w w₀ hw s rk v v - dpVal hT r w w₀ hw s rk c)) -
        dpCost hT r w w₀ hw s rk x z + s v - s x) =
      dpCost hT r w w₀ hw s rk v i := by
  have hcost_u : ∀ u, InBucket hT r w w₀ rk c x u → u ∈ window hT r w w₀ v →
      dpCost hT r w w₀ hw s rk c u = chainsum hT r w w₀ hw s rk c u + s x ∧
      dpCost hT r w w₀ hw s rk x u = chainsum hT r w w₀ hw s rk x u + s x ∧
      dpCost hT r w w₀ hw s rk v u = chainsum hT r w w₀ hw s rk v u + s v := by
    intro u hu_b hu_v
    obtain ⟨hnext_x, hnext_all⟩ :=
      nextRankMax_eq_parent_of_lost_maximal hT w w₀ rk hc hx_c hx_v hx_not
    rcases hu_b.2 with hu_eq | ⟨hu_minus, hnext_u⟩
    · rw [hu_eq]
      refine ⟨dpCost_of_mem_winStar hw s rk hx_c,
        dpCost_of_mem_winStar hw s rk (self_mem_winStar (hw x)), ?_⟩
      have hx_minus_v : x ∈ winMinus hT r w w₀ rk v :=
        mem_winMinus.mpr ⟨hx_v, fun h ↦ hx_not (mem_winStar.mpr ⟨hx_v, h⟩)⟩
      rw [dpCost_of_mem_winMinus hw s rk hx_minus_v, hnext_x]
    · obtain ⟨_, hu_minus_x, hnext_ux⟩ :=
        mem_winMinus_and_nextRankMax_eq_self hT hw0 w₀ rk hu_minus
      have hcu : hT.IsAncestor r c u := (mem_window.mp (mem_winMinus.mp hu_minus).1).1
      have huc : u ≠ c := ne_of_mem_winMinus hu_minus
      have hu_not_star_v : u ∉ winStar hT r w w₀ rk v :=
        notMem_winStar_of_notMem_winStar_descendant hT hw0 w₀ rk hc.isAncestor hcu
          (fun h ↦ (mem_winMinus.mp hu_minus).2 (mem_winStar.mp h).2)
      have hu_minus_v : u ∈ winMinus hT r w w₀ rk v :=
        mem_winMinus.mpr ⟨hu_v, fun h ↦ hu_not_star_v (mem_winStar.mpr ⟨hu_v, h⟩)⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [dpCost_of_mem_winMinus hw s rk hu_minus, hnext_u]
      · rw [dpCost_of_mem_winMinus hw s rk (hnext_u ▸ hu_minus_x),
          show nextRankMax hT r rk x u = x from hnext_u ▸ hnext_ux]
      · rw [dpCost_of_mem_winMinus hw s rk hu_minus_v, hnext_all u hcu huc hnext_u]
  obtain ⟨hcz, hxz, _⟩ := hcost_u z hz_b hz_v
  obtain ⟨_, hxi_eq, hvi_eq⟩ := hcost_u i hi_b hi_v
  have hcz_shift : chainsum hT r w w₀ hw s rk v z =
      chainsum hT r w w₀ hw s rk c z +
        (chainsum hT r w w₀ hw s rk v v - dpVal hT r w w₀ hw s rk c) :=
    chainsum_child_shift hT w w₀ hw s rk hc
      (by
        rcases hz_b.2 with hz_eq | ⟨hz_m, _⟩
        · rw [hz_eq]
          exact (mem_window.mp (mem_winStar.mp hx_c).1).1
        · exact (mem_window.mp (mem_winMinus.mp hz_m).1).1)
  have hsum_diff : chainsum hT r w w₀ hw s rk v i - chainsum hT r w w₀ hw s rk x i =
      chainsum hT r w w₀ hw s rk v z - chainsum hT r w w₀ hw s rk x z := by
    have hvx : hT.IsAncestor r v x := (mem_window.mp hx_v).1
    have hxv : x ≠ v := fun h ↦
      hc.ne (hT.isAncestor_antisymm hc.isAncestor (h ▸ (mem_winStar.mp hx_c).2.isAncestor))
    have hxi : hT.IsAncestor r x i := by
      rcases hi_b.2 with hi_eq | ⟨hi_m, hnext_i⟩
      · rw [hi_eq]
        exact hT.isAncestor_refl r x
      · rw [← hnext_i]
        exact (mem_properChainVertices.mp (nextRankMax_mem_properChain rk
          (mem_window.mp (mem_winMinus.mp hi_m).1).1 (ne_of_mem_winMinus hi_m))).2.2
    have hxz_anc : hT.IsAncestor r x z := by
      rcases hz_b.2 with hz_eq | ⟨hz_m, hnext_z⟩
      · rw [hz_eq]
        exact hT.isAncestor_refl r x
      · rw [← hnext_z]
        exact (mem_properChainVertices.mp (nextRankMax_mem_properChain rk
          (mem_window.mp (mem_winMinus.mp hz_m).1).1 (ne_of_mem_winMinus hz_m))).2.2
    rw [chainsum_sub_eq_treeParent_sub hT w w₀ hw s rk hvx hxi hxv,
      chainsum_sub_eq_treeParent_sub hT w w₀ hw s rk hvx hxz_anc hxv]
  rw [hcz, hxz, hxi_eq, hvi_eq]
  have hrearr :
      (chainsum hT r w w₀ hw s rk x i + s x) +
        (((chainsum hT r w w₀ hw s rk c z + s x) +
            (chainsum hT r w w₀ hw s rk v v - dpVal hT r w w₀ hw s rk c)) -
          (chainsum hT r w w₀ hw s rk x z + s x) + s v - s x) =
        chainsum hT r w w₀ hw s rk x i +
          ((chainsum hT r w w₀ hw s rk c z +
              (chainsum hT r w w₀ hw s rk v v - dpVal hT r w w₀ hw s rk c)) -
            chainsum hT r w w₀ hw s rk x z) + s v := by abel
  rw [hrearr, ← hcz_shift, ← hsum_diff]
  abel

end LemmaLostMaximal

end Papers.arxiv_2503_11526

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven van den Broek, Marc van Kreveld,
   Wouter Meulemans, Arjen Simons, "Minimizing Vertical Length in Linked Bar Charts",
   arXiv:2511.16812, https://arxiv.org/abs/2511.16812. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16812.NiceTreeWidth
public import Papers.arxiv_2511_16812.TreewidthFPTIL

import Mathlib.Tactic.Linarith

/-!
# Semantic Dynamic-Programming Equations on Nice Tree Decompositions

Formalizes the semantic DP value `P*(u, S)` and its exact recurrences for Section 5 of
`arXiv:2511.16812` (`lem:processLeafJoinIntro`, `lem:processForget`, `thm:generalCaseFPT`):

- `LinkedBarChart.barStatePosR`, `LinkedBarChart.barStatePosL`, `LinkedBarChart.depPairCost`:
  dependent-link endpoint positions and vertical length `λ(e, p, q)` extracted from bar states.
- `pastVerts`, `LinkedBarChart.pastDepEdges`, `LinkedBarChart.SubtreeCoversAdj`:
  past vertices `⋃_{v ∈ T_u} X_v \ X_u`, past dependent links, and separation invariant.
- `LinkedBarChart.pastCostWithState`, `LinkedBarChart.treeOpt`: exact DP value `P*(u, S)` for
  every subtree `T` and bag state `S : G.BagState T.bag`.
- `treeOpt_leaf`, `treeOpt_introduce`, `treeOpt_join`, `treeOpt_forget`, `treeOpt_root`: exact
  recurrence identities proving `P*(r) = G.minVerticalLength`.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2511_16812

/-! ### 1. Past Vertices and Subtree Edge-Covering Separation -/

/-- Past vertices of a nice tree node `T`: vertices occurring in `T` but not in `T.bag`. -/
def pastVerts {V : Type*} [DecidableEq V] (T : NiceTree V) : Finset V :=
  T.subtreeVerts \ T.bag

lemma pastVerts_leaf {V : Type*} [DecidableEq V] :
    pastVerts (.leaf : NiceTree V) = ∅ := by
  unfold pastVerts; simp [NiceTree.subtreeVerts, NiceTree.bag]

lemma pastVerts_introduce {V : Type*} [DecidableEq V] {v : V} {child : NiceTree V}
    (hv : v ∉ child.subtreeVerts) :
    pastVerts (.introduce v child) = pastVerts child := by
  unfold pastVerts
  ext x
  simp only [NiceTree.subtreeVerts, NiceTree.bag, Finset.mem_sdiff, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hsub, hnot⟩
    · exact absurd (Or.inl rfl) hnot
    · exact ⟨hsub, fun h => hnot (Or.inr h)⟩
  · rintro ⟨hsub, hnot⟩
    refine ⟨Or.inr hsub, ?_⟩
    rintro (rfl | hbag)
    · exact hv hsub
    · exact hnot hbag

lemma pastVerts_forget {V : Type*} [DecidableEq V] {v : V} {child : NiceTree V}
    (hv : v ∈ child.bag) :
    pastVerts (.forget v child) = insert v (pastVerts child) := by
  unfold pastVerts
  ext x
  simp only [NiceTree.subtreeVerts, NiceTree.bag, Finset.mem_sdiff, Finset.mem_insert,
    Finset.mem_erase]
  constructor
  · rintro ⟨hsub, hnot⟩
    by_cases hxv : x = v
    · exact Or.inl hxv
    · exact Or.inr ⟨hsub, fun hb => hnot ⟨hxv, hb⟩⟩
  · rintro (rfl | ⟨hsub, hnot⟩)
    · exact ⟨child.bag_subset_subtreeVerts hv, fun h => h.1 rfl⟩
    · exact ⟨hsub, fun h => hnot h.2⟩

lemma not_mem_pastVerts_of_mem_bag {V : Type*} [DecidableEq V] {T : NiceTree V} {v : V}
    (hv : v ∈ T.bag) : v ∉ pastVerts T := by
  unfold pastVerts
  simp [hv]

lemma pastVerts_join {V : Type*} [DecidableEq V] {left right : NiceTree V}
    (hbag : left.bag = right.bag) :
    pastVerts (.join left right) = pastVerts left ∪ pastVerts right := by
  unfold pastVerts
  ext x
  simp only [NiceTree.subtreeVerts, NiceTree.bag, Finset.mem_sdiff, Finset.mem_union]
  rw [← hbag]
  tauto

lemma disjoint_pastVerts_join {V : Type*} [DecidableEq V] {left right : NiceTree V}
    (hdisj : Disjoint (left.subtreeVerts \ left.bag) right.subtreeVerts) :
    Disjoint (pastVerts left) (pastVerts right) := by
  unfold pastVerts
  exact hdisj.mono_right Finset.sdiff_subset

namespace LinkedBarChart

variable {n : ℕ} (G : LinkedBarChart n)

/-! ### 2. Dependent Edge Cost Extracted from Bar States -/

/-- Rightward dependent-block position `k` of link `(u, w)` (`u < w`) recorded in `S_u`. -/
noncomputable def barStatePosR [DecidableRel G.graph.Adj] (u w : Fin n) (huw : u < w)
    (hdep : G.dependentGraph.Adj u w) (S_u : G.BarStateAt u) : ℕ :=
  let q := G.rightIdx u w huw (G.dependentGraph_le hdep)
  have hmem : q ∈ G.semDepRightIdxs u := by
    rw [G.mem_semDepRightIdxs u q]
    simpa [q, G.getElem_rightIdx] using hdep
  (S_u.2 ⟨(G.semDepRightIdxs u).idxOf q, List.idxOf_lt_length_iff.2 hmem⟩).val

/-- Leftward dependent-block position `k'` of link `(u, w)` (`u < w`) recorded in `S_w`. -/
noncomputable def barStatePosL [DecidableRel G.graph.Adj] (u w : Fin n) (huw : u < w)
    (hdep : G.dependentGraph.Adj u w) (S_w : G.BarStateAt w) : ℕ :=
  let p := G.leftIdx u w huw (G.dependentGraph_le hdep)
  have hmem : p ∈ G.semDepLeftIdxs w := by
    rw [G.mem_semDepLeftIdxs w p]
    simpa [p, G.getElem_leftIdx] using hdep
  (S_w.1 ⟨(G.semDepLeftIdxs w).idxOf p, List.idxOf_lt_length_iff.2 hmem⟩).val

/-- `barStatePosR` on an extracted bar state recovers `(s.posR (rightIdx u w)).val`. -/
lemma barStatePosR_extract [DecidableRel G.graph.Adj] (u w : Fin n) (huw : u < w)
    (hdep : G.dependentGraph.Adj u w)
    (s : BarStacking (G.leftNeighbors u).length (G.rightNeighbors u).length) :
    G.barStatePosR u w huw hdep
        (extractBarState (G.semDepLeftIdxs u) (G.semDepRightIdxs u) s) =
      (s.posR (G.rightIdx u w huw (G.dependentGraph_le hdep))).val := by
  unfold barStatePosR
  dsimp only
  rw [extractBarState_snd, List.getElem_idxOf]

/-- `barStatePosL` on an extracted bar state recovers `(s.posL (leftIdx u w)).val`. -/
lemma barStatePosL_extract [DecidableRel G.graph.Adj] (u w : Fin n) (huw : u < w)
    (hdep : G.dependentGraph.Adj u w)
    (s : BarStacking (G.leftNeighbors w).length (G.rightNeighbors w).length) :
    G.barStatePosL u w huw hdep
        (extractBarState (G.semDepLeftIdxs w) (G.semDepRightIdxs w) s) =
      (s.posL (G.leftIdx u w huw (G.dependentGraph_le hdep))).val := by
  unfold barStatePosL
  dsimp only
  rw [extractBarState_fst, List.getElem_idxOf]

/-- Vertical link length `λ((u, w), S_u, S_w)` of a dependent link `(u, w)` (`u < w`) determined
purely by the two endpoint bar states `S_u` and `S_w`. -/
noncomputable def depPairCost [DecidableRel G.graph.Adj] (u w : Fin n) (huw : u < w)
    (hdep : G.dependentGraph.Adj u w) (S_u : G.BarStateAt u) (S_w : G.BarStateAt w) : ℝ :=
  G.depEdgeLambda u w huw (G.dependentGraph_le hdep)
    (G.barStatePosR u w huw hdep S_u) (G.barStatePosL u w huw hdep S_w)

/-- Explicit formula for `depPairCost` from the index positions of the link in `semDepRightIdxs u`
and `semDepLeftIdxs w`. -/
lemma depPairCost_eq_of_idx [DecidableRel G.graph.Adj] (u w : Fin n) (huw : u < w)
    (hdep : G.dependentGraph.Adj u w) (S_u : G.BarStateAt u) (S_w : G.BarStateAt w)
    (idxU : Fin (G.semDepRightIdxs u).length) (idxW : Fin (G.semDepLeftIdxs w).length)
    (hU : idxU.val = (G.semDepRightIdxs u).idxOf (G.rightIdx u w huw (G.dependentGraph_le hdep)))
    (hW : idxW.val = (G.semDepLeftIdxs w).idxOf (G.leftIdx u w huw (G.dependentGraph_le hdep))) :
    G.depPairCost u w huw hdep S_u S_w =
      G.depEdgeLambda u w huw (G.dependentGraph_le hdep) (S_u.2 idxU).val (S_w.1 idxW).val := by
  unfold depPairCost barStatePosR barStatePosL
  dsimp only
  congr 1
  · exact congrArg (fun x => (S_u.2 x).val) (Fin.ext hU.symm)
  · exact congrArg (fun x => (S_w.1 x).val) (Fin.ext hW.symm)

/-- Total dependent-link cost between a forgotten vertex `v` and all vertices `w ∈ bag`. -/
noncomputable def dlBetweenBag [DecidableRel G.graph.Adj] (v : Fin n) (bag : Finset (Fin n))
    (S : G.BagState bag) (S_v : G.BarStateAt v) : ℝ :=
  let _ : DecidableRel G.dependentGraph.Adj := Classical.decRel _
  ∑ w : bag,
    if hlt : v < w.val then
      if hdep : G.dependentGraph.Adj v w.val then G.depPairCost v w.val hlt hdep S_v (S w)
      else 0
    else if hgt : w.val < v then
      if hdep : G.dependentGraph.Adj w.val v then G.depPairCost w.val v hgt hdep (S w) S_v
      else 0
    else 0

/-- Unfolding formula for `dlBetweenBag`. -/
lemma dlBetweenBag_eq [DecidableRel G.graph.Adj] (v : Fin n) (bag : Finset (Fin n))
    (S : G.BagState bag) (S_v : G.BarStateAt v) :
    G.dlBetweenBag v bag S S_v =
      let _ : DecidableRel G.dependentGraph.Adj := Classical.decRel _
      ∑ w : bag,
        if hlt : v < w.val then
          if hdep : G.dependentGraph.Adj v w.val then G.depPairCost v w.val hlt hdep S_v (S w)
          else 0
        else if hgt : w.val < v then
          if hdep : G.dependentGraph.Adj w.val v then G.depPairCost w.val v hgt hdep (S w) S_v
          else 0
        else 0 := by rfl

/-! ### 3. Top-Down Separation Invariant `SubtreeCoversAdj` -/

/-- A subtree `T` of a nice tree decomposition of `G.dependentGraph` satisfies `SubtreeCoversAdj`
iff `T.LocalValid` holds and every dependent link incident to a vertex in `pastVerts T` is covered
by some bag in `T`. -/
def SubtreeCoversAdj [DecidableRel G.graph.Adj] (T : NiceTree (Fin n)) : Prop :=
  T.LocalValid ∧
  ∀ u w : Fin n, G.dependentGraph.Adj u w → u ∈ pastVerts T → T.CoversFinset {u, w}

lemma subtreeCoversAdj_localValid [DecidableRel G.graph.Adj] {T : NiceTree (Fin n)}
    (hT : G.SubtreeCoversAdj T) : T.LocalValid := hT.1

lemma subtreeCoversAdj_root [DecidableRel G.graph.Adj]
    (N : G.dependentGraph.NiceTreeDecomposition) :
    G.SubtreeCoversAdj N.tree :=
  ⟨N.localValid, fun _ _ hadj _ => N.exists_adj_mem_bag hadj⟩

lemma subtreeCoversAdj_mem_subtreeVerts [DecidableRel G.graph.Adj] {T : NiceTree (Fin n)}
    (hT : G.SubtreeCoversAdj T) {u w : Fin n} (hadj : G.dependentGraph.Adj u w)
    (hu : u ∈ pastVerts T) : w ∈ T.subtreeVerts :=
  NiceTree.coversFinset_subset_subtreeVerts (hT.2 u w hadj hu) (by simp)

lemma subtreeCoversAdj_introduce [DecidableRel G.graph.Adj] {v : Fin n}
    {child : NiceTree (Fin n)} (hT : G.SubtreeCoversAdj (.introduce v child)) :
    G.SubtreeCoversAdj child := by
  obtain ⟨⟨hv_not, hval⟩, hcov⟩ := hT
  refine ⟨hval, fun u w hadj hu => ?_⟩
  have hu' : u ∈ pastVerts (.introduce v child) := by
    rw [pastVerts_introduce hv_not]; exact hu
  rcases hcov u w hadj hu' with hsub | hch
  · exfalso
    have hu_in : u ∈ insert v child.bag := hsub (by simp)
    rcases Finset.mem_insert.1 hu_in with rfl | hbag
    · exact hv_not (Finset.mem_sdiff.1 hu).1
    · exact (Finset.mem_sdiff.1 hu).2 hbag
  · exact hch

lemma subtreeCoversAdj_forget [DecidableRel G.graph.Adj] {v : Fin n}
    {child : NiceTree (Fin n)} (hT : G.SubtreeCoversAdj (.forget v child)) :
    G.SubtreeCoversAdj child := by
  obtain ⟨⟨hv_bag, hval⟩, hcov⟩ := hT
  refine ⟨hval, fun u w hadj hu => ?_⟩
  have hu' : u ∈ pastVerts (.forget v child) := by
    rw [pastVerts_forget hv_bag]; exact Finset.mem_insert_of_mem hu
  rcases hcov u w hadj hu' with hsub | hch
  · exfalso
    have hu_in : u ∈ child.bag.erase v := hsub (by simp)
    exact (Finset.mem_sdiff.1 hu).2 (Finset.mem_of_mem_erase hu_in)
  · exact hch

lemma subtreeCoversAdj_forget_neighbor [DecidableRel G.graph.Adj] {v : Fin n}
    {child : NiceTree (Fin n)} (hT : G.SubtreeCoversAdj (.forget v child))
    {w : Fin n} (hadj : G.dependentGraph.Adj v w) :
    w ∈ child.subtreeVerts := by
  obtain ⟨⟨hv_bag, _⟩, hcov⟩ := hT
  have hv_past : v ∈ pastVerts (.forget v child) := by
    rw [pastVerts_forget hv_bag]; exact Finset.mem_insert_self v _
  rcases hcov v w hadj hv_past with hsub | hch
  · exfalso
    have := hsub (by simp : v ∈ ({v, w} : Finset (Fin n)))
    exact (Finset.mem_erase.1 this).1 rfl
  · exact NiceTree.coversFinset_subset_subtreeVerts hch (by simp)

lemma subtreeCoversAdj_join_left [DecidableRel G.graph.Adj] {left right : NiceTree (Fin n)}
    (hT : G.SubtreeCoversAdj (.join left right)) :
    G.SubtreeCoversAdj left := by
  obtain ⟨⟨hbag, hdisj, hvalL, _⟩, hcov⟩ := hT
  refine ⟨hvalL, fun u w hadj hu => ?_⟩
  have hu' : u ∈ pastVerts (.join left right) := by
    rw [pastVerts_join hbag]; exact Finset.mem_union_left _ hu
  rcases hcov u w hadj hu' with hsub | hL | hR
  · exfalso; exact (Finset.mem_sdiff.1 hu).2 (hsub (by simp))
  · exact hL
  · exfalso
    have huR : u ∈ right.subtreeVerts := NiceTree.coversFinset_subset_subtreeVerts hR (by simp)
    exact Finset.disjoint_left.1 hdisj hu huR

lemma subtreeCoversAdj_join_right [DecidableRel G.graph.Adj] {left right : NiceTree (Fin n)}
    (hT : G.SubtreeCoversAdj (.join left right)) :
    G.SubtreeCoversAdj right := by
  obtain ⟨⟨hbag, hdisj, _, hvalR⟩, hcov⟩ := hT
  have hdisjR := NiceTree.disjoint_join_right hbag hdisj
  refine ⟨hvalR, fun u w hadj hu => ?_⟩
  have hu' : u ∈ pastVerts (.join left right) := by
    rw [pastVerts_join hbag]; exact Finset.mem_union_right _ hu
  rcases hcov u w hadj hu' with hsub | hL | hR
  · exfalso; rw [hbag] at hsub; exact (Finset.mem_sdiff.1 hu).2 (hsub (by simp))
  · exfalso
    have huL : u ∈ left.subtreeVerts := NiceTree.coversFinset_subset_subtreeVerts hL (by simp)
    exact Finset.disjoint_left.1 hdisjR hu huL
  · exact hR

/-! ### 4. Semantic DP Value `P*(u, S)` and Exact Node Recurrences -/

/-- Dependent directed edges `(i, j)` (`i < j`) with at least one endpoint in `pastVerts T`. -/
noncomputable def pastDepEdges [DecidableRel G.graph.Adj] (T : NiceTree (Fin n)) :
    Finset (Fin n × Fin n) :=
  G.depDirectedEdges.filter fun p => p.1 ∈ pastVerts T ∨ p.2 ∈ pastVerts T

/-- Combines a bag state `S` on `T.bag` with a chart stacking `σ` outside `T.bag`. -/
noncomputable def nodeBarState [DecidableRel G.graph.Adj] (T : NiceTree (Fin n))
    (S : G.BagState T.bag) (σ : G.ChartStacking) (v : Fin n) : G.BarStateAt v :=
  if hv : v ∈ T.bag then S ⟨v, hv⟩
  else extractBarState (G.semDepLeftIdxs v) (G.semDepRightIdxs v) (σ v)

/-- Cost of a directed pair `p = (i, j)` under `nodeBarState T S σ` (or `0` if not a DL). -/
noncomputable def edgeStateCost [DecidableRel G.graph.Adj] (T : NiceTree (Fin n))
    (S : G.BagState T.bag) (σ : G.ChartStacking) (p : Fin n × Fin n) : ℝ :=
  let _ : DecidableRel G.dependentGraph.Adj := Classical.decRel _
  if h : p.1 < p.2 ∧ G.dependentGraph.Adj p.1 p.2 then
    G.depPairCost p.1 p.2 h.1 h.2 (G.nodeBarState T S σ p.1) (G.nodeBarState T S σ p.2)
  else 0

/-- Total cost of all independent blocks in `pastVerts T` and all dependent links in
`pastDepEdges T`, evaluated using `S` on `T.bag` and `σ` on `pastVerts T`. -/
noncomputable def pastCostWithState [DecidableRel G.graph.Adj] (T : NiceTree (Fin n))
    (S : G.BagState T.bag) (σ : G.ChartStacking) : ℝ :=
  (∑ v ∈ pastVerts T, G.barIndepCost v (σ v)) +
  (∑ p ∈ G.pastDepEdges T, G.edgeStateCost T S σ p)

/-- Semantic DP value `P*(T, S)`: minimum of `pastCostWithState T S σ` over all `σ`. -/
noncomputable def treeOpt [DecidableRel G.graph.Adj] (T : NiceTree (Fin n))
    (S : G.BagState T.bag) : ℝ :=
  Finset.inf' Finset.univ Finset.univ_nonempty (G.pastCostWithState T S)

/-- Restrict a bag state from `insert v child.bag` to `child.bag`. -/
noncomputable def restrictBagState [DecidableRel G.graph.Adj] {v : Fin n}
    {bag : Finset (Fin n)} (S : G.BagState (insert v bag)) : G.BagState bag :=
  fun u => S ⟨u.val, Finset.mem_insert_of_mem u.2⟩

/-- Pointwise evaluation of `restrictBagState`. -/
lemma restrictBagState_apply [DecidableRel G.graph.Adj] {v : Fin n}
    {bag : Finset (Fin n)} (S : G.BagState (insert v bag)) (u : bag) :
    G.restrictBagState S u = S ⟨u.val, Finset.mem_insert_of_mem u.2⟩ := by rfl

/-- Extend a bag state on `child.bag.erase v` to `child.bag` with `S_v` at `v`. -/
noncomputable def extendBagState [DecidableRel G.graph.Adj] {v : Fin n}
    {bag : Finset (Fin n)} (S : G.BagState (bag.erase v)) (S_v : G.BarStateAt v) :
    G.BagState bag :=
  fun u => if h : u.val = v then h ▸ S_v else S ⟨u.val, Finset.mem_erase.2 ⟨h, u.2⟩⟩

/-- Pointwise evaluation of `extendBagState`. -/
lemma extendBagState_apply [DecidableRel G.graph.Adj] {v : Fin n}
    {bag : Finset (Fin n)} (S : G.BagState (bag.erase v)) (S_v : G.BarStateAt v) (u : bag) :
    G.extendBagState S S_v u =
      if h : u.val = v then h ▸ S_v else S ⟨u.val, Finset.mem_erase.2 ⟨h, u.2⟩⟩ := by rfl

/-- Cast a bag state across a bag equality `h : b₁ = b₂`. -/
noncomputable def castBagState [DecidableRel G.graph.Adj] {b₁ b₂ : Finset (Fin n)}
    (h : b₁ = b₂) (S : G.BagState b₁) : G.BagState b₂ :=
  fun u => S ⟨u.val, h ▸ u.2⟩

/-- Pointwise evaluation of `castBagState`. -/
lemma castBagState_apply [DecidableRel G.graph.Adj] {b₁ b₂ : Finset (Fin n)}
    (h : b₁ = b₂) (S : G.BagState b₁) (u : b₂) :
    G.castBagState h S u = S ⟨u.val, h ▸ u.2⟩ := by rfl

/-- **Leaf recurrence**: `P*(leaf, S) = 0`. -/
theorem treeOpt_leaf [DecidableRel G.graph.Adj] (S : G.BagState (.leaf : NiceTree (Fin n)).bag) :
    G.treeOpt .leaf S = 0 := by
  unfold treeOpt pastCostWithState pastDepEdges
  have hp : pastVerts (.leaf : NiceTree (Fin n)) = ∅ := pastVerts_leaf
  have hzero : ∀ σ : G.ChartStacking,
      (∑ v ∈ pastVerts (.leaf : NiceTree (Fin n)), G.barIndepCost v (σ v)) +
      (∑ p ∈ G.depDirectedEdges.filter (fun p =>
        p.1 ∈ pastVerts (.leaf : NiceTree (Fin n)) ∨
        p.2 ∈ pastVerts (.leaf : NiceTree (Fin n))),
        G.edgeStateCost .leaf S σ p) = 0 := fun _ => by simp [hp]
  simp_rw [hzero]
  simp

/-- **Introduce recurrence**: `P*(introduce v child, S) = P*(child, restrictBagState S)`. -/
theorem treeOpt_introduce [DecidableRel G.graph.Adj] {v : Fin n} {child : NiceTree (Fin n)}
    (hT : G.SubtreeCoversAdj (.introduce v child))
    (S : G.BagState (NiceTree.introduce v child).bag) :
    G.treeOpt (.introduce v child) S = G.treeOpt child (G.restrictBagState S) := by
  have hv_not : v ∉ child.subtreeVerts := hT.1.1
  have hpv : pastVerts (.introduce v child) = pastVerts child := pastVerts_introduce hv_not
  have hpe : G.pastDepEdges (.introduce v child) = G.pastDepEdges child := by
    unfold pastDepEdges; rw [hpv]
  have hcost : ∀ σ : G.ChartStacking,
      G.pastCostWithState (.introduce v child) S σ =
        G.pastCostWithState child (G.restrictBagState S) σ := by
    intro σ
    unfold pastCostWithState
    rw [hpv, hpe]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hmem_dep, hp_past⟩ := Finset.mem_filter.1 hp
    obtain ⟨hlt, hdep⟩ := G.mem_depDirectedEdges.1 hmem_dep
    have hch := G.subtreeCoversAdj_introduce hT
    have hp1_sub : p.1 ∈ child.subtreeVerts := by
      rcases hp_past with h1 | h2
      · exact (Finset.mem_sdiff.1 h1).1
      · exact G.subtreeCoversAdj_mem_subtreeVerts hch hdep.symm h2
    have hp2_sub : p.2 ∈ child.subtreeVerts := by
      rcases hp_past with h1 | h2
      · exact G.subtreeCoversAdj_mem_subtreeVerts hch hdep h1
      · exact (Finset.mem_sdiff.1 h2).1
    have hp1_ne : p.1 ≠ v := fun h => hv_not (h ▸ hp1_sub)
    have hp2_ne : p.2 ≠ v := fun h => hv_not (h ▸ hp2_sub)
    have hnode : ∀ u : Fin n, u ≠ v →
        G.nodeBarState (.introduce v child) S σ u =
          G.nodeBarState child (G.restrictBagState S) σ u := by
      intro u huv
      unfold nodeBarState restrictBagState
      by_cases hu : u ∈ child.bag
      · have hmem : u ∈ (NiceTree.introduce v child).bag := Finset.mem_insert_of_mem hu
        rw [dite_eq_left hmem, dite_eq_left hu]
        rfl
      · have hnot : u ∉ (NiceTree.introduce v child).bag := by
          simp [NiceTree.bag, huv, hu]
        rw [dite_eq_right hnot, dite_eq_right hu]
    unfold edgeStateCost
    dsimp only
    rw [dite_eq_left ⟨hlt, hdep⟩, dite_eq_left ⟨hlt, hdep⟩,
      hnode p.1 hp1_ne, hnode p.2 hp2_ne]
  unfold treeOpt
  simp_rw [hcost]

private lemma pastCostWithState_congr_past [DecidableRel G.graph.Adj] {T : NiceTree (Fin n)}
    (hT : G.SubtreeCoversAdj T) (S : G.BagState T.bag) {σ₁ σ₂ : G.ChartStacking}
    (heq : ∀ v ∈ pastVerts T, σ₁ v = σ₂ v) :
    G.pastCostWithState T S σ₁ = G.pastCostWithState T S σ₂ := by
  unfold pastCostWithState
  congr 1
  · exact Finset.sum_congr rfl fun v hv => by rw [heq v hv]
  · refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hmem_dep, hp_past⟩ := Finset.mem_filter.1 hp
    obtain ⟨hlt, hdep⟩ := G.mem_depDirectedEdges.1 hmem_dep
    have hnode : ∀ u : Fin n, u ∈ T.subtreeVerts →
        G.nodeBarState T S σ₁ u = G.nodeBarState T S σ₂ u := by
      intro u hu
      unfold nodeBarState
      by_cases hb : u ∈ T.bag
      · rw [dite_eq_left hb, dite_eq_left hb]
      · rw [dite_eq_right hb, dite_eq_right hb, heq u (Finset.mem_sdiff.2 ⟨hu, hb⟩)]
    have hp1 : p.1 ∈ T.subtreeVerts := by
      rcases hp_past with h1 | h2
      · exact (Finset.mem_sdiff.1 h1).1
      · exact G.subtreeCoversAdj_mem_subtreeVerts hT hdep.symm h2
    have hp2 : p.2 ∈ T.subtreeVerts := by
      rcases hp_past with h1 | h2
      · exact G.subtreeCoversAdj_mem_subtreeVerts hT hdep h1
      · exact (Finset.mem_sdiff.1 h2).1
    unfold edgeStateCost
    dsimp only
    rw [dite_eq_left ⟨hlt, hdep⟩, dite_eq_left ⟨hlt, hdep⟩, hnode p.1 hp1, hnode p.2 hp2]

/-- **Join recurrence**: `P*(join left right, S) = P*(left, S) + P*(right, castBagState S)`. -/
theorem treeOpt_join [DecidableRel G.graph.Adj] {left right : NiceTree (Fin n)}
    (hT : G.SubtreeCoversAdj (.join left right))
    (S : G.BagState (NiceTree.join left right).bag) :
    G.treeOpt (.join left right) S =
      G.treeOpt left S +
        G.treeOpt right (G.castBagState (G.subtreeCoversAdj_localValid hT).1 S) := by
  have hbag : left.bag = right.bag := hT.1.1
  have hdisj_LR := hT.1.2.1
  have hdisj_RL := NiceTree.disjoint_join_right hbag hdisj_LR
  have hL := G.subtreeCoversAdj_join_left hT
  have hR := G.subtreeCoversAdj_join_right hT
  have hdisj_past : Disjoint (pastVerts left) (pastVerts right) :=
    disjoint_pastVerts_join hdisj_LR
  have hpe_union : G.pastDepEdges (.join left right) =
      G.pastDepEdges left ∪ G.pastDepEdges right := by
    unfold pastDepEdges
    ext p
    simp only [Finset.mem_filter, Finset.mem_union, pastVerts_join hbag]
    tauto
  have hpe_disj : Disjoint (G.pastDepEdges left) (G.pastDepEdges right) := by
    rw [Finset.disjoint_left]
    intro p hpL hpR
    obtain ⟨hmem_dep, hL_or⟩ := Finset.mem_filter.1 hpL
    obtain ⟨_, hR_or⟩ := Finset.mem_filter.1 hpR
    obtain ⟨_, hdep⟩ := G.mem_depDirectedEdges.1 hmem_dep
    have hp1L : p.1 ∈ left.subtreeVerts := by
      rcases hL_or with h1 | h2
      · exact (Finset.mem_sdiff.1 h1).1
      · exact G.subtreeCoversAdj_mem_subtreeVerts hL hdep.symm h2
    have hp2L : p.2 ∈ left.subtreeVerts := by
      rcases hL_or with h1 | h2
      · exact G.subtreeCoversAdj_mem_subtreeVerts hL hdep h1
      · exact (Finset.mem_sdiff.1 h2).1
    rcases hR_or with h1 | h2
    · exact Finset.disjoint_left.1 hdisj_RL h1 hp1L
    · exact Finset.disjoint_left.1 hdisj_RL h2 hp2L
  have hsplit : ∀ σ : G.ChartStacking,
      G.pastCostWithState (.join left right) S σ =
        G.pastCostWithState left S σ +
        G.pastCostWithState right (G.castBagState hbag S) σ := by
    intro σ
    unfold pastCostWithState
    rw [pastVerts_join hbag, Finset.sum_union hdisj_past, hpe_union, Finset.sum_union hpe_disj]
    have hEqR : ∀ p ∈ G.pastDepEdges right,
        G.edgeStateCost (.join left right) S σ p =
          G.edgeStateCost right (G.castBagState hbag S) σ p := by
      intro p _
      have hnb : ∀ u, G.nodeBarState (.join left right) S σ u =
          G.nodeBarState right (G.castBagState hbag S) σ u := by
        intro u
        unfold nodeBarState castBagState
        by_cases hu : u ∈ right.bag
        · have hmem : u ∈ (NiceTree.join left right).bag := hbag ▸ hu
          rw [dite_eq_left hmem, dite_eq_left hu]
          rfl
        · have hnot : u ∉ (NiceTree.join left right).bag := fun h => hu (hbag ▸ h)
          rw [dite_eq_right hnot, dite_eq_right hu]
      unfold edgeStateCost
      dsimp only
      split_ifs with h
      · rw [hnb p.1, hnb p.2]
      · rfl
    have hEqL : ∀ p ∈ G.pastDepEdges left,
        G.edgeStateCost (.join left right) S σ p = G.edgeStateCost left S σ p := fun _ _ => rfl
    rw [Finset.sum_congr rfl hEqL, Finset.sum_congr rfl hEqR]
    ring
  unfold treeOpt
  apply le_antisymm
  · obtain ⟨σ₁, _, hσ₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (G.pastCostWithState left S)
    obtain ⟨σ₂, _, hσ₂⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (G.pastCostWithState right (G.castBagState hbag S))
    let σ : G.ChartStacking := fun u => if u ∈ pastVerts left then σ₁ u else σ₂ u
    have h1 : G.pastCostWithState left S σ = G.pastCostWithState left S σ₁ :=
      G.pastCostWithState_congr_past hL S fun u hu => by simp [σ, hu]
    have h2 : G.pastCostWithState right (G.castBagState hbag S) σ =
        G.pastCostWithState right (G.castBagState hbag S) σ₂ :=
      G.pastCostWithState_congr_past hR _ fun u hu => by
        have hnot : u ∉ pastVerts left := Finset.disjoint_right.1 hdisj_past hu
        simp [σ, hnot]
    have hle := Finset.inf'_le (G.pastCostWithState (.join left right) S) (Finset.mem_univ σ)
    rw [hsplit σ, h1, h2, ← hσ₁, ← hσ₂] at hle
    exact hle
  · refine Finset.le_inf' _ _ fun σ _ => ?_
    rw [hsplit σ]
    exact add_le_add
      (Finset.inf'_le (G.pastCostWithState left S) (Finset.mem_univ σ))
      (Finset.inf'_le (G.pastCostWithState right (G.castBagState hbag S)) (Finset.mem_univ σ))

/-- **Forget recurrence**: `P*(forget v child, S)` is the minimum over all `S_v : G.BarStateAt v`
of `P*(child, extendBagState S S_v) + IL(S_v) + DL(S_v, S)`. -/
theorem treeOpt_forget [DecidableRel G.graph.Adj] {v : Fin n} {child : NiceTree (Fin n)}
    (hT : G.SubtreeCoversAdj (.forget v child))
    (S : G.BagState (NiceTree.forget v child).bag) :
    (G.treeOpt (.forget v child) S : WithTop ℝ) =
      finsetInfTop Finset.univ fun S_v : G.BarStateAt v =>
        (G.treeOpt child (G.extendBagState S S_v) : WithTop ℝ) +
        finsetInfTop
          (Finset.univ.filter fun s =>
            extractBarState (G.semDepLeftIdxs v) (G.semDepRightIdxs v) s = S_v)
          (fun s => (G.barIndepCost v s : WithTop ℝ)) +
        (G.dlBetweenBag v (NiceTree.forget v child).bag S S_v : WithTop ℝ) := by
  have hv_bag : v ∈ child.bag := hT.1.1
  have hch := G.subtreeCoversAdj_forget hT
  have hv_not_past : v ∉ pastVerts child := not_mem_pastVerts_of_mem_bag hv_bag
  let bag := (NiceTree.forget v child).bag
  let newEdges := G.depDirectedEdges.filter fun p =>
    (p.1 = v ∧ p.2 ∈ bag) ∨ (p.2 = v ∧ p.1 ∈ bag)
  have hpe_union : G.pastDepEdges (.forget v child) = G.pastDepEdges child ∪ newEdges := by
    ext p
    simp only [pastDepEdges, newEdges, Finset.mem_union, Finset.mem_filter,
      pastVerts_forget hv_bag, Finset.mem_insert]
    constructor
    · rintro ⟨hmem, (rfl | h1) | (rfl | h2)⟩
      · obtain ⟨_, hdep⟩ := G.mem_depDirectedEdges.1 hmem
        have hw := G.subtreeCoversAdj_forget_neighbor hT hdep
        by_cases hwb : p.2 ∈ child.bag
        · right
          have hne : p.2 ≠ p.1 := (G.dependentGraph.ne_of_adj hdep).symm
          exact ⟨hmem, Or.inl ⟨rfl, Finset.mem_erase.2 ⟨hne, hwb⟩⟩⟩
        · left; exact ⟨hmem, Or.inr (Finset.mem_sdiff.2 ⟨hw, hwb⟩)⟩
      · left; exact ⟨hmem, Or.inl h1⟩
      · obtain ⟨_, hdep⟩ := G.mem_depDirectedEdges.1 hmem
        have hu := G.subtreeCoversAdj_forget_neighbor hT hdep.symm
        by_cases hub : p.1 ∈ child.bag
        · right
          have hne : p.1 ≠ p.2 := G.dependentGraph.ne_of_adj hdep
          exact ⟨hmem, Or.inr ⟨rfl, Finset.mem_erase.2 ⟨hne, hub⟩⟩⟩
        · left; exact ⟨hmem, Or.inl (Finset.mem_sdiff.2 ⟨hu, hub⟩)⟩
      · left; exact ⟨hmem, Or.inr h2⟩
    · rintro (⟨hmem, h1 | h2⟩ | ⟨hmem, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩)
      · exact ⟨hmem, Or.inl (Or.inr h1)⟩
      · exact ⟨hmem, Or.inr (Or.inr h2)⟩
      · exact ⟨hmem, Or.inl (Or.inl rfl)⟩
      · exact ⟨hmem, Or.inr (Or.inl rfl)⟩
  have hpe_disj : Disjoint (G.pastDepEdges child) newEdges := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨_, h1 | h2⟩ := Finset.mem_filter.1 hp1
    · obtain ⟨_, ⟨rfl, _⟩ | ⟨_, hbag1⟩⟩ := Finset.mem_filter.1 hp2
      · exact hv_not_past h1
      · exact (Finset.mem_sdiff.1 h1).2 (Finset.mem_of_mem_erase hbag1)
    · obtain ⟨_, ⟨_, hbag2⟩ | ⟨rfl, _⟩⟩ := Finset.mem_filter.1 hp2
      · exact (Finset.mem_sdiff.1 h2).2 (Finset.mem_of_mem_erase hbag2)
      · exact hv_not_past h2
  have hnode_eq : ∀ (σ : G.ChartStacking) (u : Fin n),
      G.nodeBarState (.forget v child) S σ u =
        G.nodeBarState child
          (G.extendBagState S
            (extractBarState (G.semDepLeftIdxs v) (G.semDepRightIdxs v) (σ v))) σ u := by
    intro σ u
    unfold nodeBarState extendBagState
    change (if hv : u ∈ child.bag.erase v then _ else _) = _
    by_cases huv : u = v
    · subst huv
      rw [dite_eq_right (Finset.notMem_erase u child.bag), dite_eq_left hv_bag, dite_eq_left rfl]
    · by_cases hub : u ∈ child.bag
      · have hmem : u ∈ child.bag.erase v := Finset.mem_erase.2 ⟨huv, hub⟩
        rw [dite_eq_left hmem, dite_eq_left hub, dite_eq_right huv]
        rfl
      · have hnot : u ∉ child.bag.erase v := fun h => hub (Finset.mem_of_mem_erase h)
        rw [dite_eq_right hnot, dite_eq_right hub]
  have hnew_sum : ∀ (σ : G.ChartStacking),
      ∑ p ∈ newEdges, G.edgeStateCost (.forget v child) S σ p =
        G.dlBetweenBag v bag S
          (extractBarState (G.semDepLeftIdxs v) (G.semDepRightIdxs v) (σ v)) := by
    intro σ
    let _ : DecidableRel G.dependentGraph.Adj := Classical.decRel _
    set S_v := extractBarState (G.semDepLeftIdxs v) (G.semDepRightIdxs v) (σ v)
    unfold dlBetweenBag
    dsimp only
    let newL := newEdges.filter fun p => p.1 = v
    let newR := newEdges.filter fun p => p.1 ≠ v
    have hsplit_new : newEdges = newL ∪ newR := by
      ext p; simp only [newL, newR, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj_new : Disjoint newL newR := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2
    let bagPos := (Finset.univ : Finset bag).filter fun w =>
      v < w.val ∧ G.dependentGraph.Adj v w.val
    let bagNeg := (Finset.univ : Finset bag).filter fun w =>
      w.val < v ∧ G.dependentGraph.Adj w.val v
    let term : bag → ℝ := fun w =>
      if hlt : v < w.val then
        if hdep : G.dependentGraph.Adj v w.val then G.depPairCost v w.val hlt hdep S_v (S w)
        else 0
      else if hgt : w.val < v then
        if hdep : G.dependentGraph.Adj w.val v then G.depPairCost w.val v hgt hdep (S w) S_v
        else 0
      else 0
    have hdisj_bag : Disjoint bagPos bagNeg := by
      rw [Finset.disjoint_left]; intro w h1 h2
      exact lt_asymm (Finset.mem_filter.1 h1).2.1 (Finset.mem_filter.1 h2).2.1
    have hsum_bag :
        ∑ w : bag, term w = (∑ w ∈ bagPos, term w) + (∑ w ∈ bagNeg, term w) := by
      rw [← Finset.sum_union hdisj_bag]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun w _ hnot => ?_
      simp only [Finset.mem_union, bagPos, bagNeg, Finset.mem_filter, Finset.mem_univ, true_and,
        not_or] at hnot
      dsimp only [term]
      by_cases hlt : v < w.val
      · rw [dite_eq_left hlt, dite_eq_right (fun hdep => hnot.1 ⟨hlt, hdep⟩)]
      · rw [dite_eq_right hlt]
        by_cases hgt : w.val < v
        · rw [dite_eq_left hgt, dite_eq_right (fun hdep => hnot.2 ⟨hgt, hdep⟩)]
        · rw [dite_eq_right hgt]
    have hnode_v : G.nodeBarState (.forget v child) S σ v = S_v := by
      unfold nodeBarState
      exact dite_eq_right (Finset.notMem_erase v child.bag)
    have hnode_bag : ∀ w : bag, G.nodeBarState (.forget v child) S σ w.val = S w := by
      intro w
      unfold nodeBarState
      exact dite_eq_left w.2
    have hsum_L : ∑ p ∈ newL, G.edgeStateCost (.forget v child) S σ p =
        ∑ w ∈ bagPos, term w := by
      refine Finset.sum_bij (fun p hp =>
        ⟨p.2, by
          have hp2 := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2
          have hp1 : p.1 = v := (Finset.mem_filter.1 hp).2
          rcases hp2 with ⟨_, h⟩ | ⟨heq, _⟩
          · exact h
          · obtain ⟨hlt, _⟩ := G.mem_depDirectedEdges.1
              (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).1
            exact absurd (hp1.trans heq.symm) (ne_of_lt hlt)⟩) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hmem_new, hp1⟩ := Finset.mem_filter.1 hp
        obtain ⟨hmem_dep, _⟩ := Finset.mem_filter.1 hmem_new
        obtain ⟨hlt, hdep⟩ := G.mem_depDirectedEdges.1 hmem_dep
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
        · dsimp only; rwa [← hp1]
        · dsimp only; rwa [← hp1]
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 : p₁.1 = v := (Finset.mem_filter.1 hp₁).2
        have h2 : p₂.1 = v := (Finset.mem_filter.1 hp₂).2
        have h3 : p₁.2 = p₂.2 := congrArg Subtype.val heq
        exact Prod.ext (h1.trans h2.symm) h3
      · intro w hw
        obtain ⟨_, hlt, hdep⟩ := Finset.mem_filter.1 hw
        refine ⟨(v, w.val), ?_, Subtype.ext rfl⟩
        refine Finset.mem_filter.2 ⟨Finset.mem_filter.2
          ⟨G.mem_depDirectedEdges.2 ⟨hlt, hdep⟩, Or.inl ⟨rfl, w.2⟩⟩, rfl⟩
      · intro p hp
        obtain ⟨hmem_new, hp1⟩ := Finset.mem_filter.1 hp
        obtain ⟨hmem_dep, _⟩ := Finset.mem_filter.1 hmem_new
        obtain ⟨hlt, hdep⟩ := G.mem_depDirectedEdges.1 hmem_dep
        have hlt' : v < p.2 := hp1 ▸ hlt
        have hdep' : G.dependentGraph.Adj v p.2 := hp1 ▸ hdep
        unfold edgeStateCost
        dsimp only
        rw [dite_eq_left ⟨hlt, hdep⟩]
        dsimp only [term]
        rw [dite_eq_left hlt', dite_eq_left hdep']
        cases p with
        | mk a b =>
          dsimp only at hp1 ⊢
          subst hp1
          rw [hnode_v, hnode_bag ⟨b, _⟩]
    have hsum_R : ∑ p ∈ newR, G.edgeStateCost (.forget v child) S σ p =
        ∑ w ∈ bagNeg, term w := by
      refine Finset.sum_bij (fun p hp =>
        ⟨p.1, by
          have hp2 := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2
          have hp1 : p.1 ≠ v := (Finset.mem_filter.1 hp).2
          rcases hp2 with ⟨heq, _⟩ | ⟨_, h⟩
          · exact absurd heq hp1
          · exact h⟩) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hmem_new, hp1⟩ := Finset.mem_filter.1 hp
        obtain ⟨hmem_dep, hor⟩ := Finset.mem_filter.1 hmem_new
        obtain ⟨hlt, hdep⟩ := G.mem_depDirectedEdges.1 hmem_dep
        have hp2 : p.2 = v := hor.elim (fun h => absurd h.1 hp1) (fun h => h.1)
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
        · dsimp only; rwa [← hp2]
        · dsimp only; rwa [← hp2]
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1ne : p₁.1 ≠ v := (Finset.mem_filter.1 hp₁).2
        have h2ne : p₂.1 ≠ v := (Finset.mem_filter.1 hp₂).2
        have h1 : p₁.2 = v := ((Finset.mem_filter.1 (Finset.mem_filter.1 hp₁).1).2).elim
          (fun h => absurd h.1 h1ne) (fun h => h.1)
        have h2 : p₂.2 = v := ((Finset.mem_filter.1 (Finset.mem_filter.1 hp₂).1).2).elim
          (fun h => absurd h.1 h2ne) (fun h => h.1)
        have h3 : p₁.1 = p₂.1 := congrArg Subtype.val heq
        exact Prod.ext h3 (h1.trans h2.symm)
      · intro w hw
        obtain ⟨_, hgt, hdep⟩ := Finset.mem_filter.1 hw
        refine ⟨(w.val, v), ?_, Subtype.ext rfl⟩
        refine Finset.mem_filter.2 ⟨Finset.mem_filter.2
          ⟨G.mem_depDirectedEdges.2 ⟨hgt, hdep⟩, Or.inr ⟨rfl, w.2⟩⟩, ne_of_lt hgt⟩
      · intro p hp
        obtain ⟨hmem_new, hp1⟩ := Finset.mem_filter.1 hp
        obtain ⟨hmem_dep, hor⟩ := Finset.mem_filter.1 hmem_new
        obtain ⟨hlt, hdep⟩ := G.mem_depDirectedEdges.1 hmem_dep
        have hp2 : p.2 = v := hor.elim (fun h => absurd h.1 hp1) (fun h => h.1)
        have hgt' : p.1 < v := hp2 ▸ hlt
        have hdep' : G.dependentGraph.Adj p.1 v := hp2 ▸ hdep
        unfold edgeStateCost
        dsimp only
        rw [dite_eq_left ⟨hlt, hdep⟩]
        dsimp only [term]
        rw [dite_eq_right (not_lt_of_gt hgt'), dite_eq_left hgt', dite_eq_left hdep']
        cases p with
        | mk a b =>
          dsimp only at hp2 ⊢
          subst hp2
          rw [hnode_v, hnode_bag ⟨a, _⟩]
    rw [hsplit_new, Finset.sum_union hdisj_new, hsum_L, hsum_R]
    exact hsum_bag.symm
  have hsplit_σ : ∀ σ : G.ChartStacking,
      let S_v := extractBarState (G.semDepLeftIdxs v) (G.semDepRightIdxs v) (σ v)
      G.pastCostWithState (.forget v child) S σ =
        G.pastCostWithState child (G.extendBagState S S_v) σ +
        G.barIndepCost v (σ v) +
        G.dlBetweenBag v bag S S_v := by
    intro σ
    dsimp only
    set S_v := extractBarState (G.semDepLeftIdxs v) (G.semDepRightIdxs v) (σ v)
    unfold pastCostWithState
    rw [pastVerts_forget hv_bag, Finset.sum_insert hv_not_past, hpe_union,
      Finset.sum_union hpe_disj, hnew_sum σ]
    have hch_edges : ∑ p ∈ G.pastDepEdges child, G.edgeStateCost (.forget v child) S σ p =
        ∑ p ∈ G.pastDepEdges child, G.edgeStateCost child (G.extendBagState S S_v) σ p := by
      refine Finset.sum_congr rfl fun p _ => ?_
      unfold edgeStateCost
      dsimp only
      split_ifs with h
      · rw [hnode_eq σ p.1, hnode_eq σ p.2]
      · rfl
    rw [hch_edges]
    ring
  apply le_antisymm
  · refine le_finsetInfTop fun S_v _ => ?_
    set Fv := Finset.univ.filter fun s =>
      extractBarState (G.semDepLeftIdxs v) (G.semDepRightIdxs v) s = S_v
    rcases Fv.eq_empty_or_nonempty with hFe | hFne
    · rw [hFe, finsetInfTop_empty, WithTop.add_top, WithTop.top_add]; exact le_top
    · rw [finsetInfTop_coe hFne]
      obtain ⟨sStar, hsStar_mem, hsStar⟩ := Finset.exists_mem_eq_inf' hFne (G.barIndepCost v)
      obtain ⟨σ₀, _, hσ₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (G.pastCostWithState child (G.extendBagState S S_v))
      let σ : G.ChartStacking := fun u => if h : u = v then h ▸ sStar else σ₀ u
      have hσ_v : σ v = sStar := by simp [σ]
      have hS_v : extractBarState (G.semDepLeftIdxs v) (G.semDepRightIdxs v) (σ v) = S_v := by
        rw [hσ_v]; exact (Finset.mem_filter.1 hsStar_mem).2
      have hch_eq : G.pastCostWithState child (G.extendBagState S S_v) σ =
          G.pastCostWithState child (G.extendBagState S S_v) σ₀ :=
        G.pastCostWithState_congr_past hch _ fun u hu => by
          have hne : u ≠ v := fun h => hv_not_past (h ▸ hu)
          simp [σ, hne]
      have hcost := hsplit_σ σ
      dsimp only at hcost
      rw [hS_v, hσ_v, hch_eq] at hcost
      have hle : G.treeOpt (.forget v child) S ≤ G.pastCostWithState (.forget v child) S σ :=
        Finset.inf'_le _ (Finset.mem_univ σ)
      rw [hcost, ← hσ₀, ← hsStar] at hle
      rw [← WithTop.coe_add, ← WithTop.coe_add]
      exact WithTop.coe_le_coe.2 hle
  · obtain ⟨σStar, _, hσStar⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (G.pastCostWithState (.forget v child) S)
    set S_v := extractBarState (G.semDepLeftIdxs v) (G.semDepRightIdxs v) (σStar v)
    have hcost := hsplit_σ σStar
    dsimp only at hcost
    have h1 : G.treeOpt child (G.extendBagState S S_v) ≤
        G.pastCostWithState child (G.extendBagState S S_v) σStar :=
      Finset.inf'_le _ (Finset.mem_univ σStar)
    have h2 : finsetInfTop
        (Finset.univ.filter fun s =>
          extractBarState (G.semDepLeftIdxs v) (G.semDepRightIdxs v) s = S_v)
        (fun s => (G.barIndepCost v s : WithTop ℝ)) ≤
          (G.barIndepCost v (σStar v) : WithTop ℝ) :=
      finsetInfTop_le (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
    calc
      finsetInfTop Finset.univ (fun S_v' : G.BarStateAt v =>
          (G.treeOpt child (G.extendBagState S S_v') : WithTop ℝ) +
          finsetInfTop
            (Finset.univ.filter fun s =>
              extractBarState (G.semDepLeftIdxs v) (G.semDepRightIdxs v) s = S_v')
            (fun s => (G.barIndepCost v s : WithTop ℝ)) +
          (G.dlBetweenBag v bag S S_v' : WithTop ℝ))
          ≤ (G.treeOpt child (G.extendBagState S S_v) : WithTop ℝ) +
            finsetInfTop
              (Finset.univ.filter fun s =>
                extractBarState (G.semDepLeftIdxs v) (G.semDepRightIdxs v) s = S_v)
              (fun s => (G.barIndepCost v s : WithTop ℝ)) +
            (G.dlBetweenBag v bag S S_v : WithTop ℝ) :=
        finsetInfTop_le (Finset.mem_univ S_v)
      _ ≤ (G.pastCostWithState child (G.extendBagState S S_v) σStar : WithTop ℝ) +
            (G.barIndepCost v (σStar v) : WithTop ℝ) +
            (G.dlBetweenBag v bag S S_v : WithTop ℝ) :=
        add_le_add (add_le_add (WithTop.coe_le_coe.2 h1) h2) le_rfl
      _ = (G.pastCostWithState (.forget v child) S σStar : WithTop ℝ) := by
        rw [← WithTop.coe_add, ← WithTop.coe_add, ← hcost]
      _ = (G.treeOpt (.forget v child) S : WithTop ℝ) := by
        unfold treeOpt; rw [← hσStar]

/-- **Root identity**: at the root of any nice tree decomposition `N` of `G.dependentGraph`,
`treeOpt N.tree S₀ = G.minVerticalLength`. -/
theorem treeOpt_root [DecidableRel G.graph.Adj] (N : G.dependentGraph.NiceTreeDecomposition)
    (S₀ : G.BagState N.tree.bag) :
    G.treeOpt N.tree S₀ = G.minVerticalLength := by
  have hpv : pastVerts N.tree = Finset.univ := by
    unfold pastVerts
    ext v
    simp only [N.bag_root, Finset.sdiff_empty, Finset.mem_univ, iff_true]
    exact N.exists_mem_bag v
  have hpe : G.pastDepEdges N.tree = G.depDirectedEdges := by
    unfold pastDepEdges
    ext p
    simp [hpv]
  have hcost : ∀ σ : G.ChartStacking,
      G.pastCostWithState N.tree S₀ σ = G.totalVerticalLength σ := by
    intro σ
    rw [G.totalVerticalLength_eq_indep_add_dep σ]
    unfold pastCostWithState
    rw [hpv, hpe]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hlt, hdep⟩ := G.mem_depDirectedEdges.1 hp
    have hadj : G.graph.Adj p.1 p.2 := G.dependentGraph_le hdep
    unfold edgeStateCost depPairCost nodeBarState
    dsimp only
    rw [dite_eq_left ⟨hlt, hdep⟩, dite_eq_right (by simp [N.bag_root]),
      dite_eq_right (by simp [N.bag_root]),
      G.barStatePosR_extract p.1 p.2 hlt hdep (σ p.1),
      G.barStatePosL_extract p.1 p.2 hlt hdep (σ p.2),
      G.edgeLengthOrZero_eq_depEdgeLambda σ hlt hadj]
  unfold treeOpt
  simp_rw [hcost]
  apply le_antisymm
  · obtain ⟨σ, hσ⟩ := G.exists_minVerticalLength
    rw [← hσ]
    exact Finset.inf'_le _ (Finset.mem_univ σ)
  · exact Finset.le_inf' _ _ fun σ _ => G.minVerticalLength_le σ

end LinkedBarChart

end Papers.arxiv_2511_16812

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

public import Papers.arxiv_2511_16812.Planarity
public import Papers.arxiv_2511_16812.RootedForest

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Non-Crossing Spanning Forest Geometry for Theorem 2

Proves the geometric and interval-contiguity properties of a leftmost-rooted spanning forest
`rf : RootedForest F` satisfying `G.nadlGraph ≤ F ≤ G.dependentGraph` (Section 4 of
`arXiv:2511.16812`):

- `LinkedBarChart.subtreeVerts_convex`: every subtree `T_B` is a contiguous interval of its tree
  component in `F`.
- `LinkedBarChart.child_subtreeVerts_lt`, `child_subtreeVerts_gt`, `disjoint_subtreeVerts_lt`,
  `parent_lt_subtreeVerts`, `subtreeVerts_lt_parent`: exact left-to-right ordering of the parent,
  leftward child subtrees, `B`, and rightward child subtrees.
- `LinkedBarChart.parent_is_highest_dep_left`, `parent_is_highest_dep_right`: the parent link of
  `B` is the highest dependent link in `L_B` (if `P < B`) or `R_B` (if `B < P`).
- `LinkedBarChart.boundary_nonFAdl_of_convex`: any nonempty `F`-convex interval `S` has at most
  two crossing non-`F` ADLs: `{min S - 1, min S}` and `{max S, max S + 1}`.
- `LinkedBarChart.lowerVerts_convex`, `upperRightVerts_convex`, `upperLeftVerts_convex`:
  contiguity of the DP block-interval vertex sets `⇓_B(p, q)` and `⇑_B(p, q)`.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2511_16812

namespace LinkedBarChart

variable {n : ℕ} (G : LinkedBarChart n)

/-- Maximum degree plus one is at most `n` whenever `1 ≤ n`. -/
lemma maxDegree_add_one_le [DecidableRel G.graph.Adj] (hn : 1 ≤ n) :
    G.maxDegree + 1 ≤ n := by
  have hdeg : ∀ v : Fin n, G.graph.degree v ≤ n - 1 := by
    intro v
    rw [← G.graph.card_neighborFinset_eq_degree v]
    have hv_not : v ∉ G.graph.neighborFinset v := by
      simp [SimpleGraph.mem_neighborFinset]
    have hcard := Finset.card_le_card (Finset.subset_univ (insert v (G.graph.neighborFinset v)))
    rw [Finset.card_insert_of_notMem hv_not, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  have hmax : G.maxDegree ≤ n - 1 := by
    rw [G.maxDegree_eq]
    exact SimpleGraph.maxDegree_le_of_forall_degree_le G.graph (n - 1) hdeg
  omega

/-- Any subgraph `F ≤ G.dependentGraph` inherits the plane one-page book embedding property. -/
lemma isPlaneOnePageEmbedding_of_le_dependentGraph [DecidableRel G.graph.Adj]
    {F : SimpleGraph (Fin n)} (hF_dep : F ≤ G.dependentGraph) :
    IsPlaneOnePageEmbedding F :=
  G.dependentGraph_isPlaneOnePageEmbedding.mono hF_dep

/-- If `x ∈ rf.subtreeVerts B`, then `rf.subtreeVerts x ⊆ rf.subtreeVerts B`. -/
lemma subtreeVerts_subset_of_mem {F : SimpleGraph (Fin n)} (rf : RootedForest F)
    {B x : Fin n} (hx : x ∈ rf.subtreeVerts B) :
    rf.subtreeVerts x ⊆ rf.subtreeVerts B := by
  generalize hk : rf.postOrder.idxOf B = k
  induction k using Nat.strong_induction_on generalizing B with
  | ind k ih =>
    rcases rf.mem_subtreeVerts_iff_eq_or_child.1 hx with rfl | ⟨c, hc, hxc⟩
    · exact Finset.Subset.rfl
    · have hpc : rf.parent c = some B := (rf.mem_children_iff B c).1 hc
      have hlt : rf.postOrder.idxOf c < k := hk ▸ rf.idx_lt_of_parent hpc
      exact (ih (rf.postOrder.idxOf c) hlt hxc rfl).trans (rf.subtreeVerts_subset_of_parent hpc)

/-- Every vertex `x ∈ rf.subtreeVerts B` is connected to `B` by a walk inside `rf.subtreeVerts B`.
-/
lemma exists_walk_in_subtreeVerts {F : SimpleGraph (Fin n)} (rf : RootedForest F)
    {B x : Fin n} (hx : x ∈ rf.subtreeVerts B) :
    ∃ p : F.Walk B x, ∀ z ∈ p.support, z ∈ rf.subtreeVerts B := by
  generalize hk : rf.postOrder.idxOf B = k
  induction k using Nat.strong_induction_on generalizing B with
  | ind k ih =>
    rcases rf.mem_subtreeVerts_iff_eq_or_child.1 hx with rfl | ⟨c, hc, hxc⟩
    · refine ⟨.nil, fun z hz => ?_⟩
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      subst hz
      exact rf.self_mem_subtreeVerts _
    · have hpc : rf.parent c = some B := (rf.mem_children_iff B c).1 hc
      have hlt : rf.postOrder.idxOf c < k := hk ▸ rf.idx_lt_of_parent hpc
      obtain ⟨p, hp⟩ := ih (rf.postOrder.idxOf c) hlt hxc rfl
      refine ⟨.cons (rf.adj_of_parent hpc) p, fun z hz => ?_⟩
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hzp
      · exact rf.self_mem_subtreeVerts _
      · exact rf.subtreeVerts_subset_of_parent hpc (hp z hzp)

/-- Every vertex `x` strictly below `B` in `rf.subtreeVerts B` has a parent (`rf.parent x ≠ none`).
-/
lemma parent_ne_none_of_mem_subtreeVerts_ne {F : SimpleGraph (Fin n)} (rf : RootedForest F)
    {B x : Fin n} (hx : x ∈ rf.subtreeVerts B) (hne : x ≠ B) :
    rf.parent x ≠ none := by
  generalize hk : rf.postOrder.idxOf B = k
  induction k using Nat.strong_induction_on generalizing B with
  | ind k ih =>
    rcases rf.mem_subtreeVerts_iff_eq_or_child.1 hx with rfl | ⟨c, hc, hxc⟩
    · exact (hne rfl).elim
    · by_cases hxc_eq : x = c
      · subst hxc_eq
        rw [(rf.mem_children_iff B x).1 hc]
        simp
      · have hpc : rf.parent c = some B := (rf.mem_children_iff B c).1 hc
        have hlt : rf.postOrder.idxOf c < k := hk ▸ rf.idx_lt_of_parent hpc
        exact ih (rf.postOrder.idxOf c) hlt hxc hxc_eq rfl

/-- Every vertex `x ∈ rf.subtreeVerts B` is reachable from `B` in `F`. -/
lemma reachable_of_mem_subtreeVerts {F : SimpleGraph (Fin n)} (rf : RootedForest F)
    {B x : Fin n} (hx : x ∈ rf.subtreeVerts B) : F.Reachable B x := by
  obtain ⟨p, _⟩ := exists_walk_in_subtreeVerts rf hx
  exact ⟨p⟩

/-- Every vertex `x` reachable from root `r` outside `rf.subtreeVerts B` is connected to `r` by a
walk whose vertices all lie outside `rf.subtreeVerts B`. -/
lemma exists_walk_outside_subtreeVerts {F : SimpleGraph (Fin n)} (rf : RootedForest F)
    {r B x : Fin n} (hr : rf.parent r = none) (hrx : F.Reachable r x)
    (hx : x ∉ rf.subtreeVerts B) :
    ∃ p : F.Walk r x, ∀ z ∈ p.support, z ∉ rf.subtreeVerts B := by
  generalize hd : rf.postOrder.length - rf.postOrder.idxOf x = d
  induction d using Nat.strong_induction_on generalizing x with
  | ind d ih =>
    cases hp : rf.parent x with
    | none =>
      have hrx_eq : r = x :=
        le_antisymm (rf.root_le_of_reachable hr hrx) (rf.root_le_of_reachable hp hrx.symm)
      subst hrx_eq
      refine ⟨.nil, fun z hz => ?_⟩
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      subst hz
      exact hx
    | some p =>
      have hp_not : p ∉ rf.subtreeVerts B := fun hpm =>
        hx (subtreeVerts_subset_of_mem rf hpm
          (rf.subtreeVerts_subset_of_parent hp (rf.self_mem_subtreeVerts x)))
      have hidx_lt : rf.postOrder.idxOf x < rf.postOrder.idxOf p := rf.idx_lt_of_parent hp
      have hp_lt : rf.postOrder.idxOf p < rf.postOrder.length :=
        List.idxOf_lt_length_iff.2 (rf.mem_postOrder p)
      have hdl : rf.postOrder.length - rf.postOrder.idxOf p < d := by omega
      have hrp : F.Reachable r p := hrx.trans (rf.adj_of_parent hp).symm.reachable
      obtain ⟨q, hq⟩ := ih (rf.postOrder.length - rf.postOrder.idxOf p) hdl hrp hp_not rfl
      refine ⟨q.concat (rf.adj_of_parent hp), fun z hz => ?_⟩
      rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hzq | rfl
      · exact hq z hzq
      · exact hx

private lemma walk_exists_straddling_edge {F : SimpleGraph (Fin n)} {a b x : Fin n}
    (ha : a < x) (hb : x < b) (p : F.Walk a b) (hx : x ∉ p.support) :
    ∃ u v : Fin n, u ∈ p.support ∧ v ∈ p.support ∧ F.Adj u v ∧ u < x ∧ x < v := by
  induction p with
  | nil => exact (lt_asymm ha hb).elim
  | @cons c d e hcd rest ih =>
    have hd_mem : d ∈ (SimpleGraph.Walk.cons hcd rest).support := by
      rw [SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem _ rest.start_mem_support
    have hd_ne : d ≠ x := fun h => hx (h ▸ hd_mem)
    rcases lt_trichotomy d x with hdx | rfl | hxd
    · have hx' : x ∉ rest.support := fun hm =>
        hx (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hm)
      obtain ⟨u, v, hu, hv, huv, hux, hxv⟩ := ih hdx hb hx'
      exact ⟨u, v, by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hu,
        by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hv, huv, hux, hxv⟩
    · exact (hd_ne rfl).elim
    · exact ⟨c, d, by simp, hd_mem, hcd, ha, hxd⟩

/-- **Lemma S1 (Subtree Convexity)**: Every rooted subtree `rf.subtreeVerts B` is a contiguous
interval within its connected component of `F`. -/
theorem subtreeVerts_convex [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    {B u x w : Fin n} (hu : u ∈ rf.subtreeVerts B) (hw : w ∈ rf.subtreeVerts B)
    (hreach : F.Reachable B x) (hux : u ≤ x) (hxw : x ≤ w) :
    x ∈ rf.subtreeVerts B := by
  by_contra hx
  have hne_u : u ≠ x := fun h => hx (h ▸ hu)
  have hne_w : x ≠ w := fun h => hx (h ▸ hw)
  have hux_lt : u < x := lt_of_le_of_ne hux hne_u
  have hxw_lt : x < w := lt_of_le_of_ne hxw hne_w
  obtain ⟨r, hr_mem, hBr⟩ := rf.exists_root_mem_subtreeVerts B
  have hr_none : rf.parent r = none := rf.mem_roots.1 hr_mem
  have hrB : F.Reachable r B := reachable_of_mem_subtreeVerts rf hBr
  have hr_not : r ∉ rf.subtreeVerts B := by
    intro hr_in
    by_cases hreq : r = B
    · subst hreq
      obtain ⟨p, hp⟩ := exists_walk_outside_subtreeVerts rf hr_none hreach hx
      exact hp r p.start_mem_support (rf.self_mem_subtreeVerts r)
    · exact parent_ne_none_of_mem_subtreeVerts_ne rf hr_in hreq hr_none
  obtain ⟨p_u, hp_u⟩ := exists_walk_in_subtreeVerts rf hu
  obtain ⟨p_w, hp_w⟩ := exists_walk_in_subtreeVerts rf hw
  let γ : F.Walk u w := p_u.reverse.append p_w
  have hγ_sub : ∀ z ∈ γ.support, z ∈ rf.subtreeVerts B := by
    intro z hz
    rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
      List.mem_reverse] at hz
    rcases hz with h | h
    · exact hp_u z h
    · exact hp_w z h
  have hx_not_γ : x ∉ γ.support := fun hm => hx (hγ_sub x hm)
  obtain ⟨a, b, ha_γ, hb_γ, hab, hax, hxb⟩ := walk_exists_straddling_edge hux_lt hxw_lt γ hx_not_γ
  have ha_sub : a ∈ rf.subtreeVerts B := hγ_sub a ha_γ
  have hb_sub : b ∈ rf.subtreeVerts B := hγ_sub b hb_γ
  have hra_le : r ≤ a :=
    rf.root_le_of_reachable hr_none (hrB.trans (reachable_of_mem_subtreeVerts rf ha_sub))
  have hra_lt : r < a := lt_of_le_of_ne hra_le (fun h => hr_not (h ▸ ha_sub))
  obtain ⟨π, hπ⟩ := exists_walk_outside_subtreeVerts rf hr_none (hrB.trans hreach) hx
  have hnc : IsPlaneOnePageEmbedding F := G.isPlaneOnePageEmbedding_of_le_dependentGraph hF_dep
  exact not_walk_across_chord hnc hab ⟨hax, hxb⟩ (Or.inl hra_lt) π.reverse
    (fun hm => hπ a (by rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hm) ha_sub)
    (fun hm => hπ b (by rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hm) hb_sub)

/-- **Lemma S2a (Left Child Subtrees)**: Every vertex in the subtree of a leftward child `c < B`
lies strictly to the left of `B`. -/
theorem child_subtreeVerts_lt [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    {B c x : Fin n} (hc : c ∈ rf.children B) (hcB : c < B) (hx : x ∈ rf.subtreeVerts c) :
    x < B := by
  by_contra hge
  push Not at hge
  have hne : B ≠ x := fun h => rf.self_not_mem_child_subtreeVerts hc (h ▸ hx)
  have hBx : B < x := lt_of_le_of_ne hge hne
  have hpc : rf.parent c = some B := (rf.mem_children_iff B c).1 hc
  have hreach : F.Reachable c B := (rf.adj_of_parent hpc).symm.reachable
  have hB_in : B ∈ rf.subtreeVerts c :=
    G.subtreeVerts_convex hF_dep rf (rf.self_mem_subtreeVerts c) hx hreach hcB.le hBx.le
  exact rf.self_not_mem_child_subtreeVerts hc hB_in

/-- **Lemma S2a (Right Child Subtrees)**: Every vertex in the subtree of a rightward child `B < c`
lies strictly to the right of `B`. -/
theorem child_subtreeVerts_gt [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    {B c x : Fin n} (hc : c ∈ rf.children B) (hBc : B < c) (hx : x ∈ rf.subtreeVerts c) :
    B < x := by
  by_contra hle
  push Not at hle
  have hne : x ≠ B := fun h => rf.self_not_mem_child_subtreeVerts hc (h ▸ hx)
  have hxB : x < B := lt_of_le_of_ne hle hne
  have hpc : rf.parent c = some B := (rf.mem_children_iff B c).1 hc
  have hreach : F.Reachable c B := (rf.adj_of_parent hpc).symm.reachable
  have hB_in : B ∈ rf.subtreeVerts c :=
    G.subtreeVerts_convex hF_dep rf hx (rf.self_mem_subtreeVerts c) hreach hxB.le hBc.le
  exact rf.self_not_mem_child_subtreeVerts hc hB_in

/-- **Lemma S2b (Left-to-Right Ordering of Child Subtrees)**: Distinct children `c₁ < c₂` of `B`
have completely separated subtrees: every `x ∈ T_{c₁}` precedes every `y ∈ T_{c₂}`. -/
theorem disjoint_subtreeVerts_lt [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    {B c₁ c₂ x y : Fin n} (hc₁ : c₁ ∈ rf.children B) (hc₂ : c₂ ∈ rf.children B)
    (hlt : c₁ < c₂) (hx : x ∈ rf.subtreeVerts c₁) (hy : y ∈ rf.subtreeVerts c₂) :
    x < y := by
  have hdisj : Disjoint (rf.subtreeVerts c₁) (rf.subtreeVerts c₂) :=
    rf.disjoint_subtreeVerts_children hc₁ hc₂ (ne_of_lt hlt)
  by_contra hge
  push Not at hge
  have hne : y ≠ x := fun h => Finset.disjoint_left.1 hdisj hx (h ▸ hy)
  have hyx : y < x := lt_of_le_of_ne hge hne
  have hp1 : rf.parent c₁ = some B := (rf.mem_children_iff B c₁).1 hc₁
  have hp2 : rf.parent c₂ = some B := (rf.mem_children_iff B c₂).1 hc₂
  have hc12 : F.Reachable c₁ c₂ :=
    (rf.adj_of_parent hp1).symm.reachable.trans (rf.adj_of_parent hp2).reachable
  by_cases hcy : c₁ ≤ y
  · have hy1 : y ∈ rf.subtreeVerts c₁ :=
      G.subtreeVerts_convex hF_dep rf (rf.self_mem_subtreeVerts c₁) hx
        (hc12.trans (reachable_of_mem_subtreeVerts rf hy)) hcy hyx.le
    exact Finset.disjoint_left.1 hdisj hy1 hy
  · push Not at hcy
    have hc1_2 : c₁ ∈ rf.subtreeVerts c₂ :=
      G.subtreeVerts_convex hF_dep rf hy (rf.self_mem_subtreeVerts c₂)
        hc12.symm hcy.le hlt.le
    exact Finset.disjoint_left.1 hdisj (rf.self_mem_subtreeVerts c₁) hc1_2

/-- **Lemma S2c (Parent Left of Subtree)**: If `P < B` is the parent of `B`, then every vertex of
`rf.subtreeVerts B` lies strictly to the right of `P`. -/
theorem parent_lt_subtreeVerts [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    {B P x : Fin n} (hp : rf.parent B = some P) (hPB : P < B) (hx : x ∈ rf.subtreeVerts B) :
    P < x := by
  by_contra hle
  push Not at hle
  have hP_not : P ∉ rf.subtreeVerts B :=
    rf.self_not_mem_child_subtreeVerts ((rf.mem_children_iff P B).2 hp)
  have hP_in : P ∈ rf.subtreeVerts B :=
    G.subtreeVerts_convex hF_dep rf hx (rf.self_mem_subtreeVerts B)
      (rf.adj_of_parent hp).symm.reachable hle hPB.le
  exact hP_not hP_in

/-- **Lemma S2c (Parent Right of Subtree)**: If `B < P` is the parent of `B`, then every vertex of
`rf.subtreeVerts B` lies strictly to the left of `P`. -/
theorem subtreeVerts_lt_parent [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    {B P x : Fin n} (hp : rf.parent B = some P) (hBP : B < P) (hx : x ∈ rf.subtreeVerts B) :
    x < P := by
  by_contra hge
  push Not at hge
  have hP_not : P ∉ rf.subtreeVerts B :=
    rf.self_not_mem_child_subtreeVerts ((rf.mem_children_iff P B).2 hp)
  have hP_in : P ∈ rf.subtreeVerts B :=
    G.subtreeVerts_convex hF_dep rf (rf.self_mem_subtreeVerts B) hx
      (rf.adj_of_parent hp).symm.reachable hBP.le hge
  exact hP_not hP_in

/-- **Claim A (Leftward Parent Is Highest DL in `L_B`)**: If `P < B` is the parent of `B` in `rf`,
then no dependent link `{x, B}` has `x < P`. -/
theorem parent_is_highest_dep_left [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_nadl : G.nadlGraph ≤ F) (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    {B P x : Fin n} (hp : rf.parent B = some P) (hPB : P < B) (hxP : x < P) :
    ¬ G.dependentGraph.Adj x B := by
  intro hdep
  have hnonadj : ¬ (x.val + 1 = B.val ∨ B.val + 1 = x.val) := by
    have h1 : x.val < P.val := hxP
    have h2 : P.val < B.val := hPB
    omega
  have hFxB : F.Adj x B := hF_nadl (G.nadlGraph_adj_iff.2 ⟨hdep, hnonadj⟩)
  rcases rf.parent_of_adj hFxB with hBpar | hxpar
  · rw [hp] at hBpar
    have hxeq : x = P := Option.some.inj hBpar.symm
    exact lt_irrefl P (hxeq ▸ hxP)
  · have hx_in : x ∈ rf.subtreeVerts B :=
      rf.subtreeVerts_subset_of_parent hxpar (rf.self_mem_subtreeVerts x)
    exact lt_asymm hxP (G.parent_lt_subtreeVerts hF_dep rf hp hPB hx_in)

/-- **Claim A (Rightward Parent Is Highest DL in `R_B`)**: If `B < P` is the parent of `B` in `rf`,
then no dependent link `{B, x}` has `P < x`. -/
theorem parent_is_highest_dep_right [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_nadl : G.nadlGraph ≤ F) (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    {B P x : Fin n} (hp : rf.parent B = some P) (hBP : B < P) (hPx : P < x) :
    ¬ G.dependentGraph.Adj B x := by
  intro hdep
  have hnonadj : ¬ (B.val + 1 = x.val ∨ x.val + 1 = B.val) := by
    have h1 : B.val < P.val := hBP
    have h2 : P.val < x.val := hPx
    omega
  have hFBx : F.Adj B x := hF_nadl (G.nadlGraph_adj_iff.2 ⟨hdep, hnonadj⟩)
  rcases rf.parent_of_adj hFBx with hxpar | hBpar
  · have hx_in : x ∈ rf.subtreeVerts B :=
      rf.subtreeVerts_subset_of_parent hxpar (rf.self_mem_subtreeVerts x)
    exact lt_asymm hPx (G.subtreeVerts_lt_parent hF_dep rf hp hBP hx_in)
  · rw [hp] at hBpar
    have hxeq : x = P := Option.some.inj hBpar.symm
    exact lt_irrefl P (hxeq ▸ hPx)

/-- Any dependent edge not in `F` (when `G.nadlGraph ≤ F`) must be an ADL. -/
lemma adl_of_dep_not_F [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_nadl : G.nadlGraph ≤ F) {u v : Fin n}
    (hdep : G.dependentGraph.Adj u v) (hnF : ¬ F.Adj u v) :
    G.adlGraph.Adj u v := by
  by_contra hnot
  have hcon : ¬ (u.val + 1 = v.val ∨ v.val + 1 = u.val) :=
    fun h => hnot (G.adlGraph_adj_iff.2 ⟨hdep, h⟩)
  exact hnF (hF_nadl (G.nadlGraph_adj_iff.2 ⟨hdep, hcon⟩))

/-- **Boundary ADL Classification**: If `S` is a nonempty `F`-convex subset of the tree component
of `B`, then every non-`F` dependent edge `{u, v}` with `u ∈ S` and `v ∉ S` is either the unique
left boundary ADL `{min S - 1, min S}` or the unique right boundary ADL `{max S, max S + 1}`. -/
theorem boundary_nonFAdl_of_convex [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_nadl : G.nadlGraph ≤ F)
    (hF_reach : ∀ a b : Fin n, G.dependentGraph.Adj a b → F.Reachable a b)
    {B : Fin n} {S : Finset (Fin n)} (hS : S.Nonempty)
    (hS_comp : ∀ u ∈ S, F.Reachable B u)
    (hS_conv : ∀ u ∈ S, ∀ w ∈ S, ∀ x : Fin n, F.Reachable B x → u ≤ x → x ≤ w → x ∈ S)
    {u v : Fin n} (hu : u ∈ S) (hv : v ∉ S)
    (hdep : G.dependentGraph.Adj u v) (hnF : ¬ F.Adj u v) :
    (u = S.min' hS ∧ v.val + 1 = u.val) ∨ (u = S.max' hS ∧ v.val = u.val + 1) := by
  have hadl := G.adl_of_dep_not_F hF_nadl hdep hnF
  have hv_comp : F.Reachable B v := (hS_comp u hu).trans (hF_reach u v hdep)
  rcases (G.adlGraph_adj_iff.1 hadl).2 with hup | hdn
  · refine Or.inr ⟨?_, hup.symm⟩
    apply le_antisymm (Finset.le_max' S u hu)
    by_contra hlt
    push Not at hlt
    have hv_le : v ≤ S.max' hS := by
      change v.val ≤ (S.max' hS).val
      have : u.val < (S.max' hS).val := hlt
      omega
    have hu_le : u ≤ v := by change u.val ≤ v.val; omega
    exact hv (hS_conv u hu (S.max' hS) (Finset.max'_mem S hS) v hv_comp hu_le hv_le)
  · refine Or.inl ⟨?_, hdn⟩
    apply le_antisymm _ (Finset.min'_le S u hu)
    by_contra hlt
    push Not at hlt
    have hmin_le : S.min' hS ≤ v := by
      change (S.min' hS).val ≤ v.val
      have : (S.min' hS).val < u.val := hlt
      omega
    have hv_le : v ≤ u := by change v.val ≤ u.val; omega
    exact hv (hS_conv (S.min' hS) (Finset.min'_mem S hS) u hu v hv_comp hmin_le hv_le)

/-! ### Lower and Upper Vertex-Interval Definitions and Convexity -/

/-- Union of subtrees of leftward children of `B` among the first `p` entries of `L_B`. -/
def leftChildVerts [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)} (rf : RootedForest F)
    (B : Fin n) (p : ℕ) : Finset (Fin n) :=
  ((Finset.univ : Finset (Fin (G.leftNeighbors B).length)).filter fun i =>
    i.val < p ∧ rf.parent (G.leftNeighbors B)[i.val] = some B).biUnion fun i =>
    rf.subtreeVerts (G.leftNeighbors B)[i.val]

/-- Union of subtrees of rightward children of `B` among the first `q` entries of `R_B`. -/
def rightChildVerts [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)} (rf : RootedForest F)
    (B : Fin n) (q : ℕ) : Finset (Fin n) :=
  ((Finset.univ : Finset (Fin (G.rightNeighbors B).length)).filter fun j =>
    j.val < q ∧ rf.parent (G.rightNeighbors B)[j.val] = some B).biUnion fun j =>
    rf.subtreeVerts (G.rightNeighbors B)[j.val]

/-- Vertex set `V(⇓_B(p, q))`: bar `B` together with subtrees of children in the first `p`
leftward and first `q` rightward slots of `B`. -/
def lowerVerts [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)} (rf : RootedForest F)
    (B : Fin n) (p q : ℕ) : Finset (Fin n) :=
  insert B (G.leftChildVerts rf B p ∪ G.rightChildVerts rf B q)

/-- Union of subtrees of rightward children of `B` at indices `≥ k` in `R_B`. -/
def upperRightVerts [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)} (rf : RootedForest F)
    (B : Fin n) (k : ℕ) : Finset (Fin n) :=
  ((Finset.univ : Finset (Fin (G.rightNeighbors B).length)).filter fun j =>
    k ≤ j.val ∧ rf.parent (G.rightNeighbors B)[j.val] = some B).biUnion fun j =>
    rf.subtreeVerts (G.rightNeighbors B)[j.val]

/-- Union of subtrees of leftward children of `B` at indices `≥ k` in `L_B`. -/
def upperLeftVerts [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)} (rf : RootedForest F)
    (B : Fin n) (k : ℕ) : Finset (Fin n) :=
  ((Finset.univ : Finset (Fin (G.leftNeighbors B).length)).filter fun i =>
    k ≤ i.val ∧ rf.parent (G.leftNeighbors B)[i.val] = some B).biUnion fun i =>
    rf.subtreeVerts (G.leftNeighbors B)[i.val]

/-- Every vertex in `lowerVerts rf B p q` lies in `rf.subtreeVerts B`. -/
lemma lowerVerts_subset_subtreeVerts [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (rf : RootedForest F) (B : Fin n) (p q : ℕ) :
    G.lowerVerts rf B p q ⊆ rf.subtreeVerts B := by
  intro x hx
  simp only [lowerVerts, leftChildVerts, rightChildVerts, Finset.mem_insert, Finset.mem_union,
    Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  rcases hx with rfl | ⟨i, ⟨_, hpi⟩, hxi⟩ | ⟨j, ⟨_, hpj⟩, hxj⟩
  · exact rf.self_mem_subtreeVerts _
  · exact rf.subtreeVerts_subset_of_parent hpi hxi
  · exact rf.subtreeVerts_subset_of_parent hpj hxj

/-- `lowerVerts rf B p q` is an `F`-convex interval of the tree component of `B`. -/
theorem lowerVerts_convex [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) (p q : ℕ) {u x w : Fin n}
    (hu : u ∈ G.lowerVerts rf B p q) (hw : w ∈ G.lowerVerts rf B p q)
    (hreach : F.Reachable B x) (hux : u ≤ x) (hxw : x ≤ w) :
    x ∈ G.lowerVerts rf B p q := by
  have hx_sub : x ∈ rf.subtreeVerts B :=
    G.subtreeVerts_convex hF_dep rf (G.lowerVerts_subset_subtreeVerts rf B p q hu)
      (G.lowerVerts_subset_subtreeVerts rf B p q hw) hreach hux hxw
  rcases rf.mem_subtreeVerts_iff_eq_or_child.1 hx_sub with rfl | ⟨c, hc, hxc⟩
  · exact Finset.mem_insert_self _ _
  · have hpc : rf.parent c = some B := (rf.mem_children_iff B c).1 hc
    have hadj : G.graph.Adj B c := G.dependentGraph_le (hF_dep (rf.adj_of_parent hpc))
    rcases lt_trichotomy c B with hcB | heq | hBc
    · have hxB : x < B := G.child_subtreeVerts_lt hF_dep rf hc hcB hxc
      have huB : u < B := lt_of_le_of_lt hux hxB
      simp only [lowerVerts, leftChildVerts, rightChildVerts, Finset.mem_insert, Finset.mem_union,
        Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rcases hu with rfl | ⟨i, ⟨hip, hpi⟩, hui⟩ | ⟨j, ⟨_, hpj⟩, huj⟩
      · exact (lt_irrefl _ huB).elim
      · have hci_mem : (G.leftNeighbors B)[i.val] ∈ rf.children B :=
          (rf.mem_children_iff B _).2 hpi
        have hle_c : (G.leftNeighbors B)[i.val] ≤ c := by
          by_contra hgt
          push Not at hgt
          have hxu := G.disjoint_subtreeVerts_lt hF_dep rf hc hci_mem hgt hxc hui
          exact not_le_of_gt hxu hux
        let i' := G.leftIdx c B hcB hadj.symm
        have hi'_le : i'.val ≤ i.val := by
          by_contra hgt
          push Not at hgt
          have hdec : (G.leftNeighbors B)[i.val] > (G.leftNeighbors B)[i'.val] :=
            (List.pairwise_iff_getElem.1 (G.pairwise_gt_leftNeighbors B)) i.val i'.val i.isLt
              i'.isLt hgt
          rw [G.getElem_leftIdx c B hcB hadj.symm] at hdec
          exact not_le_of_gt hdec hle_c
        refine Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_)
        refine Finset.mem_biUnion.2 ⟨i', Finset.mem_filter.2 ⟨Finset.mem_univ _,
          lt_of_le_of_lt hi'_le hip, ?_⟩, ?_⟩
        · simpa [i', G.getElem_leftIdx] using hpc
        · simpa [i', G.getElem_leftIdx] using hxc
      · have hBj := (G.mem_rightNeighbors.1 (List.getElem_mem j.isLt)).1
        have hBu := G.child_subtreeVerts_gt hF_dep rf ((rf.mem_children_iff B _).2 hpj) hBj huj
        exact (lt_asymm huB hBu).elim
    · exact (G.graph.ne_of_adj hadj heq.symm).elim
    · have hBx : B < x := G.child_subtreeVerts_gt hF_dep rf hc hBc hxc
      have hBw : B < w := lt_of_lt_of_le hBx hxw
      simp only [lowerVerts, leftChildVerts, rightChildVerts, Finset.mem_insert, Finset.mem_union,
        Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rcases hw with rfl | ⟨i, ⟨_, hpi⟩, hwi⟩ | ⟨j, ⟨hjq, hpj⟩, hwj⟩
      · exact (lt_irrefl _ hBw).elim
      · have hiB := (G.mem_leftNeighbors.1 (List.getElem_mem i.isLt)).1
        have hwB := G.child_subtreeVerts_lt hF_dep rf ((rf.mem_children_iff B _).2 hpi) hiB hwi
        exact (lt_asymm hBw hwB).elim
      · have hcj_mem : (G.rightNeighbors B)[j.val] ∈ rf.children B :=
          (rf.mem_children_iff B _).2 hpj
        have hc_le : c ≤ (G.rightNeighbors B)[j.val] := by
          by_contra hgt
          push Not at hgt
          have hwx := G.disjoint_subtreeVerts_lt hF_dep rf hcj_mem hc hgt hwj hxc
          exact not_le_of_gt hwx hxw
        let j' := G.rightIdx B c hBc hadj
        have hj'_le : j'.val ≤ j.val := by
          by_contra hgt
          push Not at hgt
          have hinc : (G.rightNeighbors B)[j.val] < (G.rightNeighbors B)[j'.val] :=
            (List.pairwise_iff_getElem.1 (G.pairwise_lt_rightNeighbors B)) j.val j'.val j.isLt
              j'.isLt hgt
          rw [G.getElem_rightIdx B c hBc hadj] at hinc
          exact not_le_of_gt hinc hc_le
        refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
        refine Finset.mem_biUnion.2 ⟨j', Finset.mem_filter.2 ⟨Finset.mem_univ _,
          lt_of_le_of_lt hj'_le hjq, ?_⟩, ?_⟩
        · simpa [j', G.getElem_rightIdx] using hpc
        · simpa [j', G.getElem_rightIdx] using hxc

/-- `upperRightVerts rf B k` is an `F`-convex interval of the tree component of `B`. -/
theorem upperRightVerts_convex [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) (k : ℕ) {u x w : Fin n}
    (hu : u ∈ G.upperRightVerts rf B k) (hw : w ∈ G.upperRightVerts rf B k)
    (hreach : F.Reachable B x) (hux : u ≤ x) (hxw : x ≤ w) :
    x ∈ G.upperRightVerts rf B k := by
  simp only [upperRightVerts, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and] at hu hw
  obtain ⟨j₁, ⟨hk1, hp1⟩, hu1⟩ := hu
  obtain ⟨j₂, ⟨_, hp2⟩, hw2⟩ := hw
  have hx_sub : x ∈ rf.subtreeVerts B :=
    G.subtreeVerts_convex hF_dep rf (rf.subtreeVerts_subset_of_parent hp1 hu1)
      (rf.subtreeVerts_subset_of_parent hp2 hw2) hreach hux hxw
  have hB_u : B < u := G.child_subtreeVerts_gt hF_dep rf ((rf.mem_children_iff B _).2 hp1)
    (G.mem_rightNeighbors.1 (List.getElem_mem j₁.isLt)).1 hu1
  have hB_x : B < x := lt_of_lt_of_le hB_u hux
  rcases rf.mem_subtreeVerts_iff_eq_or_child.1 hx_sub with rfl | ⟨c, hc, hxc⟩
  · exact (lt_irrefl _ hB_x).elim
  · have hpc : rf.parent c = some B := (rf.mem_children_iff B c).1 hc
    have hadj : G.graph.Adj B c := G.dependentGraph_le (hF_dep (rf.adj_of_parent hpc))
    have hBc : B < c := by
      rcases lt_trichotomy c B with hcB | heq | hBc
      · exact (lt_asymm hB_x (G.child_subtreeVerts_lt hF_dep rf hc hcB hxc)).elim
      · exact (G.graph.ne_of_adj hadj heq.symm).elim
      · exact hBc
    have hle_c : (G.rightNeighbors B)[j₁.val] ≤ c := by
      by_contra hgt
      push Not at hgt
      have hxu := G.disjoint_subtreeVerts_lt hF_dep rf hc ((rf.mem_children_iff B _).2 hp1)
        hgt hxc hu1
      exact not_le_of_gt hxu hux
    let j' := G.rightIdx B c hBc hadj
    have hj1_le : j₁.val ≤ j'.val := by
      by_contra hgt
      push Not at hgt
      have hinc : (G.rightNeighbors B)[j'.val] < (G.rightNeighbors B)[j₁.val] :=
        (List.pairwise_iff_getElem.1 (G.pairwise_lt_rightNeighbors B)) j'.val j₁.val j'.isLt
          j₁.isLt hgt
      rw [G.getElem_rightIdx B c hBc hadj] at hinc
      exact not_le_of_gt hinc hle_c
    refine Finset.mem_biUnion.2 ⟨j', Finset.mem_filter.2 ⟨Finset.mem_univ _,
      le_trans hk1 hj1_le, ?_⟩, ?_⟩
    · simpa [j', G.getElem_rightIdx] using hpc
    · simpa [j', G.getElem_rightIdx] using hxc

/-- `upperLeftVerts rf B k` is an `F`-convex interval of the tree component of `B`. -/
theorem upperLeftVerts_convex [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) (k : ℕ) {u x w : Fin n}
    (hu : u ∈ G.upperLeftVerts rf B k) (hw : w ∈ G.upperLeftVerts rf B k)
    (hreach : F.Reachable B x) (hux : u ≤ x) (hxw : x ≤ w) :
    x ∈ G.upperLeftVerts rf B k := by
  simp only [upperLeftVerts, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and] at hu hw
  obtain ⟨i₁, ⟨_, hp1⟩, hu1⟩ := hu
  obtain ⟨i₂, ⟨hk2, hp2⟩, hw2⟩ := hw
  have hx_sub : x ∈ rf.subtreeVerts B :=
    G.subtreeVerts_convex hF_dep rf (rf.subtreeVerts_subset_of_parent hp1 hu1)
      (rf.subtreeVerts_subset_of_parent hp2 hw2) hreach hux hxw
  have hw_B : w < B := G.child_subtreeVerts_lt hF_dep rf ((rf.mem_children_iff B _).2 hp2)
    (G.mem_leftNeighbors.1 (List.getElem_mem i₂.isLt)).1 hw2
  have hx_B : x < B := lt_of_le_of_lt hxw hw_B
  rcases rf.mem_subtreeVerts_iff_eq_or_child.1 hx_sub with rfl | ⟨c, hc, hxc⟩
  · exact (lt_irrefl _ hx_B).elim
  · have hpc : rf.parent c = some B := (rf.mem_children_iff B c).1 hc
    have hadj : G.graph.Adj B c := G.dependentGraph_le (hF_dep (rf.adj_of_parent hpc))
    have hcB : c < B := by
      rcases lt_trichotomy c B with hcB | heq | hBc
      · exact hcB
      · exact (G.graph.ne_of_adj hadj heq.symm).elim
      · exact (lt_asymm hx_B (G.child_subtreeVerts_gt hF_dep rf hc hBc hxc)).elim
    have hc_le : c ≤ (G.leftNeighbors B)[i₂.val] := by
      by_contra hgt
      push Not at hgt
      have hwx := G.disjoint_subtreeVerts_lt hF_dep rf ((rf.mem_children_iff B _).2 hp2) hc
        hgt hw2 hxc
      exact not_le_of_gt hwx hxw
    let i' := G.leftIdx c B hcB hadj.symm
    have hi2_le : i₂.val ≤ i'.val := by
      by_contra hgt
      push Not at hgt
      have hdec : (G.leftNeighbors B)[i'.val] > (G.leftNeighbors B)[i₂.val] :=
        (List.pairwise_iff_getElem.1 (G.pairwise_gt_leftNeighbors B)) i'.val i₂.val i'.isLt
          i₂.isLt hgt
      rw [G.getElem_leftIdx c B hcB hadj.symm] at hdec
      exact not_le_of_gt hdec hc_le
    refine Finset.mem_biUnion.2 ⟨i', Finset.mem_filter.2 ⟨Finset.mem_univ _,
      le_trans hk2 hi2_le, ?_⟩, ?_⟩
    · simpa [i', G.getElem_leftIdx] using hpc
    · simpa [i', G.getElem_leftIdx] using hxc

/-- Membership characterization for `leftChildVerts`. -/
lemma mem_leftChildVerts [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (rf : RootedForest F) (B : Fin n) (p : ℕ) {u : Fin n} :
    u ∈ G.leftChildVerts rf B p ↔
      ∃ i : Fin (G.leftNeighbors B).length,
        (i.val < p ∧ rf.parent (G.leftNeighbors B)[i.val] = some B) ∧
        u ∈ rf.subtreeVerts (G.leftNeighbors B)[i.val] := by
  unfold leftChildVerts
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Membership characterization for `rightChildVerts`. -/
lemma mem_rightChildVerts [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (rf : RootedForest F) (B : Fin n) (q : ℕ) {u : Fin n} :
    u ∈ G.rightChildVerts rf B q ↔
      ∃ j : Fin (G.rightNeighbors B).length,
        (j.val < q ∧ rf.parent (G.rightNeighbors B)[j.val] = some B) ∧
        u ∈ rf.subtreeVerts (G.rightNeighbors B)[j.val] := by
  unfold rightChildVerts
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Membership characterization for `upperRightVerts`. -/
lemma mem_upperRightVerts [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (rf : RootedForest F) (B : Fin n) (k : ℕ) {u : Fin n} :
    u ∈ G.upperRightVerts rf B k ↔
      ∃ j : Fin (G.rightNeighbors B).length,
        (k ≤ j.val ∧ rf.parent (G.rightNeighbors B)[j.val] = some B) ∧
        u ∈ rf.subtreeVerts (G.rightNeighbors B)[j.val] := by
  unfold upperRightVerts
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Membership characterization for `upperLeftVerts`. -/
lemma mem_upperLeftVerts [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (rf : RootedForest F) (B : Fin n) (k : ℕ) {u : Fin n} :
    u ∈ G.upperLeftVerts rf B k ↔
      ∃ i : Fin (G.leftNeighbors B).length,
        (k ≤ i.val ∧ rf.parent (G.leftNeighbors B)[i.val] = some B) ∧
        u ∈ rf.subtreeVerts (G.leftNeighbors B)[i.val] := by
  unfold upperLeftVerts
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]

/-- `leftChildVerts rf B 0 = ∅`. -/
lemma leftChildVerts_zero [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (rf : RootedForest F) (B : Fin n) : G.leftChildVerts rf B 0 = ∅ := by
  ext u; simp [G.mem_leftChildVerts]

/-- `rightChildVerts rf B 0 = ∅`. -/
lemma rightChildVerts_zero [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (rf : RootedForest F) (B : Fin n) : G.rightChildVerts rf B 0 = ∅ := by
  ext u; simp [G.mem_rightChildVerts]

/-- `upperRightVerts rf B (G.rightNeighbors B).length = ∅`. -/
lemma upperRightVerts_end [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (rf : RootedForest F) (B : Fin n) :
    G.upperRightVerts rf B (G.rightNeighbors B).length = ∅ := by
  ext u; simp only [G.mem_upperRightVerts, Finset.notMem_empty, iff_false]
  rintro ⟨j, ⟨hge, _⟩, _⟩; exact not_le_of_gt j.isLt hge

/-- `upperLeftVerts rf B (G.leftNeighbors B).length = ∅`. -/
lemma upperLeftVerts_end [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (rf : RootedForest F) (B : Fin n) :
    G.upperLeftVerts rf B (G.leftNeighbors B).length = ∅ := by
  ext u; simp only [G.mem_upperLeftVerts, Finset.notMem_empty, iff_false]
  rintro ⟨i, ⟨hge, _⟩, _⟩; exact not_le_of_gt i.isLt hge

end LinkedBarChart

end Papers.arxiv_2511_16812

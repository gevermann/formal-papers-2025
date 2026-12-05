module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seomgeun Shim, "Impartial Avoidance Games
   on Convex Geometries", arXiv:2512.06267 (v1), https://arxiv.org/abs/2512.06267v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06267.SignatureFormula
public import Papers.arxiv_2512_06267.ExtremePoints
public import PaperLib.Combinatorics.GraphConvexity.TreeVertex

import Mathlib.Tactic.FinCases

/-!
# Avoidance Games on the Vertex Geometry of Trees

Formalizes Section 5 (Part 1: Vertex Geometry on Trees, Examples 26 and 30, Definitions 27 and 29,
Propositions 28, 31, and 32, Corollary 33, and Theorem 34) of Seomgeun Shim, *"Impartial
Avoidance Games on Convex Geometries"* (`arXiv:2512.06267v1`, `main.tex` lines 527–848).

## Main declarations

- `example26Tree`, `isTree_example26Tree`, `example26_convex_sets`, `example26_nonconvex_sets`:
  the 10-vertex tree of Example 26 with convex and non-convex vertex subsets.
- `treeNeighborSet`, `prop28_mem_hullExt_treeVertexConvexity`,
  `prop28_counterexample_literal_component`: neighborhood recall (Definition 27), extreme-point
  characterization in trees (Proposition 28), and a counterexample on `pathGraph 3` showing that
  `W \ {w}` need not equal a full connected component of `T \ w`.
- `vertexSingletonSignature`, `example30Tree`, `example30_summary`,
  `prop31_avoidanceNim_singleton`, `prop31_counterexample_literal_three`: singleton signature
  (Definition 29), 9-vertex Example 30 (`nim = 2`), four-branch singleton formula (`0, 0, 1, 2`)
  (Proposition 31), and refutation of the paper's `3` branch when `e ≥ 1, o ≥ 1`.
- `vertexNontrivialMaxSet`, `vertexNontrivialShadow`, `vertexNontrivialSignature`,
  `prop32_avoidanceNim_nontrivial`, `prop32_counterexample_odd_eq_odd`,
  `prop32_counterexample_odd_eq_even`: nontrivial-target (`|W| ≥ 2`) maximally non-generating
  sets, disjoint shadows, eight-branch formula (Proposition 32), and refutations of the swapped
  `2 ↔ 3` parity branches when `pty Set.univ = 1` and `o = e`.
- `cor33_treeVertex_spectrum`, `thm34_treeVertex_cartSum_spectrum`,
  `thm34_treeVertex_iterCartSum_spectrum`: Nim-number spectrum `{0, 1, 2, 3}` for single tree
  vertex-geometry games (Corollary 33) and finite disjunctive sums (Theorem 34).
-/

public section

namespace Papers.arxiv_2512_06267

open Set SimpleGraph

/-! ### Finite Tree and Component Helpers -/

section TreeHelpers

private lemma isTree_of_fin_edges {n : ℕ} (G : SimpleGraph (Fin (n + 1)))
    (E : Finset (Sym2 (Fin (n + 1)))) (hAdj : ∀ u v, G.Adj u v ↔ s(u, v) ∈ E)
    (hCard : E.card = n) (hReach : ∀ v, G.Reachable 0 v) : G.IsTree := by
  classical
  have hConn : G.Connected := ⟨fun u v ↦ (hReach u).symm.trans (hReach v)⟩
  have hEdge : G.edgeFinset = E := by
    ext e
    induction e using Sym2.ind with
    | _ u v => simp [SimpleGraph.mem_edgeFinset, hAdj]
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hConn, ?_⟩
  rw [← SimpleGraph.coe_edgeFinset, hEdge, Nat.card_coe_set_eq, Set.ncard_coe_finset, hCard,
    Nat.card_fin]

private lemma pty_coe_finset {α : Type*} (s : Finset α) : pty (s : Set α) = s.card % 2 := by
  rw [pty_def, Set.ncard_coe_finset]

private lemma reach_step {V : Type*} {G : SimpleGraph V} {u : V} (v : V) {w : V}
    (huv : G.Adj u v) (hvw : G.Reachable v w) : G.Reachable u w :=
  huv.reachable.trans hvw

private lemma induce_step {V : Type*} {G : SimpleGraph V} {S : Set V} {u : V} (v : V) {w : V}
    (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S) (huv : G.Adj u v)
    (hvw : (G.induce S).Reachable ⟨v, hv⟩ ⟨w, hw⟩) :
    (G.induce S).Reachable ⟨u, hu⟩ ⟨w, hw⟩ :=
  ((show (G.induce S).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv).reachable).trans hvw

private lemma treeVertexComponent_eq_finset {n : ℕ} (G : SimpleGraph (Fin n)) (w v : Fin n)
    (S : Finset (Fin n)) (hvS : v ∈ S) (hwS : w ∉ S)
    (hReach : ∀ x (hx : x ∈ S), (G.induce (S : Set (Fin n))).Reachable ⟨v, hvS⟩ ⟨x, hx⟩)
    (hCut : ∀ x ∈ S, ∀ y, G.Adj x y → y ≠ w → y ∈ S) :
    G.treeVertexComponent w v = (S : Set (Fin n)) := by
  have hv : v ≠ w := fun h ↦ hwS (h ▸ hvS)
  have hSw : (S : Set (Fin n)) ⊆ ({w}ᶜ : Set (Fin n)) := fun x hx hxw ↦ hwS (hxw ▸ hx)
  ext x
  rw [mem_treeVertexComponent_iff, Finset.mem_coe]
  refine ⟨fun ⟨hxw, _, ⟨p⟩⟩ ↦ ?_, fun hxS ↦ ⟨fun h ↦ hwS (h ▸ hxS), hv,
    ((hReach x hxS).map (G.induceHomOfLE hSw).toHom).symm⟩⟩
  suffices hWalk : ∀ {a b : ({w}ᶜ : Set (Fin n))},
      (G.induce ({w}ᶜ : Set (Fin n))).Walk a b → a.1 ∈ S → b.1 ∈ S from
    hWalk p.reverse hvS
  intro a b q haS
  induction q with
  | nil => exact haS
  | @cons a b c hadj _ ih => exact ih (hCut a.1 haS b.1 hadj b.2)

private lemma mem_treeVertexComponent_self {V : Type*} {G : SimpleGraph V} {w v : V}
    (hadj : G.Adj w v) : v ∈ G.treeVertexComponent w v := by
  rw [mem_treeVertexComponent_iff]
  exact ⟨hadj.ne.symm, hadj.ne.symm, Reachable.rfl⟩

private lemma notMem_treeVertexComponent_self {V : Type*} (G : SimpleGraph V) (w v : V) :
    w ∉ G.treeVertexComponent w v := by
  rw [mem_treeVertexComponent_iff]
  rintro ⟨hw, _⟩
  exact hw rfl

private lemma disjoint_treeVertexComponent {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (w : V) {v₁ v₂ : V} (h₁ : T.Adj w v₁) (h₂ : T.Adj w v₂) (hne : v₁ ≠ v₂) :
    Disjoint (T.treeVertexComponent w v₁) (T.treeVertexComponent w v₂) := by
  rw [← T.image_val_supp_eq_treeVertexComponent w h₁.ne.symm,
    ← T.image_val_supp_eq_treeVertexComponent w h₂.ne.symm]
  apply T.pairwise_disjoint_image_val_supp w
  intro hEq
  have hSub : (⟨v₁, h₁⟩ : {v : V // T.Adj w v}) = ⟨v₂, h₂⟩ :=
    (hT.deleteVertexComponentEquivNeighbor w).injective
      (by simpa only [IsTree.deleteVertexComponentEquivNeighbor_apply] using hEq)
  exact hne (congrArg Subtype.val hSub)

private lemma exists_adj_mem_treeVertexComponent {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {w u : V} (hu : u ≠ w) : ∃ v : V, T.Adj w v ∧ u ∈ T.treeVertexComponent w v := by
  let c := (T.induce ({w}ᶜ : Set V)).connectedComponentMk ⟨u, hu⟩
  let v := (hT.deleteVertexComponentEquivNeighbor w).symm c
  refine ⟨v.1, v.2, ?_⟩
  rw [← hT.image_val_supp_eq_treeVertexComponent_symm w c]
  exact ⟨⟨u, hu⟩, rfl, rfl⟩

private lemma sdiff_subset_of_mem {α : Type*} {W S : Set α} {w : α}
    (h : ∀ x ∈ W, x ≠ w → x ∈ S) : W \ {w} ⊆ S :=
  fun x ⟨hxW, hxw⟩ ↦ h x hxW hxw

end TreeHelpers

/-! ### Example 26, Definition 27, and Proposition 28 -/

section Example26AndProp28

/-- **Example 26.** The 10-vertex tree graph `T` on `Fin 10` (`main.tex:530-565`, vertices `1..10`
shifted by `-1`). -/
def example26Tree : SimpleGraph (Fin 10) where
  Adj u v := s(u, v) ∈ ({s(0, 1), s(1, 2), s(2, 3), s(2, 4), s(0, 5),
    s(5, 6), s(6, 7), s(6, 8), s(5, 9)} : Finset (Sym2 (Fin 10)))
  symm := ⟨fun u v h ↦ by rw [Sym2.eq_swap (a := u) (b := v)] at h; exact h⟩
  loopless := ⟨fun v h ↦ by revert v h; decide⟩

/-- Definitional equality for `example26Tree.Adj`. -/
theorem example26Tree_def :
    example26Tree.Adj = fun u v : Fin 10 ↦ s(u, v) ∈ ({s(0, 1), s(1, 2), s(2, 3), s(2, 4),
      s(0, 5), s(5, 6), s(6, 7), s(6, 8), s(5, 9)} : Finset (Sym2 (Fin 10))) := by rfl

/-- Adjacency characterization for `example26Tree`. -/
@[simp]
theorem example26Tree_adj (u v : Fin 10) :
    example26Tree.Adj u v ↔
      s(u, v) ∈ ({s(0, 1), s(1, 2), s(2, 3), s(2, 4), s(0, 5),
        s(5, 6), s(6, 7), s(6, 8), s(5, 9)} : Finset (Sym2 (Fin 10))) := by rfl

private instance : DecidableRel example26Tree.Adj := fun u v ↦
  decidable_of_iff' _ (example26Tree_adj u v)

/-- `example26Tree` is a tree. -/
theorem isTree_example26Tree : example26Tree.IsTree := by
  refine isTree_of_fin_edges example26Tree
    {s(0, 1), s(1, 2), s(2, 3), s(2, 4), s(0, 5), s(5, 6), s(6, 7), s(6, 8), s(5, 9)}
    example26Tree_adj (by decide) fun v ↦ ?_
  fin_cases v
  · exact Reachable.rfl
  · exact reach_step 1 (by decide) Reachable.rfl
  · exact reach_step 1 (by decide) (reach_step 2 (by decide) Reachable.rfl)
  · exact reach_step 1 (by decide)
      (reach_step 2 (by decide) (reach_step 3 (by decide) Reachable.rfl))
  · exact reach_step 1 (by decide)
      (reach_step 2 (by decide) (reach_step 4 (by decide) Reachable.rfl))
  · exact reach_step 5 (by decide) Reachable.rfl
  · exact reach_step 5 (by decide) (reach_step 6 (by decide) Reachable.rfl)
  · exact reach_step 5 (by decide)
      (reach_step 6 (by decide) (reach_step 7 (by decide) Reachable.rfl))
  · exact reach_step 5 (by decide)
      (reach_step 6 (by decide) (reach_step 8 (by decide) Reachable.rfl))
  · exact reach_step 5 (by decide) (reach_step 9 (by decide) Reachable.rfl)

private lemma example26_induce_reach {K : Set (Fin 10)} (h0 : (0 : Fin 10) ∈ K)
    {x : Fin 10} (hx : x ∈ K)
    (h2 : x = 2 ∨ x = 3 → (1 : Fin 10) ∈ K) (h3 : x = 3 → (2 : Fin 10) ∈ K)
    (h6 : x = 6 → (5 : Fin 10) ∈ K) (hOut : x ≠ 0 → x ≠ 1 → x ≠ 2 → x ≠ 3 → x ≠ 5 → x ≠ 6 → False) :
    (example26Tree.induce K).Reachable ⟨0, h0⟩ ⟨x, hx⟩ := by
  fin_cases x
  · exact Reachable.rfl
  · exact induce_step 1 h0 hx hx (by decide) Reachable.rfl
  · exact induce_step 1 h0 (h2 (Or.inl rfl)) hx (by decide)
      (induce_step 2 (h2 (Or.inl rfl)) hx hx (by decide) Reachable.rfl)
  · exact induce_step 1 h0 (h2 (Or.inr rfl)) hx (by decide)
      (induce_step 2 (h2 (Or.inr rfl)) (h3 rfl) hx (by decide)
        (induce_step 3 (h3 rfl) hx hx (by decide) Reachable.rfl))
  · exact (hOut (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).elim
  · exact induce_step 5 h0 hx hx (by decide) Reachable.rfl
  · exact induce_step 5 h0 (h6 rfl) hx (by decide)
      (induce_step 6 (h6 rfl) hx hx (by decide) Reachable.rfl)
  all_goals
    exact (hOut (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).elim

/-- **Example 26 (convex sets).** The vertex subsets `{0, 1, 2}`, `{5, 6, 8, 9}`, and
`{0, 1, 2, 3, 5, 6}` belong to `example26Tree.treeVertexConvexity`. -/
theorem example26_convex_sets :
    ({0, 1, 2} : Set (Fin 10)) ∈ example26Tree.treeVertexConvexity ∧
    ({5, 6, 8, 9} : Set (Fin 10)) ∈ example26Tree.treeVertexConvexity ∧
    ({0, 1, 2, 3, 5, 6} : Set (Fin 10)) ∈ example26Tree.treeVertexConvexity := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_treeVertexConvexity_iff]
    exact fun u v ↦ (example26_induce_reach (by simp) u.2 (fun _ ↦ by simp)
      (fun h ↦ absurd u.2 (by simp [h])) (fun h ↦ absurd u.2 (by simp [h]))
      (fun h0 h1 h2 _ _ _ ↦ by
        rcases u.2 with h | h | h <;> first | exact h0 h | exact h1 h | exact h2 h)).symm.trans
      (example26_induce_reach (by simp) v.2 (fun _ ↦ by simp)
        (fun h ↦ absurd v.2 (by simp [h])) (fun h ↦ absurd v.2 (by simp [h]))
        (fun h0 h1 h2 _ _ _ ↦ by
          rcases v.2 with h | h | h <;> first | exact h0 h | exact h1 h | exact h2 h))
  · rw [mem_treeVertexConvexity_iff]
    let K : Set (Fin 10) := {5, 6, 8, 9}
    have hr : ∀ x : K, (example26Tree.induce K).Reachable ⟨5, by simp [K]⟩ x := by
      rintro ⟨x, hx⟩
      rcases hx with rfl | rfl | rfl | rfl
      · exact Reachable.rfl
      · exact induce_step 6 (by simp [K]) (by simp [K]) (by simp [K]) (by decide) Reachable.rfl
      · exact induce_step 6 (by simp [K]) (by simp [K]) (by simp [K]) (by decide)
          (induce_step 8 (by simp [K]) (by simp [K]) (by simp [K]) (by decide) Reachable.rfl)
      · exact induce_step 9 (by simp [K]) (by simp [K]) (by simp [K]) (by decide) Reachable.rfl
    exact fun u v ↦ (hr u).symm.trans (hr v)
  · rw [mem_treeVertexConvexity_iff]
    exact fun u v ↦ (example26_induce_reach (by simp) u.2 (fun _ ↦ by simp)
      (fun _ ↦ by simp) (fun _ ↦ by simp)
      (fun h0 h1 h2 h3 h5 h6 ↦ by
        rcases u.2 with h | h | h | h | h | h <;>
          first | exact h0 h | exact h1 h | exact h2 h |
            exact h3 h | exact h5 h | exact h6 h)).symm.trans
      (example26_induce_reach (by simp) v.2 (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)
        (fun h0 h1 h2 h3 h5 h6 ↦ by
          rcases v.2 with h | h | h | h | h | h <;>
            first | exact h0 h | exact h1 h | exact h2 h |
              exact h3 h | exact h5 h | exact h6 h))

/-- **Example 26 (non-convex sets).** The vertex subsets `{1, 2, 5, 6, 8}` and `{3, 9}` do not
belong to `example26Tree.treeVertexConvexity`. -/
theorem example26_nonconvex_sets :
    ({1, 2, 5, 6, 8} : Set (Fin 10)) ∉ example26Tree.treeVertexConvexity ∧
    ({3, 9} : Set (Fin 10)) ∉ example26Tree.treeVertexConvexity := by
  refine ⟨fun hK ↦ ?_, fun hK ↦ ?_⟩
  · let p : example26Tree.Walk 2 5 :=
      Walk.cons (v := 1) (by decide)
        (Walk.cons (v := 0) (by decide) (Walk.cons (v := 5) (by decide) Walk.nil))
    have hp : p.IsPath := (Walk.isPath_def p).mpr (by decide)
    have h0 : (0 : Fin 10) ∈ ({1, 2, 5, 6, 8} : Set (Fin 10)) :=
      isTree_example26Tree.support_subset_of_mem_treeVertexConvexity hK
        (by simp) (by simp) hp 0 (by simp [p])
    simp at h0
  · let p : example26Tree.Walk 3 9 :=
      Walk.cons (v := 2) (by decide) (Walk.cons (v := 1) (by decide)
        (Walk.cons (v := 0) (by decide) (Walk.cons (v := 5) (by decide)
          (Walk.cons (v := 9) (by decide) Walk.nil))))
    have hp : p.IsPath := (Walk.isPath_def p).mpr (by decide)
    have h0 : (0 : Fin 10) ∈ ({3, 9} : Set (Fin 10)) :=
      isTree_example26Tree.support_subset_of_mem_treeVertexConvexity hK
        (by simp) (by simp) hp 0 (by simp [p])
    simp at h0

/-- **Definition 27.** The open neighborhood `N(v)` of a vertex `v` in a graph `T`. -/
abbrev treeNeighborSet {V : Type*} (T : SimpleGraph V) (v : V) : Set V :=
  T.neighborSet v

/-- Membership in `treeNeighborSet T v` is adjacency to `v`. -/
theorem mem_treeNeighborSet_iff {V : Type*} {T : SimpleGraph V} {v w : V} :
    w ∈ treeNeighborSet T v ↔ T.Adj v w :=
  SimpleGraph.mem_neighborSet T v w

/-- Definitional equality for `treeNeighborSet`. -/
@[simp]
theorem treeNeighborSet_eq_neighborSet {V : Type*} (T : SimpleGraph V) (v : V) :
    treeNeighborSet T v = T.neighborSet v := by rfl

/-- **Proposition 28 (repaired characterization).** In a tree `T`, a vertex `w` is an extreme
point of `W` iff `w ∈ W` and either `W \ {w} = ∅` or `W \ {w}` is contained in a single
deleted-vertex component `T.treeVertexComponent w v` for some `v ∈ treeNeighborSet T w`. -/
theorem prop28_mem_hullExt_treeVertexConvexity {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (W : Set V) (w : V) :
    w ∈ Set.hullExt T.treeVertexConvexity W ↔
      w ∈ W ∧ (W \ {w} = ∅ ∨
        ∃ v ∈ treeNeighborSet T w, W \ {w} ⊆ T.treeVertexComponent w v) :=
  hT.mem_hullExt_treeVertexConvexity_iff_exists_adj W w

/-- **Proposition 28 (literal-statement counterexample).** On `pathGraph 3` with `W = {0, 2}`,
`0` belongs to `Set.hullExt (pathGraph 3).treeVertexConvexity W`, yet `W \ {0} = {2}` is strictly
contained in the connected component `{1, 2}` of `(pathGraph 3) \ {0}` and equals neither any
deleted-vertex component support nor `T.treeVertexComponent 0 v`. -/
theorem prop28_counterexample_literal_component :
    let T := pathGraph 3
    let W : Set (Fin 3) := {0, 2}
    T.IsTree ∧
    (0 : Fin 3) ∈ Set.hullExt T.treeVertexConvexity W ∧
    (¬ ∃ c : (T.induce ({0}ᶜ : Set (Fin 3))).ConnectedComponent,
      W \ {0} = Subtype.val '' c.supp) ∧
    (¬ ∃ v : Fin 3, W \ {0} = T.treeVertexComponent 0 v) := by
  intro T W
  have hT : T.IsTree := by simp [T]
  have hadj12 : (T.induce ({0}ᶜ : Set (Fin 3))).Adj ⟨1, by decide⟩ ⟨2, by decide⟩ := by
    simp [T, pathGraph_adj]
  refine ⟨hT, ?_, ?_, ?_⟩
  · rw [prop28_mem_hullExt_treeVertexConvexity hT]
    refine ⟨by simp [W], Or.inr ⟨1, by simp [T, pathGraph_adj], fun x hx ↦ ?_⟩⟩
    have hx2 : x = 2 := by fin_cases x <;> simp_all [W]
    subst hx2
    rw [mem_treeVertexComponent_iff]
    exact ⟨by decide, by decide, hadj12.symm.reachable⟩
  · rintro ⟨c, hEq⟩
    have h2 : (2 : Fin 3) ∈ Subtype.val '' c.supp := by rw [← hEq]; simp [W]
    rcases h2 with ⟨⟨y, hy⟩, hyc, rfl⟩
    have hc : (T.induce ({0}ᶜ : Set (Fin 3))).connectedComponentMk ⟨2, hy⟩ = c :=
      (ConnectedComponent.mem_supp_iff c ⟨2, hy⟩).mp hyc
    have h1c : (⟨1, by decide⟩ : ({0}ᶜ : Set (Fin 3))) ∈ c.supp := by
      rw [← hc, ConnectedComponent.mem_supp_iff]
      exact ConnectedComponent.eq.mpr hadj12.reachable
    have h1W : (1 : Fin 3) ∈ W \ {0} := by rw [hEq]; exact ⟨⟨1, by decide⟩, h1c, rfl⟩
    simp [W] at h1W
  · rintro ⟨v, hEq⟩
    have h2 : (2 : Fin 3) ∈ T.treeVertexComponent 0 v := by rw [← hEq]; simp [W]
    rw [mem_treeVertexComponent_iff] at h2
    rcases h2 with ⟨_, hv, hr⟩
    have h1 : (1 : Fin 3) ∈ T.treeVertexComponent 0 v := by
      rw [mem_treeVertexComponent_iff]
      exact ⟨by decide, hv, hadj12.reachable.trans hr⟩
    rw [← hEq] at h1
    simp [W] at h1

end Example26AndProp28

/-! ### Definition 29, Proposition 31, and Example 30 -/

section SingletonCase

/-- **Definition 29.** The singleton signature `(e, o)` at vertex `w` in a tree `T`,
counting even- and odd-parity deleted-vertex components `T.treeVertexComponent w v` across
`v ∈ T.neighborSet w`. -/
noncomputable def vertexSingletonSignature {V : Type*} (T : SimpleGraph V) (w : V) : ℕ × ℕ :=
  ({v ∈ T.neighborSet w | pty (T.treeVertexComponent w v) = 0}.ncard,
   {v ∈ T.neighborSet w | pty (T.treeVertexComponent w v) = 1}.ncard)

/-- Definitional equality for `vertexSingletonSignature`. -/
theorem vertexSingletonSignature_def {V : Type*} (T : SimpleGraph V) (w : V) :
    vertexSingletonSignature T w =
      ({v ∈ T.neighborSet w | pty (T.treeVertexComponent w v) = 0}.ncard,
       {v ∈ T.neighborSet w | pty (T.treeVertexComponent w v) = 1}.ncard) := by rfl

/-- Evaluation of `vertexSingletonSignature` via a `Finset` representing `T.neighborSet w`. -/
theorem vertexSingletonSignature_eq_filter_card {V : Type*} (T : SimpleGraph V)
    (w : V) (B : Finset V) (hB : (B : Set V) = T.neighborSet w)
    [DecidablePred fun v ↦ pty (T.treeVertexComponent w v) = 0]
    [DecidablePred fun v ↦ pty (T.treeVertexComponent w v) = 1] :
    vertexSingletonSignature T w =
      ((B.filter fun v ↦ pty (T.treeVertexComponent w v) = 0).card,
       (B.filter fun v ↦ pty (T.treeVertexComponent w v) = 1).card) := by
  rw [vertexSingletonSignature_def]
  congr 1 <;>
    · rw [← Set.ncard_coe_finset]
      congr 1
      ext v
      simp [← hB]

private lemma isNonGenerating_singleton_empty {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (w : V) : IsNonGenerating T.treeVertexConvexity {w} ∅ := by
  rw [isNonGenerating_iff,
    Set.convexityHull_empty hT.isConvexityFamily_treeVertexConvexity.empty_mem,
    Set.singleton_subset_iff]
  exact Set.notMem_empty w

private lemma treeVertexComponent_mem_maxNonGenSets_singleton {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {w v : V} (hadj : T.Adj w v) :
    T.treeVertexComponent w v ∈ maxNonGenSets T.treeVertexConvexity {w} := by
  rw [mem_maxNonGenSets_iff, isNonGenerating_iff,
    Set.convexityHull_eq_self (T.treeVertexComponent_mem_treeVertexConvexity w v),
    Set.singleton_subset_iff]
  refine ⟨notMem_treeVertexComponent_self T w v, fun N hMN ↦ ?_⟩
  rw [isGenerating_iff, Set.singleton_subset_iff]
  obtain ⟨x, hxN, hxM⟩ := (Set.ssubset_iff_exists.mp hMN).2
  by_cases hxw : x = w
  · exact Set.subset_convexityHull _ _ (hxw ▸ hxN)
  · obtain ⟨v', hadj', hxv'⟩ := exists_adj_mem_treeVertexComponent hT hxw
    have hvv' : v ≠ v' := fun h ↦ hxM (h ▸ hxv')
    by_contra hwK
    have hKconv : Set.convexityHull T.treeVertexConvexity N ∈ T.treeVertexConvexity :=
      hT.isAccessibleConvexGeometry_treeVertexConvexity.convexityHull_mem N
    rcases T.eq_empty_or_subset_image_val_supp_of_notMem hKconv hwK with hEmpty | ⟨c, hc⟩
    · have hvK : v ∈ Set.convexityHull T.treeVertexConvexity N :=
        Set.subset_convexityHull _ _ (hMN.subset (mem_treeVertexComponent_self hadj))
      rw [hEmpty] at hvK
      exact Set.notMem_empty v hvK
    · have hvC : v ∈ Subtype.val '' c.supp :=
        hc (Set.subset_convexityHull _ _ (hMN.subset (mem_treeVertexComponent_self hadj)))
      have hxC : x ∈ Subtype.val '' c.supp := hc (Set.subset_convexityHull _ _ hxN)
      rcases hvC with ⟨⟨a, ha⟩, hac, rfl⟩
      rcases hxC with ⟨⟨b, hb⟩, hbc, rfl⟩
      rw [mem_treeVertexComponent_iff] at hxv'
      rcases hxv' with ⟨_, _, hbx⟩
      have hreach : (T.induce ({w}ᶜ : Set V)).Reachable
          ⟨a, hadj.ne.symm⟩ ⟨v', hadj'.ne.symm⟩ :=
        (ConnectedComponent.eq.mp
          (((ConnectedComponent.mem_supp_iff c ⟨a, ha⟩).mp hac).trans
            ((ConnectedComponent.mem_supp_iff c ⟨b, hb⟩).mp hbc).symm)).trans hbx
      have hSub : (⟨a, hadj⟩ : {u : V // T.Adj w u}) = ⟨v', hadj'⟩ :=
        (hT.deleteVertexComponentEquivNeighbor w).injective
          (by simpa only [IsTree.deleteVertexComponentEquivNeighbor_apply] using
            ConnectedComponent.eq.mpr hreach)
      exact hvv' (congrArg Subtype.val hSub)

/-- Characterization of `maxNonGenSets T.treeVertexConvexity {w}` in any tree `T`: `{∅}` when `w`
is isolated, and `{T.treeVertexComponent w v | v ∈ T.neighborSet w}` when `w` has at least one
neighbor. -/
theorem maxNonGenSets_treeVertexConvexity_singleton {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (w : V) :
    (T.neighborSet w = ∅ → maxNonGenSets T.treeVertexConvexity {w} = {∅}) ∧
    ((T.neighborSet w).Nonempty →
      maxNonGenSets T.treeVertexConvexity {w} = T.treeVertexComponent w '' T.neighborSet w) := by
  refine ⟨fun hEmpty ↦ ?_, fun hNe ↦ ?_⟩
  · ext M
    rw [mem_maxNonGenSets_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hMng, hMmax⟩ ↦ ?_, fun hEq ↦ ?_⟩
    · have hwM : w ∉ M := fun hw ↦
        (isNonGenerating_iff.mp hMng) (Set.singleton_subset_iff.mpr
          (Set.subset_convexityHull _ _ hw))
      rcases T.eq_empty_or_subset_image_val_supp_of_notMem
          (prop9_convex_of_isAccessible hT.isAccessibleConvexGeometry_treeVertexConvexity
            (mem_maxNonGenSets_iff.mpr ⟨hMng, hMmax⟩))
          hwM with rfl | ⟨c, _⟩
      · rfl
      · let v := (hT.deleteVertexComponentEquivNeighbor w).symm c
        have hv : v.1 ∈ T.neighborSet w := v.2
        rw [hEmpty] at hv
        exact absurd hv (Set.notMem_empty v.1)
    · subst hEq
      refine ⟨isNonGenerating_singleton_empty hT w, fun N hN ↦ ?_⟩
      obtain ⟨x, hxN, _⟩ := (Set.ssubset_iff_exists.mp hN).2
      have hxw : x = w := by_contra fun hne ↦ by
        obtain ⟨v, hadj, _⟩ := exists_adj_mem_treeVertexComponent hT hne
        have hv : v ∈ T.neighborSet w := hadj
        rw [hEmpty] at hv
        exact Set.notMem_empty v hv
      exact isGenerating_iff.mpr (Set.singleton_subset_iff.mpr (Set.subset_convexityHull _ _
        (hxw ▸ hxN)))
  · ext M
    rw [mem_maxNonGenSets_iff, Set.mem_image]
    refine ⟨fun ⟨hMng, hMmax⟩ ↦ ?_, ?_⟩
    · have hwM : w ∉ M := fun hw ↦
        (isNonGenerating_iff.mp hMng) (Set.singleton_subset_iff.mpr
          (Set.subset_convexityHull _ _ hw))
      rcases T.eq_empty_or_subset_image_val_supp_of_notMem
          (prop9_convex_of_isAccessible hT.isAccessibleConvexGeometry_treeVertexConvexity
            (mem_maxNonGenSets_iff.mpr ⟨hMng, hMmax⟩))
          hwM with rfl | ⟨c, hc⟩
      · obtain ⟨v, hv⟩ := hNe
        have hMv := isNonGenerating_iff.mp
          (mem_maxNonGenSets_iff.mp (treeVertexComponent_mem_maxNonGenSets_singleton hT hv)).1
        have hSub : (∅ : Set V) ⊂ T.treeVertexComponent w v :=
          (Set.empty_subset _).ssubset_of_ne
            (Set.nonempty_iff_ne_empty.mp ⟨v, mem_treeVertexComponent_self hv⟩).symm
        exact absurd (isGenerating_iff.mp (hMmax _ hSub)) hMv
      · let v := (hT.deleteVertexComponentEquivNeighbor w).symm c
        rw [hT.image_val_supp_eq_treeVertexComponent_symm w c] at hc
        have hMv := isNonGenerating_iff.mp
          (mem_maxNonGenSets_iff.mp (treeVertexComponent_mem_maxNonGenSets_singleton hT v.2)).1
        have hEq : M = T.treeVertexComponent w v.1 := by
          by_contra hne
          exact absurd (isGenerating_iff.mp (hMmax _ (hc.ssubset_of_ne hne))) hMv
        exact ⟨v.1, v.2, hEq.symm⟩
    · rintro ⟨v, hv, rfl⟩
      exact mem_maxNonGenSets_iff.mp (treeVertexComponent_mem_maxNonGenSets_singleton hT hv)

/-- **Proposition 31 (repaired singleton formula).** In a finite tree `T` with `W = {w}` and
singleton signature `(e, o) = vertexSingletonSignature T w`, the Nim-number is `0` when
`e = 0 ∧ o = 0` or `1 ≤ e ∧ o = 0`, `1` when `e = 0 ∧ 1 ≤ o`, and `2` when `1 ≤ e ∧ 1 ≤ o`. -/
theorem prop31_avoidanceNim_singleton {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (w : V) :
    let e := (vertexSingletonSignature T w).1
    let o := (vertexSingletonSignature T w).2
    (e = 0 ∧ o = 0 → Set.avoidanceNim T.treeVertexConvexity {w} = 0) ∧
    (1 ≤ e ∧ o = 0 → Set.avoidanceNim T.treeVertexConvexity {w} = 0) ∧
    (e = 0 ∧ 1 ≤ o → Set.avoidanceNim T.treeVertexConvexity {w} = 1) ∧
    (1 ≤ e ∧ 1 ≤ o → Set.avoidanceNim T.treeVertexConvexity {w} = 2) := by
  classical
  let B : Finset V := (T.neighborSet w).toFinite.toFinset
  have hB : (B : Set V) = T.neighborSet w := Set.Finite.coe_toFinset _
  have hSig := vertexSingletonSignature_eq_filter_card T w B hB
  have hSig1 : (vertexSingletonSignature T w).1 =
      (B.filter fun v ↦ pty (T.treeVertexComponent w v) = 0).card := congrArg Prod.fst hSig
  have hSig2 : (vertexSingletonSignature T w).2 =
      (B.filter fun v ↦ pty (T.treeVertexComponent w v) = 1).card := congrArg Prod.snd hSig
  have hInj : Set.InjOn (T.treeVertexComponent w) ↑B := by
    intro v₁ hv₁ v₂ hv₂ hEq
    rw [hB] at hv₁ hv₂
    by_contra hne
    have hDisj := disjoint_treeVertexComponent hT w hv₁ hv₂ hne
    rw [hEq] at hDisj
    exact Set.disjoint_left.mp hDisj (mem_treeVertexComponent_self hv₂)
      (mem_treeVertexComponent_self hv₂)
  have hMax := maxNonGenSets_treeVertexConvexity_singleton hT w
  have hMaxEmpty : B = ∅ → maxNonGenSets T.treeVertexConvexity {w} = {∅} := fun hBe ↦
    hMax.1 (by rw [← hB, hBe, Finset.coe_empty])
  have hMaxNe : B.Nonempty →
      maxNonGenSets T.treeVertexConvexity {w} = T.treeVertexComponent w '' ↑B := fun hBne ↦ by
    rw [hB]
    exact hMax.2 (by rwa [← hB])
  have hDisj : ∀ v₁ ∈ B, ∀ v₂ ∈ B, v₁ ≠ v₂ →
      Disjoint (T.treeVertexComponent w v₁) (T.treeVertexComponent w v₂) := by
    intro v₁ hv₁ v₂ hv₂ hne
    exact disjoint_treeVertexComponent hT w
      ((SimpleGraph.mem_neighborSet T w v₁).mp (hB ▸ Finset.mem_coe.mpr hv₁))
      ((SimpleGraph.mem_neighborSet T w v₂).mp (hB ▸ Finset.mem_coe.mpr hv₂)) hne
  have hCases := avoidanceNim_disjointMaxNonGen_or_empty_cases
    (isNonGenerating_singleton_empty hT w) B (T.treeVertexComponent w) hInj hMaxEmpty hMaxNe hDisj
  simpa only [← hSig1, ← hSig2] using hCases

/-- **Example 30.** The 9-vertex tree graph `T` on `Fin 9` (`main.tex:592-626`, vertices `1..9`
shifted by `-1`). -/
def example30Tree : SimpleGraph (Fin 9) where
  Adj u v := s(u, v) ∈ ({s(0, 1), s(1, 2), s(1, 3), s(0, 4), s(4, 5),
    s(0, 8), s(0, 6), s(6, 7)} : Finset (Sym2 (Fin 9)))
  symm := ⟨fun u v h ↦ by rw [Sym2.eq_swap (a := u) (b := v)] at h; exact h⟩
  loopless := ⟨fun v h ↦ by revert v h; decide⟩

/-- Definitional equality for `example30Tree.Adj`. -/
theorem example30Tree_def :
    example30Tree.Adj = fun u v : Fin 9 ↦ s(u, v) ∈ ({s(0, 1), s(1, 2), s(1, 3), s(0, 4),
      s(4, 5), s(0, 8), s(0, 6), s(6, 7)} : Finset (Sym2 (Fin 9))) := by rfl

/-- Adjacency characterization for `example30Tree`. -/
@[simp]
theorem example30Tree_adj (u v : Fin 9) :
    example30Tree.Adj u v ↔
      s(u, v) ∈ ({s(0, 1), s(1, 2), s(1, 3), s(0, 4), s(4, 5),
        s(0, 8), s(0, 6), s(6, 7)} : Finset (Sym2 (Fin 9))) := by rfl

private instance : DecidableRel example30Tree.Adj := fun u v ↦
  decidable_of_iff' _ (example30Tree_adj u v)

/-- `example30Tree` is a tree. -/
theorem isTree_example30Tree : example30Tree.IsTree := by
  refine isTree_of_fin_edges example30Tree
    {s(0, 1), s(1, 2), s(1, 3), s(0, 4), s(4, 5), s(0, 8), s(0, 6), s(6, 7)}
    example30Tree_adj (by decide) fun v ↦ ?_
  fin_cases v
  · exact Reachable.rfl
  · exact reach_step 1 (by decide) Reachable.rfl
  · exact reach_step 1 (by decide) (reach_step 2 (by decide) Reachable.rfl)
  · exact reach_step 1 (by decide) (reach_step 3 (by decide) Reachable.rfl)
  · exact reach_step 4 (by decide) Reachable.rfl
  · exact reach_step 4 (by decide) (reach_step 5 (by decide) Reachable.rfl)
  · exact reach_step 6 (by decide) Reachable.rfl
  · exact reach_step 6 (by decide) (reach_step 7 (by decide) Reachable.rfl)
  · exact reach_step 8 (by decide) Reachable.rfl

private lemma example30_components :
    example30Tree.treeVertexComponent 0 1 = ({1, 2, 3} : Set (Fin 9)) ∧
    example30Tree.treeVertexComponent 0 4 = ({4, 5} : Set (Fin 9)) ∧
    example30Tree.treeVertexComponent 0 6 = ({6, 7} : Set (Fin 9)) ∧
    example30Tree.treeVertexComponent 0 8 = ({8} : Set (Fin 9)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Finset.coe_insert, Finset.coe_singleton] using
      treeVertexComponent_eq_finset example30Tree 0 1 {1, 2, 3} (by decide) (by decide)
        (fun x hx ↦ by
          fin_cases x <;>
            (first | exact absurd hx (by decide) | exact Reachable.rfl |
              exact induce_step 2 (by decide) (by decide) (by decide) (by decide) Reachable.rfl |
              exact induce_step 3 (by decide) (by decide) (by decide) (by decide) Reachable.rfl))
        (by decide)
  · simpa [Finset.coe_insert, Finset.coe_singleton] using
      treeVertexComponent_eq_finset example30Tree 0 4 {4, 5} (by decide) (by decide)
        (fun x hx ↦ by
          fin_cases x <;>
            (first | exact absurd hx (by decide) | exact Reachable.rfl |
              exact induce_step 5 (by decide) (by decide) (by decide) (by decide) Reachable.rfl))
        (by decide)
  · simpa [Finset.coe_insert, Finset.coe_singleton] using
      treeVertexComponent_eq_finset example30Tree 0 6 {6, 7} (by decide) (by decide)
        (fun x hx ↦ by
          fin_cases x <;>
            (first | exact absurd hx (by decide) | exact Reachable.rfl |
              exact induce_step 7 (by decide) (by decide) (by decide) (by decide) Reachable.rfl))
        (by decide)
  · simpa [Finset.coe_singleton] using
      treeVertexComponent_eq_finset example30Tree 0 8 {8} (by decide) (by decide)
        (fun x hx ↦ by fin_cases x <;> (first | exact absurd hx (by decide) | exact Reachable.rfl))
        (by decide)

/-- **Example 30 (structure, signature, and Nim-number).** For `example30Tree` with `W = {0}`,
`maxNonGenSets = {{1, 2, 3}, {4, 5}, {6, 7}, {8}}`, `frattiniSubset = ∅`,
`vertexSingletonSignature example30Tree 0 = (2, 2)`, and
`Set.avoidanceNim example30Tree.treeVertexConvexity {0} = 2`. -/
theorem example30_summary :
    maxNonGenSets example30Tree.treeVertexConvexity {0} =
      ({{1, 2, 3}, {4, 5}, {6, 7}, {8}} : Set (Set (Fin 9))) ∧
    frattiniSubset example30Tree.treeVertexConvexity {0} = ∅ ∧
    vertexSingletonSignature example30Tree 0 = (2, 2) ∧
    Set.avoidanceNim example30Tree.treeVertexConvexity {0} = 2 := by
  classical
  have hN : (({1, 4, 6, 8} : Finset (Fin 9)) : Set (Fin 9)) = example30Tree.neighborSet 0 := by
    ext v
    rw [Finset.mem_coe, SimpleGraph.mem_neighborSet]
    fin_cases v <;> decide
  have hNe : (example30Tree.neighborSet 0).Nonempty := ⟨1, by rw [← hN]; decide⟩
  have hMax : maxNonGenSets example30Tree.treeVertexConvexity {0} =
      ({{1, 2, 3}, {4, 5}, {6, 7}, {8}} : Set (Set (Fin 9))) := by
    rw [(maxNonGenSets_treeVertexConvexity_singleton isTree_example30Tree 0).2 hNe, ← hN]
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
      example30_components]
  have hFratt : frattiniSubset example30Tree.treeVertexConvexity {0} = ∅ := by
    rw [frattiniSubset_def, hMax, Set.eq_empty_iff_forall_notMem]
    intro x hx
    rw [Set.mem_sInter] at hx
    have h1 := hx {1, 2, 3} (by simp)
    have h4 := hx {4, 5} (by simp)
    fin_cases x <;> simp at h1 h4
  have hSig : vertexSingletonSignature example30Tree 0 = (2, 2) := by
    rw [vertexSingletonSignature_eq_filter_card example30Tree 0 {1, 4, 6, 8} hN]
    obtain ⟨c1, c4, c6, c8⟩ := example30_components
    have hp1 : pty (example30Tree.treeVertexComponent 0 1) = 1 := by
      rw [c1, show ({1, 2, 3} : Set (Fin 9)) = (({1, 2, 3} : Finset (Fin 9)) : Set (Fin 9)) by simp,
        pty_coe_finset]; decide
    have hp4 : pty (example30Tree.treeVertexComponent 0 4) = 0 := by
      rw [c4, show ({4, 5} : Set (Fin 9)) = (({4, 5} : Finset (Fin 9)) : Set (Fin 9)) by simp,
        pty_coe_finset]; decide
    have hp6 : pty (example30Tree.treeVertexComponent 0 6) = 0 := by
      rw [c6, show ({6, 7} : Set (Fin 9)) = (({6, 7} : Finset (Fin 9)) : Set (Fin 9)) by simp,
        pty_coe_finset]; decide
    have hp8 : pty (example30Tree.treeVertexComponent 0 8) = 1 := by
      rw [c8, show ({8} : Set (Fin 9)) = (({8} : Finset (Fin 9)) : Set (Fin 9)) by simp,
        pty_coe_finset]; decide
    simp only [Finset.filter_insert, Finset.filter_singleton, hp1, hp4, hp6, hp8,
      one_ne_zero, zero_ne_one, ↓reduceIte]
    decide
  have hNim : Set.avoidanceNim example30Tree.treeVertexConvexity {0} = 2 := by
    have h := (prop31_avoidanceNim_singleton isTree_example30Tree 0).2.2.2
    rw [hSig] at h
    exact h (by decide)
  exact ⟨hMax, hFratt, hSig, hNim⟩

/-- **Example 30 (`maxNonGenSets`).** -/
theorem example30_maxNonGenSets :
    maxNonGenSets example30Tree.treeVertexConvexity {0} =
      ({{1, 2, 3}, {4, 5}, {6, 7}, {8}} : Set (Set (Fin 9))) :=
  example30_summary.1

/-- **Example 30 (`frattiniSubset`).** -/
theorem example30_frattiniSubset :
    frattiniSubset example30Tree.treeVertexConvexity {0} = ∅ :=
  example30_summary.2.1

/-- **Example 30 (`vertexSingletonSignature`).** -/
theorem example30_signature :
    vertexSingletonSignature example30Tree 0 = (2, 2) :=
  example30_summary.2.2.1

/-- **Example 30 (`avoidanceNim`).** -/
theorem example30_avoidanceNim :
    Set.avoidanceNim example30Tree.treeVertexConvexity {0} = 2 :=
  example30_summary.2.2.2

/-- **Proposition 31 (literal-statement counterexample).** On `example30Tree` with `W = {0}`,
the singleton signature `(e, o) = (2, 2)` satisfies `1 ≤ e ∧ 1 ≤ o`, yet
`Set.avoidanceNim example30Tree.treeVertexConvexity {0} = 2 ≠ 3` (refuting the `3` branch in
`main.tex:658`). -/
theorem prop31_counterexample_literal_three :
    let e := (vertexSingletonSignature example30Tree 0).1
    let o := (vertexSingletonSignature example30Tree 0).2
    example30Tree.IsTree ∧ 1 ≤ e ∧ 1 ≤ o ∧
      Set.avoidanceNim example30Tree.treeVertexConvexity {0} = 2 ∧
      Set.avoidanceNim example30Tree.treeVertexConvexity {0} ≠ 3 := by
  obtain ⟨_, _, hSig, hNim⟩ := example30_summary
  refine ⟨isTree_example30Tree, ?_, ?_, hNim, by omega⟩
  · rw [hSig]; decide
  · rw [hSig]; decide

end SingletonCase

/-! ### Proposition 32: Nontrivial Winning Sets (`|W| ≥ 2`) -/

section NontrivialCase

/-- For `w ∈ Set.hullExt T.treeVertexConvexity W` with `W.Nontrivial`, the unique deleted-vertex
component `M_w = T.treeVertexComponent w v` containing `W \ {w}` (`main.tex:722`). -/
def vertexNontrivialMaxSet {V : Type*} (T : SimpleGraph V) (W : Set V) (w : V) : Set V :=
  ⋃₀ {M : Set V | ∃ v : V, T.Adj w v ∧ W \ {w} ⊆ T.treeVertexComponent w v ∧
    M = T.treeVertexComponent w v}

/-- Definitional equality for `vertexNontrivialMaxSet`. -/
theorem vertexNontrivialMaxSet_def {V : Type*} (T : SimpleGraph V) (W : Set V) (w : V) :
    vertexNontrivialMaxSet T W w =
      ⋃₀ {M : Set V | ∃ v : V, T.Adj w v ∧ W \ {w} ⊆ T.treeVertexComponent w v ∧
        M = T.treeVertexComponent w v} := by rfl

/-- The disjoint shadow `V_w := Set.univ \ M_w` (`main.tex:722`). -/
def vertexNontrivialShadow {V : Type*} (T : SimpleGraph V) (W : Set V) (w : V) : Set V :=
  Set.univ \ vertexNontrivialMaxSet T W w

/-- Definitional equality for `vertexNontrivialShadow`. -/
theorem vertexNontrivialShadow_def {V : Type*} (T : SimpleGraph V) (W : Set V) (w : V) :
    vertexNontrivialShadow T W w = Set.univ \ vertexNontrivialMaxSet T W w := by rfl

/-- **Proposition 32 signature.** Counts `(e, o)` of extreme points `w ∈ Set.hullExt
T.treeVertexConvexity W` whose shadow `vertexNontrivialShadow T W w` has even (`0`) or odd (`1`)
parity. -/
noncomputable def vertexNontrivialSignature {V : Type*} (T : SimpleGraph V)
    (W : Set V) : ℕ × ℕ :=
  ({w ∈ Set.hullExt T.treeVertexConvexity W | pty (vertexNontrivialShadow T W w) = 0}.ncard,
   {w ∈ Set.hullExt T.treeVertexConvexity W | pty (vertexNontrivialShadow T W w) = 1}.ncard)

/-- Definitional equality for `vertexNontrivialSignature`. -/
theorem vertexNontrivialSignature_def {V : Type*} (T : SimpleGraph V) (W : Set V) :
    vertexNontrivialSignature T W =
      ({w ∈ Set.hullExt T.treeVertexConvexity W | pty (vertexNontrivialShadow T W w) = 0}.ncard,
       {w ∈ Set.hullExt T.treeVertexConvexity W |
         pty (vertexNontrivialShadow T W w) = 1}.ncard) := by rfl

/-- Evaluation of `vertexNontrivialSignature` via a `Finset` representing
`Set.hullExt T.treeVertexConvexity W`. -/
theorem vertexNontrivialSignature_eq_filter_card {V : Type*} (T : SimpleGraph V)
    (W : Set V) (B : Finset V) (hB : (B : Set V) = Set.hullExt T.treeVertexConvexity W)
    [DecidablePred fun w ↦ pty (vertexNontrivialShadow T W w) = 0]
    [DecidablePred fun w ↦ pty (vertexNontrivialShadow T W w) = 1] :
    vertexNontrivialSignature T W =
      ((B.filter fun w ↦ pty (vertexNontrivialShadow T W w) = 0).card,
       (B.filter fun w ↦ pty (vertexNontrivialShadow T W w) = 1).card) := by
  rw [vertexNontrivialSignature_def]
  congr 1 <;>
    · rw [← Set.ncard_coe_finset]
      congr 1
      ext w
      simp [← hB]

private lemma vertexNontrivialMaxSet_eq_of_adj {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {W : Set V} (hW : W.Nontrivial) {w v : V} (hadj : T.Adj w v)
    (hsub : W \ {w} ⊆ T.treeVertexComponent w v) :
    vertexNontrivialMaxSet T W w = T.treeVertexComponent w v := by
  obtain ⟨u, huW, huw⟩ := hW.exists_ne w
  rw [vertexNontrivialMaxSet_def]
  ext x
  simp only [Set.mem_sUnion, Set.mem_ofPred_eq]
  refine ⟨?_, fun hx ↦ ⟨T.treeVertexComponent w v, ⟨v, hadj, hsub, rfl⟩, hx⟩⟩
  rintro ⟨M, ⟨v', hadj', hsub', rfl⟩, hx⟩
  have hvv' : v = v' := by
    by_contra hne
    exact Set.disjoint_left.mp (disjoint_treeVertexComponent hT w hadj hadj' hne)
      (hsub ⟨huW, huw⟩) (hsub' ⟨huW, huw⟩)
  exact hvv' ▸ hx

private lemma exists_adj_of_mem_hullExt_nontrivial {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {W : Set V} (hW : W.Nontrivial) {w : V} (hw : w ∈ Set.hullExt T.treeVertexConvexity W) :
    ∃ v : V, T.Adj w v ∧ W \ {w} ⊆ T.treeVertexComponent w v ∧
      vertexNontrivialMaxSet T W w = T.treeVertexComponent w v := by
  obtain ⟨u, huW, huw⟩ := hW.exists_ne w
  rcases (prop28_mem_hullExt_treeVertexConvexity hT W w).mp hw with ⟨_, hEmpty | ⟨v, hadj, hsub⟩⟩
  · have hu : u ∈ W \ {w} := ⟨huW, huw⟩
    rw [hEmpty] at hu
    exact absurd hu (Set.notMem_empty u)
  · exact ⟨v, hadj, hsub, vertexNontrivialMaxSet_eq_of_adj hT hW hadj hsub⟩

private lemma compl_treeVertexComponent_mem_treeVertexConvexity {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {w v : V} (hadj : T.Adj w v) :
    (Set.univ \ T.treeVertexComponent w v) ∈ T.treeVertexConvexity := by
  classical
  let S : Set V := Set.univ \ T.treeVertexComponent w v
  rw [mem_treeVertexConvexity_iff]
  have hwS : w ∈ S := ⟨Set.mem_univ w, notMem_treeVertexComponent_self T w v⟩
  have hr : ∀ x : S, (T.induce S).Reachable ⟨w, hwS⟩ x := by
    rintro ⟨x, hxS⟩
    by_cases hxw : x = w
    · subst hxw; exact Reachable.rfl
    · obtain ⟨u, hadju, hxu⟩ := exists_adj_mem_treeVertexComponent hT hxw
      have huv : u ≠ v := fun h ↦ hxS.2 (h ▸ hxu)
      have hSub : T.treeVertexComponent w u ⊆ S := fun z hz ↦
        ⟨Set.mem_univ z, Set.disjoint_left.mp (disjoint_treeVertexComponent hT w hadju hadj huv) hz⟩
      have huS : u ∈ S := hSub (mem_treeVertexComponent_self hadju)
      have hadjS : (T.induce S).Adj ⟨w, hwS⟩ ⟨u, huS⟩ := hadju
      rw [mem_treeVertexComponent_iff] at hxu
      rcases hxu with ⟨_, huw, ⟨p⟩⟩
      have hrS : ∀ y ∈ (p.reverse.map (Embedding.induce ({w}ᶜ : Set V)).toHom).support, y ∈ S := by
        intro y hy
        rw [Walk.support_map, List.mem_map] at hy
        rcases hy with ⟨z, hz, rfl⟩
        exact hSub (mem_treeVertexComponent_iff.mpr
          ⟨z.2, huw, ⟨(p.reverse.dropUntil z hz).append p⟩⟩)
      exact hadjS.reachable.trans
        ⟨(p.reverse.map (Embedding.induce ({w}ᶜ : Set V)).toHom).induce S hrS⟩
  exact fun x y ↦ (hr x).symm.trans (hr y)

private lemma isGenerating_of_component_ssubset {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {W : Set V} {w v : V} (hadj : T.Adj w v) (hWsub : W \ {w} ⊆ T.treeVertexComponent w v)
    {N : Set V} (hMN : T.treeVertexComponent w v ⊂ N) :
    IsGenerating T.treeVertexConvexity W N := by
  rw [isGenerating_iff]
  intro z hzW
  by_cases hzw : z = w
  · subst hzw
    have hSing := (mem_maxNonGenSets_iff.mp
      (treeVertexComponent_mem_maxNonGenSets_singleton hT hadj)).2 N hMN
    exact (isGenerating_iff.mp hSing) rfl
  · exact Set.subset_convexityHull _ _ (hMN.subset (hWsub ⟨hzW, hzw⟩))

/-- Characterization of `maxNonGenSets T.treeVertexConvexity W` for nontrivial `W` in a finite tree:
`maxNonGenSets T.treeVertexConvexity W = vertexNontrivialMaxSet T W '' ↑B` with
`B = (Set.hullExt T.treeVertexConvexity W).toFinite.toFinset` and `B.Nonempty`. -/
theorem maxNonGenSets_treeVertexConvexity_nontrivial {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {W : Set V} (hW : W.Nontrivial) :
    let B := (Set.hullExt T.treeVertexConvexity W).toFinite.toFinset
    B.Nonempty ∧
      maxNonGenSets T.treeVertexConvexity W = vertexNontrivialMaxSet T W '' ↑B := by
  classical
  let B := (Set.hullExt T.treeVertexConvexity W).toFinite.toFinset
  have hB : (B : Set V) = Set.hullExt T.treeVertexConvexity W := Set.Finite.coe_toFinset _
  have hBne : B.Nonempty := by
    rw [← Finset.coe_nonempty, hB]
    exact (hT.hullExt_treeVertexConvexity_nontrivial hW).nonempty
  refine ⟨hBne, ?_⟩
  rw [hB]
  ext M
  rw [mem_maxNonGenSets_iff, Set.mem_image]
  refine ⟨fun ⟨hMng, hMmax⟩ ↦ ?_, ?_⟩
  · rw [isNonGenerating_iff] at hMng
    have hwEx : ∃ w ∈ W, w ∉ Set.convexityHull T.treeVertexConvexity M := by
      by_contra hAll
      push Not at hAll
      exact hMng hAll
    rcases hwEx with ⟨w, hwW, hwK⟩
    have hwM : w ∉ M := fun hw ↦ hwK (Set.subset_convexityHull _ _ hw)
    have hMconv : M ∈ T.treeVertexConvexity :=
      prop9_convex_of_isAccessible hT.isAccessibleConvexGeometry_treeVertexConvexity
        (mem_maxNonGenSets_iff.mpr ⟨isNonGenerating_iff.mpr hMng, hMmax⟩)
    rcases T.eq_empty_or_subset_image_val_supp_of_notMem hMconv hwM with rfl | ⟨c, hc⟩
    · obtain ⟨u, huW⟩ := hW.nonempty
      obtain ⟨y, hyW, hyu⟩ := hW.exists_ne u
      have huNg : ¬ W ⊆ Set.convexityHull T.treeVertexConvexity {u} := by
        rw [Set.convexityHull_eq_self (T.singleton_mem_treeVertexConvexity u)]
        exact fun hSub ↦ hyu (hSub hyW)
      exact absurd (isGenerating_iff.mp
        (hMmax _ (Set.empty_ssubset.mpr ⟨u, Set.mem_singleton u⟩))) huNg
    · let v := (hT.deleteVertexComponentEquivNeighbor w).symm c
      rw [hT.image_val_supp_eq_treeVertexComponent_symm w c] at hc
      have hWsub : W \ {w} ⊆ T.treeVertexComponent w v.1 := by
        intro y ⟨hyW, hyw⟩
        by_contra hyM
        obtain ⟨v', hadj', hyv'⟩ := exists_adj_mem_treeVertexComponent hT hyw
        have hvv' : v.1 ≠ v' := fun h ↦ hyM (h ▸ hyv')
        let M' := Set.univ \ T.treeVertexComponent w v'
        have hM'ng : ¬ W ⊆ Set.convexityHull T.treeVertexConvexity M' := by
          rw [Set.convexityHull_eq_self
            (compl_treeVertexComponent_mem_treeVertexConvexity hT hadj')]
          exact fun hSub ↦ (hSub hyW).2 hyv'
        have hSubM' : M ⊆ M' := fun z hz ↦
          ⟨Set.mem_univ z, Set.disjoint_left.mp (disjoint_treeVertexComponent hT w v.2 hadj' hvv')
            (hc hz)⟩
        have hwM' : w ∈ M' := ⟨Set.mem_univ w, notMem_treeVertexComponent_self T w v'⟩
        exact absurd (isGenerating_iff.mp
          (hMmax M' (hSubM'.ssubset_of_ne (fun hEq ↦ hwM (hEq ▸ hwM'))))) hM'ng
      have hwHull : w ∈ Set.hullExt T.treeVertexConvexity W :=
        (prop28_mem_hullExt_treeVertexConvexity hT W w).mpr ⟨hwW, Or.inr ⟨v.1, v.2, hWsub⟩⟩
      have hMaxV : ¬ W ⊆ Set.convexityHull T.treeVertexConvexity (T.treeVertexComponent w v.1) := by
        rw [Set.convexityHull_eq_self (T.treeVertexComponent_mem_treeVertexConvexity w v.1)]
        exact fun hSub ↦ notMem_treeVertexComponent_self T w v.1 (hSub hwW)
      have hEq : M = T.treeVertexComponent w v.1 := by
        by_contra hne
        exact absurd (isGenerating_iff.mp (hMmax _ (hc.ssubset_of_ne hne))) hMaxV
      exact ⟨w, hwHull, (vertexNontrivialMaxSet_eq_of_adj hT hW v.2 hWsub).trans hEq.symm⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨v, hadj, hWsub, hEq⟩ := exists_adj_of_mem_hullExt_nontrivial hT hW hw
    have hwW : w ∈ W := (prop28_mem_hullExt_treeVertexConvexity hT W w).mp hw |>.1
    rw [hEq, isNonGenerating_iff,
      Set.convexityHull_eq_self (T.treeVertexComponent_mem_treeVertexConvexity w v)]
    exact ⟨fun hSub ↦ notMem_treeVertexComponent_self T w v (hSub hwW),
      fun N hMN ↦ isGenerating_of_component_ssubset hT hadj hWsub hMN⟩

/-- Pairwise disjointness of the shadows `Set.univ \ vertexNontrivialMaxSet T W w` across distinct
extreme points `w₁ ≠ w₂` in `Set.hullExt T.treeVertexConvexity W`. -/
theorem pairwise_disjoint_vertexNontrivialShadow {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {W : Set V} (hW : W.Nontrivial) {w₁ w₂ : V}
    (hw₁ : w₁ ∈ Set.hullExt T.treeVertexConvexity W)
    (hw₂ : w₂ ∈ Set.hullExt T.treeVertexConvexity W) (hne : w₁ ≠ w₂) :
    Disjoint (Set.univ \ vertexNontrivialMaxSet T W w₁)
      (Set.univ \ vertexNontrivialMaxSet T W w₂) := by
  obtain ⟨v₁, hadj₁, hsub₁, hEq₁⟩ := exists_adj_of_mem_hullExt_nontrivial hT hW hw₁
  obtain ⟨v₂, _, hsub₂, hEq₂⟩ := exists_adj_of_mem_hullExt_nontrivial hT hW hw₂
  have hw₁W : w₁ ∈ W := (prop28_mem_hullExt_treeVertexConvexity hT W w₁).mp hw₁ |>.1
  have hw₂W : w₂ ∈ W := (prop28_mem_hullExt_treeVertexConvexity hT W w₂).mp hw₂ |>.1
  have hw₂M₁ : w₂ ∈ T.treeVertexComponent w₁ v₁ := hsub₁ ⟨hw₂W, hne.symm⟩
  have hw₁M₂ : w₁ ∈ T.treeVertexComponent w₂ v₂ := hsub₂ ⟨hw₁W, hne⟩
  let S₁ : Set V := Set.univ \ T.treeVertexComponent w₁ v₁
  have hS₁conv : S₁ ∈ T.treeVertexConvexity :=
    compl_treeVertexComponent_mem_treeVertexConvexity hT hadj₁
  rw [Set.disjoint_left, hEq₁, hEq₂]
  intro x ⟨_, hx₁⟩ ⟨_, hx₂⟩
  have hxw₂ : x ≠ w₂ := fun h ↦ hx₁ (h ▸ hw₂M₁)
  have hS₁sub : S₁ ⊆ ({w₂}ᶜ : Set V) := fun y hy hyw₂ ↦ hy.2 (hyw₂ ▸ hw₂M₁)
  have hr₁ : (T.induce ({w₂}ᶜ : Set V)).Reachable ⟨w₁, hne⟩ ⟨x, hxw₂⟩ :=
    ((mem_treeVertexConvexity_iff.mp hS₁conv)
      ⟨w₁, Set.mem_univ w₁, notMem_treeVertexComponent_self T w₁ v₁⟩
      ⟨x, Set.mem_univ x, hx₁⟩).map (T.induceHomOfLE hS₁sub).toHom
  rw [mem_treeVertexComponent_iff] at hw₁M₂
  rcases hw₁M₂ with ⟨_, hv₂, hr₂⟩
  apply hx₂
  rw [mem_treeVertexComponent_iff]
  exact ⟨hxw₂, hv₂, hr₁.symm.trans hr₂⟩

/-- **Proposition 32 (repaired nontrivial-target formula).** In a finite tree `T` with
`W.Nontrivial` and signature `(e, o) = vertexNontrivialSignature T W`, the Nim-number satisfies the
eight-branch formula (swapping `2 ↔ 3` relative to `main.tex:747–748` when `pty Set.univ = 1`
and `o = e`). -/
theorem prop32_avoidanceNim_nontrivial {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {W : Set V} (hW : W.Nontrivial) :
    let e := (vertexNontrivialSignature T W).1
    let o := (vertexNontrivialSignature T W).2
    (pty (Set.univ : Set V) = 0 →
      (o > e → Set.avoidanceNim T.treeVertexConvexity W = 1) ∧
      (o < e → Set.avoidanceNim T.treeVertexConvexity W = 0) ∧
      (o = e ∧ o % 2 = 1 → Set.avoidanceNim T.treeVertexConvexity W = 3) ∧
      (o = e ∧ o % 2 = 0 → Set.avoidanceNim T.treeVertexConvexity W = 2)) ∧
    (pty (Set.univ : Set V) = 1 →
      (o > e → Set.avoidanceNim T.treeVertexConvexity W = 0) ∧
      (o < e → Set.avoidanceNim T.treeVertexConvexity W = 1) ∧
      (o = e ∧ o % 2 = 1 → Set.avoidanceNim T.treeVertexConvexity W = 2) ∧
      (o = e ∧ o % 2 = 0 → Set.avoidanceNim T.treeVertexConvexity W = 3)) := by
  classical
  let B := (Set.hullExt T.treeVertexConvexity W).toFinite.toFinset
  have hB : (B : Set V) = Set.hullExt T.treeVertexConvexity W := Set.Finite.coe_toFinset _
  have hSig := vertexNontrivialSignature_eq_filter_card T W B hB
  simp only [vertexNontrivialShadow_def] at hSig
  have hSig1 : (vertexNontrivialSignature T W).1 =
      (B.filter fun w ↦ pty (Set.univ \ vertexNontrivialMaxSet T W w) = 0).card :=
    congrArg Prod.fst hSig
  have hSig2 : (vertexNontrivialSignature T W).2 =
      (B.filter fun w ↦ pty (Set.univ \ vertexNontrivialMaxSet T W w) = 1).card :=
    congrArg Prod.snd hSig
  obtain ⟨hBne, hMax⟩ := maxNonGenSets_treeVertexConvexity_nontrivial hT hW
  have hDisj : ∀ w₁ ∈ B, ∀ w₂ ∈ B, w₁ ≠ w₂ →
      Disjoint (Set.univ \ vertexNontrivialMaxSet T W w₁)
        (Set.univ \ vertexNontrivialMaxSet T W w₂) := by
    intro w₁ hw₁ w₂ hw₂ hne
    exact pairwise_disjoint_vertexNontrivialShadow hT hW
      (hB ▸ Finset.mem_coe.mpr hw₁) (hB ▸ Finset.mem_coe.mpr hw₂) hne
  have hCases := avoidanceNim_disjointCompl_cases B hBne (vertexNontrivialMaxSet T W) hMax hDisj
  simpa only [← hSig1, ← hSig2] using hCases

private lemma mem_hullExt_of_adj {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {W : Set V}
    {w v : V} (hw : w ∈ W) (hadj : T.Adj w v) (hsub : W \ {w} ⊆ T.treeVertexComponent w v) :
    w ∈ Set.hullExt T.treeVertexConvexity W :=
  (prop28_mem_hullExt_treeVertexConvexity hT W w).mpr ⟨hw, Or.inr ⟨v, hadj, hsub⟩⟩

private lemma hullExt_eq_finset_of_mem {n : ℕ} {T : SimpleGraph (Fin n)}
    {W : Set (Fin n)} (B : Finset (Fin n))
    (hMem : ∀ x ∈ B, x ∈ Set.hullExt T.treeVertexConvexity W)
    (hNot : ∀ x ∉ B, x ∉ W) :
    Set.hullExt T.treeVertexConvexity W = (B : Set (Fin n)) := by
  ext x
  rw [Finset.mem_coe]
  by_cases hx : x ∈ B
  · exact iff_of_true (hMem x hx) hx
  · exact iff_of_false (fun h ↦ hNot x hx (Set.hullExt_subset _ _ h)) hx

private lemma pathGraph3_zero_one_hullExt_and_nim :
    let T := pathGraph 3
    let W : Set (Fin 3) := {0, 1}
    Set.hullExt T.treeVertexConvexity W = ({0, 1} : Finset (Fin 3)) ∧
    vertexNontrivialSignature T W = (1, 1) ∧
    Set.avoidanceNim T.treeVertexConvexity W = 2 := by
  classical
  intro T W
  have hT : T.IsTree := by simp [T]
  have hW : W.Nontrivial := ⟨0, by simp [W], 1, by simp [W], by decide⟩
  have hadj01 : T.Adj 0 1 := by simp [T, pathGraph_adj]
  have hadj10 : T.Adj 1 0 := by simp [T, pathGraph_adj]
  have hc0 : T.treeVertexComponent 0 1 = ({1, 2} : Set (Fin 3)) := by
    simpa [Finset.coe_insert, Finset.coe_singleton] using
      treeVertexComponent_eq_finset T 0 1 {1, 2} (by decide) (by decide)
        (fun x hx ↦ by
          fin_cases x <;>
            (first | exact absurd hx (by decide) | exact Reachable.rfl |
              exact induce_step 2 (by decide) (by decide) (by decide)
                (by simp [T, pathGraph_adj]) Reachable.rfl))
        (fun x hx y hadj hy0 ↦ by
          rw [pathGraph_adj] at hadj; fin_cases x <;> fin_cases y <;> simp_all)
  have hc1 : T.treeVertexComponent 1 0 = ({0} : Set (Fin 3)) := by
    simpa [Finset.coe_singleton] using
      treeVertexComponent_eq_finset T 1 0 {0} (by decide) (by decide)
        (fun x hx ↦ by fin_cases x <;> (first | exact absurd hx (by decide) | exact Reachable.rfl))
        (fun x hx y hadj hy1 ↦ by
          rw [pathGraph_adj] at hadj; fin_cases x <;> fin_cases y <;> simp_all)
  have hsub0 : W \ {0} ⊆ T.treeVertexComponent 0 1 := by
    rw [hc0]; exact sdiff_subset_of_mem (by decide)
  have hsub1 : W \ {1} ⊆ T.treeVertexComponent 1 0 := by
    rw [hc1]; exact sdiff_subset_of_mem (by decide)
  have hHull : Set.hullExt T.treeVertexConvexity W = ({0, 1} : Finset (Fin 3)) :=
    hullExt_eq_finset_of_mem {0, 1}
      (fun x hx ↦ by
        fin_cases x
        · exact mem_hullExt_of_adj hT (by decide) hadj01 hsub0
        · exact mem_hullExt_of_adj hT (by decide) hadj10 hsub1
        · exact absurd hx (by decide))
      (by decide)
  have hV0 : vertexNontrivialShadow T W 0 = (({0} : Finset (Fin 3)) : Set (Fin 3)) := by
    rw [vertexNontrivialShadow_def, vertexNontrivialMaxSet_eq_of_adj hT hW hadj01 hsub0, hc0]
    ext x; revert x; decide
  have hV1 : vertexNontrivialShadow T W 1 = (({1, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
    rw [vertexNontrivialShadow_def, vertexNontrivialMaxSet_eq_of_adj hT hW hadj10 hsub1, hc1]
    ext x; revert x; decide
  have hSig : vertexNontrivialSignature T W = (1, 1) := by
    rw [vertexNontrivialSignature_eq_filter_card T W {0, 1} hHull.symm]
    have hp0 : pty (vertexNontrivialShadow T W 0) = 1 := by rw [hV0, pty_coe_finset]; decide
    have hp1 : pty (vertexNontrivialShadow T W 1) = 0 := by rw [hV1, pty_coe_finset]; decide
    simp only [Finset.filter_insert, Finset.filter_singleton, hp0, hp1, one_ne_zero, zero_ne_one,
      ↓reduceIte]
    decide
  have hNim : Set.avoidanceNim T.treeVertexConvexity W = 2 := by
    have h := (prop32_avoidanceNim_nontrivial hT hW).2
    rw [pty_def, Set.ncard_univ, Nat.card_fin, hSig] at h
    exact (h (by decide)).2.2.1 ⟨rfl, by decide⟩
  exact ⟨hHull, hSig, hNim⟩

/-- **Proposition 32 (counterexample for `pty Set.univ = 1`, `o = e`, `o % 2 = 1`).** On
`pathGraph 3` with `W = {0, 1}`, `pty Set.univ = 1` and `(e, o) = (1, 1)`, yet
`Set.avoidanceNim (pathGraph 3).treeVertexConvexity {0, 1} = 2 ≠ 3` (refuting `main.tex:747`). -/
theorem prop32_counterexample_odd_eq_odd :
    let T := pathGraph 3
    let W : Set (Fin 3) := {0, 1}
    let e := (vertexNontrivialSignature T W).1
    let o := (vertexNontrivialSignature T W).2
    T.IsTree ∧ W.Nontrivial ∧ pty (Set.univ : Set (Fin 3)) = 1 ∧
      e = 1 ∧ o = 1 ∧ o % 2 = 1 ∧
      Set.avoidanceNim T.treeVertexConvexity W = 2 ∧
      Set.avoidanceNim T.treeVertexConvexity W ≠ 3 := by
  obtain ⟨_, hSig, hNim⟩ := pathGraph3_zero_one_hullExt_and_nim
  refine ⟨by simp, ⟨0, by simp, 1, by simp, by decide⟩,
    by rw [pty_def, Set.ncard_univ, Nat.card_fin], ?_, ?_, ?_, hNim, by omega⟩
  · rw [hSig]
  · rw [hSig]
  · rw [hSig]; decide

private def tree7 : SimpleGraph (Fin 7) where
  Adj u v := s(u, v) ∈ ({s(0, 1), s(0, 2), s(0, 3), s(3, 4), s(0, 5), s(5, 6)} :
    Finset (Sym2 (Fin 7)))
  symm := ⟨fun u v h ↦ by rw [Sym2.eq_swap (a := u) (b := v)] at h; exact h⟩
  loopless := ⟨fun v h ↦ by revert v h; decide⟩

private lemma tree7_adj (u v : Fin 7) :
    tree7.Adj u v ↔ s(u, v) ∈ ({s(0, 1), s(0, 2), s(0, 3), s(3, 4), s(0, 5), s(5, 6)} :
      Finset (Sym2 (Fin 7))) := by rfl

private instance : DecidableRel tree7.Adj := fun u v ↦
  decidable_of_iff' _ (tree7_adj u v)

private lemma isTree_tree7 : tree7.IsTree := by
  refine isTree_of_fin_edges tree7 {s(0, 1), s(0, 2), s(0, 3), s(3, 4), s(0, 5), s(5, 6)}
    tree7_adj (by decide) fun v ↦ ?_
  fin_cases v
  · exact Reachable.rfl
  · exact reach_step 1 (by decide) Reachable.rfl
  · exact reach_step 2 (by decide) Reachable.rfl
  · exact reach_step 3 (by decide) Reachable.rfl
  · exact reach_step 3 (by decide) (reach_step 4 (by decide) Reachable.rfl)
  · exact reach_step 5 (by decide) Reachable.rfl
  · exact reach_step 5 (by decide) (reach_step 6 (by decide) Reachable.rfl)

private lemma tree7_induce_reach_zero {S : Set (Fin 7)} (h0 : (0 : Fin 7) ∈ S)
    {x : Fin 7} (hx : x ∈ S)
    (h4 : x = 4 → (3 : Fin 7) ∈ S) (h6 : x = 6 → (5 : Fin 7) ∈ S) :
    (tree7.induce S).Reachable ⟨0, h0⟩ ⟨x, hx⟩ := by
  fin_cases x
  · exact Reachable.rfl
  · exact induce_step 1 h0 hx hx (by decide) Reachable.rfl
  · exact induce_step 2 h0 hx hx (by decide) Reachable.rfl
  · exact induce_step 3 h0 hx hx (by decide) Reachable.rfl
  · exact induce_step 3 h0 (h4 rfl) hx (by decide)
      (induce_step 4 (h4 rfl) hx hx (by decide) Reachable.rfl)
  · exact induce_step 5 h0 hx hx (by decide) Reachable.rfl
  · exact induce_step 5 h0 (h6 rfl) hx (by decide)
      (induce_step 6 (h6 rfl) hx hx (by decide) Reachable.rfl)

private lemma tree7_components :
    tree7.treeVertexComponent 1 0 = ({0, 2, 3, 4, 5, 6} : Set (Fin 7)) ∧
    tree7.treeVertexComponent 2 0 = ({0, 1, 3, 4, 5, 6} : Set (Fin 7)) ∧
    tree7.treeVertexComponent 3 0 = ({0, 1, 2, 5, 6} : Set (Fin 7)) ∧
    tree7.treeVertexComponent 5 0 = ({0, 1, 2, 3, 4} : Set (Fin 7)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Finset.coe_insert, Finset.coe_singleton] using
      treeVertexComponent_eq_finset tree7 1 0 {0, 2, 3, 4, 5, 6} (by decide) (by decide)
        (fun x hx ↦ tree7_induce_reach_zero (by decide) hx (fun _ ↦ by decide) (fun _ ↦ by decide))
        (by decide)
  · simpa [Finset.coe_insert, Finset.coe_singleton] using
      treeVertexComponent_eq_finset tree7 2 0 {0, 1, 3, 4, 5, 6} (by decide) (by decide)
        (fun x hx ↦ tree7_induce_reach_zero (by decide) hx (fun _ ↦ by decide) (fun _ ↦ by decide))
        (by decide)
  · simpa [Finset.coe_insert, Finset.coe_singleton] using
      treeVertexComponent_eq_finset tree7 3 0 {0, 1, 2, 5, 6} (by decide) (by decide)
        (fun x hx ↦ tree7_induce_reach_zero (by decide) hx
          (fun h ↦ absurd hx (by simp [h])) (fun _ ↦ by decide))
        (by decide)
  · simpa [Finset.coe_insert, Finset.coe_singleton] using
      treeVertexComponent_eq_finset tree7 5 0 {0, 1, 2, 3, 4} (by decide) (by decide)
        (fun x hx ↦ tree7_induce_reach_zero (by decide) hx
          (fun _ ↦ by decide) (fun h ↦ absurd hx (by simp [h])))
        (by decide)

/-- **Proposition 32 (counterexample for `pty Set.univ = 1`, `o = e`, `o % 2 = 0`).** On a
7-vertex tree (`tree7`) with two size-1 and two size-2 shadow branches for `W = {1, 2, 3, 5}`,
`pty Set.univ = 1` and `(e, o) = (2, 2)`, yet
`Set.avoidanceNim tree7.treeVertexConvexity {1, 2, 3, 5} = 3 ≠ 2` (refuting `main.tex:748`). -/
theorem prop32_counterexample_odd_eq_even :
    ∃ (T : SimpleGraph (Fin 7)) (W : Set (Fin 7)),
      T.IsTree ∧ W.Nontrivial ∧ pty (Set.univ : Set (Fin 7)) = 1 ∧
      (vertexNontrivialSignature T W).1 = 2 ∧
      (vertexNontrivialSignature T W).2 = 2 ∧
      (vertexNontrivialSignature T W).2 % 2 = 0 ∧
      Set.avoidanceNim T.treeVertexConvexity W = 3 ∧
      Set.avoidanceNim T.treeVertexConvexity W ≠ 2 := by
  classical
  let W : Set (Fin 7) := {1, 2, 3, 5}
  have hW : W.Nontrivial := ⟨1, by simp [W], 2, by simp [W], by decide⟩
  obtain ⟨c1, c2, c3, c5⟩ := tree7_components
  have hsub1 : W \ {1} ⊆ tree7.treeVertexComponent 1 0 := c1 ▸ sdiff_subset_of_mem (by decide)
  have hsub2 : W \ {2} ⊆ tree7.treeVertexComponent 2 0 := c2 ▸ sdiff_subset_of_mem (by decide)
  have hsub3 : W \ {3} ⊆ tree7.treeVertexComponent 3 0 := c3 ▸ sdiff_subset_of_mem (by decide)
  have hsub5 : W \ {5} ⊆ tree7.treeVertexComponent 5 0 := c5 ▸ sdiff_subset_of_mem (by decide)
  have hHull : Set.hullExt tree7.treeVertexConvexity W = ({1, 2, 3, 5} : Finset (Fin 7)) :=
    hullExt_eq_finset_of_mem {1, 2, 3, 5}
      (fun x hx ↦ by
        fin_cases x
        · exact absurd hx (by decide)
        · exact mem_hullExt_of_adj isTree_tree7 (by decide) (by decide) hsub1
        · exact mem_hullExt_of_adj isTree_tree7 (by decide) (by decide) hsub2
        · exact mem_hullExt_of_adj isTree_tree7 (by decide) (by decide) hsub3
        · exact absurd hx (by decide)
        · exact mem_hullExt_of_adj isTree_tree7 (by decide) (by decide) hsub5
        · exact absurd hx (by decide))
      (by decide)
  have hV1 : vertexNontrivialShadow tree7 W 1 = (({1} : Finset (Fin 7)) : Set (Fin 7)) := by
    rw [vertexNontrivialShadow_def,
      vertexNontrivialMaxSet_eq_of_adj isTree_tree7 hW (by decide) hsub1, c1]
    ext x; revert x; decide
  have hV2 : vertexNontrivialShadow tree7 W 2 = (({2} : Finset (Fin 7)) : Set (Fin 7)) := by
    rw [vertexNontrivialShadow_def,
      vertexNontrivialMaxSet_eq_of_adj isTree_tree7 hW (by decide) hsub2, c2]
    ext x; revert x; decide
  have hV3 : vertexNontrivialShadow tree7 W 3 = (({3, 4} : Finset (Fin 7)) : Set (Fin 7)) := by
    rw [vertexNontrivialShadow_def,
      vertexNontrivialMaxSet_eq_of_adj isTree_tree7 hW (by decide) hsub3, c3]
    ext x; revert x; decide
  have hV5 : vertexNontrivialShadow tree7 W 5 = (({5, 6} : Finset (Fin 7)) : Set (Fin 7)) := by
    rw [vertexNontrivialShadow_def,
      vertexNontrivialMaxSet_eq_of_adj isTree_tree7 hW (by decide) hsub5, c5]
    ext x; revert x; decide
  have hSig : vertexNontrivialSignature tree7 W = (2, 2) := by
    rw [vertexNontrivialSignature_eq_filter_card tree7 W {1, 2, 3, 5} hHull.symm]
    have hp1 : pty (vertexNontrivialShadow tree7 W 1) = 1 := by rw [hV1, pty_coe_finset]; decide
    have hp2 : pty (vertexNontrivialShadow tree7 W 2) = 1 := by rw [hV2, pty_coe_finset]; decide
    have hp3 : pty (vertexNontrivialShadow tree7 W 3) = 0 := by rw [hV3, pty_coe_finset]; decide
    have hp5 : pty (vertexNontrivialShadow tree7 W 5) = 0 := by rw [hV5, pty_coe_finset]; decide
    simp only [Finset.filter_insert, Finset.filter_singleton, hp1, hp2, hp3, hp5,
      one_ne_zero, zero_ne_one, ↓reduceIte]
    decide
  have hNim : Set.avoidanceNim tree7.treeVertexConvexity W = 3 := by
    have h := (prop32_avoidanceNim_nontrivial isTree_tree7 hW).2
    rw [pty_def, Set.ncard_univ, Nat.card_fin, hSig] at h
    exact (h (by decide)).2.2.2 ⟨rfl, by decide⟩
  refine ⟨tree7, W, isTree_tree7, hW, by rw [pty_def, Set.ncard_univ, Nat.card_fin],
    ?_, ?_, ?_, hNim, by omega⟩
  · rw [hSig]
  · rw [hSig]
  · rw [hSig]; decide

end NontrivialCase

/-! ### Corollary 33 and Theorem 34: Nim-Number Spectrum of Tree Vertex Geometries -/

section SpectrumAndSums

/-- Every finite tree vertex-geometry avoidance game has Nim-number at most `3`. -/
theorem avoidanceNim_treeVertexConvexity_le_three {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (W : Set V) :
    Set.avoidanceNim T.treeVertexConvexity W ≤ 3 := by
  rcases W.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
  · rw [Set.avoidanceNim_eq_zero_of_subset (Set.empty_subset _)]
    omega
  · by_cases hW : W.Nontrivial
    · classical
      let B := (Set.hullExt T.treeVertexConvexity W).toFinite.toFinset
      have hB : (B : Set V) = Set.hullExt T.treeVertexConvexity W := Set.Finite.coe_toFinset _
      obtain ⟨hBne, hMax⟩ := maxNonGenSets_treeVertexConvexity_nontrivial hT hW
      have hDisj : ∀ w₁ ∈ B, ∀ w₂ ∈ B, w₁ ≠ w₂ →
          Disjoint (Set.univ \ vertexNontrivialMaxSet T W w₁)
            (Set.univ \ vertexNontrivialMaxSet T W w₂) := by
        intro w₁ hw₁ w₂ hw₂ hne
        exact pairwise_disjoint_vertexNontrivialShadow hT hW
          (hB ▸ Finset.mem_coe.mpr hw₁) (hB ▸ Finset.mem_coe.mpr hw₂) hne
      exact avoidanceNim_disjointCompl_le_three B hBne (vertexNontrivialMaxSet T W) hMax hDisj
    · rw [Set.not_nontrivial_iff] at hW
      have hWsing : W = {w} := hW.eq_singleton_of_mem hw
      subst hWsing
      have h := prop31_avoidanceNim_singleton hT w
      by_cases he : (vertexSingletonSignature T w).1 = 0 <;>
        by_cases ho : (vertexSingletonSignature T w).2 = 0
      · rw [h.1 ⟨he, ho⟩]; decide
      · rw [h.2.2.1 ⟨he, Nat.one_le_iff_ne_zero.mpr ho⟩]; decide
      · rw [h.2.1 ⟨Nat.one_le_iff_ne_zero.mpr he, ho⟩]; decide
      · rw [h.2.2.2 ⟨Nat.one_le_iff_ne_zero.mpr he, Nat.one_le_iff_ne_zero.mpr ho⟩]; decide

private lemma lift_treeVertex_witness.{u} {k : ℕ}
    (h : ∃ (V : Type) (_ : Finite V) (T : SimpleGraph V) (_ : T.IsTree) (W : Set V),
      W.Nonempty ∧ Set.avoidanceNim T.treeVertexConvexity W = k) :
    ∃ (V : Type u) (_ : Finite V) (T : SimpleGraph V) (_ : T.IsTree) (W : Set V),
      W.Nonempty ∧ Set.avoidanceNim T.treeVertexConvexity W = k := by
  obtain ⟨V, _, T, hT, W, hWne, hNim⟩ := h
  let e : V ≃ ULift.{u} V := Equiv.ulift.symm
  let T' : SimpleGraph (ULift.{u} V) := T.comap e.symm
  let φ : T ≃g T' :=
    { toEquiv := e
      map_rel_iff' := by simp [T', e] }
  have hT' : T'.IsTree := φ.isTree_iff.mp hT
  have hConv : T'.treeVertexConvexity = Set.image e '' T.treeVertexConvexity := by
    have hKiff : ∀ K : Set V, K ∈ T.treeVertexConvexity ↔ (e '' K) ∈ T'.treeVertexConvexity := by
      intro K
      rw [mem_treeVertexConvexity_iff, mem_treeVertexConvexity_iff]
      let ψ : T.induce K ≃g T'.induce (e '' K) :=
        { toFun := fun x ↦ ⟨e x.1, x.1, x.2, rfl⟩
          invFun := fun y ↦ ⟨e.symm y.1, by obtain ⟨x, hx, hy⟩ := y.2; simpa [← hy] using hx⟩
          left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
          right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
          map_rel_iff' := by simp [T', e] }
      refine ⟨fun h u v ↦ ?_, fun h u v ↦ ?_⟩
      · have hr := (h (ψ.symm u) (ψ.symm v)).map ψ.toHom
        simpa using hr
      · have hr := (h (ψ u) (ψ v)).map ψ.symm.toHom
        simpa using hr
    ext L
    rw [Set.mem_image]
    refine ⟨fun hL ↦ ⟨e.symm '' L, (hKiff _).mpr ?_, e.image_symm_image L⟩,
      fun ⟨K, hK, hEq⟩ ↦ hEq ▸ (hKiff K).mp hK⟩
    rwa [e.image_symm_image L]
  refine ⟨ULift.{u} V, inferInstance, T', hT', e '' W, hWne.image e, ?_⟩
  rw [hConv, Set.avoidanceNim_congr_of_equiv T.treeVertexConvexity W e, hNim]

private lemma pathGraph4_zero_two_nim :
    Set.avoidanceNim (pathGraph 4).treeVertexConvexity {0, 2} = 3 := by
  classical
  let T := pathGraph 4
  let W : Set (Fin 4) := {0, 2}
  have hT : T.IsTree := by simp [T]
  have hW : W.Nontrivial := ⟨0, by simp [W], 2, by simp [W], by decide⟩
  have hadj01 : T.Adj 0 1 := by simp [T, pathGraph_adj]
  have hadj21 : T.Adj 2 1 := by simp [T, pathGraph_adj]
  have hc0 : T.treeVertexComponent 0 1 = ({1, 2, 3} : Set (Fin 4)) := by
    simpa [Finset.coe_insert, Finset.coe_singleton] using
      treeVertexComponent_eq_finset T 0 1 {1, 2, 3} (by decide) (by decide)
        (fun x hx ↦ by
          fin_cases x <;>
            (first | exact absurd hx (by decide) | exact Reachable.rfl |
              exact induce_step 2 (by decide) (by decide) (by decide)
                (by simp [T, pathGraph_adj]) Reachable.rfl |
              exact induce_step 2 (by decide) (by decide) (by decide)
                (by simp [T, pathGraph_adj])
                (induce_step 3 (by decide) (by decide) (by decide)
                  (by simp [T, pathGraph_adj]) Reachable.rfl)))
        (fun x hx y hadj hy0 ↦ by
          rw [pathGraph_adj] at hadj; fin_cases x <;> fin_cases y <;> simp_all)
  have hc2 : T.treeVertexComponent 2 1 = ({0, 1} : Set (Fin 4)) := by
    simpa [Finset.coe_insert, Finset.coe_singleton] using
      treeVertexComponent_eq_finset T 2 1 {0, 1} (by decide) (by decide)
        (fun x hx ↦ by
          fin_cases x <;>
            (first | exact absurd hx (by decide) | exact Reachable.rfl |
              exact induce_step 0 (by decide) (by decide) (by decide)
                (by simp [T, pathGraph_adj]) Reachable.rfl))
        (fun x hx y hadj hy2 ↦ by
          rw [pathGraph_adj] at hadj; fin_cases x <;> fin_cases y <;> simp_all)
  have hsub0 : W \ {0} ⊆ T.treeVertexComponent 0 1 := by
    rw [hc0]; exact sdiff_subset_of_mem (by decide)
  have hsub2 : W \ {2} ⊆ T.treeVertexComponent 2 1 := by
    rw [hc2]; exact sdiff_subset_of_mem (by decide)
  have hHull : Set.hullExt T.treeVertexConvexity W = ({0, 2} : Finset (Fin 4)) :=
    hullExt_eq_finset_of_mem {0, 2}
      (fun x hx ↦ by
        fin_cases x
        · exact mem_hullExt_of_adj hT (by decide) hadj01 hsub0
        · exact absurd hx (by decide)
        · exact mem_hullExt_of_adj hT (by decide) hadj21 hsub2
        · exact absurd hx (by decide))
      (by decide)
  have hV0 : vertexNontrivialShadow T W 0 = (({0} : Finset (Fin 4)) : Set (Fin 4)) := by
    rw [vertexNontrivialShadow_def, vertexNontrivialMaxSet_eq_of_adj hT hW hadj01 hsub0, hc0]
    ext x; revert x; decide
  have hV2 : vertexNontrivialShadow T W 2 = (({2, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
    rw [vertexNontrivialShadow_def, vertexNontrivialMaxSet_eq_of_adj hT hW hadj21 hsub2, hc2]
    ext x; revert x; decide
  have hSig : vertexNontrivialSignature T W = (1, 1) := by
    rw [vertexNontrivialSignature_eq_filter_card T W {0, 2} hHull.symm]
    have hp0 : pty (vertexNontrivialShadow T W 0) = 1 := by rw [hV0, pty_coe_finset]; decide
    have hp2 : pty (vertexNontrivialShadow T W 2) = 0 := by rw [hV2, pty_coe_finset]; decide
    simp only [Finset.filter_insert, Finset.filter_singleton, hp0, hp2, one_ne_zero, zero_ne_one,
      ↓reduceIte]
    decide
  have h := (prop32_avoidanceNim_nontrivial hT hW).1
  rw [pty_def, Set.ncard_univ, Nat.card_fin, hSig] at h
  exact (h (by decide)).2.2.1 ⟨rfl, by decide⟩

private lemma exists_treeVertex_witness.{u} {k : ℕ} (hk : k ∈ ({0, 1, 2, 3} : Set ℕ)) :
    ∃ (V : Type u) (_ : Finite V) (T : SimpleGraph V) (_ : T.IsTree) (W : Set V),
      W.Nonempty ∧ Set.avoidanceNim T.treeVertexConvexity W = k := by
  classical
  refine lift_treeVertex_witness.{u} ?_
  rcases hk with rfl | rfl | rfl | rfl
  · refine ⟨Fin 1, inferInstance, pathGraph 1, by simp, {0}, ⟨0, rfl⟩, ?_⟩
    have hN : (pathGraph 1).neighborSet 0 = ∅ := by
      ext v; fin_cases v; simp
    have hSig : vertexSingletonSignature (pathGraph 1) 0 = (0, 0) := by
      rw [vertexSingletonSignature_def, hN]; simp
    have h := (prop31_avoidanceNim_singleton (by simp : (pathGraph 1).IsTree) 0).1
    rw [hSig] at h
    exact h ⟨rfl, rfl⟩
  · refine ⟨Fin 2, inferInstance, pathGraph 2, by simp, {0}, ⟨0, rfl⟩, ?_⟩
    have hN : (({1} : Finset (Fin 2)) : Set (Fin 2)) = (pathGraph 2).neighborSet 0 := by
      ext v; fin_cases v <;> simp [pathGraph_adj]
    have hc : (pathGraph 2).treeVertexComponent 0 1 = (({1} : Finset (Fin 2)) : Set (Fin 2)) := by
      simpa [Finset.coe_singleton] using
        treeVertexComponent_eq_finset (pathGraph 2) 0 1 {1} (by decide) (by decide)
          (fun x hx ↦ by
            fin_cases x <;> (first | exact absurd hx (by decide) | exact Reachable.rfl))
          (fun x hx y hadj hy0 ↦ by
            rw [pathGraph_adj] at hadj; fin_cases x <;> fin_cases y <;> simp_all)
    have hSig : vertexSingletonSignature (pathGraph 2) 0 = (0, 1) := by
      rw [vertexSingletonSignature_eq_filter_card (pathGraph 2) 0 {1} hN]
      have hp : pty ((pathGraph 2).treeVertexComponent 0 1) = 1 := by
        rw [hc, pty_coe_finset]; decide
      rw [Finset.filter_singleton,
        ite_eq_right_iff.mpr (fun h ↦ by rw [hp] at h; exact absurd h (by decide)),
        Finset.filter_singleton, ite_eq_left_iff.mpr (fun h ↦ absurd hp h),
        Finset.card_empty, Finset.card_singleton]
    have h := (prop31_avoidanceNim_singleton (by simp : (pathGraph 2).IsTree) 0).2.2.1
    rw [hSig] at h
    exact h ⟨rfl, by decide⟩
  · exact ⟨Fin 3, inferInstance, pathGraph 3, by simp, {0, 1}, ⟨0, by simp⟩,
      pathGraph3_zero_one_hullExt_and_nim.2.2⟩
  · exact ⟨Fin 4, inferInstance, pathGraph 4, by simp, {0, 2}, ⟨0, by simp⟩,
      pathGraph4_zero_two_nim⟩

/-- **Corollary 33.** The spectrum of Nim-numbers of vertex-geometry avoidance games on finite
trees with nonempty target set `W` is `{0, 1, 2, 3}`. -/
theorem cor33_treeVertex_spectrum.{u} :
    {k : ℕ | ∃ (V : Type u) (_ : Finite V) (T : SimpleGraph V) (_ : T.IsTree) (W : Set V),
      W.Nonempty ∧ Set.avoidanceNim T.treeVertexConvexity W = k} = {0, 1, 2, 3} := by
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun hk ↦ exists_treeVertex_witness.{u} hk⟩
  rintro ⟨V, _, T, hT, W, _, rfl⟩
  have hle := avoidanceNim_treeVertexConvexity_le_three hT W
  omega

private lemma xor_le_three {a b : ℕ} (ha : a ≤ 3) (hb : b ≤ 3) : a ^^^ b ≤ 3 := by
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl | rfl <;>
    decide

private lemma foldr_xor_le_three :
    ∀ (l : List ℕ), (∀ x ∈ l, x ≤ 3) → l.foldr (· ^^^ ·) 0 ≤ 3
  | [], _ => by decide
  | x :: xs, hl => by
    simp only [List.foldr_cons]
    exact xor_le_three (hl x List.mem_cons_self)
      (foldr_xor_le_three xs fun y hy ↦ hl y (List.mem_cons_of_mem x hy))

/-- **Theorem 34 (two-game `cartSum`).** The spectrum of Nim-numbers of two-game disjunctive sums
(`Digraph.cartSum`) of vertex-geometry avoidance games on finite trees with nonempty target sets
is `{0, 1, 2, 3}`. -/
theorem thm34_treeVertex_cartSum_spectrum.{u, v} :
    {k : ℕ | ∃ (V₁ : Type u) (V₂ : Type v) (_ : Finite V₁) (_ : Finite V₂)
      (T₁ : SimpleGraph V₁) (T₂ : SimpleGraph V₂) (_ : T₁.IsTree) (_ : T₂.IsTree)
      (W₁ : Set V₁) (W₂ : Set V₂),
      W₁.Nonempty ∧ W₂.Nonempty ∧
      ((Set.avoidanceDigraph T₁.treeVertexConvexity W₁).cartSum
          (Set.avoidanceDigraph T₂.treeVertexConvexity W₂)).grundy
        (Digraph.cartSum_wellFounded_flip
          (Set.wellFounded_flip_avoidanceDigraph T₁.treeVertexConvexity W₁)
          (Set.wellFounded_flip_avoidanceDigraph T₂.treeVertexConvexity W₂))
        ((Set.isOutLocallyFinite_avoidanceDigraph T₁.treeVertexConvexity W₁).cartSum
          (Set.isOutLocallyFinite_avoidanceDigraph T₂.treeVertexConvexity W₂))
        (∅, ∅) = k} = {0, 1, 2, 3} := by
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun hk ↦ ?_⟩
  · rintro ⟨V₁, V₂, _, _, T₁, T₂, hT₁, hT₂, W₁, W₂, _, _, rfl⟩
    rw [avoidance_bouton_xor]
    have hle := xor_le_three (avoidanceNim_treeVertexConvexity_le_three hT₁ W₁)
      (avoidanceNim_treeVertexConvexity_le_three hT₂ W₂)
    omega
  · obtain ⟨V₁, hfin₁, T₁, hT₁, W₁, hW₁, hNim₁⟩ := exists_treeVertex_witness.{u} (Or.inl rfl)
    obtain ⟨V₂, hfin₂, T₂, hT₂, W₂, hW₂, hNim₂⟩ := exists_treeVertex_witness.{v} hk
    refine ⟨V₁, V₂, hfin₁, hfin₂, T₁, T₂, hT₁, hT₂, W₁, W₂, hW₁, hW₂, ?_⟩
    rw [avoidance_bouton_xor, hNim₁, hNim₂, Nat.zero_xor]

/-- **Theorem 34 (arbitrary nonempty finite iterated `cartSum`).** The spectrum of Nim-numbers of
arbitrary nonempty finite disjunctive sums (`iterCartSumNim`) of vertex-geometry avoidance games on
finite trees with nonempty target sets is `{0, 1, 2, 3}`. -/
theorem thm34_treeVertex_iterCartSum_spectrum.{u} :
    {k : ℕ | ∃ (n : ℕ) (V : Fin (n + 1) → Type u) (_ : ∀ i, Finite (V i))
      (T : ∀ i, SimpleGraph (V i)) (_ : ∀ i, (T i).IsTree) (W : ∀ i, Set (V i)),
      (∀ i, (W i).Nonempty) ∧
      iterCartSumNim (fun i ↦ (T i).treeVertexConvexity) W = k} = {0, 1, 2, 3} := by
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun hk ↦ ?_⟩
  · rintro ⟨n, V, hfin, T, hT, W, _, rfl⟩
    rw [iterCartSumNim_eq_foldr_xor]
    have hle : (List.ofFn fun i ↦ @Set.avoidanceNim (V i) (hfin i)
        (T i).treeVertexConvexity (W i)).foldr (· ^^^ ·) 0 ≤ 3 := by
      refine foldr_xor_le_three _ fun x hx ↦ ?_
      rw [List.mem_ofFn] at hx
      rcases hx with ⟨i, rfl⟩
      have := hfin i
      exact avoidanceNim_treeVertexConvexity_le_three (hT i) (W i)
    omega
  · obtain ⟨V, hfin, T, hT, W, hW, hNim⟩ := exists_treeVertex_witness.{u} hk
    refine ⟨0, fun _ ↦ V, fun _ ↦ hfin, fun _ ↦ T, fun _ ↦ hT, fun _ ↦ W, fun _ ↦ hW, ?_⟩
    rw [iterCartSumNim_zero]
    simpa using hNim

end SpectrumAndSums

end Papers.arxiv_2512_06267

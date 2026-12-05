module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtás, Pakanun Dokyeesun, Sandi
   Klavžar, Miloš Stojaković, "Criticality for Maker-Breaker domination games with
   predomination", arXiv:2503.11907v1, https://arxiv.org/abs/2503.11907. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Papers.arxiv_2503_11907.CriticalTrees

/-!
# Linear-Time Recognition of MBD Critical Predominated Trees

Formalization of Algorithm 1 (`\label{alg:trees}`) and Theorem 4.9
(`\label{thm:critical-tree-linear}`) from Section 4.2 of `arXiv:2503.11907v1` (*Criticality for
Maker-Breaker domination games with predomination* by Csilla Bujtás, Pakanun Dokyeesun, Sandi
Klavžar, and Miloš Stojaković), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2503.11907».substructureCandidateVerts`,
  `Papers.«arxiv-2503.11907».substructureCandidateGraph`,
  `Papers.«arxiv-2503.11907».TreeCriticalAlgCondition`,
  `Papers.«arxiv-2503.11907».isMBDCritical_tree_iff_algCondition`: Algorithm 1.
- `Papers.«arxiv-2503.11907».connected_iff_card_edgeFinset_add_one_eq`: forest Euler relation.
- `Papers.«arxiv-2503.11907».IsTreeAdjList`, `Papers.«arxiv-2503.11907».checkTreeCriticalAlg`,
  `Papers.«arxiv-2503.11907».checkTreeCriticalAlg_correct`,
  `Papers.«arxiv-2503.11907».checkTreeCriticalAlg_steps_le`: linear-time algorithm
  (`≤ 6 * n + 2` steps) and correctness (Theorem 4.9, `\label{thm:critical-tree-linear}`).
- `Papers.«arxiv-2503.11907».checkTreeCriticalAlg_pathGraph_three`,
  `Papers.«arxiv-2503.11907».checkTreeCriticalAlg_pathGraph_two_empty`: concrete witnesses.

## Source correspondence

- `main.tex` (`arXiv:2503.11907v1`):
  Algorithm 1 (`main.tex:702-721`), Theorem 4.9 (`main.tex:693-730`).
-/

public section

namespace Papers.arxiv_2503_11907

open SimpleGraph

/-! ### 1. Graph-Level Algorithm 1 (`alg:trees`) -/

section GraphAlgorithm
variable {V : Type*}

/-- The candidate vertex set `⋃ x ∈ Dᶜ, T.closedNeighborSet x` (`V(T')` in Algorithm 1). -/
def substructureCandidateVerts (T : SimpleGraph V) (D : Set V) : Set V :=
  ⋃ x ∈ Dᶜ, T.closedNeighborSet x

lemma substructureCandidateVerts_def (T : SimpleGraph V) (D : Set V) :
    substructureCandidateVerts T D = ⋃ x ∈ Dᶜ, T.closedNeighborSet x := by rfl

@[simp, grind =] theorem mem_substructureCandidateVerts_iff {T : SimpleGraph V} {D : Set V}
    {v : V} : v ∈ substructureCandidateVerts T D ↔ ∃ x ∉ D, v ∈ T.closedNeighborSet x := by
  simp [substructureCandidateVerts]

/-- The induced candidate graph `T' = T[⋃_{x ∈ V(T) \ D} N_T[x]]` in Algorithm 1. -/
def substructureCandidateGraph (T : SimpleGraph V) (D : Set V) :
    SimpleGraph (substructureCandidateVerts T D) :=
  T.induce (substructureCandidateVerts T D)

lemma substructureCandidateGraph_def (T : SimpleGraph V) (D : Set V) :
    substructureCandidateGraph T D = T.induce (substructureCandidateVerts T D) := by rfl

@[simp] theorem substructureCandidateGraph_adj {T : SimpleGraph V} {D : Set V}
    {u v : substructureCandidateVerts T D} :
    (substructureCandidateGraph T D).Adj u v ↔ T.Adj u.1 v.1 := by rfl

/-- Algorithm 1 acceptance predicate on `(T, D)`: `T'` is connected, bipartite with parts
`{v | v.1 ∉ D}` and `{v | v.1 ∈ D}`, and every `y ∈ V(T') ∩ D` has degree `2` in `T'`. -/
def TreeCriticalAlgCondition (T : SimpleGraph V) (D : Set V) : Prop :=
  (substructureCandidateGraph T D).Connected ∧
    (substructureCandidateGraph T D).IsBipartiteWith {v | v.1 ∉ D} {v | v.1 ∈ D} ∧
    ∀ y : substructureCandidateVerts T D,
      y.1 ∈ D → ((substructureCandidateGraph T D).neighborSet y).ncard = 2

lemma treeCriticalAlgCondition_def (T : SimpleGraph V) (D : Set V) :
    TreeCriticalAlgCondition T D ↔ (substructureCandidateGraph T D).Connected ∧
      (substructureCandidateGraph T D).IsBipartiteWith {v | v.1 ∉ D} {v | v.1 ∈ D} ∧
      ∀ y : substructureCandidateVerts T D,
        y.1 ∈ D → ((substructureCandidateGraph T D).neighborSet y).ncard = 2 := by rfl

@[simp, grind =] theorem treeCriticalAlgCondition_iff {T : SimpleGraph V} {D : Set V} :
    TreeCriticalAlgCondition T D ↔ (substructureCandidateGraph T D).Connected ∧
      (substructureCandidateGraph T D).IsBipartiteWith {v | v.1 ∉ D} {v | v.1 ∈ D} ∧
      ∀ y : substructureCandidateVerts T D,
        y.1 ∈ D → ((substructureCandidateGraph T D).neighborSet y).ncard = 2 := by rfl

/-- Equivalence between `TreeCriticalAlgCondition` and the bipartition-search phrasing in
Algorithm 1 (`main.tex:707-717`). -/
theorem treeCriticalAlgCondition_iff_exists_bipartition {T : SimpleGraph V} {D : Set V} :
    TreeCriticalAlgCondition T D ↔
      (substructureCandidateGraph T D).Connected ∧
        ∃ V₀ V₁ : Set (substructureCandidateVerts T D),
          (substructureCandidateGraph T D).IsBipartiteWith V₀ V₁ ∧ V₀ ∪ V₁ = Set.univ ∧
          (({v | v.1 ∉ D} = V₀ ∧
            ∀ y ∈ V₁, ((substructureCandidateGraph T D).neighborSet y).ncard = 2) ∨
          ({v | v.1 ∉ D} = V₁ ∧
            ∀ y ∈ V₀, ((substructureCandidateGraph T D).neighborSet y).ncard = 2)) := by
  rw [treeCriticalAlgCondition_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hBip, hDeg⟩ ↦ ?_, fun ⟨V₀, V₁, hBip, hU, hCases⟩ ↦ ?_⟩
  · refine ⟨{v | v.1 ∉ D}, {v | v.1 ∈ D}, hBip, ?_, Or.inl ⟨rfl, hDeg⟩⟩
    ext v; simp [em']
  · have hCompl₀ : V₀ᶜ = V₁ := by
      ext v
      have hv : v ∈ V₀ ∨ v ∈ V₁ := by simp [← Set.mem_union, hU]
      rcases hv with h0 | h1
      · exact iff_of_false (not_not.mpr h0) (fun h1 ↦ Set.disjoint_left.mp hBip.1 h0 h1)
      · exact iff_of_true (fun h0 ↦ Set.disjoint_left.mp hBip.1 h0 h1) h1
    rcases hCases with ⟨hEq, hDeg⟩ | ⟨hEq, hDeg⟩
    · have hD : ({v : substructureCandidateVerts T D | v.1 ∈ D}) = V₁ := by
        rw [← hCompl₀, ← hEq]; ext v; simp
      exact ⟨hD ▸ hEq ▸ hBip, fun y hy ↦ hDeg y (hD ▸ hy)⟩
    · have hD : ({v : substructureCandidateVerts T D | v.1 ∈ D}) = V₀ := by
        rw [← compl_compl V₀, hCompl₀, ← hEq]; ext v; simp
      exact ⟨hD ▸ hEq ▸ isBipartiteWith_comm.mp hBip, fun y hy ↦ hDeg y (hD ▸ hy)⟩

private lemma reachable_of_subdivideGraph_walk {U : Type*} {G : SimpleGraph U} :
    ∀ k : ℕ, ∀ {x y : U ⊕ G.edgeSet} (r : (subdivideGraph G).Walk x y), r.length = k →
      ∀ u v : U, x = .inl u → y = .inl v → G.Reachable u v := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x y r hk u v hx hy
    subst hx; subst hy
    cases r with
    | nil => exact Reachable.refl _
    | @cons _ z _ hxz r' =>
      rcases z with w | ⟨s, hs⟩
      · exact False.elim (subdivideGraph_adj_inl_inl G u w hxz)
      · cases r' with
        | @cons _ w' _ hzw r'' =>
          rcases w' with w | e'
          · have hReach : G.Reachable u w := by
              induction s using Sym2.ind with | _ p q =>
                have hpq : G.Adj p q := G.mem_edgeSet.mp hs
                have huMem := (subdivideGraph_adj_inl_inr G u ⟨s(p, q), hs⟩).mp hxz
                have hwMem := (subdivideGraph_adj_inr_inl G ⟨s(p, q), hs⟩ w).mp hzw
                rw [Sym2.mem_iff] at huMem hwMem
                rcases huMem with rfl | rfl <;> rcases hwMem with rfl | rfl <;>
                  first | exact Reachable.refl _ | exact hpq.reachable | exact hpq.symm.reachable
            have hlt : r''.length < k := by simp only [Walk.length_cons] at hk; omega
            exact hReach.trans (ih r''.length hlt r'' rfl w v rfl rfl)
          · exact False.elim (subdivideGraph_adj_inr_inr G ⟨s, hs⟩ e' hzw)

private lemma isTree_of_isTree_subdivideGraph {U : Type*} {G : SimpleGraph U}
    (hSub : (subdivideGraph G).IsTree) (hne : Nonempty U) : G.IsTree := by
  refine ⟨⟨fun a b ↦ ?_⟩, isAcyclic_iff_forall_adj_isBridge.mpr fun a b hab ↦ ?_⟩
  · obtain ⟨q⟩ := hSub.connected (.inl a) (.inl b)
    exact reachable_of_subdivideGraph_walk q.length q rfl a b rfl rfl
  · rw [isBridge_iff]
    let e₀ : G.edgeSet := ⟨s(a, b), G.mem_edgeSet.mpr hab⟩
    have hBridge := isAcyclic_iff_forall_adj_isBridge.mp hSub.isAcyclic
      ((subdivideGraph_adj_inl_inr G a e₀).mpr (Sym2.mem_mk_left a b))
    rw [isBridge_iff] at hBridge
    rintro ⟨p⟩
    have hLift : ∀ {x y : U} (r : (G.deleteEdges {s(a, b)}).Walk x y),
        ((subdivideGraph G).deleteEdges {s(Sum.inl a, Sum.inr e₀)}).Reachable
          (.inl x) (.inl y) := by
      intro x y r; induction r with
      | nil => exact Reachable.refl _
      | @cons x z y hxz _ ih =>
        rw [deleteEdges_adj, Set.mem_singleton_iff] at hxz
        let exz : G.edgeSet := ⟨s(x, z), G.mem_edgeSet.mpr hxz.1⟩
        have hNotEq : ∀ u : U, s(Sum.inl u, Sum.inr exz) ≠ s(Sum.inl a, Sum.inr e₀) := by
          intro u hP; rw [Sym2.eq_iff] at hP
          rcases hP with ⟨_, h⟩ | ⟨h, _⟩ <;>
            [exact hxz.2 (congrArg Subtype.val (Sum.inr.inj h)); cases h]
        have h1 : ((subdivideGraph G).deleteEdges {s(Sum.inl a, Sum.inr e₀)}).Adj
            (.inl x) (.inr exz) :=
          deleteEdges_adj.mpr ⟨(subdivideGraph_adj_inl_inr G x exz).mpr (Sym2.mem_mk_left x z),
            by simpa [Set.mem_singleton_iff] using hNotEq x⟩
        have h2 : ((subdivideGraph G).deleteEdges {s(Sum.inl a, Sum.inr e₀)}).Adj
            (.inr exz) (.inl z) :=
          deleteEdges_adj.mpr ⟨(subdivideGraph_adj_inr_inl G exz z).mpr (Sym2.mem_mk_right x z),
            by simpa [Set.mem_singleton_iff, Sym2.eq_swap] using hNotEq z⟩
        exact (h1.reachable.trans h2.reachable).trans ih
    have hStep : ((subdivideGraph G).deleteEdges {s(Sum.inl a, Sum.inr e₀)}).Adj
        (.inl b) (.inr e₀) := by
      rw [deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨(subdivideGraph_adj_inl_inr G b e₀).mpr (Sym2.mem_mk_right a b), fun hP ↦ ?_⟩
      rw [Sym2.eq_iff] at hP
      rcases hP with ⟨hEq, _⟩ | ⟨hEq, _⟩ <;> [exact hab.ne (Sum.inl.inj hEq).symm; cases hEq]
    exact hBridge ((hLift p).trans hStep.reachable)

private lemma not_four_cycle_of_isAcyclic {U : Type*} {G : SimpleGraph U} (hG : G.IsAcyclic)
    {a b y₁ y₂ : U} (hab : a ≠ b) (hy : y₁ ≠ y₂) (hDisj : y₁ ≠ a ∧ y₁ ≠ b ∧ y₂ ≠ a ∧ y₂ ≠ b)
    (ha₁ : G.Adj a y₁) (hb₁ : G.Adj y₁ b) (ha₂ : G.Adj a y₂) (hb₂ : G.Adj y₂ b) : False := by
  let p : G.Walk a a :=
    Walk.cons ha₁ (Walk.cons hb₁ (Walk.cons hb₂.symm (Walk.cons ha₂.symm Walk.nil)))
  rcases hDisj with ⟨hy₁a, hy₁b, hy₂a, hy₂b⟩
  have hc : p.IsCycle := by
    refine ⟨⟨⟨?_⟩, by simp [p]⟩, ?_⟩
    · simp only [p, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, Sym2.eq_iff, List.nodup_nil, and_true, eq_false hab, eq_false hab.symm,
        eq_false hy, eq_false hy₁a, eq_false hy₁a.symm, eq_false hy₁b, eq_false hy₂a,
        eq_false hy₂a.symm, eq_false hy₂b.symm, and_self, or_self, and_false, not_false_eq_true]
    · simp only [p, Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, List.nodup_nil, and_true, eq_false hy₁b, eq_false hy,
        eq_false hy₁a, eq_false hy₂b.symm, eq_false hab.symm, eq_false hy₂a, or_self,
        not_false_eq_true]
  exact hG _ hc

/-- **Algorithm 1 correctness (`alg:trees`)**: On a finite predominated tree `(T, D)`, `(T, D)` is
MBD critical if and only if `TreeCriticalAlgCondition T D` holds. -/
theorem isMBDCritical_tree_iff_algCondition [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {D : Set V} : IsMBDCritical T D ↔ TreeCriticalAlgCondition T D := by
  classical
  constructor
  · intro hCrit
    obtain ⟨F, X, hF, rfl⟩ := (isMBDCritical_tree_iff hT).mp hCrit
    have hVerts : F.verts = substructureCandidateVerts T Xᶜ := by
      rw [hF.verts_eq_biUnion_closedNeighborSet, substructureCandidateVerts_def, compl_compl]
    let e : F.coe ≃g substructureCandidateGraph T Xᶜ :=
      { toEquiv :=
          { toFun := fun u ↦ ⟨u.1, hVerts ▸ u.2⟩
            invFun := fun v ↦ ⟨v.1, hVerts.symm ▸ v.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        map_rel_iff' := fun {a b} ↦
          ⟨fun (hadj : T.Adj a.1 b.1) ↦ subgraph_adj_of_connected_of_isAcyclic hT.isAcyclic
            ⟨hF.isTree.connected⟩ a.2 b.2 hadj, fun hadj ↦ hadj.adj_sub⟩ }
    obtain ⟨_, hBip, hDeg2⟩ :=
      (isTreeSubstructure_iff.mp hF).2.1.nonempty_and_bipartite_and_deg_two
    refine ⟨e.connected_iff.mp hF.isTree.connected, ⟨Set.disjoint_left.mpr fun _ h1 h2 ↦ h1 h2,
      fun u v huv ↦ ?_⟩, fun y hy ↦ ?_⟩
    · rcases hBip.2 (e.symm.map_rel_iff.mpr huv) with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Or.inl ⟨not_not.mpr hu, hv⟩
      · exact Or.inr ⟨hu, not_not.mpr hv⟩
    · have hImg : (substructureCandidateGraph T Xᶜ).neighborSet y =
          e '' F.coe.neighborSet (e.symm y) := by
        ext z; simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
        exact ⟨fun hz ↦ ⟨e.symm z, by simpa using e.symm.map_rel_iff.mpr hz, by simp⟩,
          fun ⟨w, hw, hEq⟩ ↦ hEq ▸ by simpa using e.map_rel_iff.mpr hw⟩
      rw [hImg, Set.ncard_image_of_injective _ e.injective]
      exact hDeg2 (e.symm y) (fun h ↦ hy h)
  · rintro ⟨hConn, hBip, hDeg2⟩
    let V' := substructureCandidateVerts T D
    let T' := substructureCandidateGraph T D
    let X' : Set V' := {v | v.1 ∉ D}
    have hT' : T'.IsTree := ⟨hConn, hT.isAcyclic.induce V'⟩
    let T₀ : SimpleGraph X' :=
      { Adj := fun a b ↦ a ≠ b ∧ ∃ y : V', y.1 ∈ D ∧ T'.Adj a.1 y ∧ T'.Adj y b.1
        symm := ⟨fun _ _ ⟨hne, y, hy, hay, hyb⟩ ↦ ⟨hne.symm, y, hy, hyb.symm, hay.symm⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
    have hWhitePair : ∀ y : V', y.1 ∈ D →
        ∃ a b : X', a ≠ b ∧ T'.neighborSet y = {a.1, b.1} := by
      intro y hyD
      obtain ⟨a, b, hab, hN⟩ := Set.ncard_eq_two.mp (hDeg2 y hyD)
      have haN : T'.Adj a y := (show a ∈ T'.neighborSet y by rw [hN]; simp).symm
      have hbN : T'.Adj b y := (show b ∈ T'.neighborSet y by rw [hN]; simp).symm
      exact ⟨⟨a, (hBip.2 haN).elim And.left (fun h ↦ absurd hyD h.2)⟩,
        ⟨b, (hBip.2 hbN).elim And.left (fun h ↦ absurd hyD h.2)⟩,
        fun hEq ↦ hab (congrArg Subtype.val hEq), hN⟩
    let wa : ∀ y : V', y.1 ∈ D → X' := fun y hy ↦ (hWhitePair y hy).choose
    let wb : ∀ y : V', y.1 ∈ D → X' := fun y hy ↦ (hWhitePair y hy).choose_spec.choose
    have hwa_ne : ∀ y (hy : y.1 ∈ D), wa y hy ≠ wb y hy := fun y hy ↦
      (hWhitePair y hy).choose_spec.choose_spec.1
    have hw_N : ∀ y (hy : y.1 ∈ D), T'.neighborSet y = {(wa y hy).1, (wb y hy).1} := fun y hy ↦
      (hWhitePair y hy).choose_spec.choose_spec.2
    have hwa_adj : ∀ y (hy : y.1 ∈ D), T'.Adj (wa y hy).1 y := fun y hy ↦
      (show (wa y hy).1 ∈ T'.neighborSet y by rw [hw_N y hy]; simp).symm
    have hwb_adj : ∀ y (hy : y.1 ∈ D), T'.Adj (wb y hy).1 y := fun y hy ↦
      (show (wb y hy).1 ∈ T'.neighborSet y by rw [hw_N y hy]; simp).symm
    let edgeOfWhite : {y : V' // y.1 ∈ D} → T₀.edgeSet := fun ⟨y, hy⟩ ↦
      ⟨s(wa y hy, wb y hy),
        T₀.mem_edgeSet.mpr ⟨hwa_ne y hy, y, hy, hwa_adj y hy, (hwb_adj y hy).symm⟩⟩
    have hBij : Function.Bijective edgeOfWhite := by
      constructor
      · rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ hEq
        by_contra hne
        have hne' : y₁ ≠ y₂ := fun h ↦ hne (Subtype.ext h)
        have hSym : s(wa y₁ hy₁, wb y₁ hy₁) = s(wa y₂ hy₂, wb y₂ hy₂) := congrArg Subtype.val hEq
        have hDisj : y₁ ≠ (wa y₁ hy₁).1 ∧ y₁ ≠ (wb y₁ hy₁).1 ∧
            y₂ ≠ (wa y₁ hy₁).1 ∧ y₂ ≠ (wb y₁ hy₁).1 :=
          ⟨fun h ↦ (wa y₁ hy₁).2 (h ▸ hy₁), fun h ↦ (wb y₁ hy₁).2 (h ▸ hy₁),
           fun h ↦ (wa y₁ hy₁).2 (h ▸ hy₂), fun h ↦ (wb y₁ hy₁).2 (h ▸ hy₂)⟩
        have hneV : (wa y₁ hy₁).1 ≠ (wb y₁ hy₁).1 := fun h ↦ hwa_ne y₁ hy₁ (Subtype.ext h)
        rw [Sym2.eq_iff] at hSym
        rcases hSym with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact not_four_cycle_of_isAcyclic hT'.isAcyclic hneV hne' hDisj (hwa_adj y₁ hy₁)
            (hwb_adj y₁ hy₁).symm (ha ▸ hwa_adj y₂ hy₂) (hb ▸ (hwb_adj y₂ hy₂).symm)
        · exact not_four_cycle_of_isAcyclic hT'.isAcyclic hneV hne' hDisj (hwa_adj y₁ hy₁)
            (hwb_adj y₁ hy₁).symm (ha ▸ hwb_adj y₂ hy₂) (hb ▸ (hwa_adj y₂ hy₂).symm)
      · rintro ⟨s, hs⟩
        induction s using Sym2.ind with | _ a b =>
          obtain ⟨hab, y, hyD, hay, hyb⟩ := T₀.mem_edgeSet.mp hs
          refine ⟨⟨y, hyD⟩, Subtype.ext ?_⟩
          change s(wa y hyD, wb y hyD) = s(a, b)
          have hSub : ({a.1, b.1} : Set V') ⊆ T'.neighborSet y := by
            rintro z (rfl | rfl) <;> [exact hay.symm; exact hyb]
          have hEqSet : ({a.1, b.1} : Set V') = {(wa y hyD).1, (wb y hyD).1} := by
            rw [← hw_N y hyD]
            exact Set.eq_of_subset_of_ncard_le hSub
              (by rw [hDeg2 y hyD, Set.ncard_pair (fun h ↦ hab (Subtype.ext h))]) (Set.toFinite _)
          have hMem₁ : (wa y hyD).1 ∈ ({a.1, b.1} : Set V') := by rw [hEqSet]; simp
          have hMem₂ : (wb y hyD).1 ∈ ({a.1, b.1} : Set V') := by rw [hEqSet]; simp
          rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hMem₁ hMem₂
          have hneP : (wa y hyD).1 ≠ (wb y hyD).1 := fun h ↦ hwa_ne y hyD (Subtype.ext h)
          rcases hMem₁ with h1 | h1 <;> rcases hMem₂ with h2 | h2
          · exact False.elim (hneP (h1.trans h2.symm))
          · exact congrArg₂ (fun x z ↦ s(x, z)) (Subtype.ext h1) (Subtype.ext h2)
          · rw [Sym2.eq_swap]
            exact congrArg₂ (fun x z ↦ s(x, z)) (Subtype.ext h2) (Subtype.ext h1)
          · exact False.elim (hneP (h1.trans h2.symm))
    let whiteEquiv : {y : V' // y.1 ∈ D} ≃ T₀.edgeSet := Equiv.ofBijective edgeOfWhite hBij
    let eqv : X' ⊕ T₀.edgeSet ≃ V' :=
      { toFun := Sum.elim Subtype.val (fun e ↦ (whiteEquiv.symm e).1)
        invFun := fun v ↦ if hv : v.1 ∈ D then .inr (whiteEquiv ⟨v, hv⟩) else .inl ⟨v, hv⟩
        left_inv := by
          rintro (x | e) <;> dsimp
          · split_ifs with hx <;> [exact False.elim (x.2 hx); rfl]
          · split_ifs with h <;> [simp; exact False.elim (h (whiteEquiv.symm e).2)]
        right_inv := fun v ↦ by by_cases hv : v.1 ∈ D <;> simp [hv] }
    have hMemWhite : ∀ (e : T₀.edgeSet) (x : X'),
        x ∈ (e : Sym2 X') ↔ T'.Adj x.1 (whiteEquiv.symm e).1 := by
      intro e x; obtain ⟨⟨y, hyD⟩, rfl⟩ := whiteEquiv.surjective e
      rw [whiteEquiv.symm_apply_apply]; change x ∈ s(wa y hyD, wb y hyD) ↔ T'.Adj x.1 y
      rw [Sym2.mem_iff]; constructor
      · rintro (rfl | rfl) <;> [exact hwa_adj y hyD; exact hwb_adj y hyD]
      · intro hadj; have hm : x.1 ∈ T'.neighborSet y := hadj.symm
        rw [hw_N y hyD, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
        rcases hm with h1 | h2 <;> [exact Or.inl (Subtype.ext h1); exact Or.inr (Subtype.ext h2)]
    let eIso : subdivideGraph T₀ ≃g T' :=
      { toEquiv := eqv
        map_rel_iff' := fun {a b} ↦ by
          rcases a with x | e <;> rcases b with x' | e' <;> dsimp [eqv, Sum.elim]
          · rw [eq_false (subdivideGraph_adj_inl_inl T₀ x x'), iff_false]; intro hadj
            rcases hBip.2 hadj with ⟨_, hx'⟩ | ⟨hx, _⟩ <;> [exact x'.2 hx'; exact x.2 hx]
          · simpa [subdivideGraph_adj_inl_inr] using (hMemWhite e' x).symm
          · rw [subdivideGraph_adj_inr_inl, T'.adj_comm]; exact (hMemWhite e x').symm
          · rw [eq_false (subdivideGraph_adj_inr_inr T₀ e e'), iff_false]
            intro hadj; rcases hBip.2 hadj with ⟨h1, _⟩ | ⟨_, h2⟩ <;>
              [exact h1 (whiteEquiv.symm e).2; exact h2 (whiteEquiv.symm e').2] }
    have hNeX' : Nonempty X' := by
      obtain ⟨v₀⟩ := hConn.nonempty
      by_cases hv₀ : v₀.1 ∈ D <;> [exact ⟨wa v₀ hv₀⟩; exact ⟨⟨v₀, hv₀⟩⟩]
    have hInS : InClassS T' X' := by
      refine inClassS_iff_exists_tree.mpr ⟨X', T₀, eIso,
        isTree_of_isTree_subdivideGraph (eIso.symm.isTree_iff.mp hT') hNeX', ?_⟩
      ext v; simp only [Set.mem_image, subdivideBlackSet_def, Set.mem_range]
      exact ⟨by rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact x.2,
        fun hvX ↦ ⟨.inl ⟨v, hvX⟩, ⟨⟨v, hvX⟩, rfl⟩, rfl⟩⟩
    let F : T.Subgraph :=
      { verts := V', Adj := fun u v ↦ u ∈ V' ∧ v ∈ V' ∧ T.Adj u v, adj_sub := fun h ↦ h.2.2,
        edge_vert := fun h ↦ h.1, symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩ }
    let eF : F.coe ≃g T' :=
      { toEquiv := Equiv.refl _
        map_rel_iff' := fun {a b} ↦ by
          simp only [T', Subgraph.coe_adj, substructureCandidateGraph_adj, Equiv.refl_apply]
          exact ⟨fun h ↦ ⟨a.2, b.2, h⟩, fun h ↦ h.2.2⟩ }
    have hImgF : eF '' {u : F.verts | u.1 ∈ Dᶜ} = X' := by ext v; simp [eF, X']; rfl
    refine (isMBDCritical_tree_iff hT).mpr ⟨F, Dᶜ, ?_, (compl_compl D).symm⟩
    rw [isTreeSubstructure_iff]
    refine ⟨fun x hx ↦ mem_substructureCandidateVerts_iff.mpr
        ⟨x, hx, T.self_mem_closedNeighborSet x⟩,
      (inClassS_iso_iff eF _).mp (hImgF ▸ hInS), fun v hv ↦ ?_⟩
    have hEq : T.neighborSet v = F.neighborSet v := by
      ext w; simp only [SimpleGraph.mem_neighborSet, SimpleGraph.Subgraph.mem_neighborSet]
      exact ⟨fun hadj ↦ ⟨mem_substructureCandidateVerts_iff.mpr
        ⟨v, hv, T.self_mem_closedNeighborSet v⟩,
        mem_substructureCandidateVerts_iff.mpr ⟨v, hv, Or.inr hadj⟩, hadj⟩, fun h ↦ h.2.2⟩
    rw [hEq]

end GraphAlgorithm

/-! ### 2. Forest Euler Relation and Linear-Time Algorithm (`thm:critical-tree-linear`) -/

section LinearTimeAlgorithm

/-- Euler relation for finite acyclic graphs: a finite forest `G` is connected if and only if
`G.edgeFinset.card + 1 = Fintype.card W`. -/
theorem connected_iff_card_edgeFinset_add_one_eq {W : Type*} [Fintype W]
    {G : SimpleGraph W} [DecidableRel G.Adj] (hG : G.IsAcyclic) :
    G.Connected ↔ G.edgeFinset.card + 1 = Fintype.card W := by
  classical
  have hTree : G.IsTree ↔ G.Connected := ⟨fun h ↦ h.connected, fun h ↦ ⟨h, hG⟩⟩
  rw [← hTree, SimpleGraph.isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card,
    ← G.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hG, h⟩⟩

/-- Adjacency-array representation of a graph `T` on `Fin n`: `adj.size = n` and each `adj[v]!`
lists the neighbors of `v` without duplicates. -/
def IsTreeAdjList {n : ℕ} (T : SimpleGraph (Fin n)) (adj : Array (Array (Fin n))) : Prop :=
  adj.size = n ∧
    ∀ v : Fin n, (adj[v]!).toList.Nodup ∧ ∀ w : Fin n, w ∈ (adj[v]!).toList ↔ T.Adj v w

lemma isTreeAdjList_def {n : ℕ} (T : SimpleGraph (Fin n)) (adj : Array (Array (Fin n))) :
    IsTreeAdjList T adj ↔ adj.size = n ∧
      ∀ v : Fin n, (adj[v]!).toList.Nodup ∧ ∀ w : Fin n, w ∈ (adj[v]!).toList ↔ T.Adj v w := by
  rfl

@[simp] theorem isTreeAdjList_iff {n : ℕ} {T : SimpleGraph (Fin n)}
    {adj : Array (Array (Fin n))} : IsTreeAdjList T adj ↔ adj.size = n ∧
      ∀ v : Fin n, (adj[v]!).toList.Nodup ∧ ∀ w : Fin n, w ∈ (adj[v]!).toList ↔ T.Adj v w := by
  rfl

private lemma array_set!_size {α : Type*} (xs : Array α) (i : ℕ) (x : α) :
    (xs.set! i x).size = xs.size := by
  rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]

private lemma array_getElem!_set! {α : Type*} [Inhabited α] (xs : Array α) {i j : ℕ}
    (x : α) (hj : j < xs.size) : (xs.set! i x)[j]! = if i = j then x else xs[j]! := by
  rw [Array.set!_eq_setIfInBounds,
    getElem!_pos _ j (by simpa [Array.size_setIfInBounds] using hj),
    Array.getElem_setIfInBounds hj, getElem!_pos xs j hj]

private def markNeighbors {n : ℕ} (xs : Array (Fin n)) (st : Array Bool × ℕ) :
    Array Bool × ℕ :=
  xs.foldl (fun p w ↦ (p.1.set! w.1 true, p.2 + 1)) st

private lemma markNeighbors_spec {n : ℕ} (xs : Array (Fin n)) (acc : Array Bool)
    (hSz : acc.size = n) (s : ℕ) :
    (markNeighbors xs (acc, s)).1.size = n ∧ (markNeighbors xs (acc, s)).2 = s + xs.size ∧
      ∀ v : Fin n, (markNeighbors xs (acc, s)).1[v.1]! = true ↔
        acc[v.1]! = true ∨ v ∈ xs.toList := by
  rw [markNeighbors, ← Array.foldl_toList, ← Array.length_toList (xs := xs)]
  suffices ∀ (l : List (Fin n)) (a : Array Bool) (k : ℕ), a.size = n →
      let res := l.foldl (fun p w ↦ (p.1.set! w.1 true, p.2 + 1)) (a, k)
      res.1.size = n ∧ res.2 = k + l.length ∧
        ∀ v : Fin n, res.1[v.1]! = true ↔ a[v.1]! = true ∨ v ∈ l from this xs.toList acc s hSz
  intro l; induction l with
  | nil => intro a k ha; simp [ha]
  | cons w l' ih =>
    intro a k ha
    obtain ⟨h1, h2, h3⟩ := ih (a.set! w.1 true) (k + 1) (by rw [array_set!_size, ha])
    refine ⟨h1, by simp only [List.foldl_cons, List.length_cons]; rw [h2]; omega, fun v ↦ ?_⟩
    rw [List.foldl_cons, h3 v, array_getElem!_set! a true (ha ▸ v.2), List.mem_cons]
    by_cases hEq : w.1 = v.1
    · have hvw : v = w := Fin.ext hEq.symm; simp [hEq, hvw]
    · have hvw : v ≠ w := fun h ↦ hEq (congrArg Fin.val h).symm; simp [hEq, hvw]

private def markStep {n : ℕ} (adj : Array (Array (Fin n))) (isPredom : Fin n → Bool)
    (st : Array Bool × ℕ) (x : Fin n) : Array Bool × ℕ :=
  if isPredom x then (st.1, st.2 + 1) else markNeighbors adj[x]! (st.1.set! x.1 true, st.2 + 1)

private def markCandidateVerts {n : ℕ} (adj : Array (Array (Fin n)))
    (isPredom : Fin n → Bool) : Array Bool × ℕ :=
  (List.finRange n).foldl (markStep adj isPredom) (Array.replicate n false, 0)

private lemma markCandidateVerts_spec {n : ℕ} (adj : Array (Array (Fin n)))
    (isPredom : Fin n → Bool) :
    (markCandidateVerts adj isPredom).1.size = n ∧
      (markCandidateVerts adj isPredom).2 ≤ n + ∑ x : Fin n, adj[x]!.size ∧
      ∀ v : Fin n, (markCandidateVerts adj isPredom).1[v.1]! = true ↔
        ∃ x : Fin n, isPredom x = false ∧ (x = v ∨ v ∈ adj[x]!.toList) := by
  suffices ∀ (l : List (Fin n)) (a : Array Bool) (k : ℕ), a.size = n →
      let res := l.foldl (markStep adj isPredom) (a, k)
      res.1.size = n ∧ res.2 ≤ k + l.length + (l.map fun x ↦ adj[x]!.size).sum ∧
        ∀ v : Fin n, res.1[v.1]! = true ↔
          a[v.1]! = true ∨ ∃ x ∈ l, isPredom x = false ∧ (x = v ∨ v ∈ adj[x]!.toList) by
    obtain ⟨h1, h2, h3⟩ := this (List.finRange n) (Array.replicate n false) 0 Array.size_replicate
    refine ⟨h1, ?_, fun v ↦ ?_⟩
    · rw [markCandidateVerts, Fin.sum_univ_def]; simpa [List.length_finRange] using h2
    · rw [markCandidateVerts, h3 v]; simp [List.mem_finRange]
  intro l; induction l with
  | nil => intro a k ha; simp [ha]
  | cons x l' ih =>
    intro a k ha
    by_cases hPred : isPredom x = true
    · obtain ⟨h1, h2, h3⟩ := ih a (k + 1) ha
      rw [List.foldl_cons, markStep, ite_eq_left_iff.mpr (fun h ↦ absurd hPred h)]; dsimp only
      refine ⟨h1, ?_, fun v ↦ ?_⟩
      · simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
      · rw [h3 v]; simp only [List.mem_cons]
        exact ⟨fun h ↦ h.elim Or.inl fun ⟨y, hy, hf, ho⟩ ↦ Or.inr ⟨y, Or.inr hy, hf, ho⟩,
          fun h ↦ h.elim Or.inl fun ⟨y, hEq, hf, ho⟩ ↦
            hEq.elim (fun hyx ↦ Bool.noConfusion (hPred.symm.trans (hyx ▸ hf)))
              fun hy ↦ Or.inr ⟨y, hy, hf, ho⟩⟩
    · have hPredF : isPredom x = false := Bool.eq_false_iff.mpr hPred
      obtain ⟨hMN1, hMN2, hMN3⟩ :=
        markNeighbors_spec adj[x]! (a.set! x.1 true) (by rw [array_set!_size, ha]) (k + 1)
      obtain ⟨h1, h2, h3⟩ :=
        ih (markNeighbors adj[x]! (a.set! x.1 true, k + 1)).1
          (markNeighbors adj[x]! (a.set! x.1 true, k + 1)).2 hMN1
      rw [Prod.mk.eta] at h1 h2 h3
      rw [List.foldl_cons, markStep, ite_eq_right_iff.mpr (fun h ↦ absurd h hPred)]; dsimp only
      refine ⟨h1, ?_, fun v ↦ ?_⟩
      · simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
      · rw [h3 v, hMN3 v, array_getElem!_set! a true (ha ▸ v.2)]; simp only [List.mem_cons]
        by_cases hxv : x.1 = v.1
        · have hEq : x = v := Fin.ext hxv; subst hEq
          simp only [↓reduceIte, true_or, true_iff]
          exact Or.inr ⟨x, Or.inl rfl, hPredF, Or.inl rfl⟩
        · simp only [hxv, ↓reduceIte]
          exact ⟨fun h ↦ h.elim (fun hA ↦ hA.elim Or.inl fun hM ↦
              Or.inr ⟨x, Or.inl rfl, hPredF, Or.inr hM⟩)
            fun ⟨y, hy, hf, ho⟩ ↦ Or.inr ⟨y, Or.inr hy, hf, ho⟩,
            fun h ↦ h.elim (fun hA ↦ Or.inl (Or.inl hA)) fun ⟨y, hy, hf, ho⟩ ↦
              hy.elim (fun hyx ↦ Or.inl (Or.inr (ho.elim
                (fun hEv ↦ False.elim (hxv (congrArg Fin.val (hyx.symm.trans hEv))))
                fun hM ↦ hyx ▸ hM))) fun hy' ↦ Or.inr ⟨y, hy', hf, ho⟩⟩

private def scanAdjInV {n : ℕ} (inV' : Array Bool) (isPredom : Fin n → Bool)
    (v : Fin n) (xs : Array (Fin n)) (s : ℕ) : ℕ × Bool × ℕ :=
  xs.foldl (fun st w ↦
    if inV'[w.1]! then (st.1 + 1, st.2.1 && (isPredom w != isPredom v), st.2.2 + 1)
    else (st.1, st.2.1, st.2.2 + 1)) (0, true, s)

private lemma scanAdjInV_spec {n : ℕ} (inV' : Array Bool) (isPredom : Fin n → Bool)
    (v : Fin n) (xs : Array (Fin n)) (s : ℕ) :
    (scanAdjInV inV' isPredom v xs s).1 = (xs.toList.filter fun w ↦ inV'[w.1]!).length ∧
      ((scanAdjInV inV' isPredom v xs s).2.1 = true ↔
        ∀ w ∈ xs.toList, inV'[w.1]! = true → isPredom w ≠ isPredom v) ∧
      (scanAdjInV inV' isPredom v xs s).2.2 = s + xs.size := by
  rw [scanAdjInV, ← Array.foldl_toList, ← Array.length_toList (xs := xs)]
  suffices ∀ (l : List (Fin n)) (d0 : ℕ) (b0 : Bool) (k0 : ℕ),
      let res := l.foldl (fun st w ↦
        if inV'[w.1]! then (st.1 + 1, st.2.1 && (isPredom w != isPredom v), st.2.2 + 1)
        else (st.1, st.2.1, st.2.2 + 1)) (d0, b0, k0)
      res.1 = d0 + (l.filter fun w ↦ inV'[w.1]!).length ∧
        (res.2.1 = true ↔ b0 = true ∧ ∀ w ∈ l, inV'[w.1]! = true → isPredom w ≠ isPredom v) ∧
        res.2.2 = k0 + l.length by simpa using this xs.toList 0 true s
  intro l; induction l with
  | nil => intro d0 b0 k0; simp
  | cons w l' ih =>
    intro d0 b0 k0; rw [List.foldl_cons]
    by_cases hw : inV'[w.1]! = true
    · obtain ⟨h1, h2, h3⟩ := ih (d0 + 1) (b0 && (isPredom w != isPredom v)) (k0 + 1)
      simp only [hw, ↓reduceIte, List.filter_cons, List.length_cons, List.mem_cons,
        forall_eq_or_imp]
      refine ⟨by rw [h1]; omega, ?_, by rw [h3]; omega⟩
      rw [h2]; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]; tauto
    · have hwF : inV'[w.1]! = false := Bool.eq_false_iff.mpr hw
      obtain ⟨h1, h2, h3⟩ := ih d0 b0 (k0 + 1)
      simp only [hwF, Bool.false_eq_true, ↓reduceIte, List.filter_cons, List.length_cons,
        List.mem_cons, forall_eq_or_imp]
      exact ⟨h1, by rw [h2]; tauto, by rw [h3]; omega⟩

private def scanStep {n : ℕ} (adj : Array (Array (Fin n))) (inV' : Array Bool)
    (isPredom : Fin n → Bool) (st : ℕ × ℕ × Bool × ℕ) (v : Fin n) : ℕ × ℕ × Bool × ℕ :=
  if inV'[v.1]! then
    let sc := scanAdjInV inV' isPredom v adj[v]! (st.2.2.2 + 1)
    (st.1 + 1, st.2.1 + sc.1, st.2.2.1 && sc.2.1 && (!isPredom v || sc.1 == 2), sc.2.2)
  else (st.1, st.2.1, st.2.2.1, st.2.2.2 + 1)

private def scanCandidateGraph {n : ℕ} (adj : Array (Array (Fin n)))
    (inV' : Array Bool) (isPredom : Fin n → Bool) (s₀ : ℕ) : ℕ × ℕ × Bool × ℕ :=
  (List.finRange n).foldl (scanStep adj inV' isPredom) (0, 0, true, s₀)

private lemma scanCandidateGraph_spec {n : ℕ} (adj : Array (Array (Fin n)))
    (inV' : Array Bool) (isPredom : Fin n → Bool) (s₀ : ℕ) :
    (scanCandidateGraph adj inV' isPredom s₀).1 =
        ((List.finRange n).filter fun v ↦ inV'[v.1]!).length ∧
      (scanCandidateGraph adj inV' isPredom s₀).2.1 =
        ∑ v : Fin n, (if inV'[v.1]! then (adj[v]!.toList.filter fun w ↦ inV'[w.1]!).length
          else 0) ∧
      ((scanCandidateGraph adj inV' isPredom s₀).2.2.1 = true ↔
        ∀ v : Fin n, inV'[v.1]! = true →
          (∀ w ∈ adj[v]!.toList, inV'[w.1]! = true → isPredom w ≠ isPredom v) ∧
          (isPredom v = true → (adj[v]!.toList.filter fun w ↦ inV'[w.1]!).length = 2)) ∧
      (scanCandidateGraph adj inV' isPredom s₀).2.2.2 ≤
        s₀ + n + ∑ v : Fin n, adj[v]!.size := by
  suffices ∀ (l : List (Fin n)) (c0 d0 : ℕ) (ok0 : Bool) (k0 : ℕ),
      let res := l.foldl (scanStep adj inV' isPredom) (c0, d0, ok0, k0)
      res.1 = c0 + (l.filter fun v ↦ inV'[v.1]!).length ∧
        res.2.1 = d0 + (l.map fun v ↦
          if inV'[v.1]! then (adj[v]!.toList.filter fun w ↦ inV'[w.1]!).length else 0).sum ∧
        (res.2.2.1 = true ↔ ok0 = true ∧ ∀ v ∈ l, inV'[v.1]! = true →
          (∀ w ∈ adj[v]!.toList, inV'[w.1]! = true → isPredom w ≠ isPredom v) ∧
          (isPredom v = true → (adj[v]!.toList.filter fun w ↦ inV'[w.1]!).length = 2)) ∧
        res.2.2.2 ≤ k0 + l.length + (l.map fun v ↦ adj[v]!.size).sum by
    obtain ⟨h1, h2, h3, h4⟩ := this (List.finRange n) 0 0 true s₀
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [scanCandidateGraph]; simpa using h1
    · rw [scanCandidateGraph, h2, Nat.zero_add, Fin.sum_univ_def]
    · rw [scanCandidateGraph, h3]; simp [List.mem_finRange]
    · rw [scanCandidateGraph]; rw [Fin.sum_univ_def]; simpa [List.length_finRange] using h4
  intro l; induction l with
  | nil => intro c0 d0 ok0 k0; simp
  | cons v l' ih =>
    intro c0 d0 ok0 k0; rw [List.foldl_cons]
    by_cases hv : inV'[v.1]! = true
    · let sc := scanAdjInV inV' isPredom v adj[v]! (k0 + 1)
      obtain ⟨hd, hb, hs⟩ := scanAdjInV_spec inV' isPredom v adj[v]! (k0 + 1)
      obtain ⟨h1, h2, h3, h4⟩ := ih (c0 + 1) (d0 + sc.1)
        (ok0 && sc.2.1 && (!isPredom v || sc.1 == 2)) sc.2.2
      rw [scanStep, ite_eq_left_iff.mpr (fun h ↦ absurd hv h)]; dsimp only
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [h1]; simp only [List.filter_cons, hv, ↓reduceIte, List.length_cons]; omega
      · rw [h2, hd]; simp only [List.map_cons, hv, ↓reduceIte, List.sum_cons]; omega
      · rw [h3, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          beq_iff_eq, hd, hb]
        simp only [List.mem_cons, forall_eq_or_imp]
        constructor
        · rintro ⟨⟨⟨hok, hbip⟩, hdeg⟩, hrest⟩
          refine ⟨hok, ⟨fun _ ↦ ⟨hbip, fun hvP ↦ ?_⟩, hrest⟩⟩
          rcases hdeg with hF | h2eq <;> [exact absurd hvP (by simp [hF]); exact h2eq]
        · rintro ⟨hok, ⟨hSelf, hrest⟩⟩
          obtain ⟨hbip, hdeg⟩ := hSelf hv
          refine ⟨⟨⟨hok, hbip⟩, ?_⟩, hrest⟩
          cases hPv : isPredom v <;> [exact Or.inl rfl; exact Or.inr (hdeg hPv)]
      · dsimp only [sc] at h4; simp only [List.length_cons, List.map_cons, List.sum_cons]
        have hs' : (scanAdjInV inV' isPredom v adj[v]! (k0 + 1)).2.2 = k0 + 1 + adj[v]!.size := hs
        omega
    · have hvF : inV'[v.1]! = false := Bool.eq_false_iff.mpr hv
      obtain ⟨h1, h2, h3, h4⟩ := ih c0 d0 ok0 (k0 + 1)
      rw [scanStep, ite_eq_right_iff.mpr (fun h ↦ absurd h hv)]; dsimp only
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [h1]; simp [hvF]
      · rw [h2]; simp [List.map_cons, hvF]
      · rw [h3]; simp [List.mem_cons, hvF]
      · simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

/-- Executable linear-time decision procedure for MBD criticality of a finite predominated tree
represented by its adjacency array `adj` and predomination indicator `isPredom`, returning
`(isCritical, stepCount)`. -/
def checkTreeCriticalAlg {n : ℕ} (adj : Array (Array (Fin n))) (isPredom : Fin n → Bool) :
    Bool × ℕ :=
  let (inV', s₁) := markCandidateVerts adj isPredom
  let (cnt, sumDeg, ok, s₂) := scanCandidateGraph adj inV' isPredom s₁
  (0 < cnt && ok && (sumDeg == 2 * (cnt - 1)), s₂ + 1)

/-- **Theorem 4.9 (`thm:critical-tree-linear`, correctness)**: For a tree `T` on `Fin n` with
adjacency array `adj` and predominated set `D = {v | isPredom v = true}`,
`(checkTreeCriticalAlg adj isPredom).1 = true ↔ IsMBDCritical T D`. -/
theorem checkTreeCriticalAlg_correct {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    {adj : Array (Array (Fin n))} (hAdj : IsTreeAdjList T adj) (isPredom : Fin n → Bool) :
    (checkTreeCriticalAlg adj isPredom).1 = true ↔
      IsMBDCritical T {v : Fin n | isPredom v = true} := by
  classical
  rw [isMBDCritical_tree_iff_algCondition hT]
  let D : Set (Fin n) := {v : Fin n | isPredom v = true}
  let V' := substructureCandidateVerts T D
  let T' := substructureCandidateGraph T D
  have hAcycT' : T'.IsAcyclic := by
    dsimp [T']; rw [substructureCandidateGraph_def]; exact hT.isAcyclic.induce V'
  obtain ⟨_, hAdjV⟩ := isTreeAdjList_iff.mp hAdj
  have hMemAdj : ∀ v w : Fin n, w ∈ (adj[v]!).toList ↔ T.Adj v w := fun v ↦ (hAdjV v).2
  obtain ⟨_, _, hInV⟩ := markCandidateVerts_spec adj isPredom
  let inV' := (markCandidateVerts adj isPredom).1
  have hInV_iff : ∀ v : Fin n, inV'[v.1]! = true ↔ v ∈ V' := by
    intro v; rw [hInV v, mem_substructureCandidateVerts_iff]; constructor
    · rintro ⟨x, hf, rfl | hm⟩
      · exact ⟨x, by simp [D, hf], T.self_mem_closedNeighborSet x⟩
      · exact ⟨x, by simp [D, hf], Or.inr ((hMemAdj x v).mp hm)⟩
    · rintro ⟨x, hxD, rfl | ha⟩
      · exact ⟨v, Bool.eq_false_iff.mpr hxD, Or.inl rfl⟩
      · exact ⟨x, Bool.eq_false_iff.mpr hxD, Or.inr ((hMemAdj x v).mpr ha)⟩
  obtain ⟨hCnt, hSumDeg, hOk, _⟩ :=
    scanCandidateGraph_spec adj inV' isPredom (markCandidateVerts adj isPredom).2
  have hCntEq : ((List.finRange n).filter fun v ↦ inV'[v.1]!).length =
      Fintype.card (substructureCandidateVerts T D) := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _), Fintype.card_subtype]
    congr 1; ext v; simp [hInV_iff v, V']
  have hDegT' : ∀ (v : Fin n) (hv : v ∈ V'),
      (adj[v]!.toList.filter fun w ↦ inV'[w.1]!).length = T'.degree ⟨v, hv⟩ := by
    intro v hv
    rw [← List.toFinset_card_of_nodup ((hAdjV v).1.filter _), ← T'.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w hw ↦ ⟨w, by
      simp only [List.mem_toFinset, List.mem_filter, hInV_iff] at hw; exact hw.2⟩) ?_ ?_ ?_
    · intro w hw; simp only [List.mem_toFinset, List.mem_filter, hMemAdj] at hw
      rw [mem_neighborFinset, substructureCandidateGraph_adj]; exact hw.1
    · intro _ _ _ _ hEq; exact congrArg Subtype.val hEq
    · intro ⟨w, hwV⟩ hw; rw [mem_neighborFinset, substructureCandidateGraph_adj] at hw
      refine ⟨w, ?_, rfl⟩
      rw [List.mem_toFinset, List.mem_filter, hMemAdj, hInV_iff]; exact ⟨hw, hwV⟩
  have hSumEq : (scanCandidateGraph adj inV' isPredom
      (markCandidateVerts adj isPredom).2).2.1 = 2 * T'.edgeFinset.card := by
    rw [hSumDeg, ← T'.sum_degrees_eq_twice_card_edges]
    have h1 : (∑ v : Fin n,
          if inV'[v.1]! then (adj[v]!.toList.filter fun w ↦ inV'[w.1]!).length else 0) =
        ∑ v ∈ Finset.univ.filter (· ∈ V'), (adj[v]!.toList.filter fun w ↦ inV'[w.1]!).length := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : v ∈ V'
      · simp [(hInV_iff v).mpr hv, hv]
      · simp [Bool.eq_false_iff.mpr (mt (hInV_iff v).mp hv), hv]
    rw [h1, Finset.sum_subtype (Finset.univ.filter (· ∈ V')) (p := (· ∈ V')) (by simp)]
    exact Finset.sum_congr rfl fun ⟨v, hv⟩ _ ↦ hDegT' v hv
  simp only [checkTreeCriticalAlg, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  rw [hCnt, hCntEq, hSumEq, hOk]
  constructor
  · rintro ⟨⟨_, hOkProp⟩, hEdges⟩
    have hConn : T'.Connected := (connected_iff_card_edgeFinset_add_one_eq hAcycT').mpr (by omega)
    refine ⟨hConn, ⟨Set.disjoint_left.mpr fun _ h1 h2 ↦ h1 h2, fun u v huv ↦ ?_⟩, fun y hyD ↦ ?_⟩
    · have hNePred := (hOkProp u.1 ((hInV_iff u.1).mpr u.2)).1 v.1
        ((hMemAdj u.1 v.1).mpr huv) ((hInV_iff v.1).mpr v.2)
      cases hPu : isPredom u.1 <;> cases hPv : isPredom v.1
      · exact False.elim (hNePred (hPv.trans hPu.symm))
      · exact Or.inl ⟨by simp [hPu], by simp [hPv]⟩
      · exact Or.inr ⟨by simp [hPu], by simp [hPv]⟩
      · exact False.elim (hNePred (hPv.trans hPu.symm))
    · have hDeg2 := (hOkProp y.1 ((hInV_iff y.1).mpr y.2)).2 hyD
      rw [hDegT' y.1 y.2, ← T'.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset,
        T'.coe_neighborFinset] at hDeg2; exact hDeg2
  · rintro ⟨hConn, hBip, hDeg2⟩
    have hNe : Nonempty (substructureCandidateVerts T D) := hConn.nonempty
    have hEdges : 2 * T'.edgeFinset.card =
        2 * (Fintype.card (substructureCandidateVerts T D) - 1) := by
      have hE := (connected_iff_card_edgeFinset_add_one_eq hAcycT').mp hConn; omega
    refine ⟨⟨Fintype.card_pos, fun v hv ↦ ⟨fun w hw1 hw2 ↦ ?_, fun hvD ↦ ?_⟩⟩, hEdges⟩
    · have hadj : T'.Adj ⟨v, (hInV_iff v).mp hv⟩ ⟨w, (hInV_iff w).mp hw2⟩ := (hMemAdj v w).mp hw1
      rcases hBip.2 hadj with ⟨hvNotD, hwD⟩ | ⟨hvD, hwNotD⟩
      · simp [Bool.eq_false_iff.mpr hvNotD, (show isPredom w = true from hwD)]
      · simp [(show isPredom v = true from hvD), Bool.eq_false_iff.mpr hwNotD]
    · have hvV' : v ∈ V' := (hInV_iff v).mp hv
      rw [hDegT' v hvV', ← T'.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset,
        T'.coe_neighborFinset]; exact hDeg2 ⟨v, hvV'⟩ hvD

/-- **Theorem 4.9 (`thm:critical-tree-linear`, linear step bound)**: For any tree `T` on `Fin n`
represented by `adj`, `checkTreeCriticalAlg` performs at most `6 * n + 2` steps. -/
theorem checkTreeCriticalAlg_steps_le {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    {adj : Array (Array (Fin n))} (hAdj : IsTreeAdjList T adj) (isPredom : Fin n → Bool) :
    (checkTreeCriticalAlg adj isPredom).2 ≤ 6 * n + 2 := by
  classical
  obtain ⟨_, hAdjV⟩ := isTreeAdjList_iff.mp hAdj
  have hSizeDeg : ∀ v : Fin n, adj[v]!.size = T.degree v := fun v ↦ by
    rw [← Array.length_toList, ← List.toFinset_card_of_nodup (hAdjV v).1,
      ← T.card_neighborFinset_eq_degree]
    congr 1; ext w; simp only [List.mem_toFinset, mem_neighborFinset]; exact (hAdjV v).2 w
  have hSumSize : ∑ v : Fin n, adj[v]!.size = 2 * (n - 1) := by
    have hC := hT.card_edgeFinset; rw [Fintype.card_fin] at hC
    rw [Finset.sum_congr rfl fun v _ ↦ hSizeDeg v, T.sum_degrees_eq_twice_card_edges]; omega
  obtain ⟨_, hS1, _⟩ := markCandidateVerts_spec adj isPredom
  obtain ⟨_, _, _, hS2⟩ := scanCandidateGraph_spec adj (markCandidateVerts adj isPredom).1
    isPredom (markCandidateVerts adj isPredom).2
  change (scanCandidateGraph adj (markCandidateVerts adj isPredom).1 isPredom
    (markCandidateVerts adj isPredom).2).2.2.2 + 1 ≤ 6 * n + 2
  omega

/-! ### 3. Concrete Executable Algorithm Witnesses -/

/-- Sanity check on `(P_3, {1})`: `checkTreeCriticalAlg` returns `true` within `6 * 3 + 2`. -/
theorem checkTreeCriticalAlg_pathGraph_three :
    let adj : Array (Array (Fin 3)) := #[#[1], #[0, 2], #[1]]
    let isPredom : Fin 3 → Bool := fun i ↦ i == 1
    (checkTreeCriticalAlg adj isPredom).1 = true ∧
      (checkTreeCriticalAlg adj isPredom).2 ≤ 6 * 3 + 2 := by decide

/-- Sanity check on `(P_2, ∅)`: `checkTreeCriticalAlg` returns `false` within `6 * 2 + 2`. -/
theorem checkTreeCriticalAlg_pathGraph_two_empty :
    let adj : Array (Array (Fin 2)) := #[#[1], #[0]]
    let isPredom : Fin 2 → Bool := fun _ ↦ false
    (checkTreeCriticalAlg adj isPredom).1 = false ∧
      (checkTreeCriticalAlg adj isPredom).2 ≤ 6 * 2 + 2 := by decide

end LinearTimeAlgorithm

end Papers.arxiv_2503_11907

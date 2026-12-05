module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Ma, Junqing Cai, "Fan's condition for
   completely independent spanning trees", arXiv:2502.11522v1, https://arxiv.org/abs/2502.11522v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11522.CaseTwoCut

/-!
# Case 2 (`|M| ≥ 3`): Domination Set `S` and Subcase 2.2 (`D ≠ ∅` and `Y ≠ ∅`)

This module formalizes Subcase 2.2 ($D \neq \varnothing$ and $Y \neq \varnothing$) of Section 3,
Case 2 ($|M| \ge 3$) of Ma and Cai's proof of Fan's distance-two degree-sum condition for two
completely independent spanning trees under standard Lean axioms, completing Case 2 alongside
`CaseTwoCut`.

## Main declarations

* `Papers.arxiv_2502_11522.IsOptimalDomSet`,
  `Papers.arxiv_2502_11522.exists_optimal_domSet`:
  optimal dominating subset $S \subseteq M \cup Y$ of $D$ satisfying conditions (C3)–(C5).
* `Papers.arxiv_2502_11522.exists_private_neighbor_of_optimal_domSet`,
  `Papers.arxiv_2502_11522.card_sdiff_le_card_filter_partD`,
  `Papers.arxiv_2502_11522.card_le_card_partD_neighbors_of_optimal_domSet`:
  Fact 3.1: private neighbors in $D$ and the Hall-type cardinality bound
  $|S'| \le |N_D(S')|$ for every $S' \subseteq S$, yielding $|S| \le |D| \le |M| - 2$.
* `Papers.arxiv_2502_11522.bipartiteCutGraph_connected_subcase221`,
  `Papers.arxiv_2502_11522.hasCISTPartition_two_of_subcase221`:
  Proposition 3.1 (`CIST.tex`, lines 382–385) and $2$-CIST-partition for Subcase 2.2.1
  ($S \cap M \neq \varnothing$).
* `Papers.arxiv_2502_11522.card_inter_partXYM_ge_of_inter_partM_eq_empty`:
  Claim 3.6: every $s \in S$ has at least $|S| + 1$ neighbors in
  $X \cup Y \cup M$ when $S \cap M = \varnothing$.
* `Papers.arxiv_2502_11522.connected_induce_compl_subcase222`,
  `Papers.arxiv_2502_11522.bipartiteCutGraph_connected_subcase222`,
  `Papers.arxiv_2502_11522.hasCISTPartition_two_of_subcase222`:
  Propositions 3.2 and 3.3 and $2$-CIST-partition for
  Subcase 2.2.2 ($S \cap M = \varnothing$).
* `Papers.arxiv_2502_11522.hasCISTPartition_two_of_three_le_card_partM`,
  `Papers.arxiv_2502_11522.hasCISTs_two_of_three_le_card_partM`:
  complete Case 2 ($|M| \ge 3$) theorem yielding a $2$-CIST-partition and two completely
  independent spanning trees.

## Source correspondence

* Section 3, Case 2, Subcase 2.2 (conditions (C3)–(C5), Fact 3.1, Proposition 3.1, Claim 3.6,
  Propositions 3.2–3.3, and completion of Case 2) of Jie Ma and Junqing Cai, *Fan's condition for
  completely independent spanning trees*, `arXiv:2502.11522v1`.

## Formalization Notes

None.
-/

public section

open Finset Function Set SimpleGraph

namespace Papers.arxiv_2502_11522

/-! ### Private walk helper -/

private lemma exists_mem_supp_adj_of_walk_avoiding {V : Type*} {G : SimpleGraph V}
    {U : Finset V} {u : V} {C : (G.induce (U : Set V)ᶜ).ConnectedComponent}
    {b : ↥(U : Set V)ᶜ} (hb : b ∉ C.supp) {z₀ b₀ : V} (hb₀ : b₀ = b.1) (p : G.Walk z₀ b₀)
    (hp : ∀ w ∈ p.support, w ∉ ((U : Set V) \ {u}))
    (hz₀ : ∃ z : ↥(U : Set V)ᶜ, z ∈ C.supp ∧ z.1 = z₀) :
    ∃ x ∈ C.supp, G.Adj u x.1 := by
  induction p with
  | nil =>
    obtain ⟨z, hz, hzb⟩ := hz₀
    exact (hb ((Subtype.ext (hzb.trans hb₀) : z = b) ▸ hz)).elim
  | @cons z₀ w _ hadj q ih =>
    obtain ⟨z, hz, rfl⟩ := hz₀
    by_cases hw : w ∈ (U : Set V)
    · have hwu : w = u := by
        by_contra hne
        exact hp w (List.mem_cons_of_mem z.1 q.start_mem_support) ⟨hw, hne⟩
      exact ⟨z, hz, hwu ▸ hadj.symm⟩
    · let w' : ↥(U : Set V)ᶜ := ⟨w, hw⟩
      have hadj' : (G.induce (U : Set V)ᶜ).Adj z w' := hadj
      exact ih hb₀ (fun y hy => hp y (List.mem_cons_of_mem z.1 hy))
        ⟨w', C.mem_supp_of_adj_mem_supp hz hadj', rfl⟩

/-! ### Optimal dominating set `S ⊆ M ∪ Y` (C3)–(C5) and Fact 3.1 -/

/-- A subset `S ⊆ partM G x y ∪ partY G x y` satisfying conditions (C3)–(C5): `S` dominates
`partD G x y`, has minimum cardinality among dominating subsets of `partM G x y ∪ partY G x y`,
and maximizes `|(S ∩ partM G x y)|` among all such minimum dominating sets. -/
@[expose]
def IsOptimalDomSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) (S : Finset V) : Prop :=
  S ⊆ partM G x y ∪ partY G x y ∧
    (∀ v ∈ partD G x y, ∃ s ∈ S, G.Adj s v) ∧
    (∀ S' ⊆ partM G x y ∪ partY G x y,
      (∀ v ∈ partD G x y, ∃ s ∈ S', G.Adj s v) → S.card ≤ S'.card) ∧
    (∀ S' ⊆ partM G x y ∪ partY G x y,
      (∀ v ∈ partD G x y, ∃ s ∈ S', G.Adj s v) → S'.card = S.card →
      (S' ∩ partM G x y).card ≤ (S ∩ partM G x y).card)

/-- Unfolded characterization of `IsOptimalDomSet`. -/
theorem isOptimalDomSet_def {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} {S : Finset V} :
    IsOptimalDomSet G x y S ↔
      S ⊆ partM G x y ∪ partY G x y ∧
        (∀ v ∈ partD G x y, ∃ s ∈ S, G.Adj s v) ∧
        (∀ S' ⊆ partM G x y ∪ partY G x y,
          (∀ v ∈ partD G x y, ∃ s ∈ S', G.Adj s v) → S.card ≤ S'.card) ∧
        (∀ S' ⊆ partM G x y ∪ partY G x y,
          (∀ v ∈ partD G x y, ∃ s ∈ S', G.Adj s v) → S'.card = S.card →
          (S' ∩ partM G x y).card ≤ (S ∩ partM G x y).card) :=
  Iff.rfl

/-- Existence of an optimal dominating set `S ⊆ partM G x y ∪ partY G x y` for `partD G x y`
under the standing Section 3 hypotheses. -/
theorem exists_optimal_domSet {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h3conn : G.IsVertexConnected 3)
    (hmu : (Fintype.card V : ℕ∞) ≤ muTwo G) {x y : V} (hxy : IsExtremalDistTwoPair G x y) :
    ∃ S : Finset V, IsOptimalDomSet G x y S := by
  classical
  let MY := partM G x y ∪ partY G x y
  let Dom := MY.powerset.filter fun S => ∀ v ∈ partD G x y, ∃ s ∈ S, G.Adj s v
  have hMY_mem : MY ∈ Dom := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl,
    fun v hv => by
      obtain ⟨s, hs, hsv⟩ := forall_mem_partD_exists_adj_partM_union_partY h3conn hmu hxy v hv
      exact ⟨s, hs, hsv.symm⟩⟩
  obtain ⟨S₀, hS₀mem, hS₀min⟩ := Finset.exists_min_image Dom Finset.card ⟨MY, hMY_mem⟩
  let DomMin := Dom.filter fun S => S.card = S₀.card
  obtain ⟨S, hSmem, hSmax⟩ := Finset.exists_max_image DomMin (fun T => (T ∩ partM G x y).card)
    ⟨S₀, Finset.mem_filter.mpr ⟨hS₀mem, rfl⟩⟩
  obtain ⟨hS_dom, hS_card⟩ := Finset.mem_filter.mp hSmem
  obtain ⟨hS_pow, hC3⟩ := Finset.mem_filter.mp hS_dom
  exact ⟨S, Finset.mem_powerset.mp hS_pow, hC3,
    fun S' hS'sub hS'C3 => hS_card.symm ▸ hS₀min S' (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hS'sub, hS'C3⟩),
    fun S' hS'sub hS'C3 hS'card => hSmax S' (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS'sub, hS'C3⟩, hS'card.trans hS_card⟩)⟩

/-- Fact 3.1(1): every vertex `s ∈ S` in a minimum dominating set `S ⊆ M ∪ Y` of `D` has a
private neighbor `v ∈ D` adjacent to `s` and to no other vertex of `S`. -/
theorem exists_private_neighbor_of_optimal_domSet {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} {S : Finset V}
    (hS : IsOptimalDomSet G x y S) :
    ∀ s ∈ S, ∃ v ∈ partD G x y, G.Adj s v ∧ ∀ s' ∈ S, s' ≠ s → ¬ G.Adj s' v := by
  obtain ⟨hSsub, hC3, hC4, _⟩ := hS
  intro s hs
  by_contra! hno
  have hC3' : ∀ v ∈ partD G x y, ∃ s' ∈ S.erase s, G.Adj s' v := fun v hv => by
    obtain ⟨s', hs', hs'v⟩ := hC3 v hv
    by_cases heq : s' = s
    · subst heq
      obtain ⟨s'', hs'', hne, hs''v⟩ := hno v hv hs'v
      exact ⟨s'', Finset.mem_erase.mpr ⟨hne, hs''⟩, hs''v⟩
    · exact ⟨s', Finset.mem_erase.mpr ⟨heq, hs'⟩, hs'v⟩
  have hle := hC4 (S.erase s) ((Finset.erase_subset s S).trans hSsub) hC3'
  rw [Finset.card_erase_of_mem hs] at hle
  have hpos := Finset.card_pos.mpr ⟨s, hs⟩
  omega

/-- Private-neighbor injection lemma: for any `T : Finset V`, the number of vertices in `S \ T` is
at most the number of vertices in `partD G x y` having no neighbor in `T ∩ S`. -/
theorem card_sdiff_le_card_filter_partD {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} {S : Finset V}
    (hpriv : ∀ s ∈ S, ∃ v ∈ partD G x y, G.Adj s v ∧ ∀ s' ∈ S, s' ≠ s → ¬ G.Adj s' v)
    (T : Finset V) :
    (S \ T).card ≤ ((partD G x y).filter fun v => ∀ t ∈ T, t ∈ S → ¬ G.Adj t v).card := by
  classical
  let f : V → V := fun s => if hs : s ∈ S then (hpriv s hs).choose else s
  have hf_eq : ∀ s (hs : s ∈ S), f s = (hpriv s hs).choose := fun s hs => by simp [f, hs]
  refine Finset.card_le_card_of_injOn f (fun s hs => ?_) (fun s₁ hs₁ s₂ hs₂ heq => ?_)
  · rw [Finset.mem_coe, Finset.mem_sdiff] at hs
    have hsp := (hpriv s hs.1).choose_spec
    rw [Finset.mem_coe, Finset.mem_filter, hf_eq s hs.1]
    exact ⟨hsp.1, fun t htT htS => hsp.2.2 t htS (fun h => hs.2 (h ▸ htT))⟩
  · rw [Finset.mem_coe, Finset.mem_sdiff] at hs₁ hs₂
    by_contra hne
    rw [hf_eq s₁ hs₁.1, hf_eq s₂ hs₂.1] at heq
    exact (hpriv s₂ hs₂.1).choose_spec.2.2 s₁ hs₁.1 hne (heq ▸ (hpriv s₁ hs₁.1).choose_spec.2.1)

/-- Fact 3.1(2): every subset `S' ⊆ S` satisfies `|S'| ≤ |N_D(S')|`, and in particular
`|S| ≤ |D| ≤ |M| - 2`. -/
theorem card_le_card_partD_neighbors_of_optimal_domSet {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmu : (Fintype.card V : ℕ∞) ≤ muTwo G)
    {x y : V} (hxy : IsExtremalDistTwoPair G x y) {S : Finset V} (hS : IsOptimalDomSet G x y S)
    {S' : Finset V} (hS' : S' ⊆ S) :
    S'.card ≤ ((partD G x y).filter fun v => ∃ s ∈ S', G.Adj s v).card ∧
      S.card ≤ (partD G x y).card ∧ (partD G x y).card + 2 ≤ (partM G x y).card := by
  classical
  have hpriv := exists_private_neighbor_of_optimal_domSet hS
  let f : V → V := fun s => if hs : s ∈ S then (hpriv s hs).choose else s
  have hf_eq : ∀ s (hs : s ∈ S), f s = (hpriv s hs).choose := fun s hs => by simp [f, hs]
  have hsub_le : S'.card ≤ ((partD G x y).filter fun v => ∃ s ∈ S', G.Adj s v).card := by
    refine Finset.card_le_card_of_injOn f (fun s hs => ?_) (fun s₁ hs₁ s₂ hs₂ heq => ?_)
    · rw [Finset.mem_coe] at hs ⊢
      have hsS : s ∈ S := hS' hs
      have hsp := (hpriv s hsS).choose_spec
      rw [Finset.mem_filter, hf_eq s hsS]
      exact ⟨hsp.1, s, hs, hsp.2.1⟩
    · rw [Finset.mem_coe] at hs₁ hs₂
      by_contra hne
      rw [hf_eq s₁ (hS' hs₁), hf_eq s₂ (hS' hs₂)] at heq
      exact (hpriv s₂ (hS' hs₂)).choose_spec.2.2 s₁ (hS' hs₁) hne
        (heq ▸ (hpriv s₁ (hS' hs₁)).choose_spec.2.1)
  have hSD : S.card ≤ (partD G x y).card := by
    have h := card_sdiff_le_card_filter_partD hpriv ∅
    rw [Finset.sdiff_empty] at h
    exact h.trans (Finset.card_le_card (Finset.filter_subset _ _))
  exact ⟨hsub_le, hSD, card_partD_add_two_le_card_partM hmu hxy.edist_eq_two⟩

/-! ### Subcase 2.2.1 (`S ∩ M ≠ ∅`) and Proposition 3.1 -/

private lemma x_not_mem_domSet {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} (hnadj : ¬ G.Adj x y)
    {S : Finset V} (hSsub : S ⊆ partM G x y ∪ partY G x y) : x ∉ S := fun h => by
  rcases Finset.mem_union.mp (hSsub h) with hxM | hxY
  exacts [G.loopless.irrefl x (mem_partM.mp hxM).1, hnadj (mem_partY.mp hxY).1.symm]

private lemma y_not_mem_domSet {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
    {S : Finset V} (hSsub : S ⊆ partM G x y ∪ partY G x y) : y ∉ S := fun h => by
  rcases Finset.mem_union.mp (hSsub h) with hyM | hyY
  exacts [G.loopless.irrefl y (mem_partM.mp hyM).2, G.loopless.irrefl y (mem_partY.mp hyY).1]

private lemma mem_partM_or_partY_supp {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} {V₁ V₂ : Set V}
    (hxV₁ : x ∈ V₁) (hyV₁ : y ∈ V₁)
    {C : (bipartiteCutGraph G V₁ V₂).ConnectedComponent}
    (hxC : (⟨x, Set.mem_union_left V₂ hxV₁⟩ : ↥(V₁ ∪ V₂)) ∈ C.supp)
    (hyC : (⟨y, Set.mem_union_left V₂ hyV₁⟩ : ↥(V₁ ∪ V₂)) ∈ C.supp) {z : V} (hzV₂ : z ∈ V₂)
    (hpart : z ∈ partX G x y ∨ z ∈ partM G x y ∨ z ∈ partY G x y) :
    (⟨z, Set.mem_union_right V₁ hzV₂⟩ : ↥(V₁ ∪ V₂)) ∈ C.supp :=
  mem_supp_bipartiteCutGraph_of_mem_part hxV₁ hyV₁ hxC hyC hzV₂ hpart

/-- Proposition 3.1: in Subcase 2.2.1 (`S ∩ M ≠ ∅`), for `V₁ = {x, y} ∪ S` and `V₂ = V \ V₁`,
the bipartite cut subgraph `bipartiteCutGraph G V₁ V₂` is connected and contains a cycle (hence
has no tree component). -/
theorem bipartiteCutGraph_connected_subcase221 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmu : (Fintype.card V : ℕ∞) ≤ muTwo G)
    {x y : V} (hxy : IsExtremalDistTwoPair G x y) (hYne : (partY G x y).Nonempty)
    {S : Finset V} (hS : IsOptimalDomSet G x y S) (hSM : (S ∩ partM G x y).Nonempty) :
    let V₁ : Set V := ((insert x (insert y S) : Finset V) : Set V)
    (bipartiteCutGraph G V₁ V₁ᶜ).Connected ∧
      ∃ (z : ↥(V₁ ∪ V₁ᶜ)) (c : (bipartiteCutGraph G V₁ V₁ᶜ).Walk z z), c.IsCycle := by
  classical
  have ⟨hSsub, hC3, _, _⟩ := hS
  have hpriv := exists_private_neighbor_of_optimal_domSet hS
  obtain ⟨_, hSD, hDm⟩ :=
    card_le_card_partD_neighbors_of_optimal_domSet hmu hxy hS Finset.Subset.rfl
  have hx_nS : x ∉ S := x_not_mem_domSet hxy.not_adj hSsub
  have hy_nS : y ∉ S := y_not_mem_domSet hSsub
  let V₁F : Finset V := insert x (insert y S)
  let V₁ : Set V := (V₁F : Set V)
  let V₂ : Set V := V₁ᶜ
  have hV₁_card : V₁F.card = S.card + 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy.ne, hx_nS]), Finset.card_insert_of_notMem hy_nS]
  have hxV₁ : x ∈ V₁ := by simp [V₁, V₁F]
  have hyV₁ : y ∈ V₁ := by simp [V₁, V₁F]
  have hdisj : Disjoint V₁ V₂ := disjoint_compl_right
  have hMS_ge2 : 2 ≤ (partM G x y \ S).card := by
    have hs := Finset.card_sdiff_add_card_inter (partM G x y) S
    have hi := Finset.card_le_card (Finset.inter_subset_right : partM G x y ∩ S ⊆ S)
    omega
  obtain ⟨u₁, hu₁, u₂, hu₂, hu₁₂⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (partM G x y \ S).card)
  rw [Finset.mem_sdiff] at hu₁ hu₂
  have hM_V₂ : ∀ u ∈ partM G x y, u ∉ S → u ∈ V₂ := fun u huM huS => by
    simp only [V₂, V₁, Set.mem_compl_iff, Finset.mem_coe, V₁F, Finset.mem_insert, not_or]
    exact ⟨fun h => G.loopless.irrefl x (h ▸ (mem_partM.mp huM).1),
      fun h => G.loopless.irrefl y (h ▸ (mem_partM.mp huM).2), huS⟩
  have hu₁V₂ : u₁ ∈ V₂ := hM_V₂ u₁ hu₁.1 hu₁.2
  have hu₂V₂ : u₂ ∈ V₂ := hM_V₂ u₂ hu₂.1 hu₂.2
  let B := bipartiteCutGraph G V₁ V₂
  let xB : ↥(V₁ ∪ V₂) := ⟨x, Set.mem_union_left V₂ hxV₁⟩
  let yB : ↥(V₁ ∪ V₂) := ⟨y, Set.mem_union_left V₂ hyV₁⟩
  let u₁B : ↥(V₁ ∪ V₂) := ⟨u₁, Set.mem_union_right V₁ hu₁V₂⟩
  let C₁ := B.connectedComponentMk xB
  have hxC₁ : xB ∈ C₁.supp := rfl
  have hu₁C₁ : u₁B ∈ C₁.supp :=
    C₁.mem_supp_of_adj_mem_supp hxC₁
      (bipartiteCutGraph_adj_left hxV₁ hu₁V₂ (mem_partM.mp hu₁.1).1)
  have hyC₁ : yB ∈ C₁.supp :=
    C₁.mem_supp_of_adj_mem_supp hu₁C₁
      (bipartiteCutGraph_adj_right hu₁V₂ hyV₁ (mem_partM.mp hu₁.1).2.symm)
  have hconnB : B.Connected := by
    refine (connected_iff_exists_forall_reachable _).mpr ⟨xB, fun w => ?_⟩
    by_contra hw_nr
    have hw_nC₁ : w ∉ C₁.supp := fun h => hw_nr (C₁.reachable_of_mem_supp hxC₁ h)
    let C₂ := B.connectedComponentMk w
    have hC₂_ne : C₂ ≠ C₁ := fun h => hw_nC₁ (h ▸ (rfl : w ∈ C₂.supp))
    let compS (C : B.ConnectedComponent) : Finset V := S.filter fun s =>
      ∃ h : s ∈ V₁ ∪ V₂, (⟨s, h⟩ : ↥(V₁ ∪ V₂)) ∈ C.supp
    let compD (C : B.ConnectedComponent) : Finset V := (partD G x y).filter fun v =>
      ∃ h : v ∈ V₁ ∪ V₂, (⟨v, h⟩ : ↥(V₁ ∪ V₂)) ∈ C.supp
    have hcompS_ne : ∀ C, C ≠ C₁ → (compS C).Nonempty := fun C hC => by
      obtain ⟨z, hz⟩ := (⟨C.out, C.out_eq⟩ : ∃ z, z ∈ C.supp)
      have hz_nC₁ : z ∉ C₁.supp := fun h => hC (ConnectedComponent.eq_of_common_vertex hz h)
      by_cases hz₁ : z.1 ∈ V₁
      · have hz₁' := hz₁
        simp only [V₁, Finset.mem_coe, V₁F, Finset.mem_insert] at hz₁'
        rcases hz₁' with hzx | hzy | hzS
        · exact (hz_nC₁ ((Subtype.ext hzx : z = xB) ▸ hxC₁)).elim
        · exact (hz_nC₁ ((Subtype.ext hzy : z = yB) ▸ hyC₁)).elim
        · exact ⟨z.1, Finset.mem_filter.mpr ⟨hzS, z.2, hz⟩⟩
      · have hz₂ : z.1 ∈ V₂ := by simpa [V₂] using hz₁
        obtain ⟨s, hsS, hsv⟩ := hC3 z.1
          (mem_partD_of_not_mem_supp_bipartiteCutGraph hdisj hxV₁ hyV₁ hxC₁ hyC₁ hz₂
            (by convert hz_nC₁))
        have hsV₁ : s ∈ V₁ := by simp [V₁, V₁F, hsS]
        exact ⟨s, Finset.mem_filter.mpr ⟨hsS, _, C.mem_supp_of_adj_mem_supp hz
          ((bipartiteCutGraph_adj z ⟨s, Set.mem_union_left V₂ hsV₁⟩).mpr
            ⟨hsv.symm, .inr ⟨hz₂, hsV₁⟩⟩)⟩⟩
    have hcompD_le : ∀ C, (compD C).card ≤ (partD G x y).card - S.card + (compS C).card :=
      fun C => by
        have h := card_sdiff_le_card_filter_partD hpriv (compS C)
        have hdisj_cd : Disjoint
            ((partD G x y).filter fun v => ∀ t ∈ compS C, t ∈ S → ¬ G.Adj t v) (compD C) :=
          Finset.disjoint_left.mpr fun v hv hD => by
            rw [Finset.mem_filter] at hv
            obtain ⟨_, _, hvC⟩ := Finset.mem_filter.mp hD
            obtain ⟨s, hsS, hsv⟩ := hC3 v hv.1
            have hvV₂ : v ∈ V₂ := fun hv₁ => by
              simp only [V₁, Finset.mem_coe, V₁F, Finset.mem_insert] at hv₁
              rcases hv₁ with rfl | rfl | hs'
              · exact (mem_partD.mp hv.1).1 rfl
              · exact (mem_partD.mp hv.1).2.1 rfl
              · rcases Finset.mem_union.mp (hSsub hs') with hm | hy
                exacts [(mem_partD.mp hv.1).2.2.1 (mem_partM.mp hm).1,
                  (mem_partD.mp hv.1).2.2.2 (mem_partY.mp hy).1]
            exact hv.2 s (Finset.mem_filter.mpr ⟨hsS, _, C.mem_supp_of_adj_mem_supp hvC
              (bipartiteCutGraph_adj_right hvV₂ (by simp [V₁, V₁F, hsS]) hsv.symm)⟩) hsS hsv
        have hun := Finset.card_union_of_disjoint hdisj_cd
        have hflt : (partD G x y).filter (fun v => ∀ t ∈ compS C, t ∈ S → ¬ G.Adj t v) ⊆
            partD G x y := Finset.filter_subset _ _
        have hcd : compD C ⊆ partD G x y := Finset.filter_subset _ _
        have hle_D := Finset.card_le_card (Finset.union_subset hflt hcd)
        have hcs : compS C ⊆ S := Finset.filter_subset _ _
        have hs1 := Finset.card_sdiff_of_subset hcs
        have hc1 := Finset.card_le_card hcs
        omega
    have heq_dist2_u1 : ∀ C, C ≠ C₁ → ∀ s ∈ compS C, G.edist u₁ s = 2 := fun C hC s hs => by
      obtain ⟨hsS, _, hsC⟩ := Finset.mem_filter.mp hs
      refine edist_eq_two_iff_exists_common_neighbor.mpr
        ⟨fun h => hu₁.2 (h ▸ hsS), fun hadj => ?_, y, (mem_partM.mp hu₁.1).2.symm, ?_⟩
      · exact hC (ConnectedComponent.eq_of_common_vertex hsC
          (C₁.mem_supp_of_adj_mem_supp hu₁C₁
            (bipartiteCutGraph_adj_right hu₁V₂ (by simp [V₁, V₁F, hsS]) hadj)))
      · rcases Finset.mem_union.mp (hSsub hsS) with hm | hy
        exacts [(mem_partM.mp hm).2, (mem_partY.mp hy).1]
    have h_adj_V1_C1 : ∀ {z}, z ∈ V₁ → G.Adj u₁ z → ∀ {C}, C ≠ C₁ → z ∉ compS C :=
      fun {z} hz₁ hadj {C} hC hzC => by
        obtain ⟨_, _, hzsupp⟩ := Finset.mem_filter.mp hzC
        have hzc₁ := C₁.mem_supp_of_adj_mem_supp hu₁C₁
          (bipartiteCutGraph_adj_right hu₁V₂ hz₁ hadj)
        exact hC (ConnectedComponent.eq_of_common_vertex hzsupp (by convert hzc₁))
    have h_adj_V2_inD : ∀ {C} (hC : C ≠ C₁) {s} (hsS : s ∈ S) {hs_mem : s ∈ V₁ ∪ V₂}
        (hsC : (⟨s, hs_mem⟩ : ↥(V₁ ∪ V₂)) ∈ C.supp) {z} (hz₂ : z ∈ V₂),
        G.Adj s z → z ∈ compD C := fun {C} hC {s} hsS {hs_mem} hsC {z} hz₂ hadj => by
      have hzc := C.mem_supp_of_adj_mem_supp hsC
        (bipartiteCutGraph_adj_left (by simp [V₁, V₁F, hsS]) hz₂ hadj)
      exact Finset.mem_filter.mpr ⟨mem_partD_of_not_mem_supp_bipartiteCutGraph hdisj hxV₁ hyV₁
        hxC₁ hyC₁ hz₂ (fun h => hC (ConnectedComponent.eq_of_common_vertex hzc h)), _, hzc⟩
    have hS₂_card1 : (compS C₂).card = 1 := by
      have hpos : 0 < (compS C₂).card := Finset.card_pos.mpr (hcompS_ne C₂ hC₂_ne)
      by_contra hne1
      obtain ⟨s₁, hs₁, s₂, hs₂, hs₁₂⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < (compS C₂).card)
      obtain ⟨hs₁S, _, hs₁C₂⟩ := Finset.mem_filter.mp hs₁
      obtain ⟨hs₂S, _, _⟩ := Finset.mem_filter.mp hs₂
      obtain ⟨v'', hv''D, hs₂v'', hv''_priv⟩ := hpriv s₂ hs₂S
      let D' := (partD G x y).filter fun v => G.Adj s₁ v ∨ G.Adj s₂ v
      have hv''_D' : v'' ∈ D' := Finset.mem_filter.mpr ⟨hv''D, Or.inr hs₂v''⟩
      have hD'_le : D'.card ≤ (partD G x y).card - S.card + 2 := by
        have h := card_sdiff_le_card_filter_partD hpriv {s₁, s₂}
        have hdisj_D' : Disjoint ((partD G x y).filter fun v => ∀ t ∈ ({s₁, s₂} : Finset V),
            t ∈ S → ¬ G.Adj t v) D' := Finset.disjoint_left.mpr fun v hv hmem => by
          rw [Finset.mem_filter] at hv
          rcases (Finset.mem_filter.mp hmem).2 with h1 | h2
          exacts [hv.2 s₁ (Finset.mem_insert_self _ _) hs₁S h1,
            hv.2 s₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hs₂S h2]
        have hun := Finset.card_union_of_disjoint hdisj_D'
        have hflt' : (partD G x y).filter (fun v => ∀ t ∈ ({s₁, s₂} : Finset V),
            t ∈ S → ¬ G.Adj t v) ⊆ partD G x y := Finset.filter_subset _ _
        have hD'_sub : D' ⊆ partD G x y := Finset.filter_subset _ _
        have hle_D := Finset.card_le_card (Finset.union_subset hflt' hD'_sub)
        have hsub1 : ({s₁, s₂} : Finset V) ⊆ S := by simp [Finset.insert_subset_iff, hs₁S, hs₂S]
        have hs1 := Finset.card_sdiff_of_subset hsub1
        have hc1 := Finset.card_le_card hsub1
        rw [Finset.card_pair hs₁₂] at hs1 hc1
        omega
      have hsub : G.neighborFinset u₁ ∩ G.neighborFinset s₁ ⊆
          (V₁F \ compS C₂) ∪ (D'.erase v'') := fun z hz => by
        rw [Finset.mem_inter, G.mem_neighborFinset, G.mem_neighborFinset] at hz
        by_cases hz₁ : z ∈ V₁
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz₁, h_adj_V1_C1 hz₁ hz.1 hC₂_ne⟩)
        · have hzD := (Finset.mem_filter.mp (h_adj_V2_inD hC₂_ne hs₁S hs₁C₂
            (by simpa [V₂] using hz₁) hz.2)).1
          exact Finset.mem_union_right _ (Finset.mem_erase.mpr
            ⟨fun h => hv''_priv s₁ hs₁S hs₁₂ (h ▸ hz.2),
             Finset.mem_filter.mpr ⟨hzD, Or.inl hz.2⟩⟩)
      have hc := (hxy.card_partM_le (heq_dist2_u1 C₂ hC₂_ne s₁ hs₁)).trans
        ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
      have hsub' : compS C₂ ⊆ V₁F := (Finset.filter_subset _ _).trans
        (Finset.subset_insert _ _ |>.trans (Finset.subset_insert _ _))
      have hV₁_sdiff := Finset.card_sdiff_of_subset hsub'
      have hc' := Finset.card_le_card hsub'
      rw [Finset.card_erase_of_mem hv''_D'] at hc
      omega
    obtain ⟨s₂, hs₂_eq⟩ := Finset.card_eq_one.mp hS₂_card1
    have hs₂ : s₂ ∈ compS C₂ := by rw [hs₂_eq]; exact Finset.mem_singleton_self _
    obtain ⟨hs₂S, hs₂_mem, hs₂C₂⟩ := Finset.mem_filter.mp hs₂
    have hd2 := hcompD_le C₂
    rw [hS₂_card1] at hd2
    have hsub_u1s2 : G.neighborFinset u₁ ∩ G.neighborFinset s₂ ⊆
        (V₁F.erase s₂) ∪ compD C₂ := fun z hz => by
      rw [Finset.mem_inter, G.mem_neighborFinset, G.mem_neighborFinset] at hz
      by_cases hz₁ : z ∈ V₁
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr
          ⟨fun h => h_adj_V1_C1 hz₁ hz.1 hC₂_ne (h ▸ hs₂), hz₁⟩)
      · exact Finset.mem_union_right _
          (h_adj_V2_inD hC₂_ne hs₂S hs₂C₂ (by simpa [V₂] using hz₁) hz.2)
    have hdisj_erase : Disjoint (V₁F.erase s₂) (compD C₂) :=
      Finset.disjoint_left.mpr fun z h1 h2 => by
        have hzD := (Finset.mem_filter.mp h2).1
        have h1' := Finset.mem_of_mem_erase h1
        simp only [V₁F, Finset.mem_insert] at h1'
        rcases h1' with rfl | rfl | hzS
        · exact (mem_partD.mp hzD).1 rfl
        · exact (mem_partD.mp hzD).2.1 rfl
        · rcases Finset.mem_union.mp (hSsub hzS) with hm | hy
          exacts [(mem_partD.mp hzD).2.2.1 (mem_partM.mp hm).1,
            (mem_partD.mp hzD).2.2.2 (mem_partY.mp hy).1]
    have heq_u1s2 : G.neighborFinset u₁ ∩ G.neighborFinset s₂ = (V₁F.erase s₂) ∪ compD C₂ := by
      refine Finset.eq_of_subset_of_card_le hsub_u1s2 ?_
      rw [Finset.card_union_of_disjoint hdisj_erase,
        Finset.card_erase_of_mem (by simp [V₁F, hs₂S])]
      have hm_le := hxy.card_partM_le (heq_dist2_u1 C₂ hC₂_ne s₂ hs₂)
      omega
    have hadj_of_erase : ∀ z ∈ V₁F.erase s₂, G.Adj s₂ z := fun z hz =>
      (G.mem_neighborFinset s₂ z).mp
        (Finset.mem_inter.mp (heq_u1s2.symm ▸ Finset.mem_union_left _ hz)).2
    have hs₂M : s₂ ∈ partM G x y := mem_partM.mpr
      ⟨(hadj_of_erase x (Finset.mem_erase.mpr ⟨fun h => hx_nS (h ▸ hs₂S), by simp [V₁F]⟩)).symm,
       (hadj_of_erase y (Finset.mem_erase.mpr ⟨fun h => hy_nS (h ▸ hs₂S), by simp [V₁F]⟩)).symm⟩
    have hbound : ∀ {w} {T : Finset V}, G.edist w s₂ = 2 →
        G.neighborFinset w ∩ G.neighborFinset s₂ ⊆ T ∪ compD C₂ →
        T.card + ((partD G x y).card - S.card + 1) < (partM G x y).card → False :=
      fun hdw hsub hlt => by
        have hc := (hxy.card_partM_le hdw).trans
          ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
        omega
    by_cases hS2 : 2 ≤ S.card
    · obtain ⟨s₁, hs₁⟩ := show (S.erase s₂).Nonempty by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hs₂S]
        omega
      rw [Finset.mem_erase] at hs₁
      have hadj_21 := hadj_of_erase s₁ (Finset.mem_erase.mpr ⟨hs₁.1, by simp [V₁F, hs₁.2]⟩)
      obtain ⟨v₁, hv₁D, hs₁v₁, hv₁_priv⟩ := hpriv s₁ hs₁.2
      refine hbound (w := v₁) (T := S.erase s₂) (edist_eq_two_iff_exists_common_neighbor.mpr
        ⟨fun h => (mem_partD.mp hv₁D).2.2.1 (h ▸ (mem_partM.mp hs₂M).1),
         fun h => hv₁_priv s₂ hs₂S (Ne.symm hs₁.1) h.symm, s₁, hs₁v₁.symm, hadj_21.symm⟩)
        (fun z hz => by
          rw [Finset.mem_inter, G.mem_neighborFinset, G.mem_neighborFinset] at hz
          by_cases hz₁ : z ∈ V₁
          · have hz₁' := hz₁
            simp only [V₁, Finset.mem_coe, V₁F, Finset.mem_insert] at hz₁'
            rcases hz₁' with hzx | hzy | hzS
            · exact ((mem_partD.mp hv₁D).2.2.1 (hzx ▸ hz.1.symm)).elim
            · exact ((mem_partD.mp hv₁D).2.2.2 (hzy ▸ hz.1.symm)).elim
            · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hz.2.ne.symm, hzS⟩)
          · exact Finset.mem_union_right _
              (h_adj_V2_inD hC₂_ne hs₂S hs₂C₂ (by simpa [V₂] using hz₁) hz.2))
        (by rw [Finset.card_erase_of_mem hs₂S]; omega)
    · have hS1 : S.card = 1 := by
        have hpos := Finset.card_pos.mpr ⟨s₂, hs₂S⟩
        omega
      have hS_eq : S = {s₂} := Finset.card_eq_one.mp hS1 |>.elim fun a ha =>
        (Finset.mem_singleton.mp (ha ▸ hs₂S)) ▸ ha
      obtain ⟨y₁, hy₁⟩ := hYne
      have hy₁V₂ : y₁ ∈ V₂ := by
        simp only [V₂, V₁, Set.mem_compl_iff, Finset.mem_coe, V₁F, hS_eq, Finset.mem_insert,
          Finset.mem_singleton, not_or]
        exact ⟨fun h => hxy.not_adj (h ▸ (mem_partY.mp hy₁).1.symm),
          (mem_partY.mp hy₁).1.ne.symm, fun h => (mem_partY.mp hy₁).2 (h ▸ (mem_partM.mp hs₂M).1)⟩
      have hy₁C₁ := mem_partM_or_partY_supp hxV₁ hyV₁ hxC₁ hyC₁ hy₁V₂ (.inr (.inr hy₁))
      refine hbound (w := y₁) (T := {y}) (edist_eq_two_iff_exists_common_neighbor.mpr
        ⟨fun h => (mem_partY.mp hy₁).2 (h ▸ (mem_partM.mp hs₂M).1),
         fun hadj => hC₂_ne (ConnectedComponent.eq_of_common_vertex hs₂C₂
           (C₁.mem_supp_of_adj_mem_supp hy₁C₁
             (bipartiteCutGraph_adj_right hy₁V₂ (by simp [V₁, V₁F, hs₂S]) hadj))),
         y, (mem_partY.mp hy₁).1.symm, (mem_partM.mp hs₂M).2⟩)
        (fun z hz => by
          rw [Finset.mem_inter, G.mem_neighborFinset, G.mem_neighborFinset] at hz
          by_cases hz₁ : z ∈ V₁
          · have hz₁' := hz₁
            simp only [V₁, Finset.mem_coe, V₁F, hS_eq, Finset.mem_insert,
              Finset.mem_singleton] at hz₁'
            rcases hz₁' with hzx | hzy | hzs₂
            · exact ((mem_partY.mp hy₁).2 (hzx ▸ hz.1.symm)).elim
            · rw [hzy]
              exact Finset.mem_union_left _ (Finset.mem_singleton_self y)
            · exact (hz.2.ne.symm hzs₂).elim
          · exact Finset.mem_union_right _
              (h_adj_V2_inD hC₂_ne hs₂S hs₂C₂ (by simpa [V₂] using hz₁) hz.2))
        (by rw [Finset.card_singleton, hS1]; omega)
  obtain ⟨c, hc⟩ := exists_fourCycle_bipartiteCutGraph hdisj hxV₁ hyV₁ hxy.ne hu₁V₂ hu₂V₂ hu₁₂
    (mem_partM.mp hu₁.1).1 (mem_partM.mp hu₁.1).2.symm
    (mem_partM.mp hu₂.1).2 (mem_partM.mp hu₂.1).1.symm
  exact ⟨hconnB, xB, c, hc⟩

/-- Subcase 2.2.1 (`S ∩ M ≠ ∅`): under the standing Section 3 hypotheses, `G` admits a
`2`-CIST-partition. -/
theorem hasCISTPartition_two_of_subcase221 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 7 ≤ Fintype.card V)
    (hmu : (Fintype.card V : ℕ∞) ≤ muTwo G) (hconn : G.Connected) {x y : V}
    (hxy : IsExtremalDistTwoPair G x y) (hYne : (partY G x y).Nonempty)
    {S : Finset V} (hS : IsOptimalDomSet G x y S) (hSM : (S ∩ partM G x y).Nonempty) :
    HasCISTPartition G 2 := by
  classical
  have ⟨hSsub, _, _, _⟩ := hS
  obtain ⟨_, hSD, hDm⟩ :=
    card_le_card_partD_neighbors_of_optimal_domSet hmu hxy hS Finset.Subset.rfl
  have hx_nS : x ∉ S := x_not_mem_domSet hxy.not_adj hSsub
  have hy_nS : y ∉ S := y_not_mem_domSet hSsub
  let V₁F : Finset V := insert x (insert y S)
  let V₁ : Set V := (V₁F : Set V)
  let V₂ : Set V := V₁ᶜ
  have hV₁_card : V₁F.card = S.card + 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy.ne, hx_nS]), Finset.card_insert_of_notMem hy_nS]
  have hxV₁ : x ∈ V₁ := by simp [V₁, V₁F]
  have hyV₁ : y ∈ V₁ := by simp [V₁, V₁F]
  by_cases hcut : ¬ (G.induce (V₁F : Set V)ᶜ).Preconnected
  · have hm_le : (partM G x y).card ≤ V₁F.card := by
      by_contra! hlt
      exact hcut ((isVertexConnected_iff.mp (isVertexConnected_card_partM hconn hxy)).2
        (by rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_lt]; exact hlt))
    exact hasCISTPartition_two_of_cut_card_partM hn hconn hxy (by omega) hxV₁ hyV₁ hcut
  · push Not at hcut
    have hdisj : Disjoint V₁ V₂ := disjoint_compl_right
    have huniv : V₁ ∪ V₂ = Set.univ := Set.union_compl_self V₁
    have hMS_ge2 : 2 ≤ (partM G x y \ S).card := by
      have hs := Finset.card_sdiff_add_card_inter (partM G x y) S
      have hi := Finset.card_le_card (Finset.inter_subset_right : partM G x y ∩ S ⊆ S)
      omega
    obtain ⟨u₁, hu₁, _, _, _⟩ := Finset.one_lt_card.mp (by omega : 1 < (partM G x y \ S).card)
    rw [Finset.mem_sdiff] at hu₁
    have hu₁V₂ : u₁ ∈ V₂ := by
      simp only [V₂, V₁, Set.mem_compl_iff, Finset.mem_coe, V₁F, Finset.mem_insert, not_or]
      exact ⟨fun h => G.loopless.irrefl x (h ▸ (mem_partM.mp hu₁.1).1),
        fun h => G.loopless.irrefl y (h ▸ (mem_partM.mp hu₁.1).2), hu₁.2⟩
    have hconn₁ : (G.induce V₁).Connected := by
      obtain ⟨s₀, hs₀⟩ := hSM
      rw [Finset.mem_inter] at hs₀
      have hs₀V₁ : s₀ ∈ V₁ := by simp [V₁, V₁F, hs₀.1]
      refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨y, hyV₁⟩, fun ⟨z, hz⟩ => ?_⟩
      simp only [V₁, Finset.mem_coe, V₁F, Finset.mem_insert] at hz
      rcases hz with hzx | hzy | hzS
      · have e₁ : (G.induce V₁).Adj ⟨y, hyV₁⟩ ⟨s₀, hs₀V₁⟩ := (mem_partM.mp hs₀.2).2
        have e₂ : (G.induce V₁).Adj ⟨s₀, hs₀V₁⟩ ⟨x, hxV₁⟩ := (mem_partM.mp hs₀.2).1.symm
        exact reachable_induce_of_val_eq hzx hxV₁ (e₁.reachable.trans e₂.reachable)
      · exact reachable_induce_of_val_eq hzy hyV₁ Reachable.rfl
      · rcases Finset.mem_union.mp (hSsub hzS) with hzM | hzY
        exacts [Adj.reachable (by simpa using (mem_partM.mp hzM).2),
          Adj.reachable (by simpa using (mem_partY.mp hzY).1)]
    have hconn₂ : (G.induce V₂).Connected := { preconnected := hcut, nonempty := ⟨⟨u₁, hu₁V₂⟩⟩ }
    obtain ⟨hconnB, cyc⟩ := bipartiteCutGraph_connected_subcase221 hmu hxy hYne hS hSM
    exact hasCISTPartition_two_of_connected_of_exists_cycle hdisj huniv hconn₁ hconn₂ hconnB cyc

/-! ### Subcase 2.2.2 (`S ∩ M = ∅`), Claim 3.6, and Propositions 3.2–3.3 -/

private lemma card_partD_nonadj_ge_of_inter_partM_eq_empty {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} {S : Finset V}
    (hS : IsOptimalDomSet G x y S) (hSM : S ∩ partM G x y = ∅) :
    ∀ u ∈ partM G x y, S.card ≤ ((partD G x y).filter fun v => ¬ G.Adj u v).card := by
  classical
  obtain ⟨hSsub, hC3, hC4, hC5⟩ := hS
  have hS_Y : S ⊆ partY G x y := fun s hs => by
    rcases Finset.mem_union.mp (hSsub hs) with hm | hy
    exacts [(Finset.notMem_empty s (hSM ▸ Finset.mem_inter.mpr ⟨hs, hm⟩)).elim, hy]
  intro u huM
  by_contra! hlt
  let R := (partD G x y).filter fun v => ¬ G.Adj u v
  let S' := insert u (R.image fun v => if hv : v ∈ partD G x y then (hC3 v hv).choose else u)
  have hS'sub : S' ⊆ partM G x y ∪ partY G x y := fun w hw => by
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact Finset.mem_union_left _ huM
    · obtain ⟨v, hvR, rfl⟩ := Finset.mem_image.mp hw'
      have hvD := (Finset.mem_filter.mp hvR).1
      split_ifs
      exact Finset.mem_union_right _ (hS_Y (hC3 v hvD).choose_spec.1)
  have hS'C3 : ∀ v ∈ partD G x y, ∃ s ∈ S', G.Adj s v := fun v hvD => by
    by_cases huv : G.Adj u v
    · exact ⟨u, Finset.mem_insert_self _ _, huv⟩
    · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨v, Finset.mem_filter.mpr ⟨hvD, huv⟩, by simp [hvD]⟩), (hC3 v hvD).choose_spec.2⟩
  have hmax := hC5 S' hS'sub hS'C3 (Nat.le_antisymm ((Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right Finset.card_image_le 1 |>.trans hlt)) (hC4 S' hS'sub hS'C3))
  have hpos : 0 < (S' ∩ partM G x y).card :=
    Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, huM⟩⟩
  rw [hSM, Finset.card_empty] at hmax
  omega

/-- Claim 3.6: when `S ∩ partM G x y = ∅`, every vertex `s ∈ S` has at least
`S.card + 1` neighbors in `partX G x y ∪ partY G x y ∪ partM G x y`. -/
theorem card_inter_partXYM_ge_of_inter_partM_eq_empty {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmu : (Fintype.card V : ℕ∞) ≤ muTwo G)
    {x y : V} (hxy : IsExtremalDistTwoPair G x y) {S : Finset V} (hS : IsOptimalDomSet G x y S)
    (hSM : S ∩ partM G x y = ∅) :
    ∀ s ∈ S,
      S.card + 1 ≤ (G.neighborFinset s ∩ (partM G x y ∪ partX G x y ∪ partY G x y)).card := by
  classical
  have ⟨hSsub, _, _, _⟩ := hS
  have hS_Y : S ⊆ partY G x y := fun s hs => by
    rcases Finset.mem_union.mp (hSsub hs) with hm | hy
    exacts [(Finset.notMem_empty s (hSM ▸ Finset.mem_inter.mpr ⟨hs, hm⟩)).elim, hy]
  have hDm := card_partD_add_two_le_card_partM hmu hxy.edist_eq_two
  have hR_ge := card_partD_nonadj_ge_of_inter_partM_eq_empty hS hSM
  intro s hs
  have hsY := hS_Y hs
  by_cases hall : ∀ u ∈ partM G x y, G.Adj u s
  · have hsub : partM G x y ⊆ G.neighborFinset s ∩ (partM G x y ∪ partX G x y ∪ partY G x y) :=
      fun u hu => Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s u).mpr (hall u hu).symm,
        Finset.mem_union_left _ (Finset.mem_union_left _ hu)⟩
    have hSD : S.card ≤ (partD G x y).card :=
      (card_le_card_partD_neighbors_of_optimal_domSet hmu hxy hS Finset.Subset.rfl).2.1
    have := Finset.card_le_card hsub
    omega
  · push Not at hall
    obtain ⟨u, huM, hu_n⟩ := hall
    have hd : G.edist u s = 2 := edist_eq_two_iff_exists_common_neighbor.mpr
      ⟨fun h => (mem_partY.mp hsY).2 (h ▸ (mem_partM.mp huM).1), hu_n, y,
       (mem_partM.mp huM).2.symm, (mem_partY.mp hsY).1⟩
    let N_D := (partD G x y).filter fun v => G.Adj u v
    let R_u := (partD G x y).filter fun v => ¬ G.Adj u v
    have hsub : G.neighborFinset u ∩ G.neighborFinset s ⊆ insert y
        (N_D ∪ (G.neighborFinset s ∩ (partM G x y ∪ partX G x y ∪ partY G x y))) :=
      fun z hz => by
        rw [Finset.mem_inter, G.mem_neighborFinset, G.mem_neighborFinset] at hz
        have hmem : z ∈ partX G x y ∨ z ∈ partM G x y ∨ z ∈ partY G x y →
            z ∈ N_D ∪ (G.neighborFinset s ∩ (partM G x y ∪ partX G x y ∪ partY G x y)) :=
          fun hp => Finset.mem_union_right _ (Finset.mem_inter.mpr
            ⟨(G.mem_neighborFinset s z).mpr hz.2, by
              rcases hp with hx | hm | hy
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ hx)
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ hm)
              · exact Finset.mem_union_right _ hy⟩)
        rcases eq_or_mem_part G x y z with rfl | rfl | hzM | hzX | hzY | hzD
        exacts [((mem_partY.mp hsY).2 hz.2.symm).elim, Finset.mem_insert_self _ _,
          Finset.mem_insert_of_mem (hmem (.inr (.inl hzM))),
          Finset.mem_insert_of_mem (hmem (.inl hzX)),
          Finset.mem_insert_of_mem (hmem (.inr (.inr hzY))),
          Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzD, hz.1⟩))]
    have hdisj_NR : Disjoint N_D R_u := Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hN : N_D ⊆ partD G x y := Finset.filter_subset _ _
    have hRu : R_u ⊆ partD G x y := Finset.filter_subset _ _
    have hle_D := Finset.card_le_card (Finset.union_subset hN hRu)
    rw [Finset.card_union_of_disjoint hdisj_NR] at hle_D
    have hR : S.card ≤ R_u.card := hR_ge u huM
    have hc := (hxy.card_partM_le hd).trans ((Finset.card_le_card hsub).trans
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) 1)))
    omega

/-- Proposition 3.2: in Subcase 2.2.2 with `|S| = |M| - 2` (so `|S| = |D|`),
if no set `({x, y, u₁} ∪ S) \ {s}` (`s ∈ S`) is an `m`-cut, then `G - ({x, y, u₁} ∪ S)` is
connected. -/
theorem connected_induce_compl_subcase222 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y u₁ : V} (hxy : IsExtremalDistTwoPair G x y) (hu₁ : u₁ ∈ partM G x y)
    (hDne : (partD G x y).Nonempty) (hM : 3 ≤ (partM G x y).card)
    {S : Finset V} (hS : IsOptimalDomSet G x y S) (hSM : S ∩ partM G x y = ∅)
    (hSD_eq : S.card = (partD G x y).card)
    (hno_cut : ∀ s ∈ S,
      (G.induce (((insert x (insert y (insert u₁ S))).erase s : Finset V) : Set V)ᶜ).Preconnected) :
    (G.induce ((insert x (insert y (insert u₁ S)) : Finset V) : Set V)ᶜ).Connected := by
  classical
  have ⟨hSsub, _, _, _⟩ := hS
  have hpriv := exists_private_neighbor_of_optimal_domSet hS
  have hR_ge := card_partD_nonadj_ge_of_inter_partM_eq_empty hS hSM
  have hS_Y : S ⊆ partY G x y := fun s hs => by
    rcases Finset.mem_union.mp (hSsub hs) with hm | hy
    exacts [(Finset.notMem_empty s (hSM ▸ Finset.mem_inter.mpr ⟨hs, hm⟩)).elim, hy]
  have hDM_no : ∀ u ∈ partM G x y, ∀ v ∈ partD G x y, ¬ G.Adj u v := fun u huM v hvD => by
    have heq := Finset.eq_of_subset_of_card_le
      (Finset.filter_subset (fun w => ¬ G.Adj u w) (partD G x y)) (hSD_eq ▸ hR_ge u huM)
    exact (Finset.mem_filter.mp (heq.symm ▸ hvD :
      v ∈ (partD G x y).filter fun w => ¬ G.Adj u w)).2
  obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hu₁]; omega : 0 < ((partM G x y).erase u₁).card)
  rw [Finset.mem_erase] at hu₂
  let V₁F : Finset V := insert x (insert y (insert u₁ S))
  let V₂ : Set V := (V₁F : Set V)ᶜ
  have hu₂V₂ : u₂ ∈ V₂ := by
    simp only [V₂, Set.mem_compl_iff, Finset.mem_coe, V₁F, Finset.mem_insert, not_or]
    exact ⟨fun h => G.loopless.irrefl x (h ▸ (mem_partM.mp hu₂.2).1),
      fun h => G.loopless.irrefl y (h ▸ (mem_partM.mp hu₂.2).2), hu₂.1,
      fun h => (mem_partY.mp (hS_Y h)).2 (mem_partM.mp hu₂.2).1⟩
  refine { preconnected := ?_, nonempty := ⟨⟨u₂, hu₂V₂⟩⟩ }
  by_contra hnc
  obtain ⟨v₁, hv₁D⟩ := hDne
  have hv₁V₂ : v₁ ∈ V₂ := fun hv₁ => by
    simp only [Finset.mem_coe, V₁F, Finset.mem_insert] at hv₁
    rcases hv₁ with rfl | rfl | rfl | hs'
    exacts [(mem_partD.mp hv₁D).1 rfl, (mem_partD.mp hv₁D).2.1 rfl,
      (mem_partD.mp hv₁D).2.2.1 (mem_partM.mp hu₁).1,
      (mem_partD.mp hv₁D).2.2.2 (mem_partY.mp (hS_Y hs')).1]
  let f : ↥S → ↥(partD G x y) := fun ⟨s, hs⟩ =>
    ⟨(hpriv s hs).choose, (hpriv s hs).choose_spec.1⟩
  have hfinj : Injective f := fun ⟨s, hs⟩ ⟨s', hs'⟩ heq => by
    by_contra hne
    have hveq : (hpriv s hs).choose = (hpriv s' hs').choose := congrArg Subtype.val heq
    exact (hpriv s hs).choose_spec.2.2 s' hs' (fun h => hne (Subtype.ext h.symm))
      (hveq ▸ (hpriv s' hs').choose_spec.2.1)
  obtain ⟨⟨s₁, hs₁⟩, hs₁_eq⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hfinj, by rw [Fintype.card_coe, Fintype.card_coe, hSD_eq]⟩).2 ⟨v₁, hv₁D⟩
  have hv₁_spec := (hpriv s₁ hs₁).choose_spec
  have hveq : (hpriv s₁ hs₁).choose = v₁ := congrArg Subtype.val hs₁_eq
  have hs₁v₁ : G.Adj s₁ v₁ := hveq ▸ hv₁_spec.2.1
  have hv₁_priv : ∀ s' ∈ S, s' ≠ s₁ → ¬ G.Adj s' v₁ := fun s' hs' hne hadj =>
    hv₁_spec.2.2 s' hs' hne (hveq ▸ hadj)
  let C₁ := (G.induce V₂).connectedComponentMk ⟨v₁, hv₁V₂⟩
  obtain ⟨b, hb⟩ : ∃ b : ↥V₂, b ∉ C₁.supp := by
    by_contra! hall
    exact hnc fun a c => C₁.reachable_of_mem_supp (hall a) (hall c)
  let C₂ := (G.induce V₂).connectedComponentMk b
  have hC₁₂ : C₁ ≠ C₂ := fun h => hb (h ▸ (rfl : b ∈ C₂.supp))
  obtain ⟨q⟩ := hno_cut s₁ hs₁ ⟨b.1, fun h => b.2 (Finset.erase_subset s₁ V₁F h)⟩
    ⟨v₁, fun h => hv₁V₂ (Finset.erase_subset s₁ V₁F h)⟩
  let hom : G.induce ((V₁F.erase s₁ : Finset V) : Set V)ᶜ →g G :=
    { toFun := Subtype.val, map_rel' := fun h => h }
  have hp_av : ∀ w ∈ (q.map hom).support, w ∉ ((V₁F : Set V) \ {s₁}) := by
    intro w hw ⟨hw1, hws⟩
    rw [Walk.support_map, List.mem_map] at hw
    obtain ⟨w', _, rfl⟩ := hw
    exact w'.2 (Finset.mem_erase.mpr ⟨hws, hw1⟩)
  obtain ⟨w, hwC₂, hs₁w⟩ := exists_mem_supp_adj_of_walk_avoiding (C := C₂)
    (b := ⟨v₁, hv₁V₂⟩) (fun h => hC₁₂ (ConnectedComponent.eq_of_common_vertex rfl h)) rfl
    (q.map hom) hp_av ⟨b, rfl, rfl⟩
  have hd_v₁w : G.edist v₁ w.1 = 2 := edist_eq_two_iff_exists_common_neighbor.mpr
    ⟨fun h => hC₁₂ (ConnectedComponent.eq_of_common_vertex rfl
        ((Subtype.ext h : (⟨v₁, hv₁V₂⟩ : ↥V₂) = w) ▸ hwC₂)),
     fun h => hC₁₂ (ConnectedComponent.eq_of_common_vertex rfl
        (C₂.mem_supp_of_adj_mem_supp hwC₂ (h.symm : (G.induce V₂).Adj w ⟨v₁, hv₁V₂⟩))),
     s₁, hs₁v₁.symm, hs₁w⟩
  have hsub : G.neighborFinset v₁ ∩ G.neighborFinset w.1 ⊆ {s₁} := fun z hz => by
    rw [Finset.mem_inter, G.mem_neighborFinset, G.mem_neighborFinset] at hz
    by_cases hz₂ : z ∈ V₂
    · let z' : ↥V₂ := ⟨z, hz₂⟩
      have e₁ : (G.induce V₂).Adj ⟨v₁, hv₁V₂⟩ z' := hz.1
      have e₂ : (G.induce V₂).Adj w z' := hz.2
      exact (hC₁₂ (ConnectedComponent.eq_of_common_vertex
        (C₁.mem_supp_of_adj_mem_supp rfl e₁) (C₂.mem_supp_of_adj_mem_supp hwC₂ e₂))).elim
    · have hz₁ : z ∈ V₁F := by simpa [V₂] using hz₂
      simp only [V₁F, Finset.mem_insert] at hz₁
      rcases hz₁ with hzx | hzy | hzu₁ | hzS
      · exact ((mem_partD.mp hv₁D).2.2.1 (hzx ▸ hz.1.symm)).elim
      · exact ((mem_partD.mp hv₁D).2.2.2 (hzy ▸ hz.1.symm)).elim
      · exact (hDM_no u₁ hu₁ v₁ hv₁D (hzu₁ ▸ hz.1).symm).elim
      · by_cases hzs : z = s₁
        · exact hzs ▸ Finset.mem_singleton_self s₁
        · exact (hv₁_priv z hzS hzs hz.1.symm).elim
  have hle := (hxy.card_partM_le hd_v₁w).trans (Finset.card_le_card hsub)
  rw [Finset.card_singleton] at hle
  omega

/-- Proposition 3.3: in Subcase 2.2.2 with `|S| = |M| - 2` (so `|S| = |D|`),
the bipartite cut subgraph `bipartiteCutGraph G V₁² V₂²` is connected and contains a cycle (hence
has no tree component). -/
theorem bipartiteCutGraph_connected_subcase222 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmu : (Fintype.card V : ℕ∞) ≤ muTwo G)
    (hconn : G.Connected) {x y u₁ : V} (hxy : IsExtremalDistTwoPair G x y)
    (hu₁ : u₁ ∈ partM G x y) (hDne : (partD G x y).Nonempty) (hM : 3 ≤ (partM G x y).card)
    {S : Finset V} (hS : IsOptimalDomSet G x y S) (hSM : S ∩ partM G x y = ∅)
    (hSD_eq : S.card = (partD G x y).card) (hSm2 : S.card = (partM G x y).card - 2) :
    let V₁ : Set V := ((insert x (insert y (insert u₁ S)) : Finset V) : Set V)
    (bipartiteCutGraph G V₁ V₁ᶜ).Connected ∧
      ∃ (z : ↥(V₁ ∪ V₁ᶜ)) (c : (bipartiteCutGraph G V₁ V₁ᶜ).Walk z z), c.IsCycle := by
  classical
  have ⟨hSsub, hC3, _, _⟩ := hS
  have hR_ge := card_partD_nonadj_ge_of_inter_partM_eq_empty hS hSM
  have hS_deg := card_inter_partXYM_ge_of_inter_partM_eq_empty hmu hxy hS hSM
  have hS_Y : S ⊆ partY G x y := fun s hs => by
    rcases Finset.mem_union.mp (hSsub hs) with hm | hy
    exacts [(Finset.notMem_empty s (hSM ▸ Finset.mem_inter.mpr ⟨hs, hm⟩)).elim, hy]
  have hx_nS : x ∉ S := fun h => hxy.not_adj (mem_partY.mp (hS_Y h)).1.symm
  have hy_nS : y ∉ S := fun h => G.loopless.irrefl y (mem_partY.mp (hS_Y h)).1
  have hu₁_nS : u₁ ∉ S := fun h => (mem_partY.mp (hS_Y h)).2 (mem_partM.mp hu₁).1
  have hDM_no : ∀ u ∈ partM G x y, ∀ v ∈ partD G x y, ¬ G.Adj u v := fun u huM v hvD => by
    have heq := Finset.eq_of_subset_of_card_le
      (Finset.filter_subset (fun w => ¬ G.Adj u w) (partD G x y)) (hSD_eq ▸ hR_ge u huM)
    exact (Finset.mem_filter.mp (heq.symm ▸ hvD :
      v ∈ (partD G x y).filter fun w => ¬ G.Adj u w)).2
  obtain ⟨u₂, hu₂, u₃, hu₃, hu₂₃⟩ := Finset.one_lt_card.mp
    (by rw [Finset.card_erase_of_mem hu₁]; omega : 1 < ((partM G x y).erase u₁).card)
  rw [Finset.mem_erase] at hu₂ hu₃
  let V₁F : Finset V := insert x (insert y (insert u₁ S))
  let V₁ : Set V := (V₁F : Set V)
  let V₂ : Set V := V₁ᶜ
  have hxV₁ : x ∈ V₁ := by simp [V₁, V₁F]
  have hyV₁ : y ∈ V₁ := by simp [V₁, V₁F]
  have hu₁V₁ : u₁ ∈ V₁ := by simp [V₁, V₁F]
  have hM_V₂ : ∀ u ∈ partM G x y, u ≠ u₁ → u ∈ V₂ := fun u huM hu_ne => by
    simp only [V₂, V₁, Set.mem_compl_iff, Finset.mem_coe, V₁F, Finset.mem_insert, not_or]
    exact ⟨fun h => G.loopless.irrefl x (h ▸ (mem_partM.mp huM).1),
      fun h => G.loopless.irrefl y (h ▸ (mem_partM.mp huM).2), hu_ne,
      fun h => (mem_partY.mp (hS_Y h)).2 (mem_partM.mp huM).1⟩
  have hu₂V₂ : u₂ ∈ V₂ := hM_V₂ u₂ hu₂.2 hu₂.1
  have hu₃V₂ : u₃ ∈ V₂ := hM_V₂ u₃ hu₃.2 hu₃.1
  have hu₁_nbr : ∃ w ∈ V₂, G.Adj u₁ w := by
    by_contra! hno
    have hsub_u1 : G.neighborFinset u₁ ⊆ insert x (insert y S) := fun w hw => by
      rw [G.mem_neighborFinset] at hw
      by_contra hw'
      have hwV₁ : w ∈ V₁F := by by_contra hw2; exact hno w hw2 hw
      simp only [V₁F, Finset.mem_insert] at hwV₁
      rcases hwV₁ with rfl | rfl | rfl | hwS
      exacts [hw' (Finset.mem_insert_self _ _),
        hw' (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
        G.loopless.irrefl w hw, hw' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hwS))]
    have hdeg_u1 := le_degree_of_isVertexConnected (isVertexConnected_card_partM hconn hxy) u₁
    have hcard_ins : (insert x (insert y S)).card = (partM G x y).card := by
      rw [Finset.card_insert_of_notMem (by simp [hxy.ne, hx_nS]),
        Finset.card_insert_of_notMem hy_nS]
      omega
    have heq_u1 : G.neighborFinset u₁ = insert x (insert y S) := Finset.eq_of_subset_of_card_le
      hsub_u1 (by rw [hcard_ins, card_neighborFinset_eq_degree]; exact hdeg_u1)
    obtain ⟨v₁, hv₁D⟩ := hDne
    obtain ⟨s₁, hs₁, hs₁v₁⟩ := hC3 v₁ hv₁D
    have hd_v₁y : G.edist v₁ y = 2 := edist_eq_two_iff_exists_common_neighbor.mpr
      ⟨(mem_partD.mp hv₁D).2.1, fun h => (mem_partD.mp hv₁D).2.2.2 h.symm, s₁, hs₁v₁.symm,
       (mem_partY.mp (hS_Y hs₁)).1.symm⟩
    have hsub_vy : G.neighborFinset v₁ ∩ G.neighborFinset y ⊆ partY G x y := fun w hw => by
      rw [Finset.mem_inter, G.mem_neighborFinset, G.mem_neighborFinset] at hw
      have hwy := (G.mem_neighborFinset y w).mpr hw.2
      rw [← partM_union_partY G x y] at hwy
      rcases Finset.mem_union.mp hwy with hwM | hwY
      exacts [(hDM_no w hwM v₁ hv₁D hw.1.symm).elim, hwY]
    have hm_le_Y := (hxy.card_partM_le hd_v₁y).trans (Finset.card_le_card hsub_vy)
    obtain ⟨y', hy'⟩ : (partY G x y \ S).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hS_Y]
      omega
    rw [Finset.mem_sdiff] at hy'
    have hy'_n : y' ∉ insert x (insert y S) := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun h => hxy.not_adj (h ▸ (mem_partY.mp hy'.1).1.symm),
        (mem_partY.mp hy'.1).1.ne.symm, hy'.2⟩
    have hd_u1y' : G.edist u₁ y' = 2 := edist_eq_two_iff_exists_common_neighbor.mpr
      ⟨fun h => (mem_partY.mp hy'.1).2 (h ▸ (mem_partM.mp hu₁).1),
       fun h => hy'_n (heq_u1 ▸ (G.mem_neighborFinset u₁ y').mpr h),
       y, (mem_partM.mp hu₁).2.symm, (mem_partY.mp hy'.1).1⟩
    have hsub_u1y' : G.neighborFinset u₁ ∩ G.neighborFinset y' ⊆ insert y S := fun z hz => by
      rw [Finset.mem_inter, G.mem_neighborFinset, G.mem_neighborFinset] at hz
      have hzu := heq_u1 ▸ (G.mem_neighborFinset u₁ z).mpr hz.1
      rcases Finset.mem_insert.mp hzu with rfl | hzyS
      exacts [((mem_partY.mp hy'.1).2 hz.2.symm).elim, hzyS]
    have hc := (hxy.card_partM_le hd_u1y').trans (Finset.card_le_card hsub_u1y')
    rw [Finset.card_insert_of_notMem hy_nS] at hc
    omega
  obtain ⟨w₀, hw₀V₂, hu₁w₀⟩ := hu₁_nbr
  let B := bipartiteCutGraph G V₁ V₂
  let xB : ↥(V₁ ∪ V₂) := ⟨x, Set.mem_union_left V₂ hxV₁⟩
  let yB : ↥(V₁ ∪ V₂) := ⟨y, Set.mem_union_left V₂ hyV₁⟩
  let u₁B : ↥(V₁ ∪ V₂) := ⟨u₁, Set.mem_union_left V₂ hu₁V₁⟩
  let C₁ := B.connectedComponentMk xB
  have hxC₁ : xB ∈ C₁.supp := rfl
  have hyC₁ : yB ∈ C₁.supp := C₁.mem_supp_of_adj_mem_supp
    (C₁.mem_supp_of_adj_mem_supp hxC₁
      (bipartiteCutGraph_adj_left hxV₁ hu₂V₂ (mem_partM.mp hu₂.2).1))
    (bipartiteCutGraph_adj_right hu₂V₂ hyV₁ (mem_partM.mp hu₂.2).2.symm)
  have hS_C₁ : ∀ s (hs : s ∈ S),
      (⟨s, Set.mem_union_left V₂ (by simp [V₁, V₁F, hs])⟩ : ↥(V₁ ∪ V₂)) ∈ C₁.supp :=
    fun s hs => by
      have her_lt : ((insert u₁ S).erase s).card <
          (G.neighborFinset s ∩ (partM G x y ∪ partX G x y ∪ partY G x y)).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hs),
          Finset.card_insert_of_notMem hu₁_nS]
        exact hS_deg s hs
      obtain ⟨z, hz1, hz2⟩ : ∃ z ∈ G.neighborFinset s ∩
          (partM G x y ∪ partX G x y ∪ partY G x y), z ∉ (insert u₁ S).erase s := by
        by_contra! hsub
        exact (Finset.card_le_card hsub).not_gt her_lt
      rw [Finset.mem_inter, G.mem_neighborFinset] at hz1
      have hzV₂ : z ∈ V₂ := fun h1 => by
        simp only [V₁, Finset.mem_coe, V₁F, Finset.mem_insert] at h1
        rcases h1 with hzx | hzy | hzu₁ | hzS
        · exact (mem_partY.mp (hS_Y hs)).2 (hzx ▸ hz1.1.symm)
        · rcases Finset.mem_union.mp hz1.2 with hmx | hy
          · rcases Finset.mem_union.mp hmx with hm | hx
            exacts [G.loopless.irrefl y (mem_partM.mp (hzy ▸ hm)).2,
              hxy.not_adj (mem_partX.mp (hzy ▸ hx)).1]
          · exact G.loopless.irrefl y (mem_partY.mp (hzy ▸ hy)).1
        · exact hz2 (Finset.mem_erase.mpr ⟨hz1.1.ne.symm, hzu₁ ▸ Finset.mem_insert_self _ _⟩)
        · exact hz2 (Finset.mem_erase.mpr ⟨hz1.1.ne.symm, Finset.mem_insert_of_mem hzS⟩)
      have hz_part : z ∈ partX G x y ∨ z ∈ partM G x y ∨ z ∈ partY G x y := by
        rcases Finset.mem_union.mp hz1.2 with hmx | hy
        · rcases Finset.mem_union.mp hmx with hm | hx
          exacts [.inr (.inl hm), .inl hx]
        · exact .inr (.inr hy)
      exact C₁.mem_supp_of_adj_mem_supp
        (mem_partM_or_partY_supp hxV₁ hyV₁ hxC₁ hyC₁ hzV₂ hz_part)
        (bipartiteCutGraph_adj_right hzV₂ (by simp [V₁, V₁F, hs]) hz1.1.symm)
  have hV₂_C₁ : ∀ w (hw : w ∈ V₂),
      (⟨w, Set.mem_union_right V₁ hw⟩ : ↥(V₁ ∪ V₂)) ∈ C₁.supp := fun w hw => by
    rcases eq_or_mem_part G x y w with rfl | rfl | hwM | hwX | hwY | hwD
    exacts [(hw hxV₁).elim, (hw hyV₁).elim,
      mem_partM_or_partY_supp hxV₁ hyV₁ hxC₁ hyC₁ hw (.inr (.inl hwM)),
      mem_partM_or_partY_supp hxV₁ hyV₁ hxC₁ hyC₁ hw (.inl hwX),
      mem_partM_or_partY_supp hxV₁ hyV₁ hxC₁ hyC₁ hw (.inr (.inr hwY)),
      let ⟨s, hsS, hsv⟩ := hC3 w hwD
      C₁.mem_supp_of_adj_mem_supp (hS_C₁ s hsS)
        (bipartiteCutGraph_adj_left (by simp [V₁, V₁F, hsS]) hw hsv)]
  have hu₁C₁ : u₁B ∈ C₁.supp :=
    C₁.mem_supp_of_adj_mem_supp (hV₂_C₁ w₀ hw₀V₂)
      (bipartiteCutGraph_adj_right hw₀V₂ hu₁V₁ hu₁w₀.symm)
  have hconnB : B.Connected := (connected_iff_exists_forall_reachable _).mpr ⟨xB, fun ⟨z, hz⟩ =>
    C₁.reachable_of_mem_supp hxC₁ (by
      by_cases hz₁ : z ∈ V₁
      · have hz₁' := hz₁
        simp only [V₁, Finset.mem_coe, V₁F, Finset.mem_insert] at hz₁'
        rcases hz₁' with rfl | rfl | rfl | hzS
        exacts [hxC₁, hyC₁, hu₁C₁, hS_C₁ z hzS]
      · exact hV₂_C₁ z (by simpa [V₂] using hz₁))⟩
  obtain ⟨c, hc⟩ := exists_fourCycle_bipartiteCutGraph disjoint_compl_right
    hxV₁ hyV₁ hxy.ne hu₂V₂ hu₃V₂ hu₂₃
    (mem_partM.mp hu₂.2).1 (mem_partM.mp hu₂.2).2.symm
    (mem_partM.mp hu₃.2).2 (mem_partM.mp hu₃.2).1.symm
  exact ⟨hconnB, xB, c, hc⟩

/-- Subcase 2.2.2 (`S ∩ M = ∅`): under the standing Section 3 hypotheses, `G` admits a
`2`-CIST-partition. -/
theorem hasCISTPartition_two_of_subcase222 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 7 ≤ Fintype.card V)
    (hmu : (Fintype.card V : ℕ∞) ≤ muTwo G) (hconn : G.Connected) {x y : V}
    (hxy : IsExtremalDistTwoPair G x y) (hDne : (partD G x y).Nonempty)
    (hM : 3 ≤ (partM G x y).card) {S : Finset V} (hS : IsOptimalDomSet G x y S)
    (hSM : S ∩ partM G x y = ∅) :
    HasCISTPartition G 2 := by
  classical
  have ⟨hSsub, hC3, _, _⟩ := hS
  have hS_deg := card_inter_partXYM_ge_of_inter_partM_eq_empty hmu hxy hS hSM
  obtain ⟨_, hSD, hDm⟩ :=
    card_le_card_partD_neighbors_of_optimal_domSet hmu hxy hS Finset.Subset.rfl
  have hS_Y : S ⊆ partY G x y := fun s hs => by
    rcases Finset.mem_union.mp (hSsub hs) with hm | hy
    exacts [(Finset.notMem_empty s (hSM ▸ Finset.mem_inter.mpr ⟨hs, hm⟩)).elim, hy]
  have hx_nS : x ∉ S := fun h => hxy.not_adj (mem_partY.mp (hS_Y h)).1.symm
  have hy_nS : y ∉ S := fun h => G.loopless.irrefl y (mem_partY.mp (hS_Y h)).1
  obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by omega : 0 < (partM G x y).card)
  obtain ⟨u₂, hu₂, u₃, hu₃, hu₂₃⟩ := Finset.one_lt_card.mp
    (by rw [Finset.card_erase_of_mem hu₁]; omega : 1 < ((partM G x y).erase u₁).card)
  rw [Finset.mem_erase] at hu₂ hu₃
  have hu₁_nS : u₁ ∉ S := fun h => (mem_partY.mp (hS_Y h)).2 (mem_partM.mp hu₁).1
  have hx_u1 : x ≠ u₁ := fun h => G.loopless.irrefl x (h ▸ (mem_partM.mp hu₁).1)
  have hy_u1 : y ≠ u₁ := fun h => G.loopless.irrefl y (h ▸ (mem_partM.mp hu₁).2)
  let V₁F : Finset V := insert x (insert y (insert u₁ S))
  let V₁ : Set V := (V₁F : Set V)
  let V₂ : Set V := V₁ᶜ
  have hV₁_card : V₁F.card = S.card + 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy.ne, hx_u1, hx_nS]),
      Finset.card_insert_of_notMem (by simp [hy_u1, hy_nS]), Finset.card_insert_of_notMem hu₁_nS]
  have hxV₁ : x ∈ V₁ := by simp [V₁, V₁F]
  have hyV₁ : y ∈ V₁ := by simp [V₁, V₁F]
  have hu₁V₁ : u₁ ∈ V₁ := by simp [V₁, V₁F]
  have hM_V₂ : ∀ u ∈ partM G x y, u ≠ u₁ → u ∈ V₂ := fun u huM hu_ne => by
    simp only [V₂, V₁, Set.mem_compl_iff, Finset.mem_coe, V₁F, Finset.mem_insert, not_or]
    exact ⟨fun h => G.loopless.irrefl x (h ▸ (mem_partM.mp huM).1),
      fun h => G.loopless.irrefl y (h ▸ (mem_partM.mp huM).2), hu_ne,
      fun h => (mem_partY.mp (hS_Y h)).2 (mem_partM.mp huM).1⟩
  have hu₂V₂ : u₂ ∈ V₂ := hM_V₂ u₂ hu₂.2 hu₂.1
  have hu₃V₂ : u₃ ∈ V₂ := hM_V₂ u₃ hu₃.2 hu₃.1
  have hdisj : Disjoint V₁ V₂ := disjoint_compl_right
  have huniv : V₁ ∪ V₂ = Set.univ := Set.union_compl_self V₁
  have hconn₁ : (G.induce V₁).Connected :=
    (connected_iff_exists_forall_reachable _).mpr ⟨⟨y, hyV₁⟩, fun ⟨z, hz⟩ => by
      simp only [V₁, Finset.mem_coe, V₁F, Finset.mem_insert] at hz
      rcases hz with hzx | hzy | hzu₁ | hzS
      · let e₁ : (G.induce V₁).Adj ⟨y, hyV₁⟩ ⟨u₁, hu₁V₁⟩ := (mem_partM.mp hu₁).2
        let e₂ : (G.induce V₁).Adj ⟨u₁, hu₁V₁⟩ ⟨x, hxV₁⟩ := (mem_partM.mp hu₁).1.symm
        exact reachable_induce_of_val_eq hzx hxV₁ (e₁.reachable.trans e₂.reachable)
      · exact reachable_induce_of_val_eq hzy hyV₁ Reachable.rfl
      · exact reachable_induce_of_val_eq hzu₁ hu₁V₁ (Adj.reachable (mem_partM.mp hu₁).2)
      · exact Adj.reachable (by simpa using (mem_partY.mp (hS_Y hzS)).1)⟩
  by_cases hS_lt : S.card + 3 ≤ (partM G x y).card
  · by_cases hcut : ¬ (G.induce (V₁F : Set V)ᶜ).Preconnected
    · have hm_le : (partM G x y).card ≤ V₁F.card := by
        by_contra! hlt
        exact hcut ((isVertexConnected_iff.mp (isVertexConnected_card_partM hconn hxy)).2
          (by rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_lt]; exact hlt))
      exact hasCISTPartition_two_of_cut_card_partM hn hconn hxy (by omega) hxV₁ hyV₁ hcut
    · push Not at hcut
      have hdeg := le_degree_of_isVertexConnected (isVertexConnected_card_partM hconn hxy) u₁
      have hsub_ne : (G.neighborFinset u₁ \ V₁F).Nonempty := by
        rw [← Finset.card_pos]
        have hle : (G.neighborFinset u₁ ∩ V₁F).card ≤ (V₁F.erase u₁).card := Finset.card_le_card
          fun w hw => Finset.mem_erase.mpr ⟨((G.mem_neighborFinset u₁ w).mp
            (Finset.mem_inter.mp hw).1).ne.symm, (Finset.mem_inter.mp hw).2⟩
        have her := Finset.card_erase_of_mem (by simp [V₁F] : u₁ ∈ V₁F)
        have hs := Finset.card_sdiff_add_card_inter (G.neighborFinset u₁) V₁F
        rw [card_neighborFinset_eq_degree] at hs
        omega
      obtain ⟨w₀, hw₀⟩ := hsub_ne
      rw [Finset.mem_sdiff, G.mem_neighborFinset] at hw₀
      have hw₀V₂ : w₀ ∈ V₂ := by simpa [V₂, V₁] using hw₀.2
      have hconn₂ : (G.induce V₂).Connected := { preconnected := hcut, nonempty := ⟨⟨u₂, hu₂V₂⟩⟩ }
      let B := bipartiteCutGraph G V₁ V₂
      let xB : ↥(V₁ ∪ V₂) := ⟨x, Set.mem_union_left V₂ hxV₁⟩
      let yB : ↥(V₁ ∪ V₂) := ⟨y, Set.mem_union_left V₂ hyV₁⟩
      let u₁B : ↥(V₁ ∪ V₂) := ⟨u₁, Set.mem_union_left V₂ hu₁V₁⟩
      let C₁ := B.connectedComponentMk xB
      have hxC₁ : xB ∈ C₁.supp := rfl
      have hyC₁ : yB ∈ C₁.supp := C₁.mem_supp_of_adj_mem_supp
        (C₁.mem_supp_of_adj_mem_supp hxC₁
          (bipartiteCutGraph_adj_left hxV₁ hu₂V₂ (mem_partM.mp hu₂.2).1))
        (bipartiteCutGraph_adj_right hu₂V₂ hyV₁ (mem_partM.mp hu₂.2).2.symm)
      have hS_C₁ : ∀ s (hs : s ∈ S),
          (⟨s, Set.mem_union_left V₂ (by simp [V₁, V₁F, hs])⟩ : ↥(V₁ ∪ V₂)) ∈ C₁.supp :=
        fun s hs => by
          have her_lt : ((insert u₁ S).erase s).card <
              (G.neighborFinset s ∩ (partM G x y ∪ partX G x y ∪ partY G x y)).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hs),
              Finset.card_insert_of_notMem hu₁_nS]
            exact hS_deg s hs
          obtain ⟨z, hz1, hz2⟩ : ∃ z ∈ G.neighborFinset s ∩
              (partM G x y ∪ partX G x y ∪ partY G x y), z ∉ (insert u₁ S).erase s := by
            by_contra! hsub
            exact (Finset.card_le_card hsub).not_gt her_lt
          rw [Finset.mem_inter, G.mem_neighborFinset] at hz1
          have hzV₂ : z ∈ V₂ := fun h1 => by
            simp only [V₁, Finset.mem_coe, V₁F, Finset.mem_insert] at h1
            rcases h1 with hzx | hzy | hzu₁ | hzS
            · exact (mem_partY.mp (hS_Y hs)).2 (hzx ▸ hz1.1.symm)
            · rcases Finset.mem_union.mp hz1.2 with hmx | hy
              · rcases Finset.mem_union.mp hmx with hm | hx
                exacts [G.loopless.irrefl y (mem_partM.mp (hzy ▸ hm)).2,
                  hxy.not_adj (mem_partX.mp (hzy ▸ hx)).1]
              · exact G.loopless.irrefl y (mem_partY.mp (hzy ▸ hy)).1
            · exact hz2 (Finset.mem_erase.mpr ⟨hz1.1.ne.symm, hzu₁ ▸ Finset.mem_insert_self _ _⟩)
            · exact hz2 (Finset.mem_erase.mpr ⟨hz1.1.ne.symm, Finset.mem_insert_of_mem hzS⟩)
          have hz_part : z ∈ partX G x y ∨ z ∈ partM G x y ∨ z ∈ partY G x y := by
            rcases Finset.mem_union.mp hz1.2 with hmx | hy
            · rcases Finset.mem_union.mp hmx with hm | hx
              exacts [.inr (.inl hm), .inl hx]
            · exact .inr (.inr hy)
          exact C₁.mem_supp_of_adj_mem_supp
            (mem_partM_or_partY_supp hxV₁ hyV₁ hxC₁ hyC₁ hzV₂ hz_part)
            (bipartiteCutGraph_adj_right hzV₂ (by simp [V₁, V₁F, hs]) hz1.1.symm)
      have hV₂_C₁ : ∀ w (hw : w ∈ V₂),
          (⟨w, Set.mem_union_right V₁ hw⟩ : ↥(V₁ ∪ V₂)) ∈ C₁.supp := fun w hw => by
        rcases eq_or_mem_part G x y w with rfl | rfl | hwM | hwX | hwY | hwD
        exacts [(hw hxV₁).elim, (hw hyV₁).elim,
          mem_partM_or_partY_supp hxV₁ hyV₁ hxC₁ hyC₁ hw (.inr (.inl hwM)),
          mem_partM_or_partY_supp hxV₁ hyV₁ hxC₁ hyC₁ hw (.inl hwX),
          mem_partM_or_partY_supp hxV₁ hyV₁ hxC₁ hyC₁ hw (.inr (.inr hwY)),
          let ⟨s, hsS, hsv⟩ := hC3 w hwD
          C₁.mem_supp_of_adj_mem_supp (hS_C₁ s hsS)
            (bipartiteCutGraph_adj_left (by simp [V₁, V₁F, hsS]) hw hsv)]
      have hu₁C₁ : u₁B ∈ C₁.supp :=
        C₁.mem_supp_of_adj_mem_supp (hV₂_C₁ w₀ hw₀V₂)
          (bipartiteCutGraph_adj_right hw₀V₂ hu₁V₁ hw₀.1.symm)
      have hconnB : B.Connected := (connected_iff_exists_forall_reachable _).mpr ⟨xB, fun ⟨z, hz⟩ =>
        C₁.reachable_of_mem_supp hxC₁ (by
          by_cases hz₁ : z ∈ V₁
          · have hz₁' := hz₁
            simp only [V₁, Finset.mem_coe, V₁F, Finset.mem_insert] at hz₁'
            rcases hz₁' with rfl | rfl | rfl | hzS
            exacts [hxC₁, hyC₁, hu₁C₁, hS_C₁ z hzS]
          · exact hV₂_C₁ z (by simpa [V₂] using hz₁))⟩
      obtain ⟨c, hc⟩ := exists_fourCycle_bipartiteCutGraph disjoint_compl_right
        hxV₁ hyV₁ hxy.ne hu₂V₂ hu₃V₂ hu₂₃
        (mem_partM.mp hu₂.2).1 (mem_partM.mp hu₂.2).2.symm
        (mem_partM.mp hu₃.2).2 (mem_partM.mp hu₃.2).1.symm
      exact hasCISTPartition_two_of_connected_of_exists_cycle hdisj huniv hconn₁ hconn₂ hconnB
        ⟨xB, c, hc⟩
  · have hSD_eq : S.card = (partD G x y).card := by omega
    have hSm2 : S.card = (partM G x y).card - 2 := by omega
    by_cases hcut_s : ∃ s ∈ S, ¬ (G.induce ((V₁F.erase s : Finset V) : Set V)ᶜ).Preconnected
    · obtain ⟨s, hs, hcuts⟩ := hcut_s
      have hcard_er : (V₁F.erase s).card = (partM G x y).card := by
        rw [Finset.card_erase_of_mem (by simp [V₁F, hs])]
        omega
      exact hasCISTPartition_two_of_cut_card_partM hn hconn hxy hcard_er
        (Finset.mem_erase.mpr ⟨fun h => hx_nS (h ▸ hs), by simp [V₁F]⟩)
        (Finset.mem_erase.mpr ⟨fun h => hy_nS (h ▸ hs), by simp [V₁F]⟩) hcuts
    · push Not at hcut_s
      have hconn₂ := connected_induce_compl_subcase222 hxy hu₁ hDne hM hS hSM hSD_eq hcut_s
      obtain ⟨hconnB, cyc⟩ :=
        bipartiteCutGraph_connected_subcase222 hmu hconn hxy hu₁ hDne hM hS hSM hSD_eq hSm2
      exact hasCISTPartition_two_of_connected_of_exists_cycle hdisj huniv hconn₁ hconn₂ hconnB cyc

/-! ### Complete Case 2 (`|M| ≥ 3`) theorem -/

/-- If `G` is a `3`-vertex-connected graph of order at least `7` with `muTwo G ≥ |V|` and `(x, y)`
is an extremal distance-two pair with `|partM G x y| ≥ 3`, then `G` admits a `2`-CIST-partition. -/
theorem hasCISTPartition_two_of_three_le_card_partM
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hn : 7 ≤ Fintype.card V) (hmu : (Fintype.card V : ℕ∞) ≤ muTwo G)
    (h3conn : G.IsVertexConnected 3) {x y : V} (hxy : IsExtremalDistTwoPair G x y)
    (hM : 3 ≤ (partM G x y).card) :
    HasCISTPartition G 2 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hconn : G.Connected := h3conn.isEdgeConnected.connected (by decide)
  by_cases hD : partD G x y = ∅
  · exact hasCISTPartition_two_of_partD_eq_empty hn hconn hxy hM hD
  · have hDne : (partD G x y).Nonempty := Finset.nonempty_iff_ne_empty.mpr hD
    by_cases hY : partY G x y = ∅
    · exact hasCISTPartition_two_of_partY_eq_empty hn hmu hconn hxy hDne hY
    · obtain ⟨S, hS⟩ := exists_optimal_domSet h3conn hmu hxy
      by_cases hSM : (S ∩ partM G x y).Nonempty
      · exact hasCISTPartition_two_of_subcase221 hn hmu hconn hxy
          (Finset.nonempty_iff_ne_empty.mpr hY) hS hSM
      · exact hasCISTPartition_two_of_subcase222 hn hmu hconn hxy hDne hM hS
          (Finset.not_nonempty_iff_eq_empty.mp hSM)

/-- Spanning-tree corollary of Case 2: if `G` is a `3`-vertex-connected graph of order at least `7`
with `muTwo G ≥ |V|` and `(x, y)` is an extremal distance-two pair with `|partM G x y| ≥ 3`, then
`G` has two completely independent spanning trees. -/
theorem hasCISTs_two_of_three_le_card_partM
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hn : 7 ≤ Fintype.card V) (hmu : (Fintype.card V : ℕ∞) ≤ muTwo G)
    (h3conn : G.IsVertexConnected 3) {x y : V} (hxy : IsExtremalDistTwoPair G x y)
    (hM : 3 ≤ (partM G x y).card) :
    HasCISTs G 2 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact hasCISTs_of_hasCISTPartition (h3conn.isEdgeConnected.connected (by decide)) (by decide)
    (hasCISTPartition_two_of_three_le_card_partM hn hmu h3conn hxy hM)

end Papers.arxiv_2502_11522

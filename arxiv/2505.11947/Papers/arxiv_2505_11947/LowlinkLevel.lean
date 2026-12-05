module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Takatora Suzuki and Momoko Hayamizu, "Which Phylogenetic Networks are Level-k Networks with
Additional Arcs? Structure and Algorithms", arXiv:2505.11947 (v1),
https://arxiv.org/abs/2505.11947v1. Original paper copyright (c) 2025 Takatora Suzuki and Momoko
Hayamizu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2505_11947/README.md.
-/

public import Papers.arxiv_2505_11947.BridgeDFS

/-!
# Constructive O(n + |E|) Network Level and Appendix A.3 Block Handshaking Bounds

Constructive `O(n + |E|)` level algorithm (`compLevel`) for acyclic digraphs and rooted binary
support networks, combining in-neighbor inversion (`buildInNbrs`), Tarjan bridge detection
(`tarjanBridges`), non-bridge component-labeling DFS (`labelComps`), and one-pass block
reticulation accumulation, together with the Appendix A.3 edge-disjointness and handshaking bounds
for `arXiv:2505.11947v1` (`takatora-counting.tex`, Appendix A.3).

## Main declarations

- `Papers.arxiv_2505_11947.OutAdjList`: indexed out-neighbor lists for `G : Digraph V`
- `Papers.arxiv_2505_11947.buildInNbrs`: `O(n + |E|)` in-neighbor list construction
- `Papers.arxiv_2505_11947.OutAdjList.toSimpleAdjList`: `SimpleAdjList` of
  `G.toSimpleGraphInclusive.comap e`
- `Papers.arxiv_2505_11947.deleteEdges_isBridge_reachable_iff`: equivalence between reachability
  after deleting all bridges of `G.toSimpleGraphInclusive.comap e` and `TwoEdgeConn G`
- `Papers.arxiv_2505_11947.labelComps`, `Papers.arxiv_2505_11947.compId_labelComps_eq_iff`:
  second `O(n + |E|)` DFS labeling 2-edge-connected blocks
- `Papers.arxiv_2505_11947.compLevel`, `Papers.arxiv_2505_11947.compLevel_eq_level`,
  `Papers.arxiv_2505_11947.compLevel_steps_le`,
  `Papers.arxiv_2505_11947.compLevel_steps_le_of_isSupportNetwork`
- `Papers.arxiv_2505_11947.pairwiseDisjoint_edgeFinset_blocksFinset`,
  `Papers.arxiv_2505_11947.sum_edgeCount_blocksFinset_le`,
  `Papers.arxiv_2505_11947.IsSupportNetwork.sum_blockReticulationCount_le_arcCount`
-/

public section

namespace Papers.arxiv_2505_11947

open Digraph Finset SimpleGraph

/-! ### 1. Digraph-to-SimpleAdjList Bridge and 2-Edge-Connectivity Equivalence -/

section DigraphBridge

/-- Out-neighbor adjacency-list representation of a digraph `G` on `V` indexed via `e : Fin n ≃ V`.
-/
structure OutAdjList {V : Type*} (G : Digraph V) {n : ℕ} (e : Fin n ≃ V) where
  /-- Out-neighbor list of each indexed vertex `u : Fin n`. -/
  outNbrs : Vector (List (Fin n)) n
  /-- Each out-neighbor list has no duplicate entries. -/
  nodup : ∀ u : Fin n, (outNbrs[u]).Nodup
  /-- Membership in `outNbrs[u]` characterizes directed arcs leaving `e u`. -/
  mem_outNbrs_iff : ∀ u v : Fin n, v ∈ outNbrs[u] ↔ G.Adj (e u) (e v)

/-- The length of `L.outNbrs[u]` equals `G.outDegree (e u)`. -/
theorem OutAdjList.length_outNbrs_eq_outDegree {V : Type*} [Fintype V] {G : Digraph V} {n : ℕ}
    {e : Fin n ≃ V} (L : OutAdjList G e) (u : Fin n) :
    (L.outNbrs[u]).length = G.outDegree (e u) := by
  classical
  rw [← List.toFinset_card_of_nodup (L.nodup u), Digraph.outDegree_eq_card_filter]
  refine Finset.card_bij (fun v _ ↦ e v)
    (fun v hv ↦ by
      simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact (L.mem_outNbrs_iff u v).mp hv)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun w hw ↦ ⟨e.symm w, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset] at hw ⊢
      exact (L.mem_outNbrs_iff u (e.symm w)).mpr (by simpa using hw), e.apply_symm_apply w⟩)

/-- Summing all out-neighbor list lengths yields `G.arcCount`. -/
theorem OutAdjList.sum_length_outNbrs_eq_arcCount {V : Type*} [Fintype V] {G : Digraph V} {n : ℕ}
    {e : Fin n ≃ V} (L : OutAdjList G e) :
    ∑ u : Fin n, (L.outNbrs[u]).length = G.arcCount := by
  simp_rw [L.length_outNbrs_eq_outDegree]
  rw [Fintype.sum_equiv e (fun u ↦ G.outDegree (e u)) (fun w ↦ G.outDegree w) (fun _ ↦ rfl),
    Digraph.sum_outDegree_eq_arcCount]

private def pushOutNbrs {n : ℕ} (u : Fin n) :
    List (Fin n) → Vector (List (Fin n)) n × ℕ → Vector (List (Fin n)) n × ℕ
  | [], st => st
  | v :: vs, (acc, steps) => pushOutNbrs u vs (acc.set v.1 (u :: acc[v.1]), steps + 1)

/-- Construct indexed in-neighbor lists `(inNbrs, steps)` from `outNbrs` in `O(n + |E|)` steps. -/
def buildInNbrs {n : ℕ} (outNbrs : Vector (List (Fin n)) n) : Vector (List (Fin n)) n × ℕ :=
  (List.finRange n).foldl
    (fun (acc, steps) u ↦ pushOutNbrs u outNbrs[u.1] (acc, steps + 1))
    (Vector.replicate n [], 0)

private lemma fin_val_ne_ll {n : ℕ} {a b : Fin n} (h : a ≠ b) : b.1 ≠ a.1 :=
  fun he ↦ h (Fin.ext he.symm)

private lemma pushOutNbrs_spec {n : ℕ} (u : Fin n) :
    ∀ (vs : List (Fin n)) (acc : Vector (List (Fin n)) n) (steps : ℕ),
      vs.Nodup → (∀ w : Fin n, (acc[w.1]).Nodup) → (∀ w ∈ vs, u ∉ acc[w.1]) →
      let res := pushOutNbrs u vs (acc, steps)
      (∀ w : Fin n, (res.1[w.1]).Nodup) ∧
      (∀ x w : Fin n, x ∈ res.1[w.1] ↔ x ∈ acc[w.1] ∨ (x = u ∧ w ∈ vs)) ∧
      res.2 = steps + vs.length
  | [], acc, steps, _, hnd, _ => ⟨hnd, fun _ _ ↦ by simp [pushOutNbrs], rfl⟩
  | v :: vs, acc, steps, hvs, hnd, hfresh => by
    have hv_not : v ∉ vs := (List.nodup_cons.mp hvs).1
    have hnd1 : ∀ w : Fin n, ((acc.set v.1 (u :: acc[v.1]))[w.1]).Nodup := fun w ↦ by
      by_cases hwv : w = v
      · subst hwv; simp [List.nodup_cons, hfresh w (by simp), hnd w]
      · simp [Vector.getElem_set_ne _ _ (fin_val_ne_ll hwv), hnd w]
    have hfresh1 : ∀ w ∈ vs, u ∉ (acc.set v.1 (u :: acc[v.1]))[w.1] := fun w hw ↦ by
      have hwv : w ≠ v := fun h ↦ hv_not (h ▸ hw)
      simp [Vector.getElem_set_ne _ _ (fin_val_ne_ll hwv), hfresh w (by simp [hw])]
    rcases pushOutNbrs_spec u vs (acc.set v.1 (u :: acc[v.1])) (steps + 1)
      (List.nodup_cons.mp hvs).2 hnd1 hfresh1 with ⟨hnd_r, hmem_r, hst_r⟩
    refine ⟨hnd_r, fun x w ↦ ?_, ?_⟩
    · change x ∈ (pushOutNbrs u vs (acc.set v.1 (u :: acc[v.1]), steps + 1)).1[w.1] ↔ _
      rw [hmem_r]
      by_cases hwv : w = v
      · subst hwv; simp only [Vector.getElem_set_self, List.mem_cons]; tauto
      · simp only [Vector.getElem_set_ne _ _ (fin_val_ne_ll hwv), List.mem_cons, hwv, false_or]
    · change (pushOutNbrs u vs (acc.set v.1 (u :: acc[v.1]), steps + 1)).2 = _
      rw [hst_r]; simp only [List.length_cons]; omega

private lemma buildInNbrs_fold_spec {n : ℕ} (outNbrs : Vector (List (Fin n)) n)
    (hnodup : ∀ u : Fin n, (outNbrs[u.1]).Nodup) :
    ∀ (us : List (Fin n)) (acc : Vector (List (Fin n)) n) (steps : ℕ),
      us.Nodup → (∀ w : Fin n, (acc[w.1]).Nodup) →
      (∀ u ∈ us, ∀ w : Fin n, u ∉ acc[w.1]) →
      let step := fun (p : Vector (List (Fin n)) n × ℕ) (u : Fin n) ↦
        pushOutNbrs u outNbrs[u.1] (p.1, p.2 + 1)
      let res := us.foldl step (acc, steps)
      (∀ w : Fin n, (res.1[w.1]).Nodup) ∧
      (∀ u w : Fin n, u ∈ res.1[w.1] ↔ u ∈ acc[w.1] ∨ (u ∈ us ∧ w ∈ outNbrs[u.1])) ∧
      res.2 = steps + us.length + (us.map fun u ↦ (outNbrs[u.1]).length).sum
  | [], acc, steps, _, hnd, _ => ⟨hnd, fun _ _ ↦ by simp, by simp⟩
  | u :: us, acc, steps, hus, hnd, hfresh => by
    have hu_not : u ∉ us := (List.nodup_cons.mp hus).1
    have hpush := pushOutNbrs_spec u outNbrs[u.1] acc (steps + 1) (hnodup u) hnd
      (fun w _ ↦ hfresh u (by simp) w)
    have hfresh1 : ∀ x ∈ us, ∀ w : Fin n,
        x ∉ (pushOutNbrs u outNbrs[u.1] (acc, steps + 1)).1[w.1] := fun x hx w hxmem ↦ by
      rw [hpush.2.1 x w] at hxmem
      rcases hxmem with hx0 | ⟨rfl, _⟩
      · exact hfresh x (by simp [hx]) w hx0
      · exact hu_not hx
    have hih := buildInNbrs_fold_spec outNbrs hnodup us
      (pushOutNbrs u outNbrs[u.1] (acc, steps + 1)).1
      (pushOutNbrs u outNbrs[u.1] (acc, steps + 1)).2
      (List.nodup_cons.mp hus).2 hpush.1 hfresh1
    refine ⟨hih.1, fun x w ↦ ?_, ?_⟩
    · rw [List.foldl_cons, hih.2.1 x w, hpush.2.1 x w]
      simp only [List.mem_cons]
      constructor
      · rintro ((h | ⟨rfl, h⟩) | ⟨hx, hw⟩)
        exacts [.inl h, .inr ⟨.inl rfl, h⟩, .inr ⟨.inr hx, hw⟩]
      · rintro (h | ⟨rfl | hx, hw⟩)
        exacts [.inl (.inl h), .inl (.inr ⟨rfl, hw⟩), .inr ⟨hx, hw⟩]
    · rw [List.foldl_cons, hih.2.2, hpush.2.2]
      simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

private lemma list_sum_map_finRange {n : ℕ} (f : Fin n → ℕ) :
    ((List.finRange n).map f).sum = ∑ u : Fin n, f u := by
  have h := List.sum_toFinset f (List.nodup_finRange n)
  rw [List.toFinset_finRange] at h
  exact h.symm

/-- Every in-neighbor list built by `buildInNbrs` is duplicate-free when `L : OutAdjList G e`. -/
theorem nodup_buildInNbrs {V : Type*} {G : Digraph V} {n : ℕ} {e : Fin n ≃ V}
    (L : OutAdjList G e) (w : Fin n) : ((buildInNbrs L.outNbrs).1[w]).Nodup := by
  have h := (buildInNbrs_fold_spec L.outNbrs L.nodup (List.finRange n)
    (Vector.replicate n []) 0 (List.nodup_finRange n) (fun _ ↦ by simp)
    (fun _ _ _ ↦ by simp)).1 w
  simpa [buildInNbrs, Fin.getElem_fin] using h

/-- Membership in `(buildInNbrs L.outNbrs).1[w]` characterizes directed arcs entering `e w`. -/
theorem mem_buildInNbrs_iff {V : Type*} {G : Digraph V} {n : ℕ} {e : Fin n ≃ V}
    (L : OutAdjList G e) (w u : Fin n) :
    u ∈ (buildInNbrs L.outNbrs).1[w] ↔ G.Adj (e u) (e w) := by
  have h := (buildInNbrs_fold_spec L.outNbrs L.nodup (List.finRange n)
    (Vector.replicate n []) 0 (List.nodup_finRange n) (fun _ ↦ by simp)
    (fun _ _ _ ↦ by simp)).2.1 u w
  change u ∈ (buildInNbrs L.outNbrs).1[w.1] ↔ _ at h
  simp only [List.mem_finRange, true_and, Vector.getElem_replicate, List.not_mem_nil,
    false_or] at h
  rw [Fin.getElem_fin, h, ← Fin.getElem_fin (a := L.outNbrs) (i := u), L.mem_outNbrs_iff]

/-- The length of `(buildInNbrs L.outNbrs).1[w]` equals `G.inDegree (e w)`. -/
theorem length_buildInNbrs_eq_inDegree {V : Type*} [Fintype V] {G : Digraph V} {n : ℕ}
    {e : Fin n ≃ V} (L : OutAdjList G e) (w : Fin n) :
    ((buildInNbrs L.outNbrs).1[w]).length = G.inDegree (e w) := by
  classical
  rw [← List.toFinset_card_of_nodup (nodup_buildInNbrs L w), Digraph.inDegree_eq_card_filter]
  refine Finset.card_bij (fun u _ ↦ e u)
    (fun u hu ↦ by
      simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact (mem_buildInNbrs_iff L w u).mp hu)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun z hz ↦ ⟨e.symm z, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset] at hz ⊢
      exact (mem_buildInNbrs_iff L w (e.symm z)).mpr (by simpa using hz), e.apply_symm_apply z⟩)

/-- Exact `O(n + |E|)` step count `n + G.arcCount` for `buildInNbrs`. -/
theorem steps_buildInNbrs_eq {V : Type*} [Fintype V] {G : Digraph V} {n : ℕ} {e : Fin n ≃ V}
    (L : OutAdjList G e) : (buildInNbrs L.outNbrs).2 = n + G.arcCount := by
  have h := (buildInNbrs_fold_spec L.outNbrs L.nodup (List.finRange n)
    (Vector.replicate n []) 0 (List.nodup_finRange n) (fun _ ↦ by simp)
    (fun _ _ _ ↦ by simp)).2.2
  change (buildInNbrs L.outNbrs).2 = _ at h
  rw [h, List.length_finRange, list_sum_map_finRange (fun u ↦ (L.outNbrs[u.1]).length), zero_add]
  simp_rw [← Fin.getElem_fin]
  rw [L.sum_length_outNbrs_eq_arcCount]

/-- Combine `outNbrs` and `inNbrs` into undirected adjacency lists in `O(n + |E|)` steps. -/
def buildUndirectedAdj {n : ℕ} (outNbrs inNbrs : Vector (List (Fin n)) n) :
    Vector (List (Fin n)) n × ℕ :=
  (List.finRange n).foldl
    (fun (acc, steps) u ↦ (acc.set u.1 (outNbrs[u.1] ++ inNbrs[u.1]),
      steps + 1 + (outNbrs[u.1]).length))
    (Vector.replicate n [], 0)

/-- Definitional equation for `buildUndirectedAdj`. -/
lemma buildUndirectedAdj_def {n : ℕ} (outNbrs inNbrs : Vector (List (Fin n)) n) :
    buildUndirectedAdj outNbrs inNbrs =
      (List.finRange n).foldl
        (fun (acc, steps) u ↦ (acc.set u.1 (outNbrs[u.1] ++ inNbrs[u.1]),
          steps + 1 + (outNbrs[u.1]).length))
        (Vector.replicate n [], 0) := by rfl

private lemma buildUndirectedAdj_fold_spec {n : ℕ} (outNbrs inNbrs : Vector (List (Fin n)) n) :
    ∀ (us : List (Fin n)) (acc : Vector (List (Fin n)) n) (steps : ℕ),
      let step := fun (p : Vector (List (Fin n)) n × ℕ) (u : Fin n) ↦
        (p.1.set u.1 (outNbrs[u.1] ++ inNbrs[u.1]), p.2 + 1 + (outNbrs[u.1]).length)
      let res := us.foldl step (acc, steps)
      (∀ u ∈ us, res.1[u.1] = outNbrs[u.1] ++ inNbrs[u.1]) ∧
      (∀ u : Fin n, u ∉ us → res.1[u.1] = acc[u.1]) ∧
      res.2 = steps + us.length + (us.map fun u ↦ (outNbrs[u.1]).length).sum
  | [], acc, steps => ⟨fun _ h ↦ by simp at h, fun _ _ ↦ rfl, by simp⟩
  | v :: vs, acc, steps => by
    have hih := buildUndirectedAdj_fold_spec outNbrs inNbrs vs
      (acc.set v.1 (outNbrs[v.1] ++ inNbrs[v.1])) (steps + 1 + (outNbrs[v.1]).length)
    refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_, ?_⟩
    · rw [List.foldl_cons]
      rcases List.mem_cons.mp hu with rfl | hmem
      · by_cases hvs : u ∈ vs
        · exact hih.1 u hvs
        · rw [hih.2.1 u hvs]; simp
      · exact hih.1 u hmem
    · rw [List.mem_cons, not_or] at hu
      rw [List.foldl_cons, hih.2.1 u hu.2, Vector.getElem_set_ne _ _ (fin_val_ne_ll hu.1)]
    · rw [List.foldl_cons, hih.2.2]
      simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

/-- Entry `u` of `buildUndirectedAdj outNbrs inNbrs` equals `outNbrs[u.1] ++ inNbrs[u.1]`. -/
@[simp] theorem getElem_buildUndirectedAdj {n : ℕ} (outNbrs inNbrs : Vector (List (Fin n)) n)
    (u : Fin n) :
    (buildUndirectedAdj outNbrs inNbrs).1[u.1] = outNbrs[u.1] ++ inNbrs[u.1] := by
  have h := (buildUndirectedAdj_fold_spec outNbrs inNbrs (List.finRange n)
    (Vector.replicate n []) 0).1 u (List.mem_finRange u)
  simpa [buildUndirectedAdj_def] using h

/-- Exact `O(n + |E|)` step count `n + G.arcCount` for `buildUndirectedAdj`. -/
theorem steps_buildUndirectedAdj_eq {V : Type*} [Fintype V] {G : Digraph V} {n : ℕ}
    {e : Fin n ≃ V} (L : OutAdjList G e) (inNbrs : Vector (List (Fin n)) n) :
    (buildUndirectedAdj L.outNbrs inNbrs).2 = n + G.arcCount := by
  have h := (buildUndirectedAdj_fold_spec L.outNbrs inNbrs (List.finRange n)
    (Vector.replicate n []) 0).2.2
  change (buildUndirectedAdj L.outNbrs inNbrs).2 = _ at h
  rw [h, List.length_finRange, list_sum_map_finRange (fun u ↦ (L.outNbrs[u.1]).length), zero_add]
  simp_rw [← Fin.getElem_fin]
  rw [L.sum_length_outNbrs_eq_arcCount]

/-- Build a `SimpleAdjList` for `G.toSimpleGraphInclusive.comap e` from out-neighbor lists of an
acyclic digraph `G` in `O(n + G.arcCount)` steps. -/
def OutAdjList.toSimpleAdjList {V : Type*} {G : Digraph V} {n : ℕ} {e : Fin n ≃ V}
    (L : OutAdjList G e) (hacyc : G.IsAcyclic) :
    SimpleAdjList (G.toSimpleGraphInclusive.comap e) where
  adj := (buildUndirectedAdj L.outNbrs (buildInNbrs L.outNbrs).1).1
  nodup u := by
    rw [Fin.getElem_fin, getElem_buildUndirectedAdj, ← Fin.getElem_fin, ← Fin.getElem_fin,
      List.nodup_append]
    refine ⟨L.nodup u, nodup_buildInNbrs L u, fun a ha b hb heq ↦ ?_⟩
    subst heq
    exact hacyc (e u) (.tail (.single ((L.mem_outNbrs_iff u a).mp ha))
      ((mem_buildInNbrs_iff L u a).mp hb))
  mem_adj_iff u v := by
    rw [Fin.getElem_fin, getElem_buildUndirectedAdj, ← Fin.getElem_fin, ← Fin.getElem_fin,
      List.mem_append, L.mem_outNbrs_iff, mem_buildInNbrs_iff, SimpleGraph.comap_adj,
      Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
    refine ⟨fun h ↦ ⟨fun heq ↦ ?_, h⟩, fun h ↦ h.2⟩
    rcases h with h1 | h2
    · exact hacyc (e u) (.single (heq ▸ h1))
    · exact hacyc (e u) (.single (heq ▸ h2))

/-- Adjacency list of `L.toSimpleAdjList hacyc` at `u` is `L.outNbrs[u.1] ++ inNbrs[u.1]`. -/
@[simp] theorem OutAdjList.getElem_toSimpleAdjList {V : Type*} {G : Digraph V} {n : ℕ}
    {e : Fin n ≃ V} (L : OutAdjList G e) (hacyc : G.IsAcyclic) (u : Fin n) :
    (L.toSimpleAdjList hacyc).adj[u.1] = L.outNbrs[u.1] ++ (buildInNbrs L.outNbrs).1[u.1] := by
  dsimp only [OutAdjList.toSimpleAdjList]
  exact getElem_buildUndirectedAdj _ _ _

/-- The undirected graph `G.toSimpleGraphInclusive.comap e` has `G.arcCount` edges when `G` is
acyclic. -/
theorem card_edgeFinset_comap_eq_arcCount {V : Type*} [Fintype V] {G : Digraph V} {n : ℕ}
    {e : Fin n ≃ V} (L : OutAdjList G e) (hacyc : G.IsAcyclic)
    [Fintype (G.toSimpleGraphInclusive.comap e).edgeSet] :
    (G.toSimpleGraphInclusive.comap e).edgeFinset.card = G.arcCount := by
  have hsum := (L.toSimpleAdjList hacyc).sum_length_eq_two_mul_card_edgeFinset
  have hin : ∑ u : Fin n, ((buildInNbrs L.outNbrs).1[u]).length = G.arcCount := by
    simp_rw [length_buildInNbrs_eq_inDegree L]
    rw [Fintype.sum_equiv e (fun u ↦ G.inDegree (e u)) (fun w ↦ G.inDegree w) (fun _ ↦ rfl),
      Digraph.sum_inDegree_eq_arcCount]
  have hout := L.sum_length_outNbrs_eq_arcCount
  have hlen : ∑ u : Fin n, ((L.toSimpleAdjList hacyc).adj[u]).length = 2 * G.arcCount := by
    simp_rw [Fin.getElem_fin, L.getElem_toSimpleAdjList hacyc, List.length_append,
      Finset.sum_add_distrib, ← Fin.getElem_fin]
    omega
  omega

private lemma comap_deleteEdges_reachable_iff {V : Type*} (H : SimpleGraph V) {n : ℕ}
    (e : Fin n ≃ V) (a b x y : Fin n) :
    ((H.comap e).deleteEdges {s(a, b)}).Reachable x y ↔
      (H.deleteEdges {s(e a, e b)}).Reachable (e x) (e y) := by
  constructor
  · intro hr
    refine hr.map ⟨e, fun {u v} h ↦ ?_⟩
    rw [deleteEdges_adj, Set.mem_singleton_iff] at h ⊢
    rw [comap_adj] at h
    refine ⟨h.1, fun heq ↦ h.2 ?_⟩
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [e.injective h1, e.injective h2]
    · rw [e.injective h1, e.injective h2, Sym2.eq_swap]
  · intro hr
    have hr' : ((H.comap e).deleteEdges {s(a, b)}).Reachable (e.symm (e x)) (e.symm (e y)) :=
      hr.map ⟨e.symm, fun {u v} h ↦ ?_⟩
    · simpa using hr'
    · rw [deleteEdges_adj, Set.mem_singleton_iff] at h ⊢
      refine ⟨?_, fun heq ↦ h.2 ?_⟩
      · rw [comap_adj, e.apply_symm_apply, e.apply_symm_apply]; exact h.1
      · have hmap := congrArg (Sym2.map e) heq; simpa using hmap

private lemma comap_isBridge_iff {V : Type*} (H : SimpleGraph V) {n : ℕ} (e : Fin n ≃ V)
    (a b : Fin n) :
    (H.comap e).IsBridge s(a, b) ↔ H.IsBridge s(e a, e b) := by
  rw [SimpleGraph.isBridge_iff, SimpleGraph.isBridge_iff,
    comap_deleteEdges_reachable_iff H e a b a b]

/-- Reachability in `(G.toSimpleGraphInclusive.comap e).deleteEdges {edge | ...IsBridge edge}`
coincides with `TwoEdgeConn G (e u) (e v)`. -/
theorem deleteEdges_isBridge_reachable_iff {V : Type*} {G : Digraph V} {n : ℕ}
    (e : Fin n ≃ V) {u v : Fin n} :
    ((G.toSimpleGraphInclusive.comap e).deleteEdges
      {edge | (G.toSimpleGraphInclusive.comap e).IsBridge edge}).Reachable u v ↔
      TwoEdgeConn G (e u) (e v) := by
  set H := G.toSimpleGraphInclusive
  set Γ := H.comap e
  constructor
  · rintro ⟨W⟩
    induction W with
    | nil => exact TwoEdgeConn.refl G (e _)
    | @cons a b _ hadj _ ih =>
      rw [deleteEdges_adj, Set.mem_ofPred_eq] at hadj
      have hnb : ¬ H.IsBridge s(e a, e b) := mt (comap_isBridge_iff H e a b).mpr hadj.2
      have hab : TwoEdgeConn G (e a) (e b) := twoEdgeConn_iff.mpr fun edge ↦ by
        rcases eq_or_ne edge s(e a, e b) with rfl | hne
        · exact isBridge_iff.not_left.mp hnb
        · exact (deleteEdges_adj.mpr ⟨comap_adj.mp hadj.1, hne.symm⟩).reachable
      exact hab.trans ih
  · intro hconn
    have hreach_Γ : Γ.Reachable u v := by
      have hrH : H.Reachable (e u) (e v) :=
        ((twoEdgeConn_iff.mp hconn) s(e u, e u)).mono (deleteEdges_le _)
      have hr' := hrH.map (G' := Γ) ⟨e.symm, fun {x y} h ↦ by
        rw [comap_adj, e.apply_symm_apply, e.apply_symm_apply]; exact h⟩
      simpa using hr'
    obtain ⟨p, hp⟩ := hreach_Γ.exists_isPath
    refine ⟨p.toDeleteEdges _ fun edge he hbr ↦ ?_⟩
    induction edge using Sym2.ind with | _ a b =>
    let D := Γ.deleteEdges {s(a, b)}
    have hnab : ¬ D.Reachable a b := isBridge_iff.mp hbr
    have hev : D.Reachable u v :=
      (comap_deleteEdges_reachable_iff H e a b u v).mpr ((twoEdgeConn_iff.mp hconn) s(e a, e b))
    by_cases hub : D.Reachable u b
    · have hua : ¬ D.Reachable u a := fun h ↦ hnab (h.symm.trans hub)
      have hs : s(b, a) = s(a, b) := Sym2.eq_swap
      exact hp.isTrail.notMem_edges_of_not_reachable (hs ▸ hua)
        (hs ▸ fun h ↦ hua (hev.trans h)) (hs ▸ he)
    · exact hp.isTrail.notMem_edges_of_not_reachable hub (fun h ↦ hub (hev.trans h)) he

end DigraphBridge

/-! ### 2. Constructive O(n + |E|) Block Labeling and `compLevel` -/

section BlockLabeling

/-- State maintained during the non-bridge component-labeling DFS on `n` vertices. -/
structure CompDFSState (n : ℕ) where
  /-- Whether each vertex has been visited in the component DFS. -/
  visited : Vector Bool n
  /-- Assigned 2-edge-connected component identifier of each vertex. -/
  compId : Vector ℕ n
  /-- Number of components discovered so far. -/
  numComps : ℕ
  /-- Cumulative work counter tracking vertex visits and adjacency scans. -/
  steps : ℕ

/-- Initial state before running the component-labeling DFS on `n` vertices. -/
def CompDFSState.init (n : ℕ) : CompDFSState n :=
  { visited := Vector.replicate n false, compId := Vector.replicate n 0,
    numComps := 0, steps := 0 }

/-- Definitional equation for `CompDFSState.init`. -/
lemma compDFSState_init_def (n : ℕ) :
    CompDFSState.init n =
      ⟨Vector.replicate n false, Vector.replicate n 0, 0, 0⟩ := by rfl

/-- Initial `visited` entries of `CompDFSState.init` are `false`. -/
@[simp] theorem visited_compDFSState_init {n : ℕ} (i : ℕ) (hi : i < n) :
    (CompDFSState.init n).visited[i] = false := by simp [compDFSState_init_def]

/-- Initial `numComps` of `CompDFSState.init` is `0`. -/
@[simp] theorem numComps_compDFSState_init (n : ℕ) : (CompDFSState.init n).numComps = 0 := by rfl

/-- Initial `steps` of `CompDFSState.init` is `0`. -/
@[simp] theorem steps_compDFSState_init (n : ℕ) : (CompDFSState.init n).steps = 0 := by rfl

private def compScan {n : ℕ} (adj : Vector (List (Fin n)) n) (sBridge : TarjanDFSState n)
    (visit : Fin n → CompDFSState n → CompDFSState n) (u : Fin n) :
    List (Fin n) → CompDFSState n → CompDFSState n
  | [], s => s
  | v :: vs, s =>
    let sAfter := if !isTarjanBridge sBridge u v && !s.visited[v.1] then visit v s else s
    compScan adj sBridge visit u vs { sAfter with steps := sAfter.steps + 1 }

/-- Fuel-bounded DFS assigning component identifier `cid` across non-bridge edges. -/
def compDFS {n : ℕ} (adj : Vector (List (Fin n)) n) (sBridge : TarjanDFSState n) (cid : ℕ) :
    ℕ → Fin n → CompDFSState n → CompDFSState n
  | 0, _, s => s
  | fuel + 1, u, s =>
    if s.visited[u.1] then s
    else
      let s₁ : CompDFSState n :=
        { s with
          visited := s.visited.set u.1 true
          compId := s.compId.set u.1 cid
          steps := s.steps + 1 }
      compScan adj sBridge (compDFS adj sBridge cid fuel) u adj[u.1] s₁

/-- Definitional equation for `compDFS` at zero fuel. -/
@[simp] lemma compDFS_zero {n : ℕ} (adj : Vector (List (Fin n)) n)
    (sBridge : TarjanDFSState n) (cid : ℕ) (u : Fin n) (s : CompDFSState n) :
    compDFS adj sBridge cid 0 u s = s := by rfl

/-- Assign component IDs across all 2-edge-connected components by skipping edges marked by
`isTarjanBridge sBridge`. -/
def labelComps {n : ℕ} (adj : Vector (List (Fin n)) n) (sBridge : TarjanDFSState n) :
    CompDFSState n :=
  (List.finRange n).foldl
    (fun s u ↦
      let sStep := { s with steps := s.steps + 1 }
      if !sStep.visited[u.1] then
        let sVis := compDFS adj sBridge sStep.numComps n u sStep
        { sVis with numComps := sVis.numComps + 1 }
      else sStep)
    (CompDFSState.init n)

/-- Definitional equation for `labelComps`. -/
lemma labelComps_def {n : ℕ} (adj : Vector (List (Fin n)) n) (sBridge : TarjanDFSState n) :
    labelComps adj sBridge =
      (List.finRange n).foldl
        (fun s u ↦
          let sStep := { s with steps := s.steps + 1 }
          if !sStep.visited[u.1] then
            let sVis := compDFS adj sBridge sStep.numComps n u sStep
            { sVis with numComps := sVis.numComps + 1 }
          else sStep)
        (CompDFSState.init n) := by rfl

private def compUnvisitedCount {n : ℕ} (s : CompDFSState n) : ℕ :=
  (Finset.univ.filter fun v : Fin n ↦ !s.visited[v.1]).card

private lemma comp_visited_eq_true_of_unvisitedCount_eq_zero {n : ℕ} {s : CompDFSState n}
    (h0 : compUnvisitedCount s = 0) (v : Fin n) : s.visited[v.1] = true := by
  have hmem : v ∉ Finset.univ.filter (fun w : Fin n ↦ !s.visited[w.1]) := by
    rw [Finset.card_eq_zero.mp h0]; simp
  simpa using hmem

private lemma compUnvisitedCount_mono {n : ℕ} {s₁ s₂ : CompDFSState n}
    (h : ∀ v : Fin n, s₁.visited[v.1] = true → s₂.visited[v.1] = true) :
    compUnvisitedCount s₂ ≤ compUnvisitedCount s₁ := by
  refine Finset.card_le_card fun v hv ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true'] at hv ⊢
  by_contra h1
  exact Bool.false_ne_true (hv.symm.trans (h v (Bool.eq_true_of_not_eq_false h1)))

private lemma compUnvisitedCount_set_true {n : ℕ} {s : CompDFSState n} {u : Fin n}
    (hu : s.visited[u.1] = false) :
    (Finset.univ.filter fun v : Fin n ↦ !(s.visited.set u.1 true)[v.1]).card + 1 =
      compUnvisitedCount s := by
  have hfilt : (Finset.univ.filter fun v : Fin n ↦ !(s.visited.set u.1 true)[v.1]) =
      (Finset.univ.filter fun v : Fin n ↦ !s.visited[v.1]).erase u := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      Bool.not_eq_true']
    by_cases hv : v = u
    · subst hv; simp
    · simp [Vector.getElem_set_ne _ _ (fin_val_ne_ll hv), hv]
  rw [hfilt, compUnvisitedCount]
  exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ u, by simp [hu]⟩)

private lemma comp_indicator_sum_split {n : ℕ} {s₁ s₂ s₃ : CompDFSState n}
    (h₁₂ : ∀ w : Fin n, s₁.visited[w.1] = true → s₂.visited[w.1] = true)
    (h₂₃ : ∀ w : Fin n, s₂.visited[w.1] = true → s₃.visited[w.1] = true) (f : Fin n → ℕ) :
    (∑ w : Fin n, if !s₁.visited[w.1] && s₂.visited[w.1] then f w else 0) +
      (∑ w : Fin n, if !s₂.visited[w.1] && s₃.visited[w.1] then f w else 0) =
    ∑ w : Fin n, if !s₁.visited[w.1] && s₃.visited[w.1] then f w else 0 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  cases h1 : s₁.visited[w.1] <;> cases h2 : s₂.visited[w.1] <;> cases h3 : s₃.visited[w.1]
  all_goals first | (simp; done) | exact absurd (h₂₃ w h2) (by simp [h3]) |
    exact absurd (h₁₂ w h1) (by simp [h2])

private def CompVisitSpec {n : ℕ} {Γ : SimpleGraph (Fin n)} (L : SimpleAdjList Γ)
    (cid fuel : ℕ) (visit : Fin n → CompDFSState n → CompDFSState n) : Prop :=
  ∀ (u : Fin n) (s : CompDFSState n), compUnvisitedCount s ≤ fuel →
    let Γ_nb := Γ.deleteEdges {edge | Γ.IsBridge edge}
    let s' := visit u s
    s'.numComps = s.numComps ∧
    (∀ x : Fin n, s.visited[x.1] = true → s'.visited[x.1] = true ∧ s'.compId[x.1] = s.compId[x.1]) ∧
    (∀ w : Fin n, s.visited[w.1] = false → s'.visited[w.1] = true →
      s'.compId[w.1] = cid ∧ Γ_nb.Reachable u w) ∧
    (∀ w : Fin n, s.visited[w.1] = false → s'.visited[w.1] = true →
      ∀ z : Fin n, Γ_nb.Adj w z → s'.visited[z.1] = true) ∧
    (s.visited[u.1] = false → s'.visited[u.1] = true) ∧
    s'.steps = s.steps + ∑ w : Fin n,
      if !s.visited[w.1] && s'.visited[w.1] then 1 + (L.adj[w.1]).length else 0

private structure CompScanInv {n : ℕ} {Γ : SimpleGraph (Fin n)} (L : SimpleAdjList Γ)
    (cid : ℕ) (s₀ : CompDFSState n) (u : Fin n) (vs : List (Fin n)) (s : CompDFSState n) : Prop
    where
  numComps_eq : s.numComps = s₀.numComps
  preserve0 : ∀ x : Fin n, s₀.visited[x.1] = true →
    s.visited[x.1] = true ∧ s.compId[x.1] = s₀.compId[x.1]
  visited_u : s.visited[u.1] = true
  newly_visited : ∀ w : Fin n, s₀.visited[w.1] = false → s.visited[w.1] = true →
    s.compId[w.1] = cid ∧ (Γ.deleteEdges {edge | Γ.IsBridge edge}).Reachable u w
  closed_partial : ∀ w : Fin n, s₀.visited[w.1] = false → s.visited[w.1] = true →
    ∀ z : Fin n, (Γ.deleteEdges {edge | Γ.IsBridge edge}).Adj w z → (w ≠ u ∨ z ∉ vs) →
    s.visited[z.1] = true

private lemma compScan_spec {n : ℕ} {Γ : SimpleGraph (Fin n)} (L : SimpleAdjList Γ)
    (sBridge : TarjanDFSState n)
    (hbr : ∀ a b : Fin n, Γ.Adj a b → (isTarjanBridge sBridge a b = true ↔ Γ.IsBridge s(a, b)))
    (cid fuel : ℕ) (visit : Fin n → CompDFSState n → CompDFSState n)
    (hvisit : CompVisitSpec L cid fuel visit) (s₀ : CompDFSState n) (u : Fin n)
    (vs : List (Fin n)) (hvs : ∀ w ∈ vs, Γ.Adj u w) (s : CompDFSState n)
    (hinv : CompScanInv L cid s₀ u vs s) (hfuel : compUnvisitedCount s ≤ fuel) :
    let Γ_nb := Γ.deleteEdges {edge | Γ.IsBridge edge}
    let s' := compScan L.adj sBridge visit u vs s
    s'.numComps = s₀.numComps ∧
    (∀ x : Fin n, s.visited[x.1] = true → s'.visited[x.1] = true) ∧
    (∀ x : Fin n, s₀.visited[x.1] = true →
      s'.visited[x.1] = true ∧ s'.compId[x.1] = s₀.compId[x.1]) ∧
    (∀ w : Fin n, s₀.visited[w.1] = false → s'.visited[w.1] = true →
      s'.compId[w.1] = cid ∧ Γ_nb.Reachable u w) ∧
    (∀ w : Fin n, s₀.visited[w.1] = false → s'.visited[w.1] = true →
      ∀ z : Fin n, Γ_nb.Adj w z → s'.visited[z.1] = true) ∧
    s'.visited[u.1] = true ∧
    s'.steps = s.steps + vs.length + ∑ w : Fin n,
      if !s.visited[w.1] && s'.visited[w.1] then 1 + (L.adj[w.1]).length else 0 := by
  induction vs generalizing s with
  | nil =>
    exact ⟨hinv.numComps_eq, fun _ h ↦ h, hinv.preserve0, hinv.newly_visited,
      fun w hw0 hws z haz ↦ hinv.closed_partial w hw0 hws z haz (.inr (by simp)),
      hinv.visited_u, by simp [compScan]⟩
  | @cons v vs ih =>
    have huv : Γ.Adj u v := hvs v (by simp)
    have hvs' : ∀ w ∈ vs, Γ.Adj u w := fun w hw ↦ hvs w (by simp [hw])
    by_cases hcond : (!isTarjanBridge sBridge u v && !s.visited[v.1]) = true
    · have hnb : (Γ.deleteEdges {edge | Γ.IsBridge edge}).Adj u v := by
        rw [deleteEdges_adj, Set.mem_ofPred_eq, ← hbr u v huv]
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        exact ⟨huv, by simp [hcond.1]⟩
      have hv_false : s.visited[v.1] = false := by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond; exact hcond.2
      let sAfter := visit v s
      rcases hvisit v s hfuel with ⟨hnc_a, hpres_a, hnew_a, hcl_a, hv_a, hsteps_a⟩
      let sNext : CompDFSState n := { sAfter with steps := sAfter.steps + 1 }
      have hinv_next : CompScanInv L cid s₀ u vs sNext :=
        { numComps_eq := hnc_a.trans hinv.numComps_eq
          preserve0 := fun x hx ↦
            ⟨(hpres_a x (hinv.preserve0 x hx).1).1,
              (hpres_a x (hinv.preserve0 x hx).1).2.trans (hinv.preserve0 x hx).2⟩
          visited_u := (hpres_a u hinv.visited_u).1
          newly_visited := fun w hw0 hw_vis ↦ by
            by_cases hws : s.visited[w.1] = true
            · have hnw := hinv.newly_visited w hw0 hws
              exact ⟨(hpres_a w hws).2.trans hnw.1, hnw.2⟩
            · have hna := hnew_a w (Bool.eq_false_iff.mpr hws) hw_vis
              exact ⟨hna.1, hnb.reachable.trans hna.2⟩
          closed_partial := fun w hw0 hw_vis z haz hcond_wz ↦ by
            by_cases hws : s.visited[w.1] = true
            · by_cases hzv : z = v
              · rw [hzv]; exact hv_a hv_false
              · have hcond' : w ≠ u ∨ z ∉ v :: vs :=
                  hcond_wz.imp id fun hnot ↦ by simp [hzv, hnot]
                exact (hpres_a z (hinv.closed_partial w hw0 hws z haz hcond')).1
            · exact hcl_a w (Bool.eq_false_iff.mpr hws) hw_vis z haz }
      have hfuel' : compUnvisitedCount sNext ≤ fuel :=
        (compUnvisitedCount_mono fun x hx ↦ (hpres_a x hx).1).trans hfuel
      rcases ih hvs' sNext hinv_next hfuel' with
        ⟨hnc_f, hvis_f, hpres_f, hnew_f, hcl_f, hu_f, hsteps_f⟩
      rw [show compScan L.adj sBridge visit u (v :: vs) s =
          compScan L.adj sBridge visit u vs sNext by simp [compScan, hcond, sAfter, sNext]]
      refine ⟨hnc_f, fun x hx ↦ hvis_f x (hpres_a x hx).1, hpres_f, hnew_f, hcl_f, hu_f, ?_⟩
      rw [hsteps_f, show sNext.steps = sAfter.steps + 1 from rfl, hsteps_a]
      have hsplit := comp_indicator_sum_split (s₁ := s) (s₂ := sAfter)
        (s₃ := compScan L.adj sBridge visit u vs sNext)
        (fun x hx ↦ (hpres_a x hx).1) hvis_f (fun w ↦ 1 + (L.adj[w.1]).length)
      rw [show sNext.visited = sAfter.visited from rfl]; simp only [List.length_cons]; omega
    · let sNext : CompDFSState n := { s with steps := s.steps + 1 }
      have hinv_next : CompScanInv L cid s₀ u vs sNext :=
        { numComps_eq := hinv.numComps_eq, preserve0 := hinv.preserve0,
          visited_u := hinv.visited_u, newly_visited := hinv.newly_visited
          closed_partial := fun w hw0 hw_vis z haz hcond_wz ↦ by
            by_cases hcond' : w ≠ u ∨ z ∉ v :: vs
            · exact hinv.closed_partial w hw0 hw_vis z haz hcond'
            · have hwu : w = u := by tauto
              have hzv : z = v := by
                rcases hcond_wz with hne | hnot
                · exact (hne hwu).elim
                · have hmem : z ∈ v :: vs := by by_contra hm; exact hcond' (.inr hm)
                  exact (List.mem_cons.mp hmem).resolve_right hnot
              subst hwu; subst hzv
              rw [deleteEdges_adj, Set.mem_ofPred_eq, ← hbr w z huv] at haz
              simp only [Bool.and_eq_true, Bool.not_eq_true', not_and] at hcond
              exact Bool.eq_true_of_not_eq_false (hcond (by simp [haz.2])) }
      rcases ih hvs' sNext hinv_next hfuel with
        ⟨hnc_f, hvis_f, hpres_f, hnew_f, hcl_f, hu_f, hsteps_f⟩
      rw [show compScan L.adj sBridge visit u (v :: vs) s =
          compScan L.adj sBridge visit u vs sNext by
        simp [compScan, Bool.eq_false_iff.mpr hcond, sNext]]
      refine ⟨hnc_f, hvis_f, hpres_f, hnew_f, hcl_f, hu_f, ?_⟩
      rw [hsteps_f]; simp only [sNext, List.length_cons]; omega

private lemma compDFS_spec {n : ℕ} {Γ : SimpleGraph (Fin n)} (L : SimpleAdjList Γ)
    (sBridge : TarjanDFSState n)
    (hbr : ∀ a b : Fin n, Γ.Adj a b → (isTarjanBridge sBridge a b = true ↔ Γ.IsBridge s(a, b)))
    (cid fuel : ℕ) : CompVisitSpec L cid fuel (compDFS L.adj sBridge cid fuel) := by
  induction fuel with
  | zero =>
    intro u s hfuel
    have hvis := comp_visited_eq_true_of_unvisitedCount_eq_zero (Nat.eq_zero_of_le_zero hfuel)
    exact ⟨rfl, fun x hx ↦ ⟨hx, rfl⟩, fun w hw0 hw1 ↦ by simp [hw0] at hw1,
      fun w hw0 hw1 _ _ ↦ by simp [hw0] at hw1, fun hu0 ↦ absurd (hvis u) (by simp [hu0]),
      by simp [hvis]⟩
  | succ fuel ih =>
    intro u s hfuel
    by_cases hu : s.visited[u.1] = true
    · rw [show compDFS L.adj sBridge cid (fuel + 1) u s = s by simp [compDFS, hu]]
      exact ⟨rfl, fun x hx ↦ ⟨hx, rfl⟩, fun w hw0 hw1 ↦ by simp [hw0] at hw1,
        fun w hw0 hw1 _ _ ↦ by simp [hw0] at hw1, fun hu0 ↦ by simp [hu] at hu0, by simp⟩
    · have hu_false : s.visited[u.1] = false := Bool.eq_false_iff.mpr hu
      let s₁ : CompDFSState n :=
        { s with
          visited := s.visited.set u.1 true, compId := s.compId.set u.1 cid,
          steps := s.steps + 1 }
      have hne_u : ∀ {v : Fin n}, s.visited[v.1] = true → u.1 ≠ v.1 := fun {v} hv h ↦ by
        rw [show v = u from Fin.ext h.symm, hu_false] at hv; cases hv
      have hwu_of : ∀ {w : Fin n}, s.visited[w.1] = false → s₁.visited[w.1] = true → w = u :=
        fun {w} hw0 hw₁ ↦ by
          by_contra hne
          simp only [s₁, Vector.getElem_set_ne _ _ (fin_val_ne_ll hne)] at hw₁
          rw [hw₁] at hw0; cases hw0
      have hinv₁ : CompScanInv L cid s u (L.adj[u.1]) s₁ :=
        { numComps_eq := rfl
          preserve0 := fun x hx ↦ by simp [s₁, Vector.getElem_set_ne _ _ (hne_u hx), hx]
          visited_u := by simp [s₁]
          newly_visited := fun w hw0 hw₁ ↦ by rw [hwu_of hw0 hw₁]; simp [s₁]
          closed_partial := fun w hw0 hw₁ z haz hcond ↦ by
            rw [hwu_of hw0 hw₁] at haz hcond
            rcases hcond with hne | hnot
            · exact (hne rfl).elim
            · rw [deleteEdges_adj] at haz
              exact absurd ((L.mem_adj_iff u z).mpr haz.1) hnot }
      have hfuel₁ : compUnvisitedCount s₁ ≤ fuel := by
        have huc := compUnvisitedCount_set_true hu_false
        change compUnvisitedCount s₁ + 1 = compUnvisitedCount s at huc
        omega
      have hvs : ∀ w ∈ L.adj[u.1], Γ.Adj u w := fun w hw ↦ (L.mem_adj_iff u w).mp hw
      rcases compScan_spec L sBridge hbr cid fuel _ ih s u (L.adj[u.1]) hvs s₁ hinv₁ hfuel₁
        with ⟨hnc_f, hvis_f, hpres_f, hnew_f, hcl_f, hu_f, hsteps_f⟩
      rw [show compDFS L.adj sBridge cid (fuel + 1) u s =
          compScan L.adj sBridge (compDFS L.adj sBridge cid fuel) u L.adj[u.1] s₁ by
        simp [compDFS, hu_false, s₁]]
      refine ⟨hnc_f, hpres_f, hnew_f, hcl_f, fun _ ↦ hu_f, ?_⟩
      rw [hsteps_f, show s₁.steps = s.steps + 1 from rfl]
      have hsplit := comp_indicator_sum_split (s₁ := s) (s₂ := s₁)
        (s₃ := compScan L.adj sBridge (compDFS L.adj sBridge cid fuel) u L.adj[u.1] s₁)
        (fun x hx ↦ by simp [s₁, Vector.getElem_set_ne _ _ (hne_u hx), hx])
        hvis_f (fun w ↦ 1 + (L.adj[w.1]).length)
      have hsum_s₁ : (∑ w : Fin n,
          if !s.visited[w.1] && s₁.visited[w.1] then 1 + (L.adj[w.1]).length else 0) =
          1 + (L.adj[u.1]).length := by
        rw [Finset.sum_eq_single u (fun w _ hwu ↦ by
          simp [s₁, Vector.getElem_set_ne _ _ (fin_val_ne_ll hwu)]) (by simp)]
        simp [s₁, hu_false]
      rw [← hsplit, hsum_s₁]; omega

private structure CompOuterInv {n : ℕ} (Γ_nb : SimpleGraph (Fin n)) (s : CompDFSState n) : Prop
    where
  compId_lt : ∀ v : Fin n, s.visited[v.1] = true → s.compId[v.1] < s.numComps
  closed : ∀ u v : Fin n, s.visited[u.1] = true → Γ_nb.Adj u v → s.visited[v.1] = true
  same_comp_iff : ∀ u v : Fin n, s.visited[u.1] = true → s.visited[v.1] = true →
    (s.compId[u.1] = s.compId[v.1] ↔ Γ_nb.Reachable u v)

private lemma labelComps_spec {n : ℕ} {Γ : SimpleGraph (Fin n)} (L : SimpleAdjList Γ)
    (sBridge : TarjanDFSState n)
    (hbr : ∀ a b : Fin n, Γ.Adj a b → (isTarjanBridge sBridge a b = true ↔ Γ.IsBridge s(a, b))) :
    let s := labelComps L.adj sBridge
    (∀ v : Fin n, s.visited[v.1] = true) ∧
    (∀ v : Fin n, s.compId[v.1] < s.numComps) ∧
    s.numComps ≤ n ∧
    (∀ u v : Fin n, s.compId[u.1] = s.compId[v.1] ↔
      (Γ.deleteEdges {edge | Γ.IsBridge edge}).Reachable u v) ∧
    s.steps = 2 * n + ∑ u : Fin n, (L.adj[u]).length := by
  let Γ_nb := Γ.deleteEdges {edge | Γ.IsBridge edge}
  let step : CompDFSState n → Fin n → CompDFSState n := fun s u ↦
    let sStep := { s with steps := s.steps + 1 }
    if !sStep.visited[u.1] then
      let sVis := compDFS L.adj sBridge sStep.numComps n u sStep
      { sVis with numComps := sVis.numComps + 1 }
    else sStep
  have hfold : ∀ (us : List (Fin n)) (s : CompDFSState n),
      CompOuterInv Γ_nb s →
      let s' := us.foldl step s
      (∀ v : Fin n, s.visited[v.1] = true → s'.visited[v.1] = true) ∧
      (∀ v ∈ us, s'.visited[v.1] = true) ∧
      s'.numComps ≤ s.numComps + us.length ∧
      CompOuterInv Γ_nb s' ∧
      s'.steps = s.steps + us.length + ∑ w : Fin n,
        if !s.visited[w.1] && s'.visited[w.1] then 1 + (L.adj[w.1]).length else 0 := by
    intro us
    induction us with
    | nil =>
      intro s hinv
      exact ⟨fun _ h ↦ h, fun _ h ↦ by simp at h, le_rfl, hinv, by simp⟩
    | @cons u us ih =>
      intro s hinv
      let sStep : CompDFSState n := { s with steps := s.steps + 1 }
      let sNext := step s u
      have hnext : (∀ v : Fin n, s.visited[v.1] = true → sNext.visited[v.1] = true) ∧
          sNext.visited[u.1] = true ∧ sNext.numComps ≤ s.numComps + 1 ∧ CompOuterInv Γ_nb sNext ∧
          sNext.steps = s.steps + 1 + ∑ w : Fin n,
            if !s.visited[w.1] && sNext.visited[w.1] then 1 + (L.adj[w.1]).length else 0 := by
        by_cases hu : s.visited[u.1] = false
        · have huc : compUnvisitedCount sStep ≤ n := (Finset.card_le_univ _).trans (by simp)
          let sVis := compDFS L.adj sBridge sStep.numComps n u sStep
          rcases compDFS_spec L sBridge hbr sStep.numComps n u sStep huc with
            ⟨hnc, hpres, hnew, hcl, hu_v, hst⟩
          rw [show sNext = { sVis with numComps := sVis.numComps + 1 } by
            simp [sNext, step, sStep, sVis, hu]]
          have hcl_next : ∀ a b : Fin n, sVis.visited[a.1] = true → Γ_nb.Adj a b →
              sVis.visited[b.1] = true := fun a b ha hab ↦ by
            by_cases has : s.visited[a.1] = true
            · exact (hpres b (hinv.closed a b has hab)).1
            · exact hcl a (Bool.eq_false_iff.mpr has) ha b hab
          have hreach_closed : ∀ {a b : Fin n}, s.visited[a.1] = true →
              Γ_nb.Reachable a b → s.visited[b.1] = true := fun {a b} ha hr ↦ by
            rcases hr with ⟨W⟩
            induction W with
            | nil => exact ha
            | @cons x y _ hadj _ ihw => exact ihw (hinv.closed x y ha hadj)
          have hnc_val : sVis.numComps = s.numComps := hnc
          refine ⟨fun v hv ↦ (hpres v hv).1, hu_v hu, by dsimp only; omega,
            ⟨fun v hv ↦ ?_, hcl_next, fun a b ha hb ↦ ?_⟩, hst⟩
          · dsimp only
            by_cases hvs : s.visited[v.1] = true
            · rw [(hpres v hvs).2]; exact (hinv.compId_lt v hvs).trans (by omega)
            · rw [(hnew v (Bool.eq_false_iff.mpr hvs) hv).1]; dsimp only [sStep]; omega
          · dsimp only
            by_cases has : s.visited[a.1] = true <;> by_cases hbs : s.visited[b.1] = true
            · rw [(hpres a has).2, (hpres b hbs).2]; exact hinv.same_comp_iff a b has hbs
            · rw [(hpres a has).2, (hnew b (Bool.eq_false_iff.mpr hbs) hb).1]
              exact iff_of_false (hinv.compId_lt a has).ne fun hr ↦ hbs (hreach_closed has hr)
            · rw [(hpres b hbs).2, (hnew a (Bool.eq_false_iff.mpr has) ha).1]
              exact iff_of_false (hinv.compId_lt b hbs).ne.symm
                fun hr ↦ has (hreach_closed hbs hr.symm)
            · rw [(hnew a (Bool.eq_false_iff.mpr has) ha).1,
                (hnew b (Bool.eq_false_iff.mpr hbs) hb).1]
              exact iff_of_true rfl ((hnew a (Bool.eq_false_iff.mpr has) ha).2.symm.trans
                (hnew b (Bool.eq_false_iff.mpr hbs) hb).2)
        · have hu_t : s.visited[u.1] = true := Bool.eq_true_of_not_eq_false hu
          rw [show sNext = sStep by simp [sNext, step, sStep, hu_t]]
          exact ⟨fun _ h ↦ h, hu_t, by simp [sStep],
            ⟨hinv.compId_lt, hinv.closed, hinv.same_comp_iff⟩, by simp [sStep]⟩
      rcases hnext with ⟨hvis_n, hu_n, hnc_n, hinv_n, hst_n⟩
      rcases ih sNext hinv_n with ⟨hvis_f, hmem_f, hnc_f, hinv_f, hst_f⟩
      refine ⟨fun v hv ↦ hvis_f v (hvis_n v hv), fun v hv ↦ ?_, ?_, hinv_f, ?_⟩
      · rw [List.foldl_cons, show step s u = sNext from rfl]
        exact (List.mem_cons.mp hv).elim (fun hvu ↦ hvu ▸ hvis_f u hu_n) (hmem_f v)
      · rw [List.foldl_cons, show step s u = sNext from rfl]; simp only [List.length_cons]; omega
      · rw [List.foldl_cons, show step s u = sNext from rfl, hst_f, hst_n]
        have hsplit := comp_indicator_sum_split (s₁ := s) (s₂ := sNext)
          (s₃ := us.foldl step sNext) hvis_n hvis_f (fun w ↦ 1 + (L.adj[w.1]).length)
        simp only [List.length_cons]; omega
  have hres := hfold (List.finRange n) (CompDFSState.init n)
    ⟨fun _ hv ↦ by simp at hv, fun _ _ hu ↦ by simp at hu, fun _ _ hu ↦ by simp at hu⟩
  have hvis_all : ∀ v : Fin n, (labelComps L.adj sBridge).visited[v.1] = true := fun v ↦
    hres.2.1 v (List.mem_finRange v)
  have hinv_f : CompOuterInv Γ_nb (labelComps L.adj sBridge) := hres.2.2.2.1
  have hst : (labelComps L.adj sBridge).steps = _ := hres.2.2.2.2
  have hsum_eq : (∑ w : Fin n,
      if !(CompDFSState.init n).visited[w.1] && (labelComps L.adj sBridge).visited[w.1]
      then 1 + (L.adj[w.1]).length else 0) = n + ∑ w : Fin n, (L.adj[w]).length := by
    simp_rw [show ∀ w : Fin n, (if !(CompDFSState.init n).visited[w.1] &&
      (labelComps L.adj sBridge).visited[w.1] then 1 + (L.adj[w.1]).length else 0) =
      1 + (L.adj[w]).length from fun w ↦ by simp [hvis_all w, Fin.getElem_fin]]
    simp [Finset.sum_add_distrib]
  refine ⟨hvis_all, fun v ↦ hinv_f.compId_lt v (hvis_all v), ?_,
    fun u v ↦ hinv_f.same_comp_iff u v (hvis_all u) (hvis_all v), ?_⟩
  · have hle := hres.2.2.1
    simp only [numComps_compDFSState_init, List.length_finRange, zero_add] at hle; exact hle
  · simp only [steps_compDFSState_init, List.length_finRange, zero_add] at hst
    rw [hst, show (List.finRange n).foldl step (CompDFSState.init n) =
      labelComps L.adj sBridge from rfl, hsum_eq]
    omega

/-- Component identifiers assigned by `labelComps` after `tarjanBridges` characterize
2-edge-connectivity `TwoEdgeConn G (e u) (e v)`. -/
theorem compId_labelComps_eq_iff {V : Type*} {G : Digraph V} {n : ℕ} {e : Fin n ≃ V}
    (L : OutAdjList G e) (hacyc : G.IsAcyclic) (u v : Fin n) :
    (labelComps (L.toSimpleAdjList hacyc).adj
      (tarjanBridges (L.toSimpleAdjList hacyc).adj)).compId[u.1] =
    (labelComps (L.toSimpleAdjList hacyc).adj
      (tarjanBridges (L.toSimpleAdjList hacyc).adj)).compId[v.1] ↔
      TwoEdgeConn G (e u) (e v) := by
  let L_Γ := L.toSimpleAdjList hacyc
  have hspec := labelComps_spec L_Γ (tarjanBridges L_Γ.adj)
    (fun a b hab ↦ isTarjanBridge_tarjanBridges_iff L_Γ hab)
  rw [hspec.2.2.2.1 u v, deleteEdges_isBridge_reachable_iff e]

/-- One-pass `O(n)` accumulation of reticulation counts per component ID. -/
private def countCompReticulations {n : ℕ} (outNbrs inNbrs : Vector (List (Fin n)) n)
    (compId : Vector ℕ n) : Vector ℕ n × ℕ :=
  (List.finRange n).foldl
    (fun (counts, steps) u ↦
      let cid := compId[u.1]
      if h : cid < n then
        if inNbrs[u.1].length == 2 && outNbrs[u.1].length == 1 then
          (counts.set cid (counts[cid] + 1), steps + 1)
        else (counts, steps + 1)
      else (counts, steps + 1))
    (Vector.replicate n 0, n)

/-- One-pass `O(n)` maximum over component reticulation counts. -/
private def maxCompCount {n : ℕ} (counts : Vector ℕ n) : ℕ × ℕ :=
  (List.finRange n).foldl (fun p c ↦ (max p.1 counts[c.1], p.2 + 1)) (0, 0)

/-- Constructive `O(n + |E|)` level algorithm returning `(levelVal, steps)`. -/
def compLevel {n : ℕ} (outNbrs : Vector (List (Fin n)) n) : ℕ × ℕ :=
  let (inNbrs, s1) := buildInNbrs outNbrs
  let (adj, s2) := buildUndirectedAdj outNbrs inNbrs
  let sBridge := tarjanBridges adj
  let sComp := labelComps adj sBridge
  let (counts, s5) := countCompReticulations outNbrs inNbrs sComp.compId
  let (levelVal, s6) := maxCompCount counts
  (levelVal, s1 + s2 + sBridge.steps + sComp.steps + s5 + s6)

private lemma countCompReticulations_fold_spec {V : Type*} [Fintype V] {G : Digraph V} {n : ℕ}
    {e : Fin n ≃ V} (outNbrs inNbrs : Vector (List (Fin n)) n) (compId : Vector ℕ n)
    (hcid : ∀ u : Fin n, compId[u.1] < n)
    (hret : ∀ u : Fin n, (inNbrs[u.1].length == 2 && outNbrs[u.1].length == 1) = true ↔
      IsReticulation G (e u)) :
    ∀ (us : List (Fin n)) (counts : Vector ℕ n) (steps : ℕ), us.Nodup →
      let step := fun (p : Vector ℕ n × ℕ) (u : Fin n) ↦
        let cid := compId[u.1]
        if h : cid < n then
          if inNbrs[u.1].length == 2 && outNbrs[u.1].length == 1 then
            (p.1.set cid (p.1[cid] + 1), p.2 + 1)
          else (p.1, p.2 + 1)
        else (p.1, p.2 + 1)
      let res := us.foldl step (counts, steps)
      (∀ c : Fin n, res.1[c.1] = counts[c.1] +
        (@Finset.filter (Fin n) (fun w ↦ w ∈ us ∧ compId[w.1] = c.1 ∧ IsReticulation G (e w))
          (Classical.decPred _) Finset.univ).card) ∧
      res.2 = steps + us.length
  | [], counts, steps, _ => ⟨fun c ↦ by simp, rfl⟩
  | u :: us, counts, steps, hus => by
    have hu_not : u ∉ us := (List.nodup_cons.mp hus).1
    have hu_cid : compId[u.1] < n := hcid u
    let step := fun (p : Vector ℕ n × ℕ) (w : Fin n) ↦
      let cid := compId[w.1]
      if h : cid < n then
        if inNbrs[w.1].length == 2 && outNbrs[w.1].length == 1 then
          (p.1.set cid (p.1[cid] + 1), p.2 + 1)
        else (p.1, p.2 + 1)
      else (p.1, p.2 + 1)
    let p₁ := step (counts, steps) u
    have hih := countCompReticulations_fold_spec outNbrs inNbrs compId hcid hret
      us p₁.1 p₁.2 (List.nodup_cons.mp hus).2
    have hp2 : p₁.2 = steps + 1 := by dsimp only [p₁, step]; split_ifs <;> rfl
    refine ⟨fun c ↦ ?_, by rw [List.foldl_cons, hih.2, hp2]; simp only [List.length_cons]; omega⟩
    rw [List.foldl_cons, hih.1 c]
    have hfilt_drop (h : ¬ (compId[u.1] = c.1 ∧ IsReticulation G (e u))) :
        (@Finset.filter (Fin n) (fun w ↦ w ∈ u :: us ∧ compId[w.1] = c.1 ∧ IsReticulation G (e w))
          (Classical.decPred _) Finset.univ) =
        (@Finset.filter (Fin n) (fun w ↦ w ∈ us ∧ compId[w.1] = c.1 ∧ IsReticulation G (e w))
          (Classical.decPred _) Finset.univ) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons]
      exact ⟨fun ⟨hw, hc, hr⟩ ↦ ⟨hw.elim (fun he ↦ absurd ⟨he ▸ hc, he ▸ hr⟩ h) id, hc, hr⟩,
        fun ⟨hm, hc, hr⟩ ↦ ⟨.inr hm, hc, hr⟩⟩
    by_cases hur : (inNbrs[u.1].length == 2 && outNbrs[u.1].length == 1) = true
    · have hur' : IsReticulation G (e u) := (hret u).mp hur
      have hp1 : p₁.1 = counts.set compId[u.1] (counts[compId[u.1]] + 1) := by
        dsimp only [p₁, step]; split_ifs <;> simp_all
      rw [hp1, Vector.getElem_set]
      by_cases huc : compId[u.1] = c.1
      · have hcnt_eq : counts[compId[u.1]] = counts[c.1] := by
          simpa [Fin.getElem_fin] using
            congrArg (fun i : Fin n ↦ counts[i]) (Fin.ext huc : (⟨compId[u.1], hu_cid⟩ : Fin n) = c)
        have hfilt : (@Finset.filter (Fin n) (fun w ↦
              w ∈ u :: us ∧ compId[w.1] = c.1 ∧ IsReticulation G (e w))
              (Classical.decPred _) Finset.univ) =
            insert u (@Finset.filter (Fin n) (fun w ↦
              w ∈ us ∧ compId[w.1] = c.1 ∧ IsReticulation G (e w))
              (Classical.decPred _) Finset.univ) := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            List.mem_cons]
          exact ⟨fun ⟨hw, hc, hr⟩ ↦ hw.elim .inl fun hm ↦ .inr ⟨hm, hc, hr⟩,
            fun h ↦ h.elim (fun he ↦ ⟨.inl he, he ▸ huc, he ▸ hur'⟩)
              fun ⟨hm, hc, hr⟩ ↦ ⟨.inr hm, hc, hr⟩⟩
        rw [ite_eq_left_iff.mpr fun h ↦ (h huc).elim, hcnt_eq, hfilt,
          Finset.card_insert_of_notMem (by simp [hu_not])]
        omega
      · rw [ite_eq_right_iff.mpr fun h ↦ (huc h).elim, hfilt_drop (fun ⟨hc, _⟩ ↦ huc hc)]
    · have hp1 : p₁.1 = counts := by dsimp only [p₁, step]; split_ifs <;> rfl
      rw [hp1, hfilt_drop (fun ⟨_, hr⟩ ↦ hur ((hret u).mpr hr))]

private lemma maxCompCount_fold_spec {n : ℕ} (counts : Vector ℕ n) :
    ∀ (us : List (Fin n)) (best steps : ℕ),
      let res := us.foldl (fun p c ↦ (max p.1 counts[c.1], p.2 + 1)) (best, steps)
      res.1 = max best (us.toFinset.sup fun c ↦ counts[c.1]) ∧ res.2 = steps + us.length
  | [], best, steps => ⟨by simp, rfl⟩
  | c :: cs, best, steps => by
    have hih := maxCompCount_fold_spec counts cs (max best counts[c.1]) (steps + 1)
    rw [List.foldl_cons]; dsimp only at *; rw [hih.1, hih.2]
    refine ⟨?_, by simp only [List.length_cons]; omega⟩
    rw [List.toFinset_cons, Finset.sup_insert]; exact Nat.max_assoc best counts[c.1] _

private lemma outNbrs_isReticulation_iff {V : Type*} [Fintype V] {G : Digraph V} {n : ℕ}
    {e : Fin n ≃ V} (L : OutAdjList G e) (u : Fin n) :
    ((buildInNbrs L.outNbrs).1[u.1].length == 2 && L.outNbrs[u.1].length == 1) = true ↔
      IsReticulation G (e u) := by
  simp_rw [← Fin.getElem_fin]
  rw [length_buildInNbrs_eq_inDegree L u, L.length_outNbrs_eq_outDegree u, isReticulation_iff]
  simp

/-- Correctness of `compLevel`: `(compLevel L.outNbrs).1 = level G`. -/
theorem compLevel_eq_level {V : Type*} [Fintype V] {G : Digraph V} {n : ℕ} {e : Fin n ≃ V}
    (L : OutAdjList G e) (hacyc : G.IsAcyclic) :
    (compLevel L.outNbrs).1 = level G := by
  classical
  let inNbrs := (buildInNbrs L.outNbrs).1
  let L_Γ := L.toSimpleAdjList hacyc
  let sBridge := tarjanBridges L_Γ.adj
  let sComp := labelComps L_Γ.adj sBridge
  have hcomp_spec := labelComps_spec L_Γ sBridge
    (fun a b hab ↦ isTarjanBridge_tarjanBridges_iff L_Γ hab)
  have hcid : ∀ u : Fin n, sComp.compId[u.1] < n := fun u ↦
    (hcomp_spec.2.1 u).trans_le hcomp_spec.2.2.1
  have hcnt := (countCompReticulations_fold_spec L.outNbrs inNbrs sComp.compId hcid
    (outNbrs_isReticulation_iff L) (List.finRange n) (Vector.replicate n 0) n
    (List.nodup_finRange n)).1
  let counts := (countCompReticulations L.outNbrs inNbrs sComp.compId).1
  have hcnt_eq : ∀ c : Fin n, counts[c.1] = (Finset.univ.filter fun w : Fin n ↦
      sComp.compId[w.1] = c.1 ∧ IsReticulation G (e w)).card := fun c ↦ by
    simpa [counts, countCompReticulations, List.mem_finRange] using hcnt c
  have hmax := (maxCompCount_fold_spec counts (List.finRange n) 0 0).1
  rw [List.toFinset_finRange, Nat.zero_max] at hmax
  have hcl_eq : (compLevel L.outNbrs).1 = Finset.univ.sup (fun c : Fin n ↦ counts[c.1]) := by
    dsimp only [compLevel, maxCompCount]
    rw [show (buildUndirectedAdj L.outNbrs (buildInNbrs L.outNbrs).1).1 = L_Γ.adj from rfl]
    exact hmax
  have hblock_eq : ∀ x : Fin n,
      counts[sComp.compId[x.1]]'(hcid x) = blockReticulationCount G (blockOf G (e x)) := by
    intro x
    have hc := hcnt_eq ⟨sComp.compId[x.1], hcid x⟩
    change counts[sComp.compId[x.1]]'(hcid x) = _ at hc
    rw [hc, blockReticulationCount_def]
    refine Finset.card_bij (fun w _ ↦ e w)
      (fun w hw ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact ⟨mem_verts_blockOf_iff.mpr ((compId_labelComps_eq_iff L hacyc w x).mp hw.1).symm,
          hw.2⟩)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun v hv ↦ ⟨e.symm v, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        have hconn : TwoEdgeConn G (e (e.symm v)) (e x) := by
          simpa using (mem_verts_blockOf_iff.mp hv.1).symm
        exact ⟨(compId_labelComps_eq_iff L hacyc (e.symm v) x).mpr hconn,
          by simpa using hv.2⟩, e.apply_symm_apply v⟩)
  rw [hcl_eq]
  refine le_antisymm (Finset.sup_le fun c _ ↦ ?_) ?_
  · by_cases hex : ∃ x : Fin n, sComp.compId[x.1] = c.1
    · rcases hex with ⟨x, hxc⟩
      have hfin : (⟨sComp.compId[x.1], hcid x⟩ : Fin n) = c := Fin.ext hxc
      have hcv : counts[c.1] = counts[sComp.compId[x.1]]'(hcid x) := by
        simpa [Fin.getElem_fin] using (congrArg (fun i : Fin n ↦ counts[i]) hfin).symm
      rw [hcv, hblock_eq x]
      exact (isBlock_blockOf G (e x)).blockReticulationCount_le_level
    · rw [hcnt_eq c, Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun w hw ↦
        hex ⟨w, (Finset.mem_filter.mp hw).2.1⟩)]
      exact Nat.zero_le _
  · rw [level_eq_sup_univ_blockOf]
    refine Finset.sup_le fun y _ ↦ ?_
    have hy : y = e (e.symm y) := (e.apply_symm_apply y).symm
    rw [hy, ← hblock_eq (e.symm y)]
    exact Finset.le_sup (f := fun c : Fin n ↦ counts[c.1])
      (Finset.mem_univ ⟨sComp.compId[(e.symm y).1], hcid (e.symm y)⟩)

private lemma compLevel_steps_le_exact {V : Type*} [Fintype V] {G : Digraph V} {n : ℕ}
    {e : Fin n ≃ V} (L : OutAdjList G e) (hacyc : G.IsAcyclic) :
    (compLevel L.outNbrs).2 ≤ 9 * n + 6 * G.arcCount := by
  classical
  let inNbrs := (buildInNbrs L.outNbrs).1
  let L_Γ := L.toSimpleAdjList hacyc
  let sBridge := tarjanBridges L_Γ.adj
  let sComp := labelComps L_Γ.adj sBridge
  have hs1 : (buildInNbrs L.outNbrs).2 = n + G.arcCount := steps_buildInNbrs_eq L
  have hs2 : (buildUndirectedAdj L.outNbrs inNbrs).2 = n + G.arcCount :=
    steps_buildUndirectedAdj_eq L inNbrs
  have hedge : (G.toSimpleGraphInclusive.comap e).edgeFinset.card = G.arcCount :=
    card_edgeFinset_comap_eq_arcCount L hacyc
  have hs3 : sBridge.steps ≤ 2 * (n + G.arcCount) := by
    rw [← hedge]; exact steps_tarjanBridges_le L_Γ
  have hcomp_spec := labelComps_spec L_Γ sBridge
    (fun a b hab ↦ isTarjanBridge_tarjanBridges_iff L_Γ hab)
  have hs4 : sComp.steps = 2 * n + ∑ u : Fin n, (L_Γ.adj[u]).length := hcomp_spec.2.2.2.2
  rw [L_Γ.sum_length_eq_two_mul_card_edgeFinset, hedge] at hs4
  have hcid : ∀ u : Fin n, sComp.compId[u.1] < n := fun u ↦
    (hcomp_spec.2.1 u).trans_le hcomp_spec.2.2.1
  have hs5 : (countCompReticulations L.outNbrs inNbrs sComp.compId).2 = 2 * n := by
    have h := (countCompReticulations_fold_spec L.outNbrs inNbrs sComp.compId hcid
      (outNbrs_isReticulation_iff L) (List.finRange n) (Vector.replicate n 0) n
      (List.nodup_finRange n)).2
    change (countCompReticulations L.outNbrs inNbrs sComp.compId).2 = _ at h
    rw [h, List.length_finRange]; omega
  have hs6 : (maxCompCount (countCompReticulations L.outNbrs inNbrs sComp.compId).1).2 = n := by
    have h := (maxCompCount_fold_spec
      (countCompReticulations L.outNbrs inNbrs sComp.compId).1 (List.finRange n) 0 0).2
    change (maxCompCount _).2 = _ at h
    rw [h, List.length_finRange, zero_add]
  have hst : (compLevel L.outNbrs).2 = (buildInNbrs L.outNbrs).2 +
      (buildUndirectedAdj L.outNbrs inNbrs).2 + sBridge.steps + sComp.steps +
      (countCompReticulations L.outNbrs inNbrs sComp.compId).2 +
      (maxCompCount (countCompReticulations L.outNbrs inNbrs sComp.compId).1).2 := rfl
  omega

/-- Explicit `O(n + |E|)` step-count bound for `compLevel`: at most `9 * (n + G.arcCount)`. -/
theorem compLevel_steps_le {V : Type*} [Fintype V] {G : Digraph V} {n : ℕ} {e : Fin n ≃ V}
    (L : OutAdjList G e) (hacyc : G.IsAcyclic) :
    (compLevel L.outNbrs).2 ≤ 9 * (n + G.arcCount) := by
  have h := compLevel_steps_le_exact L hacyc
  omega

/-- For any support network `G` of a rooted binary phylogenetic network `N`, `compLevel` runs in
at most `24 * N.arcCount` steps (`O(|E(N)|)`). -/
theorem compLevel_steps_le_of_isSupportNetwork {V : Type*} [Fintype V] {N G : Digraph V} {n : ℕ}
    {e : Fin n ≃ V} (L : OutAdjList G e) (hN : IsRootedBinaryPhylogeneticNetwork N)
    (hG : IsSupportNetwork N G) :
    (compLevel L.outNbrs).2 ≤ 24 * N.arcCount := by
  have h1 := compLevel_steps_le_exact L hG.isAcyclic
  have hn : n ≤ 2 * N.arcCount := by
    rw [← Fintype.card_fin n, Fintype.card_congr e]
    exact hN.card_le_two_mul_arcCount
  have hle : G.arcCount ≤ N.arcCount := Digraph.arcCount_mono hG.le
  omega

end BlockLabeling

/-! ### 3. Appendix A.3 Block Edge-Disjointness and Handshaking Sum -/

section AppendixA3

/-- Distinct blocks of `G` have pairwise disjoint directed edge finsets. -/
theorem pairwiseDisjoint_edgeFinset_blocksFinset {V : Type*} [Fintype V] (G : Digraph V) :
    (blocksFinset G : Set (Subdigraph G)).PairwiseDisjoint Subdigraph.edgeFinset := by
  intro B₁ h₁ B₂ h₂ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  rw [Subdigraph.mem_edgeFinset_iff] at he₁ he₂
  exact Set.disjoint_left.mp (pairwiseDisjoint_verts_blocksFinset G h₁ h₂ hne)
    (B₁.edge_vert he₁) (B₂.edge_vert he₂)

/-- The sum of arc counts across all blocks of `G` is at most `G.arcCount`. -/
theorem sum_edgeCount_blocksFinset_le {V : Type*} [Fintype V] (G : Digraph V) :
    ∑ B ∈ blocksFinset G, B.edgeCount ≤ G.arcCount := by
  classical
  simp_rw [Subdigraph.edgeCount_def]
  rw [← Finset.card_biUnion (pairwiseDisjoint_edgeFinset_blocksFinset G), ← card_arcFinset G]
  refine Finset.card_le_card fun e he ↦ ?_
  rw [Finset.mem_biUnion] at he
  rcases he with ⟨B, _, heB⟩
  rw [Subdigraph.mem_edgeFinset_iff] at heB
  exact mem_arcFinset_iff.mpr (B.adj_sub heB)

/-- For any spanning subdigraph `G ≤ N`, the sum of block arc counts is at most `N.arcCount`. -/
theorem sum_edgeCount_blocksFinset_le_of_le {V : Type*} [Fintype V] {N G : Digraph V}
    (hle : G ≤ N) : ∑ B ∈ blocksFinset G, B.edgeCount ≤ N.arcCount :=
  (sum_edgeCount_blocksFinset_le G).trans (Digraph.arcCount_mono hle)

/-- Each block `B` of a support network satisfies `blockReticulationCount G B ≤ B.edgeCount`. -/
theorem IsSupportNetwork.blockReticulationCount_le_edgeCount {V : Type*} [Fintype V]
    {N G : Digraph V} {B : Subdigraph G} (hN : IsRootedBinaryPhylogeneticNetwork N)
    (hG : IsSupportNetwork N G) (hB : IsBlock G B) :
    blockReticulationCount G B ≤ B.edgeCount := by
  have hhand := hG.blockReticulationCount_add_ncard_verts_eq_edgeCount_add_one hN hB
  obtain ⟨⟨v, hv⟩⟩ :=
    (Subdigraph.connected_iff.mp (isBridgelessConnected_iff.mp (isBlock_iff.mp hB).prop).1).nonempty
  have hpos : 1 ≤ B.verts.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, hv⟩
  omega

/-- Block handshaking sum and total-arc bounds for a support network `G` of `N`:
summing per-block handshaking identities over `blocksFinset G`, total block reticulations are at
most `G.arcCount`, total block arcs are at most `N.arcCount`, and `level G ≤ N.arcCount`. -/
theorem IsSupportNetwork.sum_blockReticulationCount_le_arcCount {V : Type*} [Fintype V]
    {N G : Digraph V} (hN : IsRootedBinaryPhylogeneticNetwork N) (hG : IsSupportNetwork N G) :
    (∑ B ∈ blocksFinset G, blockReticulationCount G B +
        ∑ B ∈ blocksFinset G, B.verts.ncard =
      (∑ B ∈ blocksFinset G, B.edgeCount) + (blocksFinset G).card) ∧
    ∑ B ∈ blocksFinset G, blockReticulationCount G B ≤ G.arcCount ∧
    ∑ B ∈ blocksFinset G, B.edgeCount ≤ N.arcCount ∧
    level G ≤ N.arcCount := by
  have hsum_id : ∑ B ∈ blocksFinset G, blockReticulationCount G B +
      ∑ B ∈ blocksFinset G, B.verts.ncard =
      (∑ B ∈ blocksFinset G, B.edgeCount) + (blocksFinset G).card := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun B hB ↦
      hG.blockReticulationCount_add_ncard_verts_eq_edgeCount_add_one hN
        (mem_blocksFinset_iff.mp hB), Finset.sum_add_distrib]
    simp
  have hret_le : ∑ B ∈ blocksFinset G, blockReticulationCount G B ≤
      ∑ B ∈ blocksFinset G, B.edgeCount :=
    Finset.sum_le_sum fun B hB ↦
      hG.blockReticulationCount_le_edgeCount hN (mem_blocksFinset_iff.mp hB)
  have hedge_N : ∑ B ∈ blocksFinset G, B.edgeCount ≤ N.arcCount :=
    sum_edgeCount_blocksFinset_le_of_le hG.le
  have hlev_le : level G ≤ N.arcCount := by
    rw [level_def]
    exact (Finset.sup_le fun B hB ↦ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hB).trans
      (hret_le.trans hedge_N)
  exact ⟨hsum_id, hret_le.trans (sum_edgeCount_blocksFinset_le G), hedge_N, hlev_le⟩

end AppendixA3

end Papers.arxiv_2505_11947

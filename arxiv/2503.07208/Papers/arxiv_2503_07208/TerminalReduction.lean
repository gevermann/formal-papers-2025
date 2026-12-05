module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyabrata Jana, Lawqueen Kanesh, Madhumita
   Kundu, Daniel Lokshtanov, Saket Saurabh, "A Quadratic Vertex Kernel and a Subexponential
   Algorithm for Subset-FAST", arXiv:2503.07208 (v1), https://arxiv.org/abs/2503.07208v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_07208.LinearTerminalBound

import Mathlib.Tactic.Linarith

/-!
# Section 4 (Part III): Constructive Polynomial-Step Terminal Reduction

This module formalizes the constructive polynomial-step Section-4 terminal reduction procedure
(`main.tex:608-921`) of Jana, Kanesh, Kundu, Lokshtanov, and Saurabh (`arXiv:2503.07208v1`)
under standard Lean axioms:

1. **Terminal-set erasure form of RR2**: `triangle_free_vertex_erase_sound`, showing that if
   `s ∈ S` participates in no cyclic triangle of a tournament `T`, replacing `S` with `S \ {s}` on
   the same vertex set `V` preserves `IsSubsetFASTRevYes T S k`.
2. **Constructive greedy conflict `$S$-packing`**: `computeConflictSPacking` and
   `computeConflictSPacking_spec`, greedily scanning `V × V × V` to construct a maximal
   arc-disjoint `$S$-triangle` packing `𝒞` in `O(|V|^3)` steps.
3. **Constructive alternating-path König matching and minimum vertex cover**:
   `computeKonigMatchingCover` and `computeKonigMatchingCover_spec`, augmenting a bipartite
   matching on `auxBipartiteH` via BFS alternating paths in at most `#X` phases and extracting a
   certified minimum vertex cover `M = (.inl '' (X \ Z_X)) ∪ (.inr '' Z_Y)` of size `#m` together
   with `cliqueUnion (fun _ : Fin #m ↦ 2) ⊑ auxBipartiteH`.
4. **Polynomial-step Section-4 terminal reducer**: `TerminalReductionResult`,
   `reduceTerminalsWithSteps`, `reduceTerminals`, `reduceTerminalsWithSteps_spec`, and
   `reduceTerminals_spec`, iteratively applying RR1–RR5 together with the conflict-packing and
   bipartite-matching No-checks in at most `(k.toNat + 1) * (Fintype.card V + 1)` reduction rounds
   to decide the instance or output an equivalent tournament `(T', S', k')` with `0 ≤ k' ≤ k`,
   `S' ⊆ S`, `NoManySTrianglesOnArcs T' (S' : Set V) k'`, and `(S'.card : ℤ) ≤ 4 * k'`.

## Main declarations

- `Papers.arxiv_2503_07208.triangle_free_vertex_erase_sound`
- `Papers.arxiv_2503_07208.computeConflictSPacking`,
  `Papers.arxiv_2503_07208.computeConflictSPacking_spec`
- `Papers.arxiv_2503_07208.computeKonigMatchingCover`,
  `Papers.arxiv_2503_07208.computeKonigMatchingCover_spec`
- `Papers.arxiv_2503_07208.TerminalReductionResult`,
  `Papers.arxiv_2503_07208.reduceTerminalsWithSteps`,
  `Papers.arxiv_2503_07208.reduceTerminals`,
  `Papers.arxiv_2503_07208.reduceTerminalsWithSteps_spec`,
  `Papers.arxiv_2503_07208.reduceTerminals_spec`

## Source correspondence

- `main.tex` (`arXiv:2503.07208v1`, lines 608–921):
  Reduction Rules 1–5,
  Observation 17, Lemma 18, Proposition 20, Observation 22, and Lemma 24.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_07208

open Finset Function
open scoped SimpleGraph

/-! ### 1. Fixed-Vertex Terminal Erasure Soundness for RR2 -/

section EraseTerminalRR2
variable {V : Type*}

private lemma isChain_map_subtype {D : Digraph V} {P : V → Prop} {Q : Digraph {v // P v}}
    (hQ : ∀ a b, Q.Adj a b → D.Adj a.1 b.1) {L : List {v // P v}} (hL : L.IsChain Q.Adj) :
    (L.map Subtype.val).IsChain D.Adj := by
  induction L with
  | nil => simp
  | cons a rest ih => cases rest with
    | nil => simp
    | cons b tail =>
      rw [List.isChain_cons_cons] at hL; exact List.isChain_cons_cons.mpr ⟨hQ a b hL.1, ih hL.2⟩

/-- Fixed-vertex terminal-erasure companion to `triangle_free_vertex_sound`
(`\label{redrule:triangle_free_vertex}`, `main.tex:615-633`): if `s ∈ S` lies in no cyclic triangle
of a tournament `T`, erasing `s` from the terminal set `S` (while keeping `V` and `T` unchanged)
preserves `IsSubsetFASTRevYes` at budget `k`. -/
theorem triangle_free_vertex_erase_sound {T : Digraph V} (hT : T.IsTournament) {S : Set V} {s : V}
    (hs : s ∈ S) (hno : ¬ ∃ Δ : Set V, T.IsCyclicTriangle Δ ∧ s ∈ Δ) (k : ℤ) :
    IsSubsetFASTRevYes T S k ↔ IsSubsetFASTRevYes T (S \ {s}) k := by
  refine ⟨fun ⟨F, hFfin, hFk, hFsub, hacyc⟩ ↦
      ⟨F, hFfin, hFk, hFsub, hacyc.anti_set Set.sdiff_subset⟩,
    fun ⟨F, hFfin, hFk, hFsub, hacyc⟩ ↦ (triangle_free_vertex_sound hT hs hno k).mpr ?_⟩
  let X : Set V := {v : V | v ≠ s}
  let ι : X × X → V × V := Prod.map Subtype.val Subtype.val
  have hι_inj : Function.Injective ι := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2)
  let F' : Set (X × X) := ι ⁻¹' F
  have hF'fin : F'.Finite := hFfin.preimage hι_inj.injOn
  have hF'le : F'.ncard ≤ F.ncard := by
    rw [← Set.ncard_image_of_injective F' hι_inj]
    exact Set.ncard_le_ncard (Set.image_preimage_subset ι F) hFfin
  refine ⟨F', hF'fin, by omega, fun ⟨u, v⟩ huv ↦ Digraph.induce_adj.mpr (hFsub huv),
    fun ⟨C', hC'cyc, s', hs'S, hs'C'⟩ ↦ ?_⟩
  let C : List V := C'.map Subtype.val
  have hCne : C ≠ [] := fun h ↦ hC'cyc.ne_nil (List.map_eq_nil_iff.mp h)
  have hrel : ∀ a b : X, (reverseArcs (T.induce X) F').Adj a b → (reverseArcs T F).Adj a.1 b.1 :=
    fun a b hab ↦ ⟨((reverseArcs_adj ..).mp hab).1.imp Digraph.induce_adj.mp id,
      ((reverseArcs_adj ..).mp hab).2⟩
  have hClast : (reverseArcs T F).Adj (C.getLast hCne) (C.head hCne) := by
    rw [List.getLast_map, List.head_map]; exact hrel _ _ hC'cyc.adj_getLast_head
  exact hacyc ⟨C, ⟨hCne, hC'cyc.nodup.map Subtype.val_injective,
    isChain_map_subtype hrel hC'cyc.isChain, hClast⟩, s'.1, ⟨hs'S, s'.2⟩, List.mem_map_of_mem hs'C'⟩

end EraseTerminalRR2

/-! ### 2. Constructive Greedy Conflict `$S$-Packing` -/

section GreedyConflictSPacking

/-- Checks whether `(u, v, w)` forms a directed `$S$-triangle` `u → v → w → u` in `T`. -/
def isOrderedSTriangle {V : Type*} [DecidableEq V] (T : Digraph V) [DecidableRel T.Adj]
    (S : Finset V) (t : V × V × V) : Bool :=
  let (u, v, w) := t
  decide (u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ T.Adj u v ∧ T.Adj v w ∧ T.Adj w u ∧ (u ∈ S ∨ v ∈ S ∨ w ∈ S))

/-- Greedily accumulates arc-disjoint `$S$-triangles` from a candidate list of triples. -/
def greedyPackingStep {V : Type*} [DecidableEq V] (T : Digraph V) [DecidableRel T.Adj]
    (S : Finset V) : List (V × V × V) → Finset (Finset V) × Finset (V × V)
  | [] => (∅, ∅)
  | (u, v, w) :: rest =>
    let (acc, used) := greedyPackingStep T S rest
    if isOrderedSTriangle T S (u, v, w) &&
        decide ((u, v) ∉ used ∧ (v, w) ∉ used ∧ (w, u) ∉ used) then
      (insert ({u, v, w} : Finset V) acc, insert (u, v) (insert (v, w) (insert (w, u) used)))
    else (acc, used)

/-- Constructive greedy conflict `$S$-packing` (`main.tex:768-770`), returning `(𝒞_fin, usedArcs)`
where `𝒞_fin : Finset (Finset V)` lifts to `conflictSPackingSet 𝒞_fin`. -/
def computeConflictSPacking {V : Type*} [Fintype V] [LinearOrder V] (T : Digraph V)
    [DecidableRel T.Adj] (S : Finset V) : Finset (Finset V) × Finset (V × V) :=
  let U := Finset.univ.sort (· ≤ ·)
  let triples := U.flatMap fun u ↦ U.flatMap fun v ↦ U.map fun w ↦ (u, v, w)
  greedyPackingStep T S triples

/-- Set-level conflict `$S$-packing` extracted from `computeConflictSPacking`. -/
def conflictSPackingSet {V : Type*} (𝒞_fin : Finset (Finset V)) : Set (Set V) :=
  (fun Δ : Finset V ↦ (Δ : Set V)) '' (𝒞_fin : Set (Finset V))

private lemma greedyPackingStep_invariant {V : Type*} [DecidableEq V] {T : Digraph V}
    [DecidableRel T.Adj] (hT : T.IsOriented) (S : Finset V) (L : List (V × V × V)) :
    let res := greedyPackingStep T S L
    let 𝒞 := conflictSPackingSet res.1
    IsArcDisjointSPacking T (S : Set V) 𝒞 ∧
    (res.2 : Set (V × V)) = packingArcs T 𝒞 ∧
    (#res.1 = 𝒞.ncard) ∧
    (∀ t ∈ L, isOrderedSTriangle T S t = true →
      ¬ Disjoint ({(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)} : Set (V × V))
        (res.2 : Set (V × V))) := by
  induction L with
  | nil => simp [greedyPackingStep, conflictSPackingSet, isArcDisjointSPacking_iff, packingArcs_def]
  | cons t rest ih =>
    rcases t with ⟨u, v, w⟩
    obtain ⟨hpack, hused, hcard, hhit⟩ := ih
    dsimp only [greedyPackingStep]
    set prev := greedyPackingStep T S rest
    by_cases hcond : (isOrderedSTriangle T S (u, v, w) &&
        decide ((u, v) ∉ prev.2 ∧ (v, w) ∉ prev.2 ∧ (w, u) ∉ prev.2)) = true
    · simp only [hcond, ↓reduceIte]
      obtain ⟨htri_b, hdisj_b⟩ := Bool.and_eq_true_iff.mp hcond
      obtain ⟨huv, hvw, huw, hadj1, hadj2, hadj3, hs_mem⟩ :=
        of_decide_eq_true (by simpa [isOrderedSTriangle] using htri_b)
      obtain ⟨hnuv, hnvw, hnwu⟩ := of_decide_eq_true hdisj_b
      let Δf : Finset V := {u, v, w}
      have hΔ_coe : (Δf : Set V) = {u, v, w} := by simp [Δf]
      have hΔ_S : IsSTriangle T (S : Set V) (Δf : Set V) := by
        rw [hΔ_coe]
        refine ⟨⟨u, v, w, huv, hvw, huw, rfl, hadj1, hadj2, hadj3⟩, ?_⟩
        rcases hs_mem with hu | hv | hw
        exacts [⟨u, by simp, hu⟩, ⟨v, by simp, hv⟩, ⟨w, by simp, hw⟩]
      have hΔ_arcs : triangleArcs T (Δf : Set V) = {(u, v), (v, w), (w, u)} :=
        hΔ_coe ▸ triangleArcs_eq_of_cyclic hT hadj1 hadj2 hadj3
      have hdisj_prev : Disjoint (triangleArcs T (Δf : Set V))
          (packingArcs T (conflictSPackingSet prev.1)) := by
        rw [hΔ_arcs, ← hused]
        refine Set.disjoint_left.mpr fun e he hmem ↦ ?_
        rcases he with rfl | rfl | he3
        exacts [hnuv hmem, hnvw hmem, hnwu (Set.mem_singleton_iff.mp he3 ▸ hmem)]
      have hnot_in_C : (Δf : Set V) ∉ conflictSPackingSet prev.1 := fun hmem ↦ by
        have huv_in : (u, v) ∈ triangleArcs T (Δf : Set V) := by rw [hΔ_arcs]; simp
        exact Set.disjoint_left.mp hdisj_prev huv_in (mem_packingArcs_iff.mpr ⟨_, hmem, huv_in⟩)
      have hnot_in_fin : Δf ∉ prev.1 := fun hmem ↦ hnot_in_C ⟨Δf, hmem, rfl⟩
      have hC_ins : conflictSPackingSet (insert Δf prev.1) =
          insert (Δf : Set V) (conflictSPackingSet prev.1) := by
        simp [conflictSPackingSet, Finset.coe_insert, Set.image_insert_eq]
      have hpack_new : IsArcDisjointSPacking T (S : Set V)
          (conflictSPackingSet (insert Δf prev.1)) := by
        rw [hC_ins]
        refine ⟨fun Δ hΔ ↦ (Set.mem_insert_iff.mp hΔ).elim (fun h ↦ h ▸ hΔ_S) (hpack.1 Δ),
          fun Δ₁ h₁ Δ₂ h₂ hne ↦ ?_⟩
        rcases Set.mem_insert_iff.mp h₁ with rfl | hm₁ <;>
          rcases Set.mem_insert_iff.mp h₂ with rfl | hm₂
        exacts [(hne rfl).elim,
          hdisj_prev.mono_right fun _ he ↦ mem_packingArcs_iff.mpr ⟨Δ₂, hm₂, he⟩,
          (hdisj_prev.mono_right fun _ he ↦ mem_packingArcs_iff.mpr ⟨Δ₁, hm₁, he⟩).symm,
          hpack.2 hm₁ hm₂ hne]
      have hused_new : ((insert (u, v) (insert (v, w) (insert (w, u) prev.2)) : Finset (V × V)) :
          Set (V × V)) = packingArcs T (conflictSPackingSet (insert Δf prev.1)) := by
        rw [hC_ins]; ext e; constructor
        · intro he
          simp only [Finset.coe_insert, Set.mem_insert_iff] at he
          rcases he with rfl | rfl | rfl | hprev
          · exact mem_packingArcs_iff.mpr ⟨Δf, Set.mem_insert _ _, hΔ_arcs ▸ by simp⟩
          · exact mem_packingArcs_iff.mpr ⟨Δf, Set.mem_insert _ _, hΔ_arcs ▸ by simp⟩
          · exact mem_packingArcs_iff.mpr ⟨Δf, Set.mem_insert _ _, hΔ_arcs ▸ by simp⟩
          · obtain ⟨Δ, hΔ, heΔ⟩ := mem_packingArcs_iff.mp (hused ▸ hprev)
            exact mem_packingArcs_iff.mpr ⟨Δ, Set.mem_insert_of_mem _ hΔ, heΔ⟩
        · intro he
          obtain ⟨Δ, hΔ, heΔ⟩ := mem_packingArcs_iff.mp he
          simp only [Finset.coe_insert, Set.mem_insert_iff]
          rcases Set.mem_insert_iff.mp hΔ with rfl | hΔ'
          · rw [hΔ_arcs] at heΔ
            rcases heΔ with rfl | rfl | he3
            exacts [.inl rfl, .inr (.inl rfl), .inr (.inr (.inl (Set.mem_singleton_iff.mp he3)))]
          · exact .inr (.inr (.inr (hused.symm ▸ mem_packingArcs_iff.mpr ⟨Δ, hΔ', heΔ⟩)))
      have hcard_new : #(insert Δf prev.1) = (conflictSPackingSet (insert Δf prev.1)).ncard := by
        rw [Finset.card_insert_of_notMem hnot_in_fin, hC_ins,
          Set.ncard_insert_of_notMem hnot_in_C (prev.1.finite_toSet.image _), hcard]
      refine ⟨hpack_new, hused_new, hcard_new, fun t' ht' htri' ↦ ?_⟩
      rcases List.mem_cons.mp ht' with rfl | ht_rest
      · rw [Set.not_disjoint_iff]; exact ⟨(u, v), by simp, by simp⟩
      · exact fun hd ↦ hhit t' ht_rest htri' (hd.mono_right fun x hx ↦ by simp [hx])
    · simp only [hcond]
      refine ⟨hpack, hused, hcard, fun t' ht' htri' ↦ ?_⟩
      rcases List.mem_cons.mp ht' with rfl | ht_rest
      · rw [htri', Bool.true_and] at hcond
        have hnot_all : ¬ ((u, v) ∉ prev.2 ∧ (v, w) ∉ prev.2 ∧ (w, u) ∉ prev.2) :=
          fun h ↦ hcond (decide_eq_true h)
        rw [Set.not_disjoint_iff]
        by_cases h1 : (u, v) ∈ prev.2
        · exact ⟨(u, v), by simp, h1⟩
        · by_cases h2 : (v, w) ∈ prev.2
          · exact ⟨(v, w), by simp, h2⟩
          · have h3 : (w, u) ∈ prev.2 := by by_contra h3; exact hnot_all ⟨h1, h2, h3⟩
            exact ⟨(w, u), by simp, h3⟩
      · exact hhit t' ht_rest htri'

/-- Soundness of `computeConflictSPacking`: returns a genuine conflict `$S$-packing` `𝒞` together
with its exact arc set `packingArcs T 𝒞`, cardinality `#𝒞_fin = 𝒞.ncard`, and vertex set. -/
theorem computeConflictSPacking_spec {V : Type*} [Fintype V] [LinearOrder V] {T : Digraph V}
    [DecidableRel T.Adj] (hT : T.IsOriented) (S : Finset V) :
    let (𝒞_fin, usedArcs) := computeConflictSPacking T S
    let 𝒞 := conflictSPackingSet 𝒞_fin
    IsConflictSPacking T (S : Set V) 𝒞 ∧
    (usedArcs : Set (V × V)) = packingArcs T 𝒞 ∧
    #𝒞_fin = 𝒞.ncard ∧
    ((𝒞_fin.biUnion id : Finset V) : Set V) = packingVerts 𝒞 := by
  let U := (Finset.univ : Finset V).sort (· ≤ ·)
  have hU_mem : ∀ x : V, x ∈ U :=
    fun x ↦ (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_univ x)
  let triples := U.flatMap fun u ↦ U.flatMap fun v ↦ U.map fun w ↦ (u, v, w)
  have htri_mem : ∀ u v w : V, (u, v, w) ∈ triples := fun u v w ↦
    List.mem_flatMap.mpr ⟨u, hU_mem u, List.mem_flatMap.mpr
      ⟨v, hU_mem v, List.mem_map_of_mem (hU_mem w)⟩⟩
  obtain ⟨hpack, hused, hcard, hhit⟩ := greedyPackingStep_invariant hT S triples
  refine ⟨isConflictSPacking_iff_forall_not_disjoint.mpr ⟨hpack, fun Δ hΔ ↦ ?_⟩, hused, hcard, ?_⟩
  · obtain ⟨⟨u, v, w, huv, hvw, huw, rfl, h1, h2, h3⟩, s, hsΔ, hsS⟩ := hΔ
    have hs_or : u ∈ S ∨ v ∈ S ∨ w ∈ S := by
      rcases hsΔ with rfl | rfl | rfl
      exacts [.inl hsS, .inr (.inl hsS), .inr (.inr hsS)]
    have hord : isOrderedSTriangle T S (u, v, w) = true :=
      decide_eq_true ⟨huv, hvw, huw, h1, h2, h3, hs_or⟩
    rw [triangleArcs_eq_of_cyclic hT h1 h2 h3, ← hused]
    exact hhit (u, v, w) (htri_mem u v w) hord
  · ext x; simp [conflictSPackingSet, mem_packingVerts_iff]

end GreedyConflictSPacking

/-! ### 3. Polynomial Alternating-Path König Matching and Minimum Vertex Cover -/

section KonigAlternatingPath

/-- Finite bipartite matching state between `X : Finset α` and `Y : Finset β`: a list of matched
pairs `(x, y)` with `x ∈ X`, `y ∈ Y`, `R x y`, and nodup projections. -/
def IsValidPairMatching {α β : Type*}
    (R : α → β → Prop) (X : Finset α) (Y : Finset β) (m : List (α × β)) : Prop :=
  (∀ p ∈ m, p.1 ∈ X ∧ p.2 ∈ Y ∧ R p.1 p.2) ∧ (m.map Prod.fst).Nodup ∧ (m.map Prod.snd).Nodup

/-- Flips a bipartite matching `m` along an augmenting alternating path `path`. -/
def augmentMatching {α β : Type*} [DecidableEq β]
    (m : List (α × β)) (path : List (α × β)) : List (α × β) :=
  let dropY : Finset β := (path.dropLast.map Prod.snd).toFinset
  path ++ m.filter fun p ↦ p.2 ∉ dropY

/-- Alternating BFS from `frontier ⊆ visX`: expands to `newY = N(frontier) \ visY`, returns an
augmenting path if any `y ∈ newY` is unmatched in `m`, or steps along `m` to `nextFrontier`. -/
def bfsAugmentLoop {α β : Type*} [DecidableEq α] [DecidableEq β]
    (R : α → β → Prop) [DecidableRel R] (orderX : List α) (orderY : List β) (m : List (α × β)) :
    ℕ → Finset α → Finset β → List (α × List (α × β)) →
      Sum (List (α × β)) (Finset α × Finset β)
  | 0, visX, visY, _ => .inr (visX, visY)
  | _ + 1, visX, visY, [] => .inr (visX, visY)
  | fuel + 1, visX, visY, frontier =>
    let stepY : List (β × List (α × β)) :=
      frontier.flatMap fun ⟨x, pfx⟩ ↦
        (orderY.filter fun y ↦ R x y && decide (y ∉ visY)).map fun y ↦ (y, pfx ++ [(x, y)])
    match stepY.find? fun q ↦ decide (∀ p ∈ m, p.2 ≠ q.1) with
    | some (_, augPath) => .inl augPath
    | none =>
      let newY : Finset β := (stepY.map Prod.fst).toFinset
      let visY' : Finset β := visY ∪ newY
      let nextRaw : List (α × List (α × β)) :=
        (orderY.filter (· ∈ newY)).filterMap fun y ↦
          match stepY.find? fun q ↦ decide (q.1 = y), m.find? fun p ↦ decide (p.2 = y) with
          | some (_, pfx), some (x', _) => if x' ∈ visX then none else some (x', pfx)
          | _, _ => none
      let newX : Finset α := (nextRaw.map Prod.fst).toFinset
      let nextFrontier : List (α × List (α × β)) :=
        (orderX.filter (· ∈ newX)).filterMap fun x' ↦ nextRaw.find? fun e ↦ decide (e.1 = x')
      bfsAugmentLoop R orderX orderY m fuel (visX ∪ newX) visY' nextFrontier

/-- Runs up to `phases` alternating-path BFS augmentations on `(orderX, orderY, R)`, returning
`(m, M)` where `M ⊆ α ⊕ β` is the König minimum vertex cover `(.inl '' (X \ ZX)) ∪ (.inr '' ZY)`. -/
def konigAugmentPhases {α β : Type*} [DecidableEq α] [DecidableEq β]
    (R : α → β → Prop) [DecidableRel R] (orderX : List α) (orderY : List β) :
    ℕ → List (α × β) → List (α × β) × Finset (α ⊕ β)
  | 0, m => (m, orderX.toFinset.image Sum.inl)
  | phases + 1, m =>
    let X := orderX.toFinset
    let unmL : List α := orderX.filter fun x ↦ decide (∀ p ∈ m, p.1 ≠ x)
    let initFrontier : List (α × List (α × β)) := unmL.map fun x ↦ (x, [])
    match bfsAugmentLoop R orderX orderY m (#X + 1) unmL.toFinset ∅ initFrontier with
    | .inl augPath => konigAugmentPhases R orderX orderY phases (augmentMatching m augPath)
    | .inr (ZX, ZY) => (m, (X \ ZX).image Sum.inl ∪ ZY.image Sum.inr)

/-- Constructive polynomial-step König maximum matching and minimum vertex cover on `auxBipartiteH`
between `X = usedArcs` (`packingArcs T 𝒞`) and `Y = S₁` (`S \ packingVerts 𝒞`). -/
def computeKonigMatchingCover {V : Type*} [Fintype V] [LinearOrder V]
    (T : Digraph V) [DecidableRel T.Adj] (usedArcs : Finset (V × V)) (S₁ : Finset V) :
    List ((V × V) × V) × Finset ((V × V) ⊕ V) :=
  let U := (Finset.univ : Finset V).sort (· ≤ ·)
  let orderX := (U.flatMap fun u ↦ U.map fun v ↦ (u, v)).filter (· ∈ usedArcs)
  let orderY := S₁.sort (· ≤ ·)
  konigAugmentPhases (fun e y ↦ T.Adj y e.1 ∧ T.Adj e.2 y) orderX orderY (#usedArcs + 1) []

private def IsAltPrefixToX {α β : Type*}
    (R : α → β → Prop) (X : Finset α) (Y : Finset β) (m : List (α × β))
    (visX : Finset α) (visY : Finset β) (x' : α) (pfx : List (α × β)) : Prop :=
  x' ∈ visX ∧ x' ∈ X ∧
  (∀ q ∈ pfx, q.1 ∈ visX ∧ q.2 ∈ visY ∧ q.1 ∈ X ∧ q.2 ∈ Y ∧ R q.1 q.2) ∧
  (pfx.map Prod.fst).Nodup ∧ (pfx.map Prod.snd).Nodup ∧
  (∀ q ∈ pfx, q.1 ≠ x') ∧
  match pfx with
  | [] => ∀ p ∈ m, p.1 ≠ x'
  | head :: _ =>
    (∀ p ∈ m, p.1 ≠ head.1) ∧
    (pfx.IsChain fun q₁ q₂ ↦ (q₂.1, q₁.2) ∈ m) ∧
    (∃ qLast, pfx.getLast? = some qLast ∧ (x', qLast.2) ∈ m)

private def IsAugmentingPath {α β : Type*}
    (R : α → β → Prop) (X : Finset α) (Y : Finset β) (m : List (α × β))
    (aug : List (α × β)) : Prop :=
  ∃ hne : aug ≠ [],
    (∀ q ∈ aug, q.1 ∈ X ∧ q.2 ∈ Y ∧ R q.1 q.2) ∧
    (aug.map Prod.fst).Nodup ∧ (aug.map Prod.snd).Nodup ∧
    (∀ p ∈ m, p.1 ≠ (aug.head hne).1) ∧
    (∀ p ∈ m, p.2 ≠ (aug.getLast hne).2) ∧
    aug.IsChain fun q₁ q₂ ↦ (q₂.1, q₁.2) ∈ m

private lemma nodup_getElem_eq {γ : Type*} {l : List γ} (hnd : l.Nodup)
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hget : l[i]'hi = l[j]'hj) : i = j :=
  Fin.val_eq_of_eq ((@List.nodup_iff_injective_getElem _ l).mp hnd (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩)
    hget)

private lemma pair_eq_of_fst_eq {α β : Type*} {m : List (α × β)}
    (hnd : (m.map Prod.fst).Nodup) {p₁ p₂ : α × β} (h₁ : p₁ ∈ m) (h₂ : p₂ ∈ m)
    (hfst : p₁.1 = p₂.1) : p₁ = p₂ := by
  obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem h₁
  obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem h₂
  have hget : (m.map Prod.fst)[i₁]'(by simpa using hi₁) =
      (m.map Prod.fst)[i₂]'(by simpa using hi₂) := by simpa using hfst
  have hij := nodup_getElem_eq hnd (by simpa using hi₁) (by simpa using hi₂) hget
  subst hij; rfl

private lemma augmentMatching_spec {α β : Type*} [DecidableEq β]
    {R : α → β → Prop} {X : Finset α} {Y : Finset β} {m aug : List (α × β)}
    (hm : IsValidPairMatching R X Y m) (haug : IsAugmentingPath R X Y m aug) :
    IsValidPairMatching R X Y (augmentMatching m aug) ∧
      (augmentMatching m aug).length = m.length + 1 := by
  classical
  obtain ⟨hne, hq_mem, hnd_x, hnd_y, hunm_x, hunm_y, hch⟩ := haug
  let dropY : Finset β := (aug.dropLast.map Prod.snd).toFinset
  let m' := m.filter fun p ↦ p.2 ∉ dropY
  have haug_sub : ∀ p ∈ augmentMatching m aug, p.1 ∈ X ∧ p.2 ∈ Y ∧ R p.1 p.2 := fun p hp ↦
    (List.mem_append.mp hp).elim (hq_mem p) (fun hm' ↦ hm.1 p (List.mem_of_mem_filter hm'))
  have hchain_idx : ∀ (i : ℕ) (hi : i + 1 < aug.length),
      ((aug[i + 1]'hi).1, (aug[i]'(Nat.lt_of_succ_lt hi)).2) ∈ m :=
    fun i hi ↦ List.isChain_iff_getElem.mp hch i hi
  have hfst_in_m : ∀ x ∈ (aug.map Prod.fst), x ≠ (aug.head hne).1 →
      ∃ y ∈ dropY, (x, y) ∈ m := fun x hx hne_head ↦ by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
    cases k with
    | zero => exact (hne_head (by simp [List.head_eq_getElem_zero])).elim
    | succ j =>
      have hj_lt : j < aug.dropLast.length := by rw [List.length_dropLast]; omega
      exact ⟨(aug[j]'(Nat.lt_of_succ_lt hk)).2,
        (List.getElem_dropLast hj_lt) ▸
          List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem hj_lt)),
        hchain_idx j hk⟩
  have hdisj_fst : ∀ x ∈ aug.map Prod.fst, ∀ x' ∈ m'.map Prod.fst, x ≠ x' := by
    intro x hx _ hx' rfl
    obtain ⟨p, hp_filt, rfl⟩ := List.mem_map.mp hx'
    obtain ⟨hp_m, hp_nd⟩ := List.mem_filter.mp hp_filt
    by_cases hhead : p.1 = (aug.head hne).1
    · exact hunm_x p hp_m hhead
    · obtain ⟨y, hy_drop, hpy_m⟩ := hfst_in_m p.1 hx hhead
      exact (of_decide_eq_true hp_nd)
        (congrArg Prod.snd (pair_eq_of_fst_eq hm.2.1 hp_m hpy_m rfl) ▸ hy_drop)
  have hdisj_snd : ∀ y ∈ aug.map Prod.snd, ∀ y' ∈ m'.map Prod.snd, y ≠ y' := by
    intro y hy _ hy' rfl
    obtain ⟨p, hp_filt, rfl⟩ := List.mem_map.mp hy'
    obtain ⟨hp_m, hp_nd⟩ := List.mem_filter.mp hp_filt
    rw [← List.dropLast_append_getLast hne, List.map_append, List.mem_append] at hy
    rcases hy with hy_drop | hy_last
    · exact (of_decide_eq_true hp_nd) (List.mem_toFinset.mpr hy_drop)
    · simp only [List.map_singleton, List.mem_singleton] at hy_last
      exact hunm_y p hp_m hy_last
  have hnd_fst_new : ((augmentMatching m aug).map Prod.fst).Nodup := by
    change ((aug ++ m').map Prod.fst).Nodup; rw [List.map_append]
    exact List.nodup_append.mpr ⟨hnd_x, hm.2.1.sublist (List.filter_sublist.map _), hdisj_fst⟩
  have hnd_snd_new : ((augmentMatching m aug).map Prod.snd).Nodup := by
    change ((aug ++ m').map Prod.snd).Nodup; rw [List.map_append]
    exact List.nodup_append.mpr ⟨hnd_y, hm.2.2.sublist (List.filter_sublist.map _), hdisj_snd⟩
  have hdrop_sub_m : dropY ⊆ (m.map Prod.snd).toFinset := fun y hy ↦ by
    obtain ⟨q, hq_drop, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq_drop
    have hj_aug : j + 1 < aug.length := by rw [List.length_dropLast] at hj; omega
    rw [List.getElem_dropLast hj]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hchain_idx j hj_aug, rfl⟩)
  have hdrop_card : #dropY = aug.length - 1 := by
    rw [List.toFinset_card_of_nodup (hnd_y.sublist ((List.dropLast_sublist aug).map _)),
      List.length_map, List.length_dropLast]
  have hm'_len : m'.length + #dropY = m.length := by
    have hpart := List.length_eq_length_filter_add (l := m) (fun p : α × β ↦ decide (p.2 ∉ dropY))
    have hcomp : (m.filter fun p ↦ !decide (p.2 ∉ dropY)).length = #dropY := by
      have hmap_eq : ((m.filter fun p ↦ !decide (p.2 ∉ dropY)).map Prod.snd).toFinset = dropY := by
        ext y; simp only [List.mem_toFinset, List.mem_map, List.mem_filter, Bool.not_eq_true',
          decide_eq_false_iff_not, not_not]
        constructor
        · rintro ⟨p, ⟨_, hy⟩, rfl⟩; exact hy
        · intro hy
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hdrop_sub_m hy))
          exact ⟨p, ⟨hp, hy⟩, rfl⟩
      calc (m.filter fun p ↦ !decide (p.2 ∉ dropY)).length
          = ((m.filter fun p ↦ !decide (p.2 ∉ dropY)).map Prod.snd).length :=
              (List.length_map _).symm
        _ = #((m.filter fun p ↦ !decide (p.2 ∉ dropY)).map Prod.snd).toFinset :=
              (List.toFinset_card_of_nodup (hm.2.2.sublist (List.filter_sublist.map _))).symm
        _ = #dropY := congrArg Finset.card hmap_eq
    dsimp only [m']; omega
  have hpos : 1 ≤ aug.length := List.length_pos_of_ne_nil hne
  exact ⟨⟨haug_sub, hnd_fst_new, hnd_snd_new⟩,
    by change (aug ++ m').length = m.length + 1; rw [List.length_append]; omega⟩

private lemma extend_altPrefix_to_aug {α β : Type*}
    {R : α → β → Prop} {X : Finset α} {Y : Finset β} {m : List (α × β)}
    {visX : Finset α} {visY : Finset β} {x : α} {pfx : List (α × β)} {y : β}
    (hpfx : IsAltPrefixToX R X Y m visX visY x pfx)
    (hyY : y ∈ Y) (hxy : R x y) (hy_not_vis : y ∉ visY) (hy_unm : ∀ p ∈ m, p.2 ≠ y) :
    IsAugmentingPath R X Y m (pfx ++ [(x, y)]) := by
  classical
  obtain ⟨_, hxX, hq_mem, hnd_x, hnd_y, hne_x, hrest⟩ := hpfx
  have hne : pfx ++ [(x, y)] ≠ [] := by simp
  have hq_all : ∀ q ∈ pfx ++ [(x, y)], q.1 ∈ X ∧ q.2 ∈ Y ∧ R q.1 q.2 := fun q hq ↦
    (List.mem_append.mp hq).elim (fun hp ↦ (hq_mem q hp).2.2)
      (fun hs ↦ (List.mem_singleton.mp hs) ▸ ⟨hxX, hyY, hxy⟩)
  have hnd_x' : ((pfx ++ [(x, y)]).map Prod.fst).Nodup := by
    rw [List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨hnd_x, List.nodup_singleton x, fun a ha b hb hab ↦ ?_⟩
    rw [List.mem_singleton] at hb
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
    exact hne_x q hq (hab.trans hb)
  have hnd_y' : ((pfx ++ [(x, y)]).map Prod.snd).Nodup := by
    rw [List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨hnd_y, List.nodup_singleton y, fun a ha b hb hab ↦ ?_⟩
    rw [List.mem_singleton] at hb
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
    have hqy : q.2 = y := hab.trans hb
    exact hy_not_vis (hqy ▸ (hq_mem q hq).2.1)
  have hlast_eq : (pfx ++ [(x, y)]).getLast hne = (x, y) := List.getLast_append_singleton _
  refine ⟨hne, hq_all, hnd_x', hnd_y', ?_, fun p hp ↦ by rw [hlast_eq]; exact hy_unm p hp, ?_⟩
  · cases pfx with
    | nil => simpa using hrest
    | cons _ _ => simpa using hrest.1
  · cases pfx with
    | nil => simp
    | cons hd tl =>
      obtain ⟨_, hch_pfx, qLast, hlast_pfx, hxm⟩ := hrest
      refine List.isChain_append.mpr ⟨hch_pfx, List.isChain_singleton _, fun q hq z hz ↦ ?_⟩
      have hq_eq : (hd :: tl).getLast? = some q := Option.mem_def.mp hq
      have hqq : q = qLast := Option.some.inj (hq_eq.symm.trans hlast_pfx)
      have hz_eq : z = (x, y) := Option.some.inj (Option.mem_def.mp hz).symm
      rw [hqq, hz_eq]; exact hxm

private lemma extend_altPrefix_to_next {α β : Type*} [DecidableEq α] [DecidableEq β]
    {R : α → β → Prop} {X : Finset α} {Y : Finset β} {m : List (α × β)}
    (hm : IsValidPairMatching R X Y m)
    {visX newX : Finset α} {visY newY : Finset β} {x x' : α} {pfx : List (α × β)} {y : β}
    (hpfx : IsAltPrefixToX R X Y m visX visY x pfx)
    (hyY : y ∈ Y) (hxy : R x y) (hy_not_vis : y ∉ visY) (hy_new : y ∈ newY)
    (hx'_m : (x', y) ∈ m) (hx'_not_vis : x' ∉ visX) (hx'_new : x' ∈ newX) :
    IsAltPrefixToX R X Y m (visX ∪ newX) (visY ∪ newY) x' (pfx ++ [(x, y)]) := by
  obtain ⟨hx_vis, hxX, hq_mem, hnd_x, hnd_y, hne_x, hrest⟩ := hpfx
  have hq_all : ∀ q ∈ pfx ++ [(x, y)],
      q.1 ∈ visX ∪ newX ∧ q.2 ∈ visY ∪ newY ∧ q.1 ∈ X ∧ q.2 ∈ Y ∧ R q.1 q.2 := fun q hq ↦ by
    rcases List.mem_append.mp hq with hp | hs
    · obtain ⟨h1, h2, h3⟩ := hq_mem q hp
      exact ⟨Finset.mem_union_left _ h1, Finset.mem_union_left _ h2, h3⟩
    · rw [List.mem_singleton.mp hs]
      exact ⟨Finset.mem_union_left _ hx_vis, Finset.mem_union_right _ hy_new, hxX, hyY, hxy⟩
  have hnd_x' : ((pfx ++ [(x, y)]).map Prod.fst).Nodup := by
    rw [List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨hnd_x, List.nodup_singleton x, fun a ha b hb hab ↦ ?_⟩
    rw [List.mem_singleton] at hb
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
    exact hne_x q hq (hab.trans hb)
  have hnd_y' : ((pfx ++ [(x, y)]).map Prod.snd).Nodup := by
    rw [List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨hnd_y, List.nodup_singleton y, fun a ha b hb hab ↦ ?_⟩
    rw [List.mem_singleton] at hb
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
    have hqy : q.2 = y := hab.trans hb
    exact hy_not_vis (hqy ▸ (hq_mem q hq).2.1)
  have hne_x' : ∀ q ∈ pfx ++ [(x, y)], q.1 ≠ x' := fun q hq heq ↦ by
    rcases List.mem_append.mp hq with hp | hs
    · exact hx'_not_vis (heq ▸ (hq_mem q hp).1)
    · rw [List.mem_singleton.mp hs] at heq; exact hx'_not_vis (heq ▸ hx_vis)
  refine ⟨Finset.mem_union_right _ hx'_new, (hm.1 (x', y) hx'_m).1,
    hq_all, hnd_x', hnd_y', hne_x', ?_⟩
  cases pfx with
  | nil => simp only [List.nil_append]; exact ⟨hrest, List.isChain_singleton _, (x, y), rfl, hx'_m⟩
  | cons hd tl =>
    obtain ⟨hunm_hd, hch_pfx, qLast, hlast_pfx, hxm⟩ := hrest
    have hch_new : ((hd :: tl) ++ [(x, y)]).IsChain fun q₁ q₂ ↦ (q₂.1, q₁.2) ∈ m := by
      refine List.isChain_append.mpr ⟨hch_pfx, List.isChain_singleton _, fun q hq z hz ↦ ?_⟩
      have hq_eq : (hd :: tl).getLast? = some q := Option.mem_def.mp hq
      have hqq : q = qLast := Option.some.inj (hq_eq.symm.trans hlast_pfx)
      have hz_eq : z = (x, y) := Option.some.inj (Option.mem_def.mp hz).symm
      rw [hqq, hz_eq]; exact hxm
    exact ⟨hunm_hd, hch_new, (x, y), List.getLast?_append_of_ne_nil _ (by simp), hx'_m⟩

private lemma bfsAugmentLoop_spec {α β : Type*} [DecidableEq α] [DecidableEq β]
    {R : α → β → Prop} [DecidableRel R] {orderX : List α} {orderY : List β}
    (hordX : orderX.Nodup) {X : Finset α} (hX_eq : orderX.toFinset = X)
    {Y : Finset β} (hY_eq : orderY.toFinset = Y) {m : List (α × β)}
    (hm : IsValidPairMatching R X Y m) :
    ∀ (fuel : ℕ) (visX : Finset α) (visY : Finset β) (frontier : List (α × List (α × β))),
      visX ⊆ X → visY ⊆ Y →
      (frontier.map Prod.fst).Nodup →
      (∀ e ∈ frontier, IsAltPrefixToX R X Y m visX visY e.1 e.2) →
      (∀ y ∈ visY, ∃ x ∈ visX, (x, y) ∈ m) →
      (∀ x ∈ visX, (∀ y ∈ Y, R x y → y ∈ visY) ∨ ∃ pfx, (x, pfx) ∈ frontier) →
      (frontier = [] ∨ #X - #visX < fuel) →
      match bfsAugmentLoop R orderX orderY m fuel visX visY frontier with
      | .inl aug => IsAugmentingPath R X Y m aug
      | .inr (ZX, ZY) =>
          ZX ⊆ X ∧ ZY ⊆ Y ∧ visX ⊆ ZX ∧
          (∀ x ∈ ZX, ∀ y ∈ Y, R x y → y ∈ ZY) ∧
          (∀ y ∈ ZY, ∃ x ∈ ZX, (x, y) ∈ m) := by
  intro fuel
  induction fuel with
  | zero =>
    intro visX visY frontier hX hY _ _ hmY hclosed hfuel
    rcases hfuel with rfl | hlt
    · simp only [bfsAugmentLoop]
      refine ⟨hX, hY, Finset.Subset.refl _, fun x hx y hy hxy ↦ ?_, hmY⟩
      rcases hclosed x hx with hall | ⟨_, hmem⟩
      exacts [hall y hy hxy, nomatch hmem]
    · omega
  | succ fuel ih =>
    intro visX visY frontier hX hY _ hpfx_front hmY hclosed hfuel
    cases hfr : frontier with
    | nil =>
      simp only [bfsAugmentLoop]
      refine ⟨hX, hY, Finset.Subset.refl _, fun x hx y hy hxy ↦ ?_, hmY⟩
      rcases hclosed x hx with hall | ⟨_, hmem⟩
      · exact hall y hy hxy
      · rw [hfr] at hmem; cases hmem
    | cons hd tl =>
      let front := hd :: tl
      have hfr_eq : frontier = front := hfr
      let stepY : List (β × List (α × β)) :=
        front.flatMap fun ⟨x, pfx⟩ ↦
          (orderY.filter fun y ↦ R x y && decide (y ∉ visY)).map fun y ↦ (y, pfx ++ [(x, y)])
      have hstepY_mem : ∀ q ∈ stepY, ∃ x pfx, (x, pfx) ∈ front ∧
          q.1 ∈ Y ∧ R x q.1 ∧ q.1 ∉ visY ∧ q.2 = pfx ++ [(x, q.1)] := by
        intro q hq
        obtain ⟨⟨x, pfx⟩, hx_fr, hq_map⟩ := List.mem_flatMap.mp hq
        obtain ⟨y, hy_filt, rfl⟩ := List.mem_map.mp hq_map
        obtain ⟨hy_ord, hcond⟩ := List.mem_filter.mp hy_filt
        obtain ⟨hxy_b, hny_b⟩ := Bool.and_eq_true_iff.mp hcond
        exact ⟨x, pfx, hx_fr, hY_eq ▸ List.mem_toFinset.mpr hy_ord,
          of_decide_eq_true hxy_b, of_decide_eq_true hny_b, rfl⟩
      have hstepY_complete : ∀ x pfx y, (x, pfx) ∈ front → y ∈ Y → R x y → y ∉ visY →
          (y, pfx ++ [(x, y)]) ∈ stepY := fun x pfx y hx_fr hyY hxy hy_not ↦
        List.mem_flatMap.mpr ⟨(x, pfx), hx_fr, List.mem_map_of_mem <|
          List.mem_filter.mpr ⟨List.mem_toFinset.mp (hY_eq.symm ▸ hyY),
            Bool.and_eq_true_iff.mpr ⟨decide_eq_true hxy, decide_eq_true hy_not⟩⟩⟩
      dsimp only [bfsAugmentLoop]
      cases hfind : stepY.find? fun q ↦ decide (∀ p ∈ m, p.2 ≠ q.1) with
      | some q_aug =>
        rcases q_aug with ⟨y, augPath⟩
        dsimp only
        have hfind_s := List.find?_some hfind
        have hunm : ∀ p ∈ m, p.2 ≠ y := of_decide_eq_true hfind_s
        obtain ⟨x, pfx, hx_fr, hyY, hxy, hy_not, haug_eq⟩ :=
          hstepY_mem (y, augPath) (List.mem_of_find?_eq_some hfind)
        dsimp only at hyY hxy hy_not haug_eq
        rw [haug_eq]
        exact extend_altPrefix_to_aug (hpfx_front (x, pfx) (hfr_eq.symm ▸ hx_fr))
          hyY hxy hy_not hunm
      | none =>
        dsimp only
        let newY : Finset β := (stepY.map Prod.fst).toFinset
        let visY' : Finset β := visY ∪ newY
        let nextRaw : List (α × List (α × β)) :=
          (orderY.filter (· ∈ newY)).filterMap fun y ↦
            match stepY.find? fun q ↦ decide (q.1 = y), m.find? fun p ↦ decide (p.2 = y) with
            | some (_, pfx), some (x', _) => if x' ∈ visX then none else some (x', pfx)
            | _, _ => none
        let newX : Finset α := (nextRaw.map Prod.fst).toFinset
        let nextFrontier : List (α × List (α × β)) :=
          (orderX.filter (· ∈ newX)).filterMap fun x' ↦ nextRaw.find? fun e ↦ decide (e.1 = x')
        have hall_matched : ∀ y ∈ newY, ∃ x', (x', y) ∈ m := fun y hy ↦ by
          obtain ⟨q, hq_step, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
          have hfalse := List.find?_eq_none.mp hfind q hq_step
          simp only [Bool.not_eq_true, decide_eq_false_iff_not, not_forall, not_ne_iff] at hfalse
          obtain ⟨⟨x', _⟩, hp_m, rfl⟩ := hfalse; exact ⟨x', hp_m⟩
        have hY' : visY' ⊆ Y := Finset.union_subset hY fun y hy ↦ by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
          obtain ⟨_, _, _, hy_Y, _⟩ := hstepY_mem q hq; exact hy_Y
        have hraw_prop : ∀ e ∈ nextRaw,
            e.1 ∉ visX ∧ e.1 ∈ X ∧ IsAltPrefixToX R X Y m (visX ∪ newX) visY' e.1 e.2 := by
          intro e he
          have he_mem_newX : e.1 ∈ newX := List.mem_toFinset.mpr (List.mem_map_of_mem he)
          obtain ⟨y, hy_filt, hfm⟩ := List.mem_filterMap.mp he
          have hy_newY : y ∈ newY := of_decide_eq_true (List.mem_filter.mp hy_filt).2
          cases hfs : stepY.find? fun q ↦ decide (q.1 = y) with
          | none => simp [hfs] at hfm
          | some q₀ =>
            cases hfm_m : m.find? fun p ↦ decide (p.2 = y) with
            | none => simp [hfs, hfm_m] at hfm
            | some p₀ =>
              rcases q₀ with ⟨y₀, pfx₁⟩; rcases p₀ with ⟨x', y₁⟩
              simp only [hfs, hfm_m] at hfm
              split_ifs at hfm with hx'_in
              injection hfm with he_eq; rw [← he_eq] at he_mem_newX ⊢
              have hfs_s := List.find?_some hfs
              have hfm_s := List.find?_some hfm_m
              have hy₀_eq : y₀ = y := of_decide_eq_true hfs_s
              have hy₁_eq : y₁ = y := of_decide_eq_true hfm_s
              subst y₀ y₁
              have hp_mem := List.mem_of_find?_eq_some hfm_m
              obtain ⟨x, pfx, hx_fr, hyY, hxy, hy_not, hpfx₁_eq⟩ :=
                hstepY_mem _ (List.mem_of_find?_eq_some hfs)
              dsimp only at hyY hxy hy_not hpfx₁_eq
              rw [hpfx₁_eq]
              exact ⟨hx'_in, (hm.1 _ hp_mem).1, extend_altPrefix_to_next hm
                (hpfx_front (x, pfx) (hfr_eq.symm ▸ hx_fr))
                hyY hxy hy_not hy_newY hp_mem hx'_in he_mem_newX⟩
        have hX' : visX ∪ newX ⊆ X := Finset.union_subset hX fun x' hx' ↦ by
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx')
          exact (hraw_prop e he).2.1
        have hdisj_newX : Disjoint visX newX := Finset.disjoint_right.mpr fun x' hx' hvis ↦ by
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx')
          exact (hraw_prop e he).1 hvis
        have hnd_next : (nextFrontier.map Prod.fst).Nodup := by
          have hsub_ord : List.Sublist (nextFrontier.map Prod.fst) (orderX.filter (· ∈ newX)) := by
            dsimp only [nextFrontier]; clear *-
            induction (orderX.filter (· ∈ newX)) with
            | nil => simp
            | cons a as ih =>
              rw [List.filterMap_cons]
              cases hfe : nextRaw.find? fun e ↦ decide (e.1 = a) with
              | none => exact ih.trans (List.sublist_cons_self a as)
              | some e =>
                have hfe_s := List.find?_some hfe
                have ha : e.1 = a := of_decide_eq_true hfe_s
                simp only [List.map_cons, ha]; exact ih.cons_cons a
          exact hsub_ord.nodup (hordX.filter _)
        have hpfx_next : ∀ e ∈ nextFrontier,
            IsAltPrefixToX R X Y m (visX ∪ newX) visY' e.1 e.2 := fun e he ↦ by
          obtain ⟨_, _, hfe⟩ := List.mem_filterMap.mp he
          exact (hraw_prop e (List.mem_of_find?_eq_some hfe)).2.2
        have hmY' : ∀ y ∈ visY', ∃ x' ∈ visX ∪ newX, (x', y) ∈ m := fun y hy ↦ by
          rcases Finset.mem_union.mp hy with hy_old | hy_new
          · obtain ⟨x', hx', hxm⟩ := hmY y hy_old; exact ⟨x', Finset.mem_union_left _ hx', hxm⟩
          · obtain ⟨x'₀, hx'₀_m⟩ := hall_matched y hy_new
            have hy_in_Y : y ∈ Y := hY' (Finset.mem_union_right _ hy_new)
            have hy_ord : y ∈ orderY := List.mem_toFinset.mp (hY_eq.symm ▸ hy_in_Y)
            have hfind_y : ∃ q₀, (stepY.find? fun q ↦ decide (q.1 = y)) = some q₀ := by
              by_contra hnone; push Not at hnone
              obtain ⟨q, hq_s, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy_new)
              exact absurd (decide_eq_true rfl)
                (List.find?_eq_none.mp (Option.eq_none_iff_forall_ne_some.mpr hnone) q hq_s)
            have hfind_m : ∃ p₀, (m.find? fun p ↦ decide (p.2 = y)) = some p₀ := by
              by_contra hnone; push Not at hnone
              have hfn := Option.eq_none_iff_forall_ne_some.mpr hnone
              exact absurd (decide_eq_true rfl) (List.find?_eq_none.mp hfn (x'₀, y) hx'₀_m)
            obtain ⟨⟨_, pfx_s⟩, hfs⟩ := hfind_y; obtain ⟨⟨x', y_m⟩, hfm_m⟩ := hfind_m
            have hfm_s := List.find?_some hfm_m
            have hym_eq : y_m = y := of_decide_eq_true hfm_s; subst y_m
            have hxm : (x', y) ∈ m := List.mem_of_find?_eq_some hfm_m
            by_cases hx'_vis : x' ∈ visX
            · exact ⟨x', Finset.mem_union_left _ hx'_vis, hxm⟩
            · have hx'_raw : (x', pfx_s) ∈ nextRaw :=
                List.mem_filterMap.mpr ⟨y, List.mem_filter.mpr ⟨hy_ord, decide_eq_true hy_new⟩,
                  by simp [hfs, hfm_m, hx'_vis]⟩
              exact ⟨x', Finset.mem_union_right _
                (List.mem_toFinset.mpr (List.mem_map_of_mem hx'_raw)), hxm⟩
        have hclosed' : ∀ x ∈ visX ∪ newX,
            (∀ y ∈ Y, R x y → y ∈ visY') ∨ ∃ pfx, (x, pfx) ∈ nextFrontier := fun x hx ↦ by
          rcases Finset.mem_union.mp hx with hx_old | hx_new
          · refine .inl fun y hyY hxy ↦ ?_
            rcases hclosed x hx_old with hall | ⟨pfx, hpfx_in⟩
            · exact Finset.mem_union_left _ (hall y hyY hxy)
            · by_cases hy_old : y ∈ visY
              · exact Finset.mem_union_left _ hy_old
              · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem
                  (hstepY_complete x pfx y (hfr_eq ▸ hpfx_in) hyY hxy hy_old)))
          · right
            have hx_in_X : x ∈ X := hX' (Finset.mem_union_right _ hx_new)
            have hx_ord : x ∈ orderX := List.mem_toFinset.mp (hX_eq.symm ▸ hx_in_X)
            have hfind_x : ∃ e₀, (nextRaw.find? fun e ↦ decide (e.1 = x)) = some e₀ := by
              by_contra hnone; push Not at hnone
              obtain ⟨e, he_r, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx_new)
              exact absurd (decide_eq_true rfl)
                (List.find?_eq_none.mp (Option.eq_none_iff_forall_ne_some.mpr hnone) e he_r)
            obtain ⟨⟨x₀, pfx₀⟩, hfx⟩ := hfind_x
            have hfx_s := List.find?_some hfx
            have hx₀_eq : x₀ = x := of_decide_eq_true hfx_s; subst x₀
            exact ⟨pfx₀, List.mem_filterMap.mpr
              ⟨x, List.mem_filter.mpr ⟨hx_ord, decide_eq_true hx_new⟩, hfx⟩⟩
        have hfuel' : nextFrontier = [] ∨ #X - #(visX ∪ newX) < fuel := by
          by_cases hnf_nil : nextFrontier = []
          · exact .inl hnf_nil
          · right
            have hne_newX : newX.Nonempty := by
              cases hnf_eq : nextFrontier with
              | nil => exact absurd hnf_eq hnf_nil
              | cons e₀ _ =>
                obtain ⟨x', hx'_filt, _⟩ :=
                  List.mem_filterMap.mp (hnf_eq ▸ List.mem_cons_self ..)
                exact ⟨x', of_decide_eq_true (List.mem_filter.mp hx'_filt).2⟩
            have hpos := Finset.card_pos.mpr hne_newX
            have hcard_u := Finset.card_union_of_disjoint hdisj_newX
            have hle_X := Finset.card_le_card hX'
            have hfuel_lt : #X - #visX < fuel + 1 := hfuel.resolve_left (by simp [hfr])
            omega
        have hrec := ih (visX ∪ newX) visY' nextFrontier hX' hY' hnd_next hpfx_next hmY'
          hclosed' hfuel'
        change match bfsAugmentLoop R orderX orderY m fuel (visX ∪ newX) visY' nextFrontier with
          | .inl aug => IsAugmentingPath R X Y m aug
          | .inr (ZX, ZY) =>
              ZX ⊆ X ∧ ZY ⊆ Y ∧ visX ⊆ ZX ∧
              (∀ x ∈ ZX, ∀ y ∈ Y, R x y → y ∈ ZY) ∧
              (∀ y ∈ ZY, ∃ x ∈ ZX, (x, y) ∈ m)
        cases hres : bfsAugmentLoop R orderX orderY m fuel (visX ∪ newX) visY' nextFrontier with
        | inl aug => rw [hres] at hrec; exact hrec
        | inr Z =>
          rcases Z with ⟨ZX, ZY⟩; rw [hres] at hrec
          exact ⟨hrec.1, hrec.2.1, Finset.subset_union_left.trans hrec.2.2.1,
            hrec.2.2.2.1, hrec.2.2.2.2⟩

private lemma konigAugmentPhases_spec {α β : Type*} [DecidableEq α] [DecidableEq β]
    {R : α → β → Prop} [DecidableRel R] {orderX : List α} {orderY : List β}
    (hordX : orderX.Nodup) {X : Finset α} (hX_eq : orderX.toFinset = X)
    {Y : Finset β} (hY_eq : orderY.toFinset = Y) :
    ∀ (phases : ℕ) (m : List (α × β)), IsValidPairMatching R X Y m → #X - m.length < phases →
      let res := konigAugmentPhases R orderX orderY phases m
      IsValidPairMatching R X Y res.1 ∧ #res.2 = res.1.length ∧
      (∀ x ∈ X, ∀ y ∈ Y, R x y → Sum.inl x ∈ res.2 ∨ Sum.inr y ∈ res.2) := by
  intro phases; induction phases with
  | zero => intro _ _ hlt; omega
  | succ phases ih =>
    intro m hm hlt
    have hm_le : m.length ≤ #X := by
      have hsub : (m.map Prod.fst).toFinset ⊆ X := fun x hx ↦ by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx); exact (hm.1 p hp).1
      simpa [List.toFinset_card_of_nodup hm.2.1] using Finset.card_le_card hsub
    let unmL : List α := orderX.filter fun x ↦ decide (∀ p ∈ m, p.1 ≠ x)
    let unmX : Finset α := unmL.toFinset
    let initFrontier : List (α × List (α × β)) := unmL.map fun x ↦ (x, [])
    have hunm_sub : unmX ⊆ X := fun x hx ↦
      hX_eq ▸ List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hx)).1
    have hnd_init : (initFrontier.map Prod.fst).Nodup := by
      have : initFrontier.map Prod.fst = unmL := by simp [initFrontier, Function.comp_def]
      rw [this]; exact hordX.filter _
    have hpfx_init : ∀ e ∈ initFrontier, IsAltPrefixToX R X Y m unmX ∅ e.1 e.2 := by
      intro e he; obtain ⟨x, hx_unmL, rfl⟩ := List.mem_map.mp he
      obtain ⟨hx_ord, hunm_b⟩ := List.mem_filter.mp hx_unmL
      exact ⟨List.mem_toFinset.mpr hx_unmL, hX_eq ▸ List.mem_toFinset.mpr hx_ord,
        by simp, by simp, by simp, by simp, of_decide_eq_true hunm_b⟩
    have hclosed_init : ∀ x ∈ unmX,
        (∀ y ∈ Y, R x y → y ∈ (∅ : Finset β)) ∨ ∃ pfx, (x, pfx) ∈ initFrontier :=
      fun x hx ↦ .inr ⟨[], List.mem_map_of_mem (List.mem_toFinset.mp hx)⟩
    have hbfs := bfsAugmentLoop_spec hordX hX_eq hY_eq hm (#orderX.toFinset + 1) unmX ∅
      initFrontier hunm_sub (Finset.empty_subset _) hnd_init hpfx_init (by simp) hclosed_init
      (.inr (by rw [hX_eq]; omega))
    dsimp only [konigAugmentPhases]
    cases hres : bfsAugmentLoop R orderX orderY m (#orderX.toFinset + 1) unmX ∅ initFrontier with
    | inl augPath =>
      rw [hres] at hbfs; dsimp only
      obtain ⟨hm', hlen'⟩ := augmentMatching_spec hm hbfs
      have hm'_le : (augmentMatching m augPath).length ≤ #X := by
        have hsub : ((augmentMatching m augPath).map Prod.fst).toFinset ⊆ X := fun x hx ↦ by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx); exact (hm'.1 p hp).1
        simpa [List.toFinset_card_of_nodup hm'.2.1] using Finset.card_le_card hsub
      exact ih (augmentMatching m augPath) hm' (by omega)
    | inr Z =>
      rcases Z with ⟨ZX, ZY⟩; rw [hres] at hbfs; dsimp only
      obtain ⟨hZX_sub, _, hunm_ZX, hR_closed, hm_ZY⟩ := hbfs; rw [hX_eq]
      let M : Finset (α ⊕ β) := (X \ ZX).image Sum.inl ∪ ZY.image Sum.inr
      have hcov : ∀ x ∈ X, ∀ y ∈ Y, R x y → Sum.inl x ∈ M ∨ Sum.inr y ∈ M := fun x hx y hy hxy ↦ by
        by_cases hxZ : x ∈ ZX
        · exact .inr (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (hR_closed x hxZ y hy hxy)))
        · exact .inl (Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hx, hxZ⟩)))
      have hsdiff_matched : X \ ZX ⊆ (m.map Prod.fst).toFinset := fun x hx ↦ by
        obtain ⟨hxX, hx_not_ZX⟩ := Finset.mem_sdiff.mp hx
        have hx_ord : x ∈ orderX := List.mem_toFinset.mp (hX_eq.symm ▸ hxX)
        have hnot_unm : ¬ (∀ p ∈ m, p.1 ≠ x) := fun hunm ↦ hx_not_ZX
          (hunm_ZX (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hx_ord, decide_eq_true hunm⟩)))
        push Not at hnot_unm; obtain ⟨p, hp, rfl⟩ := hnot_unm
        exact List.mem_toFinset.mpr (List.mem_map_of_mem hp)
      have hZY_eq_mZX : ZY = ((m.filter fun p ↦ decide (p.1 ∈ ZX)).map Prod.snd).toFinset := by
        ext y; simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
        exact ⟨fun hy ↦ let ⟨x, hxZ, hxm⟩ := hm_ZY y hy; ⟨(x, y), ⟨hxm, hxZ⟩, rfl⟩,
          fun ⟨⟨x, y'⟩, ⟨hxm, hxZ⟩, heq⟩ ↦
            heq ▸ hR_closed x hxZ y' (hm.1 _ hxm).2.1 (hm.1 _ hxm).2.2⟩
      have hsdiff_eq_m :
          X \ ZX = ((m.filter fun p ↦ !decide (p.1 ∈ ZX)).map Prod.fst).toFinset := by
        ext x; simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_map, List.mem_filter,
          Bool.not_eq_true', decide_eq_false_iff_not]
        refine ⟨fun ⟨hxX, hx_notZ⟩ ↦ ?_,
          fun ⟨p, ⟨hp, hx_notZ⟩, heq⟩ ↦ heq ▸ ⟨(hm.1 p hp).1, hx_notZ⟩⟩
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hsdiff_matched
          (Finset.mem_sdiff.mpr ⟨hxX, hx_notZ⟩)))
        exact ⟨p, ⟨hp, hx_notZ⟩, rfl⟩
      have hcard_ZY : #ZY = (m.filter fun p ↦ decide (p.1 ∈ ZX)).length := by
        rw [hZY_eq_mZX, List.toFinset_card_of_nodup (hm.2.2.sublist (List.filter_sublist.map _)),
          List.length_map]
      have hcard_sdiff : #(X \ ZX) = (m.filter fun p ↦ !decide (p.1 ∈ ZX)).length := by
        rw [hsdiff_eq_m, List.toFinset_card_of_nodup (hm.2.1.sublist (List.filter_sublist.map _)),
          List.length_map]
      have hdisj_M : Disjoint ((X \ ZX).image Sum.inl) (ZY.image Sum.inr) :=
        Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; cases h
      have hcard_M : #M = m.length := by
        rw [Finset.card_union_of_disjoint hdisj_M,
          Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ Sum.inr_injective, hcard_sdiff, hcard_ZY, add_comm]
        exact (List.length_eq_length_filter_add (l := m) fun p : α × β ↦ decide (p.1 ∈ ZX)).symm
      exact ⟨hm, hcard_M, hcov⟩

private lemma nodup_pairs_of_nodup {V : Type*} {U : List V} (hU : U.Nodup) :
    (U.flatMap fun u ↦ U.map fun v ↦ (u, v)).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun u _ ↦ hU.map fun _ _ h ↦ (Prod.mk.inj h).2, ?_⟩
  refine hU.pairwise_of_forall_ne fun u₁ _ u₂ _ hne p hp₁ hp₂ ↦ hne ?_
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp₁; obtain ⟨_, _, heq⟩ := List.mem_map.mp hp₂
  exact (Prod.mk.inj heq).1.symm

/-- Soundness of `computeKonigMatchingCover`: returns `(m, M)` where `M` is a minimum vertex cover
of `auxBipartiteH T S 𝒞` of size `m.length` and `m` embeds `m.length` vertex-disjoint edges into
`auxBipartiteH T S 𝒞`. -/
theorem computeKonigMatchingCover_spec {V : Type*} [Fintype V] [LinearOrder V]
    {T : Digraph V} [DecidableRel T.Adj] {S : Set V} {𝒞 : Set (Set V)}
    {usedArcs : Finset (V × V)} (hused : (usedArcs : Set (V × V)) = packingArcs T 𝒞)
    {S₁ : Finset V} (hS₁ : (S₁ : Set V) = S \ packingVerts 𝒞) :
    let (m, M) := computeKonigMatchingCover T usedArcs S₁
    (auxBipartiteH T S 𝒞).IsVertexCover (M : Set ((V × V) ⊕ V)) ∧ #M = m.length ∧
    SimpleGraph.cliqueUnion (fun _ : Fin m.length ↦ 2) ⊑ auxBipartiteH T S 𝒞 ∧
    (∀ M' : Finset ((V × V) ⊕ V),
      (auxBipartiteH T S 𝒞).IsVertexCover (M' : Set ((V × V) ⊕ V)) → #M ≤ #M') := by
  let U := (Finset.univ : Finset V).sort (· ≤ ·)
  let orderX := (U.flatMap fun u ↦ U.map fun v ↦ (u, v)).filter (· ∈ usedArcs)
  let orderY := S₁.sort (· ≤ ·)
  have hordX : orderX.Nodup := (nodup_pairs_of_nodup (Finset.sort_nodup _ _)).filter _
  have hX_eq : orderX.toFinset = usedArcs := by
    ext ⟨u, v⟩; simp only [orderX, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
      List.mem_flatMap, List.mem_map, Prod.mk.injEq]
    refine ⟨fun ⟨_, h⟩ ↦ h, fun huv ↦ ⟨⟨u, (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_univ u),
      v, (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_univ v), rfl, rfl⟩, huv⟩⟩
  have hY_eq : orderY.toFinset = S₁ := Finset.sort_toFinset _ _
  let R : (V × V) → V → Prop := fun e y ↦ T.Adj y e.1 ∧ T.Adj e.2 y
  have hm0 : IsValidPairMatching R usedArcs S₁ [] := ⟨by simp, by simp, by simp⟩
  have hspec := konigAugmentPhases_spec (R := R) hordX hX_eq hY_eq (#usedArcs + 1) [] hm0 (by omega)
  dsimp only [computeKonigMatchingCover]
  generalize hres : konigAugmentPhases R orderX orderY (#usedArcs + 1) [] = res at hspec ⊢
  rcases res with ⟨m, M⟩; obtain ⟨hm, hcard_M, hcovR⟩ := hspec
  have hcovH : (auxBipartiteH T S 𝒞).IsVertexCover (M : Set ((V × V) ⊕ V)) := by
    rintro (e | y) (e' | y') hadj
    · exact False.elim hadj
    · exact hcovR e (Finset.mem_coe.mp (hused.symm ▸ hadj.1))
        y' (Finset.mem_coe.mp (hS₁.symm ▸ hadj.2.1)) ⟨hadj.2.2.1, hadj.2.2.2⟩
    · exact (hcovR e' (Finset.mem_coe.mp (hused.symm ▸ hadj.1))
        y (Finset.mem_coe.mp (hS₁.symm ▸ hadj.2.1)) ⟨hadj.2.2.1, hadj.2.2.2⟩).symm
    · exact False.elim hadj
  have hcu : SimpleGraph.cliqueUnion (fun _ : Fin m.length ↦ 2) ⊑ auxBipartiteH T S 𝒞 := by
    rw [SimpleGraph.cliqueUnion_two_isContained_iff]
    refine ⟨fun i ↦ .inl (m[i.val]'i.isLt).1, fun i ↦ .inr (m[i.val]'i.isLt).2,
      fun i j hij ↦ ?_, fun i j hij ↦ ?_, (fun _ _ h ↦ by cases h), fun i ↦ ?_⟩
    · have hget : (m.map Prod.fst)[i.val]'(by simp) = (m.map Prod.fst)[j.val]'(by simp) := by
        simpa using Sum.inl.inj hij
      exact Fin.ext (nodup_getElem_eq hm.2.1 (by simp) (by simp) hget)
    · have hget : (m.map Prod.snd)[i.val]'(by simp) = (m.map Prod.snd)[j.val]'(by simp) := by
        simpa using Sum.inr.inj hij
      exact Fin.ext (nodup_getElem_eq hm.2.2 (by simp) (by simp) hget)
    · obtain ⟨he_u, hy_s, h1, h2⟩ := hm.1 (m[i.val]'i.isLt) (List.getElem_mem i.isLt)
      exact ⟨hused ▸ Finset.mem_coe.mpr he_u, hS₁ ▸ Finset.mem_coe.mpr hy_s, h1, h2⟩
  have hmin : ∀ M' : Finset ((V × V) ⊕ V),
      (auxBipartiteH T S 𝒞).IsVertexCover (M' : Set ((V × V) ⊕ V)) → #M ≤ #M' := fun M' hM' ↦ by
    let hit : Finset ((V × V) ⊕ V) :=
      (m.map fun p ↦ if Sum.inl p.1 ∈ M' then Sum.inl p.1 else Sum.inr p.2).toFinset
    have hhit_sub : hit ⊆ M' := fun z hz ↦ by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz); split_ifs with h1
      · exact h1
      · obtain ⟨he_u, hy_s, h1', h2'⟩ := hm.1 p hp
        exact (hM' (show (auxBipartiteH T S 𝒞).Adj (.inl p.1) (.inr p.2) from
          ⟨hused ▸ Finset.mem_coe.mpr he_u, hS₁ ▸ Finset.mem_coe.mpr hy_s, h1', h2'⟩)).resolve_left
          h1
    have hnd_hit : (m.map fun p ↦ if Sum.inl p.1 ∈ M' then Sum.inl p.1 else Sum.inr p.2).Nodup := by
      rw [List.nodup_iff_injective_getElem]; intro ⟨i, hi⟩ ⟨j, hj⟩ heq
      rw [List.length_map] at hi hj; simp only [List.getElem_map] at heq
      by_cases hiM : Sum.inl (m[i]'hi).1 ∈ M' <;> by_cases hjM : Sum.inl (m[j]'hj).1 ∈ M' <;>
        simp only [hiM, hjM, ↓reduceIte] at heq
      · have hget : (m.map Prod.fst)[i]'(by simp [hi]) = (m.map Prod.fst)[j]'(by simp [hj]) := by
          simpa using Sum.inl.inj heq
        exact Fin.ext (nodup_getElem_eq hm.2.1 (by simp [hi]) (by simp [hj]) hget)
      · cases heq
      · cases heq
      · have hget : (m.map Prod.snd)[i]'(by simp [hi]) = (m.map Prod.snd)[j]'(by simp [hj]) := by
          simpa using Sum.inr.inj heq
        exact Fin.ext (nodup_getElem_eq hm.2.2 (by simp [hi]) (by simp [hj]) hget)
    have hcard_hit : #hit = m.length := by rw [List.toFinset_card_of_nodup hnd_hit, List.length_map]
    exact le_of_eq_of_le (hcard_M.trans hcard_hit.symm) (Finset.card_le_card hhit_sub)
  exact ⟨hcovH, hcard_M, hcu, hmin⟩

end KonigAlternatingPath

/-! ### 4. Constructive Polynomial-Step Section-4 Terminal Reducer -/

section TerminalReducer
variable {V : Type*}

/-- Result of the constructive Section-4 terminal reduction procedure (`main.tex:608-921`):
either resolves `Subset-FAST-Rev` directly (`.decideYes` / `.decideNo`) or produces an equivalent
tournament `Digraph.ofArcSet (A : Set (V × V))` on `V` with terminal set `S' ⊆ S`, budget
`0 ≤ k' ≤ k`, `NoManySTrianglesOnArcs`, and `(S'.card : ℤ) ≤ 4 * k'`. -/
inductive TerminalReductionResult (V : Type*) where
  | decideYes : TerminalReductionResult V
  | decideNo : TerminalReductionResult V
  | reduced (A : Finset (V × V)) (S' : Finset V) (k' : ℤ) : TerminalReductionResult V

/-- Decidability of adjacency in `Digraph.ofArcSet (A : Set (V × V))` for a finite arc set `A`. -/
local instance instDecidableRelOfArcSetFinset [DecidableEq V] (A : Finset (V × V)) :
    DecidableRel (Digraph.ofArcSet (A : Set (V × V))).Adj :=
  fun u v ↦ show Decidable ((u, v) ∈ (A : Set (V × V))) from Finset.decidableMem (u, v) A

/-- Finite arc set extracted from a decidable digraph `T` on `[Fintype V]`. -/
def arcFinset [Fintype V] (T : Digraph V) [DecidableRel T.Adj] : Finset (V × V) :=
  Finset.univ.filter fun e ↦ T.Adj e.1 e.2

/-- Reverses an arc subset `B : Finset (V × V)` inside a finite arc set `A : Finset (V × V)`. -/
def reverseArcFinset [DecidableEq V] (A B : Finset (V × V)) : Finset (V × V) :=
  (A \ B) ∪ B.image Prod.swap

private lemma ofArcSet_arcFinset [Fintype V] (T : Digraph V) [DecidableRel T.Adj] :
    Digraph.ofArcSet ((arcFinset T : Finset (V × V)) : Set (V × V)) = T := by
  ext u v; simp [arcFinset]

private lemma ofArcSet_reverseArcFinset [DecidableEq V] {A B : Finset (V × V)}
    (hA : (Digraph.ofArcSet (A : Set (V × V))).IsOriented) (hsub : B ⊆ A) :
    Digraph.ofArcSet ((reverseArcFinset A B : Finset (V × V)) : Set (V × V)) =
      reverseArcs (Digraph.ofArcSet (A : Set (V × V))) (B : Set (V × V)) := by
  ext u v
  simp only [Digraph.ofArcSet_adj, reverseArcFinset, Finset.mem_coe, Finset.mem_union,
    Finset.mem_sdiff, Finset.mem_image, Prod.swap, Prod.mk.injEq, reverseArcs_adj]
  exact ⟨fun h ↦ h.elim (fun ⟨huA, hnB⟩ ↦ ⟨.inl huA, hnB⟩)
      (fun ⟨⟨_, _⟩, habB, ha, hb⟩ ↦ ha ▸ hb ▸
        ⟨.inr habB, fun huvB ↦ hA.not_adj_symm (hsub habB) (hsub huvB)⟩),
    fun ⟨h, hnB⟩ ↦ h.elim (fun huA ↦ .inl ⟨huA, hnB⟩) (fun hvuB ↦ .inr ⟨(v, u), hvuB, rfl, rfl⟩)⟩

/-- Checks whether `s` lies in no cyclic triangle of `T`. -/
def isTriangleFreeVertex [Fintype V] [DecidableEq V] (T : Digraph V) [DecidableRel T.Adj]
    (s : V) : Bool :=
  decide (¬ ∃ u v : V, s ≠ u ∧ u ≠ v ∧ s ≠ v ∧ T.Adj s u ∧ T.Adj u v ∧ T.Adj v s)

/-- Checks whether arc `e` lies in at least `k + 1` distinct `$S$-triangles` of `T`. -/
def hasManySTriangles [Fintype V] [DecidableEq V] (T : Digraph V) [DecidableRel T.Adj]
    (S : Finset V) (k : ℤ) (e : V × V) : Bool :=
  decide (k + 1 ≤ (#(Finset.univ.filter fun w : V ↦
    w ≠ e.1 ∧ w ≠ e.2 ∧ T.Adj e.2 w ∧ T.Adj w e.1 ∧ (e.1 ∈ S ∨ e.2 ∈ S ∨ w ∈ S)) : ℤ))

/-- Given any linear order `σ` on `V` and subset `W_fin : Finset V`, computes the external backward
arc finset of the singleton-run partition of `(Digraph.ofArcSet A, σ)` at `W_fin`. -/
def computeSafeExternalBackwardByOrder [Fintype V] [DecidableEq V] (A : Finset (V × V))
    (σ : LinearOrder V) (W_fin : Finset V) : Finset (V × V) :=
  let _ : LinearOrder V := σ
  let cs := splitAtSingletons (fun v ↦ decide (v ∈ W_fin)) (Finset.univ.sort σ.le)
  A.filter fun (e : V × V) ↦ decide ((cs.findIdx fun c ↦ decide (e.2 ∈ c)) <
    (cs.findIdx fun c ↦ decide (e.1 ∈ c)))

/-- Computes the external backward arc finset `BE` of the singleton-run `$S$-safe` partition
associated with `(T, S₁, M)` on `A`. -/
def computeSafeExternalBackward [Fintype V] [LinearOrder V] (A : Finset (V × V))
    (S₁ : Finset V) (M : Finset ((V × V) ⊕ V)) : Finset (V × V) :=
  computeSafeExternalBackwardByOrder A
    (conflictPackingOrder (Digraph.ofArcSet (A : Set (V × V))) S₁)
    (S₁.filter fun y ↦ Sum.inr y ∉ M)

/-- Fuel-bounded iterative Section-4 terminal reduction loop (`main.tex:608-921`), tracking the
number of reduction rounds performed. -/
def reduceTerminalsLoop [Fintype V] [LinearOrder V] :
    ℕ → Finset (V × V) → Finset V → ℤ → ℕ → TerminalReductionResult V × ℕ
  | 0, _, _, _, steps => (.decideNo, steps)
  | fuel + 1, A, S, k, steps =>
    let T := Digraph.ofArcSet (A : Set (V × V))
    if k < 0 then (.decideNo, steps)
    else if k = 0 then
      if ∃ u v w : V, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ T.Adj u v ∧ T.Adj v w ∧ T.Adj w u ∧
          (u ∈ S ∨ v ∈ S ∨ w ∈ S) then (.decideNo, steps) else (.decideYes, steps)
    else
      match (S.sort (· ≤ ·)).find? (isTriangleFreeVertex T) with
      | some s => reduceTerminalsLoop fuel A (S.erase s) k (steps + 1)
      | none =>
        let U := (Finset.univ : Finset V).sort (· ≤ ·)
        let arcList := (U.flatMap fun u ↦ U.map fun v ↦ (u, v)).filter (· ∈ A)
        match arcList.find? (hasManySTriangles T S k) with
        | some e => reduceTerminalsLoop fuel (reverseArcFinset A {e}) S (k - 1) (steps + 1)
        | none =>
          if (k + 1) ^ 2 ≤ (#S : ℤ) then (.decideNo, steps)
          else if (#S : ℤ) ≤ 4 * k then (.reduced A S k, steps)
          else
            let (𝒞_fin, usedArcs) := computeConflictSPacking T S
            if k < (#𝒞_fin : ℤ) then (.decideNo, steps)
            else
              let S₁ := S \ 𝒞_fin.biUnion id
              let (_, M) := computeKonigMatchingCover T usedArcs S₁
              if k < (#M : ℤ) then (.decideNo, steps)
              else
                let BE := computeSafeExternalBackward A S₁ M
                if k < (#BE : ℤ) then (.decideNo, steps)
                else reduceTerminalsLoop fuel (reverseArcFinset A BE) S (k - (#BE : ℤ)) (steps + 1)

/-- Constructive polynomial-step Section-4 terminal reduction procedure (`main.tex:608-921`)
returning both the reduction outcome and the exact count of reduction rounds performed. -/
def reduceTerminalsWithSteps [Fintype V] [LinearOrder V] (T : Digraph V) [DecidableRel T.Adj]
    (S : Finset V) (k : ℤ) : TerminalReductionResult V × ℕ :=
  reduceTerminalsLoop (k.toNat * (Fintype.card V + 1) + #S + 1) (arcFinset T) S k 0

/-- Constructive polynomial-step Section-4 terminal reduction procedure (`main.tex:608-921`). -/
def reduceTerminals [Fintype V] [LinearOrder V] (T : Digraph V) [DecidableRel T.Adj]
    (S : Finset V) (k : ℤ) : TerminalReductionResult V :=
  (reduceTerminalsWithSteps T S k).1

private lemma chunkIdx_eq_partIdx {V : Type*} [DecidableEq V] (σ : LinearOrder V)
    (W_fin : Finset V) (verts : List V) (hcov : ∀ v : V, v ∈ verts)
    (hsorted : verts.Pairwise σ.lt) (v : V) :
    let _ : DecidablePred (· ∈ (W_fin : Set V)) := fun x ↦ Finset.decidableMem x W_fin
    (splitAtSingletons (fun x ↦ decide (x ∈ W_fin)) verts).findIdx (fun c ↦ decide (v ∈ c)) =
      ((singletonRunPartitionOfList σ (W_fin : Set V) verts hcov hsorted).partIdx v).val := by
  let _ : DecidablePred (· ∈ (W_fin : Set V)) := fun x ↦ Finset.decidableMem x W_fin
  let P := singletonRunPartitionOfList σ (W_fin : Set V) verts hcov hsorted
  let cs := splitAtSingletons (fun x ↦ decide (x ∈ W_fin)) verts
  have hparts : P.parts = cs.map fun c : List V ↦ {x : V | x ∈ c} := rfl
  have hlen : P.parts.length = cs.length := by rw [hparts, List.length_map]
  have hi_lt : (P.partIdx v).val < cs.length := hlen ▸ (P.partIdx v).isLt
  have hpart_eq : ∀ {j} (hj : j < cs.length),
      P.parts[j]'(hlen.symm ▸ hj) = {x : V | x ∈ cs[j]'hj} := fun {_} hj ↦ by
    simp only [hparts, List.getElem_map]
  rw [List.findIdx_eq hi_lt]
  refine ⟨decide_eq_true (by have := P.mem_parts_partIdx v; rwa [hpart_eq hi_lt] at this),
    fun j hj ↦ decide_eq_false fun hvj ↦ ?_⟩
  have hj_cs : j < cs.length := Nat.lt_trans hj hi_lt
  exact Set.disjoint_left.mp (P.disjoint_of_ne (hlen.symm ▸ hj_cs) (P.partIdx v).isLt
    (Nat.ne_of_lt hj)) (by rw [hpart_eq hj_cs]; exact hvj) (P.mem_parts_partIdx v)

private lemma computeSafeExternalBackwardByOrder_spec [Fintype V] [DecidableEq V]
    {A : Finset (V × V)} {S : Finset V} {k : ℤ}
    (hT : (Digraph.ofArcSet (A : Set (V × V))).IsTournament) (hk1 : 1 ≤ k)
    (htri_all : EveryTerminalInTriangle (Digraph.ofArcSet (A : Set (V × V))) (S : Set V))
    (hgt4k : 4 * k < (#S : ℤ)) {𝒞_fin : Finset (Finset V)} {S₁ : Finset V}
    (h𝒞 : IsConflictSPacking (Digraph.ofArcSet (A : Set (V × V))) (S : Set V)
      (conflictSPackingSet 𝒞_fin))
    (hcard_𝒞 : #𝒞_fin = (conflictSPackingSet 𝒞_fin).ncard)
    (hPV_eq : ((𝒞_fin.biUnion id : Finset V) : Set V) = packingVerts (conflictSPackingSet 𝒞_fin))
    (hpack_le : (#𝒞_fin : ℤ) ≤ k) (hS₁_def : S₁ = S \ 𝒞_fin.biUnion id)
    {M : Finset ((V × V) ⊕ V)}
    (hcov : (auxBipartiteH (Digraph.ofArcSet (A : Set (V × V))) (S : Set V)
      (conflictSPackingSet 𝒞_fin)).IsVertexCover (M : Set ((V × V) ⊕ V)))
    (hmin : ∀ M' : Finset ((V × V) ⊕ V),
      (auxBipartiteH (Digraph.ofArcSet (A : Set (V × V))) (S : Set V)
        (conflictSPackingSet 𝒞_fin)).IsVertexCover (M' : Set ((V × V) ⊕ V)) → #M ≤ #M')
    (hM_le : (#M : ℤ) ≤ k) (σ : LinearOrder V)
    (hσ : ∀ e : V × V,
      IsSBackwardArc (Digraph.ofArcSet (A : Set (V × V))) σ
        ((S : Set V) \ packingVerts (conflictSPackingSet 𝒞_fin)) e →
      e ∈ packingArcs (Digraph.ofArcSet (A : Set (V × V))) (conflictSPackingSet 𝒞_fin)) :
    let BE := computeSafeExternalBackwardByOrder A σ (S₁.filter fun y ↦ Sum.inr y ∉ M)
    BE ⊆ A ∧ 1 ≤ #BE ∧
    (IsSubsetFASTRevYes (Digraph.ofArcSet (A : Set (V × V))) (S : Set V) k ↔
      IsSubsetFASTRevYes (Digraph.ofArcSet ((reverseArcFinset A BE : Finset (V × V)) :
        Set (V × V))) (S : Set V) (k - (#BE : ℤ))) := by
  let _ : LinearOrder V := σ
  let T := Digraph.ofArcSet (A : Set (V × V))
  let 𝒞 := conflictSPackingSet 𝒞_fin
  have hS₁_coe : (S₁ : Set V) = (S : Set V) \ packingVerts 𝒞 := by
    rw [hS₁_def, Finset.coe_sdiff, hPV_eq]
  let W_fin : Finset V := S₁.filter fun y ↦ Sum.inr y ∉ M
  let _ : DecidablePred (· ∈ (W_fin : Set V)) := fun x ↦ Finset.decidableMem x W_fin
  let verts := Finset.univ.sort σ.le
  have hverts : ∀ v : V, v ∈ verts := fun v ↦ (Finset.mem_sort σ.le).mpr (Finset.mem_univ v)
  have hsorted : verts.Pairwise σ.lt := pairwise_lt_of_pairwise_le_of_nodup σ
    (Finset.pairwise_sort Finset.univ σ.le) (Finset.sort_nodup Finset.univ σ.le)
  let P := singletonRunPartitionOfList σ (W_fin : Set V) verts hverts hsorted
  have hW_coe : (W_fin : Set V) = {y ∈ (S : Set V) \ packingVerts 𝒞 | Sum.inr y ∉ M} := by
    ext y; simp only [W_fin, Finset.mem_coe, Finset.mem_filter, ← hS₁_coe]; rfl
  have hsafe_S : IsSafePartition T σ P (S : Set V) :=
    (isSafePartition_singletonRunPartitionOfList hT h𝒞 hσ hcov hmin hW_coe verts hverts hsorted).2.2
  have hidx_eq := chunkIdx_eq_partIdx σ W_fin verts hverts hsorted
  let BE : Finset (V × V) := computeSafeExternalBackwardByOrder A σ W_fin
  have hBE_sub : BE ⊆ A := Finset.filter_subset _ _
  have hBE_coe : (BE : Set (V × V)) = externalBackwardArcs T P := by
    ext ⟨u, v⟩
    simp only [BE, computeSafeExternalBackwardByOrder, Finset.mem_coe, Finset.mem_filter,
      decide_eq_true_eq, mem_externalBackwardArcs_iff_partIdx_lt, Fin.lt_def]
    exact and_congr_right fun _ ↦ by rw [hidx_eq v, hidx_eq u]
  have hBE_pos : 1 ≤ #BE := by
    have hPV_le : #(𝒞_fin.biUnion id) ≤ 3 * k.toNat := by
      have h3 := ncard_packingVerts_le_three_mul h𝒞.prop
      rw [← hPV_eq, Set.ncard_coe_finset, ← hcard_𝒞] at h3; omega
    have hS_split : #S ≤ #(𝒞_fin.biUnion id) + #S₁ :=
      (Finset.card_le_card fun x hx ↦ by
        by_cases hxP : x ∈ 𝒞_fin.biUnion id
        · exact Finset.mem_union_left _ hxP
        · exact Finset.mem_union_right _ (hS₁_def ▸ Finset.mem_sdiff.mpr ⟨hx, hxP⟩)).trans
        (Finset.card_union_le _ _)
    let MY : Finset V := S₁.filter fun y ↦ Sum.inr y ∈ M
    have hMY_le : #MY ≤ #M := by
      rw [← Finset.card_image_of_injective MY (Sum.inr_injective (α := V × V))]
      exact Finset.card_le_card fun z hz ↦ by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz; exact (Finset.mem_filter.mp hy).2
    have hS1_W : #S₁ ≤ #MY + #W_fin :=
      (Finset.card_le_card fun y hy ↦ by
        by_cases hm : Sum.inr y ∈ M
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy, hm⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, hm⟩)).trans
        (Finset.card_union_le _ _)
    obtain ⟨s, hsW⟩ := Finset.card_pos.mp (by omega : 0 < #W_fin)
    have hsS1 : s ∈ (S : Set V) \ packingVerts 𝒞 := hS₁_coe ▸ (Finset.mem_filter.mp hsW).1
    obtain ⟨⟨p, q⟩, hpq_pack, hadjH⟩ := obs_isolated hT.isOriented htri_all h𝒞 hsS1
    obtain ⟨hpV, hqV⟩ := mem_packingVerts_of_mem_packingArcs hpq_pack
    obtain ⟨_, _, hpq_adj, _, _⟩ := mem_packingArcs_iff.mp hpq_pack
    have hqs_lt := lt_of_adj_of_sBackward_subset_packingArcs hT.isOriented hσ
      hadjH.2.2.2 (.inr hsS1)
    have hsp_lt := lt_of_adj_of_sBackward_subset_packingArcs hT.isOriented hσ
      hadjH.2.2.1 (.inl hsS1)
    obtain ⟨is, his, hpart_is⟩ := List.getElem_of_mem
      (singleton_mem_parts_singletonRunPartitionOfList σ (W_fin : Set V) verts hverts hsorted hsW)
    have his_eq : P.partIdx s = ⟨is, his⟩ := P.partIdx_eq_iff.mpr (hpart_is ▸ rfl)
    have hidx_qs : P.partIdx q < P.partIdx s :=
      lt_of_le_of_ne (P.partIdx_le_of_le (le_of_lt hqs_lt)) fun heq ↦ hsS1.2 <|
        (Set.mem_singleton_iff.mp
          (hpart_is ▸ ((heq.trans his_eq) ▸ P.mem_parts_partIdx q))) ▸ hqV
    have hidx_sp : P.partIdx s < P.partIdx p :=
      lt_of_le_of_ne (P.partIdx_le_of_le (le_of_lt hsp_lt)) fun heq ↦ hsS1.2 <|
        (Set.mem_singleton_iff.mp
          (hpart_is ▸ ((heq.symm.trans his_eq) ▸ P.mem_parts_partIdx p))) ▸ hpV
    exact Finset.card_pos.mpr ⟨(p, q), Finset.mem_coe.mp (hBE_coe.symm ▸
      mem_externalBackwardArcs_iff_partIdx_lt.mpr ⟨hpq_adj, lt_trans hidx_qs hidx_sp⟩)⟩
  refine ⟨hBE_sub, hBE_pos, ?_⟩
  rw [ofArcSet_reverseArcFinset hT.isOriented hBE_sub, hBE_coe, ← Set.ncard_coe_finset BE, hBE_coe]
  exact safe_partition_sound hT hsafe_S k

private lemma computeSafeExternalBackward_spec [Fintype V] [LinearOrder V]
    {A : Finset (V × V)} {S : Finset V} {k : ℤ}
    (hT : (Digraph.ofArcSet (A : Set (V × V))).IsTournament) (hk1 : 1 ≤ k)
    (htri_all : EveryTerminalInTriangle (Digraph.ofArcSet (A : Set (V × V))) (S : Set V))
    (hgt4k : 4 * k < (#S : ℤ)) {𝒞_fin : Finset (Finset V)} {S₁ : Finset V}
    (h𝒞 : IsConflictSPacking (Digraph.ofArcSet (A : Set (V × V))) (S : Set V)
      (conflictSPackingSet 𝒞_fin))
    (hcard_𝒞 : #𝒞_fin = (conflictSPackingSet 𝒞_fin).ncard)
    (hPV_eq : ((𝒞_fin.biUnion id : Finset V) : Set V) = packingVerts (conflictSPackingSet 𝒞_fin))
    (hpack_le : (#𝒞_fin : ℤ) ≤ k) (hS₁_def : S₁ = S \ 𝒞_fin.biUnion id)
    {M : Finset ((V × V) ⊕ V)}
    (hcov : (auxBipartiteH (Digraph.ofArcSet (A : Set (V × V))) (S : Set V)
      (conflictSPackingSet 𝒞_fin)).IsVertexCover (M : Set ((V × V) ⊕ V)))
    (hmin : ∀ M' : Finset ((V × V) ⊕ V),
      (auxBipartiteH (Digraph.ofArcSet (A : Set (V × V))) (S : Set V)
        (conflictSPackingSet 𝒞_fin)).IsVertexCover (M' : Set ((V × V) ⊕ V)) → #M ≤ #M')
    (hM_le : (#M : ℤ) ≤ k) :
    let BE := computeSafeExternalBackward A S₁ M
    BE ⊆ A ∧ 1 ≤ #BE ∧
    (IsSubsetFASTRevYes (Digraph.ofArcSet (A : Set (V × V))) (S : Set V) k ↔
      IsSubsetFASTRevYes (Digraph.ofArcSet ((reverseArcFinset A BE : Finset (V × V)) :
        Set (V × V))) (S : Set V) (k - (#BE : ℤ))) := by
  have hS₁_coe : (S₁ : Set V) = (S : Set V) \ packingVerts (conflictSPackingSet 𝒞_fin) := by
    rw [hS₁_def, Finset.coe_sdiff, hPV_eq]
  have hσ_S₁ := sBackward_subset_packingArcs_conflictPackingOrder hT h𝒞 hS₁_coe
  exact computeSafeExternalBackwardByOrder_spec hT hk1 htri_all hgt4k h𝒞 hcard_𝒞 hPV_eq hpack_le
    hS₁_def hcov hmin hM_le _ (fun e he ↦ hσ_S₁ e (hS₁_coe.symm ▸ he))

private lemma reduceTerminalsLoop_spec [Fintype V] [LinearOrder V] :
    ∀ (fuel : ℕ) (A : Finset (V × V)) (S : Finset V) (k : ℤ) (steps : ℕ),
      (Digraph.ofArcSet (A : Set (V × V))).IsTournament →
      k.toNat * (Fintype.card V + 1) + #S < fuel →
      let T := Digraph.ofArcSet (A : Set (V × V))
      let (res, steps_out) := reduceTerminalsLoop fuel A S k steps
      steps_out ≤ steps + k.toNat * (Fintype.card V + 1) + #S ∧
      match res with
      | .decideYes => IsSubsetFASTRevYes T (S : Set V) k
      | .decideNo => ¬ IsSubsetFASTRevYes T (S : Set V) k
      | .reduced A' S' k' =>
          let T' := Digraph.ofArcSet (A' : Set (V × V))
          T'.IsTournament ∧ 0 ≤ k' ∧ k' ≤ k ∧ S' ⊆ S ∧
          EveryTerminalInTriangle T' (S' : Set V) ∧
          NoManySTrianglesOnArcs T' (S' : Set V) k' ∧ ((#S' : ℤ) ≤ 4 * k') ∧
          (IsSubsetFASTRevYes T (S : Set V) k ↔ IsSubsetFASTRevYes T' (S' : Set V) k') := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ hfuel; omega
  | succ fuel ih =>
    intro A S k steps hT hfuel
    let T := Digraph.ofArcSet (A : Set (V × V))
    dsimp only [reduceTerminalsLoop]
    by_cases hk_neg : k < 0
    · simp only [hk_neg, ↓reduceIte]; exact ⟨by omega, not_isSubsetFASTRevYes_of_neg hk_neg⟩
    · simp only [hk_neg, ↓reduceIte]
      by_cases hk_zero : k = 0
      · subst hk_zero; simp only [↓reduceIte]
        by_cases htri : ∃ u v w : V, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧
            (Digraph.ofArcSet (A : Set (V × V))).Adj u v ∧
            (Digraph.ofArcSet (A : Set (V × V))).Adj v w ∧
            (Digraph.ofArcSet (A : Set (V × V))).Adj w u ∧ (u ∈ S ∨ v ∈ S ∨ w ∈ S)
        · simp only [htri, ↓reduceIte]
          refine ⟨by omega, fun hyes ↦ (sanity_check_zero_sound hT).mp hyes ?_⟩
          obtain ⟨u, v, w, huv, hvw, huw, h1, h2, h3, hs⟩ := htri
          refine ⟨{u, v, w}, ⟨u, v, w, huv, hvw, huw, rfl, h1, h2, h3⟩, ?_⟩
          rcases hs with hu | hv | hw; exacts [⟨u, by simp, hu⟩, ⟨v, by simp, hv⟩, ⟨w, by simp, hw⟩]
        · simp only [htri, ↓reduceIte]
          refine ⟨by omega, (sanity_check_zero_sound hT).mpr fun ⟨Δ, hΔ⟩ ↦ htri ?_⟩
          obtain ⟨⟨u, v, w, huv, hvw, huw, rfl, h1, h2, h3⟩, z, hzΔ, hzS⟩ := hΔ
          refine ⟨u, v, w, huv, hvw, huw, h1, h2, h3, ?_⟩
          rcases hzΔ with rfl | rfl | rfl
          exacts [.inl hzS, .inr (.inl hzS), .inr (.inr hzS)]
      · simp only [hk_zero, ↓reduceIte]; have hk1 : 1 ≤ k := by omega
        cases hrr2 : (S.sort (· ≤ ·)).find? (isTriangleFreeVertex T) with
        | some s =>
          dsimp only
          have hsS : s ∈ S := (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_find?_eq_some hrr2)
          have hno_s : ¬ ∃ Δ : Set V, T.IsCyclicTriangle Δ ∧ s ∈ Δ := by
            have hrr2_s := List.find?_some hrr2
            dsimp only [isTriangleFreeVertex] at hrr2_s
            have hnot := of_decide_eq_true hrr2_s
            rintro ⟨Δ, ⟨a, b, c, hab, hbc, hac, rfl, h1, h2, h3⟩, hsΔ⟩
            rcases hsΔ with rfl | rfl | rfl
            exacts [hnot ⟨b, c, hab, hbc, hac, h1, h2, h3⟩,
              hnot ⟨c, a, hbc, hac.symm, hab.symm, h2, h3, h1⟩,
              hnot ⟨a, b, hac.symm, hab, hbc.symm, h3, h1, h2⟩]
          have hcard_er : #(S.erase s) + 1 = #S := Finset.card_erase_add_one hsS
          have hrec := ih A (S.erase s) k (steps + 1) hT (by omega)
          have heqv : IsSubsetFASTRevYes T (S : Set V) k ↔
              IsSubsetFASTRevYes T ((S.erase s : Finset V) : Set V) k := by
            rw [Finset.coe_erase]; exact triangle_free_vertex_erase_sound hT hsS hno_s k
          rcases hloop : reduceTerminalsLoop fuel A (S.erase s) k (steps + 1) with ⟨res, st⟩
          rw [hloop] at hrec; refine ⟨by omega, ?_⟩
          cases res with
          | decideYes => exact heqv.mpr hrec.2
          | decideNo => exact fun h ↦ hrec.2 (heqv.mp h)
          | reduced A' S' k' =>
            obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hrec.2
            exact ⟨h1, h2, h3, h4.trans (Finset.erase_subset s S), h5, h6, h7, heqv.trans h8⟩
        | none =>
          dsimp only
          have htri_all : EveryTerminalInTriangle T (S : Set V) := fun s hsS ↦ by
            have hfalse := List.find?_eq_none.mp hrr2 s ((Finset.mem_sort (· ≤ ·)).mpr hsS)
            simp only [isTriangleFreeVertex, Bool.not_eq_true, decide_eq_false_iff_not,
              not_not] at hfalse
            obtain ⟨u, v, hsu, huv, hsv, h1, h2, h3⟩ := hfalse
            exact ⟨{s, u, v}, ⟨s, u, v, hsu, huv, hsv, rfl, h1, h2, h3⟩, by simp⟩
          let U := (Finset.univ : Finset V).sort (· ≤ ·)
          let arcList := (U.flatMap fun u ↦ U.map fun v ↦ (u, v)).filter (· ∈ A)
          cases hrr3 : arcList.find? (hasManySTriangles T S k) with
          | some e =>
            dsimp only
            have heA : e ∈ A :=
              of_decide_eq_true (List.mem_filter.mp (List.mem_of_find?_eq_some hrr3)).2
            have hrr3_s := List.find?_some hrr3
            have hge := of_decide_eq_true (by simpa [hasManySTriangles] using hrr3_s)
            have hW_coe : ((Finset.univ.filter fun w : V ↦
                w ≠ e.1 ∧ w ≠ e.2 ∧ T.Adj e.2 w ∧ T.Adj w e.1 ∧
                (e.1 ∈ S ∨ e.2 ∈ S ∨ w ∈ S) : Finset V) : Set V) =
                {w : V | w ≠ e.1 ∧ w ≠ e.2 ∧ T.Adj e.2 w ∧ T.Adj w e.1 ∧
                  (e.1 ∈ (S : Set V) ∨ e.2 ∈ (S : Set V) ∨ w ∈ (S : Set V))} := by ext w; simp
            have hcard_W : k + 1 ≤ ({w : V | w ≠ e.1 ∧ w ≠ e.2 ∧ T.Adj e.2 w ∧ T.Adj w e.1 ∧
                (e.1 ∈ (S : Set V) ∨ e.2 ∈ (S : Set V) ∨ w ∈ (S : Set V))}.ncard : ℤ) := by
              rw [← hW_coe, Set.ncard_coe_finset]; exact hge
            have hrev_eq : Digraph.ofArcSet
                ((reverseArcFinset A {e} : Finset (V × V)) : Set (V × V)) =
                reverseArcs T {(e.1, e.2)} := by
              simpa [Finset.coe_singleton] using
                ofArcSet_reverseArcFinset hT.isOriented (Finset.singleton_subset_iff.mpr heA)
            have hT' : (Digraph.ofArcSet ((reverseArcFinset A {e} : Finset (V × V)) :
                Set (V × V))).IsTournament := by
              rw [hrev_eq]; exact isTournament_reverseArcs hT (Set.singleton_subset_iff.mpr heA)
            have hS_le : #S ≤ Fintype.card V := Finset.card_le_univ S
            have hk_dec : (k - 1).toNat + 1 = k.toNat := by omega
            have hmeas : (k - 1).toNat * (Fintype.card V + 1) + #S <
                k.toNat * (Fintype.card V + 1) + #S := by
              have : (k - 1).toNat * (Fintype.card V + 1) + (Fintype.card V + 1) =
                  k.toNat * (Fintype.card V + 1) := by rw [← hk_dec, Nat.add_mul, Nat.one_mul]
              omega
            have hrec := ih (reverseArcFinset A {e}) S (k - 1) (steps + 1) hT' (by omega)
            have heqv : IsSubsetFASTRevYes T (S : Set V) k ↔
                IsSubsetFASTRevYes (Digraph.ofArcSet ((reverseArcFinset A {e} : Finset (V × V)) :
                  Set (V × V))) (S : Set V) (k - 1) := by
              rw [hrev_eq]; exact many_triangle_reverseArcs_sound hT heA hcard_W
            rcases hloop : reduceTerminalsLoop fuel (reverseArcFinset A {e}) S (k - 1) (steps + 1)
              with ⟨res, st⟩
            rw [hloop] at hrec; refine ⟨by omega, ?_⟩
            cases res with
            | decideYes => exact heqv.mpr hrec.2
            | decideNo => exact fun h ↦ hrec.2 (heqv.mp h)
            | reduced A' S' k' =>
              obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hrec.2
              exact ⟨h1, h2, by omega, h4, h5, h6, h7, heqv.trans h8⟩
          | none =>
            dsimp only
            have hno_many : NoManySTrianglesOnArcs T (S : Set V) k := fun u v huv ↦ by
              have huv_mem : (u, v) ∈ arcList := List.mem_filter.mpr
                ⟨List.mem_flatMap.mpr ⟨u, (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_univ u),
                  List.mem_map_of_mem ((Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_univ v))⟩,
                  decide_eq_true huv⟩
              have hfalse := List.find?_eq_none.mp hrr3 (u, v) huv_mem
              simp only [hasManySTriangles, Bool.not_eq_true, decide_eq_false_iff_not,
                not_le] at hfalse
              have hW_coe : ((Finset.univ.filter fun w : V ↦
                  w ≠ u ∧ w ≠ v ∧ T.Adj v w ∧ T.Adj w u ∧
                  (u ∈ S ∨ v ∈ S ∨ w ∈ S) : Finset V) : Set V) =
                  {w : V | w ≠ u ∧ w ≠ v ∧ T.Adj v w ∧ T.Adj w u ∧
                    (u ∈ (S : Set V) ∨ v ∈ (S : Set V) ∨ w ∈ (S : Set V))} := by ext w; simp
              rw [← hW_coe, Set.ncard_coe_finset]; omega
            by_cases hrr4 : (k + 1) ^ 2 ≤ (#S : ℤ)
            · simp only [hrr4, ↓reduceIte]
              exact ⟨by omega, not_isSubsetFASTRevYes_of_sq_le hT hk1 htri_all hno_many
                (by simpa only [Set.ncard_coe_finset] using hrr4)⟩
            · simp only [hrr4, ↓reduceIte]
              by_cases h4k : (#S : ℤ) ≤ 4 * k
              · rw [ite_eq_left h4k]
                exact ⟨by omega, hT, by omega, le_rfl, Finset.Subset.refl _, htri_all, hno_many,
                  h4k, Iff.rfl⟩
              · rw [ite_eq_right h4k]
                have hpack_spec := computeConflictSPacking_spec hT.isOriented S
                generalize hcp : computeConflictSPacking T S = cp at hpack_spec ⊢
                rcases cp with ⟨𝒞_fin, usedArcs⟩
                obtain ⟨h𝒞, hused, hcard_𝒞, hPV_eq⟩ := hpack_spec
                by_cases hpack_gt : k < (#𝒞_fin : ℤ)
                · simp only [hpack_gt, ↓reduceIte]
                  exact ⟨by omega, fun hyes ↦ by have := (obs_cfno h𝒞 hyes).1; omega⟩
                · simp only [hpack_gt, ↓reduceIte]
                  let S₁ : Finset V := S \ 𝒞_fin.biUnion id
                  have hS₁_coe : (S₁ : Set V) =
                      (S : Set V) \ packingVerts (conflictSPackingSet 𝒞_fin) := by
                    rw [Finset.coe_sdiff, hPV_eq]
                  have hkonig_spec := computeKonigMatchingCover_spec hused hS₁_coe
                  generalize hkm : computeKonigMatchingCover T usedArcs S₁ = km at hkonig_spec ⊢
                  rcases km with ⟨m, M⟩; obtain ⟨hcov, hM_card, hcu, hmin⟩ := hkonig_spec
                  by_cases hM_gt : k < (#M : ℤ)
                  · simp only [hM_gt, ↓reduceIte]
                    refine ⟨by omega, fun hyes ↦ ?_⟩
                    obtain ⟨𝒞', hpack', _, hcard'⟩ :=
                      exists_isArcDisjointSPacking_of_cliqueUnion_auxBipartiteH hT.isOriented hcu
                    have := (obs_cfno_of_isArcDisjointSPacking hpack' hyes).2.1; omega
                  · simp only [hM_gt, ↓reduceIte]
                    obtain ⟨hBE_sub, hBE_pos, heqv_BE⟩ := computeSafeExternalBackward_spec hT hk1
                      htri_all (lt_of_not_ge h4k) h𝒞 hcard_𝒞 hPV_eq (not_lt.mp hpack_gt) rfl hcov
                      hmin (not_lt.mp hM_gt)
                    set BE := computeSafeExternalBackward A S₁ M
                    by_cases hk_lt_BE : k < (#BE : ℤ)
                    · rw [ite_eq_left hk_lt_BE]
                      exact ⟨by omega, fun hyes ↦
                        not_isSubsetFASTRevYes_of_neg (by omega) (heqv_BE.mp hyes)⟩
                    · rw [ite_eq_right hk_lt_BE]
                      have hT' : (Digraph.ofArcSet ((reverseArcFinset A BE : Finset (V × V)) :
                          Set (V × V))).IsTournament := by
                        rw [ofArcSet_reverseArcFinset hT.isOriented hBE_sub]
                        exact isTournament_reverseArcs hT (Finset.coe_subset.mpr hBE_sub)
                      have hS_le : #S ≤ Fintype.card V := Finset.card_le_univ S
                      have hk_drop : (k - (#BE : ℤ)).toNat + 1 ≤ k.toNat := by omega
                      have hmeas : (k - (#BE : ℤ)).toNat * (Fintype.card V + 1) + #S <
                          k.toNat * (Fintype.card V + 1) + #S := by
                        have hmul := Nat.mul_le_mul_right (Fintype.card V + 1) hk_drop
                        rw [Nat.add_mul, Nat.one_mul] at hmul; omega
                      have hrec := ih (reverseArcFinset A BE) S (k - (#BE : ℤ)) (steps + 1)
                        hT' (by omega)
                      rcases hloop : reduceTerminalsLoop fuel (reverseArcFinset A BE) S
                        (k - (#BE : ℤ)) (steps + 1) with ⟨res, st⟩
                      rw [hloop] at hrec; refine ⟨by omega, ?_⟩
                      cases res with
                      | decideYes => exact heqv_BE.mpr hrec.2
                      | decideNo => exact fun h ↦ hrec.2 (heqv_BE.mp h)
                      | reduced A' S' k' =>
                        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hrec.2
                        exact ⟨h1, h2, by omega, h4, h5, h6, h7, heqv_BE.trans h8⟩

/-- Full specification of `reduceTerminalsWithSteps` (`main.tex:608-921`), including the explicit
polynomial round bound `steps ≤ (k.toNat + 1) * (Fintype.card V + 1)`. -/
theorem reduceTerminalsWithSteps_spec [Fintype V] [LinearOrder V] {T : Digraph V}
    [DecidableRel T.Adj] (hT : T.IsTournament) (S : Finset V) (k : ℤ) :
    let (res, steps) := reduceTerminalsWithSteps T S k
    steps ≤ (k.toNat + 1) * (Fintype.card V + 1) ∧
    match res with
    | .decideYes => IsSubsetFASTRevYes T (S : Set V) k
    | .decideNo => ¬ IsSubsetFASTRevYes T (S : Set V) k
    | .reduced A S' k' =>
        let T' := Digraph.ofArcSet (A : Set (V × V))
        T'.IsTournament ∧ 0 ≤ k' ∧ k' ≤ k ∧ S' ⊆ S ∧
        EveryTerminalInTriangle T' (S' : Set V) ∧
        NoManySTrianglesOnArcs T' (S' : Set V) k' ∧ ((#S' : ℤ) ≤ 4 * k') ∧
        (IsSubsetFASTRevYes T (S : Set V) k ↔ IsSubsetFASTRevYes T' (S' : Set V) k') := by
  have hT_eq := ofArcSet_arcFinset T
  have hspec := reduceTerminalsLoop_spec (k.toNat * (Fintype.card V + 1) + #S + 1)
    (arcFinset T) S k 0 (hT_eq.symm ▸ hT) (by omega)
  rw [hT_eq] at hspec; dsimp only [reduceTerminalsWithSteps]
  rcases hloop : reduceTerminalsLoop (k.toNat * (Fintype.card V + 1) + #S + 1)
    (arcFinset T) S k 0 with ⟨res, st⟩
  rw [hloop] at hspec
  have hS_le : #S ≤ Fintype.card V := Finset.card_le_univ S
  have hbound : st ≤ (k.toNat + 1) * (Fintype.card V + 1) := by
    have : k.toNat * (Fintype.card V + 1) + #S ≤ (k.toNat + 1) * (Fintype.card V + 1) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    omega
  exact ⟨hbound, hspec.2⟩

/-- Main soundness and linear-terminal-bound theorem for the constructive Section-4 terminal
reduction procedure (`reduceTerminals`, `main.tex:608-921`). -/
theorem reduceTerminals_spec [Fintype V] [LinearOrder V] {T : Digraph V} [DecidableRel T.Adj]
    (hT : T.IsTournament) (S : Finset V) (k : ℤ) :
    match reduceTerminals T S k with
    | .decideYes => IsSubsetFASTRevYes T (S : Set V) k
    | .decideNo => ¬ IsSubsetFASTRevYes T (S : Set V) k
    | .reduced A S' k' =>
        let T' := Digraph.ofArcSet (A : Set (V × V))
        T'.IsTournament ∧ 0 ≤ k' ∧ k' ≤ k ∧ S' ⊆ S ∧
        NoManySTrianglesOnArcs T' (S' : Set V) k' ∧ ((#S' : ℤ) ≤ 4 * k') ∧
        (IsSubsetFASTRevYes T (S : Set V) k ↔ IsSubsetFASTRevYes T' (S' : Set V) k') := by
  have hspec := reduceTerminalsWithSteps_spec hT S k
  dsimp only [reduceTerminals]
  rcases h : reduceTerminalsWithSteps T S k with ⟨res, st⟩
  rw [h] at hspec; dsimp only at hspec ⊢
  cases res with
  | decideYes => exact hspec.2
  | decideNo => exact hspec.2
  | reduced A S' k' =>
    obtain ⟨h1, h2, h3, h4, _, h6, h7, h8⟩ := hspec.2
    exact ⟨h1, h2, h3, h4, h6, h7, h8⟩

end TerminalReducer

end Papers.arxiv_2503_07208

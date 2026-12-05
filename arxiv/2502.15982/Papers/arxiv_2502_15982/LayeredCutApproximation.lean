module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Ben-Ameur, Harmender Gahlawat,
   Alessandro Maddaloni, "Hunting a rabbit: complexity, approximability and some
   characterizations", arXiv:2502.15982, https://arxiv.org/abs/2502.15982, DOI:
   https://doi.org/10.1016/j.tcs.2026.115946. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15982.Defs
public import Papers.arxiv_2502_15982.Constructions
public import TauCeti.Combinatorics.Digraph.Menger
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import all Papers.arxiv_2502_15982.Constructions
import Mathlib.Tactic.FinCases

/-!
# Layered Cut Approximation and Menger Equality (`arXiv:2502.15982`, Section 5.2)

Formalizes the layered digraph cut characterization, Menger equality, and approximation bounds of
Section 5.2 (Proposition 5.12):
- `isLayeredSTCut_iff_not_reachableAvoiding` and `stCutNum_eq_sSup_internallyDisjointPaths`
  (equivalence with vertex separators and Menger equality on `layeredDigraph D l`);
- `bounded_walks_of_layered_walk` and `layeredWalkOfSeq` (walk correspondence between
  `(l - 1)`-step walks in `D` and `source`-to-`sink` directed walks in `layeredDigraph D l`);
- `boundedHuntingNumber_le_stCutNum`, `stCutNum_le_card`, `stCutNum_le_mul_boundedHuntingNumber`,
  and `boundedHuntingNumber_le_stCutNum_le_mul` (Proposition 5.12:
  `h(D, l) ≤ ca(D, l) ≤ min(l, n) * h(D, l)`);
- tightness examples (`l = 1`, `K_3` at `l = 2`, and `pathGraph 3` at `l = 2`).
-/

public section

namespace Papers.arxiv_2502_15982

section LayeredCutAndMenger

/-- Embedding of vertex-layer pairs `V × Fin l` into `LayeredVertex V l`. -/
def LayeredVertex.layerMap {V : Type*} {l : ℕ} (p : V × Fin l) : LayeredVertex V l :=
  .layer p.1 p.2

lemma LayeredVertex.layerMap_def {V : Type*} {l : ℕ} :
    (LayeredVertex.layerMap (V := V) (l := l)) = fun p ↦ .layer p.1 p.2 := by rfl

@[simp, grind =]
lemma LayeredVertex.layerMap_apply {V : Type*} {l : ℕ} (p : V × Fin l) :
    LayeredVertex.layerMap p = .layer p.1 p.2 := by rfl

lemma LayeredVertex.layerMap_injective {V : Type*} {l : ℕ} :
    Function.Injective (LayeredVertex.layerMap (V := V) (l := l)) := by
  rintro ⟨u, i⟩ ⟨v, j⟩ h
  cases h
  rfl

lemma isLayeredSTCut_iff {V : Type*} (D : Digraph V) (l : ℕ) (C : Set (V × Fin l)) :
    IsLayeredSTCut D l C ↔
      ∀ (w : TauCeti.ArrowWalk (layeredDigraph D l).AdjHom .source .sink),
        ∃ p : V × Fin l, p ∈ C ∧ LayeredVertex.layer p.1 p.2 ∈ w.vertices := by rfl

private lemma layeredDigraph_adj_source_source {V : Type*} (D : Digraph V) (l : ℕ) :
    ¬ (layeredDigraph D l).Adj .source .source := by
  intro h; exact h

private lemma layeredDigraph_adj_source_sink {V : Type*} (D : Digraph V) (l : ℕ) :
    ¬ (layeredDigraph D l).Adj .source .sink := by
  intro h; exact h

private lemma layeredDigraph_adj_sink_left {V : Type*} (D : Digraph V) (l : ℕ)
    (y : LayeredVertex V l) :
    ¬ (layeredDigraph D l).Adj .sink y := by
  cases y <;> intro h <;> exact h

private lemma layeredDigraph_adj_layer_source {V : Type*} (D : Digraph V) (l : ℕ) (v : V)
    (i : Fin l) :
    ¬ (layeredDigraph D l).Adj (.layer v i) .source := by
  intro h; exact h

/-- An `s-t` vertex cut in `L(D, l)` is equivalent to a vertex separator between `source` and
`sink` under `LayeredVertex.layerMap`. -/
theorem isLayeredSTCut_iff_not_reachableAvoiding {V : Type*} (D : Digraph V) (l : ℕ)
    (C : Set (V × Fin l)) :
    IsLayeredSTCut D l C ↔
      ¬ TauCeti.ReachableAvoiding (layeredDigraph D l).AdjHom
        (LayeredVertex.layerMap '' C) .source .sink := by
  rw [isLayeredSTCut_iff, TauCeti.reachableAvoiding_def]
  constructor
  · rintro hC ⟨w, hw⟩
    obtain ⟨p, hpC, hmem⟩ := hC w
    exact hw (.layer p.1 p.2) hmem ⟨p, hpC, rfl⟩
  · intro hnot w
    by_contra hnone
    push Not at hnone
    apply hnot
    refine ⟨w, fun x hx ⟨p, hpC, hp⟩ ↦ ?_⟩
    subst hp
    exact hnone p hpC hx

private lemma stCutNum_le_card_of_not_reachableAvoiding {V : Type*} [Finite V] (D : Digraph V)
    {l : ℕ} (hl : 1 ≤ l) {ι : Type*} [Fintype ι]
    {P : ι → TauCeti.ArrowWalk (layeredDigraph D l).AdjHom .source .sink}
    (hP : Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)) :
    Fintype.card ι ≤ stCutNum D l := by
  classical
  obtain ⟨C, hCfin, hCcard, hCcut⟩ := (stCutNum_le_iff D hl (stCutNum D l)).mp le_rfl
  let XC : Finset (LayeredVertex V l) := hCfin.toFinset.image LayeredVertex.layerMap
  have hXC_coe : (XC : Set (LayeredVertex V l)) = LayeredVertex.layerMap '' C := by
    ext x
    simp [XC]
  have hsXC : LayeredVertex.source ∉ XC := by
    simp only [XC, Finset.mem_image, Set.Finite.mem_toFinset]
    rintro ⟨p, _, hp⟩
    cases hp
  have htXC : LayeredVertex.sink ∉ XC := by
    simp only [XC, Finset.mem_image, Set.Finite.mem_toFinset]
    rintro ⟨p, _, hp⟩
    cases hp
  have hnotXC : ¬ TauCeti.ReachableAvoiding (layeredDigraph D l).AdjHom
      (XC : Set (LayeredVertex V l)) .source .sink := by
    rw [hXC_coe, ← isLayeredSTCut_iff_not_reachableAvoiding]
    exact hCcut
  have hle : XC.card ≤ stCutNum D l := by
    calc XC.card
        ≤ hCfin.toFinset.card := Finset.card_image_le
      _ = C.ncard := by rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      _ ≤ stCutNum D l := hCcard
  exact (TauCeti.card_le_card_of_not_reachableAvoiding hP hsXC htXC hnotXC).trans hle

/-- **Menger equality on `L(D, l)`**: `stCutNum D l` equals the maximum number of pairwise
internally vertex-disjoint directed `source`-to-`sink` paths in `layeredDigraph D l`. -/
theorem stCutNum_eq_sSup_internallyDisjointPaths {V : Type*} [Finite V] (D : Digraph V)
    {l : ℕ} (hl : 1 ≤ l) :
    stCutNum D l =
      sSup {k : ℕ | ∃ P : Fin k →
        TauCeti.ArrowWalk (layeredDigraph D l).AdjHom .source .sink,
        (∀ i, (P i).IsPath) ∧ Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)} := by
  let S : Set ℕ := {k : ℕ | ∃ P : Fin k →
    TauCeti.ArrowWalk (layeredDigraph D l).AdjHom .source .sink,
    (∀ i, (P i).IsPath) ∧ Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)}
  obtain ⟨m, P, X, -, hP, hdisj, hsX, htX, hnotR, hXcard⟩ :=
    Digraph.exists_paths_vertexSeparator_card_eq (D := layeredDigraph D l)
      (s := LayeredVertex.source) (t := LayeredVertex.sink)
      (by intro h; cases h) (layeredDigraph_adj_source_sink D l)
  have hm_mem : m ∈ S := ⟨P, hP, hdisj⟩
  let C : Set (V × Fin l) := LayeredVertex.layerMap ⁻¹' (X : Set (LayeredVertex V l))
  have himg : LayeredVertex.layerMap '' C = (X : Set (LayeredVertex V l)) := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hp
    · intro hx
      cases x with
      | source => exact (hsX hx).elim
      | sink => exact (htX hx).elim
      | layer v i => exact ⟨(v, i), hx, rfl⟩
  have hCcard : C.ncard = m := by
    rw [← Set.ncard_image_of_injective C LayeredVertex.layerMap_injective, himg,
      Set.ncard_coe_finset, hXcard]
  have hCcut : IsLayeredSTCut D l C :=
    (isLayeredSTCut_iff_not_reachableAvoiding D l C).mpr (by rwa [himg])
  have hst_le : stCutNum D l ≤ m :=
    (stCutNum_le_iff D hl m).mpr ⟨C, Set.toFinite _, hCcard.le, hCcut⟩
  have hS_bdd : ∀ k ∈ S, k ≤ stCutNum D l := by
    rintro k ⟨Q, -, hQdisj⟩
    simpa using stCutNum_le_card_of_not_reachableAvoiding D hl hQdisj
  have hBdd : BddAbove S := ⟨stCutNum D l, hS_bdd⟩
  exact le_antisymm (hst_le.trans (le_csSup hBdd hm_mem)) (csSup_le ⟨m, hm_mem⟩ hS_bdd)

end LayeredCutAndMenger

section WalkCorrespondence

private lemma layered_prefix_walk_exists {V : Type*} {D : Digraph V} {l : ℕ} :
    ∀ {y : LayeredVertex V l}
      (w : TauCeti.ArrowWalk (layeredDigraph D l).AdjHom .source y),
      (y = .source → w.vertices = [.source]) ∧
      (∀ u (i : Fin l), y = .layer u i →
        ∃ v : ℕ → V, v i.1 = u ∧ (∀ t < i.1, D.Adj (v t) (v (t + 1))) ∧
          (∀ z ∈ w.vertices, z = .source ∨
            ∃ t ≤ i.1, ∃ ht : t < l, z = .layer (v t) ⟨t, ht⟩) ∧
          (∀ t ≤ i.1, ∀ ht : t < l,
            LayeredVertex.layer (v t) ⟨t, ht⟩ ∈ w.vertices)) := by
  intro y w
  induction w with
  | nil =>
    refine ⟨fun _ ↦ TauCeti.ArrowWalk.vertices_nil _, fun u i h ↦ by cases h⟩
  | @cons z y p e ih =>
    obtain ⟨ih_src, ih_layer⟩ := ih
    have hadj : (layeredDigraph D l).Adj z y := e.down
    refine ⟨?_, ?_⟩
    · rintro rfl
      cases z with
      | source => exact (layeredDigraph_adj_source_source D l hadj).elim
      | sink => exact (layeredDigraph_adj_sink_left D l .source hadj).elim
      | layer _ _ => exact (layeredDigraph_adj_layer_source D l _ _ hadj).elim
    · intro u i hy
      subst hy
      cases z with
      | source =>
        have hp_verts := ih_src rfl
        have hi0 : i.1 = 0 := (layeredDigraph_adj_source_layer D l u i).mp hadj
        refine ⟨fun _ ↦ u, rfl, fun t ht ↦ by omega, fun x hx ↦ ?_, fun t ht htl ↦ ?_⟩
        · rw [TauCeti.ArrowWalk.vertices_cons, hp_verts, List.concat_eq_append,
            List.mem_append, List.mem_singleton, List.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr ⟨0, by omega, hi0 ▸ i.2,
              congrArg (LayeredVertex.layer u) (Fin.ext hi0)⟩
        · rw [TauCeti.ArrowWalk.vertices_cons, hp_verts, List.concat_eq_append,
            List.mem_append, List.mem_singleton]
          right
          obtain rfl : t = 0 := by omega
          have hfi : (⟨0, htl⟩ : Fin l) = i := Fin.ext hi0.symm
          rw [hfi]
          exact List.mem_singleton_self _
      | sink => exact (layeredDigraph_adj_sink_left D l (.layer u i) hadj).elim
      | layer w₀ j =>
        obtain ⟨hj, hw₀u⟩ := (layeredDigraph_adj_layer_layer D l w₀ u j i).mp hadj
        obtain ⟨v', hv'j, hv'adj, hp_sub, hp_mem⟩ := ih_layer w₀ j rfl
        let v : ℕ → V := fun t ↦ if t ≤ j.1 then v' t else u
        refine ⟨v, ?_, fun t ht ↦ ?_, fun x hx ↦ ?_, fun t ht htl ↦ ?_⟩
        · have hnot : ¬ i.1 ≤ j.1 := by omega
          simp [v, hnot]
        · by_cases htj : t < j.1
          · have h1 : t ≤ j.1 := htj.le
            have h2 : t + 1 ≤ j.1 := htj
            simp only [v, h1, ↓reduceIte, h2]
            exact hv'adj t htj
          · obtain rfl : t = j.1 := by omega
            have hnot : ¬ j.1 + 1 ≤ j.1 := by omega
            simp only [v, le_rfl, ↓reduceIte, hnot, hv'j]
            exact hw₀u
        · rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
            List.mem_singleton] at hx
          rcases hx with hx | rfl
          · rcases hp_sub x hx with rfl | ⟨t, htj, htl, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨t, by omega, htl, by simp [v, htj]⟩
          · refine Or.inr ⟨i.1, le_rfl, i.2, ?_⟩
            have hnot : ¬ i.1 ≤ j.1 := by omega
            simp [v, hnot]
        · rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
            List.mem_singleton]
          by_cases htj : t ≤ j.1
          · left
            simpa [v, htj] using hp_mem t htj htl
          · right
            obtain rfl : t = i.1 := by omega
            have hnot : ¬ i.1 ≤ j.1 := htj
            simp only [v, hnot, ↓reduceIte]

/-- Every directed `source`-to-`sink` walk in `layeredDigraph D l` projects to an `(l - 1)`-step
walk `v 0, ..., v (l - 1)` in `D` visiting `LayeredVertex.layer (v i.1) i` at each layer `i`. -/
theorem bounded_walks_of_layered_walk {V : Type*} {D : Digraph V} {l : ℕ}
    (w : TauCeti.ArrowWalk (layeredDigraph D l).AdjHom .source .sink) :
    ∃ v : ℕ → V, (∀ t, t + 1 < l → D.Adj (v t) (v (t + 1))) ∧
      (∀ x ∈ w.vertices, x = .source ∨ x = .sink ∨
        ∃ i : Fin l, x = .layer (v i.1) i) ∧
      (∀ i : Fin l, LayeredVertex.layer (v i.1) i ∈ w.vertices) := by
  cases w with
  | @cons z _ p e =>
    have hadj : (layeredDigraph D l).Adj z .sink := e.down
    cases z with
    | source => exact (layeredDigraph_adj_source_sink D l hadj).elim
    | sink => exact (layeredDigraph_adj_sink_left D l .sink hadj).elim
    | layer u j =>
      have hj : j.1 + 1 = l := (layeredDigraph_adj_layer_sink D l u j).mp hadj
      obtain ⟨-, ih_layer⟩ := layered_prefix_walk_exists p
      obtain ⟨v, -, hv_adj, hp_sub, hp_mem⟩ := ih_layer u j rfl
      refine ⟨v, fun t ht ↦ hv_adj t (by omega), fun x hx ↦ ?_, fun i ↦ ?_⟩
      · rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
          List.mem_singleton] at hx
        rcases hx with hx | rfl
        · rcases hp_sub x hx with rfl | ⟨t, _, htl, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨⟨t, htl⟩, rfl⟩)
        · exact Or.inr (Or.inl rfl)
      · rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
          List.mem_singleton]
        exact Or.inl (hp_mem i.1 (by omega) i.2)

private def layeredPrefixWalk {V : Type*} {D : Digraph V} {l : ℕ} (v : ℕ → V)
    (hv : ∀ t, t + 1 < l → D.Adj (v t) (v (t + 1))) :
    ∀ (t : ℕ) (ht : t < l),
      TauCeti.ArrowWalk (layeredDigraph D l).AdjHom .source (.layer (v t) ⟨t, ht⟩)
  | 0, ht =>
    (TauCeti.ArrowWalk.nil (LayeredVertex.source : LayeredVertex V l)).cons
      ⟨(layeredDigraph_adj_source_layer D l (v 0) ⟨0, ht⟩).mpr rfl⟩
  | t + 1, ht =>
    (layeredPrefixWalk v hv t (Nat.lt_of_succ_lt ht)).cons
      ⟨(layeredDigraph_adj_layer_layer D l (v t) (v (t + 1))
        ⟨t, Nat.lt_of_succ_lt ht⟩ ⟨t + 1, ht⟩).mpr ⟨rfl, hv t ht⟩⟩

private lemma layeredPrefixWalk_vertices_mem {V : Type*} {D : Digraph V} {l : ℕ}
    (v : ℕ → V) (hv : ∀ t, t + 1 < l → D.Adj (v t) (v (t + 1))) :
    ∀ (t : ℕ) (ht : t < l) (x : LayeredVertex V l),
      x ∈ (layeredPrefixWalk v hv t ht).vertices →
      x = .source ∨ ∃ s ≤ t, ∃ hs : s < l, x = .layer (v s) ⟨s, hs⟩
  | 0, ht, x, hx => by
    rw [layeredPrefixWalk, TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil,
      List.concat_eq_append, List.mem_append, List.mem_singleton, List.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨0, le_rfl, ht, rfl⟩
  | t + 1, ht, x, hx => by
    rw [layeredPrefixWalk, TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
      List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · rcases layeredPrefixWalk_vertices_mem v hv t (Nat.lt_of_succ_lt ht) x hx with
        rfl | ⟨s, hst, hs, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨s, Nat.le_succ_of_le hst, hs, rfl⟩
    · exact Or.inr ⟨t + 1, le_rfl, ht, rfl⟩

private lemma mem_layeredPrefixWalk_vertices {V : Type*} {D : Digraph V} {l : ℕ}
    (v : ℕ → V) (hv : ∀ t, t + 1 < l → D.Adj (v t) (v (t + 1))) :
    ∀ (t : ℕ) (ht : t < l) (s : ℕ), s ≤ t → ∀ (hsl : s < l),
      LayeredVertex.layer (v s) ⟨s, hsl⟩ ∈ (layeredPrefixWalk v hv t ht).vertices
  | 0, ht, s, hs, hsl => by
    obtain rfl : s = 0 := Nat.le_zero.mp hs
    rw [layeredPrefixWalk, TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
      List.mem_append, List.mem_singleton]
    exact Or.inr rfl
  | t + 1, ht, s, hst, hsl => by
    rw [layeredPrefixWalk, TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
      List.mem_append, List.mem_singleton]
    by_cases hle : s ≤ t
    · exact Or.inl (mem_layeredPrefixWalk_vertices v hv t (Nat.lt_of_succ_lt ht) s hle hsl)
    · obtain rfl : s = t + 1 := by omega
      exact Or.inr rfl

/-- Directed `source`-to-`sink` walk in `layeredDigraph D l` induced by an `(l - 1)`-step walk
`v 0, ..., v (l - 1)` in `D`. -/
def layeredWalkOfSeq {V : Type*} {D : Digraph V} {l : ℕ} (hl : 1 ≤ l) (v : ℕ → V)
    (hv : ∀ t, t + 1 < l → D.Adj (v t) (v (t + 1))) :
    TauCeti.ArrowWalk (layeredDigraph D l).AdjHom .source .sink :=
  (layeredPrefixWalk v hv (l - 1) (by omega)).cons
    ⟨(layeredDigraph_adj_layer_sink D l (v (l - 1)) ⟨l - 1, by omega⟩).mpr
      (Nat.sub_add_cancel hl)⟩

@[simp]
lemma mem_layeredWalkOfSeq_vertices_iff {V : Type*} {D : Digraph V} {l : ℕ} (hl : 1 ≤ l)
    (v : ℕ → V) (hv : ∀ t, t + 1 < l → D.Adj (v t) (v (t + 1))) (u : V) (i : Fin l) :
    LayeredVertex.layer u i ∈ (layeredWalkOfSeq hl v hv).vertices ↔ u = v i.1 := by
  rw [layeredWalkOfSeq, TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
    List.mem_append, List.mem_singleton]
  constructor
  · rintro (hx | h)
    · rcases layeredPrefixWalk_vertices_mem v hv (l - 1) (by omega) _ hx with
        hsrc | ⟨s, _, _, hs⟩
      · cases hsrc
      · cases hs
        rfl
    · cases h
  · rintro rfl
    exact Or.inl (mem_layeredPrefixWalk_vertices v hv (l - 1) (by omega) i.1 (by omega) i.2)

end WalkCorrespondence

section Proposition512

/-- **Proposition 5.12 (lower bound)**: `h(D, l) ≤ ca(D, l)` for every finite digraph `D` and
time limit `l ≥ 1`. -/
theorem boundedHuntingNumber_le_stCutNum {V : Type*} [Finite V] (D : Digraph V) {l : ℕ}
    (hl : 1 ≤ l) :
    boundedHuntingNumber D l ≤ stCutNum D l := by
  obtain ⟨C, -, hCcard, hCcut⟩ := (stCutNum_le_iff D hl (stCutNum D l)).mp le_rfl
  rw [boundedHuntingNumber_le_iff D hl, isBoundedWinningStrategy_iff_last hl]
  let W : ℕ → Set V := fun t ↦ if ht : t < l then {v : V | (v, ⟨t, ht⟩) ∈ C} else ∅
  refine ⟨W, fun t ht ↦ ⟨Set.toFinite _, ?_⟩, ?_⟩
  · let f : V → V × Fin l := fun v ↦ (v, ⟨t, ht⟩)
    have hf : Function.Injective f := fun a b h ↦ (Prod.ext_iff.mp h).1
    have himg : f '' W t ⊆ C := by
      rintro _ ⟨v, hv, rfl⟩
      simpa [W, ht, f] using hv
    calc (W t).ncard
        = (f '' W t).ncard := (Set.ncard_image_of_injective _ hf).symm
      _ ≤ C.ncard := Set.ncard_le_ncard himg (Set.toFinite _)
      _ ≤ stCutNum D l := hCcard
  · by_contra hne
    obtain ⟨v, hv⟩ :=
      (rabbitTerritory_nonempty_iff_exists_finiteEscapeWalk D Set.univ W (l - 1)).mp
        (Set.nonempty_iff_ne_empty.mpr hne)
    rw [isFiniteEscapeWalk_iff] at hv
    obtain ⟨-, hvW, hvA⟩ := hv
    have hv' : ∀ t, t + 1 < l → D.Adj (v t) (v (t + 1)) := fun t ht ↦ hvA t (by omega)
    rw [isLayeredSTCut_iff] at hCcut
    obtain ⟨⟨u, i⟩, huiC, hmem⟩ := hCcut (layeredWalkOfSeq hl v hv')
    have hu : u = v i.1 := (mem_layeredWalkOfSeq_vertices_iff hl v hv' u i).mp hmem
    subst hu
    have hmemW : v i.1 ∈ W i.1 := by simp [W, i.2, huiC]
    exact hvW i.1 (by omega) hmemW

/-- **Proposition 5.12 (trivial cut bound)**: `ca(D, l) ≤ |V(D)|` for `l ≥ 1`. -/
theorem stCutNum_le_card {V : Type*} [Finite V] (D : Digraph V) {l : ℕ} (hl : 1 ≤ l) :
    stCutNum D l ≤ Nat.card V := by
  rw [stCutNum_le_iff D hl]
  let i₀ : Fin l := ⟨0, hl⟩
  let f : V → V × Fin l := fun v ↦ (v, i₀)
  have hf : Function.Injective f := fun a b h ↦ (Prod.ext_iff.mp h).1
  let C : Set (V × Fin l) := Set.range f
  refine ⟨C, Set.toFinite _, ?_, ?_⟩
  · rw [Set.ncard_range_of_injective hf]
  · rw [isLayeredSTCut_iff]
    intro w
    obtain ⟨v, -, -, hmem⟩ := bounded_walks_of_layered_walk w
    exact ⟨f (v 0), ⟨v 0, rfl⟩, hmem i₀⟩

/-- **Proposition 5.12 (time-limit upper bound)**: `ca(D, l) ≤ l * h(D, l)` for `l ≥ 1`. -/
theorem stCutNum_le_mul_boundedHuntingNumber {V : Type*} [Finite V] (D : Digraph V) {l : ℕ}
    (hl : 1 ≤ l) :
    stCutNum D l ≤ l * boundedHuntingNumber D l := by
  obtain ⟨W, hW, hR⟩ :=
    (isBoundedWinningStrategy_iff_last hl).mp
      ((boundedHuntingNumber_le_iff D hl (boundedHuntingNumber D l)).mp le_rfl)
  let C : Set (V × Fin l) := {p : V × Fin l | p.1 ∈ W p.2.1}
  have hCcard : C.ncard ≤ l * boundedHuntingNumber D l := by
    classical
    let _ := Fintype.ofFinite V
    let S_i : Fin l → Finset (V × Fin l) := fun i ↦
      Finset.image (fun v ↦ (v, i)) (Set.toFinite (W i.1)).toFinset
    have hC_eq : C = ((Finset.univ : Finset (Fin l)).biUnion S_i : Finset (V × Fin l)) := by
      ext ⟨v, i⟩
      simp [C, S_i]
    rw [hC_eq, Set.ncard_coe_finset]
    calc ((Finset.univ : Finset (Fin l)).biUnion S_i).card
        ≤ ∑ i : Fin l, (S_i i).card := Finset.card_biUnion_le
      _ ≤ ∑ i : Fin l, (Set.toFinite (W i.1)).toFinset.card :=
          Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ = ∑ i : Fin l, (W i.1).ncard := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      _ ≤ ∑ _ : Fin l, boundedHuntingNumber D l :=
          Finset.sum_le_sum fun i _ ↦ (hW i.1 i.2).2
      _ = l * boundedHuntingNumber D l := by
          simp [Finset.card_univ, Fintype.card_fin]
  rw [stCutNum_le_iff D hl]
  refine ⟨C, Set.toFinite _, hCcard, ?_⟩
  rw [isLayeredSTCut_iff]
  intro w
  obtain ⟨v, hv_adj, -, hw_mem⟩ := bounded_walks_of_layered_walk w
  have hex : ∃ t ≤ l - 1, v t ∈ W t := by
    by_contra hnot
    push Not at hnot
    have hwalk : IsFiniteEscapeWalk D Set.univ W (l - 1) v :=
      isFiniteEscapeWalk_iff.mpr ⟨Set.mem_univ _, hnot, fun t ht ↦ hv_adj t (by omega)⟩
    have hne := (rabbitTerritory_nonempty_iff_exists_finiteEscapeWalk D Set.univ W (l - 1)).mpr
      ⟨v, hwalk⟩
    rw [hR] at hne
    exact Set.not_nonempty_empty hne
  obtain ⟨t, ht, hvt⟩ := hex
  let i : Fin l := ⟨t, by omega⟩
  exact ⟨(v t, i), hvt, hw_mem i⟩

/-- **Proposition 5.12**: `h(D, l) ≤ ca(D, l) ≤ min(l, n) * h(D, l)` for every finite
digraph `D` on `n = Nat.card V` vertices and `l ≥ 1`. -/
theorem boundedHuntingNumber_le_stCutNum_le_mul {V : Type*} [Finite V] (D : Digraph V) {l : ℕ}
    (hl : 1 ≤ l) :
    boundedHuntingNumber D l ≤ stCutNum D l ∧
      stCutNum D l ≤ min l (Nat.card V) * boundedHuntingNumber D l := by
  refine ⟨boundedHuntingNumber_le_stCutNum D hl, ?_⟩
  have hmul := stCutNum_le_mul_boundedHuntingNumber D hl
  have hcard := stCutNum_le_card D hl
  by_cases h0 : boundedHuntingNumber D l = 0
  · rw [h0, mul_zero] at hmul ⊢
    exact hmul
  · have hpos : 1 ≤ boundedHuntingNumber D l := Nat.one_le_iff_ne_zero.mpr h0
    have hcard_mul : stCutNum D l ≤ Nat.card V * boundedHuntingNumber D l :=
      hcard.trans (Nat.le_mul_of_pos_right _ hpos)
    rcases le_total l (Nat.card V) with hle | hle
    · simpa [min_eq_left hle] using hmul
    · simpa [min_eq_right hle] using hcard_mul

end Proposition512

section TightnessExamples

/-- At `l = 1`, `ca(D, 1) = |V| = h(D, 1)` for every finite digraph `D`. -/
theorem stCutNum_one {V : Type*} [Finite V] (D : Digraph V) :
    stCutNum D 1 = Nat.card V := by
  refine le_antisymm (stCutNum_le_card D le_rfl) ?_
  calc Nat.card V
      = boundedHuntingNumber D 1 := (boundedHuntingNumber_one D).symm
    _ ≤ stCutNum D 1 := boundedHuntingNumber_le_stCutNum D le_rfl

/-- Concrete separation example (`l = 2` on `K_3`): `h(K_3, 2) = 2 < ca(K_3, 2) = 3 = |V|`. -/
theorem completeGraph_three_two_separation :
    boundedHuntingNumber (⊤ : SimpleGraph (Fin 3)).toDigraph 2 = 2 ∧
      stCutNum (⊤ : SimpleGraph (Fin 3)).toDigraph 2 = 3 := by
  let G : SimpleGraph (Fin 3) := ⊤
  have hh : boundedHuntingNumber G.toDigraph 2 = 2 := by
    refine le_antisymm ?_ ?_
    · rw [boundedHuntingNumber_le_iff G.toDigraph (by decide),
        isBoundedWinningStrategy_iff_last (by decide)]
      let S : Set (Fin 3) := {(0 : Fin 3), (1 : Fin 3)}
      have hScard : S.ncard ≤ 2 := by
        rw [Set.ncard_pair (by decide)]
      refine ⟨fun _ ↦ S, fun _ _ ↦ ⟨Set.toFinite _, hScard⟩, ?_⟩
      refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
      rw [rabbitTerritory_succ, rabbitTerritory_zero] at hx
      rcases hx with ⟨⟨y, ⟨-, hyS⟩, hadj⟩, hxS⟩
      rw [SimpleGraph.toDigraph_adj] at hadj
      fin_cases x <;> fin_cases y <;> simp_all [S, G]
    · calc 2
          = huntingNumber G.toDigraph := by simpa using (huntingNumber_completeGraph (n := 3)
            (by decide)).symm
        _ ≤ boundedHuntingNumber G.toDigraph 2 :=
            huntingNumber_le_boundedHuntingNumber G.toDigraph (by decide)
  have hca : stCutNum G.toDigraph 2 = 3 := by
    refine le_antisymm (by simpa using stCutNum_le_card G.toDigraph (by decide : 1 ≤ 2)) ?_
    let P : Fin 3 → TauCeti.ArrowWalk (layeredDigraph G.toDigraph 2).AdjHom .source .sink :=
      fun i ↦
        ((((TauCeti.ArrowWalk.nil (LayeredVertex.source : LayeredVertex (Fin 3) 2)).cons
          ⟨(layeredDigraph_adj_source_layer G.toDigraph 2 i ⟨0, by decide⟩).mpr rfl⟩).cons
          ⟨(layeredDigraph_adj_layer_layer G.toDigraph 2 i (i + 1)
            ⟨0, by decide⟩ ⟨1, by decide⟩).mpr
            ⟨rfl, (SimpleGraph.toDigraph_adj G i (i + 1)).mpr (by
              fin_cases i <;> decide)⟩⟩).cons
          ⟨(layeredDigraph_adj_layer_sink G.toDigraph 2 (i + 1) ⟨1, by decide⟩).mpr rfl⟩)
    have hdisj : Pairwise fun i j ↦ (P i).InternallyDisjoint (P j) := by
      intro i j hij
      rw [TauCeti.ArrowWalk.internallyDisjoint_def]
      intro v hvi hvj
      have hverts : ∀ k : Fin 3, (P k).vertices =
          [.source, .layer k ⟨0, by decide⟩, .layer (k + 1) ⟨1, by decide⟩, .sink] := fun k ↦ by
        simp [P]
      rw [hverts i] at hvi
      rw [hverts j] at hvj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hvi hvj
      rcases hvi with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · rcases hvj with h | h | h | h
        · cases h
        · exact (hij (LayeredVertex.layer.inj h).1).elim
        · exact absurd (congrArg Fin.val (LayeredVertex.layer.inj h).2) (by decide)
        · cases h
      · rcases hvj with h | h | h | h
        · cases h
        · exact absurd (congrArg Fin.val (LayeredVertex.layer.inj h).2) (by decide)
        · exact (hij (add_right_cancel (LayeredVertex.layer.inj h).1)).elim
        · cases h
      · exact Or.inr rfl
    simpa using stCutNum_le_card_of_not_reachableAvoiding G.toDigraph (by decide : 1 ≤ 2) hdisj
  exact ⟨hh, hca⟩

/-- Tightness of the `l * h(G, l)` upper bound on `P_3` (`pathGraph 3`) at `l = 2`:
`h(P_3, 2) = 1` and `ca(P_3, 2) = 2 = 2 * h(P_3, 2)`. -/
theorem pathGraph_three_two_tightness :
    boundedHuntingNumber (SimpleGraph.pathGraph 3).toDigraph 2 = 1 ∧
      stCutNum (SimpleGraph.pathGraph 3).toDigraph 2 = 2 := by
  let G : SimpleGraph (Fin 3) := SimpleGraph.pathGraph 3
  have hh : boundedHuntingNumber G.toDigraph 2 = 1 := by
    refine le_antisymm ?_ ?_
    · rw [boundedHuntingNumber_le_iff G.toDigraph (by decide),
        isBoundedWinningStrategy_iff_last (by decide)]
      refine ⟨fun _ ↦ {(1 : Fin 3)}, fun _ _ ↦ ⟨Set.toFinite _, by simp⟩, ?_⟩
      refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
      rw [rabbitTerritory_succ, rabbitTerritory_zero] at hx
      rcases hx with ⟨⟨y, ⟨-, hy⟩, hadj⟩, hx1⟩
      rw [SimpleGraph.toDigraph_adj, SimpleGraph.pathGraph_adj] at hadj
      fin_cases x <;> fin_cases y <;> simp_all
    · rw [le_boundedHuntingNumber_iff G.toDigraph (by decide)]
      intro m hm hwin
      rw [isBoundedWinningStrategy_iff] at hwin
      obtain ⟨W, hW, t, ht, hR⟩ := hwin
      obtain rfl : m = 0 := by omega
      have hW_e : ∀ s < 2, W s = ∅ := fun s hs ↦
        (Set.ncard_eq_zero (hs := (hW s hs).1)).mp (Nat.le_zero.mp (hW s hs).2)
      have h0 : (0 : Fin 3) ∈ rabbitTerritory G.toDigraph Set.univ W 0 := by
        simp [hW_e 0 (by decide)]
      have h1 : (1 : Fin 3) ∈ rabbitTerritory G.toDigraph Set.univ W 1 := by
        rw [rabbitTerritory_succ]
        refine ⟨⟨0, h0, (SimpleGraph.toDigraph_adj G 0 1).mpr ?_⟩, ?_⟩
        · simp [G, SimpleGraph.pathGraph_adj]
        · simp [hW_e 1 (by decide)]
      rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
      · rw [hR] at h0; exact h0
      · rw [hR] at h1; exact h1
  have hca : stCutNum G.toDigraph 2 = 2 := by
    refine le_antisymm ?_ ?_
    · calc stCutNum G.toDigraph 2
          ≤ 2 * boundedHuntingNumber G.toDigraph 2 :=
            stCutNum_le_mul_boundedHuntingNumber G.toDigraph (by decide)
        _ = 2 := by rw [hh]
    · let p₀ : TauCeti.ArrowWalk (layeredDigraph G.toDigraph 2).AdjHom .source .sink :=
        ((((TauCeti.ArrowWalk.nil (LayeredVertex.source : LayeredVertex (Fin 3) 2)).cons
          ⟨(layeredDigraph_adj_source_layer G.toDigraph 2 0 ⟨0, by decide⟩).mpr rfl⟩).cons
          ⟨(layeredDigraph_adj_layer_layer G.toDigraph 2 0 1 ⟨0, by decide⟩ ⟨1, by decide⟩).mpr
            ⟨rfl, (SimpleGraph.toDigraph_adj G 0 1).mpr (by
              simp [G, SimpleGraph.pathGraph_adj])⟩⟩).cons
          ⟨(layeredDigraph_adj_layer_sink G.toDigraph 2 1 ⟨1, by decide⟩).mpr rfl⟩)
      let p₁ : TauCeti.ArrowWalk (layeredDigraph G.toDigraph 2).AdjHom .source .sink :=
        ((((TauCeti.ArrowWalk.nil (LayeredVertex.source : LayeredVertex (Fin 3) 2)).cons
          ⟨(layeredDigraph_adj_source_layer G.toDigraph 2 1 ⟨0, by decide⟩).mpr rfl⟩).cons
          ⟨(layeredDigraph_adj_layer_layer G.toDigraph 2 1 2 ⟨0, by decide⟩ ⟨1, by decide⟩).mpr
            ⟨rfl, (SimpleGraph.toDigraph_adj G 1 2).mpr (by
              simp [G, SimpleGraph.pathGraph_adj])⟩⟩).cons
          ⟨(layeredDigraph_adj_layer_sink G.toDigraph 2 2 ⟨1, by decide⟩).mpr rfl⟩)
      let P : Fin 2 → TauCeti.ArrowWalk (layeredDigraph G.toDigraph 2).AdjHom .source .sink
        | 0 => p₀
        | 1 => p₁
      have hdisj : Pairwise fun i j ↦ (P i).InternallyDisjoint (P j) := by
        intro i j hij
        rw [TauCeti.ArrowWalk.internallyDisjoint_def]
        intro v hvi hvj
        have hv₀ : p₀.vertices =
            [.source, .layer 0 ⟨0, by decide⟩, .layer 1 ⟨1, by decide⟩, .sink] := by
          simp [p₀]
        have hv₁ : p₁.vertices =
            [.source, .layer 1 ⟨0, by decide⟩, .layer 2 ⟨1, by decide⟩, .sink] := by
          simp [p₁]
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · rw [hv₀] at hvi; rw [hv₁] at hvj
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hvi hvj
          rcases hvi with rfl | rfl | rfl | rfl <;> rcases hvj with h | h | h | h <;> cases h
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rw [hv₁] at hvi; rw [hv₀] at hvj
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hvi hvj
          rcases hvi with rfl | rfl | rfl | rfl <;> rcases hvj with h | h | h | h <;> cases h
          · exact Or.inl rfl
          · exact Or.inr rfl
        · exact (hij rfl).elim
      simpa using stCutNum_le_card_of_not_reachableAvoiding G.toDigraph (by decide : 1 ≤ 2) hdisj
  exact ⟨hh, hca⟩

end TightnessExamples

end Papers.arxiv_2502_15982

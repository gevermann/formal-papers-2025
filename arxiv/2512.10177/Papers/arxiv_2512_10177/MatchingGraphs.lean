module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Sara Krehbiel, Simon
   MacLean, "Bell coloring graphs: realizability and reconstruction", arXiv:2512.10177 (v1),
   https://arxiv.org/abs/2512.10177. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Papers.arxiv_2512_10177.Defs
import Papers.arxiv_2512_10177.DoubleEdgesAndExamples
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Matching Reconfiguration Graphs and Odd Cycles

This module defines the matching reconfiguration graph `matchingGraph G k` on matchings of size at
least `k`, establishes the isomorphism `matchingGraphBellGraphIso` between `matchingGraph G k` and
`bellGraph Gᶜ (Fintype.card V - k)` for triangle-free graphs `G`, proves the three-way
characterization of adjacency between near-perfect matchings (`nearPerfectMatching_adj_tfae`), and
realizes every odd cycle (`k ≥ 1`) as a Bell coloring graph (`isBellRealizable_odd_cycle`),
proving `matchingGraph (cycleGraph (2 * k + 1)) k ≃g cycleGraph (2 * k + 1)` for `k ≥ 1` and
`bellGraph (cycleGraph (2 * k + 1))ᶜ (k + 1) ≃g cycleGraph (2 * k + 1)` for `k ≥ 2` (together with
the `k = 1` witness `bellGraph (cycleGraph 3)ᶜ 2 ≃g completeGraph (Fin 4)`). All results are proved
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_10177

open SimpleGraph

/-! ### Internal `Sym2` and `Multiset` Helpers -/

private theorem not_isDiag_of_mem_edgeSet {V : Type*} {G : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ G.edgeSet) : ¬ e.IsDiag := by
  induction e using Sym2.ind with | _ x y => exact (G.mem_edgeSet.mp he).ne

private theorem sym2_toFinset_card_of_not_isDiag {V : Type*} [DecidableEq V] {e : Sym2 V}
    (hd : ¬ e.IsDiag) : e.toFinset.card = 2 := by
  induction e using Sym2.ind with | _ x y => rw [Sym2.toFinset_mk_eq, Finset.card_pair hd]

private theorem sym2_eq_of_coe_eq_of_not_isDiag {V : Type*} {e₁ e₂ : Sym2 V}
    (h₁ : ¬ e₁.IsDiag) (h : (e₁ : Set V) = (e₂ : Set V)) : e₁ = e₂ := by
  induction e₁ using Sym2.ind with
  | _ a b => induction e₂ using Sym2.ind with
    | _ c d =>
      have hac : a ∈ ({c, d} : Set V) := by rw [← Sym2.coe_mk, ← h]; simp
      have hbc : b ∈ ({c, d} : Set V) := by rw [← Sym2.coe_mk, ← h]; simp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hac hbc
      rcases hac with rfl | rfl <;> rcases hbc with rfl | rfl
      · exact False.elim (h₁ rfl)
      · rfl
      · exact Sym2.eq_swap
      · exact False.elim (h₁ rfl)

private theorem sym2_map_mem_iff {V W : Type*} {f : V → W} (hf : Function.Injective f)
    (v : V) (e : Sym2 V) : f v ∈ e.map f ↔ v ∈ e := by
  induction e using Sym2.ind with | _ x y => simp [hf.eq_iff]

private theorem matching_mem_edgeSet_exists_adj {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {M : { M : G.Subgraph // M.IsMatching ∧ (k : ℕ∞) ≤ M.edgeSet.encard }}
    {v : V} {e : Sym2 V} (he : e ∈ M.1.edgeSet) (hve : v ∈ e) :
    ∃ w, M.1.Adj v w ∧ e = s(v, w) := by
  induction e using Sym2.ind with
  | _ x y =>
    rcases Sym2.mem_iff.mp hve with rfl | rfl
    · exact ⟨y, Subgraph.mem_edgeSet.mp he, rfl⟩
    · exact ⟨x, (Subgraph.mem_edgeSet.mp he).symm, Sym2.eq_swap⟩

private theorem list_pairwise_disjoint_filter_nonempty_nodup {V : Type*}
    [DecidablePred (Set.Nonempty : Set V → Prop)] :
    ∀ {l : List (Set V)}, l.Pairwise Disjoint → (l.filter (fun s ↦ decide s.Nonempty)).Nodup
  | [], _ => List.nodup_nil
  | a :: l, hp => by
    rw [List.pairwise_cons] at hp; rw [List.filter_cons]
    split_ifs with ha
    · rw [List.nodup_cons]
      exact ⟨fun hm ↦ (of_decide_eq_true ha).ne_empty
          (disjoint_self.mp (hp.1 a (List.mem_of_mem_filter hm))),
        list_pairwise_disjoint_filter_nonempty_nodup hp.2⟩
    · exact list_pairwise_disjoint_filter_nonempty_nodup hp.2

private theorem pairwise_disjoint_filter_nonempty_nodup {V : Type*} {m : Multiset (Set V)}
    [DecidablePred (Set.Nonempty : Set V → Prop)] (hp : m.Pairwise Disjoint) :
    (m.filter Set.Nonempty).Nodup := by
  obtain ⟨l, rfl, hlp⟩ := hp
  rw [Multiset.filter_coe, Multiset.coe_nodup]
  exact list_pairwise_disjoint_filter_nonempty_nodup hlp

private theorem pairwise_disjoint_eraseVertex {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (P : StablePartition G k) (v : V) : (P.eraseVertex v).Pairwise Disjoint := by
  rw [StablePartition.eraseVertex_def]; obtain ⟨l, hl, hlp⟩ := P.pairwise_disjoint
  rw [hl, Multiset.map_coe]
  exact ⟨l.map (· \ {v}), rfl,
    hlp.map (· \ {v}) fun _ _ h ↦ h.mono Set.sdiff_subset Set.sdiff_subset⟩

/-! ### Matchings of Size at Least `k` and Matching Reconfiguration Graphs -/

/-- A matching of `G` of size at least `k`, represented as a matching subgraph `M : G.Subgraph`
whose edge set has extended cardinality at least `k`. -/
abbrev Matching {V : Type*} (G : SimpleGraph V) (k : ℕ) : Type _ :=
  { M : G.Subgraph // M.IsMatching ∧ (k : ℕ∞) ≤ M.edgeSet.encard }

namespace Matching

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

/-- Two matchings in `Matching G k` are equal if their edge sets coincide. -/
theorem ext_edgeSet {M₁ M₂ : Matching G k} (h : M₁.1.edgeSet = M₂.1.edgeSet) : M₁ = M₂ :=
  Subtype.ext (M₁.2.1.injOn_edgeSet M₂.2.1 h)

/-- Equality of matchings in `Matching G k` is equivalent to equality of their edge sets. -/
theorem edgeSet_inj {M₁ M₂ : Matching G k} : M₁.1.edgeSet = M₂.1.edgeSet ↔ M₁ = M₂ :=
  ⟨ext_edgeSet, fun h ↦ h ▸ rfl⟩

/-- Construct a `Matching G k` from a set `E ⊆ G.edgeSet` of pairwise vertex-disjoint edges with
`k ≤ E.encard`. -/
def ofEdgeSet (E : Set (Sym2 V)) (hsub : E ⊆ G.edgeSet)
    (hdisj : ∀ ⦃v : V⦄ ⦃e₁ e₂ : Sym2 V⦄, e₁ ∈ E → v ∈ e₁ → e₂ ∈ E → v ∈ e₂ → e₁ = e₂)
    (hcard : (k : ℕ∞) ≤ E.encard) : Matching G k :=
  let M : G.Subgraph :=
    { verts := ⋃ e ∈ E, (e : Set V)
      Adj := fun u v ↦ s(u, v) ∈ E
      adj_sub := fun h ↦ G.mem_edgeSet.mp (hsub h)
      edge_vert := fun {u _} h ↦ Set.mem_iUnion₂.mpr ⟨_, h, Sym2.mem_mk_left u _⟩
      symm := ⟨fun _ _ h ↦ by simpa [Sym2.eq_swap] using h⟩ }
  have hed : M.edgeSet = E := by ext e; induction e using Sym2.ind with | _ a b => exact Iff.rfl
  ⟨M, fun v hv ↦ by
    obtain ⟨e, he, hve⟩ := Set.mem_iUnion₂.mp hv
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨w, hvw⟩ : ∃ w, s(v, w) ∈ E := (Sym2.mem_iff.mp hve).elim (fun hx ↦ ⟨y, hx ▸ he⟩)
        (fun hy ↦ ⟨x, by simpa [Sym2.eq_swap, hy] using he⟩)
      refine ⟨w, hvw, fun w' hvw' ↦ ?_⟩
      have hne : v ≠ w := (G.mem_edgeSet.mp (hsub hvw)).ne
      exact (Sym2.eq_iff.mp (hdisj hvw' (Sym2.mem_mk_left v w') hvw
        (Sym2.mem_mk_left v w))).elim (fun h ↦ h.2) (fun h ↦ False.elim (hne h.1)),
    hed.symm ▸ hcard⟩

/-- The edge set of `Matching.ofEdgeSet E ...` equals `E`. -/
@[simp]
theorem edgeSet_ofEdgeSet (E : Set (Sym2 V)) (hsub : E ⊆ G.edgeSet)
    (hdisj : ∀ ⦃v : V⦄ ⦃e₁ e₂ : Sym2 V⦄, e₁ ∈ E → v ∈ e₁ → e₂ ∈ E → v ∈ e₂ → e₁ = e₂)
    (hcard : (k : ℕ∞) ≤ E.encard) :
    (ofEdgeSet E hsub hdisj hcard).1.edgeSet = E := by
  ext e; induction e using Sym2.ind with | _ a b => exact Iff.rfl

/-- The vertex set of `Matching.ofEdgeSet E ...` is the union of the edges in `E`. -/
@[simp]
theorem verts_ofEdgeSet (E : Set (Sym2 V)) (hsub : E ⊆ G.edgeSet)
    (hdisj : ∀ ⦃v : V⦄ ⦃e₁ e₂ : Sym2 V⦄, e₁ ∈ E → v ∈ e₁ → e₂ ∈ E → v ∈ e₂ → e₁ = e₂)
    (hcard : (k : ℕ∞) ≤ E.encard) :
    (ofEdgeSet E hsub hdisj hcard).1.verts = ⋃ e ∈ E, (e : Set V) := by rfl

/-- Construct a `Matching G k` from a `Finset (Sym2 V)` of pairwise vertex-disjoint edges of `G`
of cardinality at least `k`. -/
def ofEdgeFinset (E : Finset (Sym2 V)) (hsub : ∀ e ∈ E, e ∈ G.edgeSet)
    (hdisj : ∀ ⦃v : V⦄ ⦃e₁ e₂ : Sym2 V⦄, e₁ ∈ E → v ∈ e₁ → e₂ ∈ E → v ∈ e₂ → e₁ = e₂)
    (hcard : k ≤ E.card) : Matching G k :=
  ofEdgeSet (E : Set (Sym2 V)) (fun _ he ↦ hsub _ he)
    (fun _ _ _ h₁ hv₁ h₂ hv₂ ↦ hdisj h₁ hv₁ h₂ hv₂)
    (by rw [Set.encard_coe_eq_coe_finsetCard]; exact Nat.cast_le.mpr hcard)

/-- The edge set of `Matching.ofEdgeFinset E ...` equals `(E : Set (Sym2 V))`. -/
@[simp]
theorem edgeSet_ofEdgeFinset (E : Finset (Sym2 V)) (hsub : ∀ e ∈ E, e ∈ G.edgeSet)
    (hdisj : ∀ ⦃v : V⦄ ⦃e₁ e₂ : Sym2 V⦄, e₁ ∈ E → v ∈ e₁ → e₂ ∈ E → v ∈ e₂ → e₁ = e₂)
    (hcard : k ≤ E.card) :
    (ofEdgeFinset E hsub hdisj hcard).1.edgeSet = (E : Set (Sym2 V)) :=
  edgeSet_ofEdgeSet (E : Set (Sym2 V)) _ _ _

/-- On a finite vertex type `V`, `Matching G k` is finite. -/
instance instFiniteMatching [Finite V] (G : SimpleGraph V) (k : ℕ) : Finite (Matching G k) :=
  Finite.of_injective (fun M : Matching G k ↦ M.1.edgeSet) fun _ _ h ↦ ext_edgeSet h

/-- The matched vertices of `M` equal the `biUnion` of `Sym2.toFinset` over `M.1.edgeSet`. -/
private theorem verts_finset_eq_biUnion [Finite V] [DecidableEq V] (M : Matching G k) :
    (Set.toFinite M.1.verts).toFinset =
      (Set.toFinite M.1.edgeSet).toFinset.biUnion Sym2.toFinset := by
  ext v; simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, Sym2.mem_toFinset]
  rw [M.2.1.verts_eq_biUnion_edgeSet, Set.mem_iUnion₂]
  simp only [SetLike.mem_coe, exists_prop]

/-- In any matching `M`, the number of matched vertices is twice the number of matching edges. -/
theorem verts_ncard [Finite V] (M : Matching G k) :
    M.1.verts.ncard = 2 * M.1.edgeSet.ncard := by
  classical
  have hv : M.1.verts.ncard = (Set.toFinite M.1.verts).toFinset.card := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have he : M.1.edgeSet.ncard = (Set.toFinite M.1.edgeSet).toFinset.card := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  rw [hv, he, verts_finset_eq_biUnion, Finset.card_biUnion]
  · calc ∑ e ∈ (Set.toFinite M.1.edgeSet).toFinset, e.toFinset.card
        = ∑ _e ∈ (Set.toFinite M.1.edgeSet).toFinset, 2 := Finset.sum_congr rfl fun e he ↦
            sym2_toFinset_card_of_not_isDiag
              (not_isDiag_of_mem_edgeSet (M.1.edgeSet_subset ((Set.toFinite _).mem_toFinset.mp he)))
      _ = 2 * (Set.toFinite M.1.edgeSet).toFinset.card := by simp [mul_comm]
  · intro e₁ he₁ e₂ he₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [Sym2.mem_toFinset] at hv₁ hv₂
    obtain ⟨w₁, hw₁, rfl⟩ :=
      matching_mem_edgeSet_exists_adj ((Set.toFinite M.1.edgeSet).mem_toFinset.mp he₁) hv₁
    obtain ⟨w₂, hw₂, rfl⟩ :=
      matching_mem_edgeSet_exists_adj ((Set.toFinite M.1.edgeSet).mem_toFinset.mp he₂) hv₂
    exact hne (by rw [M.2.1.eq_of_adj_left hw₁ hw₂])

/-- Any matching `M : Matching G k` on a finite graph has at least `k` edges. -/
theorem le_ncard_edgeSet [Finite V] (M : Matching G k) : k ≤ M.1.edgeSet.ncard := by
  have hfin : M.1.edgeSet.Finite := Set.toFinite _
  have h := M.2.2; rwa [← hfin.cast_ncard_eq, Nat.cast_le] at h

/-- Twice the number of edges in `M : Matching G k` is at most `Fintype.card V`. -/
theorem two_mul_ncard_edgeSet_le [Fintype V] (M : Matching G k) :
    2 * M.1.edgeSet.ncard ≤ Fintype.card V := by
  rw [← verts_ncard, ← Nat.card_eq_fintype_card]
  exact (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp)

/-- Transport a matching along a graph isomorphism `e : G₁ ≃g G₂`. -/
def congr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (k : ℕ) : Matching G₁ k ≃ Matching G₂ k where
  toFun M := ⟨M.1.map e.toHom, (Subgraph.Iso.isMatching_map e).mpr M.2.1, by
    rw [Subgraph.edgeSet_map]
    change (k : ℕ∞) ≤ (Sym2.map (e : V₁ → V₂) '' M.1.edgeSet).encard
    rw [(Sym2.map.injective e.injective).encard_image]; exact M.2.2⟩
  invFun N := ⟨N.1.map e.symm.toHom, (Subgraph.Iso.isMatching_map e.symm).mpr N.2.1, by
    rw [Subgraph.edgeSet_map]
    change (k : ℕ∞) ≤ (Sym2.map (e.symm : V₂ → V₁) '' N.1.edgeSet).encard
    rw [(Sym2.map.injective e.symm.injective).encard_image]; exact N.2.2⟩
  left_inv M := Subtype.ext (by
    dsimp only; rw [← Subgraph.map_comp]
    have h : e.symm.toHom.comp e.toHom = Hom.id := by ext v; exact e.symm_apply_apply v
    rw [h, Subgraph.map_id])
  right_inv N := Subtype.ext (by
    dsimp only; rw [← Subgraph.map_comp]
    have h : e.toHom.comp e.symm.toHom = Hom.id := by ext v; exact e.apply_symm_apply v
    rw [h, Subgraph.map_id])

/-- Underlying subgraph of `Matching.congr e k M`. -/
@[simp]
theorem val_congr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (k : ℕ) (M : Matching G₁ k) : (congr e k M).1 = M.1.map e.toHom := by rfl

/-- Edge set of `Matching.congr e k M`. -/
theorem edgeSet_congr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (k : ℕ) (M : Matching G₁ k) :
    (congr e k M).1.edgeSet = Sym2.map e '' M.1.edgeSet := Subgraph.edgeSet_map e.toHom M.1

/-- Symmetry of `Matching.congr`. -/
@[simp]
theorem congr_symm {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (k : ℕ) : (congr e k).symm = congr e.symm k := by rfl

/-- Identity law for `Matching.congr`. -/
@[simp]
theorem congr_refl (G : SimpleGraph V) (k : ℕ) :
    congr (Iso.refl : G ≃g G) k = Equiv.refl (Matching G k) := by
  ext M : 1; exact Subtype.ext (by change M.1.map Hom.id = M.1; exact Subgraph.map_id M.1)

/-- Composition law for `Matching.congr`. -/
theorem congr_trans {V₁ V₂ V₃ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {G₃ : SimpleGraph V₃} (e₁ : G₁ ≃g G₂) (e₂ : G₂ ≃g G₃) (k : ℕ) :
    (congr e₁ k).trans (congr e₂ k) = congr (e₁.trans e₂) k := by
  ext M : 1; exact Subtype.ext ((M.1.map_comp e₁.toHom e₂.toHom).symm)

/-- Deletion of a vertex `v` from `G⟨M⟩` agrees for two subgraphs iff their edge sets avoiding
`v` coincide. -/
theorem induce_compl_eq_iff {M₁ M₂ : G.Subgraph} {v : V} :
    M₁.spanningCoe.induce ({v}ᶜ : Set V) = M₂.spanningCoe.induce ({v}ᶜ : Set V) ↔
      {e ∈ M₁.edgeSet | v ∉ e} = {e ∈ M₂.edgeSet | v ∉ e} := by
  constructor
  · intro h; ext e; induction e using Sym2.ind with
    | _ a b =>
      simp only [Set.mem_ofPred_eq, Subgraph.mem_edgeSet]
      refine ⟨fun ⟨hadj, hnot⟩ ↦ ?_, fun ⟨hadj, hnot⟩ ↦ ?_⟩
      · have h1 : (M₁.spanningCoe.induce ({v}ᶜ : Set V)).Adj
            ⟨a, fun hEq ↦ hnot (hEq ▸ Sym2.mem_mk_left a b)⟩
            ⟨b, fun hEq ↦ hnot (hEq ▸ Sym2.mem_mk_right a b)⟩ := hadj
        have h2 : (M₂.spanningCoe.induce ({v}ᶜ : Set V)).Adj
            ⟨a, fun hEq ↦ hnot (hEq ▸ Sym2.mem_mk_left a b)⟩
            ⟨b, fun hEq ↦ hnot (hEq ▸ Sym2.mem_mk_right a b)⟩ := h ▸ h1
        exact ⟨h2, hnot⟩
      · have h2 : (M₂.spanningCoe.induce ({v}ᶜ : Set V)).Adj
            ⟨a, fun hEq ↦ hnot (hEq ▸ Sym2.mem_mk_left a b)⟩
            ⟨b, fun hEq ↦ hnot (hEq ▸ Sym2.mem_mk_right a b)⟩ := hadj
        have h1 : (M₁.spanningCoe.induce ({v}ᶜ : Set V)).Adj
            ⟨a, fun hEq ↦ hnot (hEq ▸ Sym2.mem_mk_left a b)⟩
            ⟨b, fun hEq ↦ hnot (hEq ▸ Sym2.mem_mk_right a b)⟩ := h.symm ▸ h2
        exact ⟨h1, hnot⟩
  · intro h; ext ⟨a, ha⟩ ⟨b, hb⟩
    have ha' : a ≠ v := ha; have hb' : b ≠ v := hb
    have hnot : v ∉ s(a, b) := fun hm ↦
      (Sym2.mem_iff.mp hm).elim (fun h1 ↦ ha' h1.symm) (fun h2 ↦ hb' h2.symm)
    have heq : (s(a, b) ∈ {e ∈ M₁.edgeSet | v ∉ e}) ↔
        (s(a, b) ∈ {e ∈ M₂.edgeSet | v ∉ e}) := by rw [h]
    simpa [induce_adj, Subgraph.spanningCoe_adj, Subgraph.mem_edgeSet, hnot] using heq

end Matching

/-- Responsible-vertex adjacency `M₁ ~_v M₂` in the matching reconfiguration graph: `M₁` and `M₂`
are distinct matchings of `G` with size at least `k` satisfying `G⟨M₁⟩ - v = G⟨M₂⟩ - v`. -/
def MatchingAdjAt {V : Type*} (G : SimpleGraph V) (k : ℕ) (v : V)
    (M₁ M₂ : Matching G k) : Prop :=
  M₁ ≠ M₂ ∧ M₁.1.spanningCoe.induce ({v}ᶜ : Set V) = M₂.1.spanningCoe.induce ({v}ᶜ : Set V)

/-- Unfolded propositional equality for `MatchingAdjAt`. -/
theorem matchingAdjAt_def {V : Type*} (G : SimpleGraph V) (k : ℕ) (v : V)
    (M₁ M₂ : Matching G k) :
    MatchingAdjAt G k v M₁ M₂ =
      (M₁ ≠ M₂ ∧
        M₁.1.spanningCoe.induce ({v}ᶜ : Set V) = M₂.1.spanningCoe.induce ({v}ᶜ : Set V)) := by
  rfl

/-- Characterization of `MatchingAdjAt G k v M₁ M₂`. -/
@[simp, grind =]
theorem matchingAdjAt_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} {v : V}
    {M₁ M₂ : Matching G k} :
    MatchingAdjAt G k v M₁ M₂ ↔
      M₁ ≠ M₂ ∧
        M₁.1.spanningCoe.induce ({v}ᶜ : Set V) = M₂.1.spanningCoe.induce ({v}ᶜ : Set V) :=
  Iff.rfl

/-- Edge-set characterization of `MatchingAdjAt G k v M₁ M₂`. -/
theorem matchingAdjAt_iff_edgeSet {V : Type*} {G : SimpleGraph V} {k : ℕ} {v : V}
    {M₁ M₂ : Matching G k} :
    MatchingAdjAt G k v M₁ M₂ ↔
      M₁ ≠ M₂ ∧ {e ∈ M₁.1.edgeSet | v ∉ e} = {e ∈ M₂.1.edgeSet | v ∉ e} := by
  rw [matchingAdjAt_iff, Matching.induce_compl_eq_iff]

/-- Distinctness of matchings related by `MatchingAdjAt`. -/
theorem MatchingAdjAt.ne {V : Type*} {G : SimpleGraph V} {k : ℕ} {v : V}
    {M₁ M₂ : Matching G k} (h : MatchingAdjAt G k v M₁ M₂) : M₁ ≠ M₂ := h.1

/-- Symmetry of `MatchingAdjAt`. -/
@[symm]
theorem MatchingAdjAt.symm {V : Type*} {G : SimpleGraph V} {k : ℕ} {v : V}
    {M₁ M₂ : Matching G k} (h : MatchingAdjAt G k v M₁ M₂) : MatchingAdjAt G k v M₂ M₁ :=
  ⟨h.1.symm, h.2.symm⟩

/-- Commutativity of `MatchingAdjAt`. -/
theorem matchingAdjAt_comm {V : Type*} {G : SimpleGraph V} {k : ℕ} {v : V}
    {M₁ M₂ : Matching G k} : MatchingAdjAt G k v M₁ M₂ ↔ MatchingAdjAt G k v M₂ M₁ :=
  ⟨MatchingAdjAt.symm, MatchingAdjAt.symm⟩

/-- Irreflexivity of `MatchingAdjAt`. -/
theorem not_matchingAdjAt_self {V : Type*} {G : SimpleGraph V} {k : ℕ} (v : V)
    (M : Matching G k) : ¬ MatchingAdjAt G k v M M := fun h ↦ h.1 rfl

/-- Invariance of `MatchingAdjAt` under `Matching.congr`. -/
theorem matchingAdjAt_congr_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (k : ℕ) (v : V₁) (M₁ M₂ : Matching G₁ k) :
    MatchingAdjAt G₂ k (e v) (Matching.congr e k M₁) (Matching.congr e k M₂) ↔
      MatchingAdjAt G₁ k v M₁ M₂ := by
  rw [matchingAdjAt_iff_edgeSet, matchingAdjAt_iff_edgeSet, (Matching.congr e k).injective.ne_iff]
  refine and_congr_right fun _ ↦ ?_
  have himg : ∀ M : Matching G₁ k,
      {f ∈ (Matching.congr e k M).1.edgeSet | e v ∉ f} =
        Sym2.map e '' {f ∈ M.1.edgeSet | v ∉ f} := fun M ↦ by
    ext f; simp only [Matching.edgeSet_congr, Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun ⟨⟨f₀, hf₀, hf⟩, hv⟩ ↦
        ⟨f₀, ⟨hf₀, fun h ↦ hv (hf ▸ (sym2_map_mem_iff e.injective v f₀).mpr h)⟩, hf⟩,
      fun ⟨f₀, ⟨hf₀, hv⟩, hf⟩ ↦
        ⟨⟨f₀, hf₀, hf⟩, fun h ↦ hv ((sym2_map_mem_iff e.injective v f₀).mp (hf.symm ▸ h))⟩⟩
  rw [himg M₁, himg M₂]
  exact (Set.image_injective.mpr (Sym2.map.injective e.injective)).eq_iff

/-- The matching reconfiguration graph `M_k(G)`, whose vertices are matchings of `G` of size at
least `k` and whose edges join distinct matchings agreeing upon deleting some vertex `v`. -/
def matchingGraph {V : Type*} (G : SimpleGraph V) (k : ℕ) : SimpleGraph (Matching G k) where
  Adj M₁ M₂ := ∃ v : V, MatchingAdjAt G k v M₁ M₂
  symm := ⟨fun _ _ ⟨v, hv⟩ ↦ ⟨v, hv.symm⟩⟩
  loopless := ⟨fun M ⟨v, hv⟩ ↦ not_matchingAdjAt_self v M hv⟩

/-- Unfolded definition of `matchingGraph`. -/
theorem matchingGraph_def {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    matchingGraph G k =
      { Adj := fun M₁ M₂ ↦ ∃ v : V, MatchingAdjAt G k v M₁ M₂
        symm := ⟨fun _ _ ⟨v, hv⟩ ↦ ⟨v, hv.symm⟩⟩
        loopless := ⟨fun M ⟨v, hv⟩ ↦ not_matchingAdjAt_self v M hv⟩ } := by rfl

/-- Adjacency in `matchingGraph G k` holds iff some vertex `v : V` realizes `MatchingAdjAt`. -/
@[simp, grind =]
theorem matchingGraph_adj {V : Type*} {G : SimpleGraph V} {k : ℕ} {M₁ M₂ : Matching G k} :
    (matchingGraph G k).Adj M₁ M₂ ↔ ∃ v : V, MatchingAdjAt G k v M₁ M₂ := Iff.rfl

/-- Any `MatchingAdjAt` relation witnesses adjacency in `matchingGraph G k`. -/
theorem MatchingAdjAt.adj {V : Type*} {G : SimpleGraph V} {k : ℕ} {v : V}
    {M₁ M₂ : Matching G k} (h : MatchingAdjAt G k v M₁ M₂) :
    (matchingGraph G k).Adj M₁ M₂ := ⟨v, h⟩

/-- Isomorphic base graphs induce isomorphic matching reconfiguration graphs. -/
def matchingGraphCongr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (k : ℕ) : matchingGraph G₁ k ≃g matchingGraph G₂ k where
  toEquiv := Matching.congr e k
  map_rel_iff' {M₁ M₂} := by
    simp only [matchingGraph_adj]
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨e.symm w,
        (matchingAdjAt_congr_iff e k (e.symm w) M₁ M₂).mp (by simpa using hw)⟩,
      fun ⟨v, hv⟩ ↦ ⟨e v, (matchingAdjAt_congr_iff e k v M₁ M₂).mpr hv⟩⟩

/-- Vertex action of `matchingGraphCongr`. -/
@[simp]
theorem matchingGraphCongr_apply {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (k : ℕ) (M : Matching G₁ k) :
    matchingGraphCongr e k M = Matching.congr e k M := by rfl

/-- Symmetry of `matchingGraphCongr`. -/
@[simp]
theorem matchingGraphCongr_symm {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (k : ℕ) :
    (matchingGraphCongr e k).symm = matchingGraphCongr e.symm k := by rfl

/-- Identity law for `matchingGraphCongr`. -/
@[simp]
theorem matchingGraphCongr_refl {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    matchingGraphCongr (Iso.refl : G ≃g G) k = Iso.refl := by ext M : 1; simp

/-- Composition law for `matchingGraphCongr`. -/
theorem matchingGraphCongr_trans {V₁ V₂ V₃ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {G₃ : SimpleGraph V₃} (e₁ : G₁ ≃g G₂) (e₂ : G₂ ≃g G₃) (k : ℕ) :
    (matchingGraphCongr e₁ k).trans (matchingGraphCongr e₂ k) =
      matchingGraphCongr (e₁.trans e₂) k := by
  ext M : 1; exact Equiv.ext_iff.mp (Matching.congr_trans e₁ e₂ k) M

/-! ### Matching Graphs as Bell Coloring Graphs (`prop:matchings`) -/

private noncomputable def matchingToPartitionList {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (M : Matching G k) : List (Set V) :=
  let E := (Set.toFinite M.1.edgeSet).toFinset.toList
  let S := (Set.toFinite {v : V | v ∉ M.1.verts}).toFinset.toList
  E.map (fun e : Sym2 V ↦ (e : Set V)) ++
    S.map (fun v : V ↦ ({v} : Set V)) ++
    List.replicate (M.1.edgeSet.ncard - k) ∅

private theorem mem_matchingToPartitionList_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (M : Matching G k) (s : Set V) :
    s ∈ (matchingToPartitionList M : Multiset (Set V)) ↔
      (∃ e ∈ M.1.edgeSet, (e : Set V) = s) ∨
        (∃ v, v ∉ M.1.verts ∧ ({v} : Set V) = s) ∨
        (0 < M.1.edgeSet.ncard - k ∧ s = ∅) := by
  simp only [matchingToPartitionList, Multiset.mem_coe, List.mem_append, List.mem_map,
    Finset.mem_toList, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, List.mem_replicate,
    Nat.ne_zero_iff_zero_lt, or_assoc]

private noncomputable def matchingToPartition {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (hk : k ≤ Fintype.card V) (M : Matching G k) :
    StablePartition Gᶜ (Fintype.card V - k) where
  parts := matchingToPartitionList M
  card_parts := by
    classical
    have hE : (Set.toFinite M.1.edgeSet).toFinset.card = M.1.edgeSet.ncard := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    have hV : (Set.toFinite M.1.verts).toFinset.card = M.1.verts.ncard := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    have hS : (Set.toFinite {v : V | v ∉ M.1.verts}).toFinset.card =
        Fintype.card V - M.1.verts.ncard := by
      have hc : (Set.toFinite {v : V | v ∉ M.1.verts}).toFinset =
          Finset.univ \ (Set.toFinite M.1.verts).toFinset := by
        ext v; simp
      rw [hc, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hV]
    have hv := M.verts_ncard; have hle := M.two_mul_ncard_edgeSet_le
    have hk' := M.le_ncard_edgeSet
    simp only [matchingToPartitionList, Multiset.coe_card, List.length_append, List.length_map,
      Finset.length_toList, List.length_replicate, hE, hS, hv]
    omega
  pairwise_disjoint := by
    refine ⟨matchingToPartitionList M, rfl, ?_⟩
    rw [matchingToPartitionList, List.pairwise_append, List.pairwise_append]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [List.pairwise_map]
      refine (Set.toFinite M.1.edgeSet).toFinset.nodup_toList.pairwise_of_forall_ne
        fun e₁ h₁ e₂ h₂ hne ↦ ?_
      rw [Set.disjoint_left]; intro v hv₁ hv₂
      have he₁ : e₁ ∈ M.1.edgeSet := (Set.toFinite _).mem_toFinset.mp (Finset.mem_toList.mp h₁)
      have he₂ : e₂ ∈ M.1.edgeSet := (Set.toFinite _).mem_toFinset.mp (Finset.mem_toList.mp h₂)
      obtain ⟨w₁, hw₁, rfl⟩ := matching_mem_edgeSet_exists_adj he₁ hv₁
      obtain ⟨w₂, hw₂, rfl⟩ := matching_mem_edgeSet_exists_adj he₂ hv₂
      exact hne (by rw [M.2.1.eq_of_adj_left hw₁ hw₂])
    · rw [List.pairwise_map]
      exact (Set.toFinite {v : V | v ∉ M.1.verts}).toFinset.nodup_toList.pairwise_of_forall_ne
        fun _ _ _ _ hab ↦ Set.disjoint_singleton.mpr hab
    · intro s hs t ht
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
      rw [Set.disjoint_singleton_right]
      exact fun hve ↦ ((Set.toFinite _).mem_toFinset.mp (Finset.mem_toList.mp hv))
        (M.1.mem_verts_of_mem_edge ((Set.toFinite _).mem_toFinset.mp (Finset.mem_toList.mp he))
          hve)
    · rw [List.pairwise_replicate]; right
      change Disjoint (⊥ : Set V) ⊥; exact disjoint_bot_left
    · intro a _ _ hb; rw [(List.mem_replicate.mp hb).2]
      change Disjoint a (⊥ : Set V); exact disjoint_bot_right
  exists_mem v := by
    by_cases hv : v ∈ M.1.verts
    · obtain ⟨e, he, hve⟩ := Set.mem_iUnion₂.mp (M.2.1.verts_eq_biUnion_edgeSet ▸ hv)
      exact ⟨(e : Set V), (mem_matchingToPartitionList_iff M _).mpr (Or.inl ⟨e, he, rfl⟩), hve⟩
    · exact ⟨{v}, (mem_matchingToPartitionList_iff M _).mpr (Or.inr (Or.inl ⟨v, hv, rfl⟩)), rfl⟩
  isIndepSet_of_mem {s} hs := by
    rcases (mem_matchingToPartitionList_iff M s).mp hs with
      ⟨e, he, rfl⟩ | ⟨v, _, rfl⟩ | ⟨_, rfl⟩
    · induction e using Sym2.ind with
      | _ a b =>
        have hadj : G.Adj a b := M.1.adj_sub (Subgraph.mem_edgeSet.mp he)
        intro x hx y hy hxy hcompl
        simp only [Sym2.coe_mk, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact hxy rfl
        · exact hcompl.2 hadj
        · exact hcompl.2 hadj.symm
        · exact hxy rfl
    · exact Set.pairwise_singleton _ _
    · exact Set.pairwise_empty _

private theorem parts_matchingToPartition {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (hk : k ≤ Fintype.card V) (M : Matching G k) :
    (matchingToPartition hk M).parts = matchingToPartitionList M := by rfl

private theorem mem_parts_matchingToPartition_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (hk : k ≤ Fintype.card V) (M : Matching G k) (s : Set V) :
    s ∈ (matchingToPartition hk M).parts ↔
      (∃ e ∈ M.1.edgeSet, (e : Set V) = s) ∨
        (∃ v, v ∉ M.1.verts ∧ ({v} : Set V) = s) ∨
        (0 < M.1.edgeSet.ncard - k ∧ s = ∅) := by
  rw [parts_matchingToPartition]; exact mem_matchingToPartitionList_iff M s

private theorem mem_partOf_matchingToPartition_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (hk : k ≤ Fintype.card V) (M : Matching G k) (u x : V) :
    x ∈ (matchingToPartition hk M).partOf u ↔ x = u ∨ s(u, x) ∈ M.1.edgeSet := by
  by_cases hu : u ∈ M.1.verts
  · obtain ⟨w, hwu⟩ := M.2.1 hu
    have he : (s(u, w) : Set V) ∈ (matchingToPartition hk M).parts :=
      (mem_parts_matchingToPartition_iff hk M _).mpr (Or.inl ⟨s(u, w), hwu.1, rfl⟩)
    rw [StablePartition.partOf_eq_of_mem _ he (Sym2.mem_mk_left u w)]
    refine ⟨fun hx ↦ (Sym2.mem_iff.mp hx).elim Or.inl fun h ↦ Or.inr (h ▸ hwu.1), ?_⟩
    rintro (hx_eq | hux)
    · rw [hx_eq]; exact Sym2.mem_mk_left u w
    · rw [M.2.1.eq_of_adj_left (Subgraph.mem_edgeSet.mp hux) hwu.1]; exact Sym2.mem_mk_right u w
  · have he : ({u} : Set V) ∈ (matchingToPartition hk M).parts :=
      (mem_parts_matchingToPartition_iff hk M _).mpr (Or.inr (Or.inl ⟨u, hu, rfl⟩))
    rw [StablePartition.partOf_eq_of_mem _ he rfl, Set.mem_singleton_iff]
    exact ⟨Or.inl, fun h ↦ h.elim id fun hc ↦ False.elim (hu (M.1.edge_vert hc))⟩

private theorem card_ncard_le_two_of_triangleFree {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.CliqueFree 3) {s : Set V} (hs : Gᶜ.IsIndepSet s) :
    s.ncard ≤ 2 := by
  classical
  have hsfin := Set.toFinite s
  have hnc : s.ncard = hsfin.toFinset.card := by
    rw [← Set.ncard_coe_finset, hsfin.coe_toFinset]
  by_contra hlt
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (show 3 ≤ hsfin.toFinset.card by omega)
  refine hG t ⟨?_, ht⟩
  intro x hx y hy hxy
  by_contra hadj
  exact hs (hsfin.mem_toFinset.mp (hts hx)) (hsfin.mem_toFinset.mp (hts hy)) hxy ⟨hxy, hadj⟩

private theorem partition_edgeSet_card_ge {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.CliqueFree 3) {k : ℕ} (hk : k ≤ Fintype.card V)
    (P : StablePartition Gᶜ (Fintype.card V - k)) :
    (k : ℕ∞) ≤ {e : Sym2 V | ¬ e.IsDiag ∧ (e : Set V) ∈ P.parts}.encard := by
  classical
  let E : Finset (Sym2 V) := Finset.univ.filter fun e ↦ ¬ e.IsDiag ∧ (e : Set V) ∈ P.parts
  have hE : (E : Set (Sym2 V)) = {e : Sym2 V | ¬ e.IsDiag ∧ (e : Set V) ∈ P.parts} := by
    ext e; simp [E]
  rw [← hE, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
  let F : Finset (Set V) := (P.parts.filter Set.Nonempty).toFinset
  let toFin : Set V → Finset V := fun s ↦ (Set.toFinite s).toFinset
  have hmem_toFin : ∀ {s : Set V} {v : V}, v ∈ toFin s ↔ v ∈ s := fun {s v} ↦ by
    simp [toFin]
  have hcard_toFin : ∀ s : Set V, (toFin s).card = s.ncard := fun s ↦ by
    rw [← Set.ncard_coe_finset]; simp [toFin]
  have hF_card_le : F.card ≤ Fintype.card V - k := calc
    F.card = (P.parts.filter Set.Nonempty).card :=
      Multiset.toFinset_card_of_nodup (pairwise_disjoint_filter_nonempty_nodup P.pairwise_disjoint)
    _ ≤ P.parts.card := Multiset.card_le_card (Multiset.filter_le _ _)
    _ = Fintype.card V - k := P.card_parts
  have hF_cov : F.biUnion toFin = Finset.univ := by
    ext v; simp only [Finset.mem_biUnion, Multiset.mem_toFinset, Multiset.mem_filter,
      hmem_toFin, Finset.mem_univ, iff_true, F]
    exact ⟨P.partOf v, ⟨P.partOf_mem v, P.partOf_nonempty v⟩, P.mem_partOf_self v⟩
  have hF_disj : (F : Set (Set V)).PairwiseDisjoint toFin := fun s hs t ht hne ↦
    Finset.disjoint_left.mpr fun v hvs hvt ↦ Set.disjoint_left.mp
      (P.disjoint_of_mem_of_ne (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hs)).1
        (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp ht)).1 hne)
      (hmem_toFin.mp hvs) (hmem_toFin.mp hvt)
  have hV_sum : Fintype.card V = ∑ s ∈ F, (toFin s).card := by
    rw [← Finset.card_univ, ← hF_cov, Finset.card_biUnion hF_disj]
  let F₂ := F.filter (fun s : Set V ↦ (toFin s).card = 2)
  let F₁ := F.filter (fun s : Set V ↦ (toFin s).card = 1)
  have hF_bound : ∀ s ∈ F, (toFin s).card = 1 ∨ (toFin s).card = 2 := fun s hs ↦ by
    have hm := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hs)
    have hpos := Finset.card_pos.mpr (let ⟨v, hv⟩ := hm.2; ⟨v, hmem_toFin.mpr hv⟩)
    have hle := card_ncard_le_two_of_triangleFree hG (P.isIndepSet_of_mem hm.1)
    rw [← hcard_toFin] at hle
    omega
  have hF_part : F = F₂ ∪ F₁ := by
    ext s; simp only [Finset.mem_union, Finset.mem_filter, F₂, F₁]
    exact ⟨fun hs ↦ (hF_bound s hs).elim (fun h1 ↦ Or.inr ⟨hs, h1⟩) (fun h2 ↦ Or.inl ⟨hs, h2⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hF_disj12 : Disjoint F₂ F₁ := Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ by
    have h2 := (Finset.mem_filter.mp hs₁).2; have h1 := (Finset.mem_filter.mp hs₂).2; omega
  have hF_card : F.card = F₂.card + F₁.card := by
    rw [hF_part, Finset.card_union_of_disjoint hF_disj12]
  have hV_eq : Fintype.card V = 2 * F₂.card + F₁.card := by
    rw [hV_sum, hF_part, Finset.sum_union hF_disj12,
      Finset.sum_congr rfl (fun s hs ↦ (Finset.mem_filter.mp hs).2),
      Finset.sum_congr rfl (fun s hs ↦ (Finset.mem_filter.mp hs).2)]
    dsimp only [F₂, F₁]
    simp [mul_comm]
  have hE_eq : E.card = F₂.card := by
    refine Finset.card_bij (fun e _ ↦ (e : Set V)) ?_ ?_ ?_
    · intro e he; obtain ⟨hd, hep⟩ := (Finset.mem_filter.mp he).2
      refine Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hep, ?_⟩),
        ?_⟩
      · induction e using Sym2.ind with | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩
      · induction e using Sym2.ind with
        | _ a b =>
          have hs : toFin (s(a, b) : Set V) = {a, b} := by
            ext x; simp [toFin, Sym2.coe_mk]
          rw [hs, Finset.card_pair hd]
    · intro e₁ he₁ _ _ heq
      exact sym2_eq_of_coe_eq_of_not_isDiag (Finset.mem_filter.mp he₁).2.1 heq
    · intro s hs; obtain ⟨hsF, hscard⟩ := Finset.mem_filter.mp hs
      have hsP : s ∈ P.parts := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hsF)).1
      obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp hscard
      have hcoe : (s(a, b) : Set V) = s := by
        ext x; have hx : x ∈ toFin s ↔ x ∈ ({a, b} : Finset V) := by rw [hset]
        simpa [hmem_toFin, Sym2.coe_mk] using hx.symm
      exact ⟨s(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hcoe ▸ hsP⟩, hcoe⟩
  omega

private noncomputable def partitionToMatching {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.CliqueFree 3) {k : ℕ} (hk : k ≤ Fintype.card V)
    (P : StablePartition Gᶜ (Fintype.card V - k)) : Matching G k :=
  Matching.ofEdgeSet {e : Sym2 V | ¬ e.IsDiag ∧ (e : Set V) ∈ P.parts}
    (fun e he ↦ by
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : ¬ Gᶜ.Adj a b :=
          P.not_adj_of_mem_same_part he.2 (Sym2.mem_mk_left a b) (Sym2.mem_mk_right a b)
        exact by_contra fun hn ↦ hadj ⟨he.1, hn⟩)
    (fun v e₁ e₂ h₁ hv₁ h₂ hv₂ ↦
      sym2_eq_of_coe_eq_of_not_isDiag h₁.1 (P.eq_of_mem_of_mem h₁.2 h₂.2 hv₁ hv₂))
    (partition_edgeSet_card_ge hG hk P)

private theorem matchingToPartition_partitionToMatching {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.CliqueFree 3) {k : ℕ} (hk : k ≤ Fintype.card V)
    (P : StablePartition Gᶜ (Fintype.card V - k)) :
    matchingToPartition hk (partitionToMatching hG hk P) = P := by
  classical
  refine StablePartition.eq_of_forall_partOf_eq fun u ↦ ?_; ext x
  rw [mem_partOf_matchingToPartition_iff hk]
  simp only [partitionToMatching]
  by_cases hux : x = u
  · subst hux; simp
  · refine ⟨?_, fun hx ↦ Or.inr ⟨Ne.symm hux, ?_⟩⟩
    · rintro (rfl | ⟨_, hmem⟩)
      · exact P.mem_partOf_self x
      · rw [P.partOf_eq_of_mem hmem (Sym2.mem_mk_left u x)]; exact Sym2.mem_mk_right u x
    · have hsub : ({u, x} : Finset V) ⊆ (Set.toFinite (P.partOf u)).toFinset := fun z hz ↦
        (Finset.mem_insert.mp hz).elim
          (fun h ↦ by rw [h]; exact (Set.toFinite _).mem_toFinset.mpr (P.mem_partOf_self u))
          (fun h ↦ by
            rw [Finset.mem_singleton.mp h]; exact (Set.toFinite _).mem_toFinset.mpr hx)
      have hle : (Set.toFinite (P.partOf u)).toFinset.card ≤ 2 := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
        exact card_ncard_le_two_of_triangleFree hG (P.isIndepSet_partOf u)
      have hcard2 : ({u, x} : Finset V).card = 2 := Finset.card_pair (Ne.symm hux)
      have heq_fin := Finset.eq_of_subset_of_card_le hsub (by omega)
      have hset : (s(u, x) : Set V) = P.partOf u := by
        ext z
        have hz : z ∈ ({u, x} : Finset V) ↔ z ∈ (Set.toFinite (P.partOf u)).toFinset := by
          rw [heq_fin]
        simpa [Sym2.coe_mk] using hz
      rw [hset]; exact P.partOf_mem u

private theorem partitionToMatching_matchingToPartition {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.CliqueFree 3) {k : ℕ} (hk : k ≤ Fintype.card V) (M : Matching G k) :
    partitionToMatching hG hk (matchingToPartition hk M) = M := by
  classical
  apply Matching.ext_edgeSet
  simp only [partitionToMatching]
  ext e; induction e using Sym2.ind with
  | _ a b =>
    constructor
    · rintro ⟨hab, hmem⟩
      rcases (mem_parts_matchingToPartition_iff hk M _).mp hmem with
        ⟨e', he', heq⟩ | ⟨w, _, heq⟩ | ⟨_, hemp⟩
      · exact (sym2_eq_of_coe_eq_of_not_isDiag hab heq.symm) ▸ he'
      · rw [Sym2.mk_isDiag_iff] at hab
        have ha : a ∈ ({w} : Set V) := heq ▸ (Sym2.mem_mk_left a b : a ∈ (s(a, b) : Set V))
        have hb : b ∈ ({w} : Set V) := heq ▸ (Sym2.mem_mk_right a b : b ∈ (s(a, b) : Set V))
        exact False.elim (hab ((Set.mem_singleton_iff.mp ha).trans
          (Set.mem_singleton_iff.mp hb).symm))
      · exact False.elim (Set.notMem_empty a (hemp ▸ Sym2.mem_mk_left a b))
    · exact fun he ↦ ⟨(M.1.adj_sub (Subgraph.mem_edgeSet.mp he)).ne,
        (mem_parts_matchingToPartition_iff hk M _).mpr (Or.inl ⟨s(a, b), he, rfl⟩)⟩

private theorem matchingToPartition_eraseVertex_eq_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hk : k ≤ Fintype.card V) (M₁ M₂ : Matching G k) (v : V) :
    (matchingToPartition hk M₁).eraseVertex v = (matchingToPartition hk M₂).eraseVertex v ↔
      {e ∈ M₁.1.edgeSet | v ∉ e} = {e ∈ M₂.1.edgeSet | v ∉ e} := by
  classical
  constructor
  · intro heq
    have hsub : ∀ A B : Matching G k,
        (matchingToPartition hk A).eraseVertex v = (matchingToPartition hk B).eraseVertex v →
        ∀ e ∈ A.1.edgeSet, v ∉ e → e ∈ B.1.edgeSet := fun A B hAB e heA hve ↦ by
      have hd : ¬ e.IsDiag := not_isDiag_of_mem_edgeSet (A.1.edgeSet_subset heA)
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := hd
        have hmemA : (s(a, b) : Set V) ∈ (matchingToPartition hk A).eraseVertex v := by
          rw [StablePartition.eraseVertex_def]
          exact Multiset.mem_map.mpr ⟨(s(a, b) : Set V),
            (mem_parts_matchingToPartition_iff hk A _).mpr (Or.inl ⟨s(a, b), heA, rfl⟩),
            sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr hve)⟩
        rw [hAB, StablePartition.eraseVertex_def] at hmemA
        obtain ⟨s, hs, hse⟩ := Multiset.mem_map.mp hmemA
        have ha : a ∈ s \ {v} := hse ▸ Sym2.mem_mk_left a b
        have hb : b ∈ s \ {v} := hse ▸ Sym2.mem_mk_right a b
        rcases (mem_parts_matchingToPartition_iff hk B s).mp hs with
          ⟨e', he', rfl⟩ | ⟨w, _, rfl⟩ | ⟨_, rfl⟩
        · have hvnot : v ∉ (e' : Set V) := by
            induction e' using Sym2.ind with
            | _ c d =>
              intro hmem
              rcases Sym2.mem_iff.mp hmem with hcv | hdv
              · exact hab ((Sym2.mem_iff.mp ha.1 |>.resolve_left (hcv ▸ ha.2)).trans
                  (Sym2.mem_iff.mp hb.1 |>.resolve_left (hcv ▸ hb.2)).symm)
              · exact hab ((Sym2.mem_iff.mp ha.1 |>.resolve_right (hdv ▸ ha.2)).trans
                  (Sym2.mem_iff.mp hb.1 |>.resolve_right (hdv ▸ hb.2)).symm)
          exact (sym2_eq_of_coe_eq_of_not_isDiag (Sym2.mk_isDiag_iff.not.mpr hab)
            (hse.symm.trans (sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr hvnot)))) ▸ he'
        · exact False.elim (hab ((Set.mem_singleton_iff.mp ha.1).trans
            (Set.mem_singleton_iff.mp hb.1).symm))
        · exact False.elim (ha.1)
    ext e; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hsub M₁ M₂ heq e h1 h2, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨hsub M₂ M₁ heq.symm e h1 h2, h2⟩⟩
  · intro heq
    set A := (matchingToPartition hk M₁).eraseVertex v
    set B := (matchingToPartition hk M₂).eraseVertex v
    have hnodupA : (A.filter Set.Nonempty).Nodup :=
      pairwise_disjoint_filter_nonempty_nodup
        (pairwise_disjoint_eraseVertex (matchingToPartition hk M₁) v)
    have hnodupB : (B.filter Set.Nonempty).Nodup :=
      pairwise_disjoint_filter_nonempty_nodup
        (pairwise_disjoint_eraseVertex (matchingToPartition hk M₂) v)
    have hpart_eq : ∀ u ≠ v, (matchingToPartition hk M₁).partOf u \ {v} =
        (matchingToPartition hk M₂).partOf u \ {v} := fun u huv ↦ by
      ext x
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, mem_partOf_matchingToPartition_iff hk]
      refine and_congr_left fun hxv ↦ or_congr_right ?_
      have hvnot : v ∉ s(u, x) := fun hv ↦
        (Sym2.mem_iff.mp hv).elim (fun h1 ↦ huv h1.symm) (fun h2 ↦ hxv h2.symm)
      have hset : (s(u, x) ∈ {e ∈ M₁.1.edgeSet | v ∉ e}) ↔
          (s(u, x) ∈ {e ∈ M₂.1.edgeSet | v ∉ e}) := by rw [heq]
      simpa [hvnot] using hset
    have hmem_filt : ∀ (M : Matching G k) (s : Set V),
        s ∈ ((matchingToPartition hk M).eraseVertex v).filter Set.Nonempty ↔
          ∃ u ≠ v, (matchingToPartition hk M).partOf u \ {v} = s := fun M s ↦ by
      rw [Multiset.mem_filter, StablePartition.eraseVertex_def, Multiset.mem_map]
      constructor
      · rintro ⟨⟨t, ht, rfl⟩, ⟨u, hut, huv⟩⟩
        exact ⟨u, huv, by rw [(matchingToPartition hk M).partOf_eq_of_mem ht hut]⟩
      · rintro ⟨u, huv, rfl⟩
        exact ⟨⟨_, (matchingToPartition hk M).partOf_mem u, rfl⟩,
          ⟨u, (matchingToPartition hk M).mem_partOf_self u, huv⟩⟩
    have hfilt : A.filter Set.Nonempty = B.filter Set.Nonempty :=
      (Multiset.Nodup.ext hnodupA hnodupB).mpr fun s ↦ by
        rw [hmem_filt M₁ s, hmem_filt M₂ s]
        refine exists_congr fun u ↦ ?_
        by_cases huv : u = v
        · simp [huv]
        · simp [huv, hpart_eq u huv]
    have hempty : ∀ S : Multiset (Set V), S.card = Fintype.card V - k →
        S.filter (fun s : Set V ↦ ¬ s.Nonempty) =
          Multiset.replicate ((Fintype.card V - k) - (S.filter Set.Nonempty).card) ∅ :=
      fun S hS ↦ by
        have hc := congr_arg Multiset.card (Multiset.filter_add_not Set.Nonempty S)
        rw [Multiset.card_add, hS] at hc
        have hc' : (S.filter (fun s : Set V ↦ ¬ s.Nonempty)).card =
            (Fintype.card V - k) - (S.filter Set.Nonempty).card := by omega
        rw [← hc', Multiset.eq_replicate]
        exact ⟨rfl, fun s hs ↦ Set.not_nonempty_iff_eq_empty.mp (Multiset.mem_filter.mp hs).2⟩
    rw [← Multiset.filter_add_not Set.Nonempty A, ← Multiset.filter_add_not Set.Nonempty B,
      hempty A (StablePartition.card_eraseVertex _ _),
      hempty B (StablePartition.card_eraseVertex _ _), hfilt]

/-- Proposition `prop:matchings`: for any triangle-free finite graph `G` on `V` and `k ≤ |V|`, the
matching reconfiguration graph `matchingGraph G k` is isomorphic to `bellGraph Gᶜ (|V| - k)`. -/
noncomputable def matchingGraphBellGraphIso {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.CliqueFree 3) (k : ℕ) (hk : k ≤ Fintype.card V) :
    matchingGraph G k ≃g bellGraph Gᶜ (Fintype.card V - k) where
  toEquiv :=
    { toFun := matchingToPartition hk
      invFun := partitionToMatching hG hk
      left_inv := partitionToMatching_matchingToPartition hG hk
      right_inv := matchingToPartition_partitionToMatching hG hk }
  map_rel_iff' {M₁ M₂} := by
    dsimp only [Equiv.coe_fn_mk]
    simp only [bellGraph_adj, matchingGraph_adj, adjAt_iff, matchingAdjAt_iff_edgeSet, ne_eq]
    refine exists_congr fun v ↦ and_congr ?_ (matchingToPartition_eraseVertex_eq_iff hk M₁ M₂ v)
    refine ⟨fun h heq ↦ h (congrArg (matchingToPartition hk) heq), fun h heq ↦ h ?_⟩
    apply_fun partitionToMatching hG hk at heq
    rwa [partitionToMatching_matchingToPartition hG hk,
      partitionToMatching_matchingToPartition hG hk] at heq

/-- Vertex membership characterization of `partOf` under `matchingGraphBellGraphIso`. -/
theorem mem_partOf_matchingGraphBellGraphIso_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.CliqueFree 3) {k : ℕ} (hk : k ≤ Fintype.card V) (M : Matching G k) (u x : V) :
    x ∈ (matchingGraphBellGraphIso G hG k hk M).partOf u ↔
      x = u ∨ s(u, x) ∈ M.1.edgeSet :=
  mem_partOf_matchingToPartition_iff hk M u x

/-! ### Near-Perfect Matchings (`lem:dist-2`) -/

private theorem matching_insert_sdiff_singleton {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {M : Matching G k} {a b : V} (hab : s(a, b) ∈ M.1.edgeSet) :
    M.1.edgeSet = insert s(a, b) {e ∈ M.1.edgeSet | a ∉ e} := by
  ext e; refine ⟨fun he ↦ ?_, fun he ↦ (Set.mem_insert_iff.mp he).elim (· ▸ hab) And.left⟩
  rcases eq_or_ne e s(a, b) with rfl | hne
  · exact Set.mem_insert _ _
  · refine Set.mem_insert_of_mem _ ⟨he, fun ha ↦ hne ?_⟩
    have hae : M.1.Adj a b := Subgraph.mem_edgeSet.mp hab
    induction e using Sym2.ind with
    | _ x y =>
      rcases Sym2.mem_iff.mp ha with rfl | rfl
      · rw [M.2.1.eq_of_adj_left (Subgraph.mem_edgeSet.mp he) hae]
      · rw [Sym2.eq_swap, M.2.1.eq_of_adj_left (Subgraph.mem_edgeSet.mp he).symm hae]

private theorem matching_sdiff_singleton_eq_filter {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {M : Matching G k} {a b : V} (hab : s(a, b) ∈ M.1.edgeSet) :
    M.1.edgeSet \ {s(a, b)} = {e ∈ M.1.edgeSet | a ∉ e ∧ b ∉ e} := by
  have hae : M.1.Adj a b := Subgraph.mem_edgeSet.mp hab
  ext e; simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨he, hne⟩ ↦ ⟨he, fun ha ↦ hne ?_, fun hb ↦ hne ?_⟩,
    fun ⟨he, hna, _⟩ ↦ ⟨he, fun heq ↦ hna (heq ▸ Sym2.mem_mk_left a b)⟩⟩
  · induction e using Sym2.ind with
    | _ x y =>
      rcases Sym2.mem_iff.mp ha with rfl | rfl
      · rw [M.2.1.eq_of_adj_left (Subgraph.mem_edgeSet.mp he) hae]
      · rw [Sym2.eq_swap, M.2.1.eq_of_adj_left (Subgraph.mem_edgeSet.mp he).symm hae]
  · induction e using Sym2.ind with
    | _ x y =>
      rcases Sym2.mem_iff.mp hb with rfl | rfl
      · rw [Sym2.eq_swap, M.2.1.eq_of_adj_right (Subgraph.mem_edgeSet.mp he).symm hae]
      · rw [M.2.1.eq_of_adj_right (Subgraph.mem_edgeSet.mp he) hae]

section NearPerfect

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}

/-- Every near-perfect matching on `2 * k + 1` vertices has exactly `k` edges. -/
theorem nearPerfectMatching_ncard_edgeSet (hn : Fintype.card V = 2 * k + 1)
    (M : Matching G k) : M.1.edgeSet.ncard = k := by
  have h1 := M.le_ncard_edgeSet; have h2 := M.two_mul_ncard_edgeSet_le; omega

/-- If `v` is unmatched in a near-perfect matching `M` on `2 * k + 1` vertices, then `M` matches
precisely `{v}ᶜ`. -/
theorem nearPerfectMatching_verts_eq_compl (hn : Fintype.card V = 2 * k + 1)
    {M : Matching G k} {v : V} (hv : v ∉ M.1.verts) : M.1.verts = {v}ᶜ := by
  classical
  have hsub : (Set.toFinite M.1.verts).toFinset ⊆ Finset.univ.erase v := fun x hx ↦
    Finset.mem_erase.mpr
      ⟨fun hxv ↦ hv (hxv ▸ (Set.toFinite _).mem_toFinset.mp hx), Finset.mem_univ x⟩
  have hcard : (Set.toFinite M.1.verts).toFinset.card = (Finset.univ.erase v).card := by
    have hv' : (Set.toFinite M.1.verts).toFinset.card = M.1.verts.ncard := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    rw [hv', M.verts_ncard, nearPerfectMatching_ncard_edgeSet hn M,
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hn]; omega
  have hfin := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  ext x; have hx : x ∈ (Set.toFinite M.1.verts).toFinset ↔ x ∈ Finset.univ.erase v := by rw [hfin]
  simpa using hx

/-- Every near-perfect matching on `2 * k + 1` vertices has a unique unmatched vertex. -/
theorem nearPerfectMatching_existsUnique_unmatched (hn : Fintype.card V = 2 * k + 1)
    (M : Matching G k) : ∃! v : V, v ∉ M.1.verts := by
  classical
  have hv' : (Set.toFinite M.1.verts).toFinset.card = M.1.verts.ncard := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hcard : (Finset.univ \ (Set.toFinite M.1.verts).toFinset).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hv', M.verts_ncard,
      nearPerfectMatching_ncard_edgeSet hn M, hn]; omega
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard
  refine ⟨v, ?_, fun w hw ↦ ?_⟩
  · have hm : v ∈ Finset.univ \ (Set.toFinite M.1.verts).toFinset := by
      rw [hv]; exact Finset.mem_singleton_self v
    simpa using hm
  · have hm : w ∈ Finset.univ \ (Set.toFinite M.1.verts).toFinset := by simpa using hw
    rw [hv, Finset.mem_singleton] at hm; exact hm

/-- Pointwise (`w`-fixed) 3-way equivalence in Lemma `lem:dist-2` for near-perfect matchings. -/
theorem nearPerfectMatching_adjAt_tfae (hn : Fintype.card V = 2 * k + 1)
    {M₁ M₂ : Matching G k} {u v : V} (hv : v ∉ M₁.1.verts) (hu : u ∉ M₂.1.verts) (w : V) :
    List.TFAE
      [ MatchingAdjAt G k w M₁ M₂,
        G.Adj u w ∧ G.Adj v w ∧ s(v, w) ∈ M₂.1.edgeSet ∧
          M₁.1.edgeSet = insert s(u, w) (M₂.1.edgeSet \ {s(v, w)}),
        s(u, w) ∈ M₁.1.edgeSet ∧ s(v, w) ∈ M₂.1.edgeSet ∧
          {e ∈ M₁.1.edgeSet | u ∉ e ∧ v ∉ e ∧ w ∉ e} =
            {e ∈ M₂.1.edgeSet | u ∉ e ∧ v ∉ e ∧ w ∉ e} ] := by
  classical
  tfae_have 1 → 3 := by
    intro hadj
    obtain ⟨hne, hew⟩ := matchingAdjAt_iff_edgeSet.mp hadj
    have hV1 := nearPerfectMatching_verts_eq_compl hn hv
    have hV2 := nearPerfectMatching_verts_eq_compl hn hu
    have huv : u ≠ v := by
      rintro rfl
      by_cases hwu : w = u
      · subst hwu
        have hM1 : {e ∈ M₁.1.edgeSet | w ∉ e} = M₁.1.edgeSet :=
          Set.sep_eq_self_iff_mem_true.mpr fun e he h ↦ hv (M₁.1.mem_verts_of_mem_edge he h)
        have hM2 : {e ∈ M₂.1.edgeSet | w ∉ e} = M₂.1.edgeSet :=
          Set.sep_eq_self_iff_mem_true.mpr fun e he h ↦ hu (M₂.1.mem_verts_of_mem_edge he h)
        rw [hM1, hM2] at hew; exact hne (Matching.ext_edgeSet hew)
      · obtain ⟨x₁, hx₁⟩ := M₁.2.1 (by rw [hV1]; exact hwu : w ∈ M₁.1.verts)
        obtain ⟨x₂, hx₂⟩ := M₂.2.1 (by rw [hV2]; exact hwu : w ∈ M₂.1.verts)
        have hx12 : x₁ = x₂ := by
          by_contra hxne
          have hx1_mem : x₁ ∈ M₂.1.verts := by rw [hV2]; exact fun h ↦ hv (h ▸ hx₁.1.snd_mem)
          obtain ⟨y, hy⟩ := M₂.2.1 hx1_mem
          have hwy : w ∉ s(x₁, y) := fun hm ↦ (Sym2.mem_iff.mp hm).elim
            (fun h ↦ hx₁.1.ne h)
            fun h ↦ hxne (M₂.2.1.eq_of_adj_left hx₂.1 (h ▸ hy.1.symm)).symm
          have hin : s(x₁, y) ∈ {e ∈ M₂.1.edgeSet | w ∉ e} := ⟨hy.1, hwy⟩
          rw [← hew] at hin
          exact hwy ((M₁.2.1.eq_of_adj_left (Subgraph.mem_edgeSet.mp hin.1) hx₁.1.symm) ▸
            Sym2.mem_mk_right x₁ y)
        have he1 := matching_insert_sdiff_singleton (Subgraph.mem_edgeSet.mpr hx₁.1)
        have he2 := matching_insert_sdiff_singleton (Subgraph.mem_edgeSet.mpr hx₂.1)
        exact hne (Matching.ext_edgeSet (he1.trans (by rw [hew, hx12, ← he2])))
    have hmatch : ∀ (A B : Matching G k) {a b : V}, A ≠ B →
        a ∉ B.1.verts → A.1.verts = {b}ᶜ → a ≠ b →
        {e ∈ A.1.edgeSet | w ∉ e} = {e ∈ B.1.edgeSet | w ∉ e} →
        s(a, w) ∈ A.1.edgeSet := fun A B {a b} hAB haB hVA hab hwAB ↦ by
      obtain ⟨x, hx⟩ := A.2.1 (by rw [hVA]; exact hab : a ∈ A.1.verts)
      have hwx : w ∈ s(a, x) := by
        by_contra hnot
        have hin : s(a, x) ∈ {e ∈ A.1.edgeSet | w ∉ e} := ⟨hx.1, hnot⟩
        rw [hwAB] at hin; exact haB (B.1.mem_verts_of_mem_edge hin.1 (Sym2.mem_mk_left a x))
      have haw : a ≠ w := fun haw_eq ↦ by
        subst haw_eq
        have hBsub : B.1.edgeSet ⊆ A.1.edgeSet := fun e he ↦ by
          have hin : e ∈ {e ∈ B.1.edgeSet | a ∉ e} :=
            ⟨he, fun hm ↦ haB (B.1.mem_verts_of_mem_edge he hm)⟩
          exact (hwAB ▸ hin).1
        have hAcard : (Set.toFinite A.1.edgeSet).toFinset.card = k := by
          rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
          exact nearPerfectMatching_ncard_edgeSet hn A
        have hBcard : (Set.toFinite B.1.edgeSet).toFinset.card = k := by
          rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
          exact nearPerfectMatching_ncard_edgeSet hn B
        have heq_fin := Finset.eq_of_subset_of_card_le
          (fun e he ↦ (Set.toFinite _).mem_toFinset.mpr
            (hBsub ((Set.toFinite _).mem_toFinset.mp he)))
          (by omega)
        apply hAB; apply Matching.ext_edgeSet; ext e
        have he : e ∈ (Set.toFinite B.1.edgeSet).toFinset ↔
            e ∈ (Set.toFinite A.1.edgeSet).toFinset := by rw [heq_fin]
        simpa using he.symm
      exact (Sym2.mem_iff.mp hwx).resolve_left haw.symm ▸ hx.1
    refine ⟨hmatch M₁ M₂ hne hu hV1 huv hew, hmatch M₂ M₁ hne.symm hv hV2 huv.symm hew.symm, ?_⟩
    ext e; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨he, hnu, hnv, hnw⟩
      have hm : e ∈ {e ∈ M₁.1.edgeSet | w ∉ e} := ⟨he, hnw⟩
      rw [hew] at hm; exact ⟨hm.1, hnu, hnv, hnw⟩
    · rintro ⟨he, hnu, hnv, hnw⟩
      have hm : e ∈ {e ∈ M₂.1.edgeSet | w ∉ e} := ⟨he, hnw⟩
      rw [← hew] at hm; exact ⟨hm.1, hnu, hnv, hnw⟩
  tfae_have 3 → 2 := by
    rintro ⟨huw, hvw, hrest⟩
    refine ⟨M₁.1.adj_sub (Subgraph.mem_edgeSet.mp huw),
      M₂.1.adj_sub (Subgraph.mem_edgeSet.mp hvw), hvw, ?_⟩
    have h1 : M₁.1.edgeSet \ {s(u, w)} = {e ∈ M₁.1.edgeSet | u ∉ e ∧ v ∉ e ∧ w ∉ e} := by
      rw [matching_sdiff_singleton_eq_filter huw]; ext e
      exact ⟨fun ⟨he, hnu, hnw⟩ ↦ ⟨he, hnu, fun hve ↦ hv (M₁.1.mem_verts_of_mem_edge he hve),
        hnw⟩, fun ⟨he, hnu, _, hnw⟩ ↦ ⟨he, hnu, hnw⟩⟩
    have h2 : M₂.1.edgeSet \ {s(v, w)} = {e ∈ M₂.1.edgeSet | u ∉ e ∧ v ∉ e ∧ w ∉ e} := by
      rw [matching_sdiff_singleton_eq_filter hvw]; ext e
      exact ⟨fun ⟨he, hnv, hnw⟩ ↦ ⟨he, fun hue ↦ hu (M₂.1.mem_verts_of_mem_edge he hue), hnv,
        hnw⟩, fun ⟨he, _, hnv, hnw⟩ ↦ ⟨he, hnv, hnw⟩⟩
    rw [h2, ← hrest, ← h1, Set.insert_sdiff_singleton, Set.insert_eq_of_mem huw]
  tfae_have 2 → 1 := by
    rintro ⟨_, _, _, hins⟩; rw [matchingAdjAt_iff_edgeSet]
    refine ⟨fun heq ↦ ?_, ?_⟩
    · have huw : s(u, w) ∈ M₁.1.edgeSet := hins ▸ Set.mem_insert _ _
      exact hu (M₂.1.mem_verts_of_mem_edge (heq ▸ huw) (Sym2.mem_mk_left u w))
    · ext e; simp only [Set.mem_ofPred_eq, hins, Set.mem_insert_iff, Set.mem_sdiff,
        Set.mem_singleton_iff]
      refine and_congr_left fun hw ↦ ?_
      have hne_uw : e ≠ s(u, w) := fun h ↦ hw (h ▸ Sym2.mem_mk_right u w)
      have hne_vw : e ≠ s(v, w) := fun h ↦ hw (h ▸ Sym2.mem_mk_right v w)
      simp [hne_uw, hne_vw]
  tfae_finish

/-- Lemma `lem:dist-2`: three-way equivalence for adjacency of near-perfect matchings in
`matchingGraph G k`. -/
theorem nearPerfectMatching_adj_tfae (hn : Fintype.card V = 2 * k + 1)
    {M₁ M₂ : Matching G k} {u v : V} (hv : v ∉ M₁.1.verts) (hu : u ∉ M₂.1.verts) :
    List.TFAE
      [ (matchingGraph G k).Adj M₁ M₂,
        ∃ w : V, G.Adj u w ∧ G.Adj v w ∧ s(v, w) ∈ M₂.1.edgeSet ∧
          M₁.1.edgeSet = insert s(u, w) (M₂.1.edgeSet \ {s(v, w)}),
        ∃ w : V, s(u, w) ∈ M₁.1.edgeSet ∧ s(v, w) ∈ M₂.1.edgeSet ∧
          {e ∈ M₁.1.edgeSet | u ∉ e ∧ v ∉ e ∧ w ∉ e} =
            {e ∈ M₂.1.edgeSet | u ∉ e ∧ v ∉ e ∧ w ∉ e} ] := by
  have h12 : (matchingGraph G k).Adj M₁ M₂ ↔
      ∃ w : V, G.Adj u w ∧ G.Adj v w ∧ s(v, w) ∈ M₂.1.edgeSet ∧
        M₁.1.edgeSet = insert s(u, w) (M₂.1.edgeSet \ {s(v, w)}) := by
    rw [matchingGraph_adj]
    exact exists_congr fun w ↦ (nearPerfectMatching_adjAt_tfae hn hv hu w).out 1 2
  have h23 : (∃ w : V, G.Adj u w ∧ G.Adj v w ∧ s(v, w) ∈ M₂.1.edgeSet ∧
        M₁.1.edgeSet = insert s(u, w) (M₂.1.edgeSet \ {s(v, w)})) ↔
      ∃ w : V, s(u, w) ∈ M₁.1.edgeSet ∧ s(v, w) ∈ M₂.1.edgeSet ∧
        {e ∈ M₁.1.edgeSet | u ∉ e ∧ v ∉ e ∧ w ∉ e} =
          {e ∈ M₂.1.edgeSet | u ∉ e ∧ v ∉ e ∧ w ∉ e} :=
    exists_congr fun w ↦ (nearPerfectMatching_adjAt_tfae hn hv hu w).out 2 3
  tfae_have 1 → 2 := fun h ↦ h12.mp h
  tfae_have 2 → 1 := fun h ↦ h12.mpr h
  tfae_have 2 → 3 := fun h ↦ h23.mp h
  tfae_have 3 → 2 := fun h ↦ h23.mpr h
  tfae_finish

/-- Adjacency of near-perfect matchings in terms of single-edge replacement (`(1) ↔ (2)`). -/
theorem nearPerfectMatching_adj_iff_insert (hn : Fintype.card V = 2 * k + 1)
    {M₁ M₂ : Matching G k} {u v : V} (hv : v ∉ M₁.1.verts) (hu : u ∉ M₂.1.verts) :
    (matchingGraph G k).Adj M₁ M₂ ↔
      ∃ w : V, G.Adj u w ∧ G.Adj v w ∧ s(v, w) ∈ M₂.1.edgeSet ∧
        M₁.1.edgeSet = insert s(u, w) (M₂.1.edgeSet \ {s(v, w)}) :=
  (nearPerfectMatching_adj_tfae hn hv hu).out 1 2

/-- Adjacency of near-perfect matchings in terms of deleting `{u, v, w}` (`(1) ↔ (3)`). -/
theorem nearPerfectMatching_adj_iff_deleteThree (hn : Fintype.card V = 2 * k + 1)
    {M₁ M₂ : Matching G k} {u v : V} (hv : v ∉ M₁.1.verts) (hu : u ∉ M₂.1.verts) :
    (matchingGraph G k).Adj M₁ M₂ ↔
      ∃ w : V, s(u, w) ∈ M₁.1.edgeSet ∧ s(v, w) ∈ M₂.1.edgeSet ∧
        {e ∈ M₁.1.edgeSet | u ∉ e ∧ v ∉ e ∧ w ∉ e} =
          {e ∈ M₂.1.edgeSet | u ∉ e ∧ v ∉ e ∧ w ∉ e} :=
  (nearPerfectMatching_adj_tfae hn hv hu).out 1 3

end NearPerfect

/-! ### Odd Cycles (`lem:odd-cycles`) -/

private theorem fin_one_val {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    (1 : Fin m).val = 1 := by
  change 1 % m = 1
  exact Nat.mod_eq_of_lt (by omega)

private theorem fin_two_val {m : ℕ} [NeZero m] (hm : 3 ≤ m) :
    (2 : Fin m).val = 2 := by
  change 2 % m = 2
  exact Nat.mod_eq_of_lt (by omega)

private theorem fin_one_add_one_add_one_ne_zero {m : ℕ} [NeZero m] (hm : 4 ≤ m) :
    (1 : Fin m) + 1 + 1 ≠ 0 := by
  intro h
  have h1 := fin_one_val (by omega : 2 ≤ m)
  have h2 : ((1 : Fin m) + 1).val = 2 := by
    rw [Fin.val_add, h1]; exact Nat.mod_eq_of_lt (by omega)
  have h3 : (((1 : Fin m) + 1) + 1).val = 3 := by
    rw [Fin.val_add, h2, h1]; exact Nat.mod_eq_of_lt (by omega)
  have hv := congr_arg Fin.val h
  rw [h3, Fin.val_zero] at hv
  omega

private theorem fin_one_add_one_eq_two {m : ℕ} [NeZero m] (hm : 3 ≤ m) :
    (1 : Fin m) + 1 = 2 := by
  apply Fin.ext
  have h1 := fin_one_val (by omega : 2 ≤ m)
  have h2 := fin_two_val hm
  rw [Fin.val_add, h1, h2]; exact Nat.mod_eq_of_lt (by omega)

/-- Every cycle graph on at least `4` vertices is triangle-free. -/
theorem cliqueFree_cycleGraph_three {m : ℕ} (hm : 4 ≤ m) : (cycleGraph m).CliqueFree 3 := by
  have : NeZero m := ⟨by omega⟩
  intro t ht
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp ht.2
  have hadj_ab : (cycleGraph m).Adj a b := ht.1 (by simp) (by simp) hab
  have hadj_ac : (cycleGraph m).Adj a c := ht.1 (by simp) (by simp) hac
  have hadj_bc : (cycleGraph m).Adj b c := ht.1 (by simp) (by simp) hbc
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj_ab with hba | hab1
  · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj_ac with hca | hac1
    · exact hbc (hba.trans hca.symm)
    · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj_bc with hcb | hbc1
      · have h3 : a = a + ((1 : Fin m) + 1 + 1) := by
          calc a = c + 1 := hac1
            _ = (b + 1) + 1 := by rw [hcb]
            _ = ((a + 1) + 1) + 1 := by rw [hba]
            _ = a + ((1 : Fin m) + 1 + 1) := by simp [add_assoc]
        exact fin_one_add_one_add_one_ne_zero hm (add_left_cancel (a := a) (by simpa using h3.symm))
      · exact hac (add_right_cancel (hba.symm.trans hbc1))
  · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj_ac with hca | hac1
    · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj_bc with hcb | hbc1
      · exact hab (add_right_cancel (hca.symm.trans hcb))
      · have h3 : a = a + ((1 : Fin m) + 1 + 1) := by
          calc a = b + 1 := hab1
            _ = (c + 1) + 1 := by rw [hbc1]
            _ = ((a + 1) + 1) + 1 := by rw [hca]
            _ = a + ((1 : Fin m) + 1 + 1) := by simp [add_assoc]
        exact fin_one_add_one_add_one_ne_zero hm (add_left_cancel (a := a) (by simpa using h3.symm))
    · exact hbc (add_right_cancel (hab1.symm.trans hac1))

/-- The `j`-th edge `s(v + (2j + 1), v + (2j + 2))` of the canonical near-perfect matching on
`cycleGraph (2 * k + 1)` leaving `v` unmatched. -/
def cycleMatchingEdge (k : ℕ) (v : Fin (2 * k + 1)) (j : Fin k) :
    Sym2 (Fin (2 * k + 1)) :=
  s(v + ⟨2 * j.1 + 1, by have := j.isLt; omega⟩,
    v + ⟨2 * j.1 + 2, by have := j.isLt; omega⟩)

private theorem cycleMatchingEdge_mem_edgeSet {k : ℕ} (hk : 1 ≤ k) (v : Fin (2 * k + 1))
    (j : Fin k) : cycleMatchingEdge k v j ∈ (cycleGraph (2 * k + 1)).edgeSet := by
  rw [cycleMatchingEdge, mem_edgeSet]
  have h1 := fin_one_val (m := 2 * k + 1) (by omega)
  have hj := j.isLt
  have hsum : v + ⟨2 * j.1 + 2, by omega⟩ = (v + ⟨2 * j.1 + 1, by omega⟩) + 1 := by
    rw [add_assoc]; congr 1; apply Fin.ext
    rw [Fin.val_add, h1]; dsimp only
    rw [show 2 * j.1 + 1 + 1 = 2 * j.1 + 2 by omega]
    exact (Nat.mod_eq_of_lt (show 2 * j.1 + 2 < 2 * k + 1 by omega)).symm
  rw [hsum]
  exact TauCeti.cycleGraph_adj_add_one (by omega) _

private theorem mem_cycleMatchingEdge_iff {k : ℕ} {v x : Fin (2 * k + 1)} {j : Fin k} :
    x ∈ cycleMatchingEdge k v j ↔
      (x - v).1 = 2 * j.1 + 1 ∨ (x - v).1 = 2 * j.1 + 2 := by
  rw [cycleMatchingEdge, Sym2.mem_iff]
  constructor
  · rintro (rfl | rfl)
    · left; rw [add_sub_cancel_left]
    · right; rw [add_sub_cancel_left]
  · rintro (h | h)
    · left; exact (sub_eq_iff_eq_add.mp (Fin.ext h)).trans (add_comm _ _)
    · right; exact (sub_eq_iff_eq_add.mp (Fin.ext h)).trans (add_comm _ _)

private theorem cycleMatchingEdge_inj {k : ℕ} (v : Fin (2 * k + 1)) :
    Function.Injective (cycleMatchingEdge k v) := by
  intro j₁ j₂ h
  have hj₁ := j₁.isLt
  have hm : v + ⟨2 * j₁.1 + 1, by omega⟩ ∈ cycleMatchingEdge k v j₂ := by
    rw [← h, cycleMatchingEdge]; exact Sym2.mem_mk_left _ _
  rw [mem_cycleMatchingEdge_iff, add_sub_cancel_left] at hm
  dsimp only at hm
  ext; omega

/-- The canonical near-perfect matching of `cycleGraph (2 * k + 1)` leaving `v` unmatched. -/
def cycleMatching (k : ℕ) (hk : 1 ≤ k) (v : Fin (2 * k + 1)) :
    Matching (cycleGraph (2 * k + 1)) k :=
  Matching.ofEdgeFinset (Finset.univ.image (cycleMatchingEdge k v))
    (fun _ he ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he; exact cycleMatchingEdge_mem_edgeSet hk v j)
    (fun x e₁ e₂ he₁ hx₁ he₂ hx₂ ↦ by
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp he₂
      rw [mem_cycleMatchingEdge_iff] at hx₁ hx₂
      rw [Fin.ext (by omega : j₁.1 = j₂.1)])
    (by rw [Finset.card_image_of_injective _ (cycleMatchingEdge_inj v), Finset.card_univ,
        Fintype.card_fin])

/-- Edge set of `cycleMatching k hk v`. -/
@[simp]
theorem edgeSet_cycleMatching (k : ℕ) (hk : 1 ≤ k) (v : Fin (2 * k + 1)) :
    (cycleMatching k hk v).1.edgeSet =
      ((Finset.univ.image (cycleMatchingEdge k v) :
          Finset (Sym2 (Fin (2 * k + 1)))) : Set (Sym2 (Fin (2 * k + 1)))) :=
  Matching.edgeSet_ofEdgeFinset _ _ _ _

/-- Membership in `(cycleMatching k hk v).1.edgeSet`. -/
theorem mem_edgeSet_cycleMatching_iff (k : ℕ) (hk : 1 ≤ k) (v : Fin (2 * k + 1))
    (e : Sym2 (Fin (2 * k + 1))) :
    e ∈ (cycleMatching k hk v).1.edgeSet ↔ ∃ j : Fin k, cycleMatchingEdge k v j = e := by
  rw [edgeSet_cycleMatching, Finset.mem_coe, Finset.mem_image]
  simp only [Finset.mem_univ, true_and]

/-- Vertex `v` is unmatched in `cycleMatching k hk v`. -/
@[simp]
theorem notMem_verts_cycleMatching (k : ℕ) (hk : 1 ≤ k) (v : Fin (2 * k + 1)) :
    v ∉ (cycleMatching k hk v).1.verts := by
  intro hv
  obtain ⟨e, he, hve⟩ := Set.mem_iUnion₂.mp
    ((cycleMatching k hk v).2.1.verts_eq_biUnion_edgeSet ▸ hv)
  obtain ⟨j, rfl⟩ := (mem_edgeSet_cycleMatching_iff k hk v e).mp he
  change v ∈ cycleMatchingEdge k v j at hve
  rw [mem_cycleMatchingEdge_iff, sub_self] at hve
  simp only [Fin.val_zero] at hve; omega

/-- Every near-perfect matching of `cycleGraph (2 * k + 1)` leaving `v` unmatched equals
`cycleMatching k hk v`. -/
theorem eq_cycleMatching_of_notMem_verts (k : ℕ) (hk : 1 ≤ k) {v : Fin (2 * k + 1)}
    {M : Matching (cycleGraph (2 * k + 1)) k} (hv : v ∉ M.1.verts) :
    M = cycleMatching k hk v := by
  classical
  have hV := nearPerfectMatching_verts_eq_compl (Fintype.card_fin (2 * k + 1)) hv
  have h1val := fin_one_val (m := 2 * k + 1) (by omega)
  have hstep : ∀ (j : ℕ) (hj : j < k),
      M.1.Adj (v + ⟨2 * j + 1, by omega⟩) (v + ⟨2 * j + 2, by omega⟩) := by
    intro j; induction j with
    | zero =>
      intro hj
      have hx : v + ⟨1, by omega⟩ ∈ M.1.verts := by
        rw [hV]; intro h
        have h1 : (⟨1, by omega⟩ : Fin (2 * k + 1)).val = 0 :=
          congr_arg Fin.val (add_eq_left.mp h)
        simp at h1
      obtain ⟨y, hy⟩ := M.2.1 hx
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj (M.1.adj_sub hy.1) with
        hy_eq | hy_eq
      · have h2 : (v + ⟨1, by omega⟩) + 1 = v + ⟨2, by omega⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add, h1val]; dsimp only
          exact Nat.mod_eq_of_lt (show 1 + 1 < 2 * k + 1 by omega)
        exact (hy_eq.trans h2) ▸ hy.1
      · have hv_eq : y = v := by
          apply add_right_cancel (b := (1 : Fin (2 * k + 1)))
          rw [← hy_eq, show (⟨1, by omega⟩ : Fin (2 * k + 1)) = 1 from Fin.ext h1val.symm]
        exact False.elim (hv (hv_eq ▸ hy.1.snd_mem))
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hx : v + ⟨2 * (j + 1) + 1, by omega⟩ ∈ M.1.verts := by
        rw [hV]; intro h
        have h1 := congr_arg Fin.val (add_eq_left.mp h)
        simp at h1
      obtain ⟨y, hy⟩ := M.2.1 hx
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj (M.1.adj_sub hy.1) with
        hy_eq | hy_eq
      · have h2 : (v + ⟨2 * (j + 1) + 1, by omega⟩) + 1 =
            v + ⟨2 * (j + 1) + 2, by omega⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add, h1val]; dsimp only
          rw [show 2 * (j + 1) + 1 + 1 = 2 * (j + 1) + 2 by omega]
          exact Nat.mod_eq_of_lt (show 2 * (j + 1) + 2 < 2 * k + 1 by omega)
        exact (hy_eq.trans h2) ▸ hy.1
      · have hy_prev : y = v + ⟨2 * j + 2, by omega⟩ := by
          apply add_right_cancel (b := (1 : Fin (2 * k + 1)))
          rw [← hy_eq, add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add, h1val]; dsimp only
          rw [show 2 * j + 2 + 1 = 2 * (j + 1) + 1 by omega]
          exact (Nat.mod_eq_of_lt (show 2 * (j + 1) + 1 < 2 * k + 1 by omega)).symm
        have hval := congr_arg Fin.val
          (add_left_cancel (M.2.1.eq_of_adj_right (hy_prev ▸ hy.1) hprev))
        dsimp only at hval; omega
  have hsub : (Set.toFinite (cycleMatching k hk v).1.edgeSet).toFinset ⊆
      (Set.toFinite M.1.edgeSet).toFinset := fun e he ↦ by
    rw [Set.Finite.mem_toFinset, mem_edgeSet_cycleMatching_iff] at he; obtain ⟨j, rfl⟩ := he
    have hj := j.isLt
    exact (Set.toFinite _).mem_toFinset.mpr (hstep j.1 hj)
  have hcardM : (Set.toFinite M.1.edgeSet).toFinset.card = k := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    exact nearPerfectMatching_ncard_edgeSet (Fintype.card_fin (2 * k + 1)) M
  have hcardC : (Set.toFinite (cycleMatching k hk v).1.edgeSet).toFinset.card = k := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    exact nearPerfectMatching_ncard_edgeSet (Fintype.card_fin (2 * k + 1)) (cycleMatching k hk v)
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  apply Matching.ext_edgeSet; ext e
  have : e ∈ (Set.toFinite M.1.edgeSet).toFinset ↔
      e ∈ (Set.toFinite (cycleMatching k hk v).1.edgeSet).toFinset := by rw [← heq]
  simpa using this

private theorem cycleMatchingEdge_last {k : ℕ} (hk : 1 ≤ k) (u : Fin (2 * k + 1)) :
    cycleMatchingEdge k (u + 2) ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ = s(u, u + 1) := by
  rw [cycleMatchingEdge]
  have h1val := fin_one_val (m := 2 * k + 1) (by omega)
  have h2val := fin_two_val (m := 2 * k + 1) (by omega)
  have h1 : u + 2 + ⟨2 * (k - 1) + 1, by omega⟩ = u := by
    have ha : (2 : Fin (2 * k + 1)) + ⟨2 * (k - 1) + 1, by omega⟩ = 0 := by
      apply Fin.ext; rw [Fin.val_add, h2val, Fin.val_zero]; dsimp only
      rw [show 2 + (2 * (k - 1) + 1) = 2 * k + 1 by omega, Nat.mod_self]
    rw [add_assoc, ha, add_zero]
  have h2 : u + 2 + ⟨2 * (k - 1) + 2, by omega⟩ = u + 1 := by
    have ha : (2 : Fin (2 * k + 1)) + ⟨2 * (k - 1) + 2, by omega⟩ = 1 := by
      apply Fin.ext; rw [Fin.val_add, h2val, h1val]; dsimp only
      rw [show 2 + (2 * (k - 1) + 2) = (2 * k + 1) + 1 by omega, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    rw [add_assoc, ha]
  rw [h1, h2]

private theorem cycleMatching_adj_of_eq_add_two (k : ℕ) (hk : 1 ≤ k) (u : Fin (2 * k + 1)) :
    (matchingGraph (cycleGraph (2 * k + 1)) k).Adj
      (cycleMatching k hk (u + 2)) (cycleMatching k hk u) := by
  have hn : Fintype.card (Fin (2 * k + 1)) = 2 * k + 1 := Fintype.card_fin _
  rw [nearPerfectMatching_adj_iff_insert hn (notMem_verts_cycleMatching k hk (u + 2))
    (notMem_verts_cycleMatching k hk u)]
  have h1val := fin_one_val (m := 2 * k + 1) (by omega)
  have h2val := fin_two_val (m := 2 * k + 1) (by omega)
  have hvw_edge : cycleMatchingEdge k u ⟨0, hk⟩ = s(u + 2, u + 1) := by
    rw [cycleMatchingEdge, Sym2.eq_swap]
    have hA : (⟨2 * 0 + 1, by omega⟩ : Fin (2 * k + 1)) = 1 :=
      Fin.ext (by rw [h1val])
    have hB : (⟨2 * 0 + 2, by omega⟩ : Fin (2 * k + 1)) = 2 :=
      Fin.ext (by rw [h2val])
    rw [hA, hB]
  refine ⟨u + 1, TauCeti.cycleGraph_adj_add_one (by omega) u, ?_, ?_, ?_⟩
  · have hu2 : u + 2 = (u + 1) + 1 := by
      rw [add_assoc, fin_one_add_one_eq_two (by omega)]
    rw [hu2]; exact (TauCeti.cycleGraph_adj_add_one (by omega) (u + 1)).symm
  · exact (mem_edgeSet_cycleMatching_iff k hk u _).mpr ⟨⟨0, hk⟩, hvw_edge⟩
  · ext e; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff,
      mem_edgeSet_cycleMatching_iff]
    constructor
    · rintro ⟨j, rfl⟩
      have hj_lt := j.isLt
      by_cases hj : j.1 = k - 1
      · left; exact (Fin.ext hj : j = ⟨k - 1, _⟩) ▸ cycleMatchingEdge_last hk u
      · have hjlt : j.1 + 1 < k := by omega
        have hsh : cycleMatchingEdge k (u + 2) j = cycleMatchingEdge k u ⟨j.1 + 1, hjlt⟩ := by
          rw [cycleMatchingEdge, cycleMatchingEdge]
          have hA : u + 2 + ⟨2 * j.1 + 1, by omega⟩ =
              u + ⟨2 * (j.1 + 1) + 1, by omega⟩ := by
            rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add, h2val]; dsimp only
            rw [show 2 + (2 * j.1 + 1) = 2 * (j.1 + 1) + 1 by omega]
            exact Nat.mod_eq_of_lt (show 2 * (j.1 + 1) + 1 < 2 * k + 1 by omega)
          have hB : u + 2 + ⟨2 * j.1 + 2, by omega⟩ =
              u + ⟨2 * (j.1 + 1) + 2, by omega⟩ := by
            rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add, h2val]; dsimp only
            rw [show 2 + (2 * j.1 + 2) = 2 * (j.1 + 1) + 2 by omega]
            exact Nat.mod_eq_of_lt (show 2 * (j.1 + 1) + 2 < 2 * k + 1 by omega)
          rw [hA, hB]
        refine Or.inr ⟨⟨⟨j.1 + 1, hjlt⟩, hsh.symm⟩, fun heq ↦ ?_⟩
        have hin : u + 2 ∈ cycleMatchingEdge k u ⟨j.1 + 1, hjlt⟩ := by
          rw [← hsh, heq]; exact Sym2.mem_mk_left _ _
        rw [mem_cycleMatchingEdge_iff, add_sub_cancel_left, h2val] at hin
        dsimp only at hin; omega
    · rintro (rfl | ⟨⟨j, rfl⟩, hne⟩)
      · exact ⟨⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩, cycleMatchingEdge_last hk u⟩
      · have hj_lt := j.isLt
        have hjpos : 0 < j.1 := Nat.pos_of_ne_zero fun h0 ↦
          hne ((Fin.ext (by simp [h0]) : j = ⟨0, hk⟩) ▸ hvw_edge)
        refine ⟨⟨j.1 - 1, by omega⟩, ?_⟩
        rw [cycleMatchingEdge, cycleMatchingEdge]
        have hA : u + 2 + ⟨2 * (j.1 - 1) + 1, by omega⟩ =
            u + ⟨2 * j.1 + 1, by omega⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add, h2val]; dsimp only
          rw [show 2 + (2 * (j.1 - 1) + 1) = 2 * j.1 + 1 by omega]
          exact Nat.mod_eq_of_lt (show 2 * j.1 + 1 < 2 * k + 1 by omega)
        have hB : u + 2 + ⟨2 * (j.1 - 1) + 2, by omega⟩ =
            u + ⟨2 * j.1 + 2, by omega⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add, h2val]; dsimp only
          rw [show 2 + (2 * (j.1 - 1) + 2) = 2 * j.1 + 2 by omega]
          exact Nat.mod_eq_of_lt (show 2 * j.1 + 2 < 2 * k + 1 by omega)
        rw [hA, hB]

private theorem cycleMatching_adj_iff (k : ℕ) (hk : 1 ≤ k) (u v : Fin (2 * k + 1)) :
    (matchingGraph (cycleGraph (2 * k + 1)) k).Adj
        (cycleMatching k hk v) (cycleMatching k hk u) ↔
      v = u + 2 ∨ u = v + 2 := by
  have hn : Fintype.card (Fin (2 * k + 1)) = 2 * k + 1 := Fintype.card_fin _
  constructor
  · intro hadj
    obtain ⟨w, hadj_uw, hadj_vw, _, hins⟩ :=
      (nearPerfectMatching_adj_iff_insert hn (notMem_verts_cycleMatching k hk v)
        (notMem_verts_cycleMatching k hk u)).mp hadj
    have huv : u ≠ v := fun h ↦ by
      subst h
      have huw : s(u, w) ∈ (cycleMatching k hk u).1.edgeSet := hins ▸ Set.mem_insert _ _
      exact notMem_verts_cycleMatching k hk u
        ((cycleMatching k hk u).1.mem_verts_of_mem_edge huw (Sym2.mem_mk_left u w))
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj_uw with hwu | huw
    · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj_vw with hwv | hvw
      · exact False.elim (huv (add_right_cancel (hwu.symm.trans hwv)))
      · left; rw [hvw, hwu, add_assoc, fin_one_add_one_eq_two (by omega)]
    · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj_vw with hwv | hvw
      · right; rw [huw, hwv, add_assoc, fin_one_add_one_eq_two (by omega)]
      · exact False.elim (huv (huw.trans hvw.symm))
  · rintro (rfl | rfl)
    · exact cycleMatching_adj_of_eq_add_two k hk u
    · exact (cycleMatching_adj_of_eq_add_two k hk v).symm

private theorem cycleGraph_adj_iff_three_le {m : ℕ} [NeZero m] (hm : 3 ≤ m) {u v : Fin m} :
    (cycleGraph m).Adj u v ↔ v = u + 1 ∨ u = v + 1 :=
  ⟨TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj, fun h ↦ h.elim
    (fun h ↦ h ▸ TauCeti.cycleGraph_adj_add_one hm u)
    (fun h ↦ (h ▸ TauCeti.cycleGraph_adj_add_one hm v).symm)⟩

/-- Part of Lemma `lem:odd-cycles`: for every `k ≥ 1`, the near-perfect matching graph
`matchingGraph (cycleGraph (2 * k + 1)) k` is isomorphic to `cycleGraph (2 * k + 1)`. -/
noncomputable def matchingGraphCycleIso (k : ℕ) (hk : 1 ≤ k) :
    matchingGraph (cycleGraph (2 * k + 1)) k ≃g cycleGraph (2 * k + 1) := by
  classical
  let eMatch : Fin (2 * k + 1) ≃ Matching (cycleGraph (2 * k + 1)) k :=
    { toFun := cycleMatching k hk
      invFun := fun M ↦
        (nearPerfectMatching_existsUnique_unmatched (Fintype.card_fin (2 * k + 1)) M).choose
      left_inv := fun v ↦
        (nearPerfectMatching_existsUnique_unmatched (Fintype.card_fin (2 * k + 1)) _).unique
          (nearPerfectMatching_existsUnique_unmatched (Fintype.card_fin (2 * k + 1))
            _).choose_spec.1 (notMem_verts_cycleMatching k hk v)
      right_inv := fun M ↦ (eq_cycleMatching_of_notMem_verts k hk
        (nearPerfectMatching_existsUnique_unmatched (Fintype.card_fin (2 * k + 1))
          M).choose_spec.1).symm }
  let half : Fin (2 * k + 1) := ⟨k + 1, by omega⟩
  have h2inv : (2 : Fin (2 * k + 1)) * half = 1 := by
    have h1val := fin_one_val (m := 2 * k + 1) (by omega)
    have h2val := fin_two_val (m := 2 * k + 1) (by omega)
    apply Fin.ext; rw [Fin.val_mul, h2val, h1val]; dsimp only [half]
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)
  let eTwo : Equiv.Perm (Fin (2 * k + 1)) :=
    { toFun := fun i ↦ 2 * i
      invFun := fun j ↦ half * j
      left_inv := fun i ↦ by
        dsimp only; rw [← mul_assoc, mul_comm half (2 : Fin (2 * k + 1)), h2inv, one_mul]
      right_inv := fun j ↦ by dsimp only; rw [← mul_assoc, h2inv, one_mul] }
  let eTotal := eTwo.trans eMatch
  refine { toEquiv := eTotal.symm, map_rel_iff' := fun {M₁ M₂} ↦ ?_ }
  obtain ⟨i, rfl⟩ := eTotal.surjective M₁
  obtain ⟨j, rfl⟩ := eTotal.surjective M₂
  rw [eTotal.symm_apply_apply, eTotal.symm_apply_apply]
  change (cycleGraph (2 * k + 1)).Adj i j ↔
    (matchingGraph (cycleGraph (2 * k + 1)) k).Adj
      (cycleMatching k hk (2 * i)) (cycleMatching k hk (2 * j))
  rw [cycleMatching_adj_iff, cycleGraph_adj_iff_three_le (by omega)]
  constructor
  · rintro (h | h)
    · right; rw [h, mul_add, mul_one]
    · left; rw [h, mul_add, mul_one]
  · rintro (h | h)
    · right; apply eTwo.injective
      change (2 : Fin (2 * k + 1)) * i = 2 * (j + 1)
      rw [mul_add, mul_one, h]
    · left; apply eTwo.injective
      change (2 : Fin (2 * k + 1)) * j = 2 * (i + 1)
      rw [mul_add, mul_one, h]

/-- Part of Lemma `lem:odd-cycles`: for `k ≥ 2` (when `cycleGraph (2 * k + 1)` is triangle-free),
`bellGraph (cycleGraph (2 * k + 1))ᶜ (k + 1)` is isomorphic to `cycleGraph (2 * k + 1)`. -/
noncomputable def bellGraphComplCycleIso (k : ℕ) (hk : 2 ≤ k) :
    bellGraph (cycleGraph (2 * k + 1))ᶜ (k + 1) ≃g cycleGraph (2 * k + 1) :=
  let hcf : (cycleGraph (2 * k + 1)).CliqueFree 3 := cliqueFree_cycleGraph_three (by omega)
  let hk' : k ≤ Fintype.card (Fin (2 * k + 1)) := by rw [Fintype.card_fin]; omega
  have heq : Fintype.card (Fin (2 * k + 1)) - k = k + 1 := by rw [Fintype.card_fin]; omega
  let eMatch := (matchingGraphBellGraphIso (cycleGraph (2 * k + 1)) hcf k hk').symm
  let eCast : bellGraph (cycleGraph (2 * k + 1))ᶜ (k + 1) ≃g
      bellGraph (cycleGraph (2 * k + 1))ᶜ (Fintype.card (Fin (2 * k + 1)) - k) := by
    rw [heq]
  (eCast.trans eMatch).trans (matchingGraphCycleIso k (by omega))

/-- Lemma `lem:odd-cycles`: every odd cycle `cycleGraph (2 * k + 1)` (`k ≥ 1`) is realizable as a
Bell coloring graph on a finite vertex set. -/
theorem isBellRealizable_odd_cycle (k : ℕ) (hk : 1 ≤ k) :
    IsBellRealizableFinite (cycleGraph (2 * k + 1)) := by
  rw [isBellRealizableFinite_iff]
  rcases eq_or_lt_of_le hk with rfl | hgt
  · have hk3 : completeGraph (Fin 3) ≃g cycleGraph 3 :=
      { toEquiv := Equiv.refl (Fin 3)
        map_rel_iff' := by rw [cycleGraph_three_eq_top]; intro a b; rfl }
    let G4 : SimpleGraph (Fin 4) :=
      (completeGraph (Fin 3) ⊕g completeGraph (Fin 1)).map finSumFinEquiv.toEmbedding
    have hG4 : (completeGraph (Fin 3) ⊕g completeGraph (Fin 1)) ≃g G4 :=
      { toEquiv := finSumFinEquiv
        map_rel_iff' := fun {a b} ↦ by
          change (SimpleGraph.map finSumFinEquiv.toEmbedding _).Adj _ _ ↔ _
          rw [SimpleGraph.map_adj]
          exact ⟨fun ⟨x, y, hxy, hx, hy⟩ ↦
              (finSumFinEquiv.injective hx) ▸ (finSumFinEquiv.injective hy) ▸ hxy,
            fun h ↦ ⟨a, b, h, rfl, rfl⟩⟩ }
    exact ⟨4, G4, 3, ⟨(bellGraphCongr hG4.symm 3).trans (bellGraphK3SumK1ThreeIso.trans hk3)⟩⟩
  · exact ⟨2 * k + 1, (cycleGraph (2 * k + 1))ᶜ, k + 1, ⟨bellGraphComplCycleIso k hgt⟩⟩

/-- Concrete witness for the `k = 1` boundary case of `lem:odd-cycles`: `cycleGraph 3` is not
triangle-free, and `bellGraph (cycleGraph 3)ᶜ 2` is isomorphic to `completeGraph (Fin 4)`. -/
noncomputable def bellGraphComplCycleThreeIsoK4 :
    bellGraph (cycleGraph 3)ᶜ 2 ≃g completeGraph (Fin 4) :=
  let hc : (cycleGraph 3)ᶜ = (⊥ : SimpleGraph (Fin 3)) := by
    rw [cycleGraph_three_eq_top, compl_top]
  let e : (cycleGraph 3)ᶜ ≃g (⊥ : SimpleGraph (Fin 3)) :=
    { toEquiv := Equiv.refl (Fin 3)
      map_rel_iff' := by rw [hc]; intro a b; rfl }
  (bellGraphCongr e 2).trans bellGraphBotFin3TwoIso

/-- Concrete witness for the `k = 1` boundary case of `lem:odd-cycles`:
`bellGraph (cycleGraph 3)ᶜ 2` is not isomorphic to `cycleGraph 3`. -/
theorem isEmpty_bellGraphComplCycleThreeIsoCycleThree :
    IsEmpty (bellGraph (cycleGraph 3)ᶜ 2 ≃g cycleGraph 3) := by
  refine ⟨fun Φ ↦ ?_⟩
  have heq : Fintype.card (Fin 4) = Fintype.card (Fin 3) := by
    classical
    exact Fintype.card_congr (bellGraphComplCycleThreeIsoK4.symm.toEquiv.trans Φ.toEquiv)
  simp at heq

end Papers.arxiv_2512_10177

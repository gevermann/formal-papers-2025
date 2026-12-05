module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swathi Shetty, Sayinath Udupa N. V., B. R.
   Rakshith, "On Coalition Graphs and Coalition Count of Graphs", arXiv:2511.21112 (v1),
   https://arxiv.org/abs/2511.21112. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Coalition
public import PaperLib.Combinatorics.Domination.Join
public import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Coalition Graph Realizations and Section 2 Order-Size Analysis

This module formalizes Section 2 of Swathi Shetty, Sayinath Udupa N. V., and B. R. Rakshith,
*On Coalition Graphs and Coalition Count of Graphs* (`arXiv:2511.21112v1`), proving in Lean with
standard axioms that every finite simple graph arises up to isomorphism as the coalition graph
$CG(H, \pi)$ of a finite simple graph $H$ and a coalition partition $\pi$ of $H$, together with
the explicit even-clique-plus-isolates construction and exact small-order analyses of the
accompanying order and size formulas.

## Main declarations

- **Universal coalition-graph realization**: `Papers.arxiv_2511_21112.RealizationVert`,
  `Papers.arxiv_2511_21112.realizationGraph`, `Papers.arxiv_2511_21112.realizationPartition`,
  `Papers.arxiv_2511_21112.isCoalitionPartition_realizationPartition`,
  `Papers.arxiv_2511_21112.realizationCoalitionGraphIso`,
  `Papers.arxiv_2511_21112.exists_isCoalitionPartition_coalitionGraph_iso`.
- **Even-clique-plus-isolates realization**: `Papers.arxiv_2511_21112.cocktailPartyFin`,
  `Papers.arxiv_2511_21112.evenCliqueIsolatesGraph`,
  `Papers.arxiv_2511_21112.card_evenCliqueIsolatesGraph_verts`,
  `Papers.arxiv_2511_21112.card_edgeFinset_evenCliqueIsolatesGraph`,
  `Papers.arxiv_2511_21112.isCoalitionPartition_bot_evenCliqueIsolatesGraph`,
  `Papers.arxiv_2511_21112.evenCliqueIsolatesGraphCoalitionGraphIso`.
- **Order and size formula witnesses**:
  `Papers.arxiv_2511_21112.card_edgeFinset_evenCliqueIsolatesGraph_one_two`,
  `Papers.arxiv_2511_21112.not_exists_card_four_coalitionGraph_iso_top_three`,
  `Papers.arxiv_2511_21112.exists_card_five_coalitionGraph_iso_top_three`.

## Source correspondence

Corresponds to Section 2 (`Coalition graphs`, lines 152--180) of `arXiv:2511.21112v1`:
- Universal realization theorem (lines 157--159):
  `exists_isCoalitionPartition_coalitionGraph_iso`, witnessed constructively via
  `realizationGraph`, `realizationPartition`, `isCoalitionPartition_realizationPartition`, and
  `realizationCoalitionGraphIso`.
- Case 1 even-clique-plus-isolates construction $G \cong K_{2k} \cup t K_1$ (lines 162--164):
  `cocktailPartyFin`, `evenCliqueIsolatesGraph`, `isCoalitionPartition_bot_evenCliqueIsolatesGraph`,
  `evenCliqueIsolatesGraphCoalitionGraphIso`, `card_evenCliqueIsolatesGraph_verts`, and
  `card_edgeFinset_evenCliqueIsolatesGraph`.
- Accompanying order and size table analysis (lines 165, 173--180):
  `card_edgeFinset_evenCliqueIsolatesGraph_one_two`,
  `not_exists_card_four_coalitionGraph_iso_top_three`, and
  `exists_card_five_coalitionGraph_iso_top_three`.
-/

public section

universe u

namespace Papers.arxiv_2511_21112

/-! ### 1. Universal Coalition-Graph Realization -/

section Realization

/-- Non-isolated vertices of a simple graph `G`. -/
abbrev NonIsolatedVert {V : Type u} (G : SimpleGraph V) : Type u :=
  {u : V // ¬ G.IsIsolated u}

/-- Finite type instance on `NonIsolatedVert G` for any finite graph `G`. -/
noncomputable scoped instance instFintypeNonIsolatedVert
    {V : Type u} [Fintype V] (G : SimpleGraph V) : Fintype (NonIsolatedVert G) := by
  classical
  exact Subtype.fintype fun u ↦ ¬ G.IsIsolated u

/-- Unordered pairs of distinct non-isolated non-adjacent vertices of `G` (the non-edges of the
induced subgraph on non-isolated vertices). -/
abbrev NonIsolatedNonEdge {V : Type u} (G : SimpleGraph V) : Type u :=
  {e : Finset V //
    e.card = 2 ∧ (∀ x ∈ e, ¬ G.IsIsolated x) ∧ ∀ x ∈ e, ∀ y ∈ e, ¬ G.Adj x y}

/-- Finite type instance on `NonIsolatedNonEdge G` for any finite graph `G`. -/
noncomputable scoped instance instFintypeNonIsolatedNonEdge
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Fintype (NonIsolatedNonEdge G) := by
  classical
  exact Subtype.fintype _

/-- Auxiliary vertices in the universal coalition-graph realization of `G`: one vertex `.inl u` for
each non-isolated vertex `u` of `G` preventing its fiber from dominating alone, and one vertex
`.inr e` for each non-edge `e` on the non-isolated vertices preventing the union of the two
corresponding fibers from dominating. -/
abbrev RealizationAux {V : Type u} (G : SimpleGraph V) : Type u :=
  NonIsolatedVert G ⊕ NonIsolatedNonEdge G

/-- Explicit vertex carrier of the universal coalition-graph realization of `G : SimpleGraph V`:
the disjoint sum of the base vertices `V` and the auxiliary vertices `RealizationAux G`. -/
abbrev RealizationVert {V : Type u} (G : SimpleGraph V) : Type u :=
  V ⊕ RealizationAux G

/-- Finite type instance on `RealizationVert G` for any finite graph `G`. -/
noncomputable scoped instance instFintypeRealizationVert
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Fintype (RealizationVert G) :=
  inferInstance

/-- Decidable equality on `RealizationVert G`. -/
scoped instance instDecidableEqRealizationVert
    {V : Type u} [DecidableEq V] (G : SimpleGraph V) : DecidableEq (RealizationVert G) :=
  inferInstance

private lemma exists_adj_of_nonIsolatedVert {V : Type u} {G : SimpleGraph V}
    (u : NonIsolatedVert G) : ∃ w : V, G.Adj u.1 w ∧ ¬ G.IsIsolated w ∧ w ≠ u.1 := by
  obtain ⟨w, hadj⟩ := G.exists_adj_iff_not_isIsolated.mpr u.2
  exact ⟨w, hadj, hadj.not_isIsolated_right, hadj.ne'⟩

private lemma exists_owner_of_nonIsolatedNonEdge {V : Type u} {G : SimpleGraph V}
    (e : NonIsolatedNonEdge G) : ∃ w : V, ¬ G.IsIsolated w ∧ w ∉ e.1 := by
  obtain ⟨x, hx⟩ : e.1.Nonempty := Finset.card_pos.mp (by rw [e.2.1]; omega)
  obtain ⟨w, hadj⟩ := G.exists_adj_iff_not_isIsolated.mpr (e.2.2.1 x hx)
  refine ⟨w, hadj.not_isIsolated_right, fun hw ↦ e.2.2.2 x hx w hw hadj⟩

private def auxForbidden {V : Type u} {G : SimpleGraph V} :
    RealizationAux G → Finset V
  | .inl u => {u.1}
  | .inr e => e.1

private noncomputable def auxOwner {V : Type u} {G : SimpleGraph V} : RealizationAux G → V
  | .inl u => (exists_adj_of_nonIsolatedVert u).choose
  | .inr e => (exists_owner_of_nonIsolatedNonEdge e).choose

private lemma not_isIsolated_auxOwner {V : Type u} {G : SimpleGraph V} (a : RealizationAux G) :
    ¬ G.IsIsolated (auxOwner a) := by
  cases a with
  | inl u => exact (exists_adj_of_nonIsolatedVert u).choose_spec.2.1
  | inr e => exact (exists_owner_of_nonIsolatedNonEdge e).choose_spec.1

private lemma auxOwner_notMem_auxForbidden {V : Type u} {G : SimpleGraph V}
    (a : RealizationAux G) : auxOwner a ∉ auxForbidden a := by
  cases a with
  | inl u =>
    simpa [auxOwner, auxForbidden] using (exists_adj_of_nonIsolatedVert u).choose_spec.2.2
  | inr e =>
    exact (exists_owner_of_nonIsolatedNonEdge e).choose_spec.2

private noncomputable def partIdx {V : Type u} {G : SimpleGraph V} : RealizationVert G → V
  | .inl v => v
  | .inr a => auxOwner a

@[simp]
private lemma partIdx_inl {V : Type u} {G : SimpleGraph V} (v : V) :
    partIdx (G := G) (.inl v) = v := rfl

@[simp]
private lemma partIdx_inr {V : Type u} {G : SimpleGraph V} (a : RealizationAux G) :
    partIdx (G := G) (.inr a) = auxOwner a := rfl

private noncomputable def realizationFiber {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) : Finset (RealizationVert G) := by
  classical
  exact Finset.univ.filter fun p : RealizationVert G ↦ partIdx p = v

private lemma mem_realizationFiber_iff {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) (p : RealizationVert G) :
    p ∈ realizationFiber G v ↔ partIdx p = v := by
  classical
  simp [realizationFiber]

private lemma inl_mem_realizationFiber {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) : Sum.inl v ∈ realizationFiber G v := by
  rw [mem_realizationFiber_iff, partIdx_inl]

private lemma realizationFiber_nonempty {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) : (realizationFiber G v).Nonempty :=
  ⟨.inl v, inl_mem_realizationFiber G v⟩

private lemma realizationFiber_injective {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Function.Injective (realizationFiber G) := by
  intro u v huv
  have hmem : Sum.inl u ∈ realizationFiber G v :=
    huv ▸ inl_mem_realizationFiber G u
  exact (mem_realizationFiber_iff G v (.inl u)).mp hmem

private lemma realizationFiber_eq_singleton_of_isIsolated {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {w : V} (hw : G.IsIsolated w) :
    realizationFiber G w = {Sum.inl w} := by
  ext p
  rw [mem_realizationFiber_iff, Finset.mem_singleton]
  rcases p with v | a
  · simp [eq_comm]
  · simp only [partIdx_inr, reduceCtorEq, iff_false]
    intro heq
    exact not_isIsolated_auxOwner a (heq ▸ hw)

/-- Explicit vertex partition `realizationPartition G` of `RealizationVert G` into fibers indexed by
the vertices of `G`. -/
noncomputable def realizationPartition {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Finpartition (Finset.univ : Finset (RealizationVert G)) where
  parts := Finset.univ.image (realizationFiber G)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    rw [Finset.mem_coe, Finset.mem_image] at hA hB
    obtain ⟨u, _, rfl⟩ := hA
    obtain ⟨v, _, rfl⟩ := hB
    have huv : u ≠ v := fun h ↦ hAB (congrArg (realizationFiber G) h)
    refine Finset.disjoint_left.mpr fun p hpu hpv ↦ huv ?_
    change p ∈ realizationFiber G u at hpu
    change p ∈ realizationFiber G v at hpv
    rw [mem_realizationFiber_iff] at hpu hpv
    exact hpu.symm.trans hpv
  sup_parts := by
    ext p
    simp [mem_realizationFiber_iff]
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun v ↦ (realizationFiber_nonempty G v).ne_empty

private lemma mem_parts_realizationPartition_iff {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset (RealizationVert G)) :
    A ∈ (realizationPartition G).parts ↔ ∃ v : V, realizationFiber G v = A := by
  simp [realizationPartition]

private noncomputable def realizationPartsEquiv {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : V ≃ (realizationPartition G).parts where
  toFun v := ⟨realizationFiber G v, (mem_parts_realizationPartition_iff G _).mpr ⟨v, rfl⟩⟩
  invFun A := ((mem_parts_realizationPartition_iff G A.1).mp A.2).choose
  left_inv v := realizationFiber_injective G
    ((mem_parts_realizationPartition_iff G (realizationFiber G v)).mp
      ((mem_parts_realizationPartition_iff G _).mpr ⟨v, rfl⟩)).choose_spec
  right_inv A := Subtype.ext ((mem_parts_realizationPartition_iff G A.1).mp A.2).choose_spec

private noncomputable def realizationAdj {V : Type u} (G : SimpleGraph V) :
    RealizationVert G → RealizationVert G → Prop
  | .inl u, .inl v => u ≠ v
  | .inl z, .inr a => G.IsIsolated z ∨ (z ∉ auxForbidden a ∧ z ≠ auxOwner a)
  | .inr a, .inl z => G.IsIsolated z ∨ (z ∉ auxForbidden a ∧ z ≠ auxOwner a)
  | .inr _, .inr _ => False

/-- Explicit simple graph `realizationGraph G` on `RealizationVert G` realizing `G` as its coalition
graph with respect to `realizationPartition G`. -/
noncomputable def realizationGraph {V : Type u} (G : SimpleGraph V) :
    SimpleGraph (RealizationVert G) where
  Adj := realizationAdj G
  symm := ⟨fun p q hpq ↦ by
    cases p <;> cases q
    · exact hpq.symm
    · exact hpq
    · exact hpq
    · exact hpq⟩
  loopless := ⟨fun p hp ↦ by
    cases p with
    | inl u => exact hp rfl
    | inr a => exact hp⟩

private lemma realizationGraph_adj_def {V : Type u} (G : SimpleGraph V)
    (p q : RealizationVert G) :
    (realizationGraph G).Adj p q ↔ realizationAdj G p q := Iff.rfl

private lemma isDominatingSet_realizationFiber_of_isIsolated {V : Type u} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {w : V} (hw : G.IsIsolated w) :
    (realizationGraph G).IsDominatingSet ((realizationFiber G w : Finset (RealizationVert G)) :
      Set (RealizationVert G)) := by
  rw [realizationFiber_eq_singleton_of_isIsolated hw, SimpleGraph.isDominatingSet_iff]
  intro p hp
  have hne : p ≠ Sum.inl w := by simpa using hp
  refine ⟨Sum.inl w, by simp, ?_⟩
  rw [realizationGraph_adj_def]
  rcases p with v | a
  · exact fun heq ↦ hne (congrArg Sum.inl heq)
  · exact Or.inl hw

private lemma not_isDominatingSet_realizationFiber_of_not_isIsolated {V : Type u} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {u : V} (hu : ¬ G.IsIsolated u) :
    ¬ (realizationGraph G).IsDominatingSet ((realizationFiber G u : Finset (RealizationVert G)) :
      Set (RealizationVert G)) := by
  rw [SimpleGraph.isDominatingSet_iff]
  intro hdom
  let a : RealizationAux G := .inl ⟨u, hu⟩
  have ha_notMem : (Sum.inr a : RealizationVert G) ∉
      ((realizationFiber G u : Finset (RealizationVert G)) : Set (RealizationVert G)) := by
    rw [Finset.mem_coe, mem_realizationFiber_iff, partIdx_inr]
    simpa [a, auxForbidden] using auxOwner_notMem_auxForbidden a
  obtain ⟨q, hq_mem, hadj⟩ := hdom (.inr a) ha_notMem
  rw [Finset.mem_coe, mem_realizationFiber_iff] at hq_mem
  rw [realizationGraph_adj_def] at hadj
  rcases q with z | b
  · rw [partIdx_inl] at hq_mem
    subst hq_mem
    rcases hadj with hiso | ⟨hforb, _⟩
    · exact hu hiso
    · exact hforb (by simp [a, auxForbidden])
  · exact hadj

private lemma isDominatingSet_union_realizationFiber_iff {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {x y : V} (hx : ¬ G.IsIsolated x) (hy : ¬ G.IsIsolated y) (hxy : x ≠ y) :
    (realizationGraph G).IsDominatingSet
      (((realizationFiber G x : Finset (RealizationVert G)) : Set (RealizationVert G)) ∪
        ((realizationFiber G y : Finset (RealizationVert G)) : Set (RealizationVert G))) ↔
      G.Adj x y := by
  constructor
  · intro hdom
    by_contra hnadj
    let pair : Finset V := {x, y}
    have hcard : pair.card = 2 := Finset.card_pair hxy
    have hnoniso : ∀ z ∈ pair, ¬ G.IsIsolated z := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hx
      · rw [Finset.mem_singleton.mp hz']
        exact hy
    have hno_adj : ∀ z₁ ∈ pair, ∀ z₂ ∈ pair, ¬ G.Adj z₁ z₂ := by
      intro z₁ hz₁ z₂ hz₂
      rcases Finset.mem_insert.mp hz₁ with h1 | hz₁' <;>
        rcases Finset.mem_insert.mp hz₂ with h2 | hz₂'
      · rw [h1, h2]; exact G.loopless.irrefl x
      · rw [h1, Finset.mem_singleton.mp hz₂']; exact hnadj
      · rw [Finset.mem_singleton.mp hz₁', h2]; exact fun h ↦ hnadj h.symm
      · rw [Finset.mem_singleton.mp hz₁', Finset.mem_singleton.mp hz₂']
        exact G.loopless.irrefl y
    let e : NonIsolatedNonEdge G := ⟨pair, hcard, hnoniso, hno_adj⟩
    let a : RealizationAux G := .inr e
    have hown_not_pair : auxOwner a ∉ pair := auxOwner_notMem_auxForbidden a
    have ha_notMem : (Sum.inr a : RealizationVert G) ∉
        (((realizationFiber G x : Finset (RealizationVert G)) : Set (RealizationVert G)) ∪
          ((realizationFiber G y : Finset (RealizationVert G)) : Set (RealizationVert G))) := by
      rintro (hmx | hmy)
      · rw [Finset.mem_coe, mem_realizationFiber_iff, partIdx_inr] at hmx
        exact hown_not_pair (by simp [pair, hmx])
      · rw [Finset.mem_coe, mem_realizationFiber_iff, partIdx_inr] at hmy
        exact hown_not_pair (by simp [pair, hmy])
    obtain ⟨q, hq_mem, hadj⟩ :=
      (SimpleGraph.isDominatingSet_iff _ _).mp hdom (.inr a) ha_notMem
    rw [realizationGraph_adj_def] at hadj
    rcases q with z | b
    · have hz_pair : z ∈ pair := by
        rcases hq_mem with hzx | hzy
        · rw [Finset.mem_coe, mem_realizationFiber_iff, partIdx_inl] at hzx
          simp [pair, hzx]
        · rw [Finset.mem_coe, mem_realizationFiber_iff, partIdx_inl] at hzy
          simp [pair, hzy]
      rcases hadj with hiso | ⟨hforb, _⟩
      · exact hnoniso z hz_pair hiso
      · exact hforb hz_pair
    · exact hadj
  · intro hadj
    rw [SimpleGraph.isDominatingSet_iff]
    intro p hp
    rcases p with v | a
    · by_cases hvx : v = x
      · subst hvx
        exact absurd (Or.inl (inl_mem_realizationFiber G v)) hp
      · refine ⟨Sum.inl x, Or.inl (inl_mem_realizationFiber G x), ?_⟩
        rw [realizationGraph_adj_def]
        exact hvx
    · have hown_ne_x : auxOwner a ≠ x := fun h ↦
        hp (Or.inl ((mem_realizationFiber_iff G x (.inr a)).mpr h))
      have hown_ne_y : auxOwner a ≠ y := fun h ↦
        hp (Or.inr ((mem_realizationFiber_iff G y (.inr a)).mpr h))
      have hnot_both : ¬ (x ∈ auxForbidden a ∧ y ∈ auxForbidden a) := by
        rintro ⟨hxF, hyF⟩
        cases a with
        | inl u =>
          rw [auxForbidden, Finset.mem_singleton] at hxF hyF
          exact hxy (hxF.trans hyF.symm)
        | inr e =>
          exact e.2.2.2 x hxF y hyF hadj
      by_cases hxF : x ∈ auxForbidden a
      · have hyF : y ∉ auxForbidden a := fun hyF ↦ hnot_both ⟨hxF, hyF⟩
        refine ⟨Sum.inl y, Or.inr (inl_mem_realizationFiber G y), ?_⟩
        rw [realizationGraph_adj_def]
        exact Or.inr ⟨hyF, hown_ne_y.symm⟩
      · refine ⟨Sum.inl x, Or.inl (inl_mem_realizationFiber G x), ?_⟩
        rw [realizationGraph_adj_def]
        exact Or.inr ⟨hxF, hown_ne_x.symm⟩

private lemma isCoalition_realizationFiber_iff {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x y : V) :
    (realizationGraph G).IsCoalition
      ((realizationFiber G x : Finset (RealizationVert G)) : Set (RealizationVert G))
      ((realizationFiber G y : Finset (RealizationVert G)) : Set (RealizationVert G)) ↔
      G.Adj x y := by
  rw [SimpleGraph.isCoalition_iff]
  constructor
  · rintro ⟨hdisj, hnx, hny, hdom⟩
    have hx : ¬ G.IsIsolated x := fun hiso ↦
      hnx (isDominatingSet_realizationFiber_of_isIsolated hiso)
    have hy : ¬ G.IsIsolated y := fun hiso ↦
      hny (isDominatingSet_realizationFiber_of_isIsolated hiso)
    have hxy : x ≠ y := fun heq ↦ by
      subst heq
      exact Set.disjoint_left.mp hdisj (inl_mem_realizationFiber G x) (inl_mem_realizationFiber G x)
    exact (isDominatingSet_union_realizationFiber_iff hx hy hxy).mp hdom
  · intro hadj
    have hx : ¬ G.IsIsolated x := hadj.not_isIsolated_left
    have hy : ¬ G.IsIsolated y := hadj.not_isIsolated_right
    have hxy : x ≠ y := hadj.ne
    have hdisj : Disjoint
        ((realizationFiber G x : Finset (RealizationVert G)) : Set (RealizationVert G))
        ((realizationFiber G y : Finset (RealizationVert G)) : Set (RealizationVert G)) := by
      rw [Finset.disjoint_coe]
      refine Finset.disjoint_left.mpr fun p hpx hpy ↦ hxy ?_
      rw [mem_realizationFiber_iff] at hpx hpy
      exact hpx.symm.trans hpy
    exact ⟨hdisj,
      not_isDominatingSet_realizationFiber_of_not_isIsolated hx,
      not_isDominatingSet_realizationFiber_of_not_isIsolated hy,
      (isDominatingSet_union_realizationFiber_iff hx hy hxy).mpr hadj⟩

/-- The fiber partition `realizationPartition G` is a coalition partition of `realizationGraph G`.
-/
theorem isCoalitionPartition_realizationPartition {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    (realizationGraph G).IsCoalitionPartition (realizationPartition G) := by
  rw [SimpleGraph.isCoalitionPartition_iff]
  refine ⟨fun A hA hnA ↦ ?_, fun A hA hdomA ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := (mem_parts_realizationPartition_iff G A).mp hA
    have hu : ¬ G.IsIsolated u := fun hiso ↦
      hnA (isDominatingSet_realizationFiber_of_isIsolated hiso)
    obtain ⟨v, hadj⟩ := G.exists_adj_iff_not_isIsolated.mpr hu
    exact ⟨realizationFiber G v, (mem_parts_realizationPartition_iff G _).mpr ⟨v, rfl⟩,
      (isCoalition_realizationFiber_iff G u v).mpr hadj⟩
  · obtain ⟨w, rfl⟩ := (mem_parts_realizationPartition_iff G A).mp hA
    by_cases hw : G.IsIsolated w
    · rw [realizationFiber_eq_singleton_of_isIsolated hw, Finset.card_singleton]
    · exact absurd hdomA (not_isDominatingSet_realizationFiber_of_not_isIsolated hw)

/-- Explicit graph isomorphism `(realizationGraph G).coalitionGraph (realizationPartition G) ≃g G`
identifying each fiber of `realizationPartition G` with its indexing vertex in `G`. -/
noncomputable def realizationCoalitionGraphIso {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    (realizationGraph G).coalitionGraph (realizationPartition G) ≃g G :=
  ⟨(realizationPartsEquiv G).symm, by
    intro A B
    obtain ⟨x, rfl⟩ := (realizationPartsEquiv G).surjective A
    obtain ⟨y, rfl⟩ := (realizationPartsEquiv G).surjective B
    simp only [Equiv.symm_apply_apply, SimpleGraph.coalitionGraph_adj_iff]
    exact (isCoalition_realizationFiber_iff G x y).symm⟩

/-- Every finite simple graph `G` is isomorphic to the coalition graph `H.coalitionGraph π` of some
finite simple graph `H` with respect to a coalition partition `π` of `H`. -/
theorem exists_isCoalitionPartition_coalitionGraph_iso {V : Type u} [Finite V]
    (G : SimpleGraph V) :
    ∃ (W : Type u) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W)
      (π : Finpartition (Finset.univ : Finset W)),
      H.IsCoalitionPartition π ∧ Nonempty (H.coalitionGraph π ≃g G) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  exact ⟨RealizationVert G, instFintypeRealizationVert G, instDecidableEqRealizationVert G,
    realizationGraph G, realizationPartition G,
    isCoalitionPartition_realizationPartition G, ⟨realizationCoalitionGraphIso G⟩⟩

end Realization

/-! ### 2. Even-Clique-Plus-Isolates Construction and Order-Size Analysis -/

section EvenCliqueIsolates

/-- The cocktail party graph $K_{2k} - M$ on `Fin (2 * k)` obtained from the complete graph by
deleting the `k` disjoint matching edges `{2 * i, 2 * i + 1}`. -/
@[expose]
def cocktailPartyFin (k : ℕ) : SimpleGraph (Fin (2 * k)) where
  Adj u v := u.1 / 2 ≠ v.1 / 2
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

/-- Definitional unfolding of adjacency in `cocktailPartyFin k`. -/
lemma cocktailPartyFin_adj_def (k : ℕ) (u v : Fin (2 * k)) :
    (cocktailPartyFin k).Adj u v = (u.1 / 2 ≠ v.1 / 2) := rfl

@[simp, grind =]
lemma cocktailPartyFin_adj_iff {k : ℕ} (u v : Fin (2 * k)) :
    (cocktailPartyFin k).Adj u v ↔ u.1 / 2 ≠ v.1 / 2 := Iff.rfl

/-- Decidable adjacency instance for `cocktailPartyFin`. -/
scoped instance instDecidableRelCocktailPartyFinAdj (k : ℕ) :
    DecidableRel (cocktailPartyFin k).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 / 2 ≠ v.1 / 2))

private def cocktailMate {k : ℕ} (u : Fin (2 * k)) : Fin (2 * k) :=
  ⟨2 * (u.1 / 2) + (1 - u.1 % 2), by omega⟩

private lemma cocktailMate_ne {k : ℕ} (u : Fin (2 * k)) : cocktailMate u ≠ u := by
  intro heq
  have hval := congrArg Fin.val heq
  dsimp [cocktailMate] at hval
  omega

private lemma cocktailMate_div_two {k : ℕ} (u : Fin (2 * k)) :
    (cocktailMate u).1 / 2 = u.1 / 2 := by
  dsimp [cocktailMate]
  omega

private lemma eq_or_eq_cocktailMate_of_div_two_eq {k : ℕ} {u v : Fin (2 * k)}
    (h : u.1 / 2 = v.1 / 2) : v = u ∨ v = cocktailMate u := by
  by_cases hmod : v.1 % 2 = u.1 % 2
  · left
    ext
    omega
  · right
    ext
    dsimp [cocktailMate]
    omega

private lemma degree_cocktailPartyFin {k : ℕ} (u : Fin (2 * k)) :
    (cocktailPartyFin k).degree u = 2 * k - 2 := by
  have hu : u.1 < 2 * k := u.2
  have hk : 1 ≤ k := by omega
  have hset : (cocktailPartyFin k).neighborFinset u =
      (Finset.univ.erase u).erase (cocktailMate u) := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, cocktailPartyFin_adj_iff, Finset.mem_erase,
      Finset.mem_univ, and_true]
    constructor
    · intro hdiv
      refine ⟨fun hvm ↦ hdiv ?_, fun hvu ↦ hdiv (hvu ▸ rfl)⟩
      rw [hvm, cocktailMate_div_two]
    · rintro ⟨hvm, hvu⟩ hdiv
      rcases eq_or_eq_cocktailMate_of_div_two_eq hdiv with rfl | rfl
      · exact hvu rfl
      · exact hvm rfl
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hset]
  have hm_mem : cocktailMate u ∈ Finset.univ.erase u :=
    Finset.mem_erase.mpr ⟨cocktailMate_ne u, Finset.mem_univ _⟩
  have hc1 := Finset.card_erase_add_one hm_mem
  have hc2 := Finset.card_erase_add_one (Finset.mem_univ u)
  rw [Finset.card_univ, Fintype.card_fin] at hc2
  omega

private lemma card_edgeFinset_cocktailPartyFin (k : ℕ) :
    (cocktailPartyFin k).edgeFinset.card = (2 * k).choose 2 - k := by
  have h2 : 2 * (cocktailPartyFin k).edgeFinset.card = 2 * ((2 * k).choose 2 - k) := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
    rcases k with _ | k'
    · simp
    · simp_rw [degree_cocktailPartyFin]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hchoose : (2 * (k' + 1)).choose 2 = (k' + 1) * (2 * (k' + 1) - 1) := by
        rw [Nat.choose_two_right, Nat.mul_assoc]
        exact Nat.mul_div_cancel_left _ (by omega)
      rw [hchoose]
      have hge : k' + 1 ≤ (k' + 1) * (2 * (k' + 1) - 1) := by
        have h1 : 1 ≤ 2 * (k' + 1) - 1 := by omega
        exact le_mul_of_one_le_right (Nat.zero_le _) h1
      zify [hge, (by omega : 2 ≤ 2 * (k' + 1)), (by omega : 1 ≤ 2 * (k' + 1))]
      ring
  omega

/-- Explicit Case 1 realization graph `(cocktailPartyFin k).join (⊤ : SimpleGraph (Fin t))` on
`Fin (2 * k) ⊕ Fin t` whose singleton partition realizes $K_{2k} \cup t K_1$. -/
@[expose]
def evenCliqueIsolatesGraph (k t : ℕ) : SimpleGraph (Fin (2 * k) ⊕ Fin t) :=
  (cocktailPartyFin k).join (⊤ : SimpleGraph (Fin t))

/-- Definitional unfolding of `evenCliqueIsolatesGraph`. -/
lemma evenCliqueIsolatesGraph_def (k t : ℕ) :
    evenCliqueIsolatesGraph k t = (cocktailPartyFin k).join (⊤ : SimpleGraph (Fin t)) := rfl

/-- Decidable adjacency instance for `evenCliqueIsolatesGraph`. -/
scoped instance instDecidableRelEvenCliqueIsolatesGraphAdj (k t : ℕ) :
    DecidableRel (evenCliqueIsolatesGraph k t).Adj :=
  SimpleGraph.instDecidableRelJoinAdj (cocktailPartyFin k) (⊤ : SimpleGraph (Fin t))

/-- Order of `evenCliqueIsolatesGraph k t`: `2 * k + t`. -/
theorem card_evenCliqueIsolatesGraph_verts (k t : ℕ) :
    Fintype.card (Fin (2 * k) ⊕ Fin t) = 2 * k + t := by
  simp

/-- Exact edge count of `evenCliqueIsolatesGraph k t`:
$\binom{2k}{2} - k + t \cdot (2k) + \binom{t}{2}$. -/
theorem card_edgeFinset_evenCliqueIsolatesGraph (k t : ℕ) :
    (evenCliqueIsolatesGraph k t).edgeFinset.card =
      (2 * k).choose 2 - k + t * (2 * k) + t.choose 2 := by
  change ((cocktailPartyFin k).join (⊤ : SimpleGraph (Fin t))).edgeFinset.card = _
  rw [SimpleGraph.card_edgeFinset_join, card_edgeFinset_cocktailPartyFin,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Fintype.card_fin]
  ring

private lemma isDominatingSet_singleton_inr_evenCliqueIsolatesGraph {k t : ℕ} (j : Fin t) :
    (evenCliqueIsolatesGraph k t).IsDominatingSet
      (({Sum.inr j} : Finset (Fin (2 * k) ⊕ Fin t)) : Set (Fin (2 * k) ⊕ Fin t)) := by
  rw [SimpleGraph.isDominatingSet_iff]
  rintro (u | j') hx
  · exact ⟨.inr j, by simp, SimpleGraph.join_adj_inl_inr u j⟩
  · have hne : j' ≠ j := fun h ↦ hx (by simp [h])
    exact ⟨.inr j, by simp, SimpleGraph.join_adj_inr.mpr hne⟩

private lemma not_isDominatingSet_singleton_inl_evenCliqueIsolatesGraph {k t : ℕ}
    (u : Fin (2 * k)) :
    ¬ (evenCliqueIsolatesGraph k t).IsDominatingSet
      (({Sum.inl u} : Finset (Fin (2 * k) ⊕ Fin t)) : Set (Fin (2 * k) ⊕ Fin t)) := by
  rw [SimpleGraph.isDominatingSet_iff]
  intro hdom
  have hm_notMem : (Sum.inl (cocktailMate u) : Fin (2 * k) ⊕ Fin t) ∉
      (({Sum.inl u} : Finset (Fin (2 * k) ⊕ Fin t)) : Set (Fin (2 * k) ⊕ Fin t)) := by
    simpa using cocktailMate_ne u
  obtain ⟨y, hy, hadj⟩ := hdom (.inl (cocktailMate u)) hm_notMem
  have hy_eq : y = .inl u := by simpa using hy
  subst hy_eq
  rw [evenCliqueIsolatesGraph_def, SimpleGraph.join_adj_inl, cocktailPartyFin_adj_iff] at hadj
  exact hadj (cocktailMate_div_two u)

private lemma isDominatingSet_pair_inl_evenCliqueIsolatesGraph {k t : ℕ}
    {u v : Fin (2 * k)} (huv : u ≠ v) :
    (evenCliqueIsolatesGraph k t).IsDominatingSet
      ((({Sum.inl u} : Finset (Fin (2 * k) ⊕ Fin t)) : Set (Fin (2 * k) ⊕ Fin t)) ∪
        (({Sum.inl v} : Finset (Fin (2 * k) ⊕ Fin t)) : Set (Fin (2 * k) ⊕ Fin t))) := by
  rw [SimpleGraph.isDominatingSet_iff]
  rintro (x | j) hx
  · by_cases hdiv : x.1 / 2 ≠ u.1 / 2
    · exact ⟨.inl u, Or.inl (by simp), SimpleGraph.join_adj_inl.mpr hdiv⟩
    · push Not at hdiv
      have hdiv_v : x.1 / 2 ≠ v.1 / 2 := by
        intro hv
        rcases eq_or_eq_cocktailMate_of_div_two_eq hdiv.symm with rfl | rfl
        · exact hx (Or.inl (by simp))
        · rcases eq_or_eq_cocktailMate_of_div_two_eq (hdiv.symm.trans hv) with rfl | rfl
          · exact huv rfl
          · exact hx (Or.inr (by simp))
      exact ⟨.inl v, Or.inr (by simp), SimpleGraph.join_adj_inl.mpr hdiv_v⟩
  · exact ⟨.inl u, Or.inl (by simp), SimpleGraph.join_adj_inr_inl j u⟩

private lemma isCoalition_singleton_evenCliqueIsolatesGraph_iff {k t : ℕ}
    (x y : Fin (2 * k) ⊕ Fin t) :
    (evenCliqueIsolatesGraph k t).IsCoalition
      (({x} : Finset (Fin (2 * k) ⊕ Fin t)) : Set (Fin (2 * k) ⊕ Fin t))
      (({y} : Finset (Fin (2 * k) ⊕ Fin t)) : Set (Fin (2 * k) ⊕ Fin t)) ↔
      ((⊤ : SimpleGraph (Fin (2 * k))) ⊕g (⊥ : SimpleGraph (Fin t))).Adj x y := by
  rw [SimpleGraph.isCoalition_iff]
  rcases x with u | i <;> rcases y with v | j
  · simp only [SimpleGraph.sum_adj_inl, SimpleGraph.top_adj]
    constructor
    · rintro ⟨hdisj, _, _, _⟩ huv
      subst huv
      rw [Finset.disjoint_coe, Finset.disjoint_singleton] at hdisj
      exact hdisj rfl
    · intro huv
      refine ⟨?_, not_isDominatingSet_singleton_inl_evenCliqueIsolatesGraph u,
        not_isDominatingSet_singleton_inl_evenCliqueIsolatesGraph v,
        isDominatingSet_pair_inl_evenCliqueIsolatesGraph huv⟩
      rw [Finset.disjoint_coe, Finset.disjoint_singleton]
      exact fun h ↦ huv (Sum.inl.inj h)
  · simp only [SimpleGraph.sum_adj, iff_false]
    rintro ⟨_, _, hnr, _⟩
    exact hnr (isDominatingSet_singleton_inr_evenCliqueIsolatesGraph j)
  · simp only [SimpleGraph.sum_adj, iff_false]
    rintro ⟨_, hnl, _, _⟩
    exact hnl (isDominatingSet_singleton_inr_evenCliqueIsolatesGraph i)
  · simp only [SimpleGraph.sum_adj_inr, SimpleGraph.bot_adj, iff_false]
    rintro ⟨_, hnl, _, _⟩
    exact hnl (isDominatingSet_singleton_inr_evenCliqueIsolatesGraph i)

/-- The discrete singleton partition `⊥` is a coalition partition of `evenCliqueIsolatesGraph k t`
for all `k, t : ℕ` (including `1 ≤ k`, `k = 0 ∧ 1 ≤ t`, and the empty boundary `k = 0, t = 0`). -/
theorem isCoalitionPartition_bot_evenCliqueIsolatesGraph (k t : ℕ) :
    (evenCliqueIsolatesGraph k t).IsCoalitionPartition
      (⊥ : Finpartition (Finset.univ : Finset (Fin (2 * k) ⊕ Fin t))) := by
  rw [SimpleGraph.isCoalitionPartition_iff]
  refine ⟨fun A hA hnA ↦ ?_, fun A hA _ ↦ ?_⟩
  · obtain ⟨x, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA
    rcases x with u | j
    · refine ⟨{.inl (cocktailMate u)}, Finpartition.mem_bot_iff.mpr ⟨_, Finset.mem_univ _, rfl⟩, ?_⟩
      rw [isCoalition_singleton_evenCliqueIsolatesGraph_iff]
      simp [(cocktailMate_ne u).symm]
    · exact absurd (isDominatingSet_singleton_inr_evenCliqueIsolatesGraph j) hnA
  · obtain ⟨x, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA
    simp

private noncomputable def botPartsEquiv {α : Type*} [Fintype α] [DecidableEq α] :
    α ≃ (⊥ : Finpartition (Finset.univ : Finset α)).parts where
  toFun x := ⟨{x}, Finpartition.mem_bot_iff.mpr ⟨x, Finset.mem_univ x, rfl⟩⟩
  invFun A := (Finpartition.mem_bot_iff.mp A.2).choose
  left_inv x := Finset.singleton_injective (Finpartition.mem_bot_iff.mp
    (Finpartition.mem_bot_iff.mpr ⟨x, Finset.mem_univ x, rfl⟩)).choose_spec.2
  right_inv A := Subtype.ext (Finpartition.mem_bot_iff.mp A.2).choose_spec.2

/-- Explicit graph isomorphism identifying the coalition graph of `evenCliqueIsolatesGraph k t`
under the singleton partition `⊥` with $K_{2k} \cup t K_1$. -/
noncomputable def evenCliqueIsolatesGraphCoalitionGraphIso (k t : ℕ) :
    (evenCliqueIsolatesGraph k t).coalitionGraph
      (⊥ : Finpartition (Finset.univ : Finset (Fin (2 * k) ⊕ Fin t))) ≃g
      ((⊤ : SimpleGraph (Fin (2 * k))) ⊕g (⊥ : SimpleGraph (Fin t))) :=
  ⟨botPartsEquiv.symm, by
    intro A B
    obtain ⟨x, rfl⟩ := botPartsEquiv.surjective A
    obtain ⟨y, rfl⟩ := botPartsEquiv.surjective B
    simp only [Equiv.symm_apply_apply, SimpleGraph.coalitionGraph_adj_iff]
    exact (isCoalition_singleton_evenCliqueIsolatesGraph_iff x y).symm⟩

/-- At $k = 1, t = 2$ ($G = K_2 \cup 2 K_1$, order $2k + t = 4$), `evenCliqueIsolatesGraph 1 2` has
exact edge count `5`, whereas $\binom{2}{2} - 1 + 2 \cdot (4 - 1) = 6$. -/
theorem card_edgeFinset_evenCliqueIsolatesGraph_one_two :
    (evenCliqueIsolatesGraph 1 2).edgeFinset.card = 5 := by
  rw [card_edgeFinset_evenCliqueIsolatesGraph]
  decide

/-! ### 3. Minimum Realization Order for $K_3$ -/

/-- No graph on `4` vertices admits a coalition partition whose coalition graph is isomorphic to
$K_3$. -/
theorem not_exists_card_four_coalitionGraph_iso_top_three
    {W : Type*} [Fintype W] [DecidableEq W] (hcard : Fintype.card W = 4) :
    ¬ ∃ (H : SimpleGraph W) (π : Finpartition (Finset.univ : Finset W)),
      H.IsCoalitionPartition π ∧ Nonempty (H.coalitionGraph π ≃g (⊤ : SimpleGraph (Fin 3))) := by
  rintro ⟨H, π, _, ⟨e⟩⟩
  let P0 : π.parts := e.symm 0
  let P1 : π.parts := e.symm 1
  let P2 : π.parts := e.symm 2
  have h01 : P0 ≠ P1 := fun h ↦ by
    have := e.symm.injective h; omega
  have h02 : P0 ≠ P2 := fun h ↦ by
    have := e.symm.injective h; omega
  have h12 : P1 ≠ P2 := fun h ↦ by
    have := e.symm.injective h; omega
  have hcoal01 : H.IsCoalition (P0.1 : Set W) (P1.1 : Set W) := by
    rw [← H.coalitionGraph_adj_iff π P0 P1]
    exact e.symm.map_adj_iff.mpr (by decide)
  have hcoal02 : H.IsCoalition (P0.1 : Set W) (P2.1 : Set W) := by
    rw [← H.coalitionGraph_adj_iff π P0 P2]
    exact e.symm.map_adj_iff.mpr (by decide)
  have hcoal12 : H.IsCoalition (P1.1 : Set W) (P2.1 : Set W) := by
    rw [← H.coalitionGraph_adj_iff π P1 P2]
    exact e.symm.map_adj_iff.mpr (by decide)
  have hparts_card : π.parts.card = 3 := by
    have hc := Fintype.card_congr e.toEquiv
    simpa [Fintype.card_coe, Fintype.card_fin] using hc
  have hparts_eq : π.parts = {P0.1, P1.1, P2.1} := by
    have hsub : ({P0.1, P1.1, P2.1} : Finset (Finset W)) ⊆ π.parts := by
      intro X hX
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl | rfl
      · exact P0.2
      · exact P1.2
      · exact P2.2
    have hc3 : ({P0.1, P1.1, P2.1} : Finset (Finset W)).card = 3 := by
      have hn01 : P0.1 ≠ P1.1 := fun h ↦ h01 (Subtype.ext h)
      have hn02 : P0.1 ≠ P2.1 := fun h ↦ h02 (Subtype.ext h)
      have hn12 : P1.1 ≠ P2.1 := fun h ↦ h12 (Subtype.ext h)
      rw [Finset.card_insert_of_notMem (by simp [hn01, hn02]), Finset.card_pair hn12]
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hd01 : Disjoint P0.1 P1.1 := hcoal01.disjoint
  have hd02 : Disjoint P0.1 P2.1 := hcoal02.disjoint
  have hd12 : Disjoint P1.1 P2.1 := hcoal12.disjoint
  have hunion : P0.1 ∪ P1.1 ∪ P2.1 = Finset.univ := by
    have hsup := π.sup_parts
    rw [hparts_eq, Finset.sup_insert, Finset.sup_insert, Finset.sup_singleton] at hsup
    simpa [Finset.union_assoc] using hsup
  have hsum_card : P0.1.card + P1.1.card + P2.1.card = 4 := by
    have hc : (P0.1 ∪ P1.1 ∪ P2.1).card = 4 := by
      rw [hunion, Finset.card_univ, hcard]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
      Finset.card_union_of_disjoint hd01] at hc
    exact hc
  have hpos0 : 1 ≤ P0.1.card := Finset.card_pos.mpr (π.nonempty_of_mem_parts P0.2)
  have hpos1 : 1 ≤ P1.1.card := Finset.card_pos.mpr (π.nonempty_of_mem_parts P1.2)
  have hpos2 : 1 ≤ P2.1.card := Finset.card_pos.mpr (π.nonempty_of_mem_parts P2.2)
  have h_impossible : ∀ (A B C : Finset W),
      A.card = 2 → B.card = 1 → C.card = 1 →
      Disjoint A B → Disjoint A C → Disjoint B C →
      A ∪ B ∪ C = Finset.univ →
      H.IsCoalition (A : Set W) (B : Set W) →
      H.IsCoalition (A : Set W) (C : Set W) →
      H.IsCoalition (B : Set W) (C : Set W) → False := by
    intro A B C _ hB1 hC1 hdAB hdAC hdBC hABC hAB hAC hBC
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hB1
    obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hC1
    have hbA : b ∉ A := Finset.disjoint_singleton_right.mp hdAB
    have hcA : c ∉ A := Finset.disjoint_singleton_right.mp hdAC
    have hbc : b ≠ c := Finset.disjoint_singleton.mp hdBC
    have hmem_univ : ∀ w : W, w ∈ A ∨ w = b ∨ w = c := by
      intro w
      have hw : w ∈ A ∪ {b} ∪ {c} := by rw [hABC]; exact Finset.mem_univ w
      simp only [Finset.mem_union, Finset.mem_singleton] at hw
      rcases hw with (hwA | rfl) | rfl
      · exact Or.inl hwA
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hnA : ¬ H.IsDominatingSet (A : Set W) := hAB.not_isDominatingSet_left
    rw [SimpleGraph.isDominatingSet_iff] at hnA
    push Not at hnA
    obtain ⟨w₀, hw₀A, hw₀_nadj⟩ := hnA
    have h_case : ∀ (u v : W),
        u ∉ A → v ∉ A → u ≠ v →
        (∀ w : W, w ∈ A ∨ w = u ∨ w = v) →
        (∀ z ∈ A, ¬ H.Adj u z) →
        H.IsDominatingSet ((A : Set W) ∪ (({v} : Finset W) : Set W)) →
        ¬ H.IsDominatingSet (({v} : Finset W) : Set W) →
        H.IsDominatingSet ((({u} : Finset W) : Set W) ∪ (({v} : Finset W) : Set W)) → False := by
      intro u v huA hvA huv hall hu_nadj hAv_dom hnv huv_dom
      have hu_not_Av : u ∉ (A : Set W) ∪ (({v} : Finset W) : Set W) := by
        simp [huA, huv]
      obtain ⟨z, hz, hadj_uz⟩ :=
        (SimpleGraph.isDominatingSet_iff _ _).mp hAv_dom u hu_not_Av
      have hzv : z = v := by
        rcases hz with hzA | hzv
        · exact absurd hadj_uz (hu_nadj z hzA)
        · simpa using hzv
      rw [hzv] at hadj_uz
      rw [SimpleGraph.isDominatingSet_iff] at hnv
      push Not at hnv
      obtain ⟨y, hyv, hy_nadj_v⟩ := hnv
      have hy_ne_v : y ≠ v := by simpa using hyv
      have hyA : y ∈ A := by
        rcases hall y with hyA | hyu | hyv'
        · exact hyA
        · rw [hyu] at hy_nadj_v
          exact absurd hadj_uz (hy_nadj_v v (by simp))
        · exact absurd hyv' hy_ne_v
      have hy_not_uv : y ∉ (({u} : Finset W) : Set W) ∪ (({v} : Finset W) : Set W) := by
        rintro (hyu | hyv')
        · have hyu' : y = u := by simpa using hyu
          exact huA (hyu' ▸ hyA)
        · exact hy_ne_v (by simpa using hyv')
      obtain ⟨q, hq, hadj_yq⟩ :=
        (SimpleGraph.isDominatingSet_iff _ _).mp huv_dom y hy_not_uv
      rcases hq with hqu | hqv
      · have hqu' : q = u := by simpa using hqu
        rw [hqu'] at hadj_yq
        exact hu_nadj y hyA hadj_yq.symm
      · exact hy_nadj_v q hqv hadj_yq
    rcases hmem_univ w₀ with hw₀_in_A | rfl | rfl
    · exact hw₀A hw₀_in_A
    · exact h_case w₀ c hbA hcA hbc hmem_univ hw₀_nadj
        hAC.isDominatingSet_union hBC.not_isDominatingSet_right hBC.isDominatingSet_union
    · have hmem_swap : ∀ w : W, w ∈ A ∨ w = w₀ ∨ w = b := fun w ↦ by
        rcases hmem_univ w with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
      exact h_case w₀ b hcA hbA hbc.symm hmem_swap hw₀_nadj
        hAB.isDominatingSet_union hBC.symm.not_isDominatingSet_right
        hBC.symm.isDominatingSet_union
  rcases (by omega :
      (P0.1.card = 2 ∧ P1.1.card = 1 ∧ P2.1.card = 1) ∨
      (P1.1.card = 2 ∧ P0.1.card = 1 ∧ P2.1.card = 1) ∨
      (P2.1.card = 2 ∧ P0.1.card = 1 ∧ P1.1.card = 1)) with
    ⟨hc0, hc1, hc2⟩ | ⟨hc1, hc0, hc2⟩ | ⟨hc2, hc0, hc1⟩
  · exact h_impossible P0.1 P1.1 P2.1 hc0 hc1 hc2 hd01 hd02 hd12 hunion hcoal01 hcoal02 hcoal12
  · have hunion' : P1.1 ∪ P0.1 ∪ P2.1 = Finset.univ := by
      rw [Finset.union_comm P1.1 P0.1]
      exact hunion
    exact h_impossible P1.1 P0.1 P2.1 hc1 hc0 hc2 hd01.symm hd12 hd02 hunion'
      hcoal01.symm hcoal12 hcoal02
  · have hunion' : P2.1 ∪ P0.1 ∪ P1.1 = Finset.univ := by
      rw [Finset.union_assoc P2.1 P0.1 P1.1, Finset.union_comm P2.1 (P0.1 ∪ P1.1)]
      exact hunion
    exact h_impossible P2.1 P0.1 P1.1 hc2 hc0 hc1 hd02.symm hd12.symm hd01 hunion'
      hcoal02.symm hcoal12.symm hcoal01

private def cycleFivePart : Fin 3 → Finset (Fin 5)
  | 0 => {0, 1}
  | 1 => {2, 3}
  | 2 => {4}

private def cycleFivePartition : Finpartition (Finset.univ : Finset (Fin 5)) where
  parts := {cycleFivePart 0, cycleFivePart 1, cycleFivePart 2}
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    revert A B
    decide
  sup_parts := by decide
  bot_notMem := by decide

private lemma mem_cycleFivePartition_parts (i : Fin 3) :
    cycleFivePart i ∈ cycleFivePartition.parts := by
  revert i
  decide

private def cycleFivePartEquiv : Fin 3 ≃ cycleFivePartition.parts where
  toFun i := ⟨cycleFivePart i, mem_cycleFivePartition_parts i⟩
  invFun A :=
    if A.1 = cycleFivePart 0 then 0 else if A.1 = cycleFivePart 1 then 1 else 2
  left_inv i := by
    revert i
    decide
  right_inv := fun ⟨A, hA⟩ ↦ by
    revert A hA
    decide

private lemma isCoalition_cycleFivePart {i j : Fin 3} (hij : i ≠ j) :
    (SimpleGraph.cycleGraph 5).IsCoalition
      ((cycleFivePart i : Finset (Fin 5)) : Set (Fin 5))
      ((cycleFivePart j : Finset (Fin 5)) : Set (Fin 5)) := by
  rw [SimpleGraph.isCoalition_iff, Finset.disjoint_coe, ← Finset.coe_union]
  revert i j
  decide

private lemma not_isDominatingSet_cycleFivePart (i : Fin 3) :
    ¬ (SimpleGraph.cycleGraph 5).IsDominatingSet
      ((cycleFivePart i : Finset (Fin 5)) : Set (Fin 5)) := by
  revert i
  decide

/-- On the 5-cycle `SimpleGraph.cycleGraph 5` (order `5`), the explicit 3-part partition
`{{0, 1}, {2, 3}, {4}}` is a coalition partition whose coalition graph is isomorphic to $K_3$. -/
theorem exists_card_five_coalitionGraph_iso_top_three :
    Fintype.card (Fin 5) = 5 ∧
      ∃ π : Finpartition (Finset.univ : Finset (Fin 5)),
        (SimpleGraph.cycleGraph 5).IsCoalitionPartition π ∧
          Nonempty ((SimpleGraph.cycleGraph 5).coalitionGraph π ≃g (⊤ : SimpleGraph (Fin 3))) := by
  refine ⟨Fintype.card_fin 5, cycleFivePartition, ?_, ?_⟩
  · rw [SimpleGraph.isCoalitionPartition_iff]
    refine ⟨fun A hA _ ↦ ?_, fun A hA hdomA ↦ ?_⟩
    · simp only [cycleFivePartition, Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl | rfl
      · exact ⟨cycleFivePart 1, by simp [cycleFivePartition],
          isCoalition_cycleFivePart (by decide)⟩
      · exact ⟨cycleFivePart 0, by simp [cycleFivePartition],
          isCoalition_cycleFivePart (by decide)⟩
      · exact ⟨cycleFivePart 0, by simp [cycleFivePartition],
          isCoalition_cycleFivePart (by decide)⟩
    · simp only [cycleFivePartition, Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl | rfl
      · exact absurd hdomA (not_isDominatingSet_cycleFivePart 0)
      · exact absurd hdomA (not_isDominatingSet_cycleFivePart 1)
      · decide
  · refine ⟨⟨cycleFivePartEquiv.symm, ?_⟩⟩
    intro A B
    obtain ⟨i, rfl⟩ := cycleFivePartEquiv.surjective A
    obtain ⟨j, rfl⟩ := cycleFivePartEquiv.surjective B
    simp only [Equiv.symm_apply_apply, SimpleGraph.top_adj, SimpleGraph.coalitionGraph_adj_iff]
    constructor
    · exact isCoalition_cycleFivePart
    · intro hcoal hij
      subst hij
      exact hcoal.ne rfl

end EvenCliqueIsolates

end Papers.arxiv_2511_21112

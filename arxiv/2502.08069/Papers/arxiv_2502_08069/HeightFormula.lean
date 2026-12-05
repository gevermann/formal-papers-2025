module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Da Silva, Emma Naguit, Jenna
   Rajchgot, "A note on toric ideals of graphs and Knutson-Miller-Yong decompositions",
   arXiv:2502.08069, https://arxiv.org/abs/2502.08069, DOI:
   https://doi.org/10.1142/s0219498828500727. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_2502_08069.ToricKMY

import PaperLib.RingTheory.CohenMacaulay.Equidimensional
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.Ideal.Height
import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# KMY Proof of the Height Formula for Toric Ideals of Graphs

This module formalizes Section 2 and Introduction Theorems 0.1–0.2 of
`RevisedManuscript.tex` (`arXiv:2502.08069v2`) inside
`namespace Papers.«arxiv-2502.08069»` under standard Lean axioms:

1. **Equidimensionality and single-edge height steps**:
   `isEquidimensional_quotient_edgeToricIdeal` shows that `MvPolynomial G.edgeSet K ⧸ I_G` is
   equidimensional (as an integral domain). Deleting an edge `e` drops the height of `I_G` by `1`
   when `e` defines a nondegenerate KMY decomposition
   (`height_edgeToricIdeal_eq_deleteEdge_add_one_of_isNondegenerateKMY`) and preserves the height
   when `e` defines a degenerate KMY decomposition
   (`height_edgeToricIdeal_eq_deleteEdge_of_isDegenerateKMY`).
2. **Non-bridge nondegenerate KMY edge**:
   `exists_edge_not_isBridge_and_isNondegenerateKMY` shows that every connected finite simple
   graph with `I_G ≠ ⊥` has a non-bridge edge defining a nondegenerate KMY decomposition whose
   deletion leaves a connected graph.
3. **Height formula for connected graphs**:
   By strong induction on the number of primitive binomials of `G`,
   `height_edgeToricIdeal_of_not_isBipartite`, `height_edgeToricIdeal_of_isBipartite`,
   `height_edgeToricIdeal_eq`, `height_edgeToricIdeal_ne_top`, and
   `height_edgeToricIdeal_toNat_int` prove that `height(I_G) = q - p` when `G` is non-bipartite
   and `height(I_G) = q - p + 1` when `G` is bipartite.
4. **Non-bipartite connected deletion sequences**:
   `exists_nonbipartite_connected_deletion_sequence` and `intro_theorem_nonbipartite_kmy` construct
   a sequence of `height(I_G)` edge deletions preserving connectedness and non-bipartiteness down
   to vanishing edge toric ideal.
5. **Arbitrary deletion sequences and disjoint-union additivity**:
   `height_edgeToricIdeal_eq_count_nondegenerateKMY_deletions` equates `height(I_G)` to the number
   of nondegenerate KMY steps along any edge-deletion sequence reaching vanishing edge toric ideal,
   and `height_edgeToricIdeal_sum` proves `height(I_{H₁ ⊕g H₂}) = height(I_{H₁}) + height(I_{H₂})`.

## Main declarations

* `isEquidimensional_quotient_edgeToricIdeal`,
  `height_edgeToricIdeal_eq_deleteEdge_add_one_of_isNondegenerateKMY`,
  `height_edgeToricIdeal_eq_deleteEdge_of_isDegenerateKMY`.
* `exists_edge_not_isBridge_and_isNondegenerateKMY`.
* `height_edgeToricIdeal_of_not_isBipartite`,
  `height_edgeToricIdeal_add_card_of_not_isBipartite`,
  `height_edgeToricIdeal_of_isBipartite`,
  `height_edgeToricIdeal_add_card_of_isBipartite`,
  `height_edgeToricIdeal_eq`, `height_edgeToricIdeal_ne_top`,
  `height_edgeToricIdeal_toNat_int`.
* `exists_nonbipartite_connected_deletion_sequence`, `intro_theorem_nonbipartite_kmy`.
* `mem_edgeSet_deleteEdges_take`,
  `height_edgeToricIdeal_eq_count_nondegenerateKMY_deletions`,
  `height_edgeToricIdeal_sum`.

## Source correspondence

* `RevisedManuscript.tex` (`arXiv:2502.08069v2`):
  * Introduction Theorem 0.1 and Theorem 2.3 (`\label{theorem: new main}`):
    `height_edgeToricIdeal_of_not_isBipartite`, `height_edgeToricIdeal_of_isBipartite`,
    `height_edgeToricIdeal_eq`, `height_edgeToricIdeal_toNat_int`.
  * Introduction Theorem 0.2:
    `exists_nonbipartite_connected_deletion_sequence`, `intro_theorem_nonbipartite_kmy`.
  * Lemma 2.1 (`\label{lemma: not trivial or bridge}`):
    `exists_edge_not_isBridge_and_isNondegenerateKMY`.
  * Remark (`\label{remark: deletion sequence}`):
    `height_edgeToricIdeal_eq_count_nondegenerateKMY_deletions`,
    `height_edgeToricIdeal_sum`.
-/

public section

namespace Papers.arxiv_2502_08069

open SimpleGraph

/-! ### 1. Equidimensionality and Single-Edge Height Steps -/

section SingleEdgeHeight

/-- The quotient `MvPolynomial G.edgeSet K ⧸ G.edgeToricIdeal K` is equidimensional whenever `K`
is an integral domain. -/
theorem isEquidimensional_quotient_edgeToricIdeal {V : Type*} (K : Type*) [CommRing K] [IsDomain K]
    (G : SimpleGraph V) :
    Ring.IsEquidimensional (MvPolynomial G.edgeSet K ⧸ G.edgeToricIdeal K) := by
  have : IsDomain (MvPolynomial G.edgeSet K ⧸ G.edgeToricIdeal K) :=
    isDomain_quotient_edgeToricIdeal K G
  exact Ring.isEquidimensional_of_isDomain _

/-- Deleting an edge defining a nondegenerate KMY decomposition of `G.edgeToricIdeal K` reduces
the height of the edge toric ideal by exactly `1`. -/
theorem height_edgeToricIdeal_eq_deleteEdge_add_one_of_isNondegenerateKMY {V K : Type*} [Field K]
    [Finite V] (G : SimpleGraph V) (e : G.edgeSet)
    (hnd : IsNondegenerateKMY e (G.edgeToricIdeal K)) :
    (G.edgeToricIdeal K).height = ((G.deleteEdges {e.1}).edgeToricIdeal K).height + 1 := by
  rw [height_eq_height_kmyNIdeal_add_one e (isEquidimensional_quotient_edgeToricIdeal K G) hnd,
    height_kmyNIdeal_edgeToricIdeal_eq_deleteEdge G e]

/-- Deleting an edge defining a degenerate KMY decomposition of `G.edgeToricIdeal K` preserves
the height of the edge toric ideal. -/
theorem height_edgeToricIdeal_eq_deleteEdge_of_isDegenerateKMY {V K : Type*} [Field K]
    [Finite V] (G : SimpleGraph V) (e : G.edgeSet)
    (hdeg : IsDegenerateKMY e (G.edgeToricIdeal K)) :
    (G.edgeToricIdeal K).height = ((G.deleteEdges {e.1}).edgeToricIdeal K).height := by
  classical
  have hrad := (isDegenerateKMY_edgeToricIdeal_iff_radical_eq G e).mp hdeg
  obtain ⟨m₀⟩ := (inferInstance : Nonempty (MonomialOrder G.edgeSet))
  let m : MonomialOrder G.edgeSet := m₀.weightRefinement (yWeight e)
  have hm : IsYCompatible m e := isYCompatible_weightRefinement m₀ e
  have hchain := eq_of_radical_kmyCIdeal_eq_radical_kmyNIdeal e (G.edgeToricIdeal K)
    (edgeToricIdeal_isRadical K G) m hm hrad
  have hIN : G.edgeToricIdeal K = kmyNIdeal e (G.edgeToricIdeal K) :=
    hchain.2.1.trans (hchain.2.2.1.trans hchain.2.2.2)
  rw [hIN, height_kmyNIdeal_edgeToricIdeal_eq_deleteEdge G e]

end SingleEdgeHeight

/-! ### 2. Non-Bridge Nondegenerate KMY Edge -/

section NonBridgeEdge

/-- Every connected finite simple graph with non-vanishing edge toric ideal has an edge that is
not a bridge, defines a nondegenerate KMY decomposition of `G.edgeToricIdeal K`, and whose
deletion remains connected. -/
theorem exists_edge_not_isBridge_and_isNondegenerateKMY {V K : Type*} [Field K] [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (hne : G.edgeToricIdeal K ≠ ⊥) :
    ∃ e : G.edgeSet, ¬ G.IsBridge e.1 ∧ IsNondegenerateKMY e (G.edgeToricIdeal K) ∧
      (G.deleteEdges {e.1}).Connected := by
  obtain ⟨u, v, hprim⟩ := (edgeToricIdeal_ne_bot_iff_exists_isPrimitiveBinomial K G).mp hne
  obtain ⟨e, he_supp, hnb⟩ := hprim.exists_edge_not_isBridge
  have hnd : IsNondegenerateKMY e (G.edgeToricIdeal K) :=
    (isNondegenerateKMY_edgeToricIdeal_iff_exists_primitiveBinomial G e).mpr ⟨u, v, hprim, he_supp⟩
  have hconn' : (G.deleteEdges {e.1}).Connected := by
    have := hconn.nonempty
    exact hconn.preconnected.connected_deleteEdges_of_not_isBridge hnb
  exact ⟨e, hnb, hnd, hconn'⟩

end NonBridgeEdge

/-! ### 3. Strong Induction on Primitive Binomials and the Height Formula -/

section HeightFormula

private lemma edgeExponent_deleteEdgeInclusion {V : Type*} (G : SimpleGraph V) (e : G.edgeSet)
    (x : (G.deleteEdges {e.1}).edgeSet) :
    G.edgeExponent (deleteEdgeInclusion G e x) = (G.deleteEdges {e.1}).edgeExponent x := by
  rw [SimpleGraph.edgeExponent_apply, SimpleGraph.edgeExponent_apply, coe_deleteEdgeInclusion]

private lemma linearCombination_edgeExponent_mapDomain_deleteEdgeInclusion {V : Type*}
    (G : SimpleGraph V) (e : G.edgeSet) (u : (G.deleteEdges {e.1}).edgeSet →₀ ℕ) :
    Finsupp.linearCombination ℕ G.edgeExponent (u.mapDomain (deleteEdgeInclusion G e)) =
      Finsupp.linearCombination ℕ (G.deleteEdges {e.1}).edgeExponent u := by
  induction u using Finsupp.induction with
  | zero => simp
  | single_add a n f _ _ ih =>
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, map_add, map_add,
      Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      edgeExponent_deleteEdgeInclusion, ih]

private lemma mapDomain_deleteEdgeInclusion_apply_self {V : Type*} (G : SimpleGraph V)
    (e : G.edgeSet) (u : (G.deleteEdges {e.1}).edgeSet →₀ ℕ) :
    u.mapDomain (deleteEdgeInclusion G e) e = 0 := by
  rw [Finsupp.mapDomain_of_notMem_range]
  rintro ⟨x, hx⟩
  exact deleteEdgeInclusion_ne G e x hx

private lemma exists_mapDomain_deleteEdgeInclusion_of_le {V : Type*} (G : SimpleGraph V)
    (e : G.edgeSet) {u : (G.deleteEdges {e.1}).edgeSet →₀ ℕ} {a : G.edgeSet →₀ ℕ}
    (hle : a ≤ u.mapDomain (deleteEdgeInclusion G e)) :
    ∃ a' : (G.deleteEdges {e.1}).edgeSet →₀ ℕ,
      a'.mapDomain (deleteEdgeInclusion G e) = a ∧ a' ≤ u := by
  classical
  let ι := deleteEdgeInclusion G e
  have hinj : Function.Injective ι := deleteEdgeInclusion_injective G e
  refine ⟨a.comapDomain ι hinj.injOn, ?_, ?_⟩
  · ext x
    by_cases hx : x ∈ Set.range ι
    · obtain ⟨y, rfl⟩ := hx
      rw [Finsupp.mapDomain_apply_of_injective hinj, Finsupp.comapDomain_apply]
    · rw [Finsupp.mapDomain_of_notMem_range (h := hx)]
      have h0 : u.mapDomain ι x = 0 := Finsupp.mapDomain_of_notMem_range u x hx
      exact (Nat.eq_zero_of_le_zero (h0 ▸ hle x)).symm
  · intro y
    rw [Finsupp.comapDomain_apply]
    have hy := hle (ι y)
    rwa [Finsupp.mapDomain_apply_of_injective hinj] at hy

private lemma isPrimitiveBinomial_mapDomain_deleteEdgeInclusion {V : Type*} (G : SimpleGraph V)
    (e : G.edgeSet) {u v : (G.deleteEdges {e.1}).edgeSet →₀ ℕ}
    (hprim : IsPrimitiveBinomial (G.deleteEdges {e.1}) u v) :
    IsPrimitiveBinomial G
      (u.mapDomain (deleteEdgeInclusion G e)) (v.mapDomain (deleteEdgeInclusion G e)) := by
  let ι := deleteEdgeInclusion G e
  have hinj : Function.Injective ι := deleteEdgeInclusion_injective G e
  rw [isPrimitiveBinomial_def] at hprim ⊢
  refine ⟨fun heq ↦ hprim.1 (Finsupp.mapDomain_injective hinj heq), ?_, ?_⟩
  · rw [linearCombination_edgeExponent_mapDomain_deleteEdgeInclusion,
      linearCombination_edgeExponent_mapDomain_deleteEdgeInclusion]
    exact hprim.2.1
  · intro a b hab hlin ha hb
    obtain ⟨a', rfl, ha'⟩ := exists_mapDomain_deleteEdgeInclusion_of_le G e ha
    obtain ⟨b', rfl, hb'⟩ := exists_mapDomain_deleteEdgeInclusion_of_le G e hb
    rw [linearCombination_edgeExponent_mapDomain_deleteEdgeInclusion,
      linearCombination_edgeExponent_mapDomain_deleteEdgeInclusion] at hlin
    have hab' : a' ≠ b' := fun h ↦ hab (by rw [h])
    obtain ⟨rfl, rfl⟩ := hprim.2.2 a' b' hab' hlin ha' hb'
    exact ⟨rfl, rfl⟩

private lemma ncard_primitiveBinomials_deleteEdge_lt {V K : Type*} [Field K] [Finite V]
    (G : SimpleGraph V) (e : G.edgeSet) (hnd : IsNondegenerateKMY e (G.edgeToricIdeal K)) :
    {p : ((G.deleteEdges {e.1}).edgeSet →₀ ℕ) × ((G.deleteEdges {e.1}).edgeSet →₀ ℕ) |
      IsPrimitiveBinomial (G.deleteEdges {e.1}) p.1 p.2}.ncard <
    {p : (G.edgeSet →₀ ℕ) × (G.edgeSet →₀ ℕ) | IsPrimitiveBinomial G p.1 p.2}.ncard := by
  let ι := deleteEdgeInclusion G e
  let S' := {p : ((G.deleteEdges {e.1}).edgeSet →₀ ℕ) × ((G.deleteEdges {e.1}).edgeSet →₀ ℕ) |
    IsPrimitiveBinomial (G.deleteEdges {e.1}) p.1 p.2}
  let S := {p : (G.edgeSet →₀ ℕ) × (G.edgeSet →₀ ℕ) | IsPrimitiveBinomial G p.1 p.2}
  let φ : ((G.deleteEdges {e.1}).edgeSet →₀ ℕ) × ((G.deleteEdges {e.1}).edgeSet →₀ ℕ) →
      (G.edgeSet →₀ ℕ) × (G.edgeSet →₀ ℕ) :=
    fun p ↦ (p.1.mapDomain ι, p.2.mapDomain ι)
  have hφ_inj : Function.Injective φ := by
    intro p q hpq
    have h1 := congrArg Prod.fst hpq
    have h2 := congrArg Prod.snd hpq
    exact Prod.ext (Finsupp.mapDomain_injective (deleteEdgeInclusion_injective G e) h1)
      (Finsupp.mapDomain_injective (deleteEdgeInclusion_injective G e) h2)
  have hsub : φ '' S' ⊆ S := by
    rintro _ ⟨⟨u, v⟩, hp, rfl⟩
    exact isPrimitiveBinomial_mapDomain_deleteEdgeInclusion G e hp
  obtain ⟨u₀, v₀, hprim₀, he₀⟩ :=
    (isNondegenerateKMY_edgeToricIdeal_iff_exists_primitiveBinomial G e).mp hnd
  have hnotmem : (u₀, v₀) ∉ φ '' S' := by
    rintro ⟨⟨u, v⟩, _, heq⟩
    have h1 : u.mapDomain ι = u₀ := congrArg Prod.fst heq
    have h2 : v.mapDomain ι = v₀ := congrArg Prod.snd heq
    rcases he₀ with hu | hv
    · rw [← h1, mapDomain_deleteEdgeInclusion_apply_self] at hu
      exact Nat.lt_irrefl 0 hu
    · rw [← h2, mapDomain_deleteEdgeInclusion_apply_self] at hv
      exact Nat.lt_irrefl 0 hv
  have hssub : φ '' S' ⊂ S := Set.ssubset_iff_subset_ne.mpr
    ⟨hsub, fun h ↦ hnotmem (h.symm ▸ hprim₀)⟩
  rw [← Set.ncard_image_of_injective S' hφ_inj]
  exact Set.ncard_lt_ncard hssub (finite_primitiveBinomials G)

private lemma isBipartite_deleteEdges {V : Type*} {G : SimpleGraph V} {s : Set (Sym2 V)}
    (hbip : G.IsBipartite) : (G.deleteEdges s).IsBipartite := by
  obtain ⟨c⟩ := hbip
  exact ⟨c.comp (SimpleGraph.Hom.ofLE (G.deleteEdges_le s))⟩

private lemma ncard_edgeSet_deleteEdge_add_one {V : Type*} [Finite V] (G : SimpleGraph V)
    (e : G.edgeSet) :
    (G.deleteEdges {e.1}).edgeSet.ncard + 1 = G.edgeSet.ncard := by
  rw [SimpleGraph.edgeSet_deleteEdges]
  exact Set.ncard_sdiff_singleton_add_one e.2 (Set.toFinite _)

private lemma height_edgeToricIdeal_formula_aux {V K : Type*} [Field K] [Finite V] :
    ∀ w : ℕ, ∀ G : SimpleGraph V,
      {p : (G.edgeSet →₀ ℕ) × (G.edgeSet →₀ ℕ) | IsPrimitiveBinomial G p.1 p.2}.ncard = w →
      G.Connected →
      (¬ G.IsBipartite →
        Nat.card V ≤ G.edgeSet.ncard ∧
          (G.edgeToricIdeal K).height = ((G.edgeSet.ncard - Nat.card V : ℕ) : ℕ∞)) ∧
      (G.IsBipartite →
        Nat.card V ≤ G.edgeSet.ncard + 1 ∧
          (G.edgeToricIdeal K).height = ((G.edgeSet.ncard + 1 - Nat.card V : ℕ) : ℕ∞)) := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro G hw hconn
    by_cases hzero : G.edgeToricIdeal K = ⊥
    · have hht : (G.edgeToricIdeal K).height = 0 := by
        rw [hzero]
        exact Ideal.height_bot
      constructor
      · intro hnb
        have hq := ncard_edgeSet_of_not_isBipartite_of_edgeToricIdeal_eq_bot (K := K)
          hconn hzero hnb
        refine ⟨le_of_eq hq.symm, ?_⟩
        rw [hht, hq, Nat.sub_self, Nat.cast_zero]
      · intro hbip
        have hq := ncard_edgeSet_add_one_of_isBipartite_of_edgeToricIdeal_eq_bot (K := K)
          hconn hzero hbip
        refine ⟨le_of_eq hq.symm, ?_⟩
        rw [hht, hq, Nat.sub_self, Nat.cast_zero]
    · obtain ⟨e, _, hnd, hconn'⟩ := exists_edge_not_isBridge_and_isNondegenerateKMY hconn hzero
      let G' := G.deleteEdges {e.1}
      have hw' :
          {p : (G'.edgeSet →₀ ℕ) × (G'.edgeSet →₀ ℕ) | IsPrimitiveBinomial G' p.1 p.2}.ncard < w :=
        hw ▸ ncard_primitiveBinomials_deleteEdge_lt G e hnd
      have hih := ih _ hw' G' rfl hconn'
      have hstep : (G.edgeToricIdeal K).height = (G'.edgeToricIdeal K).height + 1 :=
        height_edgeToricIdeal_eq_deleteEdge_add_one_of_isNondegenerateKMY G e hnd
      have hq : G'.edgeSet.ncard + 1 = G.edgeSet.ncard :=
        ncard_edgeSet_deleteEdge_add_one G e
      constructor
      · intro hnb
        have hnb' : ¬ G'.IsBipartite :=
          not_isBipartite_deleteEdge_of_isNondegenerateKMY G hnb e hnd
        obtain ⟨hle', hht'⟩ := hih.1 hnb'
        refine ⟨by omega, ?_⟩
        rw [hstep, hht']
        norm_cast
        omega
      · intro hbip
        have hbip' : G'.IsBipartite := isBipartite_deleteEdges hbip
        obtain ⟨hle', hht'⟩ := hih.2 hbip'
        refine ⟨by omega, ?_⟩
        rw [hstep, hht']
        norm_cast
        omega

/-- Height formula for the edge toric ideal of a connected non-bipartite finite simple graph:
`|V| ≤ |E|` and `height(I_G) = |E| - |V|`. -/
theorem height_edgeToricIdeal_of_not_isBipartite {V K : Type*} [Field K] [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (hnb : ¬ G.IsBipartite) :
    Nat.card V ≤ G.edgeSet.ncard ∧
      (G.edgeToricIdeal K).height = ((G.edgeSet.ncard - Nat.card V : ℕ) : ℕ∞) :=
  (height_edgeToricIdeal_formula_aux (K := K) _ G rfl hconn).1 hnb

/-- Additive form of the height formula for a connected non-bipartite finite simple graph:
`height(I_G) + |V| = |E|`. -/
theorem height_edgeToricIdeal_add_card_of_not_isBipartite {V K : Type*} [Field K] [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (hnb : ¬ G.IsBipartite) :
    (G.edgeToricIdeal K).height + Nat.card V = G.edgeSet.ncard := by
  obtain ⟨hle, hht⟩ := height_edgeToricIdeal_of_not_isBipartite (K := K) hconn hnb
  rw [hht]
  norm_cast
  omega

/-- Height formula for the edge toric ideal of a connected bipartite finite simple graph:
`|V| ≤ |E| + 1` and `height(I_G) = |E| + 1 - |V|`. -/
theorem height_edgeToricIdeal_of_isBipartite {V K : Type*} [Field K] [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (hbip : G.IsBipartite) :
    Nat.card V ≤ G.edgeSet.ncard + 1 ∧
      (G.edgeToricIdeal K).height = ((G.edgeSet.ncard + 1 - Nat.card V : ℕ) : ℕ∞) :=
  (height_edgeToricIdeal_formula_aux (K := K) _ G rfl hconn).2 hbip

/-- Additive form of the height formula for a connected bipartite finite simple graph:
`height(I_G) + |V| = |E| + 1`. -/
theorem height_edgeToricIdeal_add_card_of_isBipartite {V K : Type*} [Field K] [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (hbip : G.IsBipartite) :
    (G.edgeToricIdeal K).height + Nat.card V = G.edgeSet.ncard + 1 := by
  obtain ⟨hle, hht⟩ := height_edgeToricIdeal_of_isBipartite (K := K) hconn hbip
  rw [hht]
  norm_cast
  omega

/-- Unified height formula for the edge toric ideal of any connected finite simple graph. -/
theorem height_edgeToricIdeal_eq {V K : Type*} [Field K] [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) :
    (G.edgeToricIdeal K).height =
      @ite _ G.IsBipartite (Classical.propDecidable _)
        ((G.edgeSet.ncard + 1 - Nat.card V : ℕ) : ℕ∞)
        ((G.edgeSet.ncard - Nat.card V : ℕ) : ℕ∞) := by
  classical
  split_ifs with hbip
  · exact (height_edgeToricIdeal_of_isBipartite (K := K) hconn hbip).2
  · exact (height_edgeToricIdeal_of_not_isBipartite (K := K) hconn hbip).2

/-- The height of the edge toric ideal of a connected finite simple graph is finite. -/
theorem height_edgeToricIdeal_ne_top {V K : Type*} [Field K] [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) :
    (G.edgeToricIdeal K).height ≠ ⊤ := by
  by_cases hbip : G.IsBipartite
  · rw [(height_edgeToricIdeal_of_isBipartite (K := K) hconn hbip).2]
    exact ENat.natCast_ne_top _
  · rw [(height_edgeToricIdeal_of_not_isBipartite (K := K) hconn hbip).2]
    exact ENat.natCast_ne_top _

/-- Integer-valued form of the height formula for the edge toric ideal of a connected finite
simple graph. -/
theorem height_edgeToricIdeal_toNat_int {V K : Type*} [Field K] [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) :
    ((G.edgeToricIdeal K).height.toNat : ℤ) =
      @ite _ G.IsBipartite (Classical.propDecidable _)
        ((G.edgeSet.ncard : ℤ) - (Nat.card V : ℤ) + 1)
        ((G.edgeSet.ncard : ℤ) - (Nat.card V : ℤ)) := by
  classical
  split_ifs with hbip
  · obtain ⟨hle, hht⟩ := height_edgeToricIdeal_of_isBipartite (K := K) hconn hbip
    rw [hht, ENat.toNat_natCast]
    omega
  · obtain ⟨hle, hht⟩ := height_edgeToricIdeal_of_not_isBipartite (K := K) hconn hbip
    rw [hht, ENat.toNat_natCast]
    omega

end HeightFormula

/-! ### 4. Non-Bipartite Connected Deletion Sequences -/

section NonbipartiteDeletionSequence

private lemma deleteEdges_cons_list {V : Type*} (G : SimpleGraph V) (a : Sym2 V)
    (L : List (Sym2 V)) :
    G.deleteEdges {e | e ∈ a :: L} = (G.deleteEdges {a}).deleteEdges {e | e ∈ L} := by
  ext x y
  simp [SimpleGraph.deleteEdges_adj, and_left_comm]

private lemma exists_nonbipartite_connected_deletion_sequence_aux {V K : Type*} [Field K]
    [Finite V] :
    ∀ w : ℕ, ∀ G : SimpleGraph V,
      {p : (G.edgeSet →₀ ℕ) × (G.edgeSet →₀ ℕ) | IsPrimitiveBinomial G p.1 p.2}.ncard = w →
      G.Connected → ¬ G.IsBipartite →
      ∃ L : List (Sym2 V),
        L.Nodup ∧ (∀ e ∈ L, e ∈ G.edgeSet) ∧
        (∀ i ≤ L.length, (G.deleteEdges {e | e ∈ L.take i}).Connected ∧
          ¬ (G.deleteEdges {e | e ∈ L.take i}).IsBipartite) ∧
        (G.deleteEdges {e | e ∈ L}).edgeToricIdeal K = ⊥ ∧
        (G.edgeToricIdeal K).height = L.length := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro G hw hconn hnb
    by_cases hzero : G.edgeToricIdeal K = ⊥
    · refine ⟨[], List.nodup_nil, by simp, ?_, ?_, ?_⟩
      · intro i hi
        have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
        subst hi0
        simpa using ⟨hconn, hnb⟩
      · have hG : G.deleteEdges {e | e ∈ ([] : List (Sym2 V))} = G := by simp
        rwa [hG]
      · rw [hzero, Ideal.height_bot]
        simp
    · obtain ⟨e, _, hnd, hconn'⟩ := exists_edge_not_isBridge_and_isNondegenerateKMY hconn hzero
      let G' := G.deleteEdges {e.1}
      have hnb' : ¬ G'.IsBipartite :=
        not_isBipartite_deleteEdge_of_isNondegenerateKMY G hnb e hnd
      have hw' :
          {p : (G'.edgeSet →₀ ℕ) × (G'.edgeSet →₀ ℕ) | IsPrimitiveBinomial G' p.1 p.2}.ncard < w :=
        hw ▸ ncard_primitiveBinomials_deleteEdge_lt G e hnd
      obtain ⟨L', hnodup', hsub', hsteps', hzero', hlen'⟩ := ih _ hw' G' rfl hconn' hnb'
      have he_notMem : e.1 ∉ L' := fun hmem ↦ by
        have hmem' := hsub' e.1 hmem
        rw [SimpleGraph.edgeSet_deleteEdges] at hmem'
        exact hmem'.2 rfl
      refine ⟨e.1 :: L', List.nodup_cons.mpr ⟨he_notMem, hnodup'⟩, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact e.2
        · exact SimpleGraph.edgeSet_mono (G.deleteEdges_le {e.1}) (hsub' x hx')
      · intro i hi
        cases i with
        | zero => simpa using ⟨hconn, hnb⟩
        | succ j =>
          rw [List.take_succ_cons, deleteEdges_cons_list]
          exact hsteps' j (Nat.le_of_succ_le_succ hi)
      · rw [deleteEdges_cons_list]
        exact hzero'
      · rw [height_edgeToricIdeal_eq_deleteEdge_add_one_of_isNondegenerateKMY G e hnd, hlen',
          List.length_cons, Nat.cast_add, Nat.cast_one]

/-- Every connected non-bipartite finite simple graph admits a sequence of `height(I_G)` distinct
edge deletions whose intermediate graphs are all connected and non-bipartite and whose terminal
graph has vanishing edge toric ideal. -/
theorem exists_nonbipartite_connected_deletion_sequence {V K : Type*} [Field K] [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (hnb : ¬ G.IsBipartite) :
    ∃ L : List (Sym2 V),
      L.Nodup ∧ (∀ e ∈ L, e ∈ G.edgeSet) ∧
      (∀ i ≤ L.length, (G.deleteEdges {e | e ∈ L.take i}).Connected ∧
        ¬ (G.deleteEdges {e | e ∈ L.take i}).IsBipartite) ∧
      (G.deleteEdges {e | e ∈ L}).edgeToricIdeal K = ⊥ ∧
      (G.edgeToricIdeal K).height = L.length :=
  exists_nonbipartite_connected_deletion_sequence_aux (K := K) _ G rfl hconn hnb

/-- Combined statement on non-bipartiteness under nondegenerate KMY deletions and the existence
of a connected non-bipartite deletion sequence of length `height(I_G)`. -/
theorem intro_theorem_nonbipartite_kmy {V K : Type*} [Field K] [Finite V]
    {G : SimpleGraph V} (hnb : ¬ G.IsBipartite) :
    (∀ y : G.edgeSet, IsNondegenerateKMY y (G.edgeToricIdeal K) →
      ¬ (G.deleteEdges {y.1}).IsBipartite) ∧
    (G.Connected → ∃ L : List (Sym2 V),
      L.Nodup ∧ (∀ e ∈ L, e ∈ G.edgeSet) ∧
      (∀ i ≤ L.length, (G.deleteEdges {e | e ∈ L.take i}).Connected ∧
        ¬ (G.deleteEdges {e | e ∈ L.take i}).IsBipartite) ∧
      (G.deleteEdges {e | e ∈ L}).edgeToricIdeal K = ⊥ ∧
      (G.edgeToricIdeal K).height = L.length) :=
  ⟨fun y hy ↦ not_isBipartite_deleteEdge_of_isNondegenerateKMY G hnb y hy,
    fun hconn ↦ exists_nonbipartite_connected_deletion_sequence hconn hnb⟩

end NonbipartiteDeletionSequence

/-! ### 5. Arbitrary Deletion Sequences and Disjoint-Union Height Additivity -/

section DeletionSequenceAndSum

/-- In a duplicate-free list `L` of edges of `G`, the `i`-th edge `L[i]` remains an edge of
`G.deleteEdges {e | e ∈ L.take i}`. -/
theorem mem_edgeSet_deleteEdges_take {V : Type*} {G : SimpleGraph V} {L : List (Sym2 V)}
    (hnodup : L.Nodup) (hsub : ∀ e ∈ L, e ∈ G.edgeSet) (i : Fin L.length) :
    L[i] ∈ (G.deleteEdges {e | e ∈ L.take i.1}).edgeSet := by
  rw [SimpleGraph.edgeSet_deleteEdges]
  refine ⟨hsub L[i] (List.getElem_mem i.2), ?_⟩
  intro hmem
  rw [Set.mem_ofPred_eq, List.mem_iff_getElem] at hmem
  obtain ⟨j, hj, hjeq⟩ := hmem
  have hjlen : j < L.length := lt_of_lt_of_le hj (by simp)
  have hji : j < i.1 := by
    rw [List.length_take] at hj
    exact lt_of_lt_of_le hj (Nat.min_le_left _ _)
  rw [List.getElem_take] at hjeq
  have heq := (List.nodup_iff_injective_getElem.mp hnodup) (a₁ := ⟨j, hjlen⟩) (a₂ := i) hjeq
  have : j = i.1 := congrArg Fin.val heq
  omega

private lemma isNondegenerateKMY_congr_graph {V K : Type*} [CommRing K]
    {G₁ G₂ : SimpleGraph V} (hG : G₁ = G₂) {e₁ : G₁.edgeSet} {e₂ : G₂.edgeSet}
    (he : e₁.1 = e₂.1) :
    IsNondegenerateKMY e₁ (G₁.edgeToricIdeal K) ↔
      IsNondegenerateKMY e₂ (G₂.edgeToricIdeal K) := by
  subst hG
  have : e₁ = e₂ := Subtype.ext he
  subst this
  rfl

/-- For any finite simple graph `G` and any duplicate-free list `L` of edges of `G` whose deletion
produces a graph with vanishing edge toric ideal, `height(I_G)` equals the number of indices
`i : Fin L.length` at which deleting `L[i]` defines a nondegenerate KMY decomposition. -/
theorem height_edgeToricIdeal_eq_count_nondegenerateKMY_deletions {V K : Type*} [Field K]
    [Finite V] (G : SimpleGraph V) (L : List (Sym2 V))
    (hnodup : L.Nodup) (hsub : ∀ e ∈ L, e ∈ G.edgeSet)
    (hzero : (G.deleteEdges {e | e ∈ L}).edgeToricIdeal K = ⊥) :
    (G.edgeToricIdeal K).height =
      ({i : Fin L.length |
        IsNondegenerateKMY ⟨L[i], mem_edgeSet_deleteEdges_take hnodup hsub i⟩
          ((G.deleteEdges {e | e ∈ L.take i.1}).edgeToricIdeal K)}.ncard : ℕ∞) := by
  induction L generalizing G with
  | nil =>
    have hG : G.deleteEdges {e | e ∈ ([] : List (Sym2 V))} = G := by simp
    rw [hG] at hzero
    rw [hzero, Ideal.height_bot]
    have hempty : ({i : Fin ([] : List (Sym2 V)).length |
        IsNondegenerateKMY ⟨([] : List (Sym2 V))[i], mem_edgeSet_deleteEdges_take hnodup hsub i⟩
          ((G.deleteEdges {e | e ∈ ([] : List (Sym2 V)).take i.1}).edgeToricIdeal K)}) = ∅ := by
      ext i
      exact Fin.elim0 i
    rw [hempty, Set.ncard_empty, Nat.cast_zero]
  | cons a L' ih =>
    have ha_notMem : a ∉ L' := (List.nodup_cons.mp hnodup).1
    have hnodup' : L'.Nodup := (List.nodup_cons.mp hnodup).2
    have ha_mem : a ∈ G.edgeSet := hsub a (by simp)
    let e : G.edgeSet := ⟨a, ha_mem⟩
    let G' := G.deleteEdges {a}
    have hsub' : ∀ x ∈ L', x ∈ G'.edgeSet := fun x hx ↦ by
      rw [SimpleGraph.edgeSet_deleteEdges]
      refine ⟨hsub x (List.mem_cons_of_mem a hx), ?_⟩
      intro hxa
      exact ha_notMem (hxa ▸ hx)
    have hzero' : (G'.deleteEdges {x | x ∈ L'}).edgeToricIdeal K = ⊥ := by
      rwa [← deleteEdges_cons_list]
    have hih := ih G' hnodup' hsub' hzero'
    let P : Fin (a :: L').length → Prop := fun i ↦
      IsNondegenerateKMY ⟨(a :: L')[i], mem_edgeSet_deleteEdges_take hnodup hsub i⟩
        ((G.deleteEdges {x | x ∈ (a :: L').take i.1}).edgeToricIdeal K)
    let P' : Fin L'.length → Prop := fun j ↦
      IsNondegenerateKMY ⟨L'[j], mem_edgeSet_deleteEdges_take hnodup' hsub' j⟩
        ((G'.deleteEdges {x | x ∈ L'.take j.1}).edgeToricIdeal K)
    have hP0 : P 0 ↔ IsNondegenerateKMY e (G.edgeToricIdeal K) := by
      refine isNondegenerateKMY_congr_graph (G₁ := G.deleteEdges {x | x ∈ (a :: L').take 0})
        (G₂ := G) (by simp) rfl
    have hPsucc : ∀ j : Fin L'.length, P j.succ ↔ P' j := fun j ↦ by
      refine isNondegenerateKMY_congr_graph
        (G₁ := G.deleteEdges {x | x ∈ (a :: L').take j.succ.1})
        (G₂ := G'.deleteEdges {x | x ∈ L'.take j.1}) ?_ rfl
      rw [Fin.val_succ, List.take_succ_cons, deleteEdges_cons_list]
    have hset_succ : {i : Fin (a :: L').length | P i} \ {0} =
        Fin.succ '' {j : Fin L'.length | P' j} := by
      ext i
      constructor
      · rintro ⟨hiP, hi0⟩
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi0
        exact ⟨j, (hPsucc j).mp hiP, rfl⟩
      · rintro ⟨j, hjP', rfl⟩
        exact ⟨(hPsucc j).mpr hjP', Fin.succ_ne_zero j⟩
    have hcard_succ : ({i : Fin (a :: L').length | P i} \ {0}).ncard =
        {j : Fin L'.length | P' j}.ncard := by
      rw [hset_succ, Set.ncard_image_of_injective _ (Fin.succ_injective _)]
    by_cases hnd : IsNondegenerateKMY e (G.edgeToricIdeal K)
    · have h0mem : (0 : Fin (a :: L').length) ∈ {i : Fin (a :: L').length | P i} := hP0.mpr hnd
      have hnc : {i : Fin (a :: L').length | P i}.ncard =
          {j : Fin L'.length | P' j}.ncard + 1 := by
        rw [← hcard_succ, Set.ncard_sdiff_singleton_add_one h0mem (Set.toFinite _)]
      rw [height_edgeToricIdeal_eq_deleteEdge_add_one_of_isNondegenerateKMY G e hnd, hih, hnc,
        Nat.cast_add, Nat.cast_one]
    · have hdeg : IsDegenerateKMY e (G.edgeToricIdeal K) := by
        rw [isNondegenerateKMY_def, not_not] at hnd
        exact hnd
      have h0notmem : (0 : Fin (a :: L').length) ∉ {i : Fin (a :: L').length | P i} :=
        fun h ↦ hnd (hP0.mp h)
      have hnc : {i : Fin (a :: L').length | P i}.ncard =
          {j : Fin L'.length | P' j}.ncard := by
        rw [← hcard_succ, Set.sdiff_singleton_eq_self h0notmem]
      rw [height_edgeToricIdeal_eq_deleteEdge_of_isDegenerateKMY G e hdeg, hih, hnc]

private lemma edgeToricIdeal_eq_bot_of_isEmpty_edgeSet {V K : Type*} [CommRing K]
    {G : SimpleGraph V} (hempty : IsEmpty G.edgeSet) :
    G.edgeToricIdeal K = ⊥ := by
  ext p
  simp only [Ideal.mem_bot]
  constructor
  · intro hp
    by_contra hp0
    have hconst : p = MvPolynomial.monomial 0 (p.coeff 0) := by
      ext d
      have hd : d = 0 := Subsingleton.elim d 0
      subst hd
      simp
    have hc : p.coeff 0 ≠ 0 := by
      intro h0
      rw [h0, MvPolynomial.monomial_zero', map_zero] at hconst
      exact hp0 hconst
    rw [hconst] at hp
    exact monomial_notMem_edgeToricIdeal hc hp
  · rintro rfl
    exact Ideal.zero_mem _

private lemma deleteEdges_sum_inl {V₁ V₂ : Type*} (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    (e : H₁.edgeSet) :
    (SimpleGraph.sum H₁ H₂).deleteEdges
        {((SimpleGraph.edgeSetSumEquiv.symm (Sum.inl e) : (H₁ ⊕g H₂).edgeSet) : Sym2 (V₁ ⊕ V₂))} =
      SimpleGraph.sum (H₁.deleteEdges {e.1}) H₂ := by
  ext x y
  cases x with
  | inl u =>
    cases y with
    | inl v =>
      simp only [SimpleGraph.deleteEdges_adj, SimpleGraph.sum_adj, Set.mem_singleton_iff,
        SimpleGraph.coe_edgeSetSumEquiv_symm_inl]
      have hmap : s((Sum.inl u : V₁ ⊕ V₂), Sum.inl v) =
          Sym2.map (Sum.inl : V₁ → V₁ ⊕ V₂) s(u, v) := rfl
      rw [hmap, (Sym2.map.injective Sum.inl_injective).eq_iff]
    | inr v =>
      simp [SimpleGraph.deleteEdges_adj, SimpleGraph.sum_adj]
  | inr u =>
    cases y with
    | inl v =>
      simp [SimpleGraph.deleteEdges_adj, SimpleGraph.sum_adj]
    | inr v =>
      simp only [SimpleGraph.deleteEdges_adj, SimpleGraph.sum_adj, Set.mem_singleton_iff,
        SimpleGraph.coe_edgeSetSumEquiv_symm_inl]
      refine and_iff_left_of_imp fun _ heq ↦ ?_
      have hmem : Sum.inr u ∈ Sym2.map Sum.inl e.1 := heq ▸ Sym2.mem_mk_left _ _
      rw [Sym2.mem_map] at hmem
      obtain ⟨_, _, habs⟩ := hmem
      exact Sum.inl_ne_inr habs

private lemma edgeExponent_sum_inl {V₁ V₂ : Type*} (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    (e : H₁.edgeSet) :
    (SimpleGraph.sum H₁ H₂).edgeExponent (SimpleGraph.edgeSetSumEquiv.symm (Sum.inl e)) =
      (H₁.edgeExponent e).mapDomain Sum.inl := by
  rw [SimpleGraph.edgeExponent_apply, SimpleGraph.edgeExponent_apply,
    SimpleGraph.coe_edgeSetSumEquiv_symm_inl]
  rcases e with ⟨s, _⟩
  induction s using Sym2.ind with
  | _ u v =>
    change SimpleGraph.edgeSym2Exponent s(Sum.inl u, Sum.inl v) = _
    rw [SimpleGraph.edgeSym2Exponent_mk, SimpleGraph.edgeSym2Exponent_mk, Finsupp.mapDomain_add,
      Finsupp.mapDomain_single, Finsupp.mapDomain_single]

private lemma edgeExponent_sum_inr {V₁ V₂ : Type*} (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    (e : H₂.edgeSet) :
    (SimpleGraph.sum H₁ H₂).edgeExponent (SimpleGraph.edgeSetSumEquiv.symm (Sum.inr e)) =
      (H₂.edgeExponent e).mapDomain Sum.inr := by
  rw [SimpleGraph.edgeExponent_apply, SimpleGraph.edgeExponent_apply,
    SimpleGraph.coe_edgeSetSumEquiv_symm_inr]
  rcases e with ⟨s, _⟩
  induction s using Sym2.ind with
  | _ u v =>
    change SimpleGraph.edgeSym2Exponent s(Sum.inr u, Sum.inr v) = _
    rw [SimpleGraph.edgeSym2Exponent_mk, SimpleGraph.edgeSym2Exponent_mk, Finsupp.mapDomain_add,
      Finsupp.mapDomain_single, Finsupp.mapDomain_single]

private lemma linearCombination_edgeExponent_sum_inl {V₁ V₂ : Type*} (H₁ : SimpleGraph V₁)
    (H₂ : SimpleGraph V₂) (u : H₁.edgeSet →₀ ℕ) :
    Finsupp.linearCombination ℕ (SimpleGraph.sum H₁ H₂).edgeExponent
        (u.mapDomain (fun x ↦ SimpleGraph.edgeSetSumEquiv.symm (Sum.inl x))) =
      (Finsupp.linearCombination ℕ H₁.edgeExponent u).mapDomain Sum.inl := by
  induction u using Finsupp.induction with
  | zero => simp
  | single_add a n f _ _ ih =>
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, map_add, map_add,
      Finsupp.mapDomain_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      edgeExponent_sum_inl, Finsupp.mapDomain_smul, ih]

private lemma linearCombination_edgeExponent_sum_inr {V₁ V₂ : Type*} (H₁ : SimpleGraph V₁)
    (H₂ : SimpleGraph V₂) (u : H₂.edgeSet →₀ ℕ) :
    Finsupp.linearCombination ℕ (SimpleGraph.sum H₁ H₂).edgeExponent
        (u.mapDomain (fun x ↦ SimpleGraph.edgeSetSumEquiv.symm (Sum.inr x))) =
      (Finsupp.linearCombination ℕ H₂.edgeExponent u).mapDomain Sum.inr := by
  induction u using Finsupp.induction with
  | zero => simp
  | single_add a n f _ _ ih =>
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, map_add, map_add,
      Finsupp.mapDomain_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      edgeExponent_sum_inr, Finsupp.mapDomain_smul, ih]

private lemma sum_edgeSet_decompose {V₁ V₂ : Type*} (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    (w : (SimpleGraph.sum H₁ H₂).edgeSet →₀ ℕ) :
    let ι₁ : H₁.edgeSet → (SimpleGraph.sum H₁ H₂).edgeSet :=
      fun x ↦ SimpleGraph.edgeSetSumEquiv.symm (Sum.inl x)
    let ι₂ : H₂.edgeSet → (SimpleGraph.sum H₁ H₂).edgeSet :=
      fun x ↦ SimpleGraph.edgeSetSumEquiv.symm (Sum.inr x)
    ∃ (w₁ : H₁.edgeSet →₀ ℕ) (w₂ : H₂.edgeSet →₀ ℕ),
      w = w₁.mapDomain ι₁ + w₂.mapDomain ι₂ ∧
      (∀ x, w₁ x = w (ι₁ x)) ∧ (∀ y, w₂ y = w (ι₂ y)) := by
  classical
  let ι₁ : H₁.edgeSet → (SimpleGraph.sum H₁ H₂).edgeSet :=
    fun x ↦ SimpleGraph.edgeSetSumEquiv.symm (Sum.inl x)
  let ι₂ : H₂.edgeSet → (SimpleGraph.sum H₁ H₂).edgeSet :=
    fun x ↦ SimpleGraph.edgeSetSumEquiv.symm (Sum.inr x)
  have hι₁ : Function.Injective ι₁ :=
    SimpleGraph.edgeSetSumEquiv.symm.injective.comp Sum.inl_injective
  have hι₂ : Function.Injective ι₂ :=
    SimpleGraph.edgeSetSumEquiv.symm.injective.comp Sum.inr_injective
  refine ⟨w.comapDomain ι₁ hι₁.injOn, w.comapDomain ι₂ hι₂.injOn, ?_,
    fun x ↦ Finsupp.comapDomain_apply _ _ _ _, fun y ↦ Finsupp.comapDomain_apply _ _ _ _⟩
  ext z
  obtain ⟨s, rfl⟩ := SimpleGraph.edgeSetSumEquiv.symm.surjective z
  cases s with
  | inl x =>
    change w (ι₁ x) = (Finsupp.mapDomain ι₁ (w.comapDomain ι₁ hι₁.injOn) +
      Finsupp.mapDomain ι₂ (w.comapDomain ι₂ hι₂.injOn)) (ι₁ x)
    rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective hι₁, Finsupp.comapDomain_apply]
    have hnot : ι₁ x ∉ Set.range ι₂ := by
      rintro ⟨y, hy⟩
      exact Sum.inr_ne_inl (SimpleGraph.edgeSetSumEquiv.symm.injective hy)
    rw [Finsupp.mapDomain_of_notMem_range (h := hnot), add_zero]
  | inr y =>
    change w (ι₂ y) = (Finsupp.mapDomain ι₁ (w.comapDomain ι₁ hι₁.injOn) +
      Finsupp.mapDomain ι₂ (w.comapDomain ι₂ hι₂.injOn)) (ι₂ y)
    rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective hι₂, Finsupp.comapDomain_apply]
    have hnot : ι₂ y ∉ Set.range ι₁ := by
      rintro ⟨x, hx⟩
      exact Sum.inl_ne_inr (SimpleGraph.edgeSetSumEquiv.symm.injective hx)
    rw [Finsupp.mapDomain_of_notMem_range (h := hnot), zero_add]

private lemma isNondegenerateKMY_sum_inl_iff {V₁ V₂ K : Type*} [Field K] [Finite V₁] [Finite V₂]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (e : H₁.edgeSet) :
    IsNondegenerateKMY (SimpleGraph.edgeSetSumEquiv.symm (Sum.inl e))
        ((SimpleGraph.sum H₁ H₂).edgeToricIdeal K) ↔
      IsNondegenerateKMY e (H₁.edgeToricIdeal K) := by
  let G := SimpleGraph.sum H₁ H₂
  let ι₁ : H₁.edgeSet → G.edgeSet := fun x ↦ SimpleGraph.edgeSetSumEquiv.symm (Sum.inl x)
  let ι₂ : H₂.edgeSet → G.edgeSet := fun x ↦ SimpleGraph.edgeSetSumEquiv.symm (Sum.inr x)
  have hι₁ : Function.Injective ι₁ :=
    SimpleGraph.edgeSetSumEquiv.symm.injective.comp Sum.inl_injective
  rw [isNondegenerateKMY_edgeToricIdeal_iff_exists_primitiveBinomial,
    isNondegenerateKMY_edgeToricIdeal_iff_exists_primitiveBinomial]
  constructor
  · rintro ⟨u, v, hprim, he⟩
    have hprim' := (isPrimitiveBinomial_def G u v).mp hprim
    obtain ⟨u₁, u₂, hu_eq, hu₁, _⟩ := sum_edgeSet_decompose H₁ H₂ u
    obtain ⟨v₁, v₂, hv_eq, hv₁, _⟩ := sum_edgeSet_decompose H₁ H₂ v
    have hlin₁ : Finsupp.linearCombination ℕ H₁.edgeExponent u₁ =
        Finsupp.linearCombination ℕ H₁.edgeExponent v₁ := by
      ext x
      have h := congrArg (fun f : (V₁ ⊕ V₂) →₀ ℕ ↦ f (Sum.inl x)) hprim'.2.1
      have hnot_inl : (Sum.inl x : V₁ ⊕ V₂) ∉ Set.range (Sum.inr : V₂ → V₁ ⊕ V₂) := by
        rintro ⟨_, h'⟩; exact Sum.inr_ne_inl h'
      rw [hu_eq, hv_eq, map_add, map_add,
        linearCombination_edgeExponent_sum_inl, linearCombination_edgeExponent_sum_inr,
        linearCombination_edgeExponent_sum_inl, linearCombination_edgeExponent_sum_inr,
        Finsupp.add_apply, Finsupp.add_apply,
        Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
        Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
        Finsupp.mapDomain_of_notMem_range (h := hnot_inl),
        Finsupp.mapDomain_of_notMem_range (h := hnot_inl),
        add_zero, add_zero] at h
      exact h
    have hne₁ : u₁ ≠ v₁ := by
      intro heq
      rcases he with hu | hv
      · have hv0 : v (ι₁ e) = 0 := hprim.eq_zero_of_pos hu
        have h1 : u₁ e = v₁ e := congrArg (fun f : H₁.edgeSet →₀ ℕ ↦ f e) heq
        rw [hu₁, hv₁] at h1
        change u (ι₁ e) = v (ι₁ e) at h1
        dsimp only [ι₁] at hv0 h1
        omega
      · have hu0 : u (ι₁ e) = 0 := hprim.symm.eq_zero_of_pos hv
        have h1 : u₁ e = v₁ e := congrArg (fun f : H₁.edgeSet →₀ ℕ ↦ f e) heq
        rw [hu₁, hv₁] at h1
        change u (ι₁ e) = v (ι₁ e) at h1
        dsimp only [ι₁] at hu0 h1
        omega
    have hlin_map : Finsupp.linearCombination ℕ G.edgeExponent (u₁.mapDomain ι₁) =
        Finsupp.linearCombination ℕ G.edgeExponent (v₁.mapDomain ι₁) := by
      rw [linearCombination_edgeExponent_sum_inl, linearCombination_edgeExponent_sum_inl, hlin₁]
    have hprim_eq := hprim'.2.2 (u₁.mapDomain ι₁) (v₁.mapDomain ι₁)
      (fun h ↦ hne₁ (Finsupp.mapDomain_injective hι₁ h)) hlin_map
      (hu_eq ▸ le_self_add) (hv_eq ▸ le_self_add)
    refine ⟨u₁, v₁, ?_, ?_⟩
    · rw [isPrimitiveBinomial_def]
      refine ⟨hne₁, hlin₁, fun a b hab hlab ha hb ↦ ?_⟩
      have hlab' : Finsupp.linearCombination ℕ G.edgeExponent (a.mapDomain ι₁) =
          Finsupp.linearCombination ℕ G.edgeExponent (b.mapDomain ι₁) := by
        rw [linearCombination_edgeExponent_sum_inl, linearCombination_edgeExponent_sum_inl, hlab]
      have hle_a : a.mapDomain ι₁ ≤ u :=
        (Finsupp.mapDomain_mono ha).trans (hprim_eq.1.symm ▸ le_rfl)
      have hle_b : b.mapDomain ι₁ ≤ v :=
        (Finsupp.mapDomain_mono hb).trans (hprim_eq.2.symm ▸ le_rfl)
      have hres := hprim'.2.2 (a.mapDomain ι₁) (b.mapDomain ι₁)
        (fun h ↦ hab (Finsupp.mapDomain_injective hι₁ h)) hlab' hle_a hle_b
      exact ⟨Finsupp.mapDomain_injective hι₁ (hres.1.trans hprim_eq.1.symm),
        Finsupp.mapDomain_injective hι₁ (hres.2.trans hprim_eq.2.symm)⟩
    · rw [hu₁, hv₁]
      exact he
  · rintro ⟨u, v, hprim, he⟩
    refine ⟨u.mapDomain ι₁, v.mapDomain ι₁, ?_, ?_⟩
    · rw [isPrimitiveBinomial_def] at hprim ⊢
      refine ⟨fun h ↦ hprim.1 (Finsupp.mapDomain_injective hι₁ h), ?_, ?_⟩
      · rw [linearCombination_edgeExponent_sum_inl, linearCombination_edgeExponent_sum_inl,
          hprim.2.1]
      · intro a b hab hlin ha hb
        obtain ⟨a₁, a₂, ha_eq, _, ha₂⟩ := sum_edgeSet_decompose H₁ H₂ a
        obtain ⟨b₁, b₂, hb_eq, _, hb₂⟩ := sum_edgeSet_decompose H₁ H₂ b
        have ha₂0 : a₂ = 0 := by
          ext y
          rw [ha₂, Finsupp.zero_apply]
          have hle := ha (ι₂ y)
          have h0 : u.mapDomain ι₁ (ι₂ y) = 0 := by
            rw [Finsupp.mapDomain_of_notMem_range]
            rintro ⟨x, hx⟩
            exact Sum.inl_ne_inr (SimpleGraph.edgeSetSumEquiv.symm.injective hx)
          exact Nat.eq_zero_of_le_zero (h0 ▸ hle)
        have hb₂0 : b₂ = 0 := by
          ext y
          rw [hb₂, Finsupp.zero_apply]
          have hle := hb (ι₂ y)
          have h0 : v.mapDomain ι₁ (ι₂ y) = 0 := by
            rw [Finsupp.mapDomain_of_notMem_range]
            rintro ⟨x, hx⟩
            exact Sum.inl_ne_inr (SimpleGraph.edgeSetSumEquiv.symm.injective hx)
          exact Nat.eq_zero_of_le_zero (h0 ▸ hle)
        rw [ha₂0, Finsupp.mapDomain_zero, add_zero] at ha_eq
        rw [hb₂0, Finsupp.mapDomain_zero, add_zero] at hb_eq
        rw [ha_eq] at hab hlin ha ⊢
        rw [hb_eq] at hab hlin hb ⊢
        rw [linearCombination_edgeExponent_sum_inl, linearCombination_edgeExponent_sum_inl] at hlin
        have hlin' := Finsupp.mapDomain_injective Sum.inl_injective hlin
        have ha₁ : a₁ ≤ u := fun x ↦ by
          have := ha (ι₁ x)
          change (Finsupp.mapDomain ι₁ a₁) (ι₁ x) ≤ (Finsupp.mapDomain ι₁ u) (ι₁ x) at this
          rwa [Finsupp.mapDomain_apply_of_injective hι₁,
            Finsupp.mapDomain_apply_of_injective hι₁] at this
        have hb₁ : b₁ ≤ v := fun x ↦ by
          have := hb (ι₁ x)
          change (Finsupp.mapDomain ι₁ b₁) (ι₁ x) ≤ (Finsupp.mapDomain ι₁ v) (ι₁ x) at this
          rwa [Finsupp.mapDomain_apply_of_injective hι₁,
            Finsupp.mapDomain_apply_of_injective hι₁] at this
        have hab₁ : a₁ ≠ b₁ := fun h ↦ hab (by rw [h])
        obtain ⟨rfl, rfl⟩ := hprim.2.2 a₁ b₁ hab₁ hlin' ha₁ hb₁
        exact ⟨rfl, rfl⟩
    · change 0 < (Finsupp.mapDomain ι₁ u) (ι₁ e) ∨ 0 < (Finsupp.mapDomain ι₁ v) (ι₁ e)
      rwa [Finsupp.mapDomain_apply_of_injective hι₁,
        Finsupp.mapDomain_apply_of_injective hι₁]

private lemma height_edgeToricIdeal_sum_of_isEmpty {V₁ V₂ K : Type*} [Field K]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (hempty : IsEmpty H₁.edgeSet) :
    ((SimpleGraph.sum H₁ H₂).edgeToricIdeal K).height = (H₂.edgeToricIdeal K).height := by
  let e : (SimpleGraph.sum H₁ H₂).edgeSet ≃ H₂.edgeSet :=
    SimpleGraph.edgeSetSumEquiv.trans (Equiv.emptySum H₁.edgeSet H₂.edgeSet)
  let ψ : MvPolynomial (SimpleGraph.sum H₁ H₂).edgeSet K ≃+* MvPolynomial H₂.edgeSet K :=
    (MvPolynomial.renameEquiv K e).toRingEquiv
  have hhom : ((SimpleGraph.sum H₁ H₂).edgeToricHom K) =
      (MvPolynomial.rename (Sum.inr : V₂ → V₁ ⊕ V₂)).comp
        ((H₂.edgeToricHom K).comp (MvPolynomial.renameEquiv K e).toAlgHom) := by
    refine MvPolynomial.algHom_ext fun x ↦ ?_
    obtain ⟨s, rfl⟩ := SimpleGraph.edgeSetSumEquiv.symm.surjective x
    cases s with
    | inl y => exact hempty.elim y
    | inr y =>
      have he : e (SimpleGraph.edgeSetSumEquiv.symm (Sum.inr y)) = y := by
        simp [e]
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, he]
      rw [SimpleGraph.edgeToricHom_X, SimpleGraph.edgeToricHom_X,
        SimpleGraph.coe_edgeSetSumEquiv_symm_inr]
      rcases y with ⟨s, _⟩
      induction s using Sym2.ind with
      | _ u v =>
        change SimpleGraph.edgeSym2Monomial K s(Sum.inr u, Sum.inr v) = _
        rw [SimpleGraph.edgeSym2Monomial_mk, SimpleGraph.edgeSym2Monomial_mk,
          map_mul, MvPolynomial.rename_X, MvPolynomial.rename_X]
  have hmap : ((SimpleGraph.sum H₁ H₂).edgeToricIdeal K).map ψ =
      H₂.edgeToricIdeal K := by
    ext q
    obtain ⟨p, rfl⟩ := ψ.surjective q
    rw [Ideal.mem_map_iff_of_surjective ψ ψ.surjective]
    constructor
    · rintro ⟨p', hp', hpp'⟩
      have hp : p' = p := ψ.injective hpp'
      subst hp
      rw [SimpleGraph.mem_edgeToricIdeal_iff] at hp' ⊢
      have hcomp := AlgHom.congr_fun hhom p'
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at hcomp
      rw [hcomp] at hp'
      exact MvPolynomial.rename_injective (Sum.inr : V₂ → V₁ ⊕ V₂) Sum.inr_injective
        (by simpa [ψ] using hp')
    · intro hp
      refine ⟨p, ?_, rfl⟩
      rw [SimpleGraph.mem_edgeToricIdeal_iff] at hp ⊢
      have hcomp := AlgHom.congr_fun hhom p
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at hcomp
      rw [hcomp]
      change MvPolynomial.rename Sum.inr (H₂.edgeToricHom K (ψ p)) = 0
      rw [hp, map_zero]
  rw [← hmap, RingEquiv.height_map]

/-- Additivity of the height of edge toric ideals under disjoint union (`SimpleGraph.sum`) of
finite simple graphs. -/
theorem height_edgeToricIdeal_sum {V₁ V₂ K : Type*} [Field K] [Finite V₁] [Finite V₂]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) :
    ((SimpleGraph.sum H₁ H₂).edgeToricIdeal K).height =
      (H₁.edgeToricIdeal K).height + (H₂.edgeToricIdeal K).height := by
  suffices h : ∀ n : ℕ, ∀ H₁ : SimpleGraph V₁, H₁.edgeSet.ncard = n →
      ((SimpleGraph.sum H₁ H₂).edgeToricIdeal K).height =
        (H₁.edgeToricIdeal K).height + (H₂.edgeToricIdeal K).height by
    exact h H₁.edgeSet.ncard H₁ rfl
  intro n
  induction n with
  | zero =>
    intro H₁ hcard
    have hempty_set : H₁.edgeSet = ∅ :=
      (Set.ncard_eq_zero (Set.toFinite H₁.edgeSet)).mp hcard
    have hempty : IsEmpty H₁.edgeSet := ⟨fun x ↦ by rw [hempty_set] at x; exact x.2⟩
    rw [edgeToricIdeal_eq_bot_of_isEmpty_edgeSet hempty, Ideal.height_bot, zero_add,
      height_edgeToricIdeal_sum_of_isEmpty H₁ H₂ hempty]
  | succ n ih =>
    intro H₁ hcard
    have hne : H₁.edgeSet.Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite H₁.edgeSet), hcard]
      exact Nat.succ_pos n
    obtain ⟨s, hs⟩ := hne
    let e : H₁.edgeSet := ⟨s, hs⟩
    let e' : (SimpleGraph.sum H₁ H₂).edgeSet := SimpleGraph.edgeSetSumEquiv.symm (Sum.inl e)
    have hcard' : (H₁.deleteEdges {e.1}).edgeSet.ncard = n := by
      have h := ncard_edgeSet_deleteEdge_add_one H₁ e
      omega
    have hih := ih (H₁.deleteEdges {e.1}) hcard'
    by_cases hnd : IsNondegenerateKMY e (H₁.edgeToricIdeal K)
    · have hnd' : IsNondegenerateKMY e' ((SimpleGraph.sum H₁ H₂).edgeToricIdeal K) :=
        (isNondegenerateKMY_sum_inl_iff H₁ H₂ e).mpr hnd
      rw [height_edgeToricIdeal_eq_deleteEdge_add_one_of_isNondegenerateKMY _ e' hnd',
        height_edgeToricIdeal_eq_deleteEdge_add_one_of_isNondegenerateKMY H₁ e hnd,
        deleteEdges_sum_inl, hih, add_right_comm]
    · have hdeg : IsDegenerateKMY e (H₁.edgeToricIdeal K) := by
        rw [isNondegenerateKMY_def, not_not] at hnd
        exact hnd
      have hdeg' : IsDegenerateKMY e' ((SimpleGraph.sum H₁ H₂).edgeToricIdeal K) := by
        have hnd' : ¬ IsNondegenerateKMY e' ((SimpleGraph.sum H₁ H₂).edgeToricIdeal K) :=
          fun h ↦ hnd ((isNondegenerateKMY_sum_inl_iff H₁ H₂ e).mp h)
        rw [isNondegenerateKMY_def, not_not] at hnd'
        exact hnd'
      rw [height_edgeToricIdeal_eq_deleteEdge_of_isDegenerateKMY _ e' hdeg',
        height_edgeToricIdeal_eq_deleteEdge_of_isDegenerateKMY H₁ e hdeg,
        deleteEdges_sum_inl, hih]

end DeletionSequenceAndSum

end Papers.arxiv_2502_08069

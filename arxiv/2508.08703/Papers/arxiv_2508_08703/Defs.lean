module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ema Skottova, Raphael Steiner, "Critical
   edge sets in vertex-critical graphs", arXiv:2508.08703, https://arxiv.org/abs/2508.08703.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ChromaticCritical
public import PaperLib.Data.ZMod.CyclicMetric
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Data.ZMod.Defs

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Real.Basic

/-!
# Core Definitions, Extremal Function, and Circulant Graphs

This module introduces the foundational definitions and basic properties for the formalization of
Skottova and Steiner (*Critical edge sets in vertex-critical graphs*, `arXiv:2508.08703`), built
on canonical `PaperLib` carriers (`SimpleGraph.IsChromaticCritical`,
`SimpleGraph.IsVertexCritical`, and `ZMod.cyclicDist`):
- `isChromaticCritical_cycleGraph_odd`: convenience lemma that odd cycles `cycleGraph n` (`3 ≤ n`)
  are `3`-chromatic-critical (`SimpleGraph.IsChromaticCritical`).
- `IsKRGraph`: `(k, r)`-graphs, i.e., `k`-vertex-critical graphs admitting no critical edge set of
  cardinality at most `r`, together with the extremal function `extremalEdgeCritCount` (`f_k(n)`)
  and the trivial upper bound `f_k(n) < (n - 1) / (k - 1)` for `k ≥ 2` and `n ≥ 2`.
- `cyclicDist_eq_iff_sub`, `cyclicDist_int_eq`: helper characterizations for `ZMod.cyclicDist`.
- `periodLen`, `orderN`, `distSet1`, `distSet2`, `distSet3`, `distSet`, and `critCirculant`: the
  3-parameter circulant graph family `G_{k, m, q}` on `ZMod (q * n_{k, m} + 1)`.
- Non-vacuity and intended-domain witnesses (`isKRGraph_top_four_zero`,
  `existsKRGraphOrder_four_zero_four`, `critCirculant_nontrivial_witness`).

## Main declarations

- `Papers.arxiv_2508_08703.isChromaticCritical_cycleGraph_odd`,
  `Papers.arxiv_2508_08703.IsKRGraph`
- `Papers.arxiv_2508_08703.ExistsKRGraphOrder`,
  `Papers.arxiv_2508_08703.extremalEdgeCritCount`
- `Papers.arxiv_2508_08703.extremalEdgeCritCount_lt_div`
- `Papers.arxiv_2508_08703.cyclicDist_eq_iff_sub`,
  `Papers.arxiv_2508_08703.cyclicDist_int_eq`,
  `Papers.arxiv_2508_08703.periodLen`, `Papers.arxiv_2508_08703.orderN`,
  `Papers.arxiv_2508_08703.distSet1`, `Papers.arxiv_2508_08703.distSet2`,
  `Papers.arxiv_2508_08703.distSet3`, `Papers.arxiv_2508_08703.distSet`,
  `Papers.arxiv_2508_08703.critCirculant`
- `Papers.arxiv_2508_08703.critCirculant_adj_iff`,
  `Papers.arxiv_2508_08703.critCirculant_adj_of_int`,
  `Papers.arxiv_2508_08703.critCirculantShiftIso`,
  `Papers.arxiv_2508_08703.critCirculantNegIso`
- `Papers.arxiv_2508_08703.isKRGraph_top_four_zero`,
  `Papers.arxiv_2508_08703.existsKRGraphOrder_four_zero_four`,
  `Papers.arxiv_2508_08703.critCirculant_nontrivial_witness`

## Source correspondence

Corresponds to Section 1 (definitions, Problem `prob2`, trivial upper bound) and Section 4
(definitions of `n_{k,m}`, `D_1`, `D_2`, `D_3`, `D_{k,m,q}`, `G_{k,m,q}`) of
`main.tex` (`arXiv:2508.08703`).

## Formalization Notes

None (the prose inequality `f_k(n) < (n - 1) / (k - 1)` is stated with the standing domain
assumption `n ≥ 2` since `f_k(n) = 0` for `n ≤ 1`).
-/

@[expose] public section

namespace Papers.arxiv_2508_08703

open SimpleGraph Finset

/-! ### 1. `k`-Critical Graphs and `(k, r)`-Graphs -/

section Criticality

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Every odd cycle graph `cycleGraph n` with `3 ≤ n` is `3`-chromatic-critical. -/
theorem isChromaticCritical_cycleGraph_odd {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) :
    (cycleGraph n).IsChromaticCritical 3 := by
  rw [isChromaticCritical_iff_isVertexCritical_and_isEdgeChromaticCritical]
  have hec : (cycleGraph n).IsEdgeChromaticCritical 3 :=
    isEdgeChromaticCritical_cycleGraph_odd hn hn3
  refine ⟨hec.isVertexCritical_of_forall_exists_adj fun v ↦ ?_, hec⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  refine ⟨v + 1, cycleGraph_adj.mpr (Or.inr (by simp))⟩

/-- A graph `G` is a **`(k, r)`-graph** if it is `k`-vertex-critical and no edge set of size at
most `r` is critical (i.e. removing at most `r` edges preserves chromatic number `k`). -/
def IsKRGraph (G : SimpleGraph V) (k r : ℕ) : Prop :=
  G.IsVertexCritical k ∧
    ∀ R : Set (Sym2 V), R ⊆ G.edgeSet → R.encard ≤ r → (G.deleteEdges R).chromaticNumber = k

/-- Definitional expansion of `IsKRGraph`. -/
lemma isKRGraph_def (G : SimpleGraph V) (k r : ℕ) :
    IsKRGraph G k r =
      (G.IsVertexCritical k ∧
        ∀ R : Set (Sym2 V), R ⊆ G.edgeSet → R.encard ≤ r →
          (G.deleteEdges R).chromaticNumber = k) :=
  rfl

/-- Logical characterization of `IsKRGraph`. -/
@[grind =]
theorem isKRGraph_iff {k r : ℕ} :
    IsKRGraph G k r ↔
      G.IsVertexCritical k ∧
        ∀ R : Set (Sym2 V), R ⊆ G.edgeSet → R.encard ≤ r →
          (G.deleteEdges R).chromaticNumber = k :=
  Iff.rfl

/-- A `(k, r)`-graph is `k`-vertex-critical. -/
theorem IsKRGraph.isVertexCritical {k r : ℕ} (h : IsKRGraph G k r) : G.IsVertexCritical k :=
  h.1

/-- Removing any subset of at most `r` edges (not necessarily contained in `G.edgeSet`) from a
`(k, r)`-graph leaves chromatic number `k`. -/
theorem IsKRGraph.chromaticNumber_deleteEdges {k r : ℕ} (h : IsKRGraph G k r)
    {R : Set (Sym2 V)} (hR : R.encard ≤ r) : (G.deleteEdges R).chromaticNumber = k := by
  have heq : G.deleteEdges R = G.deleteEdges (R ∩ G.edgeSet) := by
    ext u v
    simp only [deleteEdges_adj, Set.mem_inter_iff, mem_edgeSet]
    tauto
  rw [heq]
  exact h.2 (R ∩ G.edgeSet) Set.inter_subset_right
    ((Set.encard_le_encard Set.inter_subset_left).trans hR)

/-- Removing any edge set of size at most `r` from a `(k, r)`-graph with `1 ≤ k` yields a graph
that is not `(k - 1)`-colorable. -/
theorem IsKRGraph.not_colorable_deleteEdges {k r : ℕ} (h : IsKRGraph G k r) (hk : 1 ≤ k)
    {R : Set (Sym2 V)} (hR : R.encard ≤ r) : ¬ (G.deleteEdges R).Colorable (k - 1) := by
  intro hc
  have hle := hc.chromaticNumber_le
  rw [h.chromaticNumber_deleteEdges hR] at hle
  have : k ≤ k - 1 := Nat.cast_le.mp hle
  omega

/-- Finite-set characterization of `(k, r)`-graphs: for `k ≥ 1`, `G` is a `(k, r)`-graph iff `G`
is `k`-vertex-critical and `G - R` is not `(k - 1)`-colorable for every `R : Finset (Sym2 V)`
of cardinality at most `r`. -/
theorem isKRGraph_iff_finset {k r : ℕ} (hk : 1 ≤ k) :
    IsKRGraph G k r ↔
      G.IsVertexCritical k ∧
        ∀ R : Finset (Sym2 V), R.card ≤ r →
          ¬ (G.deleteEdges (R : Set (Sym2 V))).Colorable (k - 1) := by
  constructor
  · intro h
    refine ⟨h.1, fun R hR ↦ h.not_colorable_deleteEdges hk ?_⟩
    simpa [Set.encard_coe_eq_coe_finsetCard] using hR
  · rintro ⟨hvc, hnc⟩
    refine ⟨hvc, fun R _ hR ↦ ?_⟩
    have hfin : R.Finite := Set.finite_of_encard_le_coe hR
    let Rf : Finset (Sym2 V) := hfin.toFinset
    have hRf_eq : (Rf : Set (Sym2 V)) = R := hfin.coe_toFinset
    have hRf_card : Rf.card ≤ r := by
      have : (Rf.card : ℕ∞) ≤ (r : ℕ∞) := by
        rw [← Set.encard_coe_eq_coe_finsetCard, hRf_eq]
        exact hR
      exact Nat.cast_le.mp this
    have hdel_nc : ¬ (G.deleteEdges R).Colorable (k - 1) := hRf_eq ▸ hnc Rf hRf_card
    have hge : (k : ℕ∞) ≤ (G.deleteEdges R).chromaticNumber := by
      rw [le_chromaticNumber_iff_colorable]
      intro m hm
      by_contra hlt
      exact hdel_nc (hm.mono (by omega))
    have hle : (G.deleteEdges R).chromaticNumber ≤ k := by
      rw [← hvc.chromaticNumber_eq]
      exact chromaticNumber_mono_of_hom ⟨id, fun {u v} huv ↦ (deleteEdges_adj.mp huv).1⟩
    exact le_antisymm hle hge

/-- Downward monotonicity in `r` for `IsKRGraph`. -/
theorem IsKRGraph.mono_right {k r r' : ℕ} (hr : r' ≤ r) (h : IsKRGraph G k r) :
    IsKRGraph G k r' :=
  ⟨h.1, fun R hRG hR ↦ h.2 R hRG (hR.trans (Nat.cast_le.mpr hr))⟩

/-- Graph isomorphisms preserve `IsKRGraph`. -/
theorem IsKRGraph.of_iso {k r : ℕ} (h : IsKRGraph G k r) (e : G ≃g H) : IsKRGraph H k r := by
  refine ⟨h.1.of_iso e, fun R _ hR ↦ ?_⟩
  let R' : Set (Sym2 V) := Sym2.map e.symm '' R
  have hmem : ∀ u v : V, s(u, v) ∈ R' ↔ s(e u, e v) ∈ R := by
    intro u v
    constructor
    · rintro ⟨a, ha, hae⟩
      have ha_eq : a = s(e u, e v) := by
        have h1 : Sym2.map e (Sym2.map e.symm a) = Sym2.map e s(u, v) :=
          congrArg (Sym2.map e) hae
        have h2 : Sym2.map e (Sym2.map e.symm a) = a := by
          induction a using Sym2.ind with | _ x y => simp
        rw [h2] at h1
        simpa using h1
      rwa [ha_eq] at ha
    · intro ha
      refine ⟨s(e u, e v), ha, ?_⟩
      simp
  have hiso : G.deleteEdges R' ≃g H.deleteEdges R :=
    { toEquiv := e.toEquiv
      map_rel_iff' := by
        intro u v
        rw [deleteEdges_adj, deleteEdges_adj, RelIso.coe_fn_toEquiv, e.map_rel_iff, hmem u v] }
  rw [← chromaticNumber_congr hiso]
  exact h.chromaticNumber_deleteEdges ((Set.encard_image_le _ _).trans hR)

/-- Graph isomorphisms preserve and reflect `IsKRGraph`. -/
theorem Iso.isKRGraph_iff {k r : ℕ} (e : G ≃g H) : IsKRGraph G k r ↔ IsKRGraph H k r :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- `ExistsKRGraphOrder k r n` asserts that there exists a `(k, r)`-graph of order `n`. -/
def ExistsKRGraphOrder (k r n : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin n), IsKRGraph G k r

/-- Equivalence between `ExistsKRGraphOrder k r n` and existence on any `Type` of card `n`. -/
theorem existsKRGraphOrder_iff_exists {k r n : ℕ} :
    ExistsKRGraphOrder k r n ↔
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), Fintype.card V = n ∧ IsKRGraph G k r := by
  constructor
  · rintro ⟨G, hG⟩
    exact ⟨Fin n, inferInstance, G, Fintype.card_fin n, hG⟩
  · rintro ⟨V, hfin, G, hcard, hG⟩
    let e : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
    exact ⟨G.comap e.symm, hG.of_iso (Iso.comap e.symm G).symm⟩

/-- Helper lemma: extracting `∃ G : SimpleGraph V` on an arbitrary `V` with `Fintype.card V = n`
to `ExistsKRGraphOrder k r n`. -/
theorem existsKRGraphOrder_of_card_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k r n : ℕ} (hcard : Fintype.card V = n) (hG : IsKRGraph G k r) :
    ExistsKRGraphOrder k r n := by
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
  exact ⟨G.comap e.symm, hG.of_iso (Iso.comap e.symm G).symm⟩

/-- The extremal function `f_k(n)`: the largest integer `r ≥ 1` such that there exists a
`(k, r)`-graph on `n` vertices, or `0` if no such graph exists for any `r ≥ 1`. -/
noncomputable def extremalEdgeCritCount (k n : ℕ) : ℕ :=
  sSup {r : ℕ | 1 ≤ r ∧ ExistsKRGraphOrder k r n}

/-- Trivial counting upper bound: for any `(k, r)`-graph `G` on a finite vertex type `V` with
`2 ≤ k`, we have `2 ≤ Fintype.card V` and `(r + 1) * (k - 1) ≤ Fintype.card V - 1`. -/
theorem IsKRGraph.succ_mul_pred_le_card_sub_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k r : ℕ} (hk : 2 ≤ k) (hG : IsKRGraph G k r) :
    2 ≤ Fintype.card V ∧ (r + 1) * (k - 1) ≤ Fintype.card V - 1 := by
  classical
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨hnc, hc⟩ := isVertexCritical_succ_iff_colorable.mp hG.1
  have hne : Nonempty V := not_isEmpty_iff.mp fun _ ↦ hnc (Colorable.of_isEmpty k')
  have h2card : 2 ≤ Fintype.card V := by
    by_contra hlt
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hbot : G = ⊥ := by
      ext u v
      simp only [bot_adj, iff_false]
      intro hadj
      exact G.ne_of_adj hadj (Subsingleton.elim u v)
    have hc1 : G.Colorable 1 := colorable_one_iff.mpr hbot
    exact hnc (hc1.mono (by omega))
  refine ⟨h2card, ?_⟩
  obtain ⟨v₀⟩ := hne
  obtain ⟨C⟩ := hc v₀
  let V' : Finset V := Finset.univ.erase v₀
  let classOf (c : Fin k') : Finset V :=
    V'.filter fun w ↦ ∃ hw : w ≠ v₀, C ⟨w, hw⟩ = c
  have hpart : V'.card = ∑ c : Fin k', (classOf c).card := by
    have hdisj : ((Finset.univ : Finset (Fin k')) : Set _).PairwiseDisjoint classOf := by
      intro c₁ _ c₂ _ hne_c
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      obtain ⟨_, hw, hc₁⟩ := Finset.mem_filter.mp hw₁
      obtain ⟨_, _, hc₂⟩ := Finset.mem_filter.mp hw₂
      exact hne_c (hc₁.symm.trans hc₂)
    have hbi : (Finset.univ : Finset (Fin k')).biUnion classOf = V' := by
      ext w
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, classOf,
        V', Finset.mem_erase, ne_eq]
      constructor
      · rintro ⟨_, hwv, _, _⟩
        exact hwv
      · intro hwv
        exact ⟨C ⟨w, hwv.1⟩, hwv, hwv.1, rfl⟩
    rw [← hbi, Finset.card_biUnion hdisj]
  have hV'card : V'.card = Fintype.card V - 1 := by
    simp [V', Finset.card_erase_of_mem]
  have hex : ∃ c ∈ (Finset.univ : Finset (Fin k')),
      k' * (classOf c).card ≤ V'.card := by
    by_contra! hgt
    have hsum : (∑ c ∈ (Finset.univ : Finset (Fin k')), k' * (classOf c).card) >
        ∑ _c ∈ (Finset.univ : Finset (Fin k')), V'.card :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        fun c _ ↦ hgt c (Finset.mem_univ _)
    rw [← Finset.mul_sum, ← hpart, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Nat.mul_comm] at hsum
    exact lt_irrefl _ hsum
  obtain ⟨c₀, _, hc₀⟩ := hex
  let R : Finset (Sym2 V) := (classOf c₀).image fun w ↦ s(v₀, w)
  have hRcard : R.card ≤ (classOf c₀).card := Finset.card_image_le
  have hcolR : (G.deleteEdges (R : Set (Sym2 V))).Colorable k' := by
    refine ⟨Coloring.mk
      (fun w ↦ if hw : w = v₀ then c₀ else C ⟨w, hw⟩) ?_⟩
    intro u w huw
    obtain ⟨hadj, hnmem⟩ := deleteEdges_adj.mp huw
    split_ifs with hu hw hw
    · exact absurd (hu.trans hw.symm) (G.ne_of_adj hadj)
    · intro heq
      apply hnmem
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hw, Finset.mem_univ _⟩,
        hw, heq.symm⟩, ?_⟩
      simp [hu]
    · intro heq
      apply hnmem
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hu, Finset.mem_univ _⟩,
        hu, heq⟩, ?_⟩
      simp [hw, Sym2.eq_swap]
    · exact C.valid hadj
  have hRgt : r < R.card := by
    by_contra hle
    exact (isKRGraph_iff_finset (by omega)).mp hG |>.2 R (by omega) hcolR
  have hmul : (r + 1) * k' ≤ (classOf c₀).card * k' :=
    Nat.mul_le_mul_right k' (by omega)
  calc (r + 1) * (k' + 1 - 1) = (r + 1) * k' := by simp
    _ ≤ (classOf c₀).card * k' := hmul
    _ = k' * (classOf c₀).card := Nat.mul_comm _ _
    _ ≤ V'.card := hc₀
    _ = Fintype.card V - 1 := hV'card

/-- The set of achievable `r ≥ 1` for order `n` and `k ≥ 2` is bounded above. -/
theorem extremalEdgeCritCount_bddAbove {k n : ℕ} (hk : 2 ≤ k) :
    BddAbove {r : ℕ | 1 ≤ r ∧ ExistsKRGraphOrder k r n} := by
  refine ⟨n, fun r hr ↦ ?_⟩
  obtain ⟨G, hG⟩ := hr.2
  have h := (hG.succ_mul_pred_le_card_sub_one hk).2
  rw [Fintype.card_fin] at h
  have hk1 : 1 ≤ k - 1 := by omega
  have : r + 1 ≤ (r + 1) * (k - 1) := Nat.le_mul_of_pos_right _ hk1
  omega

/-- Any `r ≥ 1` achieved by a `(k, r)`-graph of order `n` (`k ≥ 2`) satisfies `r ≤ f_k(n)`. -/
theorem le_extremalEdgeCritCount {k r n : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r)
    (hex : ExistsKRGraphOrder k r n) : r ≤ extremalEdgeCritCount k n :=
  le_csSup (extremalEdgeCritCount_bddAbove hk) ⟨hr, hex⟩

/-- If `f_k(n) ≥ 1` with `k ≥ 2`, then there exists a `(k, f_k(n))`-graph of order `n`. -/
theorem existsKRGraphOrder_extremalEdgeCritCount {k n : ℕ} (hk : 2 ≤ k)
    (hpos : 1 ≤ extremalEdgeCritCount k n) :
    ExistsKRGraphOrder k (extremalEdgeCritCount k n) n := by
  have hne : {r : ℕ | 1 ≤ r ∧ ExistsKRGraphOrder k r n}.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hz : extremalEdgeCritCount k n = 0 := by
      simp [extremalEdgeCritCount, hempty]
    omega
  exact (Nat.sSup_mem hne (extremalEdgeCritCount_bddAbove hk)).2

/-- Trivial upper bound: `(f_k(n) : ℝ) < (n - 1) / (k - 1)` for all `k ≥ 2` and `n ≥ 2`. -/
theorem extremalEdgeCritCount_lt_div {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) :
    (extremalEdgeCritCount k n : ℝ) < ((n : ℝ) - 1) / ((k : ℝ) - 1) := by
  have hkpos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [lt_div_iff₀ hkpos]
  by_cases hpos : 1 ≤ extremalEdgeCritCount k n
  · obtain ⟨G, hG⟩ := existsKRGraphOrder_extremalEdgeCritCount hk hpos
    have hnat := (hG.succ_mul_pred_le_card_sub_one hk).2
    rw [Fintype.card_fin] at hnat
    have hreal : ((extremalEdgeCritCount k n : ℝ) + 1) * ((k : ℝ) - 1) ≤ (n : ℝ) - 1 := by
      have h1 : (((extremalEdgeCritCount k n + 1) * (k - 1) : ℕ) : ℝ) ≤
          ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast [show 1 ≤ k by omega, show 1 ≤ n by omega] at h1
      exact h1
    linarith
  · have hz : extremalEdgeCritCount k n = 0 := by omega
    rw [hz, Nat.cast_zero, zero_mul]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith

end Criticality

/-! ### 2. Cyclic Distance and `G_{k, m, q}` Circulant Graphs -/

section Circulant

/-- Congruence characterization of `ZMod.cyclicDist`: for `d ≤ N / 2`,
`ZMod.cyclicDist x y = d` if and only if `x - y = d` or `y - x = d`. -/
theorem cyclicDist_eq_iff_sub {N : ℕ} [NeZero N] {x y : ZMod N} {d : ℕ} (hd : d ≤ N / 2) :
    ZMod.cyclicDist x y = d ↔ x - y = (d : ZMod N) ∨ y - x = (d : ZMod N) := by
  have hNpos : 0 < N := NeZero.pos N
  have hd_lt : d < N := by omega
  have hd_eq : ZMod.cyclicDist (d : ZMod N) 0 = d := by
    rw [ZMod.cyclicDist_natCast_eq_min hd_lt]
    exact min_eq_left (by omega)
  conv_lhs => rw [← hd_eq]
  rw [ZMod.cyclicDist_eq_iff_sub_eq_or_neg, sub_zero]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · right
      rw [← neg_sub, h, neg_neg]
  · rintro (h | h)
    · exact Or.inl h
    · right
      rw [← neg_sub, h]

/-- Cyclic distance of integers within `N / 2` equals their integer absolute difference. -/
theorem cyclicDist_int_eq {N : ℕ} [NeZero N] {a b : ℤ} (h : (a - b).natAbs ≤ N / 2) :
    ZMod.cyclicDist (a : ZMod N) (b : ZMod N) = (a - b).natAbs := by
  rw [cyclicDist_eq_iff_sub h]
  rcases le_or_gt b a with hba | hab
  · left
    have hd_eq : (((a - b).natAbs : ℕ) : ℤ) = a - b :=
      Int.ofNat_natAbs_of_nonneg (sub_nonneg.mpr hba)
    rw [← Int.cast_natCast (R := ZMod N), hd_eq, Int.cast_sub]
  · right
    have hd_eq : (((a - b).natAbs : ℕ) : ℤ) = b - a := by
      rw [show a - b = -(b - a) by ring, Int.natAbs_neg]
      exact Int.ofNat_natAbs_of_nonneg (sub_nonneg.mpr (le_of_lt hab))
    rw [← Int.cast_natCast (R := ZMod N), hd_eq, Int.cast_sub]

/-- Period length `n_{k, m}`: `(k - 1) * m` for odd `k`, `2 * (k - 1) * m` for even `k`. -/
def periodLen (k m : ℕ) : ℕ :=
  if Odd k then (k - 1) * m else 2 * (k - 1) * m

lemma periodLen_def (k m : ℕ) :
    periodLen k m = if Odd k then (k - 1) * m else 2 * (k - 1) * m := rfl

lemma periodLen_of_odd {k m : ℕ} (hk : Odd k) : periodLen k m = (k - 1) * m :=
  ite_eq_left_iff.mpr fun h ↦ absurd hk h

lemma periodLen_of_even {k m : ℕ} (hk : Even k) : periodLen k m = 2 * (k - 1) * m :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_odd_iff_even.mpr hk)

lemma periodLen_pos {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) : 0 < periodLen k m := by
  rw [periodLen_def]
  have hk1 : 1 ≤ k - 1 := by omega
  split_ifs <;> exact Nat.pos_of_ne_zero (by positivity)

lemma even_periodLen {k m : ℕ} (hk : 1 ≤ k) : Even (periodLen k m) := by
  rw [periodLen_def]
  split_ifs with hodd
  · obtain ⟨t, ht⟩ := hodd
    have hksub : k - 1 = 2 * t := by omega
    rw [hksub]
    exact ⟨t * m, by ring⟩
  · exact ⟨(k - 1) * m, by ring⟩

lemma two_mul_dvd_periodLen {k m : ℕ} (hk : 1 ≤ k) : 2 * m ∣ periodLen k m := by
  rw [periodLen_def]
  split_ifs with hodd
  · obtain ⟨t, ht⟩ := hodd
    have hksub : k - 1 = 2 * t := by omega
    rw [hksub]
    exact ⟨t, by ring⟩
  · exact ⟨k - 1, by ring⟩

lemma sub_one_dvd_periodLen (k m : ℕ) : k - 1 ∣ periodLen k m := by
  rw [periodLen_def]
  split_ifs
  · exact ⟨m, rfl⟩
  · exact ⟨2 * m, by ring⟩

/-- Order `N = q * n_{k, m} + 1` of the circulant graph `G_{k, m, q}`. -/
def orderN (k m q : ℕ) : ℕ := q * periodLen k m + 1

lemma orderN_def (k m q : ℕ) : orderN k m q = q * periodLen k m + 1 := rfl

instance instNeZeroOrderN (k m q : ℕ) : NeZero (orderN k m q) := ⟨Nat.succ_ne_zero _⟩

/-- First distance set `D_1 = {1, 3, ..., 2m - 1}`. -/
def distSet1 (m : ℕ) : Set ℕ :=
  {d : ℕ | Odd d ∧ d < 2 * m}

lemma mem_distSet1_iff {m d : ℕ} : d ∈ distSet1 m ↔ Odd d ∧ d < 2 * m := Iff.rfl

/-- Second distance set `D_2`. -/
def distSet2 (k m q : ℕ) : Set ℕ :=
  {d : ℕ | ∃ q' < q / 2,
    if Odd k then 2 * m + q' * periodLen k m ≤ d ∧ d ≤ (k - 3) * m + 1 + q' * periodLen k m
    else 2 * m + q' * periodLen k m ≤ d ∧ d ≤ (k - 4) * m + 2 + q' * periodLen k m}

lemma mem_distSet2_iff {k m q d : ℕ} :
    d ∈ distSet2 k m q ↔ ∃ q' < q / 2,
      if Odd k then 2 * m + q' * periodLen k m ≤ d ∧ d ≤ (k - 3) * m + 1 + q' * periodLen k m
      else 2 * m + q' * periodLen k m ≤ d ∧ d ≤ (k - 4) * m + 2 + q' * periodLen k m := Iff.rfl

/-- Third distance set `D_3` (empty when `k` is odd). -/
def distSet3 (k m q : ℕ) : Set ℕ :=
  {d : ℕ | Even k ∧ ∃ q' < q / 2,
    (k + 2) * m - 1 + q' * periodLen k m ≤ d ∧ d ≤ (2 * k - 4) * m + 1 + q' * periodLen k m}

lemma mem_distSet3_iff {k m q d : ℕ} :
    d ∈ distSet3 k m q ↔ Even k ∧ ∃ q' < q / 2,
      (k + 2) * m - 1 + q' * periodLen k m ≤ d ∧ d ≤ (2 * k - 4) * m + 1 + q' * periodLen k m :=
  Iff.rfl

/-- Full distance set `D_{k, m, q} = D_1 ∪ D_2 ∪ D_3`. -/
def distSet (k m q : ℕ) : Set ℕ :=
  distSet1 m ∪ distSet2 k m q ∪ distSet3 k m q

lemma mem_distSet_iff {k m q d : ℕ} :
    d ∈ distSet k m q ↔ d ∈ distSet1 m ∨ d ∈ distSet2 k m q ∨ d ∈ distSet3 k m q := by
  simp only [distSet, Set.mem_union, or_assoc]

/-- Every distance in `D_{k, m, q}` lies in `[1, (N - 1) / 2]` when `k ≥ 4`, `m ≥ 1`, `q ≥ 2`,
and `Even q`. -/
theorem distSet_subset_Icc {k m q d : ℕ} (hk : 4 ≤ k) (hm : 1 ≤ m) (hq2 : 2 ≤ q) (hq : Even q)
    (hd : d ∈ distSet k m q) : 1 ≤ d ∧ d ≤ orderN k m q / 2 := by
  have hN_half : orderN k m q / 2 = (q / 2) * periodLen k m := by
    obtain ⟨t, rfl⟩ := hq
    rw [orderN_def, ← two_mul t, Nat.mul_assoc,
      show 2 * (t * periodLen k m) + 1 = 1 + 2 * (t * periodLen k m) by ring,
      Nat.add_mul_div_left _ _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
    simp
  rw [hN_half]
  rcases mem_distSet_iff.mp hd with h1 | h2 | h3
  · rw [mem_distSet1_iff] at h1
    refine ⟨h1.1.pos, ?_⟩
    have hper : 2 * m ≤ periodLen k m := by
      rw [periodLen_def]
      split_ifs with hodd
      · have hk5 : 5 ≤ k := by
          rcases eq_or_lt_of_le hk with rfl | hgt
          · exact absurd hodd (by decide)
          · exact hgt
        have hksub : 4 ≤ k - 1 := by omega
        calc 2 * m ≤ 4 * m := by omega
          _ ≤ (k - 1) * m := Nat.mul_le_mul_right m hksub
      · have hksub : 3 ≤ k - 1 := by omega
        calc 2 * m ≤ 2 * (3 * m) := by omega
          _ ≤ 2 * ((k - 1) * m) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right m hksub)
          _ = 2 * (k - 1) * m := by ring
    have hq1 : 1 ≤ q / 2 := by omega
    calc d ≤ 2 * m := h1.2.le
      _ ≤ periodLen k m := hper
      _ = 1 * periodLen k m := (one_mul _).symm
      _ ≤ (q / 2) * periodLen k m := Nat.mul_le_mul_right _ hq1
  · rw [mem_distSet2_iff] at h2
    obtain ⟨q', hq', hbounds⟩ := h2
    split_ifs at hbounds with hodd
    · have hk5 : 5 ≤ k := by
        rcases eq_or_lt_of_le hk with rfl | hgt
        · exact absurd hodd (by decide)
        · exact hgt
      have h1 : 1 ≤ 2 * m + q' * periodLen k m := by omega
      have h2 : (k - 3) * m + 1 + q' * periodLen k m ≤ (q / 2) * periodLen k m := by
        rw [periodLen_of_odd hodd]
        have hq'1 : q' + 1 ≤ q / 2 := hq'
        have hstep : (k - 3) * m + 1 ≤ (k - 1) * m := by
          have : (k - 3) + 2 = k - 1 := by omega
          rw [← this, Nat.add_mul]
          omega
        calc (k - 3) * m + 1 + q' * ((k - 1) * m)
            ≤ (k - 1) * m + q' * ((k - 1) * m) := Nat.add_le_add_right hstep _
          _ = (q' + 1) * ((k - 1) * m) := by ring
          _ ≤ (q / 2) * ((k - 1) * m) := Nat.mul_le_mul_right _ hq'1
      omega
    · have hev : Even k := Nat.not_odd_iff_even.mp hodd
      have h1 : 1 ≤ 2 * m + q' * periodLen k m := by omega
      have h2 : (k - 4) * m + 2 + q' * periodLen k m ≤ (q / 2) * periodLen k m := by
        rw [periodLen_of_even hev]
        have hq'1 : q' + 1 ≤ q / 2 := hq'
        have hksub : k - 4 ≤ 2 * (k - 1) - 2 := by omega
        have hstep : (k - 4) * m + 2 ≤ 2 * (k - 1) * m := by
          have h2le : 2 * (k - 1) = (k - 4) + (k + 2) := by omega
          rw [h2le, Nat.add_mul]
          have : 2 ≤ (k + 2) * m := by nlinarith
          omega
        calc (k - 4) * m + 2 + q' * (2 * (k - 1) * m)
            ≤ 2 * (k - 1) * m + q' * (2 * (k - 1) * m) := Nat.add_le_add_right hstep _
          _ = (q' + 1) * (2 * (k - 1) * m) := by ring
          _ ≤ (q / 2) * (2 * (k - 1) * m) := Nat.mul_le_mul_right _ hq'1
      omega
  · rw [mem_distSet3_iff] at h3
    obtain ⟨hev, q', hq', h1, h2⟩ := h3
    have hlow : 1 ≤ (k + 2) * m - 1 + q' * periodLen k m := by
      have : 6 ≤ (k + 2) * m := by nlinarith
      omega
    have hhigh : (2 * k - 4) * m + 1 + q' * periodLen k m ≤ (q / 2) * periodLen k m := by
      rw [periodLen_of_even hev]
      have hq'1 : q' + 1 ≤ q / 2 := hq'
      have hstep : (2 * k - 4) * m + 1 ≤ 2 * (k - 1) * m := by
        have h2le : 2 * (k - 1) = (2 * k - 4) + 2 := by omega
        rw [h2le, Nat.add_mul]
        omega
      calc (2 * k - 4) * m + 1 + q' * (2 * (k - 1) * m)
          ≤ 2 * (k - 1) * m + q' * (2 * (k - 1) * m) := Nat.add_le_add_right hstep _
        _ = (q' + 1) * (2 * (k - 1) * m) := by ring
        _ ≤ (q / 2) * (2 * (k - 1) * m) := Nat.mul_le_mul_right _ hq'1
    omega

/-- The 3-parameter circulant graph `G_{k, m, q}` on `ZMod (orderN k m q)`. -/
def critCirculant (k m q : ℕ) : SimpleGraph (ZMod (orderN k m q)) :=
  SimpleGraph.circulantGraph ((fun d : ℕ ↦ (d : ZMod (orderN k m q))) '' distSet k m q)

/-- Adjacency characterization of `critCirculant k m q` in terms of `ZMod.cyclicDist`. -/
theorem critCirculant_adj_iff {k m q : ℕ} (hk : 4 ≤ k) (hm : 1 ≤ m) (hq2 : 2 ≤ q) (hq : Even q)
    (x y : ZMod (orderN k m q)) :
    (critCirculant k m q).Adj x y ↔ ZMod.cyclicDist x y ∈ distSet k m q := by
  simp only [critCirculant, circulantGraph_adj, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨d, hd, hxy⟩ | ⟨d, hd, hyx⟩⟩
    · obtain ⟨_, hd2⟩ := distSet_subset_Icc hk hm hq2 hq hd
      have hcd : ZMod.cyclicDist x y = d := (cyclicDist_eq_iff_sub hd2).mpr (Or.inl hxy.symm)
      exact hcd ▸ hd
    · obtain ⟨_, hd2⟩ := distSet_subset_Icc hk hm hq2 hq hd
      have hcd : ZMod.cyclicDist x y = d := (cyclicDist_eq_iff_sub hd2).mpr (Or.inr hyx.symm)
      exact hcd ▸ hd
  · intro hmem
    set d := ZMod.cyclicDist x y
    obtain ⟨hd1, hd2⟩ := distSet_subset_Icc hk hm hq2 hq hmem
    have heq := (cyclicDist_eq_iff_sub hd2).mp rfl
    have hne : x ≠ y := by
      intro hxy
      subst hxy
      simp [d] at hd1
    refine ⟨hne, ?_⟩
    rcases heq with hxy | hyx
    · exact Or.inl ⟨d, hmem, hxy.symm⟩
    · exact Or.inr ⟨d, hmem, hyx.symm⟩

/-- Integer-coordinate adjacency criterion: if `|(x - y : ℤ)| ∈ distSet k m q`, then the
residues of `x` and `y` modulo `orderN k m q` are adjacent in `critCirculant k m q`. -/
theorem critCirculant_adj_of_int {k m q : ℕ} (hk : 4 ≤ k) (hm : 1 ≤ m) (hq2 : 2 ≤ q) (hq : Even q)
    {x y : ℤ} (hd : (x - y).natAbs ∈ distSet k m q) :
    (critCirculant k m q).Adj (x : ZMod (orderN k m q)) (y : ZMod (orderN k m q)) := by
  rw [critCirculant_adj_iff hk hm hq2 hq]
  have hd2 : (x - y).natAbs ≤ orderN k m q / 2 := (distSet_subset_Icc hk hm hq2 hq hd).2
  rwa [cyclicDist_int_eq hd2]

/-- Every cyclic shift `x ↦ x + c` is a graph automorphism of `critCirculant k m q`. -/
def critCirculantShiftIso (k m q : ℕ) (c : ZMod (orderN k m q)) :
    critCirculant k m q ≃g critCirculant k m q where
  toEquiv := Equiv.addRight c
  map_rel_iff' := by
    intro u v
    simp [critCirculant]

@[simp]
theorem critCirculantShiftIso_apply (k m q : ℕ) (c x : ZMod (orderN k m q)) :
    critCirculantShiftIso k m q c x = x + c := rfl

/-- Negation `x ↦ -x` (reversal of circular ordering) is a graph automorphism of
`critCirculant k m q`. -/
def critCirculantNegIso (k m q : ℕ) : critCirculant k m q ≃g critCirculant k m q where
  toEquiv := Equiv.neg (ZMod (orderN k m q))
  map_rel_iff' := by
    intro u v
    simp only [Equiv.neg_apply, critCirculant, circulantGraph_adj, neg_inj, neg_sub_neg, or_comm]

@[simp]
theorem critCirculantNegIso_apply (k m q : ℕ) (x : ZMod (orderN k m q)) :
    critCirculantNegIso k m q x = -x := rfl

end Circulant

/-! ### 3. Non-Vacuity and Intended-Domain Witnesses -/

section Witnesses

/-- Non-vacuity witness: the complete graph `⊤` on `Fin 4` is a `(4, 0)`-graph. -/
theorem isKRGraph_top_four_zero : IsKRGraph (⊤ : SimpleGraph (Fin 4)) 4 0 := by
  have hvc : (⊤ : SimpleGraph (Fin 4)).IsVertexCritical 4 := by
    simpa using (isVertexCritical_top (V := Fin 4))
  refine ⟨hvc, fun R _ hR ↦ ?_⟩
  have hR0 : R = ∅ := Set.encard_eq_zero.mp (nonpos_iff_eq_zero.mp (by simpa using hR))
  subst hR0
  simp

/-- Non-vacuity witness: there exists a `(4, 0)`-graph of order `4`. -/
theorem existsKRGraphOrder_four_zero_four : ExistsKRGraphOrder 4 0 4 :=
  ⟨⊤, isKRGraph_top_four_zero⟩

/-- Intended-domain witness: `critCirculant 5 1 2` has at least one edge. -/
theorem critCirculant_nontrivial_witness :
    ∃ x y : ZMod (orderN 5 1 2), (critCirculant 5 1 2).Adj x y := by
  refine ⟨((1 : ℤ) : ZMod (orderN 5 1 2)), ((0 : ℤ) : ZMod (orderN 5 1 2)), ?_⟩
  apply critCirculant_adj_of_int (by decide) (by decide) (by decide) (by decide)
  rw [mem_distSet_iff]
  left
  rw [mem_distSet1_iff]
  exact ⟨by decide, by decide⟩

end Witnesses

end Papers.arxiv_2508_08703

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarosław Grytczuk, Bartłomiej Pawlik,
   Andrzej Ruciński, "Shuffle squares and ordered nest-free graphs", arXiv:2503.22043,
   https://arxiv.org/abs/2503.22043. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_22043.CanonicalTwins
public import Papers.arxiv_2503_22043.NestFreeGraph

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Flatten
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Prod.Lex.Basic

/-!
# Graphic Characterization of Canonical Twins and Shuffle Squares

This module formalizes Section 2.1 (matching graph $M_{X,Y}$, contracted run multigraph $G_{X,Y}$,
unique reconstruction of canonical twins from ordered nest-free multigraphs, and Proposition 1
characterizing shuffle squares) together with the `wordOfRuns` run-specification interface of
`Shuffle_Squares_final.tex` under standard Lean axioms.

## Main declarations

- `twinsMatching`, `isNestFree_twinsMatching`, `edgeMin_twinsMatching`, `edgeMax_twinsMatching`,
  `degree_twinsMatching`: the ordered matching multigraph $M_{X,Y}$ on $\mathrm{Fin}\,|w|$
  associated to twins $(I, J)$ and its endpoint, nest-freeness, and vertex-degree properties.
- `twinsRunGraph`, `vertexSet_twinsRunGraph`, `finite_edgeSet_twinsRunGraph`,
  `isNestFree_twinsRunGraph`, `runLetter_eq_of_isLink_twinsRunGraph`,
  `rightDegree_twinsRunGraph`, `leftDegree_twinsRunGraph`, `degree_twinsRunGraph`: the contracted
  ordered run multigraph $G_{X,Y}$ on $\mathrm{Fin}\,|\mathrm{runs}(w)|$ and its directed/total
  degree formulas.
- `IsTwinsRunGraph`, `graphLeftSupport`, `graphRightSupport`, `isCanonicalTwins_graphSupports`,
  `graphLeftSupport_twinsRunGraph`, `graphRightSupport_twinsRunGraph`: admissible capacity-bounded
  nest-free run graphs, canonical twin support reconstruction from right and left degrees, deficit
  bounds on deletion distance, and uniqueness of canonical twin reconstruction.
- `IsShuffleSquareGraph`, `IsShuffleSquareGraph.finite_edgeSet`,
  `IsShuffleSquareGraph.canonicalPerfectTwins`, `IsShuffleSquareGraph.isShuffleSquare`,
  `isShuffleSquare_iff_exists_isShuffleSquareGraph`, `isShuffleSquare_iff_exists_graph`,
  `isShuffleSquare_iff_exists_fin_graph`, `isShuffleSquare_iff_exists_multigraphOfWeight`:
  the graphic characterization of shuffle squares.
- `wordOfRuns`, `IsRunSpec`, `runs_wordOfRuns`, `isShuffleSquare_wordOfRuns_of_graph`,
  `isShuffleSquare_wordOfRuns_of_multigraphOfWeight`, `deletionDist_wordOfRuns_le_of_graph`:
  run-specification transport API connecting `wordOfRuns` directly to graphs on `Fin us.length`.

## Source correspondence

- `Shuffle_Squares_final.tex`:
  - Section 2.1 (lines 345–369, including Proposition 1 `\label{Proposition Characterization}`):
    `twinsMatching`, `twinsRunGraph`, `IsTwinsRunGraph`, `graphLeftSupport`,
    `graphRightSupport`, `isCanonicalTwins_graphSupports`, `graphLeftSupport_twinsRunGraph`,
    `graphRightSupport_twinsRunGraph`, `IsShuffleSquareGraph`,
    `IsShuffleSquareGraph.canonicalPerfectTwins`,
    `isShuffleSquare_iff_exists_isShuffleSquareGraph`, `isShuffleSquare_iff_exists_graph`.
-/

public section

open Set
open scoped Graph Sym2

namespace Papers.arxiv_2503_22043

open Combinatorics

/-! ### Matching multigraph $M_{X,Y}$ and contracted run multigraph $G_{X,Y}$ -/

/-- Ordered matching multigraph $M_{X,Y}$ on $\mathrm{Fin}\,|w|$ whose $k$-th edge joins the $k$-th
element of $I$ to the $k$-th element of $J$ whenever $|J| = |I|$. -/
def twinsMatching {α : Type*} (w : List α) (I J : Finset (Fin w.length)) :
    Graph (Fin w.length) (Fin I.card) where
  vertexSet := Set.univ
  edgeSet := {k | J.card = I.card}
  IsLink k x y := ∃ hJI : J.card = I.card,
    s(I.orderEmbOfFin rfl k, J.orderEmbOfFin hJI k) = s(x, y)
  isLink_symm := by
    rintro k _
    exact ⟨fun x y ⟨hJI, hsym⟩ ↦ ⟨hJI, hsym.trans Sym2.eq_swap⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro k x y v z ⟨_, hs₁⟩ ⟨_, hs₂⟩
    have hxyvz : s(x, y) = s(v, z) := hs₁.symm.trans hs₂
    rw [Sym2.eq_iff] at hxyvz
    rcases hxyvz with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  edge_mem_iff_exists_isLink k := by
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun hJI ↦ ⟨I.orderEmbOfFin rfl k, J.orderEmbOfFin hJI k, hJI, rfl⟩,
      fun ⟨_, _, hJI, _⟩ ↦ hJI⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- Link characterization for `twinsMatching`. -/
theorem twinsMatching_def {α : Type*} (w : List α) (I J : Finset (Fin w.length))
    (k : Fin I.card) (x y : Fin w.length) :
    (twinsMatching w I J).IsLink k x y ↔ ∃ hJI : J.card = I.card,
      s(I.orderEmbOfFin rfl k, J.orderEmbOfFin hJI k) = s(x, y) := by rfl

/-- Simp characterization of links in `twinsMatching`. -/
@[simp, grind =]
theorem twinsMatching_isLink {α : Type*} {w : List α} {I J : Finset (Fin w.length)}
    {k : Fin I.card} {x y : Fin w.length} :
    (twinsMatching w I J).IsLink k x y ↔ ∃ hJI : J.card = I.card,
      s(I.orderEmbOfFin rfl k, J.orderEmbOfFin hJI k) = s(x, y) := by rfl

/-- The vertex set of `twinsMatching w I J` is `Set.univ`. -/
@[simp, grind =]
theorem vertexSet_twinsMatching {α : Type*} (w : List α) (I J : Finset (Fin w.length)) :
    V(twinsMatching w I J) = Set.univ := by rfl

/-- Membership in the edge set of `twinsMatching w I J`. -/
@[simp, grind =]
theorem mem_edgeSet_twinsMatching {α : Type*} {w : List α} {I J : Finset (Fin w.length)}
    {k : Fin I.card} :
    k ∈ E(twinsMatching w I J) ↔ J.card = I.card := by rfl

/-- The edge set of `twinsMatching w I J` is always finite. -/
theorem finite_edgeSet_twinsMatching {α : Type*} (w : List α) (I J : Finset (Fin w.length)) :
    E(twinsMatching w I J).Finite := Set.toFinite _

/-- When `J.card = I.card`, edge `k` links `I.orderEmbOfFin rfl k` and `J.orderEmbOfFin hJI k`. -/
theorem isLink_twinsMatching_orderEmbOfFin {α : Type*} (w : List α)
    {I J : Finset (Fin w.length)} (hJI : J.card = I.card) (k : Fin I.card) :
    (twinsMatching w I J).IsLink k (I.orderEmbOfFin rfl k) (J.orderEmbOfFin hJI k) :=
  ⟨hJI, rfl⟩

/-- Canonical left endpoint of edge `e` in `twinsMatching w I J` for monotone twins. -/
@[grind =]
theorem edgeMin_twinsMatching {α : Type*} {w : List α} {I J : Finset (Fin w.length)}
    (hm : IsMonotoneTwins w I J) (e : E(twinsMatching w I J)) :
    edgeMin (twinsMatching w I J) e = I.orderEmbOfFin rfl e.1 :=
  edgeMin_eq_of_isLink (hm.orderEmbOfFin_lt hm.card_eq.symm e.1).le
    (isLink_twinsMatching_orderEmbOfFin w hm.card_eq.symm e.1)

/-- Canonical right endpoint of edge `e` in `twinsMatching w I J` for monotone twins. -/
@[grind =]
theorem edgeMax_twinsMatching {α : Type*} {w : List α} {I J : Finset (Fin w.length)}
    (hm : IsMonotoneTwins w I J) (e : E(twinsMatching w I J)) :
    edgeMax (twinsMatching w I J) e = J.orderEmbOfFin hm.card_eq.symm e.1 :=
  edgeMax_eq_of_isLink (hm.orderEmbOfFin_lt hm.card_eq.symm e.1).le
    (isLink_twinsMatching_orderEmbOfFin w hm.card_eq.symm e.1)

/-- For monotone twins `(I, J)`, the matching graph `twinsMatching w I J` is nest-free. -/
theorem isNestFree_twinsMatching {α : Type*} {w : List α} {I J : Finset (Fin w.length)}
    (hm : IsMonotoneTwins w I J) : IsNestFree (twinsMatching w I J) := by
  rw [isNestFree_iff_forall_edge_comparable]
  intro e₁ e₂
  simp only [edgeMin_twinsMatching hm, edgeMax_twinsMatching hm]
  rcases le_total e₁.1 e₂.1 with hle | hle
  · exact Or.inl ⟨(I.orderEmbOfFin rfl).monotone hle,
      (J.orderEmbOfFin hm.card_eq.symm).monotone hle⟩
  · exact Or.inr ⟨(I.orderEmbOfFin rfl).monotone hle,
      (J.orderEmbOfFin hm.card_eq.symm).monotone hle⟩

private theorem ncard_orderEmb_eq_ite {n t : ℕ} (S : Finset (Fin n)) (hS : S.card = t)
    (x : Fin n) :
    {k : Fin t | S.orderEmbOfFin hS k = x}.ncard = if x ∈ S then 1 else 0 := by
  split_ifs with hxS
  · have hmem : x ∈ Set.range (S.orderEmbOfFin hS) := by rw [Finset.range_orderEmbOfFin]; exact hxS
    obtain ⟨k₀, rfl⟩ := hmem
    have hsing : {k : Fin t | S.orderEmbOfFin hS k = S.orderEmbOfFin hS k₀} = {k₀} := by
      ext k; simp [(S.orderEmbOfFin hS).injective.eq_iff]
    rw [hsing, Set.ncard_singleton]
  · have hemp : {k : Fin t | S.orderEmbOfFin hS k = x} = ∅ := by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro rfl; exact hxS (Finset.orderEmbOfFin_mem S hS k)
    rw [hemp, Set.ncard_empty]

/-- Right degree in `twinsMatching w I J` for monotone twins is `1` on `I` and `0` outside `I`. -/
theorem rightDegree_twinsMatching {α : Type*} {w : List α} {I J : Finset (Fin w.length)}
    (hm : IsMonotoneTwins w I J) (x : Fin w.length) :
    rightDegree (twinsMatching w I J) x = if x ∈ I then 1 else 0 := by
  rw [rightDegree_def, ← ncard_orderEmb_eq_ite I rfl x]
  congr 1; ext k; rw [mem_rightIncidenceSet_iff_edgeMin]
  exact ⟨fun ⟨hk, hmin⟩ ↦ by simpa [edgeMin_twinsMatching hm ⟨k, hk⟩] using hmin,
    fun hk ↦ ⟨hm.card_eq.symm, by simpa [edgeMin_twinsMatching hm ⟨k, hm.card_eq.symm⟩] using hk⟩⟩

/-- Left degree in `twinsMatching w I J` for monotone twins is `1` on `J` and `0` outside `J`. -/
theorem leftDegree_twinsMatching {α : Type*} {w : List α} {I J : Finset (Fin w.length)}
    (hm : IsMonotoneTwins w I J) (x : Fin w.length) :
    leftDegree (twinsMatching w I J) x = if x ∈ J then 1 else 0 := by
  have hJI : J.card = I.card := hm.card_eq.symm
  rw [leftDegree_def, ← ncard_orderEmb_eq_ite J hJI x]
  congr 1; ext k; rw [mem_leftIncidenceSet_iff_edgeMax]
  exact ⟨fun ⟨hk, hmax⟩ ↦ by simpa [edgeMax_twinsMatching hm ⟨k, hk⟩] using hmax,
    fun hk ↦ ⟨hJI, by simpa [edgeMax_twinsMatching hm ⟨k, hJI⟩] using hk⟩⟩

/-- Vertex degree in `twinsMatching w I J` for monotone twins is `1` on `I ∪ J` and `0` on gaps. -/
theorem degree_twinsMatching {α : Type*} {w : List α} {I J : Finset (Fin w.length)}
    (hm : IsMonotoneTwins w I J) (x : Fin w.length) :
    (twinsMatching w I J).degree x = if x ∈ I ∪ J then 1 else 0 := by
  rw [← rightDegree_add_leftDegree_eq_degree_of_finite (finite_edgeSet_twinsMatching w I J),
    rightDegree_twinsMatching hm, leftDegree_twinsMatching hm]
  by_cases hxI : x ∈ I
  · have hxJ : x ∉ J := Finset.disjoint_left.mp hm.isTwins.disjoint hxI
    simp [hxI, hxJ]
  · by_cases hxJ : x ∈ J <;> simp [hxI, hxJ]

/-- Every matched position in `I ∪ J` has degree `1` in `twinsMatching w I J`. -/
theorem degree_twinsMatching_of_mem_union {α : Type*} {w : List α} {I J : Finset (Fin w.length)}
    (hm : IsMonotoneTwins w I J) {x : Fin w.length} (hx : x ∈ I ∪ J) :
    (twinsMatching w I J).degree x = 1 := by
  rw [degree_twinsMatching hm x]; simp [hx]

/-- Every gap position outside `I ∪ J` is isolated (degree `0`) in `twinsMatching w I J`. -/
theorem degree_twinsMatching_of_notMem_union {α : Type*} {w : List α}
    {I J : Finset (Fin w.length)} (hm : IsMonotoneTwins w I J) {x : Fin w.length}
    (hx : x ∉ I ∪ J) : (twinsMatching w I J).degree x = 0 := by
  rw [degree_twinsMatching hm x]; simp [hx]

/-- Contracted run multigraph $G_{X,Y}$ on $\mathrm{Fin}\,|\mathrm{runs}(w)|$ obtained from
`twinsMatching w I J` by contracting each run support via `runIndexOf w`. -/
def twinsRunGraph {α : Type*} [DecidableEq α] (w : List α)
    (I J : Finset (Fin w.length)) : Graph (Fin (runs w).length) (Fin I.card) :=
  (twinsMatching w I J).map (runIndexOf w)

/-- Unfolding characterization of `twinsRunGraph`. -/
theorem twinsRunGraph_def {α : Type*} [DecidableEq α] (w : List α)
    (I J : Finset (Fin w.length)) :
    twinsRunGraph w I J = (twinsMatching w I J).map (runIndexOf w) := by rfl

/-- Link characterization for `twinsRunGraph`. -/
@[simp, grind =]
theorem twinsRunGraph_isLink {α : Type*} [DecidableEq α] {w : List α}
    {I J : Finset (Fin w.length)} {k : Fin I.card} {u v : Fin (runs w).length} :
    (twinsRunGraph w I J).IsLink k u v ↔
      ∃ x y : Fin w.length, (twinsMatching w I J).IsLink k x y ∧
        runIndexOf w x = u ∧ runIndexOf w y = v := by
  rw [twinsRunGraph_def, Graph.map_isLink]; rfl

/-- The vertex set of `twinsRunGraph w I J` is `Set.univ` for every word `w`. -/
@[simp, grind =]
theorem vertexSet_twinsRunGraph {α : Type*} [DecidableEq α] (w : List α)
    (I J : Finset (Fin w.length)) :
    V(twinsRunGraph w I J) = Set.univ := by
  rw [twinsRunGraph_def]
  simpa using (surjective_runIndexOf w).range_eq

/-- Membership in the edge set of `twinsRunGraph w I J`. -/
@[simp, grind =]
theorem mem_edgeSet_twinsRunGraph {α : Type*} [DecidableEq α] {w : List α}
    {I J : Finset (Fin w.length)} {k : Fin I.card} :
    k ∈ E(twinsRunGraph w I J) ↔ J.card = I.card := by
  rw [twinsRunGraph_def]; simp

/-- The edge set of `twinsRunGraph w I J` is finite. -/
theorem finite_edgeSet_twinsRunGraph {α : Type*} [DecidableEq α] (w : List α)
    (I J : Finset (Fin w.length)) : E(twinsRunGraph w I J).Finite := Set.toFinite _

/-- Canonical left endpoint of edge `e` in `twinsRunGraph w I J` for monotone twins. -/
@[grind =]
theorem edgeMin_twinsRunGraph {α : Type*} [DecidableEq α] {w : List α}
    {I J : Finset (Fin w.length)} (hm : IsMonotoneTwins w I J)
    (e : E(twinsRunGraph w I J)) :
    edgeMin (twinsRunGraph w I J) e = runIndexOf w (I.orderEmbOfFin rfl e.1) := by
  have heM : e.1 ∈ E(twinsMatching w I J) := by
    simpa [twinsRunGraph_def] using e.2
  have hm_map := edgeMin_map_of_monotone (G := twinsMatching w I J) (monotone_runIndexOf w)
    ⟨e.1, heM⟩
  change edgeMin (twinsRunGraph w I J) e = runIndexOf w (edgeMin (twinsMatching w I J) ⟨e.1, heM⟩)
    at hm_map
  rw [hm_map, edgeMin_twinsMatching hm ⟨e.1, heM⟩]

/-- Canonical right endpoint of edge `e` in `twinsRunGraph w I J` for monotone twins. -/
@[grind =]
theorem edgeMax_twinsRunGraph {α : Type*} [DecidableEq α] {w : List α}
    {I J : Finset (Fin w.length)} (hm : IsMonotoneTwins w I J)
    (e : E(twinsRunGraph w I J)) :
    edgeMax (twinsRunGraph w I J) e = runIndexOf w (J.orderEmbOfFin hm.card_eq.symm e.1) := by
  have heM : e.1 ∈ E(twinsMatching w I J) := by
    simpa [twinsRunGraph_def] using e.2
  have hm_map := edgeMax_map_of_monotone (G := twinsMatching w I J) (monotone_runIndexOf w)
    ⟨e.1, heM⟩
  change edgeMax (twinsRunGraph w I J) e = runIndexOf w (edgeMax (twinsMatching w I J) ⟨e.1, heM⟩)
    at hm_map
  rw [hm_map, edgeMax_twinsMatching hm ⟨e.1, heM⟩]

/-- For monotone twins `(I, J)`, `twinsRunGraph w I J` is nest-free. -/
theorem isNestFree_twinsRunGraph {α : Type*} [DecidableEq α] {w : List α}
    {I J : Finset (Fin w.length)} (hm : IsMonotoneTwins w I J) :
    IsNestFree (twinsRunGraph w I J) := by
  rw [twinsRunGraph_def]
  exact (isNestFree_twinsMatching hm).map_of_monotone (monotone_runIndexOf w)

private theorem getElem_orderEmb_eq_of_isTwins {α : Type*} {w : List α}
    {I J : Finset (Fin w.length)} (h : IsTwins w I J) (hJI : J.card = I.card)
    (k : Fin I.card) :
    w[(I.orderEmbOfFin rfl k).1] = w[(J.orderEmbOfFin hJI k).1] := by
  have hkI : k.1 < (subword w I).length := by simp
  have hkJ : k.1 < (subword w J).length := by simp [hJI]
  have hsub : (subword w I)[k.1]'hkI = (subword w J)[k.1]'hkJ := by simp [h.subword_eq]
  rw [getElem_subword, getElem_subword] at hsub
  have heqJ := (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (s := J) (h := rfl) (h' := hJI)
    (i := ⟨k.1, by simpa using hkJ⟩) (j := k)).mpr rfl
  simpa [heqJ] using hsub

/-- Every edge of `twinsRunGraph w I J` for twins `(I, J)` connects runs of the same letter. -/
theorem runLetter_eq_of_isLink_twinsRunGraph {α : Type*} [DecidableEq α] {w : List α}
    {I J : Finset (Fin w.length)} (h : IsTwins w I J) {k : Fin I.card}
    {u v : Fin (runs w).length} (hlink : (twinsRunGraph w I J).IsLink k u v) :
    runLetter w u = runLetter w v := by
  obtain ⟨x, y, ⟨hJI, hsym⟩, rfl, rfl⟩ := twinsRunGraph_isLink.mp hlink
  rw [← getElem_eq_runLetter_runIndexOf w x, ← getElem_eq_runLetter_runIndexOf w y]
  have hw := getElem_orderEmb_eq_of_isTwins h hJI k
  rw [Sym2.eq_iff] at hsym
  rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hw
  · exact hw.symm

private theorem ncard_orderEmb_mem_eq_card_inter {n t : ℕ} (S U : Finset (Fin n))
    (hS : S.card = t) :
    {k : Fin t | S.orderEmbOfFin hS k ∈ U}.ncard = (S ∩ U).card := by
  have hfin : {k : Fin t | S.orderEmbOfFin hS k ∈ U} =
      ((Finset.univ.filter fun k : Fin t ↦ S.orderEmbOfFin hS k ∈ U) : Set (Fin t)) := by
    ext k; simp
  rw [hfin, Set.ncard_coe_finset]
  refine Finset.card_bij (fun k _ ↦ S.orderEmbOfFin hS k)
    (fun k hk ↦ Finset.mem_inter.mpr ⟨Finset.orderEmbOfFin_mem S hS k, (Finset.mem_filter.mp hk).2⟩)
    (fun _ _ _ _ heq ↦ (S.orderEmbOfFin hS).injective heq)
    (fun x hx ↦ ?_)
  obtain ⟨hxS, hxU⟩ := Finset.mem_inter.mp hx
  have hm : x ∈ Set.range (S.orderEmbOfFin hS) := by rw [Finset.range_orderEmbOfFin]; exact hxS
  obtain ⟨k, rfl⟩ := hm
  exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hxU⟩, rfl⟩

/-- Right degree of run vertex `u` in `twinsRunGraph w I J` for monotone twins `(I, J)`. -/
theorem rightDegree_twinsRunGraph {α : Type*} [DecidableEq α] {w : List α}
    {I J : Finset (Fin w.length)} (hm : IsMonotoneTwins w I J) (u : Fin (runs w).length) :
    rightDegree (twinsRunGraph w I J) u = (I ∩ runSupport w u).card := by
  rw [rightDegree_def, ← ncard_orderEmb_mem_eq_card_inter I (runSupport w u) rfl]
  congr 1; ext k; rw [mem_rightIncidenceSet_iff_edgeMin]
  refine ⟨fun ⟨hk, hmin⟩ ↦ ?_, fun hk ↦ ⟨by simpa using hm.card_eq.symm, ?_⟩⟩
  · rw [edgeMin_twinsRunGraph hm ⟨k, hk⟩] at hmin
    exact mem_runSupport_iff_runIndexOf_eq.mpr hmin
  · rw [edgeMin_twinsRunGraph hm ⟨k, by simpa using hm.card_eq.symm⟩]
    exact mem_runSupport_iff_runIndexOf_eq.mp hk

/-- Left degree of run vertex `u` in `twinsRunGraph w I J` for monotone twins `(I, J)`. -/
theorem leftDegree_twinsRunGraph {α : Type*} [DecidableEq α] {w : List α}
    {I J : Finset (Fin w.length)} (hm : IsMonotoneTwins w I J) (u : Fin (runs w).length) :
    leftDegree (twinsRunGraph w I J) u = (J ∩ runSupport w u).card := by
  have hJI : J.card = I.card := hm.card_eq.symm
  rw [leftDegree_def, ← ncard_orderEmb_mem_eq_card_inter J (runSupport w u) hJI]
  congr 1; ext k; rw [mem_leftIncidenceSet_iff_edgeMax]
  refine ⟨fun ⟨hk, hmax⟩ ↦ ?_, fun hk ↦ ⟨by simpa using hJI, ?_⟩⟩
  · rw [edgeMax_twinsRunGraph hm ⟨k, hk⟩] at hmax
    exact mem_runSupport_iff_runIndexOf_eq.mpr hmax
  · rw [edgeMax_twinsRunGraph hm ⟨k, by simpa using hJI⟩]
    exact mem_runSupport_iff_runIndexOf_eq.mp hk

/-- Total degree of run vertex `u` in `twinsRunGraph w I J` for monotone twins `(I, J)` equals the
number of twin positions lying in `runSupport w u`. -/
theorem degree_twinsRunGraph {α : Type*} [DecidableEq α] {w : List α}
    {I J : Finset (Fin w.length)} (hm : IsMonotoneTwins w I J) (u : Fin (runs w).length) :
    (twinsRunGraph w I J).degree u = ((I ∪ J) ∩ runSupport w u).card := by
  rw [← rightDegree_add_leftDegree_eq_degree_of_finite (finite_edgeSet_twinsRunGraph w I J),
    rightDegree_twinsRunGraph hm, leftDegree_twinsRunGraph hm, Finset.union_inter_distrib_right,
    Finset.card_union_of_disjoint
      (hm.isTwins.disjoint.mono Finset.inter_subset_left Finset.inter_subset_left)]

/-- For monotone perfect twins `(I, J)`, every run vertex `u` has degree `runLen w u` in
`twinsRunGraph w I J`. -/
theorem degree_twinsRunGraph_of_isPerfectTwins {α : Type*} [DecidableEq α] {w : List α}
    {I J : Finset (Fin w.length)} (hm : IsMonotoneTwins w I J) (hperf : IsPerfectTwins w I J)
    (u : Fin (runs w).length) :
    (twinsRunGraph w I J).degree u = runLen w u := by
  rw [degree_twinsRunGraph hm u, (isPerfectTwins_iff_union_eq_univ.mp hperf).2,
    Finset.univ_inter, card_runSupport]

/-! ### Twins run graphs and unique reconstruction of canonical twins -/

/-- An ordered multigraph $G$ on the runs of $w$ is a twins run graph if $G$ has finitely many
edges, every edge joins runs of the same letter, every run vertex has degree at most its capacity
`runLen w u`, and $G$ is nest-free. -/
def IsTwinsRunGraph {α β : Type*} [DecidableEq α] (w : List α)
    (G : Graph (Fin (runs w).length) β) : Prop :=
  E(G).Finite ∧
    (∀ ⦃e u v⦄, G.IsLink e u v → runLetter w u = runLetter w v) ∧
    (∀ u : Fin (runs w).length, G.degree u ≤ runLen w u) ∧
    IsNestFree G

/-- Unfolding characterization of `IsTwinsRunGraph`. -/
theorem isTwinsRunGraph_def {α β : Type*} [DecidableEq α] (w : List α)
    (G : Graph (Fin (runs w).length) β) :
    IsTwinsRunGraph w G ↔ E(G).Finite ∧
      (∀ ⦃e u v⦄, G.IsLink e u v → runLetter w u = runLetter w v) ∧
      (∀ u : Fin (runs w).length, G.degree u ≤ runLen w u) ∧
      IsNestFree G := by rfl

/-- Equivalence characterization of `IsTwinsRunGraph`. -/
@[grind =]
theorem isTwinsRunGraph_iff {α β : Type*} [DecidableEq α] (w : List α)
    (G : Graph (Fin (runs w).length) β) :
    IsTwinsRunGraph w G ↔ E(G).Finite ∧
      (∀ ⦃e u v⦄, G.IsLink e u v → runLetter w u = runLetter w v) ∧
      (∀ u : Fin (runs w).length, G.degree u ≤ runLen w u) ∧
      IsNestFree G := by rfl

/-- For monotone twins `(I, J)`, `twinsRunGraph w I J` is a twins run graph. -/
theorem isTwinsRunGraph_twinsRunGraph {α : Type*} [DecidableEq α] {w : List α}
    {I J : Finset (Fin w.length)} (hm : IsMonotoneTwins w I J) :
    IsTwinsRunGraph w (twinsRunGraph w I J) :=
  ⟨finite_edgeSet_twinsRunGraph w I J,
    fun _ _ _ hl ↦ runLetter_eq_of_isLink_twinsRunGraph hm.isTwins hl,
    fun u ↦ by
      rw [degree_twinsRunGraph hm u, ← card_runSupport w u]
      exact Finset.card_le_card Finset.inter_subset_right,
    isNestFree_twinsRunGraph hm⟩

/-- Reconstructed left twin support from an ordered run multigraph $G$, taking the first
`rightDegree G u` positions of `runSupport w u` in each run `u`. -/
noncomputable def graphLeftSupport {α β : Type*} [DecidableEq α] (w : List α)
    (G : Graph (Fin (runs w).length) β) : Finset (Fin w.length) :=
  Finset.univ.biUnion fun u ↦
    (runSupport w u).filter fun i ↦ i.1 < runStart w u + rightDegree G u

/-- Unfolding characterization of `graphLeftSupport`. -/
theorem graphLeftSupport_def {α β : Type*} [DecidableEq α] (w : List α)
    (G : Graph (Fin (runs w).length) β) :
    graphLeftSupport w G = Finset.univ.biUnion fun u ↦
      (runSupport w u).filter fun i ↦ i.1 < runStart w u + rightDegree G u := by rfl

/-- Membership characterization for `graphLeftSupport`. -/
@[simp, grind =]
theorem mem_graphLeftSupport {α β : Type*} [DecidableEq α] {w : List α}
    {G : Graph (Fin (runs w).length) β} {i : Fin w.length} :
    i ∈ graphLeftSupport w G ↔
      ∃ u : Fin (runs w).length, i ∈ runSupport w u ∧ i.1 < runStart w u + rightDegree G u := by
  simp [graphLeftSupport]

/-- Reconstructed right twin support from an ordered run multigraph $G$, taking the next
`leftDegree G u` positions of `runSupport w u` after the first `rightDegree G u` positions in each
run `u`. -/
noncomputable def graphRightSupport {α β : Type*} [DecidableEq α] (w : List α)
    (G : Graph (Fin (runs w).length) β) : Finset (Fin w.length) :=
  Finset.univ.biUnion fun u ↦
    (runSupport w u).filter fun i ↦
      runStart w u + rightDegree G u ≤ i.1 ∧
        i.1 < runStart w u + rightDegree G u + leftDegree G u

/-- Unfolding characterization of `graphRightSupport`. -/
theorem graphRightSupport_def {α β : Type*} [DecidableEq α] (w : List α)
    (G : Graph (Fin (runs w).length) β) :
    graphRightSupport w G = Finset.univ.biUnion fun u ↦
      (runSupport w u).filter fun i ↦
        runStart w u + rightDegree G u ≤ i.1 ∧
          i.1 < runStart w u + rightDegree G u + leftDegree G u := by rfl

/-- Membership characterization for `graphRightSupport`. -/
@[simp, grind =]
theorem mem_graphRightSupport {α β : Type*} [DecidableEq α] {w : List α}
    {G : Graph (Fin (runs w).length) β} {i : Fin w.length} :
    i ∈ graphRightSupport w G ↔
      ∃ u : Fin (runs w).length, i ∈ runSupport w u ∧
        runStart w u + rightDegree G u ≤ i.1 ∧
        i.1 < runStart w u + rightDegree G u + leftDegree G u := by
  simp [graphRightSupport]

/-- Intersection of `graphLeftSupport w G` with `runSupport w u`. -/
@[simp, grind =]
theorem graphLeftSupport_inter_runSupport {α β : Type*} [DecidableEq α] (w : List α)
    (G : Graph (Fin (runs w).length) β) (u : Fin (runs w).length) :
    graphLeftSupport w G ∩ runSupport w u =
      (runSupport w u).filter fun i ↦ i.1 < runStart w u + rightDegree G u := by
  ext i; simp only [Finset.mem_inter, mem_graphLeftSupport, Finset.mem_filter]
  refine ⟨fun ⟨⟨u', hi', hlt⟩, hi⟩ ↦ ?_, fun ⟨hi, hlt⟩ ↦ ⟨⟨u, hi, hlt⟩, hi⟩⟩
  have hu : u' = u := (mem_runSupport_iff_runIndexOf_eq.mp hi').symm.trans
    (mem_runSupport_iff_runIndexOf_eq.mp hi)
  exact ⟨hi, hu ▸ hlt⟩

/-- Intersection of `graphRightSupport w G` with `runSupport w u`. -/
@[simp, grind =]
theorem graphRightSupport_inter_runSupport {α β : Type*} [DecidableEq α] (w : List α)
    (G : Graph (Fin (runs w).length) β) (u : Fin (runs w).length) :
    graphRightSupport w G ∩ runSupport w u =
      (runSupport w u).filter fun i ↦
        runStart w u + rightDegree G u ≤ i.1 ∧
          i.1 < runStart w u + rightDegree G u + leftDegree G u := by
  ext i; simp only [Finset.mem_inter, mem_graphRightSupport, Finset.mem_filter]
  refine ⟨fun ⟨⟨u', hi', hge, hlt⟩, hi⟩ ↦ ?_, fun ⟨hi, hge, hlt⟩ ↦ ⟨⟨u, hi, hge, hlt⟩, hi⟩⟩
  have hu : u' = u := (mem_runSupport_iff_runIndexOf_eq.mp hi').symm.trans
    (mem_runSupport_iff_runIndexOf_eq.mp hi)
  exact ⟨hi, hu ▸ hge, hu ▸ hlt⟩

/-- Reconstructed supports `graphLeftSupport w G` and `graphRightSupport w G` are disjoint. -/
theorem disjoint_graphLeftSupport_graphRightSupport {α β : Type*} [DecidableEq α] (w : List α)
    (G : Graph (Fin (runs w).length) β) :
    Disjoint (graphLeftSupport w G) (graphRightSupport w G) := by
  rw [Finset.disjoint_left]
  intro i hiL hiR
  obtain ⟨u₁, hu₁, hlt⟩ := mem_graphLeftSupport.mp hiL
  obtain ⟨u₂, hu₂, hge, _⟩ := mem_graphRightSupport.mp hiR
  have hu : u₁ = u₂ := (mem_runSupport_iff_runIndexOf_eq.mp hu₁).symm.trans
    (mem_runSupport_iff_runIndexOf_eq.mp hu₂)
  subst hu; omega

/-- Uniqueness of canonical twins reconstruction: for any canonical twins `(I, J)` in `w`,
`graphLeftSupport w (twinsRunGraph w I J) = I`. -/
@[grind =]
theorem graphLeftSupport_twinsRunGraph {α : Type*} [DecidableEq α] {w : List α}
    {I J : Finset (Fin w.length)} (h : IsCanonicalTwins w I J) :
    graphLeftSupport w (twinsRunGraph w I J) = I := by
  have hint := (isCanonicalTwins_iff_runSupport_intervals.mp h).2
  ext i
  let u := runIndexOf w i
  have hiU : i ∈ runSupport w u := mem_runSupport_runIndexOf w i
  have hIu : graphLeftSupport w (twinsRunGraph w I J) ∩ runSupport w u =
      I ∩ runSupport w u := by
    conv_rhs => rw [(hint u).1]
    rw [graphLeftSupport_inter_runSupport, rightDegree_twinsRunGraph h.isMonotoneTwins u]
    ext j
    simp only [Finset.mem_filter, mem_runSupport_iff, Finset.mem_univ, true_and]
    have hcard : (I ∩ runSupport w u).card ≤ runLen w u := by
      rw [← card_runSupport w u]; exact Finset.card_le_card Finset.inter_subset_right
    omega
  have hmem := Finset.ext_iff.mp hIu i
  rw [Finset.mem_inter, Finset.mem_inter] at hmem
  exact ⟨fun hL ↦ (hmem.mp ⟨hL, hiU⟩).1, fun hI ↦ (hmem.mpr ⟨hI, hiU⟩).1⟩

/-- Uniqueness of canonical twins reconstruction: for any canonical twins `(I, J)` in `w`,
`graphRightSupport w (twinsRunGraph w I J) = J`. -/
@[grind =]
theorem graphRightSupport_twinsRunGraph {α : Type*} [DecidableEq α] {w : List α}
    {I J : Finset (Fin w.length)} (h : IsCanonicalTwins w I J) :
    graphRightSupport w (twinsRunGraph w I J) = J := by
  have hint := (isCanonicalTwins_iff_runSupport_intervals.mp h).2
  ext i
  let u := runIndexOf w i
  have hiU : i ∈ runSupport w u := mem_runSupport_runIndexOf w i
  have hJu : graphRightSupport w (twinsRunGraph w I J) ∩ runSupport w u =
      J ∩ runSupport w u := by
    conv_rhs => rw [(hint u).2]
    rw [graphRightSupport_inter_runSupport, rightDegree_twinsRunGraph h.isMonotoneTwins u,
      leftDegree_twinsRunGraph h.isMonotoneTwins u]
    ext j
    simp only [Finset.mem_filter, mem_runSupport_iff, Finset.mem_univ, true_and]
    have hcard : (I ∩ runSupport w u).card + (J ∩ runSupport w u).card ≤ runLen w u := by
      rw [← Finset.card_union_of_disjoint
        (h.isTwins.disjoint.mono Finset.inter_subset_left Finset.inter_subset_left),
        ← Finset.union_inter_distrib_right, ← card_runSupport w u]
      exact Finset.card_le_card Finset.inter_subset_right
    omega
  have hmem := Finset.ext_iff.mp hJu i
  rw [Finset.mem_inter, Finset.mem_inter] at hmem
  exact ⟨fun hR ↦ (hmem.mp ⟨hR, hiU⟩).1, fun hJ ↦ (hmem.mpr ⟨hJ, hiU⟩).1⟩

private theorem card_filter_nat_interval {n s r : ℕ} (hbound : s + r ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ s ≤ i.1 ∧ i.1 < s + r)).card = r := by
  symm; rw [← Fintype.card_fin r, ← Finset.card_univ]
  refine Finset.card_bij (fun k _ ↦ (⟨s + k.1, by omega⟩ : Fin n)) (fun _ _ ↦ by simp)
    (fun _ _ _ _ heq ↦ Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
    fun i hi ↦ ⟨⟨i.1 - s, by simp at hi; omega⟩, Finset.mem_univ _,
      Fin.ext (by simp at hi; dsimp; omega)⟩

private theorem sum_card_inter_runSupport {α : Type*} [DecidableEq α] (w : List α)
    (S : Finset (Fin w.length)) :
    ∑ u : Fin (runs w).length, (S ∩ runSupport w u).card = S.card := by
  rw [← Finset.card_biUnion
    (fun u₁ _ u₂ _ hne ↦ (disjoint_runSupport w hne).mono
      Finset.inter_subset_right Finset.inter_subset_right)]
  congr 1; ext i
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
  exact ⟨fun ⟨_, hiS, _⟩ ↦ hiS, fun hiS ↦ ⟨runIndexOf w i, hiS, mem_runSupport_runIndexOf w i⟩⟩

private theorem eq_of_monotone_of_card_fiber_eq {t m : ℕ} {φ ψ : Fin t → Fin m}
    (hφ : Monotone φ) (hψ : Monotone ψ)
    (hcard : ∀ u : Fin m,
      (Finset.univ.filter fun k ↦ φ k = u).card =
        (Finset.univ.filter fun k ↦ ψ k = u).card) :
    φ = ψ := by
  have hcum : ∀ u : Fin m,
      (Finset.univ.filter fun k ↦ φ k ≤ u).card =
        (Finset.univ.filter fun k ↦ ψ k ≤ u).card := by
    intro u
    have hsplit : ∀ f : Fin t → Fin m,
        (Finset.univ.filter fun k ↦ f k ≤ u).card =
          ∑ v ∈ Finset.univ.filter (· ≤ u), (Finset.univ.filter fun k ↦ f k = v).card := by
      intro f
      rw [← Finset.card_biUnion]
      · congr 1; ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        exact ⟨fun h ↦ ⟨f k, h, rfl⟩, fun ⟨_, hv, hfk⟩ ↦ hfk ▸ hv⟩
      · intro v₁ _ v₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro k hk₁ hk₂
        simp only [Finset.mem_filter] at hk₁ hk₂
        exact hne (hk₁.2.symm.trans hk₂.2)
    rw [hsplit φ, hsplit ψ]
    exact Finset.sum_congr rfl fun v _ ↦ hcard v
  have hle_of : ∀ {f g : Fin t → Fin m}, Monotone f → Monotone g →
      (∀ u : Fin m, (Finset.univ.filter fun k ↦ f k ≤ u).card =
        (Finset.univ.filter fun k ↦ g k ≤ u).card) →
      ∀ k : Fin t, g k ≤ f k := by
    intro f g hf hg hc k
    by_contra hnot
    have hlt : f k < g k := lt_of_not_ge hnot
    let u := f k
    have hsub₁ : Finset.univ.filter (fun j ↦ g j ≤ u) ⊆ Finset.univ.filter (· < k) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hge
      exact not_lt_of_ge hj (hlt.trans_le (hg (le_of_not_gt hge)))
    have hsub₂ : insert k (Finset.univ.filter (· < k)) ⊆
        Finset.univ.filter (fun i ↦ f i ≤ u) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.elim (fun h ↦ h ▸ le_rfl) (fun hik ↦ hf hik.le)
    have hc₁ := Finset.card_le_card hsub₁
    have hc₂ := Finset.card_le_card hsub₂
    rw [Finset.card_insert_of_notMem (by simp)] at hc₂
    have heq := hc u; omega
  funext k
  exact le_antisymm (hle_of hψ hφ (fun u ↦ (hcum u).symm) k) (hle_of hφ hψ hcum k)

private theorem card_equiv_filter_eq_ncard_edgeSet {m t : ℕ} {β : Type*} {G : Graph (Fin m) β}
    (edgeEquiv : Fin t ≃ E(G)) (endOf : E(G) → Fin m) (u : Fin m) :
    (Finset.univ.filter fun k : Fin t ↦ endOf (edgeEquiv k) = u).card =
      {e : β | ∃ he : e ∈ E(G), endOf ⟨e, he⟩ = u}.ncard := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun k _ ↦ (edgeEquiv k).1) (fun k hk ↦ ?_)
    (fun _ _ _ _ h ↦ edgeEquiv.injective (Subtype.ext h)) (fun e ⟨he, hend⟩ ↦ ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact ⟨(edgeEquiv k).2, hk⟩
  · let k := edgeEquiv.symm ⟨e, he⟩
    have hk : edgeEquiv k = ⟨e, he⟩ := edgeEquiv.apply_symm_apply ⟨e, he⟩
    exact ⟨k, by simp [hk, hend], congrArg Subtype.val hk⟩

/-- **Canonical Twins Reconstruction Theorem**: for any finite ordered nest-free multigraph $G$ on
the runs of $w$ whose edges join same-letter runs and whose vertex degrees do not exceed run
lengths, `(graphLeftSupport w G, graphRightSupport w G)` forms canonical twins of double length
$\sum_u \deg_G(u)$ with run-wise support sizes `rightDegree G u` and `leftDegree G u`, yielding the
graphic upper bound on `shuffleDeletionDist w`. -/
theorem isCanonicalTwins_graphSupports {α β : Type*} [DecidableEq α] (w : List α)
    (G : Graph (Fin (runs w).length) β)
    (hFin : E(G).Finite)
    (hLetter : ∀ ⦃e u v⦄, G.IsLink e u v → runLetter w u = runLetter w v)
    (hCap : ∀ u : Fin (runs w).length, G.degree u ≤ runLen w u)
    (hNest : IsNestFree G) :
    IsCanonicalTwins w (graphLeftSupport w G) (graphRightSupport w G) ∧
      2 * (graphLeftSupport w G).card = ∑ u : Fin (runs w).length, G.degree u ∧
      shuffleDeletionDist w ≤ w.length - ∑ u : Fin (runs w).length, G.degree u ∧
      (∀ u : Fin (runs w).length,
        (graphLeftSupport w G ∩ runSupport w u).card = rightDegree G u ∧
          (graphRightSupport w G ∩ runSupport w u).card = leftDegree G u) := by
  classical
  let IG := graphLeftSupport w G
  let JG := graphRightSupport w G
  have hsplit : ∀ u : Fin (runs w).length, rightDegree G u + leftDegree G u = G.degree u :=
    fun _ ↦ rightDegree_add_leftDegree_eq_degree_of_finite hFin
  have hI_int : ∀ u : Fin (runs w).length,
      IG ∩ runSupport w u = Finset.univ.filter fun i : Fin w.length ↦
        runStart w u ≤ i.1 ∧ i.1 < runStart w u + rightDegree G u := by
    intro u; rw [graphLeftSupport_inter_runSupport]; ext i
    simp only [Finset.mem_filter, mem_runSupport_iff, Finset.mem_univ, true_and]
    have := hCap u; have := hsplit u; omega
  have hJ_int : ∀ u : Fin (runs w).length,
      JG ∩ runSupport w u = Finset.univ.filter fun i : Fin w.length ↦
        runStart w u + rightDegree G u ≤ i.1 ∧
          i.1 < runStart w u + rightDegree G u + leftDegree G u := by
    intro u; rw [graphRightSupport_inter_runSupport]; ext i
    simp only [Finset.mem_filter, mem_runSupport_iff, Finset.mem_univ, true_and]
    have := hCap u; have := hsplit u; omega
  have hI_card_u : ∀ u : Fin (runs w).length, (IG ∩ runSupport w u).card = rightDegree G u := by
    intro u; rw [hI_int u]
    exact card_filter_nat_interval (by
      have := runStart_add_runLen_le_length w u; have := hCap u; have := hsplit u; omega)
  have hJ_card_u : ∀ u : Fin (runs w).length, (JG ∩ runSupport w u).card = leftDegree G u := by
    intro u; rw [hJ_int u]
    exact card_filter_nat_interval (s := runStart w u + rightDegree G u) (r := leftDegree G u) (by
      have := runStart_add_runLen_le_length w u; have := hCap u; have := hsplit u; omega)
  let t := E(G).ncard
  have hI_card : IG.card = t := by
    rw [← sum_card_inter_runSupport w IG]; simp_rw [hI_card_u]
    exact sum_rightDegree_eq_ncard_edgeSet hFin
  have hJ_card : JG.card = t := by
    rw [← sum_card_inter_runSupport w JG]; simp_rw [hJ_card_u]
    exact sum_leftDegree_eq_ncard_edgeSet hFin
  have hJI : JG.card = IG.card := hJ_card.trans hI_card.symm
  let _ : Fintype E(G) := hFin.fintype
  have ht_fintype : Fintype.card E(G) = t := E(G).fintypeCard_eq_ncard
  let idx : E(G) ≃ Fin t := Fintype.equivFinOfCardEq ht_fintype
  let m := (runs w).length
  let key : E(G) → Fin m ×ₗ Fin m ×ₗ Fin t := fun e ↦
    toLex (edgeMin G e, toLex (edgeMax G e, idx e))
  have hkey_inj : Function.Injective key := fun _ _ h ↦
    idx.injective (Prod.mk.inj (congrArg ofLex (Prod.mk.inj (congrArg ofLex h)).2)).2
  let S_keys : Finset (Fin m ×ₗ Fin m ×ₗ Fin t) := Finset.univ.map ⟨key, hkey_inj⟩
  have hS_card : S_keys.card = t := by rw [Finset.card_map, Finset.card_univ, ht_fintype]
  let iso : Fin t ≃o S_keys := S_keys.orderIsoOfFin hS_card
  have hex_edge : ∀ k : Fin t, ∃ e : E(G), key e = (iso k).1 := fun k ↦ by
    obtain ⟨e, _, he⟩ := Finset.mem_map.mp (iso k).2; exact ⟨e, he⟩
  let edgeAt : Fin t → E(G) := fun k ↦ Classical.choose (hex_edge k)
  have hedgeAt_key : ∀ k : Fin t, key (edgeAt k) = (iso k).1 :=
    fun k ↦ Classical.choose_spec (hex_edge k)
  have hedgeAt_bij : Function.Bijective edgeAt := by
    refine ⟨fun k₁ k₂ h ↦ iso.injective (Subtype.ext ?_), fun e ↦ ?_⟩
    · rw [← hedgeAt_key k₁, ← hedgeAt_key k₂, h]
    · have hmem : key e ∈ S_keys := Finset.mem_map.mpr ⟨e, Finset.mem_univ e, rfl⟩
      exact ⟨iso.symm ⟨key e, hmem⟩, hkey_inj ((hedgeAt_key _).trans
        (congrArg Subtype.val (iso.apply_symm_apply ⟨key e, hmem⟩)))⟩
  let edgeEquiv : Fin t ≃ E(G) := Equiv.ofBijective edgeAt hedgeAt_bij
  have hmono_ends : ∀ ⦃k₁ k₂ : Fin t⦄, k₁ ≤ k₂ →
      edgeMin G (edgeEquiv k₁) ≤ edgeMin G (edgeEquiv k₂) ∧
        edgeMax G (edgeEquiv k₁) ≤ edgeMax G (edgeEquiv k₂) := by
    intro k₁ k₂ hle
    change edgeMin G (edgeAt k₁) ≤ edgeMin G (edgeAt k₂) ∧
      edgeMax G (edgeAt k₁) ≤ edgeMax G (edgeAt k₂)
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact ⟨le_rfl, le_rfl⟩
    have hkey_lt : key (edgeAt k₁) < key (edgeAt k₂) := by
      rw [hedgeAt_key k₁, hedgeAt_key k₂]; exact iso.strictMono hlt
    have hcomp := (isNestFree_iff_forall_edge_comparable.mp hNest) (edgeAt k₁) (edgeAt k₂)
    rw [Prod.Lex.lt_iff] at hkey_lt
    rcases hkey_lt with hmin_lt | ⟨hmin_eq, hrest⟩
    · exact hcomp.resolve_right fun ⟨h₂, _⟩ ↦ not_le_of_gt hmin_lt h₂
    · rw [Prod.Lex.lt_iff] at hrest
      exact ⟨hmin_eq.le, hrest.elim (·.le) (·.1.le)⟩
  let φI : Fin t → Fin m := fun k ↦ runIndexOf w (IG.orderEmbOfFin hI_card k)
  let φJ : Fin t → Fin m := fun k ↦ runIndexOf w (JG.orderEmbOfFin hJ_card k)
  have hφI_eq : φI = fun k ↦ edgeMin G (edgeEquiv k) := by
    refine eq_of_monotone_of_card_fiber_eq
      ((monotone_runIndexOf w).comp (IG.orderEmbOfFin hI_card).monotone)
      (fun _ _ h ↦ (hmono_ends h).1) fun u ↦ ?_
    rw [card_equiv_filter_eq_ncard_edgeSet edgeEquiv (edgeMin G) u]
    have hset : {e : β | ∃ he : e ∈ E(G), edgeMin G ⟨e, he⟩ = u} = rightIncidenceSet G u :=
      Set.ext fun _ ↦ mem_rightIncidenceSet_iff_edgeMin.symm
    rw [hset, ← rightDegree_def, ← hI_card_u u,
      ← ncard_orderEmb_mem_eq_card_inter IG (runSupport w u) hI_card, ← Set.ncard_coe_finset]
    congr 1; ext k
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      φI, mem_runSupport_iff_runIndexOf_eq]
  have hφJ_eq : φJ = fun k ↦ edgeMax G (edgeEquiv k) := by
    refine eq_of_monotone_of_card_fiber_eq
      ((monotone_runIndexOf w).comp (JG.orderEmbOfFin hJ_card).monotone)
      (fun _ _ h ↦ (hmono_ends h).2) fun u ↦ ?_
    rw [card_equiv_filter_eq_ncard_edgeSet edgeEquiv (edgeMax G) u]
    have hset : {e : β | ∃ he : e ∈ E(G), edgeMax G ⟨e, he⟩ = u} = leftIncidenceSet G u :=
      Set.ext fun _ ↦ mem_leftIncidenceSet_iff_edgeMax.symm
    rw [hset, ← leftDegree_def, ← hJ_card_u u,
      ← ncard_orderEmb_mem_eq_card_inter JG (runSupport w u) hJ_card, ← Set.ncard_coe_finset]
    congr 1; ext k
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      φJ, mem_runSupport_iff_runIndexOf_eq]
  have htwins : IsTwins w IG JG := by
    rw [isTwins_iff]
    refine ⟨disjoint_graphLeftSupport_graphRightSupport w G, ?_⟩
    refine List.ext_getElem (by simp [hI_card, hJ_card]) fun k hk₁ hk₂ ↦ ?_
    rw [getElem_subword, getElem_subword, getElem_eq_runLetter_runIndexOf,
      getElem_eq_runLetter_runIndexOf]
    have hkt : k < t := by simpa [hI_card] using hk₁
    have heqI := (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (s := IG) (h := rfl) (h' := hI_card)
      (i := ⟨k, by simpa using hk₁⟩) (j := ⟨k, hkt⟩)).mpr rfl
    have heqJ := (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (s := JG) (h := rfl) (h' := hJ_card)
      (i := ⟨k, by simpa using hk₂⟩) (j := ⟨k, hkt⟩)).mpr rfl
    rw [heqI, heqJ]
    have h₁ : runIndexOf w (IG.orderEmbOfFin hI_card ⟨k, hkt⟩) = edgeMin G (edgeEquiv ⟨k, hkt⟩) :=
      congrFun hφI_eq ⟨k, hkt⟩
    have h₂ : runIndexOf w (JG.orderEmbOfFin hJ_card ⟨k, hkt⟩) = edgeMax G (edgeEquiv ⟨k, hkt⟩) :=
      congrFun hφJ_eq ⟨k, hkt⟩
    rw [h₁, h₂]
    exact hLetter (isLink_edgeMin_edgeMax G (edgeEquiv ⟨k, hkt⟩))
  have hmono : IsMonotoneTwins w IG JG := by
    rw [isMonotoneTwins_iff]
    refine ⟨hJI, htwins, fun k ↦ ?_⟩
    have hkt : k.1 < t := hI_card ▸ k.2
    have heqI := (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (s := IG) (h := rfl) (h' := hI_card)
      (i := k) (j := ⟨k.1, hkt⟩)).mpr rfl
    have heqJ := (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (s := JG) (h := hJI) (h' := hJ_card)
      (i := k) (j := ⟨k.1, hkt⟩)).mpr rfl
    rw [heqI, heqJ]
    let x := IG.orderEmbOfFin hI_card ⟨k.1, hkt⟩
    let y := JG.orderEmbOfFin hJ_card ⟨k.1, hkt⟩
    change x < y
    have hxU : x ∈ runSupport w (edgeMin G (edgeEquiv ⟨k.1, hkt⟩)) :=
      mem_runSupport_iff_runIndexOf_eq.mpr (congrFun hφI_eq ⟨k.1, hkt⟩)
    have hyU : y ∈ runSupport w (edgeMax G (edgeEquiv ⟨k.1, hkt⟩)) :=
      mem_runSupport_iff_runIndexOf_eq.mpr (congrFun hφJ_eq ⟨k.1, hkt⟩)
    rcases eq_or_lt_of_le (edgeMin_le_edgeMax G (edgeEquiv ⟨k.1, hkt⟩)) with huv_eq | huv_lt
    · rw [← huv_eq] at hyU
      let u := edgeMin G (edgeEquiv ⟨k.1, hkt⟩)
      have hxI : x ∈ IG ∩ runSupport w u :=
        Finset.mem_inter.mpr ⟨Finset.orderEmbOfFin_mem IG hI_card ⟨k.1, hkt⟩, hxU⟩
      have hyJ : y ∈ JG ∩ runSupport w u :=
        Finset.mem_inter.mpr ⟨Finset.orderEmbOfFin_mem JG hJ_card ⟨k.1, hkt⟩, hyU⟩
      rw [hI_int u] at hxI; rw [hJ_int u] at hyJ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxI hyJ
      change x.1 < y.1; omega
    · have := runStart_add_runLen_le_runStart_of_lt w huv_lt
      rw [mem_runSupport_iff] at hxU hyU
      change x.1 < y.1; omega
  have hcan : IsCanonicalTwins w IG JG := by
    rw [isCanonicalTwins_iff_runSupport_intervals]
    exact ⟨hmono, fun u ↦ ⟨by rw [hI_card_u u]; exact hI_int u,
      by rw [hI_card_u u, hJ_card_u u]; exact hJ_int u⟩⟩
  have htwo_card : 2 * IG.card = ∑ u : Fin (runs w).length, G.degree u := by
    have hR := sum_rightDegree_eq_ncard_edgeSet hFin
    have hL := sum_leftDegree_eq_ncard_edgeSet hFin
    have hsum : (∑ u, rightDegree G u) + (∑ u, leftDegree G u) = ∑ u, G.degree u := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ hsplit u
    have ht_eq : t = E(G).ncard := rfl
    omega
  exact ⟨hcan, htwo_card, htwo_card ▸ shuffleDeletionDist_le_of_isTwins hcan.isTwins,
    fun u ↦ ⟨hI_card_u u, hJ_card_u u⟩⟩

/-- Projection of `isCanonicalTwins_graphSupports` for `IsTwinsRunGraph`. -/
theorem IsTwinsRunGraph.isCanonicalTwins {α β : Type*} [DecidableEq α] {w : List α}
    {G : Graph (Fin (runs w).length) β} (hG : IsTwinsRunGraph w G) :
    IsCanonicalTwins w (graphLeftSupport w G) (graphRightSupport w G) :=
  (isCanonicalTwins_graphSupports w G hG.1 hG.2.1 hG.2.2.1 hG.2.2.2).1

/-- Double twin length formula for `IsTwinsRunGraph`. -/
theorem IsTwinsRunGraph.two_mul_card_graphLeftSupport {α β : Type*} [DecidableEq α] {w : List α}
    {G : Graph (Fin (runs w).length) β} (hG : IsTwinsRunGraph w G) :
    2 * (graphLeftSupport w G).card = ∑ u : Fin (runs w).length, G.degree u :=
  (isCanonicalTwins_graphSupports w G hG.1 hG.2.1 hG.2.2.1 hG.2.2.2).2.1

/-- Deletion-distance deficit bound for `IsTwinsRunGraph`. -/
theorem IsTwinsRunGraph.deletionDist_le {α β : Type*} [DecidableEq α] {w : List α}
    {G : Graph (Fin (runs w).length) β} (hG : IsTwinsRunGraph w G) :
    shuffleDeletionDist w ≤ w.length - ∑ u : Fin (runs w).length, G.degree u :=
  (isCanonicalTwins_graphSupports w G hG.1 hG.2.1 hG.2.2.1 hG.2.2.2).2.2.1

/-- Sum-of-deficits form of the deletion-distance upper bound for `IsTwinsRunGraph`. -/
theorem IsTwinsRunGraph.deletionDist_le_sum_deficit {α β : Type*} [DecidableEq α] {w : List α}
    {G : Graph (Fin (runs w).length) β} (hG : IsTwinsRunGraph w G) :
    shuffleDeletionDist w ≤ ∑ u : Fin (runs w).length, (runLen w u - G.degree u) := by
  have hsum : ∑ u : Fin (runs w).length, (runLen w u - G.degree u) +
      ∑ u : Fin (runs w).length, G.degree u = w.length := by
    rw [← Finset.sum_add_distrib,
      Finset.sum_congr rfl fun u _ ↦ Nat.sub_add_cancel (hG.2.2.1 u), sum_runLen]
  have hle := hG.deletionDist_le; omega

/-- Existence of a twins run graph achieving `2 * maxTwinLen w` and `shuffleDeletionDist w`. -/
theorem exists_isTwinsRunGraph_deletionDist_eq {α : Type*} [DecidableEq α] (w : List α) :
    ∃ (I J : Finset (Fin w.length)),
      IsCanonicalTwins w I J ∧
        IsTwinsRunGraph w (twinsRunGraph w I J) ∧
        (∑ u : Fin (runs w).length, (twinsRunGraph w I J).degree u) = 2 * maxTwinLen w ∧
        (∑ u : Fin (runs w).length, (runLen w u - (twinsRunGraph w I J).degree u)) =
          shuffleDeletionDist w := by
  obtain ⟨I, J, hcan, hcard⟩ := exists_isCanonicalTwins_maxTwinLen w
  have hval := isTwinsRunGraph_twinsRunGraph hcan.isMonotoneTwins
  have hsum : ∑ u : Fin (runs w).length, (twinsRunGraph w I J).degree u = 2 * maxTwinLen w := by
    have h2 := hval.two_mul_card_graphLeftSupport
    rw [graphLeftSupport_twinsRunGraph hcan] at h2
    omega
  have hdef : ∑ u : Fin (runs w).length, (runLen w u - (twinsRunGraph w I J).degree u) =
      shuffleDeletionDist w := by
    have hadd : ∑ u : Fin (runs w).length, (runLen w u - (twinsRunGraph w I J).degree u) +
        ∑ u : Fin (runs w).length, (twinsRunGraph w I J).degree u = w.length := by
      rw [← Finset.sum_add_distrib,
        Finset.sum_congr rfl fun u _ ↦ Nat.sub_add_cancel (hval.2.2.1 u), sum_runLen]
    rw [hsum] at hadd
    rw [shuffleDeletionDist_def]
    omega
  exact ⟨I, J, hcan, hval, hsum, hdef⟩

/-! ### Shuffle-square graphs and graphic characterization of shuffle squares -/

/-- An ordered multigraph $G$ on the runs of $w$ is a shuffle-square graph for $w$ if:
1. every edge connects runs of the same letter;
2. every run vertex $u$ has degree equal to its run length `runLen w u`; and
3. $G$ is nest-free. -/
def IsShuffleSquareGraph {α β : Type*} [DecidableEq α] (w : List α)
    (G : Graph (Fin (runs w).length) β) : Prop :=
  (∀ ⦃e u v⦄, G.IsLink e u v → runLetter w u = runLetter w v) ∧
    (∀ u : Fin (runs w).length, G.degree u = runLen w u) ∧
    IsNestFree G

/-- Unfolding characterization of `IsShuffleSquareGraph`. -/
theorem isShuffleSquareGraph_def {α β : Type*} [DecidableEq α] (w : List α)
    (G : Graph (Fin (runs w).length) β) :
    IsShuffleSquareGraph w G ↔
      (∀ ⦃e u v⦄, G.IsLink e u v → runLetter w u = runLetter w v) ∧
        (∀ u : Fin (runs w).length, G.degree u = runLen w u) ∧
        IsNestFree G := by rfl

/-- Characterization of `IsShuffleSquareGraph`. -/
@[grind =]
theorem isShuffleSquareGraph_iff {α β : Type*} [DecidableEq α] (w : List α)
    (G : Graph (Fin (runs w).length) β) :
    IsShuffleSquareGraph w G ↔
      (∀ ⦃e u v⦄, G.IsLink e u v → runLetter w u = runLetter w v) ∧
        (∀ u : Fin (runs w).length, G.degree u = runLen w u) ∧
        IsNestFree G := by rfl

/-- Every shuffle-square graph automatically has `V(G) = Set.univ` since `1 ≤ runLen w u` rules out
degree `0` at every run vertex. -/
theorem IsShuffleSquareGraph.vertexSet_eq_univ {α β : Type*} [DecidableEq α] {w : List α}
    {G : Graph (Fin (runs w).length) β} (hG : IsShuffleSquareGraph w G) :
    V(G) = Set.univ := by
  ext u; simp only [Set.mem_univ, iff_true]
  by_contra hu
  have h0 : G.degree u = 0 := G.degree_eq_zero_of_notMem hu
  have hpos := one_le_runLen w u; have hdeg := hG.2.1 u; omega

/-- Every shuffle-square graph automatically has a finite edge set `E(G).Finite`: an infinite
incidence set at any run `u` would force `G.eDegree u = ⊤` and hence `G.degree u = 0`,
contradicting `G.degree u = runLen w u ≥ 1`. -/
theorem IsShuffleSquareGraph.finite_edgeSet {α β : Type*} [DecidableEq α] {w : List α}
    {G : Graph (Fin (runs w).length) β} (hG : IsShuffleSquareGraph w G) :
    E(G).Finite := by
  have hinc_fin : ∀ u : Fin (runs w).length, (G.incidenceSet u).Finite := fun u ↦ by
    by_contra hinf
    have hzero : G.degree u = 0 := by rw [Graph.degree_def, G.eDegree_eq_top_of_infinite hinf]; rfl
    have hpos := one_le_runLen w u; have hdeg := hG.2.1 u; omega
  have hcov : E(G) = ⋃ u : Fin (runs w).length, G.incidenceSet u :=
    Set.Subset.antisymm
      (fun e he ↦ let ⟨u, _, huv⟩ := G.exists_isLink_of_mem_edgeSet he
        Set.mem_iUnion.mpr ⟨u, huv.inc_left⟩)
      (Set.iUnion_subset fun u ↦ G.incidenceSet_subset_edgeSet u)
  rw [hcov]
  exact Set.finite_iUnion hinc_fin

/-- Every shuffle-square graph is a twins run graph. -/
theorem IsShuffleSquareGraph.isTwinsRunGraph {α β : Type*} [DecidableEq α] {w : List α}
    {G : Graph (Fin (runs w).length) β} (hG : IsShuffleSquareGraph w G) :
    IsTwinsRunGraph w G :=
  ⟨hG.finite_edgeSet, hG.1, fun u ↦ (hG.2.1 u).le, hG.2.2⟩

/-- For monotone perfect twins `(I, J)`, `twinsRunGraph w I J` is a shuffle-square graph. -/
theorem isShuffleSquareGraph_twinsRunGraph {α : Type*} [DecidableEq α] {w : List α}
    {I J : Finset (Fin w.length)} (hm : IsMonotoneTwins w I J) (hperf : IsPerfectTwins w I J) :
    IsShuffleSquareGraph w (twinsRunGraph w I J) :=
  ⟨fun _ _ _ hl ↦ runLetter_eq_of_isLink_twinsRunGraph hm.isTwins hl,
    degree_twinsRunGraph_of_isPerfectTwins hm hperf,
    isNestFree_twinsRunGraph hm⟩

/-- Reconstructing `(graphLeftSupport w G, graphRightSupport w G)` from a shuffle-square graph `G`
produces canonical perfect twins in `w`. -/
theorem IsShuffleSquareGraph.canonicalPerfectTwins {α β : Type*} [DecidableEq α] {w : List α}
    {G : Graph (Fin (runs w).length) β} (hG : IsShuffleSquareGraph w G) :
    IsCanonicalTwins w (graphLeftSupport w G) (graphRightSupport w G) ∧
      IsPerfectTwins w (graphLeftSupport w G) (graphRightSupport w G) := by
  have hval := hG.isTwinsRunGraph
  have hcan := hval.isCanonicalTwins
  have htwo := hval.two_mul_card_graphLeftSupport
  rw [Finset.sum_congr rfl fun u _ ↦ hG.2.1 u, sum_runLen] at htwo
  exact ⟨hcan, (isPerfectTwins_iff _ _ _).mpr ⟨hcan.isTwins, htwo⟩⟩

/-- Existence of a shuffle-square graph on the runs of `w` implies that `w` is a shuffle square. -/
theorem IsShuffleSquareGraph.isShuffleSquare {α β : Type*} [DecidableEq α] {w : List α}
    {G : Graph (Fin (runs w).length) β} (hG : IsShuffleSquareGraph w G) :
    IsShuffleSquare w :=
  (isShuffleSquare_iff w).mpr ⟨graphLeftSupport w G, graphRightSupport w G,
    hG.canonicalPerfectTwins.2⟩

/-- Upper-triangular edge-multiplicity table of a finite ordered multigraph on `Fin m`. -/
noncomputable def edgeMultiplicity {m : ℕ} {β : Type*} (G : Graph (Fin m) β)
    (u v : Fin m) : ℕ :=
  if u ≤ v then {e : β | ∃ he : e ∈ E(G), edgeMin G ⟨e, he⟩ = u ∧ edgeMax G ⟨e, he⟩ = v}.ncard
  else 0

/-- Unfolding characterization of `edgeMultiplicity`. -/
theorem edgeMultiplicity_def {m : ℕ} {β : Type*} (G : Graph (Fin m) β) (u v : Fin m) :
    edgeMultiplicity G u v =
      if u ≤ v then
        {e : β | ∃ he : e ∈ E(G), edgeMin G ⟨e, he⟩ = u ∧ edgeMax G ⟨e, he⟩ = v}.ncard
      else 0 := by rfl

private theorem pos_edgeMultiplicity_iff {m : ℕ} {β : Type*} {G : Graph (Fin m) β}
    (hFin : E(G).Finite) {u v : Fin m} (huv : u ≤ v) :
    0 < edgeMultiplicity G u v ↔ ∃ e : β, G.IsLink e u v := by
  have hsub : {e : β | ∃ he : e ∈ E(G), edgeMin G ⟨e, he⟩ = u ∧ edgeMax G ⟨e, he⟩ = v}.Finite :=
    hFin.subset fun _ h ↦ h.1
  rw [edgeMultiplicity_def]
  simp only [huv, ↓reduceIte]
  rw [Set.ncard_pos hsub]
  constructor
  · rintro ⟨e, he, hmin, hmax⟩
    exact ⟨e, hmin ▸ hmax ▸ isLink_edgeMin_edgeMax G ⟨e, he⟩⟩
  · rintro ⟨e, hl⟩
    exact ⟨e, hl.edge_mem, edgeMin_eq_of_isLink huv hl, edgeMax_eq_of_isLink huv hl⟩

private theorem ncard_setOf_edge_pred {m : ℕ} {β : Type*} {G : Graph (Fin m) β}
    [Fintype E(G)] (P : E(G) → Prop) [DecidablePred P] :
    {e : β | ∃ he : e ∈ E(G), P ⟨e, he⟩}.ncard = (Finset.univ.filter P).card := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun e hx ↦ (⟨e, have ⟨he, _⟩ := hx; he⟩ : E(G)))
    (fun e hx ↦ by obtain ⟨he, hp⟩ := hx; simp [hp])
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun e he ↦ ⟨e.1, ⟨e.2, (Finset.mem_filter.mp he).2⟩, Subtype.ext rfl⟩)

private theorem degree_multigraphOfWeight_edgeMultiplicity {m : ℕ} {β : Type*}
    {G : Graph (Fin m) β} (hFin : E(G).Finite) (u : Fin m) :
    (multigraphOfWeight m (edgeMultiplicity G)).degree u = G.degree u := by
  classical
  let _ : Fintype E(G) := hFin.fintype
  have hterm : ∀ a b : Fin m,
      (if a ≤ b then edgeMultiplicity G a b else 0) =
        (Finset.univ.filter fun e : E(G) ↦ edgeMin G e = a ∧ edgeMax G e = b).card := by
    intro a b
    by_cases hab : a ≤ b
    · simp only [hab, ↓reduceIte, edgeMultiplicity_def]
      exact ncard_setOf_edge_pred (fun e : E(G) ↦ edgeMin G e = a ∧ edgeMax G e = b)
    · simp only [hab, ↓reduceIte]; symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro e _ ⟨rfl, rfl⟩; exact hab (edgeMin_le_edgeMax G e)
  have hR : rightDegree (multigraphOfWeight m (edgeMultiplicity G)) u = rightDegree G u := by
    rw [rightDegree_multigraphOfWeight, rightDegree_def]
    simp_rw [hterm u]
    rw [← Finset.card_biUnion]
    · have hset : rightIncidenceSet G u = {e : β | ∃ he : e ∈ E(G), edgeMin G ⟨e, he⟩ = u} :=
        Set.ext fun _ ↦ mem_rightIncidenceSet_iff_edgeMin
      rw [hset, ncard_setOf_edge_pred (fun e : E(G) ↦ edgeMin G e = u)]
      congr 1; ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨edgeMax G e, h, rfl⟩⟩
    · intro v₁ _ v₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro e h₁ h₂
      exact hne ((Finset.mem_filter.mp h₁).2.2.symm.trans (Finset.mem_filter.mp h₂).2.2)
  have hL : leftDegree (multigraphOfWeight m (edgeMultiplicity G)) u = leftDegree G u := by
    rw [leftDegree_multigraphOfWeight, leftDegree_def]
    simp_rw [fun i ↦ hterm i u]
    rw [← Finset.card_biUnion]
    · have hset : leftIncidenceSet G u = {e : β | ∃ he : e ∈ E(G), edgeMax G ⟨e, he⟩ = u} :=
        Set.ext fun _ ↦ mem_leftIncidenceSet_iff_edgeMax
      rw [hset, ncard_setOf_edge_pred (fun e : E(G) ↦ edgeMax G e = u)]
      congr 1; ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨edgeMin G e, rfl, h⟩⟩
    · intro v₁ _ v₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro e h₁ h₂
      exact hne ((Finset.mem_filter.mp h₁).2.1.symm.trans (Finset.mem_filter.mp h₂).2.1)
  rw [← rightDegree_add_leftDegree_eq_degree_of_finite (finite_edgeSet_multigraphOfWeight m _),
    hR, hL, rightDegree_add_leftDegree_eq_degree_of_finite hFin]

/-- Canonicalization of any twins run graph `G` into `multigraphOfWeight` via
`edgeMultiplicity G`, preserving all vertex degrees. -/
theorem IsTwinsRunGraph.multigraphOfWeight_edgeMultiplicity {α β : Type*} [DecidableEq α]
    {w : List α} {G : Graph (Fin (runs w).length) β} (hG : IsTwinsRunGraph w G) :
    IsTwinsRunGraph w (multigraphOfWeight (runs w).length (edgeMultiplicity G)) ∧
      ∀ u : Fin (runs w).length,
        (multigraphOfWeight (runs w).length (edgeMultiplicity G)).degree u = G.degree u := by
  have hFin := hG.1
  refine ⟨⟨finite_edgeSet_multigraphOfWeight _ _, ?_,
    fun u ↦ (degree_multigraphOfWeight_edgeMultiplicity hFin u).trans_le (hG.2.2.1 u), ?_⟩,
    degree_multigraphOfWeight_edgeMultiplicity hFin⟩
  · rintro ⟨a, b, k⟩ u v hlink
    obtain ⟨hab, hk, hsym⟩ := multigraphOfWeight_isLink.mp hlink
    obtain ⟨e, hl⟩ := (pos_edgeMultiplicity_iff hFin hab).mp (Nat.zero_lt_of_lt hk)
    have hlet := hG.2.1 hl
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hlet
    · exact hlet.symm
  · rw [isNestFree_multigraphOfWeight_iff]
    intro i₁ j₁ i₂ j₂ h₁ h₂ hμ₁ hμ₂ ⟨hi, hj⟩
    obtain ⟨e₁, hl₁⟩ := (pos_edgeMultiplicity_iff hFin h₁).mp hμ₁
    obtain ⟨e₂, hl₂⟩ := (pos_edgeMultiplicity_iff hFin h₂).mp hμ₂
    exact (isNestFree_def G).mp hG.2.2.2 e₁ e₂
      (isNest_iff_exists_le.mpr ⟨i₁, j₁, i₂, j₂, h₁, h₂, hl₁, hl₂, hi, hj⟩)

/-- Canonicalization of any shuffle-square graph `G` into `multigraphOfWeight` via
`edgeMultiplicity G`. -/
theorem IsShuffleSquareGraph.multigraphOfWeight_edgeMultiplicity {α β : Type*} [DecidableEq α]
    {w : List α} {G : Graph (Fin (runs w).length) β} (hG : IsShuffleSquareGraph w G) :
    IsShuffleSquareGraph w (multigraphOfWeight (runs w).length (edgeMultiplicity G)) := by
  obtain ⟨htw, hdeg⟩ := hG.isTwinsRunGraph.multigraphOfWeight_edgeMultiplicity
  exact ⟨htw.2.1, fun u ↦ (hdeg u).trans (hG.2.1 u), htw.2.2.2⟩

private def relabelEdges {V β β' : Type*} (G : Graph V β) (ι : β ↪ β') : Graph V β' where
  vertexSet := V(G)
  edgeSet := ι '' E(G)
  IsLink e' x y := ∃ e : β, ι e = e' ∧ G.IsLink e x y
  isLink_symm := by
    rintro _ ⟨e, he_mem, rfl⟩
    exact ⟨fun x y ⟨e₁, h₁, hl⟩ ↦ ⟨e, rfl, (ι.injective h₁ ▸ hl).symm⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro _ x y v z ⟨e₁, rfl, hl₁⟩ ⟨e₂, h₂, hl₂⟩
    exact hl₁.left_eq_or_eq (ι.injective h₂ ▸ hl₂)
  edge_mem_iff_exists_isLink e' := by
    refine ⟨?_, ?_⟩
    · rintro ⟨e, he, rfl⟩
      obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
      exact ⟨x, y, e, rfl, hxy⟩
    · rintro ⟨x, y, e, rfl, hxy⟩
      exact ⟨e, hxy.edge_mem, rfl⟩
  left_mem_of_isLink := by rintro _ _ _ ⟨_, _, hl⟩; exact hl.left_mem

private theorem isShuffleSquareGraph_relabelEdges {α β β' : Type*} [DecidableEq α] {w : List α}
    {G : Graph (Fin (runs w).length) β} (hG : IsShuffleSquareGraph w G) (ι : β ↪ β') :
    IsShuffleSquareGraph w (relabelEdges G ι) := by
  have hFin := hG.finite_edgeSet
  have hFin' : E(relabelEdges G ι).Finite := hFin.image ι
  have hR : ∀ u, rightDegree (relabelEdges G ι) u = rightDegree G u := fun u ↦ by
    symm; rw [rightDegree_def, rightDegree_def]
    refine Set.ncard_congr (fun e _ ↦ ι e)
      (fun e he ↦ let ⟨v, huv, hl⟩ := mem_rightIncidenceSet.mp he
        mem_rightIncidenceSet.mpr ⟨v, huv, e, rfl, hl⟩)
      (fun _ _ _ _ h ↦ ι.injective h)
      (fun e' he' ↦ let ⟨v, huv, e, heq, hl⟩ := mem_rightIncidenceSet.mp he'
        ⟨e, mem_rightIncidenceSet.mpr ⟨v, huv, hl⟩, heq⟩)
  have hL : ∀ u, leftDegree (relabelEdges G ι) u = leftDegree G u := fun u ↦ by
    symm; rw [leftDegree_def, leftDegree_def]
    refine Set.ncard_congr (fun e _ ↦ ι e)
      (fun e he ↦ let ⟨v, hvu, hl⟩ := mem_leftIncidenceSet.mp he
        mem_leftIncidenceSet.mpr ⟨v, hvu, e, rfl, hl⟩)
      (fun _ _ _ _ h ↦ ι.injective h)
      (fun e' he' ↦ let ⟨v, hvu, e, heq, hl⟩ := mem_leftIncidenceSet.mp he'
        ⟨e, mem_leftIncidenceSet.mpr ⟨v, hvu, hl⟩, heq⟩)
  refine ⟨fun _ _ _ ⟨_, _, hl⟩ ↦ hG.1 hl, fun u ↦ ?_, ?_⟩
  · rw [← rightDegree_add_leftDegree_eq_degree_of_finite hFin', hR u, hL u,
      rightDegree_add_leftDegree_eq_degree_of_finite hFin, hG.2.1 u]
  · rw [isNestFree_def]
    intro e' f' hnest
    obtain ⟨u₁, v₁, u₂, v₂, ⟨e, _, he⟩, ⟨f, _, hf⟩, hmin, hmax⟩ := (isNest_def _ e' f').mp hnest
    exact (isNestFree_def G).mp hG.2.2 e f
      ((isNest_def G e f).mpr ⟨u₁, v₁, u₂, v₂, he, hf, hmin, hmax⟩)

/-- **Graphic Characterization of Shuffle Squares** (existential edge-type form): a word $w$ is a
shuffle square if and only if there exists an ordered multigraph $G$ on the runs of $w$ satisfying
`IsShuffleSquareGraph w G`. -/
theorem isShuffleSquare_iff_exists_isShuffleSquareGraph {α : Type*} [DecidableEq α]
    (w : List α) :
    IsShuffleSquare w ↔
      ∃ (β : Type) (G : Graph (Fin (runs w).length) β), IsShuffleSquareGraph w G := by
  refine ⟨fun h ↦ ?_, fun ⟨_, _, hG⟩ ↦ hG.isShuffleSquare⟩
  obtain ⟨I, J, hcan, hperf⟩ := (isShuffleSquare_iff_exists_canonicalPerfectTwins w).mp h
  exact ⟨Fin I.card, twinsRunGraph w I J,
    isShuffleSquareGraph_twinsRunGraph hcan.isMonotoneTwins hperf⟩

/-- **Graphic Characterization of Shuffle Squares** (`multigraphOfWeight` form): $w$ is a shuffle
square if and only if there exists an upper-triangular multiplicity table $\mu$ on the runs of $w$
whose `multigraphOfWeight` satisfies `IsShuffleSquareGraph`. -/
theorem isShuffleSquare_iff_exists_multigraphOfWeight {α : Type*} [DecidableEq α]
    (w : List α) :
    IsShuffleSquare w ↔
      ∃ μ : Fin (runs w).length → Fin (runs w).length → ℕ,
        IsShuffleSquareGraph w (multigraphOfWeight (runs w).length μ) := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hG⟩ ↦ hG.isShuffleSquare⟩
  obtain ⟨_, G, hG⟩ := (isShuffleSquare_iff_exists_isShuffleSquareGraph w).mp h
  exact ⟨edgeMultiplicity G, hG.multigraphOfWeight_edgeMultiplicity⟩

/-- **Graphic Characterization of Shuffle Squares** (canonical triple edge-type form). -/
theorem isShuffleSquare_iff_exists_graph {α : Type*} [DecidableEq α] (w : List α) :
    IsShuffleSquare w ↔
      ∃ G : Graph (Fin (runs w).length)
        (Fin (runs w).length × Fin (runs w).length × ℕ), IsShuffleSquareGraph w G := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hG⟩ ↦ hG.isShuffleSquare⟩
  obtain ⟨μ, hG⟩ := (isShuffleSquare_iff_exists_multigraphOfWeight w).mp h
  exact ⟨multigraphOfWeight (runs w).length μ, hG⟩

/-- **Graphic Characterization of Shuffle Squares** (`Fin w.length` edge-type form). -/
theorem isShuffleSquare_iff_exists_fin_graph {α : Type*} [DecidableEq α] (w : List α) :
    IsShuffleSquare w ↔
      ∃ G : Graph (Fin (runs w).length) (Fin w.length), IsShuffleSquareGraph w G := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hG⟩ ↦ hG.isShuffleSquare⟩
  obtain ⟨I, J, hcan, hperf⟩ := (isShuffleSquare_iff_exists_canonicalPerfectTwins w).mp h
  have hle : I.card ≤ w.length := by have h2 := (isPerfectTwins_iff w I J).mp hperf; omega
  exact ⟨relabelEdges (twinsRunGraph w I J) ⟨Fin.castLE hle, Fin.castLE_injective hle⟩,
    isShuffleSquareGraph_relabelEdges
      (isShuffleSquareGraph_twinsRunGraph hcan.isMonotoneTwins hperf) _⟩

/-! ### Run-specification interface (`wordOfRuns`) -/

/-- Word constructed from a sequence `us : List (α × ℕ)` of letter-length pairs `(a, r)` by
concatenating the blocks `List.replicate r a`. -/
def wordOfRuns {α : Type*} (us : List (α × ℕ)) : List α :=
  (us.map fun p ↦ List.replicate p.2 p.1).flatten

/-- Unfolding characterization of `wordOfRuns`. -/
theorem wordOfRuns_def {α : Type*} (us : List (α × ℕ)) :
    wordOfRuns us = (us.map fun p ↦ List.replicate p.2 p.1).flatten := by rfl

/-- `wordOfRuns` on the empty specification is `[]`. -/
@[simp, grind =]
theorem wordOfRuns_nil {α : Type*} : wordOfRuns ([] : List (α × ℕ)) = [] := by rfl

/-- `wordOfRuns` on `p :: us` prepends `List.replicate p.2 p.1`. -/
@[simp, grind =]
theorem wordOfRuns_cons {α : Type*} (p : α × ℕ) (us : List (α × ℕ)) :
    wordOfRuns (p :: us) = List.replicate p.2 p.1 ++ wordOfRuns us := by simp [wordOfRuns]

/-- `wordOfRuns` distributes over list concatenation. -/
theorem wordOfRuns_append {α : Type*} (us₁ us₂ : List (α × ℕ)) :
    wordOfRuns (us₁ ++ us₂) = wordOfRuns us₁ ++ wordOfRuns us₂ := by
  simp [wordOfRuns, List.flatten_append]

/-- Total length of `wordOfRuns us`. -/
@[simp, grind =]
theorem length_wordOfRuns {α : Type*} (us : List (α × ℕ)) :
    (wordOfRuns us).length = (us.map Prod.snd).sum := by
  rw [wordOfRuns_def, List.length_flatten, List.map_map]
  congr 1; ext p; simp

/-- A list `us : List (α × ℕ)` is a valid run specification if every block has positive length and
consecutive blocks have distinct letters. -/
def IsRunSpec {α : Type*} (us : List (α × ℕ)) : Prop :=
  (∀ p ∈ us, 1 ≤ p.2) ∧ us.IsChain (fun p q ↦ p.1 ≠ q.1)

/-- Unfolding characterization of `IsRunSpec`. -/
theorem isRunSpec_def {α : Type*} (us : List (α × ℕ)) :
    IsRunSpec us ↔ (∀ p ∈ us, 1 ≤ p.2) ∧ us.IsChain (fun p q ↦ p.1 ≠ q.1) := by rfl

/-- Equivalence characterization of `IsRunSpec`. -/
@[grind =]
theorem isRunSpec_iff {α : Type*} (us : List (α × ℕ)) :
    IsRunSpec us ↔ (∀ p ∈ us, 1 ≤ p.2) ∧ us.IsChain (fun p q ↦ p.1 ≠ q.1) := by rfl

/-- Decidability of `IsRunSpec us` when `[DecidableEq α]` is available. -/
instance instDecidableIsRunSpec {α : Type*} [DecidableEq α] (us : List (α × ℕ)) :
    Decidable (IsRunSpec us) :=
  inferInstanceAs (Decidable ((∀ p ∈ us, 1 ≤ p.2) ∧ us.IsChain (fun p q ↦ p.1 ≠ q.1)))

/-- For a valid run specification `us`, the maximal runs of `wordOfRuns us` are precisely the
blocks `List.replicate p.2 p.1`. -/
theorem runs_wordOfRuns {α : Type*} [DecidableEq α] {us : List (α × ℕ)} (hus : IsRunSpec us) :
    runs (wordOfRuns us) = us.map fun p ↦ List.replicate p.2 p.1 := by
  symm
  refine eq_runs_of_flatten_eq (wordOfRuns_def us).symm ?_ ?_
  · intro u hu
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
    exact ⟨p.1, p.2, hus.1 p hp, rfl⟩
  · rw [List.isChain_map, List.isChain_iff_getElem]
    have hch := List.isChain_iff_getElem.mp hus.2
    intro i hi
    have hne := hch i hi
    have hr₁ : 1 ≤ (us[i]'(by omega)).2 := hus.1 _ (List.getElem_mem (by omega))
    have hr₂ : 1 ≤ (us[i + 1]'hi).2 := hus.1 _ (List.getElem_mem hi)
    obtain ⟨k₁, hk₁⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (us[i]'(by omega)).2 ≠ 0)
    obtain ⟨k₂, hk₂⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (us[i + 1]'hi).2 ≠ 0)
    simp [hk₁, hk₂, List.replicate_succ, hne]

/-- Number of runs of `wordOfRuns us` for a valid run specification `us`. -/
@[simp, grind =]
theorem length_runs_wordOfRuns {α : Type*} [DecidableEq α] {us : List (α × ℕ)}
    (hus : IsRunSpec us) :
    (runs (wordOfRuns us)).length = us.length := by
  rw [runs_wordOfRuns hus, List.length_map]

/-- Run letter at index `i` of `wordOfRuns us` for a valid run specification `us`. -/
@[simp, grind =]
theorem runLetter_wordOfRuns {α : Type*} [DecidableEq α] {us : List (α × ℕ)}
    (hus : IsRunSpec us) (i : Fin (runs (wordOfRuns us)).length) :
    runLetter (wordOfRuns us) i =
      (us[i.1]'(by rw [← length_runs_wordOfRuns hus]; exact i.2)).1 := by
  rw [runLetter_def]
  have hi_us : i.1 < us.length := by rw [← length_runs_wordOfRuns hus]; exact i.2
  have hget : (runs (wordOfRuns us))[i.1] = List.replicate (us[i.1]'hi_us).2 (us[i.1]'hi_us).1 := by
    simp [runs_wordOfRuns hus]
  have hr : 1 ≤ (us[i.1]'hi_us).2 := hus.1 _ (List.getElem_mem hi_us)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (us[i.1]'hi_us).2 ≠ 0)
  have hhead : ((runs (wordOfRuns us))[i.1]).head? = some (us[i.1]'hi_us).1 := by
    rw [hget, hk, List.replicate_succ]; rfl
  rw [List.head?_eq_some_head (ne_nil_of_mem_runs (List.getElem_mem i.2))] at hhead
  exact Option.some.inj hhead

/-- Run length at index `i` of `wordOfRuns us` for a valid run specification `us`. -/
@[simp, grind =]
theorem runLen_wordOfRuns {α : Type*} [DecidableEq α] {us : List (α × ℕ)}
    (hus : IsRunSpec us) (i : Fin (runs (wordOfRuns us)).length) :
    runLen (wordOfRuns us) i =
      (us[i.1]'(by rw [← length_runs_wordOfRuns hus]; exact i.2)).2 := by
  rw [runLen_def]; simp [runs_wordOfRuns hus]

theorem degree_map_orderIso {α α' β : Type*} [LinearOrder α] [LinearOrder α']
    {G : Graph α β} (hFin : E(G).Finite) (e : α ≃o α') (u : α) :
    (G.map e).degree (e u) = G.degree u := by
  have hFin' : E(G.map e).Finite := by simpa using hFin
  have hR : rightDegree (G.map e) (e u) = rightDegree G u := by
    rw [rightDegree_def, rightDegree_def]; congr 1; ext k
    simp only [mem_rightIncidenceSet, Graph.map_isLink]
    constructor
    · rintro ⟨_, huv', x, y, hxy, hx, hy⟩
      obtain rfl : x = u := e.injective hx
      exact ⟨y, e.le_iff_le.mp (hy ▸ huv'), hxy⟩
    · rintro ⟨v, huv, hxy⟩
      exact ⟨e v, e.monotone huv, u, v, hxy, rfl, rfl⟩
  have hL : leftDegree (G.map e) (e u) = leftDegree G u := by
    rw [leftDegree_def, leftDegree_def]; congr 1; ext k
    simp only [mem_leftIncidenceSet, Graph.map_isLink]
    constructor
    · rintro ⟨_, hvu', x, y, hxy, hx, hy⟩
      obtain rfl : y = u := e.injective hy
      exact ⟨x, e.le_iff_le.mp (hx ▸ hvu'), hxy⟩
    · rintro ⟨v, hvu, hxy⟩
      exact ⟨e v, e.monotone hvu, v, u, hxy, rfl, rfl⟩
  rw [← rightDegree_add_leftDegree_eq_degree_of_finite hFin', hR, hL,
    rightDegree_add_leftDegree_eq_degree_of_finite hFin]

/-- Transporting a capacity-respecting ordered nest-free multigraph on `Fin us.length` yields the
deletion-distance deficit bound on `wordOfRuns us`. -/
theorem deletionDist_wordOfRuns_le_of_graph {α β : Type*} {us : List (α × ℕ)}
    (hus : IsRunSpec us) (G : Graph (Fin us.length) β)
    (hFin : E(G).Finite)
    (hLetter : ∀ ⦃e i j⦄, G.IsLink e i j → (us[i.1]).1 = (us[j.1]).1)
    (hCap : ∀ i : Fin us.length, G.degree i ≤ (us[i.1]).2)
    (hNest : IsNestFree G) :
    shuffleDeletionDist (wordOfRuns us) ≤ (wordOfRuns us).length - ∑ i : Fin us.length, G.degree i ∧
      shuffleDeletionDist (wordOfRuns us) ≤ ∑ i : Fin us.length, ((us[i.1]).2 - G.degree i) := by
  classical
  let iso : Fin us.length ≃o Fin (runs (wordOfRuns us)).length :=
    Fin.castOrderIso (length_runs_wordOfRuns hus).symm
  let G' := G.map iso
  have hval : IsTwinsRunGraph (wordOfRuns us) G' := by
    refine ⟨by simpa [G'] using hFin, ?_, ?_, hNest.map_of_monotone iso.monotone⟩
    · rintro e u v hlink
      rw [Graph.map_isLink] at hlink
      obtain ⟨i, j, hij, rfl, rfl⟩ := hlink
      simpa [iso, runLetter_wordOfRuns hus] using hLetter hij
    · intro u
      let i := iso.symm u
      rw [← iso.apply_symm_apply u, degree_map_orderIso hFin iso i]
      simpa [iso, i, runLen_wordOfRuns hus] using hCap i
  have hsum_deg : ∑ u : Fin (runs (wordOfRuns us)).length, G'.degree u =
      ∑ i : Fin us.length, G.degree i :=
    Fintype.sum_equiv iso.symm _ _ fun u ↦ by
      conv_lhs => rw [← iso.apply_symm_apply u]
      exact degree_map_orderIso hFin iso (iso.symm u)
  have hsum_def : ∑ u : Fin (runs (wordOfRuns us)).length,
      (runLen (wordOfRuns us) u - G'.degree u) =
      ∑ i : Fin us.length, ((us[i.1]).2 - G.degree i) :=
    Fintype.sum_equiv iso.symm _ _ fun u ↦ by
      have hd : G'.degree u = G.degree (iso.symm u) := by
        conv_lhs => rw [← iso.apply_symm_apply u]
        exact degree_map_orderIso hFin iso (iso.symm u)
      simp [hd, iso, runLen_wordOfRuns hus]
  exact ⟨hsum_deg ▸ hval.deletionDist_le, hsum_def ▸ hval.deletionDist_le_sum_deficit⟩

/-- Transporting a shuffle-square multigraph on `Fin us.length` proves `IsShuffleSquare
(wordOfRuns us)`. -/
theorem isShuffleSquare_wordOfRuns_of_graph {α β : Type*} {us : List (α × ℕ)}
    (hus : IsRunSpec us) (G : Graph (Fin us.length) β)
    (hLetter : ∀ ⦃e i j⦄, G.IsLink e i j → (us[i.1]).1 = (us[j.1]).1)
    (hDeg : ∀ i : Fin us.length, G.degree i = (us[i.1]).2)
    (hNest : IsNestFree G) :
    IsShuffleSquare (wordOfRuns us) := by
  have hFin : E(G).Finite := by
    have hinc_fin : ∀ i : Fin us.length, (G.incidenceSet i).Finite := fun i ↦ by
      by_contra hinf
      have hzero : G.degree i = 0 := by
        rw [Graph.degree_def, G.eDegree_eq_top_of_infinite hinf]; rfl
      have hpos : 1 ≤ (us[i.1]).2 := hus.1 _ (List.getElem_mem i.2)
      have hdi := hDeg i; omega
    have hcov : E(G) = ⋃ i : Fin us.length, G.incidenceSet i :=
      Set.Subset.antisymm
        (fun e he ↦ let ⟨i, _, hij⟩ := G.exists_isLink_of_mem_edgeSet he
          Set.mem_iUnion.mpr ⟨i, hij.inc_left⟩)
        (Set.iUnion_subset fun i ↦ G.incidenceSet_subset_edgeSet i)
    rw [hcov]; exact Set.finite_iUnion hinc_fin
  have hdel := (deletionDist_wordOfRuns_le_of_graph hus G hFin hLetter
    (fun i ↦ (hDeg i).le) hNest).2
  have hzero : ∑ i : Fin us.length, ((us[i.1]).2 - G.degree i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [hDeg i]
  rw [hzero, Nat.le_zero] at hdel
  exact (shuffleDeletionDist_eq_zero_iff _).mp hdel

/-- Equivalence between `IsShuffleSquare (wordOfRuns us)` and existence of an upper-triangular
multiplicity table `μ : Fin us.length → Fin us.length → ℕ` satisfying the shuffle-square graph
conditions on `Fin us.length`. -/
theorem isShuffleSquare_wordOfRuns_iff_exists_multigraphOfWeight {α : Type*}
    {us : List (α × ℕ)} (hus : IsRunSpec us) :
    IsShuffleSquare (wordOfRuns us) ↔
      ∃ μ : Fin us.length → Fin us.length → ℕ,
        (∀ i j : Fin us.length, i ≤ j → 0 < μ i j → (us[i.1]).1 = (us[j.1]).1) ∧
          (∀ i : Fin us.length, (multigraphOfWeight us.length μ).degree i = (us[i.1]).2) ∧
          IsNestFree (multigraphOfWeight us.length μ) := by
  classical
  constructor
  · intro hss
    obtain ⟨μ', hG'⟩ := (isShuffleSquare_iff_exists_multigraphOfWeight (wordOfRuns us)).mp hss
    let iso : Fin us.length ≃o Fin (runs (wordOfRuns us)).length :=
      Fin.castOrderIso (length_runs_wordOfRuns hus).symm
    let μ : Fin us.length → Fin us.length → ℕ := fun i j ↦ μ' (iso i) (iso j)
    refine ⟨μ, ?_, ?_, ?_⟩
    · intro i j hij hpos
      have hl : (multigraphOfWeight (runs (wordOfRuns us)).length μ').IsLink
          (iso i, iso j, 0) (iso i) (iso j) :=
        multigraphOfWeight_isLink.mpr ⟨iso.monotone hij, hpos, rfl⟩
      simpa [iso, runLetter_wordOfRuns hus] using hG'.1 hl
    · intro i
      have hdeg := hG'.2.1 (iso i)
      rw [degree_multigraphOfWeight] at hdeg ⊢
      have h₁ : (∑ j : Fin us.length, if i ≤ j then μ i j else 0) =
          ∑ v : Fin (runs (wordOfRuns us)).length, if iso i ≤ v then μ' (iso i) v else 0 :=
        Fintype.sum_equiv iso _ _ fun j ↦ by simp [μ, iso.le_iff_le]
      have h₂ : (∑ j : Fin us.length, if j ≤ i then μ j i else 0) =
          ∑ v : Fin (runs (wordOfRuns us)).length, if v ≤ iso i then μ' v (iso i) else 0 :=
        Fintype.sum_equiv iso _ _ fun j ↦ by simp [μ, iso.le_iff_le]
      rw [h₁, h₂, hdeg]; simp [iso, runLen_wordOfRuns hus]
    · rw [isNestFree_multigraphOfWeight_iff]
      intro i₁ j₁ i₂ j₂ h₁ h₂ hμ₁ hμ₂
      simpa [iso.lt_iff_lt] using (isNestFree_multigraphOfWeight_iff _ μ').mp hG'.2.2
        (iso i₁) (iso j₁) (iso i₂) (iso j₂) (iso.monotone h₁) (iso.monotone h₂) hμ₁ hμ₂
  · rintro ⟨μ, hlet, hdeg, hnf⟩
    refine isShuffleSquare_wordOfRuns_of_graph hus (multigraphOfWeight us.length μ) ?_ hdeg hnf
    rintro ⟨a, b, k⟩ i j hlink
    obtain ⟨hab, hk, hsym⟩ := multigraphOfWeight_isLink.mp hlink
    have heq := hlet a b hab (Nat.zero_lt_of_lt hk)
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact heq
    · exact heq.symm

/-- Decidable sufficient criterion for `IsShuffleSquare (wordOfRuns us)` from an explicit
multiplicity table `μ : Fin us.length → Fin us.length → ℕ`. -/
theorem isShuffleSquare_wordOfRuns_of_multigraphOfWeight {α : Type*}
    {us : List (α × ℕ)} (hus : IsRunSpec us) (μ : Fin us.length → Fin us.length → ℕ)
    (hLetter : ∀ i j : Fin us.length, i ≤ j → 0 < μ i j → (us[i.1]).1 = (us[j.1]).1)
    (hDeg : ∀ i : Fin us.length,
      (∑ j : Fin us.length, if i ≤ j then μ i j else 0) +
        (∑ j : Fin us.length, if j ≤ i then μ j i else 0) = (us[i.1]).2)
    (hNest : ∀ i₁ j₁ i₂ j₂ : Fin us.length, i₁ ≤ j₁ → i₂ ≤ j₂ → 0 < μ i₁ j₁ → 0 < μ i₂ j₂ →
      ¬ (i₁ < i₂ ∧ j₂ < j₁)) :
    IsShuffleSquare (wordOfRuns us) :=
  (isShuffleSquare_wordOfRuns_iff_exists_multigraphOfWeight hus).mpr
    ⟨μ, hLetter, fun i ↦ (degree_multigraphOfWeight us.length μ i).trans (hDeg i),
      (isNestFree_multigraphOfWeight_iff us.length μ).mpr hNest⟩

end Papers.arxiv_2503_22043

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Gamboa Quintero, Ida Kantor,
   "Minimum blocking sets for families of partitions", arXiv:2505.15362,
   https://arxiv.org/abs/2505.15362. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_15362.RedSubgraph

import Mathlib.Tactic.Ring

/-!
# Minimum Blocking Sets for Families of Partitions: The Case `n ≡ 2 (mod 3)`

This module formalizes the connectivity analysis of the link graph `G_E(X)` for `n ≡ 2 (mod 3)`
and proves that the extremal triple family `constrTriples n` on `constrGround n` is a `3`-blocking
set of minimum possible cardinality `⌈n(n - 2) / 3⌉` from Guillermo Gamboa Quintero and Ida Kantor,
*Minimum blocking sets for families of partitions* (`arXiv:2505.15362`), proved in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2505_15362.inftyOne_inftyTwo_adj`,
  `Papers.arxiv_2505_15362.inftyOne_inftyTwo_adj_of_ssubset_coreGround`, and
  `Papers.arxiv_2505_15362.exists_core_adj_inftyOne_or_inftyTwo`: when `n % 3 = 2`, `∞_1 ∉ X`,
  `∞_2 ∉ X`, `(coreGround n ∩ X).Nonempty`, and `¬ coreGround n ⊆ X` (in particular whenever
  `X.Nonempty` and `X ⊂ coreGround n`), if either extra vertex has no neighbor in
  `coreGround n \ X` in `linkGraph (constrGround n) (constrTriples n) X`, then the other extra
  vertex is adjacent to a vertex of `coreGround n \ X` and `{∞_1, ∞_2}` is an edge.
* `Papers.arxiv_2505_15362.exists_core_adj_inftyTwo_of_inftyOne_mem` and
  `Papers.arxiv_2505_15362.exists_core_adj_inftyOne_of_inftyTwo_mem`: when `¬ coreGround n ⊆ X`
  and exactly one of `∞_1, ∞_2` lies in `X`, the remaining extra vertex is adjacent in
  `linkGraph (constrGround n) (constrTriples n) X` to some vertex of `coreGround n \ X`.
* `Papers.arxiv_2505_15362.inftyonetwocon_counterexample_empty_set`: explicit `n = 5`, `X = ∅`
  witness showing that `X.Nonempty` cannot be omitted from
  `inftyOne_inftyTwo_adj_of_ssubset_coreGround`.
* `Papers.arxiv_2505_15362.linkGraph_constrTriples_connected_of_mod_eq_two_aux`: connectedness of
  `linkGraph (constrGround n) (constrTriples n) X` when `n % 3 = 2` in the two remaining core
  configurations where `redGraph n X` need not be connected on its own.
* `Papers.arxiv_2505_15362.linkGraph_constrTriples_connected_of_mod_eq_two`,
  `Papers.arxiv_2505_15362.isBlockingSet_constrTriples_of_mod_eq_two`,
  `Papers.arxiv_2505_15362.minBlockingSize_three_of_mod_eq_two`, and
  `Papers.arxiv_2505_15362.minBlockingSize_three_eq_ceil_of_mod_eq_two`: connectedness of every
  proper nonempty link graph for `n % 3 = 2`, the `3`-blocking-set theorem for `constrTriples n`,
  and the resulting exact formula `φ_3(n) = ⌈n(n - 2) / 3⌉` for all `n ≡ 2 (mod 3)`.

## Source correspondence

* Section 10 (`\label{sec:2mod3}`, `Spanning_Turan_250721.tex`, lines 565–643):
  `inftyOne_inftyTwo_adj`, `inftyOne_inftyTwo_adj_of_ssubset_coreGround`,
  `exists_core_adj_inftyOne_or_inftyTwo`, `exists_core_adj_inftyTwo_of_inftyOne_mem`, and
  `exists_core_adj_inftyOne_of_inftyTwo_mem` (`\label{lemma:inftyonetwocon}`, Lemma 10,
  lines 568–578); `linkGraph_constrTriples_connected_of_mod_eq_two_aux`
  (`\label{lemma:2,3k+2}`, Lemma 11, lines 594–629); and
  `isBlockingSet_constrTriples_of_mod_eq_two` (`\label{theorem:main3k+2}`, Theorem 9,
  lines 631–642).

## Formalization Notes

* In `\label{lemma:inftyonetwocon}` (`Spanning_Turan_250721.tex`, lines 568–574,
  `arXiv:2505.15362`), the statement writes `Let X ⊊ A_0 ∪ A_1 ∪ A_2` without `X ≠ ∅`, whereas the
  proof at line 577 selects an index `i_0` with `{u_{i_0}, v_{i_0}, w_{i_0}} ⊆ X` (respectively
  `{u_{i_0+1}, v_{i_0+2}, w_{i_0}} ⊆ X`), which requires `X` to meet `A_0 ∪ A_1 ∪ A_2`. For
  `n = 5` and `X = ∅`, `∅ ⊂ coreGround 5` and neither `∞_1` nor `∞_2` is adjacent to any vertex of
  `coreGround 5 \ ∅` in `linkGraph (constrGround 5) (constrTriples 5) ∅`, yet `{∞_1, ∞_2}` is not
  an edge (`inftyonetwocon_counterexample_empty_set`). Adding `X.Nonempty` (or more generally
  `(coreGround n ∩ X).Nonempty` with `¬ coreGround n ⊆ X`, `∞_1 ∉ X`, `∞_2 ∉ X`) restores the
  conclusion (`inftyOne_inftyTwo_adj_of_ssubset_coreGround`, `inftyOne_inftyTwo_adj`).
-/

public section

namespace Papers.arxiv_2505_15362

/-! ### Core parameterization and blue-triple adjacency helpers for `n % 3 = 2` -/

section CoreAndBlueHelpers

/-- `coreGround n \ X` is contained in `constrGround n \ X` for every `X`. -/
theorem coreGround_sdiff_subset_constrGround_sdiff (n : ℕ) (X : Finset (ConstrVert n)) :
    coreGround n \ X ⊆ constrGround n \ X :=
  Finset.sdiff_subset_sdiff (coreGround_subset_constrGround n) Finset.Subset.rfl

/-- When `n / 3 ≠ 0`, a vertex belongs to `partSet n c` if and only if it equals `partEmb n c i`
for some `i : ZMod (n / 3)`. -/
theorem mem_partSet_iff_exists_partEmb {n : ℕ} [NeZero (n / 3)] {c : Fin 3} {v : ConstrVert n} :
    v ∈ partSet n c ↔ ∃ i : ZMod (n / 3), v = partEmb n c i := by
  rw [← map_univ_partEmb n c, Finset.mem_map]
  simp [eq_comm]

/-- When `n / 3 ≠ 0`, a vertex belongs to `coreGround n` if and only if it equals `partEmb n c i`
for some `c : Fin 3` and `i : ZMod (n / 3)`. -/
theorem mem_coreGround_iff_exists_partEmb {n : ℕ} [NeZero (n / 3)] {v : ConstrVert n} :
    v ∈ coreGround n ↔ ∃ (c : Fin 3) (i : ZMod (n / 3)), v = partEmb n c i := by
  rw [coreGround_def, ← map_univ_partEmb, ← map_univ_partEmb, ← map_univ_partEmb]
  simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact ⟨0, i, rfl⟩
    · exact ⟨1, i, rfl⟩
    · exact ⟨2, i, rfl⟩
  · rintro ⟨c, i, rfl⟩
    fin_cases c
    · exact Or.inl (Or.inl ⟨i, rfl⟩)
    · exact Or.inl (Or.inr ⟨i, rfl⟩)
    · exact Or.inr ⟨i, rfl⟩

private abbrev sdiffVert {n : ℕ} {X : Finset (ConstrVert n)} (v : ConstrVert n) (hv : v ∉ X) :
    ↥(constrGround n \ X) :=
  ⟨v, Finset.mem_sdiff.2 ⟨mem_constrGround n v, hv⟩⟩

private lemma triple_swap_first_second {α : Type*} [DecidableEq α] (a b c : α) :
    ({b, a, c} : Finset α) = {a, b, c} := by
  ext w; simp [or_left_comm]

private lemma triple_rot_third_first {α : Type*} [DecidableEq α] (a b c : α) :
    ({c, a, b} : Finset α) = {a, b, c} := by
  ext w; simp [or_left_comm, or_comm]

private lemma adj_of_blue_first {n : ℕ} {X : Finset (ConstrVert n)}
    {a b c : ConstrVert n} (hbc : b ≠ c) (ha : a ∈ X) (hb : b ∉ X) (hc : c ∉ X)
    (hmem : ({a, b, c} : Finset (ConstrVert n)) ∈ blueTriples n) :
    (linkGraph (constrGround n) (constrTriples n) X).Adj (sdiffVert b hb) (sdiffVert c hc) := by
  rw [linkGraph_adj]
  exact ⟨hbc, a, ha, blueTriples_subset_constrTriples n hmem⟩

private lemma adj_of_blue_second {n : ℕ} {X : Finset (ConstrVert n)}
    {a b c : ConstrVert n} (hac : a ≠ c) (hb : b ∈ X) (ha : a ∉ X) (hc : c ∉ X)
    (hmem : ({a, b, c} : Finset (ConstrVert n)) ∈ blueTriples n) :
    (linkGraph (constrGround n) (constrTriples n) X).Adj (sdiffVert a ha) (sdiffVert c hc) := by
  rw [linkGraph_adj]
  refine ⟨hac, b, hb, blueTriples_subset_constrTriples n ?_⟩
  rwa [triple_swap_first_second a b c]

private lemma adj_of_blue_third {n : ℕ} {X : Finset (ConstrVert n)}
    {a b c : ConstrVert n} (hab : a ≠ b) (hc : c ∈ X) (ha : a ∉ X) (hb : b ∉ X)
    (hmem : ({a, b, c} : Finset (ConstrVert n)) ∈ blueTriples n) :
    (linkGraph (constrGround n) (constrTriples n) X).Adj (sdiffVert a ha) (sdiffVert b hb) := by
  rw [linkGraph_adj]
  refine ⟨hab, c, hc, blueTriples_subset_constrTriples n ?_⟩
  rwa [triple_rot_third_first a b c]

/-- Adjacency `u_i — v_i` from `{∞_1, u_i, v_i}` when `∞_1 ∈ X`. -/
private lemma adj_zero_one_of_inftyOne_mem {n : ℕ} [NeZero (n / 3)] (h2 : n % 3 = 2)
    {X : Finset (ConstrVert n)} (h1 : inftyOneVert h2 ∈ X) {i : ZMod (n / 3)}
    (hu : partEmb n 0 i ∉ X) (hv : partEmb n 1 i ∉ X) :
    (linkGraph (constrGround n) (constrTriples n) X).Adj
      (sdiffVert (partEmb n 0 i) hu) (sdiffVert (partEmb n 1 i) hv) :=
  adj_of_blue_first (by simp) h1 hu hv (blue_triple_inftyOne_zero_one_mem h2 i)

/-- Adjacency `∞_1 — v_i` from `{∞_1, u_i, v_i}` when `u_i ∈ X`. -/
private lemma adj_inftyOne_one_of_zero_mem {n : ℕ} [NeZero (n / 3)] (h2 : n % 3 = 2)
    {X : Finset (ConstrVert n)} {i : ZMod (n / 3)} (hu : partEmb n 0 i ∈ X)
    (h1 : inftyOneVert h2 ∉ X) (hv : partEmb n 1 i ∉ X) :
    (linkGraph (constrGround n) (constrTriples n) X).Adj
      (sdiffVert (inftyOneVert h2) h1) (sdiffVert (partEmb n 1 i) hv) :=
  adj_of_blue_second (inftyOneVert_ne_partEmb h2 1 i) hu h1 hv
    (blue_triple_inftyOne_zero_one_mem h2 i)

/-- Adjacency `∞_1 — u_i` from `{∞_1, u_i, v_i}` when `v_i ∈ X`. -/
private lemma adj_inftyOne_zero_of_one_mem {n : ℕ} [NeZero (n / 3)] (h2 : n % 3 = 2)
    {X : Finset (ConstrVert n)} {i : ZMod (n / 3)} (hv : partEmb n 1 i ∈ X)
    (h1 : inftyOneVert h2 ∉ X) (hu : partEmb n 0 i ∉ X) :
    (linkGraph (constrGround n) (constrTriples n) X).Adj
      (sdiffVert (inftyOneVert h2) h1) (sdiffVert (partEmb n 0 i) hu) :=
  adj_of_blue_third (inftyOneVert_ne_partEmb h2 0 i) hv h1 hu
    (blue_triple_inftyOne_zero_one_mem h2 i)

/-- Adjacency `v_i — w_i` from `{∞_1, v_i, w_i}` when `∞_1 ∈ X`. -/
private lemma adj_one_two_of_inftyOne_mem {n : ℕ} [NeZero (n / 3)] (h2 : n % 3 = 2)
    {X : Finset (ConstrVert n)} (h1 : inftyOneVert h2 ∈ X) {i : ZMod (n / 3)}
    (hv : partEmb n 1 i ∉ X) (hw : partEmb n 2 i ∉ X) :
    (linkGraph (constrGround n) (constrTriples n) X).Adj
      (sdiffVert (partEmb n 1 i) hv) (sdiffVert (partEmb n 2 i) hw) :=
  adj_of_blue_first (by simp) h1 hv hw (blue_triple_inftyOne_one_two_mem h2 i)

/-- Adjacency `∞_1 — w_i` from `{∞_1, v_i, w_i}` when `v_i ∈ X`. -/
private lemma adj_inftyOne_two_of_one_mem {n : ℕ} [NeZero (n / 3)] (h2 : n % 3 = 2)
    {X : Finset (ConstrVert n)} {i : ZMod (n / 3)} (hv : partEmb n 1 i ∈ X)
    (h1 : inftyOneVert h2 ∉ X) (hw : partEmb n 2 i ∉ X) :
    (linkGraph (constrGround n) (constrTriples n) X).Adj
      (sdiffVert (inftyOneVert h2) h1) (sdiffVert (partEmb n 2 i) hw) :=
  adj_of_blue_second (inftyOneVert_ne_partEmb h2 2 i) hv h1 hw
    (blue_triple_inftyOne_one_two_mem h2 i)

/-- Adjacency `∞_1 — v_i` from `{∞_1, v_i, w_i}` when `w_i ∈ X`. -/
private lemma adj_inftyOne_one_of_two_mem {n : ℕ} [NeZero (n / 3)] (h2 : n % 3 = 2)
    {X : Finset (ConstrVert n)} {i : ZMod (n / 3)} (hw : partEmb n 2 i ∈ X)
    (h1 : inftyOneVert h2 ∉ X) (hv : partEmb n 1 i ∉ X) :
    (linkGraph (constrGround n) (constrTriples n) X).Adj
      (sdiffVert (inftyOneVert h2) h1) (sdiffVert (partEmb n 1 i) hv) :=
  adj_of_blue_third (inftyOneVert_ne_partEmb h2 1 i) hw h1 hv
    (blue_triple_inftyOne_one_two_mem h2 i)

/-- Adjacency `w_i — u_{i+1}` from `{∞_2, w_i, u_{i+1}}` when `∞_2 ∈ X`. -/
private lemma adj_two_zero_succ_of_inftyTwo_mem {n : ℕ} [NeZero (n / 3)] (h2 : n % 3 = 2)
    {X : Finset (ConstrVert n)} (h2' : inftyTwoVert h2 ∈ X) {i : ZMod (n / 3)}
    (hw : partEmb n 2 i ∉ X) (hu : partEmb n 0 (i + 1) ∉ X) :
    (linkGraph (constrGround n) (constrTriples n) X).Adj
      (sdiffVert (partEmb n 2 i) hw) (sdiffVert (partEmb n 0 (i + 1)) hu) :=
  adj_of_blue_first (by simp) h2' hw hu (blue_triple_inftyTwo_two_zero_mem h2 i)

/-- Adjacency `∞_2 — u_{i+1}` from `{∞_2, w_i, u_{i+1}}` when `w_i ∈ X`. -/
private lemma adj_inftyTwo_zero_succ_of_two_mem {n : ℕ} [NeZero (n / 3)] (h2 : n % 3 = 2)
    {X : Finset (ConstrVert n)} {i : ZMod (n / 3)} (hw : partEmb n 2 i ∈ X)
    (h2' : inftyTwoVert h2 ∉ X) (hu : partEmb n 0 (i + 1) ∉ X) :
    (linkGraph (constrGround n) (constrTriples n) X).Adj
      (sdiffVert (inftyTwoVert h2) h2') (sdiffVert (partEmb n 0 (i + 1)) hu) :=
  adj_of_blue_second (inftyTwoVert_ne_partEmb h2 0 (i + 1)) hw h2' hu
    (blue_triple_inftyTwo_two_zero_mem h2 i)

/-- Adjacency `∞_2 — w_i` from `{∞_2, w_i, u_{i+1}}` when `u_{i+1} ∈ X`. -/
private lemma adj_inftyTwo_two_of_zero_succ_mem {n : ℕ} [NeZero (n / 3)] (h2 : n % 3 = 2)
    {X : Finset (ConstrVert n)} {i : ZMod (n / 3)} (hu : partEmb n 0 (i + 1) ∈ X)
    (h2' : inftyTwoVert h2 ∉ X) (hw : partEmb n 2 i ∉ X) :
    (linkGraph (constrGround n) (constrTriples n) X).Adj
      (sdiffVert (inftyTwoVert h2) h2') (sdiffVert (partEmb n 2 i) hw) :=
  adj_of_blue_third (inftyTwoVert_ne_partEmb h2 2 i) hu h2' hw
    (blue_triple_inftyTwo_two_zero_mem h2 i)

/-- Adjacency `u_i — v_{i+1}` from `{∞_2, u_i, v_{i+1}}` when `∞_2 ∈ X`. -/
private lemma adj_zero_one_succ_of_inftyTwo_mem {n : ℕ} [NeZero (n / 3)] (h2 : n % 3 = 2)
    {X : Finset (ConstrVert n)} (h2' : inftyTwoVert h2 ∈ X) {i : ZMod (n / 3)}
    (hu : partEmb n 0 i ∉ X) (hv : partEmb n 1 (i + 1) ∉ X) :
    (linkGraph (constrGround n) (constrTriples n) X).Adj
      (sdiffVert (partEmb n 0 i) hu) (sdiffVert (partEmb n 1 (i + 1)) hv) :=
  adj_of_blue_first (by simp) h2' hu hv (blue_triple_inftyTwo_zero_one_mem h2 i)

/-- Adjacency `∞_2 — v_{i+1}` from `{∞_2, u_i, v_{i+1}}` when `u_i ∈ X`. -/
private lemma adj_inftyTwo_one_succ_of_zero_mem {n : ℕ} [NeZero (n / 3)] (h2 : n % 3 = 2)
    {X : Finset (ConstrVert n)} {i : ZMod (n / 3)} (hu : partEmb n 0 i ∈ X)
    (h2' : inftyTwoVert h2 ∉ X) (hv : partEmb n 1 (i + 1) ∉ X) :
    (linkGraph (constrGround n) (constrTriples n) X).Adj
      (sdiffVert (inftyTwoVert h2) h2') (sdiffVert (partEmb n 1 (i + 1)) hv) :=
  adj_of_blue_second (inftyTwoVert_ne_partEmb h2 1 (i + 1)) hu h2' hv
    (blue_triple_inftyTwo_zero_one_mem h2 i)

/-- Adjacency `∞_2 — u_i` from `{∞_2, u_i, v_{i+1}}` when `v_{i+1} ∈ X`. -/
private lemma adj_inftyTwo_zero_of_one_succ_mem {n : ℕ} [NeZero (n / 3)] (h2 : n % 3 = 2)
    {X : Finset (ConstrVert n)} {i : ZMod (n / 3)} (hv : partEmb n 1 (i + 1) ∈ X)
    (h2' : inftyTwoVert h2 ∉ X) (hu : partEmb n 0 i ∉ X) :
    (linkGraph (constrGround n) (constrTriples n) X).Adj
      (sdiffVert (inftyTwoVert h2) h2') (sdiffVert (partEmb n 0 i) hu) :=
  adj_of_blue_third (inftyTwoVert_ne_partEmb h2 0 i) hv h2' hu
    (blue_triple_inftyTwo_zero_one_mem h2 i)

/-- Adjacency `∞_2 — w_i` from `{∞_1, ∞_2, w_i}` when `∞_1 ∈ X`. -/
private lemma adj_inftyTwo_two_of_inftyOne_mem {n : ℕ} [NeZero (n / 3)] (h2 : n % 3 = 2)
    {X : Finset (ConstrVert n)} (h1 : inftyOneVert h2 ∈ X) {i : ZMod (n / 3)}
    (h2' : inftyTwoVert h2 ∉ X) (hw : partEmb n 2 i ∉ X) :
    (linkGraph (constrGround n) (constrTriples n) X).Adj
      (sdiffVert (inftyTwoVert h2) h2') (sdiffVert (partEmb n 2 i) hw) :=
  adj_of_blue_first (inftyTwoVert_ne_partEmb h2 2 i) h1 h2' hw
    (blue_triple_inftyOne_inftyTwo_two_mem h2 i)

/-- Adjacency `∞_1 — w_i` from `{∞_1, ∞_2, w_i}` when `∞_2 ∈ X`. -/
private lemma adj_inftyOne_two_of_inftyTwo_mem {n : ℕ} [NeZero (n / 3)] (h2 : n % 3 = 2)
    {X : Finset (ConstrVert n)} (h2' : inftyTwoVert h2 ∈ X) {i : ZMod (n / 3)}
    (h1 : inftyOneVert h2 ∉ X) (hw : partEmb n 2 i ∉ X) :
    (linkGraph (constrGround n) (constrTriples n) X).Adj
      (sdiffVert (inftyOneVert h2) h1) (sdiffVert (partEmb n 2 i) hw) :=
  adj_of_blue_second (inftyOneVert_ne_partEmb h2 2 i) h2' h1 hw
    (blue_triple_inftyOne_inftyTwo_two_mem h2 i)

/-- Adjacency `∞_1 — ∞_2` from `{∞_1, ∞_2, w_i}` when `w_i ∈ X`. -/
private lemma adj_inftyOne_inftyTwo_of_two_mem {n : ℕ} [NeZero (n / 3)] (h2 : n % 3 = 2)
    {X : Finset (ConstrVert n)} {i : ZMod (n / 3)} (hw : partEmb n 2 i ∈ X)
    (h1 : inftyOneVert h2 ∉ X) (h2' : inftyTwoVert h2 ∉ X) :
    (linkGraph (constrGround n) (constrTriples n) X).Adj
      (sdiffVert (inftyOneVert h2) h1) (sdiffVert (inftyTwoVert h2) h2') :=
  adj_of_blue_third (inftyOneVert_ne_inftyTwoVert h2) hw h1 h2'
    (blue_triple_inftyOne_inftyTwo_two_mem h2 i)

end CoreAndBlueHelpers

/-! ### Extra-vertex adjacency lemmas and empty-set counterexample -/

section ExtraVertexAdjacency

private lemma three_le_of_not_coreGround_subset {n : ℕ} {X : Finset (ConstrVert n)}
    (hnot_sub : ¬ coreGround n ⊆ X) : 3 ≤ n := by
  by_contra hlt
  have hcard : (coreGround n).card = 0 := by
    rw [card_coreGround]
    omega
  rw [Finset.card_eq_zero.1 hcard] at hnot_sub
  exact hnot_sub (Finset.empty_subset X)

private lemma exists_zmod_step_of_exists_and_not {k : ℕ} [NeZero k] (P : ZMod k → Prop)
    (hyes : ∃ i, P i) (hno : ∃ i, ¬ P i) :
    ∃ i₀ : ZMod k, P i₀ ∧ ¬ P (i₀ + 1) := by
  by_contra! hall
  obtain ⟨i₁, hi₁⟩ := hyes
  obtain ⟨i₂, hi₂⟩ := hno
  have hnat : ∀ m : ℕ, P (i₁ + (m : ZMod k)) := by
    intro m
    induction m with
    | zero => simpa using hi₁
    | succ m ih =>
      have heq : i₁ + ((m + 1 : ℕ) : ZMod k) = (i₁ + (m : ZMod k)) + 1 := by push_cast; ring
      rw [heq]
      exact hall _ ih
  have h := hnat (i₂ - i₁).val
  rw [ZMod.natCast_zmod_val, add_sub_cancel] at h
  exact hi₂ h

private lemma partEmb_mem_coreGround_sdiff {n : ℕ} [NeZero (n / 3)] {X : Finset (ConstrVert n)}
    (c : Fin 3) (i : ZMod (n / 3)) (hnot : partEmb n c i ∉ X) :
    partEmb n c i ∈ coreGround n \ X :=
  Finset.mem_sdiff.2 ⟨partEmb_mem_coreGround n c i, hnot⟩

/-- When `n % 3 = 2`, neither `∞_1` nor `∞_2` belongs to `X`, `coreGround n ∩ X` is nonempty, and
`¬ coreGround n ⊆ X`, if `∞_1` (respectively `∞_2`) has no neighbor in `coreGround n \ X` in
`linkGraph (constrGround n) (constrTriples n) X`, then `∞_2` (respectively `∞_1`) is adjacent to
some vertex of `coreGround n \ X` and `{∞_1, ∞_2}` is an edge. -/
theorem inftyOne_inftyTwo_adj {n : ℕ} (h2 : n % 3 = 2) {X : Finset (ConstrVert n)}
    (h1_not : inftyOneVert h2 ∉ X) (h2_not : inftyTwoVert h2 ∉ X)
    (hne : (coreGround n ∩ X).Nonempty) (hnot_sub : ¬ coreGround n ⊆ X) :
    let G := linkGraph (constrGround n) (constrTriples n) X
    let v₁ : ↥(constrGround n \ X) :=
      ⟨inftyOneVert h2, Finset.mem_sdiff.2 ⟨inftyOneVert_mem_constrGround h2, h1_not⟩⟩
    let v₂ : ↥(constrGround n \ X) :=
      ⟨inftyTwoVert h2, Finset.mem_sdiff.2 ⟨inftyTwoVert_mem_constrGround h2, h2_not⟩⟩
    ((∀ a (ha : a ∈ coreGround n \ X),
        ¬ G.Adj v₁ ⟨a, coreGround_sdiff_subset_constrGround_sdiff n X ha⟩) →
      (∃ a, ∃ ha : a ∈ coreGround n \ X,
        G.Adj v₂ ⟨a, coreGround_sdiff_subset_constrGround_sdiff n X ha⟩) ∧ G.Adj v₁ v₂) ∧
    ((∀ a (ha : a ∈ coreGround n \ X),
        ¬ G.Adj v₂ ⟨a, coreGround_sdiff_subset_constrGround_sdiff n X ha⟩) →
      (∃ a, ∃ ha : a ∈ coreGround n \ X,
        G.Adj v₁ ⟨a, coreGround_sdiff_subset_constrGround_sdiff n X ha⟩) ∧ G.Adj v₁ v₂) := by
  intro G v₁ v₂
  have h3 : 3 ≤ n := three_le_of_not_coreGround_subset hnot_sub
  have : NeZero (n / 3) := ⟨by omega⟩
  obtain ⟨x_in, hx_in⟩ := hne
  obtain ⟨hx_in_core, hx_in_X⟩ := Finset.mem_inter.1 hx_in
  obtain ⟨c_in, j_in, rfl⟩ := mem_coreGround_iff_exists_partEmb.1 hx_in_core
  obtain ⟨x_out, hx_out⟩ := Finset.sdiff_nonempty.2 hnot_sub
  obtain ⟨hx_out_core, hx_out_notX⟩ := Finset.mem_sdiff.1 hx_out
  obtain ⟨c_out, j_out, rfl⟩ := mem_coreGround_iff_exists_partEmb.1 hx_out_core
  constructor
  · intro hno₁
    have h01 : ∀ i : ZMod (n / 3), partEmb n 0 i ∈ X ↔ partEmb n 1 i ∈ X := fun i ↦ by
      constructor
      · intro h0
        by_contra h1
        exact hno₁ _ (partEmb_mem_coreGround_sdiff 1 i h1)
          (adj_inftyOne_one_of_zero_mem h2 h0 h1_not h1)
      · intro h1
        by_contra h0
        exact hno₁ _ (partEmb_mem_coreGround_sdiff 0 i h0)
          (adj_inftyOne_zero_of_one_mem h2 h1 h1_not h0)
    have h12 : ∀ i : ZMod (n / 3), partEmb n 1 i ∈ X ↔ partEmb n 2 i ∈ X := fun i ↦ by
      constructor
      · intro h1
        by_contra h2'
        exact hno₁ _ (partEmb_mem_coreGround_sdiff 2 i h2')
          (adj_inftyOne_two_of_one_mem h2 h1 h1_not h2')
      · intro h2'
        by_contra h1
        exact hno₁ _ (partEmb_mem_coreGround_sdiff 1 i h1)
          (adj_inftyOne_one_of_two_mem h2 h2' h1_not h1)
    have hall_c : ∀ (c : Fin 3) (i : ZMod (n / 3)),
        partEmb n c i ∈ X ↔ partEmb n 0 i ∈ X := fun c i ↦ by
      fin_cases c
      · exact Iff.rfl
      · exact (h01 i).symm
      · exact ((h01 i).trans (h12 i)).symm
    obtain ⟨i₀, hi₀, hni₀_succ⟩ := exists_zmod_step_of_exists_and_not
      (fun i ↦ partEmb n 0 i ∈ X)
      ⟨j_in, (hall_c c_in j_in).1 hx_in_X⟩
      ⟨j_out, fun h0 ↦ hx_out_notX ((hall_c c_out j_out).2 h0)⟩
    have hw_in : partEmb n 2 i₀ ∈ X := (hall_c 2 i₀).2 hi₀
    exact ⟨⟨partEmb n 0 (i₀ + 1), partEmb_mem_coreGround_sdiff 0 (i₀ + 1) hni₀_succ,
      adj_inftyTwo_zero_succ_of_two_mem h2 hw_in h2_not hni₀_succ⟩,
      adj_inftyOne_inftyTwo_of_two_mem h2 hw_in h1_not h2_not⟩
  · intro hno₂
    have h20 : ∀ i : ZMod (n / 3), partEmb n 2 i ∈ X ↔ partEmb n 0 (i + 1) ∈ X := fun i ↦ by
      constructor
      · intro hw
        by_contra hu
        exact hno₂ _ (partEmb_mem_coreGround_sdiff 0 (i + 1) hu)
          (adj_inftyTwo_zero_succ_of_two_mem h2 hw h2_not hu)
      · intro hu
        by_contra hw
        exact hno₂ _ (partEmb_mem_coreGround_sdiff 2 i hw)
          (adj_inftyTwo_two_of_zero_succ_mem h2 hu h2_not hw)
    have h01_shift : ∀ i : ZMod (n / 3),
        partEmb n 0 i ∈ X ↔ partEmb n 1 (i + 1) ∈ X := fun i ↦ by
      constructor
      · intro hu
        by_contra hv
        exact hno₂ _ (partEmb_mem_coreGround_sdiff 1 (i + 1) hv)
          (adj_inftyTwo_one_succ_of_zero_mem h2 hu h2_not hv)
      · intro hv
        by_contra hu
        exact hno₂ _ (partEmb_mem_coreGround_sdiff 0 i hu)
          (adj_inftyTwo_zero_of_one_succ_mem h2 hv h2_not hu)
    let P : ZMod (n / 3) → Prop := fun i ↦ partEmb n 2 i ∈ X
    have hP0 : ∀ j : ZMod (n / 3), partEmb n 0 j ∈ X ↔ P (j - 1) := fun j ↦ by
      have h := (h20 (j - 1)).symm
      rwa [sub_add_cancel] at h
    have hP1 : ∀ j : ZMod (n / 3), partEmb n 1 j ∈ X ↔ P (j - 2) := fun j ↦ by
      have h := (h01_shift (j - 1)).symm
      rw [sub_add_cancel] at h
      have h' := h.trans (hP0 (j - 1))
      have hsub : j - 1 - 1 = j - 2 := by ring
      rwa [hsub] at h'
    have hyes : ∃ i, P i := by
      fin_cases c_in
      · exact ⟨j_in - 1, (hP0 j_in).1 hx_in_X⟩
      · exact ⟨j_in - 2, (hP1 j_in).1 hx_in_X⟩
      · exact ⟨j_in, hx_in_X⟩
    have hno : ∃ i, ¬ P i := by
      fin_cases c_out
      · exact ⟨j_out - 1, fun hP ↦ hx_out_notX ((hP0 j_out).2 hP)⟩
      · exact ⟨j_out - 2, fun hP ↦ hx_out_notX ((hP1 j_out).2 hP)⟩
      · exact ⟨j_out, hx_out_notX⟩
    obtain ⟨i₀, hi₀, hni₀_succ⟩ := exists_zmod_step_of_exists_and_not P hyes hno
    have hv_in : partEmb n 1 (i₀ + 2) ∈ X := by
      refine (hP1 (i₀ + 2)).2 ?_
      have hsub : i₀ + 2 - 2 = i₀ := by ring
      rwa [hsub]
    have hu_out : partEmb n 0 (i₀ + 2) ∉ X := by
      intro hu
      have hP_mem := (hP0 (i₀ + 2)).1 hu
      have hsub : i₀ + 2 - 1 = i₀ + 1 := by ring
      rw [hsub] at hP_mem
      exact hni₀_succ hP_mem
    exact ⟨⟨partEmb n 0 (i₀ + 2), partEmb_mem_coreGround_sdiff 0 (i₀ + 2) hu_out,
      adj_inftyOne_zero_of_one_mem h2 hv_in h1_not hu_out⟩,
      adj_inftyOne_inftyTwo_of_two_mem h2 hi₀ h1_not h2_not⟩

/-- Specialization of `inftyOne_inftyTwo_adj` to nonempty proper subsets `X ⊂ coreGround n`, where
`∞_1 ∉ X` and `∞_2 ∉ X` hold automatically. -/
theorem inftyOne_inftyTwo_adj_of_ssubset_coreGround {n : ℕ} (h2 : n % 3 = 2)
    {X : Finset (ConstrVert n)} (hX_ne : X.Nonempty) (hX_ssub : X ⊂ coreGround n) :
    let G := linkGraph (constrGround n) (constrTriples n) X
    let h1_not : inftyOneVert h2 ∉ X :=
      fun h1 ↦ inftyOneVert_notMem_coreGround h2 (hX_ssub.subset h1)
    let h2_not : inftyTwoVert h2 ∉ X :=
      fun h2' ↦ inftyTwoVert_notMem_coreGround h2 (hX_ssub.subset h2')
    let v₁ : ↥(constrGround n \ X) :=
      ⟨inftyOneVert h2, Finset.mem_sdiff.2 ⟨inftyOneVert_mem_constrGround h2, h1_not⟩⟩
    let v₂ : ↥(constrGround n \ X) :=
      ⟨inftyTwoVert h2, Finset.mem_sdiff.2 ⟨inftyTwoVert_mem_constrGround h2, h2_not⟩⟩
    ((∀ a (ha : a ∈ coreGround n \ X),
        ¬ G.Adj v₁ ⟨a, coreGround_sdiff_subset_constrGround_sdiff n X ha⟩) →
      (∃ a, ∃ ha : a ∈ coreGround n \ X,
        G.Adj v₂ ⟨a, coreGround_sdiff_subset_constrGround_sdiff n X ha⟩) ∧ G.Adj v₁ v₂) ∧
    ((∀ a (ha : a ∈ coreGround n \ X),
        ¬ G.Adj v₂ ⟨a, coreGround_sdiff_subset_constrGround_sdiff n X ha⟩) →
      (∃ a, ∃ ha : a ∈ coreGround n \ X,
        G.Adj v₁ ⟨a, coreGround_sdiff_subset_constrGround_sdiff n X ha⟩) ∧ G.Adj v₁ v₂) := by
  intro G h1_not h2_not
  have hne : (coreGround n ∩ X).Nonempty := by
    rwa [Finset.inter_eq_right.2 hX_ssub.subset]
  exact inftyOne_inftyTwo_adj h2 h1_not h2_not hne hX_ssub.not_ge

/-- Under the hypotheses of `inftyOne_inftyTwo_adj`, at least one of `∞_1, ∞_2` is adjacent to a
vertex of `coreGround n \ X` in `linkGraph (constrGround n) (constrTriples n) X`. -/
theorem exists_core_adj_inftyOne_or_inftyTwo {n : ℕ} (h2 : n % 3 = 2) {X : Finset (ConstrVert n)}
    (h1_not : inftyOneVert h2 ∉ X) (h2_not : inftyTwoVert h2 ∉ X)
    (hne : (coreGround n ∩ X).Nonempty) (hnot_sub : ¬ coreGround n ⊆ X) :
    let G := linkGraph (constrGround n) (constrTriples n) X
    let v₁ : ↥(constrGround n \ X) :=
      ⟨inftyOneVert h2, Finset.mem_sdiff.2 ⟨inftyOneVert_mem_constrGround h2, h1_not⟩⟩
    let v₂ : ↥(constrGround n \ X) :=
      ⟨inftyTwoVert h2, Finset.mem_sdiff.2 ⟨inftyTwoVert_mem_constrGround h2, h2_not⟩⟩
    (∃ a, ∃ ha : a ∈ coreGround n \ X,
      G.Adj v₁ ⟨a, coreGround_sdiff_subset_constrGround_sdiff n X ha⟩) ∨
    (∃ a, ∃ ha : a ∈ coreGround n \ X,
      G.Adj v₂ ⟨a, coreGround_sdiff_subset_constrGround_sdiff n X ha⟩) := by
  intro G v₁ v₂
  by_cases hex₁ : ∃ a, ∃ ha : a ∈ coreGround n \ X,
      G.Adj v₁ ⟨a, coreGround_sdiff_subset_constrGround_sdiff n X ha⟩
  · exact Or.inl hex₁
  · push Not at hex₁
    exact Or.inr ((inftyOne_inftyTwo_adj h2 h1_not h2_not hne hnot_sub).1 hex₁).1

/-- When `n % 3 = 2`, `∞_1 ∈ X`, `∞_2 ∉ X`, and `¬ coreGround n ⊆ X`, `∞_2` is adjacent in
`linkGraph (constrGround n) (constrTriples n) X` to some vertex of `coreGround n \ X`. -/
theorem exists_core_adj_inftyTwo_of_inftyOne_mem {n : ℕ} (h2 : n % 3 = 2)
    {X : Finset (ConstrVert n)} (h1_mem : inftyOneVert h2 ∈ X) (h2_not : inftyTwoVert h2 ∉ X)
    (hnot_sub : ¬ coreGround n ⊆ X) :
    let G := linkGraph (constrGround n) (constrTriples n) X
    let v₂ : ↥(constrGround n \ X) :=
      ⟨inftyTwoVert h2, Finset.mem_sdiff.2 ⟨inftyTwoVert_mem_constrGround h2, h2_not⟩⟩
    ∃ a, ∃ ha : a ∈ coreGround n \ X,
      G.Adj v₂ ⟨a, coreGround_sdiff_subset_constrGround_sdiff n X ha⟩ := by
  intro G v₂
  have h3 : 3 ≤ n := three_le_of_not_coreGround_subset hnot_sub
  have : NeZero (n / 3) := ⟨by omega⟩
  by_cases hA2 : partSet n 2 ⊆ X
  · by_cases hA0 : partSet n 0 ⊆ X
    · have hnotA1 : ¬ partSet n 1 ⊆ X := fun hA1 ↦ hnot_sub (by
        rw [coreGround_def]
        exact Finset.union_subset (Finset.union_subset hA0 hA1) hA2)
      obtain ⟨v, hv⟩ := Finset.sdiff_nonempty.2 hnotA1
      obtain ⟨hv1, hv_notX⟩ := Finset.mem_sdiff.1 hv
      obtain ⟨j, rfl⟩ := mem_partSet_iff_exists_partEmb.1 hv1
      have hu_in : partEmb n 0 (j - 1) ∈ X := hA0 (partEmb_mem_partSet_iff.2 rfl)
      have hv_not' : partEmb n 1 (j - 1 + 1) ∉ X := by rwa [sub_add_cancel]
      exact ⟨partEmb n 1 (j - 1 + 1), partEmb_mem_coreGround_sdiff 1 (j - 1 + 1) hv_not',
        adj_inftyTwo_one_succ_of_zero_mem h2 hu_in h2_not hv_not'⟩
    · obtain ⟨u, hu⟩ := Finset.sdiff_nonempty.2 hA0
      obtain ⟨hu0, hu_notX⟩ := Finset.mem_sdiff.1 hu
      obtain ⟨j, rfl⟩ := mem_partSet_iff_exists_partEmb.1 hu0
      have hw_in : partEmb n 2 (j - 1) ∈ X := hA2 (partEmb_mem_partSet_iff.2 rfl)
      have hu_not' : partEmb n 0 (j - 1 + 1) ∉ X := by rwa [sub_add_cancel]
      exact ⟨partEmb n 0 (j - 1 + 1), partEmb_mem_coreGround_sdiff 0 (j - 1 + 1) hu_not',
        adj_inftyTwo_zero_succ_of_two_mem h2 hw_in h2_not hu_not'⟩
  · obtain ⟨w, hw⟩ := Finset.sdiff_nonempty.2 hA2
    obtain ⟨hw2, hw_notX⟩ := Finset.mem_sdiff.1 hw
    obtain ⟨i, rfl⟩ := mem_partSet_iff_exists_partEmb.1 hw2
    exact ⟨partEmb n 2 i, partEmb_mem_coreGround_sdiff 2 i hw_notX,
      adj_inftyTwo_two_of_inftyOne_mem h2 h1_mem h2_not hw_notX⟩

/-- When `n % 3 = 2`, `∞_2 ∈ X`, `∞_1 ∉ X`, and `¬ coreGround n ⊆ X`, `∞_1` is adjacent in
`linkGraph (constrGround n) (constrTriples n) X` to some vertex of `coreGround n \ X`. -/
theorem exists_core_adj_inftyOne_of_inftyTwo_mem {n : ℕ} (h2 : n % 3 = 2)
    {X : Finset (ConstrVert n)} (h2_mem : inftyTwoVert h2 ∈ X) (h1_not : inftyOneVert h2 ∉ X)
    (hnot_sub : ¬ coreGround n ⊆ X) :
    let G := linkGraph (constrGround n) (constrTriples n) X
    let v₁ : ↥(constrGround n \ X) :=
      ⟨inftyOneVert h2, Finset.mem_sdiff.2 ⟨inftyOneVert_mem_constrGround h2, h1_not⟩⟩
    ∃ a, ∃ ha : a ∈ coreGround n \ X,
      G.Adj v₁ ⟨a, coreGround_sdiff_subset_constrGround_sdiff n X ha⟩ := by
  intro G v₁
  have h3 : 3 ≤ n := three_le_of_not_coreGround_subset hnot_sub
  have : NeZero (n / 3) := ⟨by omega⟩
  by_cases hA2 : partSet n 2 ⊆ X
  · by_cases hA1 : partSet n 1 ⊆ X
    · have hnotA0 : ¬ partSet n 0 ⊆ X := fun hA0 ↦ hnot_sub (by
        rw [coreGround_def]
        exact Finset.union_subset (Finset.union_subset hA0 hA1) hA2)
      obtain ⟨u, hu⟩ := Finset.sdiff_nonempty.2 hnotA0
      obtain ⟨hu0, hu_notX⟩ := Finset.mem_sdiff.1 hu
      obtain ⟨i, rfl⟩ := mem_partSet_iff_exists_partEmb.1 hu0
      have hv_in : partEmb n 1 i ∈ X := hA1 (partEmb_mem_partSet_iff.2 rfl)
      exact ⟨partEmb n 0 i, partEmb_mem_coreGround_sdiff 0 i hu_notX,
        adj_inftyOne_zero_of_one_mem h2 hv_in h1_not hu_notX⟩
    · obtain ⟨v, hv⟩ := Finset.sdiff_nonempty.2 hA1
      obtain ⟨hv1, hv_notX⟩ := Finset.mem_sdiff.1 hv
      obtain ⟨i, rfl⟩ := mem_partSet_iff_exists_partEmb.1 hv1
      have hw_in : partEmb n 2 i ∈ X := hA2 (partEmb_mem_partSet_iff.2 rfl)
      exact ⟨partEmb n 1 i, partEmb_mem_coreGround_sdiff 1 i hv_notX,
        adj_inftyOne_one_of_two_mem h2 hw_in h1_not hv_notX⟩
  · obtain ⟨w, hw⟩ := Finset.sdiff_nonempty.2 hA2
    obtain ⟨hw2, hw_notX⟩ := Finset.mem_sdiff.1 hw
    obtain ⟨i, rfl⟩ := mem_partSet_iff_exists_partEmb.1 hw2
    exact ⟨partEmb n 2 i, partEmb_mem_coreGround_sdiff 2 i hw_notX,
      adj_inftyOne_two_of_inftyTwo_mem h2 h2_mem h1_not hw_notX⟩

/-- Gluing principle for `n % 3 = 2`: whenever `coreGround n ∩ X` is nonempty, `¬ coreGround n ⊆ X`,
and all vertices of `coreGround n \ X` are mutually reachable inside the full link graph
`linkGraph (constrGround n) (constrTriples n) X`, the full link graph is connected (any extra
vertices `∞_1, ∞_2` outside `X` attach to `coreGround n \ X` in one or two blue steps). -/
theorem linkGraph_constrTriples_connected_of_core_preconnected {n : ℕ} (h2 : n % 3 = 2)
    {X : Finset (ConstrVert n)} (hne : (coreGround n ∩ X).Nonempty)
    (hnot_sub : ¬ coreGround n ⊆ X)
    (hcore : ∀ u w : ↥(coreGround n \ X),
      (linkGraph (constrGround n) (constrTriples n) X).Reachable
        (redGraphToConstrHom n X u) (redGraphToConstrHom n X w)) :
    (linkGraph (constrGround n) (constrTriples n) X).Connected := by
  let G := linkGraph (constrGround n) (constrTriples n) X
  obtain ⟨u₀, hu₀⟩ := Finset.sdiff_nonempty.2 hnot_sub
  let base : ↥(coreGround n \ X) := ⟨u₀, hu₀⟩
  have hreach_core : ∀ a (ha : a ∈ coreGround n \ X),
      G.Reachable ⟨a, coreGround_sdiff_subset_constrGround_sdiff n X ha⟩
        (redGraphToConstrHom n X base) := fun a ha ↦ by
    have heq : (⟨a, coreGround_sdiff_subset_constrGround_sdiff n X ha⟩ :
        ↥(constrGround n \ X)) = redGraphToConstrHom n X ⟨a, ha⟩ :=
      Subtype.ext (coe_redGraphToConstrHom_apply n X ⟨a, ha⟩).symm
    rw [heq]
    exact hcore ⟨a, ha⟩ base
  have hall : ∀ z : ↥(constrGround n \ X), G.Reachable z (redGraphToConstrHom n X base) := by
    intro ⟨z, hz⟩
    obtain ⟨_, hz_notX⟩ := Finset.mem_sdiff.1 hz
    by_cases hz_core : z ∈ coreGround n
    · exact hreach_core z (Finset.mem_sdiff.2 ⟨hz_core, hz_notX⟩)
    · rcases (notMem_coreGround_iff_of_mod_eq_two h2).1 hz_core with rfl | rfl
      · by_cases h2_mem : inftyTwoVert h2 ∈ X
        · obtain ⟨a, ha, hadj⟩ := exists_core_adj_inftyOne_of_inftyTwo_mem h2 h2_mem hz_notX
            hnot_sub
          exact hadj.reachable.trans (hreach_core a ha)
        · by_cases hex₁ : ∃ a, ∃ ha : a ∈ coreGround n \ X,
              G.Adj ⟨inftyOneVert h2, hz⟩
                ⟨a, coreGround_sdiff_subset_constrGround_sdiff n X ha⟩
          · obtain ⟨a, ha, hadj⟩ := hex₁
            exact hadj.reachable.trans (hreach_core a ha)
          · push Not at hex₁
            obtain ⟨⟨a, ha, hadj₂⟩, hadj₁₂⟩ :=
              (inftyOne_inftyTwo_adj h2 hz_notX h2_mem hne hnot_sub).1 hex₁
            exact hadj₁₂.reachable.trans (hadj₂.reachable.trans (hreach_core a ha))
      · by_cases h1_mem : inftyOneVert h2 ∈ X
        · obtain ⟨a, ha, hadj⟩ := exists_core_adj_inftyTwo_of_inftyOne_mem h2 h1_mem hz_notX
            hnot_sub
          exact hadj.reachable.trans (hreach_core a ha)
        · by_cases hex₂ : ∃ a, ∃ ha : a ∈ coreGround n \ X,
              G.Adj ⟨inftyTwoVert h2, hz⟩
                ⟨a, coreGround_sdiff_subset_constrGround_sdiff n X ha⟩
          · obtain ⟨a, ha, hadj⟩ := hex₂
            exact hadj.reachable.trans (hreach_core a ha)
          · push Not at hex₂
            obtain ⟨⟨a, ha, hadj₁⟩, hadj₁₂⟩ :=
              (inftyOne_inftyTwo_adj h2 h1_mem hz_notX hne hnot_sub).2 hex₂
            exact hadj₁₂.symm.reachable.trans (hadj₁.reachable.trans (hreach_core a ha))
  exact (SimpleGraph.connected_iff _).2
    ⟨fun x y ↦ (hall x).trans (hall y).symm, ⟨redGraphToConstrHom n X base⟩⟩

/-- When `n % 3 = 2`, `(coreGround n ∩ X).Nonempty`, `¬ coreGround n ⊆ X`, and `redGraph n X` is
connected, the full link graph `linkGraph (constrGround n) (constrTriples n) X` is connected. -/
theorem linkGraph_constrTriples_connected_of_redGraph_connected_mod_two {n : ℕ} (h2 : n % 3 = 2)
    {X : Finset (ConstrVert n)} (hne : (coreGround n ∩ X).Nonempty)
    (hnot_sub : ¬ coreGround n ⊆ X) (hred : (redGraph n X).Connected) :
    (linkGraph (constrGround n) (constrTriples n) X).Connected :=
  linkGraph_constrTriples_connected_of_core_preconnected h2 hne hnot_sub
    fun u w ↦ redGraph_reachable_to_constrTriples (hred.preconnected u w)

/-- Explicit `n = 5`, `X = ∅` counterexample showing that `X.Nonempty` cannot be omitted from
`inftyOne_inftyTwo_adj_of_ssubset_coreGround`: `∅ ⊂ coreGround 5`, neither `∞_1` nor `∞_2` is
adjacent to any vertex of `coreGround 5 \ ∅` in `linkGraph (constrGround 5) (constrTriples 5) ∅`,
and `{∞_1, ∞_2}` is not an edge. -/
theorem inftyonetwocon_counterexample_empty_set :
    let h2 : 5 % 3 = 2 := rfl
    let G := linkGraph (constrGround 5) (constrTriples 5) ∅
    let v₁ : ↥(constrGround 5 \ ∅) :=
      ⟨inftyOneVert h2,
        Finset.mem_sdiff.2 ⟨inftyOneVert_mem_constrGround h2, Finset.notMem_empty _⟩⟩
    let v₂ : ↥(constrGround 5 \ ∅) :=
      ⟨inftyTwoVert h2,
        Finset.mem_sdiff.2 ⟨inftyTwoVert_mem_constrGround h2, Finset.notMem_empty _⟩⟩
    ∅ ⊂ coreGround 5 ∧
      (∀ a (ha : a ∈ coreGround 5 \ ∅),
        ¬ G.Adj v₁ ⟨a, coreGround_sdiff_subset_constrGround_sdiff 5 ∅ ha⟩) ∧
      (∀ a (ha : a ∈ coreGround 5 \ ∅),
        ¬ G.Adj v₂ ⟨a, coreGround_sdiff_subset_constrGround_sdiff 5 ∅ ha⟩) ∧
      ¬ G.Adj v₁ v₂ := by
  intro h2 G v₁ v₂
  have hcard : 0 < (coreGround 5).card := by
    rw [card_coreGround]
    decide
  have hssub : ∅ ⊂ coreGround 5 :=
    Finset.ssubset_iff_subset_ne.2 ⟨Finset.empty_subset _, (Finset.card_pos.1 hcard).ne_empty.symm⟩
  have hbot : G = ⊥ := linkGraph_empty_right (constrGround 5) (constrTriples 5)
  refine ⟨hssub, fun a ha hadj ↦ ?_, fun a ha hadj ↦ ?_, fun hadj ↦ ?_⟩
  · rw [hbot] at hadj; exact hadj
  · rw [hbot] at hadj; exact hadj
  · rw [hbot] at hadj; exact hadj

end ExtraVertexAdjacency

/-! ### Remaining core configurations for `n % 3 = 2` -/

section RemainingCoreCases

private lemma notMem_of_inter_eq_empty {α : Type*} [DecidableEq α] {S X : Finset α}
    (h : S ∩ X = ∅) {v : α} (hv : v ∈ S) : v ∉ X :=
  fun hvX ↦ Finset.notMem_empty v (h ▸ Finset.mem_inter.2 ⟨hv, hvX⟩)

private lemma mem_partSet_cyclic_of_mem_coreGround {n : ℕ} {v : ConstrVert n}
    (hv : v ∈ coreGround n) (i : Fin 3) :
    v ∈ partSet n i ∨ v ∈ partSet n (i + 1) ∨ v ∈ partSet n (i + 2) := by
  rw [coreGround_def] at hv
  simp only [Finset.mem_union] at hv
  fin_cases i
  · rcases hv with (h0 | h1) | h2
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h2)
  · change v ∈ partSet n 1 ∨ v ∈ partSet n 2 ∨ v ∈ partSet n 0
    rcases hv with (h0 | h1) | h2
    · exact Or.inr (Or.inr h0)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
  · change v ∈ partSet n 2 ∨ v ∈ partSet n 0 ∨ v ∈ partSet n 1
    rcases hv with (h0 | h1) | h2
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr h1)
    · exact Or.inl h2

/-- When `partSet n c ∩ X = ∅` and `(partSet n (c + 1) ∩ X).Nonempty`, all vertices of `partSet n c`
are mutually reachable in `linkGraph (constrGround n) (constrTriples n) X` via red triples in
`bipHypergraph (partEmb n c) (partEmb n (c + 1))`. -/
private lemma partSet_reachable_in_constrLinkGraph_of_disjoint {n : ℕ} [NeZero (n / 3)]
    {c : Fin 3} {X : Finset (ConstrVert n)} (hcX : partSet n c ∩ X = ∅)
    (hc1X : (partSet n (c + 1) ∩ X).Nonempty) {i j : ZMod (n / 3)}
    (hi : partEmb n c i ∉ X) (hj : partEmb n c j ∉ X) :
    (linkGraph (constrGround n) (constrTriples n) X).Reachable
      (sdiffVert (partEmb n c i) hi) (sdiffVert (partEmb n c j) hj) := by
  let a := partEmb n c
  let b := partEmb n (c + 1)
  have hAX : Finset.univ.map a ∩ X = ∅ := by rwa [map_univ_partEmb]
  have hBX : (Finset.univ.map b ∩ X).Nonempty := by rwa [map_univ_partEmb]
  have hconn := bipHypergraph_induce_left_connected_of_disjoint hBX hAX
  have hui : a i ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X :=
    Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ (Finset.mem_map_of_mem a (Finset.mem_univ i)), hi⟩
  have huj : a j ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X :=
    Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ (Finset.mem_map_of_mem a (Finset.mem_univ j)), hj⟩
  have hr := bipHypergraph_reachable_of_induce_left_preconnected hconn.preconnected
    (y := ⟨a i, hui⟩) (z := ⟨a j, huj⟩)
    (Finset.mem_map_of_mem a (Finset.mem_univ i))
    (Finset.mem_map_of_mem a (Finset.mem_univ j))
  exact linkGraph_reachable_of_subset
    (fun _ _ ↦ mem_constrGround n _)
    ((bipHypergraph_partEmb_subset_redTriples n c).trans (redTriples_subset_constrTriples n))
    hui huj (sdiffVert (a i) hi).2 (sdiffVert (a j) hj).2 hr

/-- When `(partSet n c ∩ X).Nonempty`, `¬ partSet n c ⊆ X`, and `partSet n (c + 1) ∩ X = ∅`, all
vertices of `(partSet n c ∪ partSet n (c + 1)) \ X` are mutually reachable in
`linkGraph (constrGround n) (constrTriples n) X` via red triples. -/
private lemma union_partSet_reachable_in_constrLinkGraph_of_disjoint_right {n : ℕ} [NeZero (n / 3)]
    {c : Fin 3} {X : Finset (ConstrVert n)} (hcX : (partSet n c ∩ X).Nonempty)
    (hnc_sub : ¬ partSet n c ⊆ X) (hc1X : partSet n (c + 1) ∩ X = ∅)
    {u v : ConstrVert n} (hu : u ∈ (partSet n c ∪ partSet n (c + 1)) \ X)
    (hv : v ∈ (partSet n c ∪ partSet n (c + 1)) \ X) :
    (linkGraph (constrGround n) (constrTriples n) X).Reachable
      (sdiffVert u (Finset.mem_sdiff.1 hu).2) (sdiffVert v (Finset.mem_sdiff.1 hv).2) := by
  let a := partEmb n c
  let b := partEmb n (c + 1)
  have hAB : Disjoint (Finset.univ.map a) (Finset.univ.map b) := by
    rw [map_univ_partEmb, map_univ_partEmb]
    exact disjoint_partSet (by fin_cases c <;> decide)
  have hAX : (Finset.univ.map a ∩ X).Nonempty := by rwa [map_univ_partEmb]
  have hAnX : (Finset.univ.map a \ X).Nonempty := by
    rw [map_univ_partEmb]
    exact Finset.sdiff_nonempty.2 hnc_sub
  have hBX : Finset.univ.map b ∩ X = ∅ := by rwa [map_univ_partEmb]
  have hconn := bipHypergraph_connected_of_disjoint_right hAB hAX hAnX hBX
  have hu' : u ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X := by
    rwa [map_univ_partEmb, map_univ_partEmb]
  have hv' : v ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X := by
    rwa [map_univ_partEmb, map_univ_partEmb]
  exact linkGraph_reachable_of_subset
    (fun _ _ ↦ mem_constrGround n _)
    ((bipHypergraph_partEmb_subset_redTriples n c).trans (redTriples_subset_constrTriples n))
    hu' hv' _ _ (hconn.preconnected ⟨u, hu'⟩ ⟨v, hv'⟩)

/-- Helper for Case 1 (`A_i ⊆ X`, `A_{i+1} ∩ X = ∅`, `¬ A_{i+2} ⊆ X`) when every vertex of
`A_{i+1}` and every vertex of `A_{i+2} \ X` reaches a common hub in
`linkGraph (constrGround n) (constrTriples n) X`. -/
private lemma case1_connected_of_hub {n : ℕ} [NeZero (n / 3)] (h2 : n % 3 = 2) {i : Fin 3}
    {X : Finset (ConstrVert n)} (hi_sub : partSet n i ⊆ X)
    (hi1_disj : partSet n (i + 1) ∩ X = ∅) (hni2_sub : ¬ partSet n (i + 2) ⊆ X)
    (hub : ↥(constrGround n \ X))
    (hreach1 : ∀ (t : ZMod (n / 3)) (ht : partEmb n (i + 1) t ∉ X),
      (linkGraph (constrGround n) (constrTriples n) X).Reachable
        (sdiffVert (partEmb n (i + 1) t) ht) hub)
    (hreach2 : ∀ (t : ZMod (n / 3)) (ht : partEmb n (i + 2) t ∉ X),
      (linkGraph (constrGround n) (constrTriples n) X).Reachable
        (sdiffVert (partEmb n (i + 2) t) ht) hub) :
    (linkGraph (constrGround n) (constrTriples n) X).Connected := by
  have hne : (coreGround n ∩ X).Nonempty :=
    ⟨partEmb n i 0, Finset.mem_inter.2
      ⟨partEmb_mem_coreGround n i 0, hi_sub (partEmb_mem_partSet_iff.2 rfl)⟩⟩
  have hnot_sub : ¬ coreGround n ⊆ X :=
    fun hsub ↦ hni2_sub ((partSet_subset_coreGround n (i + 2)).trans hsub)
  have hto_hub : ∀ u : ↥(coreGround n \ X),
      (linkGraph (constrGround n) (constrTriples n) X).Reachable
        (redGraphToConstrHom n X u) hub := by
    intro ⟨u, hu⟩
    obtain ⟨hu_core, hu_notX⟩ := Finset.mem_sdiff.1 hu
    have hu_eq : redGraphToConstrHom n X ⟨u, hu⟩ = sdiffVert u hu_notX :=
      Subtype.ext (coe_redGraphToConstrHom_apply n X ⟨u, hu⟩)
    rw [hu_eq]
    rcases mem_partSet_cyclic_of_mem_coreGround hu_core i with hui | hui1 | hui2
    · exact absurd (hi_sub hui) hu_notX
    · obtain ⟨t, rfl⟩ := mem_partSet_iff_exists_partEmb.1 hui1
      exact hreach1 t (notMem_of_inter_eq_empty hi1_disj hui1)
    · obtain ⟨t, rfl⟩ := mem_partSet_iff_exists_partEmb.1 hui2
      exact hreach2 t hu_notX
  exact linkGraph_constrTriples_connected_of_core_preconnected h2 hne hnot_sub
    fun u w ↦ (hto_hub u).trans (hto_hub w).symm

/-- Helper for Case 1 (`A_i ⊆ X`, `A_{i+1} ∩ X = ∅`, `¬ A_{i+2} ⊆ X`) when a bijection
`φ : ZMod (n / 3) ≃ ZMod (n / 3)` induces a blue matching `partEmb n (i + 1) t —
partEmb n (i + 2) (φ t)` across all `t` with `partEmb n (i + 2) (φ t) ∉ X`. -/
private lemma case1_connected_of_matching {n : ℕ} [NeZero (n / 3)] (h2 : n % 3 = 2) {i : Fin 3}
    {X : Finset (ConstrVert n)} (hi_sub : partSet n i ⊆ X)
    (hi1_disj : partSet n (i + 1) ∩ X = ∅) (hni2_sub : ¬ partSet n (i + 2) ⊆ X)
    (φ : ZMod (n / 3) ≃ ZMod (n / 3))
    (hmatch : ∀ (t : ZMod (n / 3)) (h1 : partEmb n (i + 1) t ∉ X)
      (h2' : partEmb n (i + 2) (φ t) ∉ X),
      (linkGraph (constrGround n) (constrTriples n) X).Adj
        (sdiffVert (partEmb n (i + 1) t) h1) (sdiffVert (partEmb n (i + 2) (φ t)) h2')) :
    (linkGraph (constrGround n) (constrTriples n) X).Connected := by
  have hi1_not : ∀ t : ZMod (n / 3), partEmb n (i + 1) t ∉ X := fun t ↦
    notMem_of_inter_eq_empty hi1_disj (partEmb_mem_partSet_iff.2 rfl)
  by_cases hi2X : (partSet n (i + 2) ∩ X).Nonempty
  · have hsucc12 : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
    have hi11X : (partSet n (i + 1 + 1) ∩ X).Nonempty := by rwa [hsucc12]
    refine case1_connected_of_hub h2 hi_sub hi1_disj hni2_sub
      (sdiffVert (partEmb n (i + 1) 0) (hi1_not 0))
      (fun t ht ↦ partSet_reachable_in_constrLinkGraph_of_disjoint hi1_disj hi11X ht (hi1_not 0))
      fun s hs ↦ ?_
    have hs_eq : φ (φ.symm s) = s := φ.apply_symm_apply s
    have hs' : partEmb n (i + 2) (φ (φ.symm s)) ∉ X := by rwa [hs_eq]
    have hadj := (hmatch (φ.symm s) (hi1_not (φ.symm s)) hs').symm
    have hv_eq : sdiffVert (partEmb n (i + 2) s) hs =
        sdiffVert (partEmb n (i + 2) (φ (φ.symm s))) hs' :=
      Subtype.ext (congrArg (partEmb n (i + 2)) hs_eq.symm)
    rw [hv_eq]
    exact hadj.reachable.trans (partSet_reachable_in_constrLinkGraph_of_disjoint hi1_disj hi11X
      (hi1_not (φ.symm s)) (hi1_not 0))
  · have hi2_disj : partSet n (i + 2) ∩ X = ∅ := Finset.not_nonempty_iff_eq_empty.1 hi2X
    have hi2_not : ∀ s : ZMod (n / 3), partEmb n (i + 2) s ∉ X := fun s ↦
      notMem_of_inter_eq_empty hi2_disj (partEmb_mem_partSet_iff.2 rfl)
    have hsucc20 : i + 2 + 1 = i := by fin_cases i <;> decide
    have hi21X : (partSet n (i + 2 + 1) ∩ X).Nonempty := by
      rw [hsucc20]
      exact ⟨partEmb n i 0, Finset.mem_inter.2
        ⟨partEmb_mem_partSet_iff.2 rfl, hi_sub (partEmb_mem_partSet_iff.2 rfl)⟩⟩
    refine case1_connected_of_hub h2 hi_sub hi1_disj hni2_sub
      (sdiffVert (partEmb n (i + 2) 0) (hi2_not 0))
      (fun t ht ↦ (hmatch t ht (hi2_not (φ t))).reachable.trans
        (partSet_reachable_in_constrLinkGraph_of_disjoint hi2_disj hi21X
          (hi2_not (φ t)) (hi2_not 0)))
      fun s hs ↦ partSet_reachable_in_constrLinkGraph_of_disjoint hi2_disj hi21X hs (hi2_not 0)

/-- Helper for Case 2 (`¬ A_c ⊆ X` for all `c`, `(A_i ∩ X).Nonempty`, `A_{i+1} ∩ X = ∅`,
`A_{i+2} ∩ X = ∅`): since `(A_i ∪ A_{i+1}) \ X` and `A_{i+2}` are each red-connected, exhibiting a
single reachable pair between `(A_i ∪ A_{i+1}) \ X` and `A_{i+2}` connects all of
`linkGraph (constrGround n) (constrTriples n) X`. -/
private lemma case2_connected_of_bridge {n : ℕ} [NeZero (n / 3)] (h2 : n % 3 = 2) {i : Fin 3}
    {X : Finset (ConstrVert n)} (hni_sub : ¬ partSet n i ⊆ X)
    (hiX : (partSet n i ∩ X).Nonempty) (hi1_disj : partSet n (i + 1) ∩ X = ∅)
    (hi2_disj : partSet n (i + 2) ∩ X = ∅)
    {u₁ : ConstrVert n} (hu₁ : u₁ ∈ (partSet n i ∪ partSet n (i + 1)) \ X)
    {s₂ : ZMod (n / 3)} (hs₂ : partEmb n (i + 2) s₂ ∉ X)
    (hbridge : (linkGraph (constrGround n) (constrTriples n) X).Reachable
      (sdiffVert u₁ (Finset.mem_sdiff.1 hu₁).2) (sdiffVert (partEmb n (i + 2) s₂) hs₂)) :
    (linkGraph (constrGround n) (constrTriples n) X).Connected := by
  have hne : (coreGround n ∩ X).Nonempty := by
    obtain ⟨x, hx⟩ := hiX
    exact ⟨x, Finset.mem_inter.2
      ⟨partSet_subset_coreGround n i (Finset.mem_inter.1 hx).1, (Finset.mem_inter.1 hx).2⟩⟩
  have hnot_sub : ¬ coreGround n ⊆ X :=
    fun hsub ↦ hni_sub ((partSet_subset_coreGround n i).trans hsub)
  have hsucc20 : i + 2 + 1 = i := by fin_cases i <;> decide
  have hi21X : (partSet n (i + 2 + 1) ∩ X).Nonempty := by rwa [hsucc20]
  let base := sdiffVert u₁ (Finset.mem_sdiff.1 hu₁).2
  have hto_base : ∀ w : ↥(coreGround n \ X),
      (linkGraph (constrGround n) (constrTriples n) X).Reachable
        (redGraphToConstrHom n X w) base := by
    intro ⟨w, hw⟩
    obtain ⟨hw_core, hw_notX⟩ := Finset.mem_sdiff.1 hw
    have hw_eq : redGraphToConstrHom n X ⟨w, hw⟩ = sdiffVert w hw_notX :=
      Subtype.ext (coe_redGraphToConstrHom_apply n X ⟨w, hw⟩)
    rw [hw_eq]
    rcases mem_partSet_cyclic_of_mem_coreGround hw_core i with hwi | hwi1 | hwi2
    · exact union_partSet_reachable_in_constrLinkGraph_of_disjoint_right hiX hni_sub hi1_disj
        (Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ hwi, hw_notX⟩) hu₁
    · exact union_partSet_reachable_in_constrLinkGraph_of_disjoint_right hiX hni_sub hi1_disj
        (Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ hwi1, hw_notX⟩) hu₁
    · obtain ⟨s, rfl⟩ := mem_partSet_iff_exists_partEmb.1 hwi2
      exact (partSet_reachable_in_constrLinkGraph_of_disjoint hi2_disj hi21X hw_notX hs₂).trans
        hbridge.symm
  exact linkGraph_constrTriples_connected_of_core_preconnected h2 hne hnot_sub
    fun u w ↦ (hto_base u).trans (hto_base w).symm

/-- Connectedness of `linkGraph (constrGround n) (constrTriples n) X` for `n % 3 = 2` in the two
remaining core configurations not covered by connectedness of `redGraph n X` alone: either a unique
part `A_i` is contained in `X` and `A_{i+1} ∩ X = ∅`, or no part is contained in `X` and a unique
part `A_i` intersects `X`. -/
theorem linkGraph_constrTriples_connected_of_mod_eq_two_aux {n : ℕ} (h2 : n % 3 = 2)
    {X : Finset (ConstrVert n)}
    (h : (∃ i : Fin 3, (∀ c : Fin 3, partSet n c ⊆ X ↔ c = i) ∧
          partSet n (i + 1) ∩ X = ∅) ∨
        ((∀ c : Fin 3, ¬ partSet n c ⊆ X) ∧
          ∃ i : Fin 3, (partSet n i ∩ X).Nonempty ∧
            ∀ c : Fin 3, (partSet n c ∩ X).Nonempty → c = i)) :
    (linkGraph (constrGround n) (constrTriples n) X).Connected := by
  rcases h with ⟨i, hiff, hi1_disj⟩ | ⟨hnone, i, hiX, huniq⟩
  · -- Case 1: unique `A_i ⊆ X`, `A_{i+1} ∩ X = ∅`, `¬ A_{i+2} ⊆ X`.
    have hi_sub : partSet n i ⊆ X := (hiff i).2 rfl
    have hni2_sub : ¬ partSet n (i + 2) ⊆ X :=
      (hiff (i + 2)).not.2 (by fin_cases i <;> decide)
    have hnot_sub : ¬ coreGround n ⊆ X :=
      fun hsub ↦ hni2_sub ((partSet_subset_coreGround n (i + 2)).trans hsub)
    have h3 : 3 ≤ n := three_le_of_not_coreGround_subset hnot_sub
    have : NeZero (n / 3) := ⟨by omega⟩
    fin_cases i
    · -- Case 1, `i = 0`: `A_0 ⊆ X`, `A_1 ∩ X = ∅`, `¬ A_2 ⊆ X`.
      change partSet n 0 ⊆ X at hi_sub
      change partSet n 1 ∩ X = ∅ at hi1_disj
      change ¬ partSet n 2 ⊆ X at hni2_sub
      by_cases h1_mem : inftyOneVert h2 ∈ X
      · exact case1_connected_of_matching (i := 0) h2 hi_sub hi1_disj hni2_sub (Equiv.refl _)
          fun t ht1 ht2 ↦ adj_one_two_of_inftyOne_mem h2 h1_mem ht1 ht2
      · by_cases h2_mem : inftyTwoVert h2 ∈ X
        · exact case1_connected_of_hub (i := 0) h2 hi_sub hi1_disj hni2_sub
            (sdiffVert (inftyOneVert h2) h1_mem)
            (fun t ht ↦ (adj_inftyOne_one_of_zero_mem h2
              (hi_sub (partEmb_mem_partSet_iff.2 rfl)) h1_mem ht).symm.reachable)
            (fun t ht ↦ (adj_inftyOne_two_of_inftyTwo_mem h2 h2_mem h1_mem ht).symm.reachable)
        · refine case1_connected_of_hub (i := 0) h2 hi_sub hi1_disj hni2_sub
            (sdiffVert (inftyTwoVert h2) h2_mem) (fun t ht ↦ ?_)
            (fun t ht ↦ (adj_inftyTwo_two_of_zero_succ_mem h2
              (hi_sub (partEmb_mem_partSet_iff.2 rfl)) h2_mem ht).symm.reachable)
          have ht' : partEmb n 1 (t - 1 + 1) ∉ X := by rwa [sub_add_cancel]
          have hadj := (adj_inftyTwo_one_succ_of_zero_mem h2
            (hi_sub (partEmb_mem_partSet_iff.2 rfl)) h2_mem ht').symm
          have hv_eq : sdiffVert (partEmb n (0 + 1) t) ht =
              sdiffVert (partEmb n 1 (t - 1 + 1)) ht' :=
            Subtype.ext (congrArg (partEmb n 1) (sub_add_cancel t 1).symm)
          rw [hv_eq]
          exact hadj.reachable
    · -- Case 1, `i = 1`: `A_1 ⊆ X`, `A_2 ∩ X = ∅`, `¬ A_0 ⊆ X`.
      change partSet n 1 ⊆ X at hi_sub
      change partSet n 2 ∩ X = ∅ at hi1_disj
      change ¬ partSet n 0 ⊆ X at hni2_sub
      by_cases h2_mem : inftyTwoVert h2 ∈ X
      · exact case1_connected_of_matching (i := 1) h2 hi_sub hi1_disj hni2_sub (Equiv.addRight 1)
          fun t ht2 ht0 ↦ adj_two_zero_succ_of_inftyTwo_mem h2 h2_mem ht2 ht0
      · by_cases h1_mem : inftyOneVert h2 ∈ X
        · exact case1_connected_of_hub (i := 1) h2 hi_sub hi1_disj hni2_sub
            (sdiffVert (inftyTwoVert h2) h2_mem)
            (fun t ht ↦ (adj_inftyTwo_two_of_inftyOne_mem h2 h1_mem h2_mem ht).symm.reachable)
            (fun t ht ↦ (adj_inftyTwo_zero_of_one_succ_mem h2
              (hi_sub (partEmb_mem_partSet_iff.2 rfl)) h2_mem ht).symm.reachable)
        · exact case1_connected_of_hub (i := 1) h2 hi_sub hi1_disj hni2_sub
            (sdiffVert (inftyOneVert h2) h1_mem)
            (fun t ht ↦ (adj_inftyOne_two_of_one_mem h2
              (hi_sub (partEmb_mem_partSet_iff.2 rfl)) h1_mem ht).symm.reachable)
            (fun t ht ↦ (adj_inftyOne_zero_of_one_mem h2
              (hi_sub (partEmb_mem_partSet_iff.2 rfl)) h1_mem ht).symm.reachable)
    · -- Case 1, `i = 2`: `A_2 ⊆ X`, `A_0 ∩ X = ∅`, `¬ A_1 ⊆ X`.
      change partSet n 2 ⊆ X at hi_sub
      change partSet n 0 ∩ X = ∅ at hi1_disj
      change ¬ partSet n 1 ⊆ X at hni2_sub
      by_cases h1_mem : inftyOneVert h2 ∈ X
      · exact case1_connected_of_matching (i := 2) h2 hi_sub hi1_disj hni2_sub (Equiv.refl _)
          fun t ht0 ht1 ↦ adj_zero_one_of_inftyOne_mem h2 h1_mem ht0 ht1
      · by_cases h2_mem : inftyTwoVert h2 ∈ X
        · exact case1_connected_of_matching (i := 2) h2 hi_sub hi1_disj hni2_sub
            (Equiv.addRight 1)
            fun t ht0 ht1 ↦ adj_zero_one_succ_of_inftyTwo_mem h2 h2_mem ht0 ht1
        · have hadj₁₂ := adj_inftyOne_inftyTwo_of_two_mem h2
            (hi_sub ((partEmb_mem_partSet_iff (i := 0)).2 rfl)) h1_mem h2_mem
          refine case1_connected_of_hub (i := 2) h2 hi_sub hi1_disj hni2_sub
            (sdiffVert (inftyOneVert h2) h1_mem) (fun t ht ↦ ?_)
            (fun t ht ↦ (adj_inftyOne_one_of_two_mem h2
              (hi_sub (partEmb_mem_partSet_iff.2 rfl)) h1_mem ht).symm.reachable)
          have ht' : partEmb n 0 (t - 1 + 1) ∉ X := by rwa [sub_add_cancel]
          have hadj₂ := (adj_inftyTwo_zero_succ_of_two_mem h2
            (hi_sub (partEmb_mem_partSet_iff.2 rfl)) h2_mem ht').symm
          have hv_eq : sdiffVert (partEmb n (2 + 1) t) ht =
              sdiffVert (partEmb n 0 (t - 1 + 1)) ht' :=
            Subtype.ext (congrArg (partEmb n 0) (sub_add_cancel t 1).symm)
          rw [hv_eq]
          exact hadj₂.reachable.trans hadj₁₂.symm.reachable
  · -- Case 2: `∀ c, ¬ A_c ⊆ X`, unique `A_i` meets `X`, so `A_{i+1} ∩ X = ∅` and `A_{i+2} ∩ X = ∅`.
    have hnot_sub : ¬ coreGround n ⊆ X :=
      fun hsub ↦ hnone 0 ((partSet_subset_coreGround n 0).trans hsub)
    have h3 : 3 ≤ n := three_le_of_not_coreGround_subset hnot_sub
    have : NeZero (n / 3) := ⟨by omega⟩
    have hi1_disj : partSet n (i + 1) ∩ X = ∅ :=
      Finset.not_nonempty_iff_eq_empty.1 fun hne1 ↦
        (by fin_cases i <;> decide : i + 1 ≠ i) (huniq (i + 1) hne1)
    have hi2_disj : partSet n (i + 2) ∩ X = ∅ :=
      Finset.not_nonempty_iff_eq_empty.1 fun hne2 ↦
        (by fin_cases i <;> decide : i + 2 ≠ i) (huniq (i + 2) hne2)
    obtain ⟨x₀, hx₀⟩ := id hiX
    obtain ⟨hx₀_part, hx₀_X⟩ := Finset.mem_inter.1 hx₀
    obtain ⟨t₀, rfl⟩ := mem_partSet_iff_exists_partEmb.1 hx₀_part
    fin_cases i
    · -- Case 2, `i = 0`: `u_{t₀} ∈ X`, `P₁ = (A_0 ∪ A_1) \ X`, `P₂ = A_2`.
      change partSet n 1 ∩ X = ∅ at hi1_disj
      change partSet n 2 ∩ X = ∅ at hi2_disj
      have hA1_not : ∀ s : ZMod (n / 3), partEmb n 1 s ∉ X := fun s ↦
        notMem_of_inter_eq_empty hi1_disj (partEmb_mem_partSet_iff.2 rfl)
      have hA2_not : ∀ s : ZMod (n / 3), partEmb n 2 s ∉ X := fun s ↦
        notMem_of_inter_eq_empty hi2_disj (partEmb_mem_partSet_iff.2 rfl)
      by_cases h1_mem : inftyOneVert h2 ∈ X
      · have hu₁ : partEmb n 1 0 ∈ (partSet n 0 ∪ partSet n 1) \ X :=
          Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ (partEmb_mem_partSet_iff.2 rfl), hA1_not 0⟩
        exact case2_connected_of_bridge (i := 0) h2 (hnone 0) hiX hi1_disj hi2_disj hu₁ (hA2_not 0)
          (adj_one_two_of_inftyOne_mem h2 h1_mem (hA1_not 0) (hA2_not 0)).reachable
      · by_cases h2_mem : inftyTwoVert h2 ∈ X
        · obtain ⟨u, hu⟩ := Finset.sdiff_nonempty.2 (hnone 0)
          obtain ⟨hu0, hu_notX⟩ := Finset.mem_sdiff.1 hu
          obtain ⟨s, rfl⟩ := mem_partSet_iff_exists_partEmb.1 hu0
          have hs' : partEmb n 0 (s - 1 + 1) ∉ X := by rwa [sub_add_cancel]
          have hu₁ : partEmb n 0 (s - 1 + 1) ∈ (partSet n 0 ∪ partSet n 1) \ X :=
            Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ (partEmb_mem_partSet_iff.2 rfl), hs'⟩
          exact case2_connected_of_bridge (i := 0) h2 (hnone 0) hiX hi1_disj hi2_disj
            hu₁ (hA2_not (s - 1))
            (adj_two_zero_succ_of_inftyTwo_mem h2 h2_mem (hA2_not (s - 1)) hs').symm.reachable
        · have hu₁ : partEmb n 1 (t₀ + 1) ∈ (partSet n 0 ∪ partSet n 1) \ X :=
            Finset.mem_sdiff.2
              ⟨Finset.mem_union_right _ (partEmb_mem_partSet_iff.2 rfl), hA1_not (t₀ + 1)⟩
          have ht₀' : partEmb n 0 (t₀ - 1 + 1) ∈ X := by rwa [sub_add_cancel]
          have hadj₁ := (adj_inftyTwo_one_succ_of_zero_mem h2 hx₀_X h2_mem (hA1_not (t₀ + 1))).symm
          have hadj₂ := adj_inftyTwo_two_of_zero_succ_mem h2 ht₀' h2_mem (hA2_not (t₀ - 1))
          exact case2_connected_of_bridge (i := 0) h2 (hnone 0) hiX hi1_disj hi2_disj
            hu₁ (hA2_not (t₀ - 1)) (hadj₁.reachable.trans hadj₂.reachable)
    · -- Case 2, `i = 1`: `v_{t₀} ∈ X`, `P₁ = (A_1 ∪ A_2) \ X`, `P₂ = A_0`.
      change partSet n 2 ∩ X = ∅ at hi1_disj
      change partSet n 0 ∩ X = ∅ at hi2_disj
      have hA2_not : ∀ s : ZMod (n / 3), partEmb n 2 s ∉ X := fun s ↦
        notMem_of_inter_eq_empty hi1_disj (partEmb_mem_partSet_iff.2 rfl)
      have hA0_not : ∀ s : ZMod (n / 3), partEmb n 0 s ∉ X := fun s ↦
        notMem_of_inter_eq_empty hi2_disj (partEmb_mem_partSet_iff.2 rfl)
      by_cases h2_mem : inftyTwoVert h2 ∈ X
      · have hu₁ : partEmb n 2 0 ∈ (partSet n 1 ∪ partSet n 2) \ X :=
          Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ (partEmb_mem_partSet_iff.2 rfl), hA2_not 0⟩
        exact case2_connected_of_bridge (i := 1) h2 (hnone 1) hiX hi1_disj hi2_disj
          hu₁ (hA0_not (0 + 1))
          (adj_two_zero_succ_of_inftyTwo_mem h2 h2_mem (hA2_not 0) (hA0_not (0 + 1))).reachable
      · by_cases h1_mem : inftyOneVert h2 ∈ X
        · obtain ⟨v, hv⟩ := Finset.sdiff_nonempty.2 (hnone 1)
          obtain ⟨hv1, hv_notX⟩ := Finset.mem_sdiff.1 hv
          obtain ⟨s, rfl⟩ := mem_partSet_iff_exists_partEmb.1 hv1
          have hu₁ : partEmb n 1 s ∈ (partSet n 1 ∪ partSet n 2) \ X :=
            Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ (partEmb_mem_partSet_iff.2 rfl), hv_notX⟩
          exact case2_connected_of_bridge (i := 1) h2 (hnone 1) hiX hi1_disj hi2_disj
            hu₁ (hA0_not s)
            (adj_zero_one_of_inftyOne_mem h2 h1_mem (hA0_not s) hv_notX).symm.reachable
        · have hu₁ : partEmb n 2 t₀ ∈ (partSet n 1 ∪ partSet n 2) \ X :=
            Finset.mem_sdiff.2
              ⟨Finset.mem_union_right _ (partEmb_mem_partSet_iff.2 rfl), hA2_not t₀⟩
          have hadj₁ := (adj_inftyOne_two_of_one_mem h2 hx₀_X h1_mem (hA2_not t₀)).symm
          have hadj₂ := adj_inftyOne_zero_of_one_mem h2 hx₀_X h1_mem (hA0_not t₀)
          exact case2_connected_of_bridge (i := 1) h2 (hnone 1) hiX hi1_disj hi2_disj
            hu₁ (hA0_not t₀) (hadj₁.reachable.trans hadj₂.reachable)
    · -- Case 2, `i = 2`: `w_{t₀} ∈ X`, `P₁ = (A_2 ∪ A_0) \ X`, `P₂ = A_1`.
      change partSet n 0 ∩ X = ∅ at hi1_disj
      change partSet n 1 ∩ X = ∅ at hi2_disj
      have hA0_not : ∀ s : ZMod (n / 3), partEmb n 0 s ∉ X := fun s ↦
        notMem_of_inter_eq_empty hi1_disj (partEmb_mem_partSet_iff.2 rfl)
      have hA1_not : ∀ s : ZMod (n / 3), partEmb n 1 s ∉ X := fun s ↦
        notMem_of_inter_eq_empty hi2_disj (partEmb_mem_partSet_iff.2 rfl)
      by_cases h1_mem : inftyOneVert h2 ∈ X
      · have hu₁ : partEmb n 0 0 ∈ (partSet n 2 ∪ partSet n 0) \ X :=
          Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ (partEmb_mem_partSet_iff.2 rfl), hA0_not 0⟩
        exact case2_connected_of_bridge (i := 2) h2 (hnone 2) hiX hi1_disj hi2_disj
          hu₁ (hA1_not 0)
          (adj_zero_one_of_inftyOne_mem h2 h1_mem (hA0_not 0) (hA1_not 0)).reachable
      · by_cases h2_mem : inftyTwoVert h2 ∈ X
        · have hu₁ : partEmb n 0 0 ∈ (partSet n 2 ∪ partSet n 0) \ X :=
            Finset.mem_sdiff.2
              ⟨Finset.mem_union_right _ (partEmb_mem_partSet_iff.2 rfl), hA0_not 0⟩
          exact case2_connected_of_bridge (i := 2) h2 (hnone 2) hiX hi1_disj hi2_disj
            hu₁ (hA1_not (0 + 1))
            (adj_zero_one_succ_of_inftyTwo_mem h2 h2_mem (hA0_not 0) (hA1_not (0 + 1))).reachable
        · have hu₁ : partEmb n 0 (t₀ + 1) ∈ (partSet n 2 ∪ partSet n 0) \ X :=
            Finset.mem_sdiff.2
              ⟨Finset.mem_union_right _ (partEmb_mem_partSet_iff.2 rfl), hA0_not (t₀ + 1)⟩
          have hadj_u_v2 :=
            (adj_inftyTwo_zero_succ_of_two_mem h2 hx₀_X h2_mem (hA0_not (t₀ + 1))).symm
          have hadj_v2_v1 := (adj_inftyOne_inftyTwo_of_two_mem h2 hx₀_X h1_mem h2_mem).symm
          have hadj_v1_v := adj_inftyOne_one_of_two_mem h2 hx₀_X h1_mem (hA1_not t₀)
          exact case2_connected_of_bridge (i := 2) h2 (hnone 2) hiX hi1_disj hi2_disj
            hu₁ (hA1_not t₀)
            (hadj_u_v2.reachable.trans (hadj_v2_v1.reachable.trans hadj_v1_v.reachable))

end RemainingCoreCases

/-! ### Main blocking-set theorem for `n ≡ 2 (mod 3)` -/

section MainTheoremModTwo

/-- Boundary case `coreGround n ⊆ X` for `n % 3 = 2`: when `X` is a nonempty proper subset of
`constrGround n` containing `coreGround n`, the link graph
`linkGraph (constrGround n) (constrTriples n) X` has `1` or `2` vertices (the latter joined by the
blue edge `{∞_1, ∞_2}`) and is connected. -/
theorem linkGraph_constrTriples_connected_of_coreGround_subset_mod_two {n : ℕ} (h2 : n % 3 = 2)
    {X : Finset (ConstrVert n)} (hX_ne : X.Nonempty) (hX_ssub : X ⊂ constrGround n)
    (hcore_sub : coreGround n ⊆ X) :
    (linkGraph (constrGround n) (constrTriples n) X).Connected := by
  have hsdiff_ne : (constrGround n \ X).Nonempty := Finset.sdiff_nonempty.2 hX_ssub.not_ge
  have hextra : ∀ z : ↥(constrGround n \ X),
      (z : ConstrVert n) = inftyOneVert h2 ∨ (z : ConstrVert n) = inftyTwoVert h2 := fun z ↦
    (notMem_coreGround_iff_of_mod_eq_two h2).1
      (fun hz_core ↦ (Finset.mem_sdiff.1 z.2).2 (hcore_sub hz_core))
  by_cases h1_mem : inftyOneVert h2 ∈ X
  · have hsub : Subsingleton ↥(constrGround n \ X) := ⟨fun a b ↦ Subtype.ext (by
      have ha := (hextra a).resolve_left fun h ↦ (Finset.mem_sdiff.1 a.2).2 (h ▸ h1_mem)
      have hb := (hextra b).resolve_left fun h ↦ (Finset.mem_sdiff.1 b.2).2 (h ▸ h1_mem)
      exact ha.trans hb.symm)⟩
    exact (SimpleGraph.connected_iff _).2
      ⟨SimpleGraph.Preconnected.of_subsingleton, hsdiff_ne.coe_sort⟩
  · by_cases h2_mem : inftyTwoVert h2 ∈ X
    · have hsub : Subsingleton ↥(constrGround n \ X) := ⟨fun a b ↦ Subtype.ext (by
        have ha := (hextra a).resolve_right fun h ↦ (Finset.mem_sdiff.1 a.2).2 (h ▸ h2_mem)
        have hb := (hextra b).resolve_right fun h ↦ (Finset.mem_sdiff.1 b.2).2 (h ▸ h2_mem)
        exact ha.trans hb.symm)⟩
      exact (SimpleGraph.connected_iff _).2
        ⟨SimpleGraph.Preconnected.of_subsingleton, hsdiff_ne.coe_sort⟩
    · obtain ⟨x₀, hx₀⟩ := hX_ne
      have hx₀_core : x₀ ∈ coreGround n := by
        by_contra hx₀_not
        rcases (notMem_coreGround_iff_of_mod_eq_two h2).1 hx₀_not with rfl | rfl
        · exact h1_mem hx₀
        · exact h2_mem hx₀
      have hpos : 0 < (coreGround n).card := Finset.card_pos.2 ⟨x₀, hx₀_core⟩
      rw [card_coreGround] at hpos
      have : NeZero (n / 3) := ⟨by omega⟩
      have hadj := adj_inftyOne_inftyTwo_of_two_mem h2
        (hcore_sub (partEmb_mem_coreGround n 2 0)) h1_mem h2_mem
      have hto_v1 : ∀ z : ↥(constrGround n \ X),
          (linkGraph (constrGround n) (constrTriples n) X).Reachable
            z (sdiffVert (inftyOneVert h2) h1_mem) := fun z ↦ by
        rcases hextra z with hz1 | hz2
        · rw [(Subtype.ext hz1 : z = sdiffVert (inftyOneVert h2) h1_mem)]
        · rw [(Subtype.ext hz2 : z = sdiffVert (inftyTwoVert h2) h2_mem)]
          exact hadj.symm.reachable
      exact (SimpleGraph.connected_iff _).2
        ⟨fun x y ↦ (hto_v1 x).trans (hto_v1 y).symm, ⟨sdiffVert (inftyOneVert h2) h1_mem⟩⟩

/-- Boundary case `coreGround n ∩ X = ∅` for `n % 3 = 2`: when `X` is a nonempty subset of
`constrGround n` disjoint from `coreGround n` and `¬ coreGround n ⊆ X` (so `X` is `{∞_1}`, `{∞_2}`,
or `{∞_1, ∞_2}` with `3 ≤ n`), `linkGraph (constrGround n) (constrTriples n) X` is connected. -/
theorem linkGraph_constrTriples_connected_of_disjoint_coreGround_mod_two {n : ℕ} (h2 : n % 3 = 2)
    {X : Finset (ConstrVert n)} (hX_ne : X.Nonempty) (hnot_sub : ¬ coreGround n ⊆ X)
    (hcore_disj : coreGround n ∩ X = ∅) :
    (linkGraph (constrGround n) (constrTriples n) X).Connected := by
  have h3 : 3 ≤ n := three_le_of_not_coreGround_subset hnot_sub
  have : NeZero (n / 3) := ⟨by omega⟩
  have hcore_not : ∀ (c : Fin 3) (t : ZMod (n / 3)), partEmb n c t ∉ X := fun c t ↦
    notMem_of_inter_eq_empty hcore_disj (partEmb_mem_coreGround n c t)
  obtain ⟨x₀, hx₀⟩ := hX_ne
  have hx₀_extra : x₀ = inftyOneVert h2 ∨ x₀ = inftyTwoVert h2 :=
    (notMem_coreGround_iff_of_mod_eq_two h2).1 fun hcore ↦
      Finset.notMem_empty x₀ (hcore_disj ▸ Finset.mem_inter.2 ⟨hcore, hx₀⟩)
  by_cases h1_mem : inftyOneVert h2 ∈ X
  · by_cases h2_mem : inftyTwoVert h2 ∈ X
    · -- `∞_1 ∈ X` and `∞_2 ∈ X`: `u_t — v_t — w_t — u_{t+1}` connects all of `coreGround n`.
      let u0 : ZMod (n / 3) → ↥(constrGround n \ X) := fun t ↦
        sdiffVert (partEmb n 0 t) (hcore_not 0 t)
      let u1 : ZMod (n / 3) → ↥(constrGround n \ X) := fun t ↦
        sdiffVert (partEmb n 1 t) (hcore_not 1 t)
      let u2 : ZMod (n / 3) → ↥(constrGround n \ X) := fun t ↦
        sdiffVert (partEmb n 2 t) (hcore_not 2 t)
      have h01 : ∀ t, (linkGraph (constrGround n) (constrTriples n) X).Adj (u0 t) (u1 t) :=
        fun t ↦ adj_zero_one_of_inftyOne_mem h2 h1_mem (hcore_not 0 t) (hcore_not 1 t)
      have h12 : ∀ t, (linkGraph (constrGround n) (constrTriples n) X).Adj (u1 t) (u2 t) :=
        fun t ↦ adj_one_two_of_inftyOne_mem h2 h1_mem (hcore_not 1 t) (hcore_not 2 t)
      have h20 : ∀ t, (linkGraph (constrGround n) (constrTriples n) X).Adj (u2 t) (u0 (t + 1)) :=
        fun t ↦ adj_two_zero_succ_of_inftyTwo_mem h2 h2_mem (hcore_not 2 t) (hcore_not 0 (t + 1))
      have hstep : ∀ t, (linkGraph (constrGround n) (constrTriples n) X).Reachable
          (u0 t) (u0 (t + 1)) :=
        fun t ↦ (h01 t).reachable.trans ((h12 t).reachable.trans (h20 t).reachable)
      have hnat : ∀ m : ℕ, (linkGraph (constrGround n) (constrTriples n) X).Reachable
          (u0 0) (u0 (m : ZMod (n / 3))) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Nat.cast_succ]
          exact ih.trans (hstep (m : ZMod (n / 3)))
      have hu0_all : ∀ t : ZMod (n / 3),
          (linkGraph (constrGround n) (constrTriples n) X).Reachable (u0 t) (u0 0) := fun t ↦ by
        have h := hnat t.val
        rw [ZMod.natCast_zmod_val] at h
        exact h.symm
      have hall : ∀ z : ↥(constrGround n \ X),
          (linkGraph (constrGround n) (constrTriples n) X).Reachable z (u0 0) := by
        intro ⟨z, hz⟩
        obtain ⟨_, hz_notX⟩ := Finset.mem_sdiff.1 hz
        have hz_core : z ∈ coreGround n := by
          by_contra hz_not_core
          rcases (notMem_coreGround_iff_of_mod_eq_two h2).1 hz_not_core with rfl | rfl
          · exact hz_notX h1_mem
          · exact hz_notX h2_mem
        obtain ⟨c, t, rfl⟩ := mem_coreGround_iff_exists_partEmb.1 hz_core
        fin_cases c
        · exact hu0_all t
        · exact (h01 t).symm.reachable.trans (hu0_all t)
        · exact (h12 t).symm.reachable.trans ((h01 t).symm.reachable.trans (hu0_all t))
      exact (SimpleGraph.connected_iff _).2
        ⟨fun x y ↦ (hall x).trans (hall y).symm, ⟨u0 0⟩⟩
    · -- `∞_1 ∈ X` and `∞_2 ∉ X`: `u_t — v_t — w_t — ∞_2` reaches `∞_2`.
      let v₂ := sdiffVert (inftyTwoVert h2) h2_mem
      have hw_v2 : ∀ t : ZMod (n / 3),
          (linkGraph (constrGround n) (constrTriples n) X).Reachable
            (sdiffVert (partEmb n 2 t) (hcore_not 2 t)) v₂ := fun t ↦
        (adj_inftyTwo_two_of_inftyOne_mem h2 h1_mem h2_mem (hcore_not 2 t)).symm.reachable
      have hv_v2 : ∀ t : ZMod (n / 3),
          (linkGraph (constrGround n) (constrTriples n) X).Reachable
            (sdiffVert (partEmb n 1 t) (hcore_not 1 t)) v₂ := fun t ↦
        (adj_one_two_of_inftyOne_mem h2 h1_mem (hcore_not 1 t) (hcore_not 2 t)).reachable.trans
          (hw_v2 t)
      have hu_v2 : ∀ t : ZMod (n / 3),
          (linkGraph (constrGround n) (constrTriples n) X).Reachable
            (sdiffVert (partEmb n 0 t) (hcore_not 0 t)) v₂ := fun t ↦
        (adj_zero_one_of_inftyOne_mem h2 h1_mem (hcore_not 0 t) (hcore_not 1 t)).reachable.trans
          (hv_v2 t)
      have hall : ∀ z : ↥(constrGround n \ X),
          (linkGraph (constrGround n) (constrTriples n) X).Reachable z v₂ := by
        intro ⟨z, hz⟩
        obtain ⟨_, hz_notX⟩ := Finset.mem_sdiff.1 hz
        by_cases hz_core : z ∈ coreGround n
        · obtain ⟨c, t, rfl⟩ := mem_coreGround_iff_exists_partEmb.1 hz_core
          fin_cases c
          · exact hu_v2 t
          · exact hv_v2 t
          · exact hw_v2 t
        · rcases (notMem_coreGround_iff_of_mod_eq_two h2).1 hz_core with rfl | rfl
          · exact absurd h1_mem hz_notX
          · exact SimpleGraph.Reachable.rfl
      exact (SimpleGraph.connected_iff _).2 ⟨fun x y ↦ (hall x).trans (hall y).symm, ⟨v₂⟩⟩
  · -- `∞_1 ∉ X`, so `∞_2 ∈ X` since `X.Nonempty` and `coreGround n ∩ X = ∅`.
    have h2_mem : inftyTwoVert h2 ∈ X :=
      (hx₀_extra.resolve_left fun h ↦ h1_mem (h ▸ hx₀)) ▸ hx₀
    let v₁ := sdiffVert (inftyOneVert h2) h1_mem
    have hw_v1 : ∀ t : ZMod (n / 3),
        (linkGraph (constrGround n) (constrTriples n) X).Reachable
          (sdiffVert (partEmb n 2 t) (hcore_not 2 t)) v₁ := fun t ↦
      (adj_inftyOne_two_of_inftyTwo_mem h2 h2_mem h1_mem (hcore_not 2 t)).symm.reachable
    have hu_v1 : ∀ t : ZMod (n / 3),
        (linkGraph (constrGround n) (constrTriples n) X).Reachable
          (sdiffVert (partEmb n 0 t) (hcore_not 0 t)) v₁ := fun t ↦ by
      have ht' : partEmb n 0 (t - 1 + 1) ∉ X := hcore_not 0 (t - 1 + 1)
      have hadj := (adj_two_zero_succ_of_inftyTwo_mem h2 h2_mem (hcore_not 2 (t - 1)) ht').symm
      have hv_eq : sdiffVert (partEmb n 0 t) (hcore_not 0 t) =
          sdiffVert (partEmb n 0 (t - 1 + 1)) ht' :=
        Subtype.ext (congrArg (partEmb n 0) (sub_add_cancel t 1).symm)
      rw [hv_eq]
      exact hadj.reachable.trans (hw_v1 (t - 1))
    have hv_v1 : ∀ t : ZMod (n / 3),
        (linkGraph (constrGround n) (constrTriples n) X).Reachable
          (sdiffVert (partEmb n 1 t) (hcore_not 1 t)) v₁ := fun t ↦ by
      have ht' : partEmb n 1 (t - 1 + 1) ∉ X := hcore_not 1 (t - 1 + 1)
      have hadj := (adj_zero_one_succ_of_inftyTwo_mem h2 h2_mem (hcore_not 0 (t - 1)) ht').symm
      have hv_eq : sdiffVert (partEmb n 1 t) (hcore_not 1 t) =
          sdiffVert (partEmb n 1 (t - 1 + 1)) ht' :=
        Subtype.ext (congrArg (partEmb n 1) (sub_add_cancel t 1).symm)
      rw [hv_eq]
      exact hadj.reachable.trans (hu_v1 (t - 1))
    have hall : ∀ z : ↥(constrGround n \ X),
        (linkGraph (constrGround n) (constrTriples n) X).Reachable z v₁ := by
      intro ⟨z, hz⟩
      obtain ⟨_, hz_notX⟩ := Finset.mem_sdiff.1 hz
      by_cases hz_core : z ∈ coreGround n
      · obtain ⟨c, t, rfl⟩ := mem_coreGround_iff_exists_partEmb.1 hz_core
        fin_cases c
        · exact hu_v1 t
        · exact hv_v1 t
        · exact hw_v1 t
      · rcases (notMem_coreGround_iff_of_mod_eq_two h2).1 hz_core with rfl | rfl
        · exact SimpleGraph.Reachable.rfl
        · exact absurd h2_mem hz_notX
    exact (SimpleGraph.connected_iff _).2 ⟨fun x y ↦ (hall x).trans (hall y).symm, ⟨v₁⟩⟩

/-- For every `n ≡ 2 (mod 3)` and every nonempty proper subset `X ⊂ constrGround n`, the link graph
`linkGraph (constrGround n) (constrTriples n) X` is connected. -/
theorem linkGraph_constrTriples_connected_of_mod_eq_two {n : ℕ} (h2 : n % 3 = 2)
    {X : Finset (ConstrVert n)} (hX_ne : X.Nonempty) (hX_ssub : X ⊂ constrGround n) :
    (linkGraph (constrGround n) (constrTriples n) X).Connected := by
  by_cases hcore_sub : coreGround n ⊆ X
  · exact linkGraph_constrTriples_connected_of_coreGround_subset_mod_two h2 hX_ne hX_ssub
      hcore_sub
  · by_cases hcore_ne : (coreGround n ∩ X).Nonempty
    · rcases coreGround_subset_dichotomy hcore_ne hcore_sub with hred | hrem
      · exact linkGraph_constrTriples_connected_of_redGraph_connected_mod_two h2 hcore_ne
          hcore_sub hred
      · exact linkGraph_constrTriples_connected_of_mod_eq_two_aux h2 hrem
    · exact linkGraph_constrTriples_connected_of_disjoint_coreGround_mod_two h2 hX_ne hcore_sub
        (Finset.not_nonempty_iff_eq_empty.1 hcore_ne)

/-- For every `n : ℕ` with `n % 3 = 2`, the extremal triple family `constrTriples n` is a
`3`-blocking set on `constrGround n`. -/
theorem isBlockingSet_constrTriples_of_mod_eq_two {n : ℕ} (h2 : n % 3 = 2) :
    IsBlockingSet 3 (constrGround n) (constrTriples n) :=
  (isBlockingSet_three_iff_linkGraph_connected (constrTriples_subset_powersetCard n)).2
    fun _ _ hX_ne hX_ssub ↦ linkGraph_constrTriples_connected_of_mod_eq_two h2 hX_ne hX_ssub

/-- Exact natural-number value `φ_3(n) = (n * (n - 2) + 2) / 3` for all `n : ℕ` with
`n % 3 = 2`. -/
theorem minBlockingSize_three_of_mod_eq_two {n : ℕ} (h2 : n % 3 = 2) :
    minBlockingSize 3 n = (n * (n - 2) + 2) / 3 := by
  have hle : minBlockingSize 3 n ≤ (constrTriples n).card := by
    simpa using minBlockingSize_le_card (isBlockingSet_constrTriples_of_mod_eq_two h2)
  have hge : ((constrTriples n).card : ℤ) ≤ (minBlockingSize 3 n : ℤ) :=
    (card_constrTriples_eq_ceil n).trans_le (ceil_le_minBlockingSize_three n)
  rw [le_antisymm hle (Int.ofNat_le.1 hge), card_constrTriples]

/-- Exact ceiling value `φ_3(n) = ⌈n(n - 2) / 3⌉` for all `n : ℕ` with `n % 3 = 2`. -/
theorem minBlockingSize_three_eq_ceil_of_mod_eq_two {n : ℕ} (h2 : n % 3 = 2) :
    (minBlockingSize 3 n : ℤ) = ⌈((n : ℚ) * ((n : ℚ) - 2)) / 3⌉ := by
  have hle : minBlockingSize 3 n ≤ (constrTriples n).card := by
    simpa using minBlockingSize_le_card (isBlockingSet_constrTriples_of_mod_eq_two h2)
  have hge : ((constrTriples n).card : ℤ) ≤ (minBlockingSize 3 n : ℤ) :=
    (card_constrTriples_eq_ceil n).trans_le (ceil_le_minBlockingSize_three n)
  rw [le_antisymm hle (Int.ofNat_le.1 hge), card_constrTriples_eq_ceil]

end MainTheoremModTwo

end Papers.arxiv_2505_15362

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Hamrick, Gary Hu, "Lower Bounds on
   Intersection Families for Certain Graphs", arXiv:2510.18064 (v2),
   https://arxiv.org/abs/2510.18064. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Combinatorics.ExtremalGraphTheory.IntersectingFamily

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Christofides `P_4`-Intersecting Construction and Disproof of the Simonovits–Sós Conjecture

Section 1 of Hamrick and Hu (`arXiv:2510.18064v2`): subgraph-isomorphism characterization of
`H`-intersecting families on `K_n` and baseline supergraph lower bounds (`2 ^ (n.choose 2 - e(H))`
and `2 ^ (n.choose 2 - 3)` for `P_4`); subgraph containment, upward closure, and pairwise
`P_4`-intersection of the 17-graph family `christofidesHostFamily` on the 6-vertex, 7-edge host
graph `christofidesHostGraph`; the `K_n` extension `christofidesFamily n hn` (`6 ≤ n`) of size
`17 * 2 ^ (n.choose 2 - 7) = (17 / 128) * 2 ^ n.choose 2`, its strict improvement over `(1 / 8)`
and `2 ^ (n.choose 2 - 3)`, the disproof `¬ SimonovitsSosPathFourConjecture`, and the general
host-density lifting principle on `K_n`.

## Main declarations
* `Papers.«arxiv-2510.18064».isSubgraphIntersecting_iff_exists_iso_subgraph`,
  `Papers.«arxiv-2510.18064».exists_trivial_intersecting_lower_bound`,
  `Papers.«arxiv-2510.18064».exists_trivial_pathFour_intersecting_lower_bound`.
* `Papers.«arxiv-2510.18064».christofidesHostFamily_le`,
  `Papers.«arxiv-2510.18064».christofidesHostFamily_upward_closed`,
  `Papers.«arxiv-2510.18064».isSubgraphIntersecting_christofidesHostFamily`.
* `Papers.«arxiv-2510.18064».christofidesFamily`,
  `Papers.«arxiv-2510.18064».isSubgraphIntersecting_christofidesFamily`,
  `Papers.«arxiv-2510.18064».card_christofidesFamily`,
  `Papers.«arxiv-2510.18064».card_christofidesFamily_real`,
  `Papers.«arxiv-2510.18064».exists_pathFour_intersecting_ge_christofides`.
* `Papers.«arxiv-2510.18064».card_christofidesFamily_gt_trivial`,
  `Papers.«arxiv-2510.18064».not_simonovitsSosPathFourConjecture`,
  `Papers.«arxiv-2510.18064».exists_intersecting_gt_trivial_of_host_family`,
  `Papers.«arxiv-2510.18064».christofides_host_density_lifting_witness`.

## Source correspondence
Section 1 (`arXiv:2510.18064v2`, `main3.tex`, lines 47–86):
- Definition 1.1 (`main3.tex:49–51`): `isSubgraphIntersecting_iff_exists_iso_subgraph`.
- Baseline bound (`main3.tex:53–55`): `exists_trivial_intersecting_lower_bound`,
  `card_edgeFinset_pathGraph_four`, `exists_trivial_pathFour_intersecting_lower_bound`.
- Conjecture 1.1 (`main3.tex:57–59`): `simonovitsSosPathFourConjecture_iff_forall_four_le`,
  `not_simonovitsSosPathFourConjecture`.
- Figure 1 (`\label{fig:christofides}`, `main3.tex:62–78`): `christofidesHostFamily_le`,
  `christofidesHostFamily_upward_closed`, `isSubgraphIntersecting_christofidesHostFamily`,
  `christofidesFamily`, `card_christofidesFamily`, `card_christofidesFamily_real`,
  `card_christofidesFamily_gt_trivial`, `card_christofidesFamily_gt_two_pow_sub_three`.
- Theorem 1.2 (`main3.tex:82–84`): `exists_pathFour_intersecting_ge_christofides`.
- Host-density lifting (`main3.tex:86`): `exists_intersecting_gt_trivial_of_host_family`,
  `Papers.«arxiv-2510.18064».christofides_host_density_lifting_witness`.
-/

public section

namespace Papers.arxiv_2510_18064

open Finset SimpleGraph

/-! ### 1. Subgraph-Isomorphism Equivalence & Baseline Lower Bounds on `K_n` -/

/-- A family `ℱ` of labeled simple graphs on `Fin n` is `H`-intersecting if and only if for every
pair of graphs `F, F' ∈ ℱ`, their edge intersection `F ⊓ F'` has a subgraph `G'` isomorphic to
`H`. -/
theorem isSubgraphIntersecting_iff_exists_iso_subgraph {W : Type*} (H : SimpleGraph W) (n : ℕ)
    (ℱ : Finset (SimpleGraph (Fin n))) :
    H.IsSubgraphIntersecting (ℱ : Set (SimpleGraph (Fin n))) ↔
      ∀ F ∈ ℱ, ∀ F' ∈ ℱ, ∃ G' : (F ⊓ F').Subgraph, Nonempty (H ≃g G'.coe) := by
  rw [isSubgraphIntersecting_iff]
  refine ⟨fun h F hF F' hF' ↦ isContained_iff_exists_iso_subgraph.mp (h hF hF'),
    fun h F hF F' hF' ↦ isContained_iff_exists_iso_subgraph.mpr (h F hF F' hF')⟩

/-- Fixing an embedded copy of a finite graph `H` inside `Fin n` (`Fintype.card W ≤ n`) and taking
all supergraphs yields an `H`-intersecting family of cardinality
`2 ^ (n.choose 2 - #H.edgeFinset)`. -/
theorem exists_trivial_intersecting_lower_bound {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] {n : ℕ} (hn : Fintype.card W ≤ n) :
    ∃ ℱ : Finset (SimpleGraph (Fin n)),
      H.IsSubgraphIntersecting (ℱ : Set (SimpleGraph (Fin n))) ∧
        #ℱ = 2 ^ (n.choose 2 - #H.edgeFinset) := by
  simpa [Fintype.card_fin] using exists_isSubgraphIntersecting_card_eq_two_pow_sub H
    ((Fintype.equivFin W).toEmbedding.trans (Fin.castLEEmb hn))

/-- The four-vertex path `pathGraph 4` has exactly `3` edges. -/
theorem card_edgeFinset_pathGraph_four : #(pathGraph 4).edgeFinset = 3 := by
  decide

/-- For `4 ≤ n`, fixing a copy of `pathGraph 4` in `Fin n` and taking all supergraphs yields a
`P_4`-intersecting family of cardinality `2 ^ (n.choose 2 - 3)`. -/
theorem exists_trivial_pathFour_intersecting_lower_bound {n : ℕ} (hn : 4 ≤ n) :
    ∃ ℱ : Finset (SimpleGraph (Fin n)),
      (pathGraph 4).IsSubgraphIntersecting (ℱ : Set (SimpleGraph (Fin n))) ∧
        #ℱ = 2 ^ (n.choose 2 - 3) := by
  have hcard : Fintype.card (Fin 4) ≤ n := by simpa using hn
  obtain ⟨ℱ, hℱ, hcardℱ⟩ := exists_trivial_intersecting_lower_bound (pathGraph 4) hcard
  exact ⟨ℱ, hℱ, by simpa [card_edgeFinset_pathGraph_four] using hcardℱ⟩

/-- For `n < 4`, every `P_4`-intersecting family of graphs on `Fin n` is empty because `Fin n` has
fewer than four vertices. -/
theorem eq_empty_of_isSubgraphIntersecting_pathGraph_four_of_lt {n : ℕ} (hn : n < 4)
    {ℱ : Finset (SimpleGraph (Fin n))}
    (hℱ : (pathGraph 4).IsSubgraphIntersecting (ℱ : Set (SimpleGraph (Fin n)))) :
    ℱ = ∅ := by
  have hnot : ¬ pathGraph 4 ⊑ (⊤ : SimpleGraph (Fin n)) := fun ⟨f⟩ ↦ by
    have hle := Fintype.card_le_of_injective f f.injective
    simp only [Fintype.card_fin] at hle
    omega
  exact Finset.coe_eq_empty.mp (hℱ.eq_empty_of_not_isContained_top hnot)

/-- Equivalence between `SimonovitsSosPathFourConjecture` in real density form
`(1 / 8) * 2 ^ n.choose 2` and the integer bound `#ℱ ≤ 2 ^ (n.choose 2 - 3)` for `4 ≤ n`. -/
theorem simonovitsSosPathFourConjecture_iff_forall_four_le :
    SimonovitsSosPathFourConjecture ↔
      ∀ n : ℕ, 4 ≤ n → ∀ ℱ : Finset (SimpleGraph (Fin n)),
        (pathGraph 4).IsSubgraphIntersecting (ℱ : Set (SimpleGraph (Fin n))) →
          #ℱ ≤ 2 ^ (n.choose 2 - 3) := by
  rw [simonovitsSosPathFourConjecture_iff]
  refine ⟨fun h n hn ℱ hℱ ↦ ?_, fun h n ℱ hℱ ↦ ?_⟩
  · have hch : 3 ≤ n.choose 2 :=
      le_trans (by decide : 3 ≤ (4 : ℕ).choose 2) (Nat.choose_le_choose 2 hn)
    have hpow : (2 : ℝ) ^ n.choose 2 = 8 * (2 : ℝ) ^ (n.choose 2 - 3) := by
      conv_lhs => rw [show n.choose 2 = 3 + (n.choose 2 - 3) by omega, pow_add]
      norm_num
    have hreal := h n ℱ hℱ
    rw [hpow] at hreal
    have hle : (#ℱ : ℝ) ≤ ((2 ^ (n.choose 2 - 3) : ℕ) : ℝ) := by
      push_cast
      linarith
    exact Nat.cast_le.mp hle
  · by_cases hn : 4 ≤ n
    · have hch : 3 ≤ n.choose 2 :=
        le_trans (by decide : 3 ≤ (4 : ℕ).choose 2) (Nat.choose_le_choose 2 hn)
      have hpow : (2 : ℝ) ^ n.choose 2 = 8 * (2 : ℝ) ^ (n.choose 2 - 3) := by
        conv_lhs => rw [show n.choose 2 = 3 + (n.choose 2 - 3) by omega, pow_add]
        norm_num
      have hnat : (#ℱ : ℝ) ≤ (2 : ℝ) ^ (n.choose 2 - 3) := by
        exact_mod_cast h n hn ℱ hℱ
      rw [hpow]
      linarith
    · rw [eq_empty_of_isSubgraphIntersecting_pathGraph_four_of_lt (by omega) hℱ, card_empty,
        Nat.cast_zero]
      positivity

/-! ### 2. Structure & `P_4`-Intersection of `christofidesHostFamily` -/

/-- Every graph in `christofidesHostFamily` is a subgraph of `christofidesHostGraph`. -/
theorem christofidesHostFamily_le :
    ∀ ⦃F : SimpleGraph (Fin 6)⦄, F ∈ christofidesHostFamily → F ≤ christofidesHostGraph :=
  fun _ hF ↦ (mem_christofidesHostFamily.mp hF).1

/-- `christofidesHostFamily` is upward closed inside `christofidesHostGraph`: any graph `B`
between a member `A ∈ christofidesHostFamily` and `christofidesHostGraph` also belongs to
`christofidesHostFamily`. -/
theorem christofidesHostFamily_upward_closed :
    ∀ ⦃A B : SimpleGraph (Fin 6)⦄,
      A ∈ christofidesHostFamily → A ≤ B → B ≤ christofidesHostGraph →
        B ∈ christofidesHostFamily := by
  intro A B hA hAB hBG
  rw [mem_christofidesHostFamily] at hA ⊢
  refine ⟨hBG, ?_⟩
  rcases hA.2 with h5 | ⟨h01, w, hw, hall⟩
  · left
    exact h5.trans (Set.ncard_le_ncard (Set.sdiff_subset_sdiff_left (edgeSet_mono hAB)))
  · right
    exact ⟨hAB h01, w, hw, fun u hu v hv hvw ↦ hAB (hall u hu v hv hvw)⟩

/-- The full 7-edge host graph `christofidesHostGraph` belongs to `christofidesHostFamily`. -/
theorem christofidesHostGraph_mem_christofidesHostFamily :
    christofidesHostGraph ∈ christofidesHostFamily := by
  rw [mem_christofidesHostFamily_edgeFinset]
  refine ⟨le_rfl, Or.inl ?_⟩
  rw [Finset.card_erase_of_mem (by decide), card_edgeFinset_christofidesHostGraph]
  omega

/-- The empty graph on `Fin 6` does not belong to `christofidesHostFamily`. -/
theorem bot_notMem_christofidesHostFamily :
    (⊥ : SimpleGraph (Fin 6)) ∉ christofidesHostFamily := by
  rw [mem_christofidesHostFamily]
  simp

private lemma pathGraph_four_isContained_of_chain {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) : pathGraph 4 ⊑ G := by
  let f : Fin 4 → V := ![a, b, c, d]
  have hf_adj : ∀ {i j : Fin 4}, (pathGraph 4).Adj i j → G.Adj (f i) (f j) := fun {i j} _ ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [pathGraph_adj, f, hab.symm, hbc.symm, hcd.symm]
  have hf_inj : Function.Injective f := fun i j _ ↦ by
    fin_cases i <;> fin_cases j <;>
      simp_all [f, hab.ne, hab.ne', hbc.ne, hbc.ne', hcd.ne, hcd.ne', hac.symm, had.symm,
        hbd.symm]
  exact ⟨⟨⟨f, hf_adj⟩, hf_inj⟩⟩

private lemma pathGraph_four_of_bipartite_hub_and_edge {G : SimpleGraph (Fin 6)} {x y : Fin 6}
    (hy : y = 3 ∨ y = 4 ∨ y = 5) (hxy : x ≠ y)
    (h1x : G.Adj 1 x) (h2x : G.Adj 2 x) (hy12 : G.Adj 1 y ∨ G.Adj 2 y) :
    pathGraph 4 ⊑ G := by
  have hy1 : y ≠ 1 := by rcases hy with rfl | rfl | rfl <;> decide
  have hy2 : y ≠ 2 := by rcases hy with rfl | rfl | rfl <;> decide
  rcases hy12 with h1y | h2y
  · exact pathGraph_four_isContained_of_chain h1y.symm h1x h2x.symm hxy.symm hy2 (by decide)
  · exact pathGraph_four_isContained_of_chain h2y.symm h2x h1x.symm hxy.symm hy1 (by decide)

private lemma christofidesHostGraph_edgeFinset_erase :
    christofidesHostGraph.edgeFinset.erase s(0, 1) =
      {s(1, 3), s(2, 3), s(1, 4), s(2, 4), s(1, 5), s(2, 5)} := by
  decide

private lemma card_edgeFinset_erase_eq_sum {G : SimpleGraph (Fin 6)} [DecidableRel G.Adj]
    (hG : G ≤ christofidesHostGraph) :
    #(G.edgeFinset.erase s(0, 1)) =
      (if G.Adj 1 3 then 1 else 0) + (if G.Adj 2 3 then 1 else 0) +
      (if G.Adj 1 4 then 1 else 0) + (if G.Adj 2 4 then 1 else 0) +
      (if G.Adj 1 5 then 1 else 0) + (if G.Adj 2 5 then 1 else 0) := by
  have hfilt : G.edgeFinset.erase s(0, 1) =
      (christofidesHostGraph.edgeFinset.erase s(0, 1)).filter (· ∈ G.edgeFinset) := by
    ext e
    simp only [Finset.mem_erase, Finset.mem_filter]
    exact ⟨fun ⟨hne, he⟩ ↦ ⟨⟨hne, edgeFinset_mono hG he⟩, he⟩, fun ⟨⟨hne, _⟩, he⟩ ↦ ⟨hne, he⟩⟩
  rw [hfilt, christofidesHostGraph_edgeFinset_erase, Finset.card_filter]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [mem_edgeFinset, mem_edgeSet]
  omega

private lemma pathGraph_four_of_three_c4_edges {G : SimpleGraph (Fin 6)} [DecidableRel G.Adj]
    {y z : Fin 6} (hy : y = 3 ∨ y = 4 ∨ y = 5) (hz : z = 3 ∨ z = 4 ∨ z = 5) (hyz : y ≠ z)
    (h3 : 3 ≤ (if G.Adj 1 y then 1 else 0) + (if G.Adj 2 y then 1 else 0) +
      (if G.Adj 1 z then 1 else 0) + (if G.Adj 2 z then 1 else 0)) :
    pathGraph 4 ⊑ G := by
  by_cases hy_both : G.Adj 1 y ∧ G.Adj 2 y
  · have hz_one : G.Adj 1 z ∨ G.Adj 2 z := by
      by_contra hnot
      simp only [not_or] at hnot
      simp only [hnot.1, hnot.2, ↓reduceIte] at h3
      split_ifs at h3 <;> omega
    exact pathGraph_four_of_bipartite_hub_and_edge hz hyz hy_both.1 hy_both.2 hz_one
  · have hy_le : (if G.Adj 1 y then 1 else 0) + (if G.Adj 2 y then 1 else 0) ≤ 1 := by
      by_cases h1 : G.Adj 1 y <;> by_cases h2 : G.Adj 2 y <;> simp_all
    have hz_both : G.Adj 1 z ∧ G.Adj 2 z := by
      by_cases h1 : G.Adj 1 z <;> by_cases h2 : G.Adj 2 z <;> simp_all <;> omega
    have hy_one : G.Adj 1 y ∨ G.Adj 2 y := by
      by_cases h1 : G.Adj 1 y <;> by_cases h2 : G.Adj 2 y <;> simp_all
    exact pathGraph_four_of_bipartite_hub_and_edge hy hyz.symm hz_both.1 hz_both.2 hy_one

private lemma pathGraph_four_of_four_bipartite_edges {G : SimpleGraph (Fin 6)} [DecidableRel G.Adj]
    (hG : G ≤ christofidesHostGraph) (h4 : 4 ≤ #(G.edgeFinset.erase s(0, 1))) :
    pathGraph 4 ⊑ G := by
  rw [card_edgeFinset_erase_eq_sum hG] at h4
  by_cases h3 : G.Adj 1 3 ∧ G.Adj 2 3
  · have h45 : (G.Adj 1 4 ∨ G.Adj 2 4) ∨ (G.Adj 1 5 ∨ G.Adj 2 5) := by
      by_contra hnot
      simp only [not_or] at hnot
      simp only [hnot.1.1, hnot.1.2, hnot.2.1, hnot.2.2, ↓reduceIte] at h4
      split_ifs at h4 <;> omega
    rcases h45 with h4e | h5e
    · exact pathGraph_four_of_bipartite_hub_and_edge (Or.inr (Or.inl rfl))
        (by decide) h3.1 h3.2 h4e
    · exact pathGraph_four_of_bipartite_hub_and_edge (Or.inr (Or.inr rfl))
        (by decide) h3.1 h3.2 h5e
  · have h3_le : (if G.Adj 1 3 then 1 else 0) + (if G.Adj 2 3 then 1 else 0) ≤ 1 := by
      by_cases ha : G.Adj 1 3 <;> by_cases hb : G.Adj 2 3 <;> simp_all
    exact pathGraph_four_of_three_c4_edges (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
      (by decide) (by omega)

private lemma pathGraph_four_of_c4_outside {F₁ F₂ : SimpleGraph (Fin 6)} [DecidableRel F₁.Adj]
    {w y z : Fin 6} (hy : y = 3 ∨ y = 4 ∨ y = 5) (hz : z = 3 ∨ z = 4 ∨ z = 5)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    (h3 : 3 ≤ (if F₁.Adj 1 y then 1 else 0) + (if F₁.Adj 2 y then 1 else 0) +
      (if F₁.Adj 1 z then 1 else 0) + (if F₁.Adj 2 z then 1 else 0))
    (hall : ∀ u : Fin 6, (u = 1 ∨ u = 2) →
      ∀ v : Fin 6, (v = 3 ∨ v = 4 ∨ v = 5) → v ≠ w → F₂.Adj u v) :
    pathGraph 4 ⊑ F₁ ⊓ F₂ := by
  classical
  have h1y : (F₁ ⊓ F₂).Adj 1 y ↔ F₁.Adj 1 y := and_iff_left (hall 1 (Or.inl rfl) y hy hyw)
  have h2y : (F₁ ⊓ F₂).Adj 2 y ↔ F₁.Adj 2 y := and_iff_left (hall 2 (Or.inr rfl) y hy hyw)
  have h1z : (F₁ ⊓ F₂).Adj 1 z ↔ F₁.Adj 1 z := and_iff_left (hall 1 (Or.inl rfl) z hz hzw)
  have h2z : (F₁ ⊓ F₂).Adj 2 z ↔ F₁.Adj 2 z := and_iff_left (hall 2 (Or.inr rfl) z hz hzw)
  exact pathGraph_four_of_three_c4_edges (G := F₁ ⊓ F₂) hy hz hyz
    (by simp only [h1y, h2y, h1z, h2z]; exact h3)

private lemma pathGraph_four_of_five_bipartite_and_c4 {F₁ F₂ : SimpleGraph (Fin 6)}
    [DecidableRel F₁.Adj]
    (hF₁ : F₁ ≤ christofidesHostGraph) (h5 : 5 ≤ #(F₁.edgeFinset.erase s(0, 1)))
    {w : Fin 6} (hw : w = 3 ∨ w = 4 ∨ w = 5)
    (hall : ∀ u : Fin 6, (u = 1 ∨ u = 2) →
      ∀ v : Fin 6, (v = 3 ∨ v = 4 ∨ v = 5) → v ≠ w → F₂.Adj u v) :
    pathGraph 4 ⊑ F₁ ⊓ F₂ := by
  rw [card_edgeFinset_erase_eq_sum hF₁] at h5
  rcases hw with rfl | rfl | rfl
  · have hw_le : (if F₁.Adj 1 3 then 1 else 0) + (if F₁.Adj 2 3 then 1 else 0) ≤ 2 := by
      split_ifs <;> omega
    exact pathGraph_four_of_c4_outside (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
      (by decide) (by decide) (by decide) (by omega) hall
  · have hw_le : (if F₁.Adj 1 4 then 1 else 0) + (if F₁.Adj 2 4 then 1 else 0) ≤ 2 := by
      split_ifs <;> omega
    exact pathGraph_four_of_c4_outside (Or.inl rfl) (Or.inr (Or.inr rfl))
      (by decide) (by decide) (by decide) (by omega) hall
  · have hw_le : (if F₁.Adj 1 5 then 1 else 0) + (if F₁.Adj 2 5 then 1 else 0) ≤ 2 := by
      split_ifs <;> omega
    exact pathGraph_four_of_c4_outside (Or.inl rfl) (Or.inr (Or.inl rfl))
      (by decide) (by decide) (by decide) (by omega) hall

/-- The 17-graph family `christofidesHostFamily` on `christofidesHostGraph` is pairwise
`P_4`-intersecting. -/
theorem isSubgraphIntersecting_christofidesHostFamily :
    (pathGraph 4).IsSubgraphIntersecting (christofidesHostFamily : Set (SimpleGraph (Fin 6))) := by
  classical
  rw [isSubgraphIntersecting_iff]
  intro F₁ h₁ F₂ h₂
  obtain ⟨hF₁, hcond₁⟩ := mem_christofidesHostFamily_edgeFinset.mp (mem_coe.mp h₁)
  obtain ⟨hF₂, hcond₂⟩ := mem_christofidesHostFamily_edgeFinset.mp (mem_coe.mp h₂)
  rcases hcond₁ with h5₁ | ⟨h01₁, w₁, hw₁, hall₁⟩
  · rcases hcond₂ with h5₂ | ⟨_, w₂, hw₂, hall₂⟩
    · let E₁ := F₁.edgeFinset.erase s(0, 1)
      let E₂ := F₂.edgeFinset.erase s(0, 1)
      have hsub : E₁ ∪ E₂ ⊆ christofidesHostGraph.edgeFinset.erase s(0, 1) :=
        Finset.union_subset (Finset.erase_subset_erase _ (edgeFinset_mono hF₁))
          (Finset.erase_subset_erase _ (edgeFinset_mono hF₂))
      have hunion_le : #(E₁ ∪ E₂) ≤ 6 := by
        have hle := Finset.card_le_card hsub
        rw [christofidesHostGraph_edgeFinset_erase] at hle
        exact le_trans hle (by decide)
      have hinter_eq : E₁ ∩ E₂ = (F₁ ⊓ F₂).edgeFinset.erase s(0, 1) := by
        ext e
        simp only [Finset.mem_inter, Finset.mem_erase, mem_edgeFinset, edgeSet_inf,
          Set.mem_inter_iff, E₁, E₂]
        tauto
      have hcard_add := Finset.card_union_add_card_inter E₁ E₂
      have h4 : 4 ≤ #((F₁ ⊓ F₂).edgeFinset.erase s(0, 1)) := by
        rw [← hinter_eq]
        change 5 ≤ #E₁ at h5₁
        change 5 ≤ #E₂ at h5₂
        omega
      exact pathGraph_four_of_four_bipartite_edges (inf_le_of_left_le hF₁) (by convert h4)
    · exact pathGraph_four_of_five_bipartite_and_c4 hF₁ h5₁ hw₂ hall₂
  · rcases hcond₂ with h5₂ | ⟨h01₂, w₂, hw₂, hall₂⟩
    · rw [inf_comm]
      exact pathGraph_four_of_five_bipartite_and_c4 hF₂ h5₂ hw₁ hall₁
    · have hex : ∃ y : Fin 6, (y = 3 ∨ y = 4 ∨ y = 5) ∧ y ≠ w₁ ∧ y ≠ w₂ := by
        rcases hw₁ with rfl | rfl | rfl <;> rcases hw₂ with rfl | rfl | rfl <;>
          first
          | exact ⟨3, Or.inl rfl, by decide, by decide⟩
          | exact ⟨4, Or.inr (Or.inl rfl), by decide, by decide⟩
          | exact ⟨5, Or.inr (Or.inr rfl), by decide, by decide⟩
      obtain ⟨y, hy, hy₁, hy₂⟩ := hex
      have hy0 : (0 : Fin 6) ≠ y := by rcases hy with rfl | rfl | rfl <;> decide
      exact pathGraph_four_isContained_of_chain
        ⟨h01₁, h01₂⟩
        ⟨hall₁ 1 (Or.inl rfl) y hy hy₁, hall₂ 1 (Or.inl rfl) y hy hy₂⟩
        ⟨(hall₁ 2 (Or.inr rfl) y hy hy₁).symm, (hall₂ 2 (Or.inr rfl) y hy hy₂).symm⟩
        hy0 (by decide) (by decide)

/-! ### 3. The Christofides Family on `K_n`, Lower Bound, and Disproof -/

/-- The Christofides `P_4`-intersecting family on `Fin n` (`6 ≤ n`), obtained by extending
`christofidesHostFamily` along `Fin.castLEEmb hn : Fin 6 ↪ Fin n` to all supergraphs on `Fin n`. -/
noncomputable def christofidesFamily (n : ℕ) (hn : 6 ≤ n) : Finset (SimpleGraph (Fin n)) :=
  hostSupergraphFamily christofidesHostGraph (Fin.castLEEmb hn) christofidesHostFamily

/-- Definitional unfolding of `christofidesFamily`. -/
lemma christofidesFamily_def (n : ℕ) (hn : 6 ≤ n) :
    christofidesFamily n hn =
      hostSupergraphFamily christofidesHostGraph (Fin.castLEEmb hn) christofidesHostFamily := by
  rfl

/-- Simp membership characterization of `christofidesFamily`. -/
@[simp, grind =] theorem mem_christofidesFamily {n : ℕ} {hn : 6 ≤ n}
    {F : SimpleGraph (Fin n)} :
    F ∈ christofidesFamily n hn ↔
      ∃ F₀ ∈ christofidesHostFamily,
        F ⊓ christofidesHostGraph.map (Fin.castLEEmb hn) = F₀.map (Fin.castLEEmb hn) := by
  rw [christofidesFamily_def, mem_hostSupergraphFamily]

/-- Because `christofidesHostFamily` consists of subgraphs of `christofidesHostGraph` and is upward
closed in `christofidesHostGraph`, a graph `F : SimpleGraph (Fin n)` belongs to
`christofidesFamily n hn` if and only if `F` contains `F₀.map (Fin.castLEEmb hn)` for some
`F₀ ∈ christofidesHostFamily`. -/
theorem mem_christofidesFamily_iff_exists_map_le {n : ℕ} {hn : 6 ≤ n}
    {F : SimpleGraph (Fin n)} :
    F ∈ christofidesFamily n hn ↔
      ∃ F₀ ∈ christofidesHostFamily, F₀.map (Fin.castLEEmb hn) ≤ F := by
  rw [christofidesFamily_def,
    mem_hostSupergraphFamily_iff_exists_map_le christofidesHostFamily_le
      christofidesHostFamily_upward_closed]

/-- For every `n ≥ 6`, `christofidesFamily n hn` is a `P_4`-intersecting family of simple graphs on
`Fin n`. -/
theorem isSubgraphIntersecting_christofidesFamily {n : ℕ} (hn : 6 ≤ n) :
    (pathGraph 4).IsSubgraphIntersecting (christofidesFamily n hn : Set (SimpleGraph (Fin n))) := by
  rw [christofidesFamily_def]
  exact isSubgraphIntersecting_christofidesHostFamily.hostSupergraphFamily

/-- For `6 ≤ n`, the Christofides family on `Fin n` has exact cardinality
`17 * 2 ^ (n.choose 2 - 7)`. -/
theorem card_christofidesFamily {n : ℕ} (hn : 6 ≤ n) :
    #(christofidesFamily n hn) = 17 * 2 ^ (n.choose 2 - 7) := by
  rw [christofidesFamily_def, card_hostSupergraphFamily christofidesHostFamily_le,
    card_christofidesHostFamily, Fintype.card_fin, card_edgeFinset_christofidesHostGraph]

/-- Real-valued cardinality identity for `christofidesFamily n hn` (`6 ≤ n`):
`(#(christofidesFamily n hn) : ℝ) = (17 / 128) * 2 ^ n.choose 2`. -/
theorem card_christofidesFamily_real {n : ℕ} (hn : 6 ≤ n) :
    (#(christofidesFamily n hn) : ℝ) = (17 / 128 : ℝ) * 2 ^ n.choose 2 := by
  rw [christofidesFamily_def, card_hostSupergraphFamily_real christofidesHostFamily_le,
    card_christofidesHostFamily, Fintype.card_fin, card_edgeFinset_christofidesHostGraph]
  norm_num

/-- **Christofides's `P_4`-Intersecting Lower Bound**: for every `n ≥ 6`, there exists a
`P_4`-intersecting family `ℱ` of labeled simple graphs on `Fin n` with cardinality at least
`(17 / 128) * 2 ^ n.choose 2`. -/
theorem exists_pathFour_intersecting_ge_christofides {n : ℕ} (hn : 6 ≤ n) :
    ∃ ℱ : Finset (SimpleGraph (Fin n)),
      (pathGraph 4).IsSubgraphIntersecting (ℱ : Set (SimpleGraph (Fin n))) ∧
        (#ℱ : ℝ) ≥ (17 / 128 : ℝ) * 2 ^ n.choose 2 :=
  ⟨christofidesFamily n hn, isSubgraphIntersecting_christofidesFamily hn,
    (card_christofidesFamily_real hn).ge⟩

/-- For every `n ≥ 6`, `christofidesFamily n hn` strictly exceeds the baseline `P_4`-intersecting
family size `(1 / 8) * 2 ^ n.choose 2`. -/
theorem card_christofidesFamily_gt_trivial {n : ℕ} (hn : 6 ≤ n) :
    (#(christofidesFamily n hn) : ℝ) > (1 / 8 : ℝ) * 2 ^ n.choose 2 := by
  rw [card_christofidesFamily_real hn]
  have hpow : (0 : ℝ) < 2 ^ n.choose 2 := by positivity
  linarith

/-- Integer form of the strict improvement for `6 ≤ n`:
`2 ^ (n.choose 2 - 3) < #(christofidesFamily n hn)`. -/
theorem card_christofidesFamily_gt_two_pow_sub_three {n : ℕ} (hn : 6 ≤ n) :
    2 ^ (n.choose 2 - 3) < #(christofidesFamily n hn) := by
  have hch : 15 ≤ n.choose 2 :=
    le_trans (by decide : 15 ≤ (6 : ℕ).choose 2) (Nat.choose_le_choose 2 hn)
  rw [card_christofidesFamily hn,
    show n.choose 2 - 3 = 4 + (n.choose 2 - 7) by omega, pow_add]
  exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)

/-- Disproof of the Simonovits–Sós `P_4`-intersection conjecture, witnessed at `n = 6` by
`christofidesFamily 6 le_rfl`. -/
theorem not_simonovitsSosPathFourConjecture : ¬ SimonovitsSosPathFourConjecture := by
  rw [simonovitsSosPathFourConjecture_iff]
  push Not
  exact ⟨6, christofidesFamily 6 le_rfl, isSubgraphIntersecting_christofidesFamily le_rfl,
    card_christofidesFamily_gt_trivial le_rfl⟩

/-- General host-graph density lifting principle on `K_n`: if a finite host graph `G` admits an
`H`-intersecting family `𝒢` of subgraphs with edge-cube density
`(#𝒢 : ℝ) / 2 ^ #G.edgeFinset > (1 / 2 ^ #H.edgeFinset : ℝ)`, then for every
`n ≥ Fintype.card U` there is an `H`-intersecting family on `Fin n` of cardinality
`(#𝒢 : ℝ) / 2 ^ #G.edgeFinset * 2 ^ n.choose 2`, strictly exceeding the baseline bound
`(1 / 2 ^ #H.edgeFinset : ℝ) * 2 ^ n.choose 2`. -/
theorem exists_intersecting_gt_trivial_of_host_family {W U : Type*} [Fintype W] [Fintype U]
    (H : SimpleGraph W) [DecidableRel H.Adj] (G : SimpleGraph U) [DecidableRel G.Adj]
    (𝒢 : Finset (SimpleGraph U)) (hsub : ∀ ⦃F₀⦄, F₀ ∈ 𝒢 → F₀ ≤ G)
    (h𝒢 : H.IsSubgraphIntersecting (𝒢 : Set (SimpleGraph U)))
    (hdens : (1 / 2 ^ #H.edgeFinset : ℝ) < (#𝒢 : ℝ) / 2 ^ #G.edgeFinset)
    {n : ℕ} (hn : Fintype.card U ≤ n) :
    ∃ ℱ : Finset (SimpleGraph (Fin n)),
      H.IsSubgraphIntersecting (ℱ : Set (SimpleGraph (Fin n))) ∧
        (#ℱ : ℝ) = (#𝒢 : ℝ) / 2 ^ #G.edgeFinset * 2 ^ n.choose 2 ∧
          (1 / 2 ^ #H.edgeFinset : ℝ) * 2 ^ n.choose 2 < (#ℱ : ℝ) := by
  let ι : U ↪ Fin n := (Fintype.equivFin U).toEmbedding.trans (Fin.castLEEmb hn)
  refine ⟨hostSupergraphFamily G ι 𝒢, h𝒢.hostSupergraphFamily, ?_, ?_⟩
  · simpa [Fintype.card_fin] using card_hostSupergraphFamily_real (ι := ι) hsub
  · rw [card_hostSupergraphFamily_real (ι := ι) hsub, Fintype.card_fin]
    exact mul_lt_mul_of_pos_right hdens (by positivity)

/-- Joint-hypothesis non-vacuity witness for `exists_intersecting_gt_trivial_of_host_family`:
the 7-edge host graph `christofidesHostGraph` and its 17-graph family `christofidesHostFamily`
simultaneously satisfy all hypotheses of the host-density lifting principle for `H = pathGraph 4`
at `n = 6`. -/
theorem christofides_host_density_lifting_witness :
    (∀ ⦃F₀ : SimpleGraph (Fin 6)⦄, F₀ ∈ christofidesHostFamily → F₀ ≤ christofidesHostGraph) ∧
    (pathGraph 4).IsSubgraphIntersecting
      (christofidesHostFamily : Set (SimpleGraph (Fin 6))) ∧
    (1 / 2 ^ #(pathGraph 4).edgeFinset : ℝ) <
      (#christofidesHostFamily : ℝ) / 2 ^ #christofidesHostGraph.edgeFinset ∧
    Fintype.card (Fin 6) ≤ 6 := by
  refine ⟨christofidesHostFamily_le, isSubgraphIntersecting_christofidesHostFamily, ?_, by simp⟩
  rw [card_edgeFinset_pathGraph_four, card_christofidesHostFamily,
    card_edgeFinset_christofidesHostGraph]
  norm_num

end Papers.arxiv_2510_18064

end

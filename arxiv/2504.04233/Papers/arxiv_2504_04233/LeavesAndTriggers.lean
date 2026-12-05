module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karin R. Saoub, Michael Weselcouch, Trey
   Wilhoit, Jackson Wills, "The Flood Polynomial of a Graph", arXiv:2504.04233,
   https://arxiv.org/abs/2504.04233. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import Mathlib.Algebra.Polynomial.Div
public import Papers.arxiv_2504_04233.Paths

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Combinatorics.SimpleGraph.Sum

/-!
# Properties Determined by the Flood Polynomial: Leaves, Triggers, and Free Vertices

Formalizes Section 3 (through Subsection 3.2) of `arXiv:2504.04233`: properties determined by the
flood polynomial (`card`, `floodFinsets.card`), counterexamples for connectedness and minimal
flooding cascade sets ($P_2$ vs $P_1 \oplus P_1$, $P_8$ vs $P_4 \oplus O_4$), isolated points,
leaves, triggers and their enumeration from $c_{n-1}$ and $c_{n-2}$, and free vertices together
with the $(x + 1)^{|\mathcal{S}|} \mid F_G(x)$ divisibility theorem and counterexamples.

## Main declarations

- **Section 3.0 properties and examples**:
  `Papers.«arxiv-2504.04233».card_eq_natDegree_floodPolynomial`, `card_eq_of_floodPolynomial_eq`,
  `card_floodFinsets_eq_eval_one_floodPolynomial`, `card_floodFinsets_eq_of_floodPolynomial_eq`,
  `two_element_graphs_example`, `minimal_flooding_cascade_sets_example`.
- **Isolated points and leaves**: `isolatedFinset`, `isolatedOrLeafFinset`,
  `isIsolated_or_isLeaf_iff_ncard_neighborSet_le_one`, `isIsolated_or_isLeaf_iff_degree_le_one`,
  `card_isolatedOrLeafFinset_eq_sub_coeff_floodPolynomial`,
  `card_isolatedOrLeafFinset_eq_of_floodPolynomial_eq`,
  `isolatedOrLeaf_mem_of_isFloodingCascadeSet`, `isolatedOrLeafFinset_subset_of_mem_floodFinsets`.
- **Triggers**: `IsTrigger`, `triggersFinset`, `triggerExampleGraph`,
  `isFloodingCascadeSet_compl_pair_iff_not_isTrigger`, `not_isFloodingCascadeSet_of_isTrigger`,
  `card_triggersFinset_eq`, `card_triggersFinset_eq_of_floodPolynomial_eq`.
- **Free vertices**: `IsFreeVertex`, `freeVertexFinset`, `isFreeVertex_of_two_leafNeighbors`,
  `X_add_one_pow_card_freeVertexFinset_dvd_floodPolynomial`,
  `card_freeVertexFinset_le_rootMultiplicity_neg_one`, `freeVertexExampleGraph`,
  `free_vertices_example`.

## Source correspondence

Formalizes Section 3 (`\label{numvertices}`, `\label{size of graph}`,
`\label{minimal flooding cascade sets example}`, `\label{2 element graphs}`), Subsection 3.1
(`\label{numleaves}`, `\label{leaves}`, `\label{leaves in cascade set}`, `\label{deftrigger}`,
`\label{trigger flood}`, `\label{Jackson Cor}`, `\label{triggers}`), and Subsection 3.2
(`\label{free vertex example}`, `\label{free vertex theorem}`, `\label{free vertices example}`) of
`arXiv:2504.04233` (`main.tex`).
-/

@[expose] public section

namespace Papers.arxiv_2504_04233

open SimpleGraph

section Section30

variable {V W : Type*}

private lemma cascadeStep_eq_univ_floods {G : SimpleGraph V} {C : Set V}
    (h : cascadeStep G C = Set.univ) : IsFloodingCascadeSet G C := by
  rw [← isFloodingCascadeSet_cascadeStep_iff, h]; exact isFloodingCascadeSet_univ G

/-- The number of vertices of `G` equals the degree of `floodPolynomial G`. -/
theorem card_eq_natDegree_floodPolynomial [Fintype V] (G : SimpleGraph V) :
    Fintype.card V = (floodPolynomial G).natDegree := (natDegree_floodPolynomial G).symm

/-- Two finite graphs with equal flood polynomials have the same number of vertices. -/
theorem card_eq_of_floodPolynomial_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (h : floodPolynomial G = floodPolynomial H) :
    Fintype.card V = Fintype.card W := by
  rw [card_eq_natDegree_floodPolynomial G, h, card_eq_natDegree_floodPolynomial H]

/-- The number of flooding cascade finsets of `G` equals `(floodPolynomial G).eval 1`. -/
theorem card_floodFinsets_eq_eval_one_floodPolynomial [Fintype V] (G : SimpleGraph V) :
    ((floodFinsets G).card : ℤ) = (floodPolynomial G).eval 1 := (eval_one_floodPolynomial G).symm

/-- Two finite graphs with equal flood polynomials have the same number of flooding sets. -/
theorem card_floodFinsets_eq_of_floodPolynomial_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (h : floodPolynomial G = floodPolynomial H) :
    (floodFinsets G).card = (floodFinsets H).card :=
  Int.natCast_inj.mp <| (card_floodFinsets_eq_eval_one_floodPolynomial G).trans
    (by rw [h, ← card_floodFinsets_eq_eval_one_floodPolynomial H])

private lemma minimalFloodFinsets_eq_filter {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    minimalFloodFinsets G = Finset.univ.filter fun C : Finset (Fin n) ↦
      cascadeFinsetSeq G C n = Finset.univ ∧
        ∀ K ∈ C.powerset, cascadeFinsetSeq G K n = Finset.univ → K = C := by
  ext C; rw [mem_minimalFloodFinsets_iff_floodFinsets, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, mem_floodFinsets, Finset.mem_powerset]
  simp_rw [isFloodingCascadeSet_coe_iff_cascadeFinsetSeq, Fintype.card_fin]
  exact and_congr_right fun _ ↦ ⟨fun h K hKC hKf ↦ h K hKf hKC, fun h K hKf hKC ↦ h K hKC hKf⟩

private lemma eq_of_minimalFloodFinsets_cover [Fintype V] {G : SimpleGraph V}
    {S : Finset (Finset V)} (hflood : ∀ M ∈ S, M ∈ floodFinsets G)
    (hantichain : ∀ M ∈ S, ∀ N ∈ S, N ⊆ M → N = M)
    (hcover : ∀ C ∈ floodFinsets G, ∃ M ∈ S, M ⊆ C) : minimalFloodFinsets G = S := by
  ext M; rw [mem_minimalFloodFinsets_iff_floodFinsets]
  refine ⟨fun ⟨hMf, hmin⟩ ↦ ?_, fun hM ↦ ⟨hflood M hM, fun K hKf hKM ↦ ?_⟩⟩
  · obtain ⟨N, hNS, hNM⟩ := hcover M hMf; exact (hmin N (hflood N hNS) hNM) ▸ hNS
  · obtain ⟨N, hNS, hNK⟩ := hcover K hKf
    exact Finset.Subset.antisymm hKM (hantichain M hM N hNS (hNK.trans hKM) ▸ hNK)

private lemma mem_floodFinsets_disjSum_iff [Fintype V] [Fintype W] {H : SimpleGraph V}
    {K : SimpleGraph W} {A : Finset V} {B : Finset W} :
    A.disjSum B ∈ floodFinsets (H ⊕g K) ↔ A ∈ floodFinsets H ∧ B ∈ floodFinsets K := by
  have hl : (A : Set V) = Sum.inl ⁻¹' ((A.disjSum B : Finset (V ⊕ W)) : Set (V ⊕ W)) := by
    ext; simp
  have hr : (B : Set W) = Sum.inr ⁻¹' ((A.disjSum B : Finset (V ⊕ W)) : Set (V ⊕ W)) := by
    ext; simp
  simp only [mem_floodFinsets, isFloodingCascadeSet_sum_iff, ← hl, ← hr]

private lemma disjSum_subset_disjSum {A A' : Finset V} {B B' : Finset W}
    (hA : A ⊆ A') (hB : B ⊆ B') : A.disjSum B ⊆ A'.disjSum B' := by
  rintro (a | b) hz
  · rw [← Finset.mem_toLeft, Finset.toLeft_disjSum] at hz ⊢; exact hA hz
  · rw [← Finset.mem_toRight, Finset.toRight_disjSum] at hz ⊢; exact hB hz

/-- Characterization of `minimalFloodFinsets (H ⊕g K)` as pairwise disjoint sums of minimal
flooding cascade finsets of `H` and `K`. -/
theorem mem_minimalFloodFinsets_sum_iff [Fintype V] [Fintype W] (H : SimpleGraph V)
    (K : SimpleGraph W) (C : Finset (V ⊕ W)) :
    C ∈ minimalFloodFinsets (H ⊕g K) ↔
      C.toLeft ∈ minimalFloodFinsets H ∧ C.toRight ∈ minimalFloodFinsets K := by
  classical
  have hCeq : C.toLeft.disjSum C.toRight = C := Finset.toLeft_disjSum_toRight
  simp only [mem_minimalFloodFinsets_iff_floodFinsets]
  rw [show C ∈ floodFinsets (H ⊕g K) ↔ C.toLeft ∈ floodFinsets H ∧ C.toRight ∈ floodFinsets K by
    rw [← mem_floodFinsets_disjSum_iff, hCeq]]
  refine ⟨fun ⟨⟨hL, hR⟩, hmin⟩ ↦ ⟨⟨hL, fun A hAf hAL ↦ ?_⟩, ⟨hR, fun B hBf hBR ↦ ?_⟩⟩,
    fun ⟨⟨hL, hminL⟩, ⟨hR, hminR⟩⟩ ↦ ⟨⟨hL, hR⟩, fun D hDf hDC ↦ ?_⟩⟩
  · simpa [Finset.toLeft_disjSum] using congrArg Finset.toLeft
      (hmin _ (mem_floodFinsets_disjSum_iff.mpr ⟨hAf, hR⟩)
        ((disjSum_subset_disjSum hAL (Finset.Subset.refl _)).trans_eq hCeq))
  · simpa [Finset.toRight_disjSum] using congrArg Finset.toRight
      (hmin _ (mem_floodFinsets_disjSum_iff.mpr ⟨hL, hBf⟩)
        ((disjSum_subset_disjSum (Finset.Subset.refl _) hBR).trans_eq hCeq))
  · have hD := mem_floodFinsets_disjSum_iff.mp (by rwa [Finset.toLeft_disjSum_toRight])
    have hl := hminL D.toLeft hD.1 fun _ hx ↦ Finset.mem_toLeft.mpr (hDC (Finset.mem_toLeft.mp hx))
    have hr := hminR D.toRight hD.2 fun _ hy ↦
      Finset.mem_toRight.mpr (hDC (Finset.mem_toRight.mp hy))
    rw [← Finset.toLeft_disjSum_toRight (u := D), ← hCeq, hl, hr]

/-- Explicit finset formula for `minimalFloodFinsets (H ⊕g K)`. -/
theorem minimalFloodFinsets_sum [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) :
    minimalFloodFinsets (H ⊕g K) =
      (minimalFloodFinsets H ×ˢ minimalFloodFinsets K).image fun p ↦ p.1.disjSum p.2 := by
  ext C; rw [mem_minimalFloodFinsets_sum_iff, Finset.mem_image]
  refine ⟨fun ⟨hL, hR⟩ ↦ ⟨(C.toLeft, C.toRight), Finset.mem_product.mpr ⟨hL, hR⟩,
      Finset.toLeft_disjSum_toRight⟩, ?_⟩
  rintro ⟨⟨A, B⟩, hAB, rfl⟩; rw [Finset.mem_product] at hAB
  simpa [Finset.toLeft_disjSum, Finset.toRight_disjSum] using hAB

private lemma floodFibPoly_three : floodFibPoly 3 = Polynomial.X ^ 3 + Polynomial.X ^ 2 := by
  rw [floodFibPoly_add_two 1, floodFibPoly_two, floodFibPoly_one]; ring

private lemma floodFibPoly_four : floodFibPoly 4 = Polynomial.X ^ 4 + 2 * Polynomial.X ^ 3 := by
  rw [floodFibPoly_add_two 2, floodFibPoly_three, floodFibPoly_two]; ring

private lemma floodFibPoly_five :
    floodFibPoly 5 = Polynomial.X ^ 5 + 3 * Polynomial.X ^ 4 + Polynomial.X ^ 3 := by
  rw [floodFibPoly_add_two 3, floodFibPoly_four, floodFibPoly_three]; ring

private lemma floodFibPoly_six :
    floodFibPoly 6 = Polynomial.X ^ 6 + 4 * Polynomial.X ^ 5 + 3 * Polynomial.X ^ 4 := by
  rw [floodFibPoly_add_two 4, floodFibPoly_five, floodFibPoly_four]; ring

/-- Example `\label{2 element graphs}`: `pathGraph 2` and `pathGraph 1 ⊕g pathGraph 1` both
have flood polynomial $x^2$, while `pathGraph 2` is connected and `pathGraph 1 ⊕g pathGraph 1`
is disconnected. -/
theorem two_element_graphs_example :
    floodPolynomial (pathGraph 2) = Polynomial.X ^ 2 ∧
      floodPolynomial (pathGraph 1 ⊕g pathGraph 1) = Polynomial.X ^ 2 ∧
      (pathGraph 2).Connected ∧ ¬ (pathGraph 1 ⊕g pathGraph 1).Connected := by
  refine ⟨floodPolynomial_pathGraph_two, ?_, connected_pathGraph.mpr (by decide), not_connected_sum⟩
  rw [floodPolynomial_sum, floodPolynomial_pathGraph_one, sq]

/-- The flood polynomial of `pathGraph 8` is $x^8 + 6x^7 + 10x^6 + 4x^5$. -/
theorem floodPolynomial_pathGraph_eight :
    floodPolynomial (pathGraph 8) =
      Polynomial.X ^ 8 + 6 * Polynomial.X ^ 7 + 10 * Polynomial.X ^ 6 + 4 * Polynomial.X ^ 5 := by
  have h7 : floodFibPoly 7 =
      Polynomial.X ^ 7 + 5 * Polynomial.X ^ 6 + 6 * Polynomial.X ^ 5 + Polynomial.X ^ 4 := by
    rw [floodFibPoly_add_two 5, floodFibPoly_six, floodFibPoly_five]; ring
  rw [floodPolynomial_pathGraph_eq_floodFibPoly (by decide), floodFibPoly_add_two 6, h7,
    floodFibPoly_six]; ring

/-- The flood polynomial of `pathGraph 4 ⊕g cycleGraph 4` is $x^8 + 6x^7 + 10x^6 + 4x^5$. -/
theorem floodPolynomial_pathGraph_four_sum_cycleGraph_four :
    floodPolynomial (pathGraph 4 ⊕g cycleGraph 4) =
      Polynomial.X ^ 8 + 6 * Polynomial.X ^ 7 + 10 * Polynomial.X ^ 6 + 4 * Polynomial.X ^ 5 := by
  rw [floodPolynomial_sum, floodPolynomial_pathGraph_eq_floodFibPoly (by decide), floodFibPoly_four,
    floodPolynomial_cycleGraph_four]; ring

private lemma mem_floodFinsets_pathGraph_iff_fin {n : ℕ} (hn : 1 ≤ n) (C : Finset (Fin n)) :
    C ∈ floodFinsets (pathGraph n) ↔
      ((⟨0, hn⟩ : Fin n) ∈ C ∧ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ∈ C) ∧
        ∀ i : Fin (n - 1), (⟨i.1, by omega⟩ : Fin n) ∈ C ∨ ⟨i.1 + 1, by omega⟩ ∈ C := by
  rw [mem_floodFinsets, isFloodingCascadeSet_pathGraph_iff, hasPathFloodProperty_iff]
  exact and_congr ⟨fun h ↦ h hn, fun h _ ↦ h⟩
    ⟨fun h i ↦ h i.1 (by omega), fun h i hi ↦ h ⟨i, by omega⟩⟩

/-- The five minimal flooding cascade finsets of `pathGraph 8`. -/
theorem minimalFloodFinsets_pathGraph_eight :
    minimalFloodFinsets (pathGraph 8) =
      {{0, 1, 3, 4, 6, 7}, {0, 2, 4, 6, 7}, {0, 1, 3, 5, 7},
       {0, 2, 4, 5, 7}, {0, 2, 3, 5, 7}} := by
  refine eq_of_minimalFloodFinsets_cover ?_ ?_ ?_
  · intro M hM; rw [mem_floodFinsets_pathGraph_iff_fin (by decide)]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hM
    rcases hM with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro M hM N hN hNM
    simp only [Finset.mem_insert, Finset.mem_singleton] at hM hN
    rcases hM with rfl | rfl | rfl | rfl | rfl <;>
      rcases hN with rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact absurd hNM (by decide)
  · intro C hC
    obtain ⟨⟨h0, h7⟩, hcon⟩ := (mem_floodFinsets_pathGraph_iff_fin (by decide) C).mp hC
    change (0 : Fin 8) ∈ C at h0; change (7 : Fin 8) ∈ C at h7
    have h12 : (1 : Fin 8) ∈ C ∨ 2 ∈ C := hcon 1; have h23 : (2 : Fin 8) ∈ C ∨ 3 ∈ C := hcon 2
    have h34 : (3 : Fin 8) ∈ C ∨ 4 ∈ C := hcon 3; have h45 : (4 : Fin 8) ∈ C ∨ 5 ∈ C := hcon 4
    have h56 : (5 : Fin 8) ∈ C ∨ 6 ∈ C := hcon 5
    by_cases h3 : (3 : Fin 8) ∈ C <;> by_cases h5 : (5 : Fin 8) ∈ C
    · by_cases h1 : (1 : Fin 8) ∈ C
      · exact ⟨{0, 1, 3, 5, 7}, by decide, by simp [Finset.insert_subset_iff, h0, h1, h3, h5, h7]⟩
      · exact ⟨{0, 2, 3, 5, 7}, by decide, by simp [Finset.insert_subset_iff,
          h0, h12.resolve_left h1, h3, h5, h7]⟩
    · by_cases h1 : (1 : Fin 8) ∈ C
      · exact ⟨{0, 1, 3, 4, 6, 7}, by decide, by simp [Finset.insert_subset_iff,
          h0, h1, h3, h45.resolve_right h5, h56.resolve_left h5, h7]⟩
      · exact ⟨{0, 2, 4, 6, 7}, by decide, by simp [Finset.insert_subset_iff,
          h0, h12.resolve_left h1, h45.resolve_right h5, h56.resolve_left h5, h7]⟩
    · exact ⟨{0, 2, 4, 5, 7}, by decide, by simp [Finset.insert_subset_iff,
        h0, h23.resolve_right h3, h34.resolve_left h3, h5, h7]⟩
    · exact ⟨{0, 2, 4, 6, 7}, by decide, by simp [Finset.insert_subset_iff,
        h0, h23.resolve_right h3, h34.resolve_left h3, h56.resolve_left h5, h7]⟩

/-- The four minimal flooding cascade finsets of `pathGraph 4 ⊕g cycleGraph 4`. -/
theorem minimalFloodFinsets_pathGraph_four_sum_cycleGraph_four :
    minimalFloodFinsets (pathGraph 4 ⊕g cycleGraph 4) =
      {({0, 1, 3} : Finset (Fin 4)).disjSum {0, 2}, ({0, 1, 3} : Finset (Fin 4)).disjSum {1, 3},
       ({0, 2, 3} : Finset (Fin 4)).disjSum {0, 2},
       ({0, 2, 3} : Finset (Fin 4)).disjSum {1, 3}} := by
  have hp4 : minimalFloodFinsets (pathGraph 4) = {{0, 1, 3}, {0, 2, 3}} := by
    rw [minimalFloodFinsets_eq_filter]; decide
  have hc4 : minimalFloodFinsets (cycleGraph 4) = {{0, 2}, {1, 3}} := by
    rw [minimalFloodFinsets_eq_filter]; decide
  rw [minimalFloodFinsets_sum, hp4, hc4]
  ext C; simp only [Finset.mem_image, Finset.mem_product, Finset.mem_insert,
    Finset.mem_singleton, Prod.exists]
  refine ⟨fun ⟨A, B, hAB, hC⟩ ↦ by rcases hAB with ⟨rfl | rfl, rfl | rfl⟩ <;> simp [← hC], ?_⟩
  rintro (rfl | rfl | rfl | rfl) <;>
    first | exact ⟨{0, 1, 3}, {0, 2}, by simp, rfl⟩ | exact ⟨{0, 1, 3}, {1, 3}, by simp, rfl⟩
          | exact ⟨{0, 2, 3}, {0, 2}, by simp, rfl⟩ | exact ⟨{0, 2, 3}, {1, 3}, by simp, rfl⟩

/-- Example `\label{minimal flooding cascade sets example}`: `pathGraph 8` and
`pathGraph 4 ⊕g cycleGraph 4` share the flood polynomial $x^8 + 6x^7 + 10x^6 + 4x^5$, yet have
$5 \neq 4$ minimal flooding cascade sets. -/
theorem minimal_flooding_cascade_sets_example :
    floodPolynomial (pathGraph 8) = floodPolynomial (pathGraph 4 ⊕g cycleGraph 4) ∧
      (minimalFloodFinsets (pathGraph 8)).card = 5 ∧
      (minimalFloodFinsets (pathGraph 4 ⊕g cycleGraph 4)).card = 4 ∧
      (minimalFloodFinsets (pathGraph 8)).card ≠
        (minimalFloodFinsets (pathGraph 4 ⊕g cycleGraph 4)).card := by
  refine ⟨floodPolynomial_pathGraph_eight.trans
      floodPolynomial_pathGraph_four_sum_cycleGraph_four.symm,
    by rw [minimalFloodFinsets_pathGraph_eight]; decide,
    by rw [minimalFloodFinsets_pathGraph_four_sum_cycleGraph_four]; decide, ?_⟩
  rw [minimalFloodFinsets_pathGraph_eight, minimalFloodFinsets_pathGraph_four_sum_cycleGraph_four]
  decide

end Section30

section IsolatedLeavesAndTriggers

variable {V W : Type*}

private lemma card_eq_of_equiv_mem (e : V ≃ W)
    {s : Finset V} {t : Finset W} (h : ∀ v, v ∈ s ↔ e v ∈ t) : s.card = t.card :=
  Finset.card_bij (fun v _ ↦ e v) (fun v hv ↦ (h v).mp hv) (fun _ _ _ _ he ↦ e.injective he)
    fun w hw ↦ ⟨e.symm w, (h (e.symm w)).mpr (by simpa using hw), e.apply_symm_apply w⟩

/-- Graph isomorphisms preserve isolated vertices. -/
theorem iso_isIsolated_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    G.IsIsolated v ↔ H.IsIsolated (e v) := by
  simp only [SimpleGraph.IsIsolated]
  exact ⟨fun hv w h ↦ hv (e.symm w) (e.map_adj_iff.mp (by simpa using h)),
    fun hv w h ↦ hv (e w) (e.map_adj_iff.mpr h)⟩

/-- Graph isomorphisms preserve the property of being an isolated vertex or a leaf. -/
theorem iso_isIsolatedOrLeaf_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    (G.IsIsolated v ∨ G.IsLeaf v) ↔ (H.IsIsolated (e v) ∨ H.IsLeaf (e v)) :=
  or_congr (iso_isIsolated_iff e v) (e.isLeaf_iff v)

/-- A vertex is neither isolated nor a leaf iff it is a non-leaf vertex (at least two distinct
neighbors). -/
theorem not_isIsolated_or_isLeaf_iff_isNonLeaf {G : SimpleGraph V} {v : V} :
    ¬ (G.IsIsolated v ∨ G.IsLeaf v) ↔ G.IsNonLeaf v := by
  rw [not_or, isNonLeaf_iff]
  refine ⟨fun ⟨hni, hnl⟩ ↦ ?_, fun hnt ↦ ?_⟩
  · obtain ⟨w, hvw⟩ := exists_adj_iff_not_isIsolated.mpr hni
    by_contra hnt; rw [Set.not_nontrivial_iff] at hnt; exact hnl ⟨w, hvw, fun _ hu ↦ hnt hu hvw⟩
  · have ⟨w, hvw, _⟩ := hnt
    exact ⟨exists_adj_iff_not_isIsolated.mp ⟨w, hvw⟩, IsNonLeaf.not_isLeaf hnt⟩

/-- A locally finite vertex is isolated or a leaf iff `(G.neighborSet v).ncard ≤ 1`. -/
theorem isIsolated_or_isLeaf_iff_ncard_neighborSet_le_one {G : SimpleGraph V} {v : V}
    [Finite (G.neighborSet v)] : (G.IsIsolated v ∨ G.IsLeaf v) ↔ (G.neighborSet v).ncard ≤ 1 := by
  have hiso : G.IsIsolated v ↔ (G.neighborSet v).ncard = 0 := by
    rw [← neighborSet_eq_empty, Set.ncard_eq_zero (Set.toFinite _)]
  rw [hiso, isLeaf_iff_ncard_neighborSet_eq_one]; omega

/-- A locally finite vertex is isolated or a leaf iff `G.degree v ≤ 1`. -/
theorem isIsolated_or_isLeaf_iff_degree_le_one {G : SimpleGraph V} {v : V}
    [Fintype (G.neighborSet v)] : (G.IsIsolated v ∨ G.IsLeaf v) ↔ G.degree v ≤ 1 := by
  rw [← ncard_neighborSet, isIsolated_or_isLeaf_iff_ncard_neighborSet_le_one]

/-- The finset of isolated vertices of a finite graph `G`. -/
noncomputable def isolatedFinset [Fintype V] (G : SimpleGraph V) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ G.IsIsolated v
lemma isolatedFinset_def [Fintype V] (G : SimpleGraph V) :
    isolatedFinset G = by classical exact Finset.univ.filter fun v ↦ G.IsIsolated v := rfl
@[simp, grind =] lemma mem_isolatedFinset [Fintype V] {G : SimpleGraph V} {v : V} :
    v ∈ isolatedFinset G ↔ G.IsIsolated v := by classical simp [isolatedFinset]

/-- The finset of vertices of a finite graph `G` that are either isolated or leaves. -/
noncomputable def isolatedOrLeafFinset [Fintype V] (G : SimpleGraph V) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ G.IsIsolated v ∨ G.IsLeaf v
lemma isolatedOrLeafFinset_def [Fintype V] (G : SimpleGraph V) :
    isolatedOrLeafFinset G = by
      classical exact Finset.univ.filter fun v ↦ G.IsIsolated v ∨ G.IsLeaf v := rfl
@[simp, grind =] lemma mem_isolatedOrLeafFinset [Fintype V] {G : SimpleGraph V} {v : V} :
    v ∈ isolatedOrLeafFinset G ↔ G.IsIsolated v ∨ G.IsLeaf v := by
  classical simp [isolatedOrLeafFinset]

lemma disjoint_isolatedFinset_leafFinset [Fintype V] (G : SimpleGraph V) :
    Disjoint (isolatedFinset G) G.leafFinset :=
  Finset.disjoint_left.mpr fun _ hv hl ↦
    (mem_isolatedFinset.mp hv) _ (mem_leafFinset.mp hl).choose_spec.1

theorem isolatedOrLeafFinset_eq_union [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    isolatedOrLeafFinset G = isolatedFinset G ∪ G.leafFinset := by ext v; simp

theorem card_isolatedOrLeafFinset [Fintype V] (G : SimpleGraph V) :
    (isolatedOrLeafFinset G).card = (isolatedFinset G).card + G.leafFinset.card := by
  classical
  rw [isolatedOrLeafFinset_eq_union,
    Finset.card_union_of_disjoint (disjoint_isolatedFinset_leafFinset G)]

theorem iso_card_isolatedFinset_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : (isolatedFinset G).card = (isolatedFinset H).card :=
  card_eq_of_equiv_mem e.toEquiv fun v ↦ by simpa [mem_isolatedFinset] using iso_isIsolated_iff e v

theorem iso_card_isolatedOrLeafFinset_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    (isolatedOrLeafFinset G).card = (isolatedOrLeafFinset H).card :=
  card_eq_of_equiv_mem e.toEquiv fun v ↦ by
    simpa [mem_isolatedOrLeafFinset] using iso_isIsolatedOrLeaf_iff e v

/-- The complement `{v}ᶜ` of a single vertex `v` floods `G` iff `v` is neither isolated nor a
leaf. -/
theorem isFloodingCascadeSet_compl_singleton_iff (G : SimpleGraph V) (v : V) :
    IsFloodingCascadeSet G ({v}ᶜ : Set V) ↔ ¬ (G.IsIsolated v ∨ G.IsLeaf v) := by
  refine ⟨fun hflood hv ↦ not_isFloodingCascadeSet_of_disjoint_unstable (Set.singleton_nonempty v)
      disjoint_compl_left (fun x hx ↦ ?_) hflood, fun hnv ↦ ?_⟩
  · obtain rfl := Set.mem_singleton_iff.mp hx
    rcases hv with hiso | hleaf
    · rw [hiso.neighborSet_eq_empty, Set.empty_sdiff]; exact Set.subsingleton_empty
    · exact hleaf.subsingleton_neighborSet.anti Set.sdiff_subset
  · obtain ⟨u, hvu, w, hvw, huw⟩ := not_isIsolated_or_isLeaf_iff_isNonLeaf.mp hnv
    refine cascadeStep_eq_univ_floods (Set.eq_univ_iff_forall.mpr fun x ↦ ?_)
    simp only [mem_cascadeStep, Set.mem_compl_iff, Set.mem_singleton_iff]
    by_cases hxv : x = v
    · subst hxv; exact Or.inr ⟨u, G.ne_of_adj hvu.symm, w, G.ne_of_adj hvw.symm, huw, hvu, hvw⟩
    · exact Or.inl hxv

/-- Corollary `\label{leaves in cascade set}` (Set form): every flooding cascade set contains
every isolated vertex and every leaf. -/
theorem isolatedOrLeaf_mem_of_isFloodingCascadeSet {G : SimpleGraph V} {C : Set V}
    (hC : IsFloodingCascadeSet G C) {v : V} (hv : G.IsIsolated v ∨ G.IsLeaf v) : v ∈ C := by
  by_contra hnv
  exact (isFloodingCascadeSet_compl_singleton_iff G v).mp
    (isFloodingCascadeSet_mono hC (Set.subset_compl_singleton_iff.mpr hnv)) hv

/-- Corollary `\label{leaves in cascade set}` (Finset form): `isolatedOrLeafFinset G ⊆ C` for
every `C ∈ floodFinsets G`. -/
theorem isolatedOrLeafFinset_subset_of_mem_floodFinsets [Fintype V] {G : SimpleGraph V}
    {C : Finset V} (hC : C ∈ floodFinsets G) : isolatedOrLeafFinset G ⊆ C := fun _ hv ↦
  Finset.mem_coe.mp (isolatedOrLeaf_mem_of_isFloodingCascadeSet (mem_floodFinsets.mp hC)
    (mem_isolatedOrLeafFinset.mp hv))

private lemma floodCount_card_sub_one_add_card_isolatedOrLeafFinset [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    floodCount G (Fintype.card V - 1) + (isolatedOrLeafFinset G).card = Fintype.card V := by
  classical
  let nonLeaf : Finset V := Finset.univ.filter fun v ↦ ¬ (G.IsIsolated v ∨ G.IsLeaf v)
  have hbij : nonLeaf.card = floodCount G (Fintype.card V - 1) := by
    rw [floodCount_def]
    refine Finset.card_bij (fun v _ ↦ ({v}ᶜ : Finset V)) (fun v hv ↦ ?_)
      (fun _ _ _ _ h ↦ Finset.singleton_injective (compl_inj_iff.mp h)) fun C hC ↦ ?_
    · refine Finset.mem_filter.mpr ⟨mem_floodFinsets.mpr ?_,
        by rw [Finset.card_compl, Finset.card_singleton]⟩
      rw [Finset.coe_compl, Finset.coe_singleton]
      exact (isFloodingCascadeSet_compl_singleton_iff G v).mpr (Finset.mem_filter.mp hv).2
    · have hc1 : Cᶜ.card = 1 := by
        have := (Finset.mem_filter.mp hC).2; have := Finset.card_compl C
        have := Fintype.card_pos (α := V); omega
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hc1
      have hCv : (C : Set V) = ({v}ᶜ : Set V) := by
        rw [← compl_compl C, Finset.coe_compl, hv, Finset.coe_singleton]
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, (isFloodingCascadeSet_compl_singleton_iff
        G v).mp (hCv ▸ mem_floodFinsets.mp (Finset.mem_filter.mp hC).1)⟩,
        by rw [← compl_compl C, hv]⟩
  have hsum : (isolatedOrLeafFinset G).card + nonLeaf.card = Fintype.card V := by
    simpa [isolatedOrLeafFinset_def, nonLeaf] using
      (Finset.card_filter_add_card_filter_not (fun v ↦ G.IsIsolated v ∨ G.IsLeaf v)
        (s := Finset.univ)).trans Finset.card_univ
  omega

/-- Theorem `\label{numleaves}` (`ℕ` form): the total number of isolated vertices and leaves is
`|V| - c_{|V| - 1}`. -/
theorem card_isolatedOrLeafFinset_eq_sub_floodCount [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    (isolatedOrLeafFinset G).card = Fintype.card V - floodCount G (Fintype.card V - 1) := by
  have h := floodCount_card_sub_one_add_card_isolatedOrLeafFinset G; omega

/-- Theorem `\label{numleaves}` (`ℤ` form): the total number of isolated vertices and leaves
equals $|V| - c_{|V| - 1}$, where $c_{|V| - 1}$ is the coefficient of $x^{|V| - 1}$ in $F_G(x)$. -/
theorem card_isolatedOrLeafFinset_eq_sub_coeff_floodPolynomial [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    ((isolatedOrLeafFinset G).card : ℤ) =
      (Fintype.card V : ℤ) - (floodPolynomial G).coeff (Fintype.card V - 1) := by
  have h := floodCount_card_sub_one_add_card_isolatedOrLeafFinset G
  rw [coeff_floodPolynomial]; omega

/-- Corollary `\label{leaves}`: the total number of isolated points and leaves is determined by
the flood polynomial. -/
theorem card_isolatedOrLeafFinset_eq_of_floodPolynomial_eq [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (h : floodPolynomial G = floodPolynomial H) :
    (isolatedOrLeafFinset G).card = (isolatedOrLeafFinset H).card := by
  have hcard := card_eq_of_floodPolynomial_eq h
  by_cases hV : Nonempty V
  · have hW : Nonempty W := Fintype.card_pos_iff.mp (hcard ▸ Fintype.card_pos)
    exact Int.natCast_inj.mp <| (card_isolatedOrLeafFinset_eq_sub_coeff_floodPolynomial G).trans
      (by rw [h, hcard, ← card_isolatedOrLeafFinset_eq_sub_coeff_floodPolynomial H])
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have : IsEmpty W := Fintype.card_eq_zero_iff.mp
      (hcard.symm.trans (Fintype.card_eq_zero_iff.mpr this))
    simp [Finset.eq_empty_of_isEmpty]

/-- Definition `\label{deftrigger}`: a 2-element finset `S = {u, v}` is a **trigger** in `G` if
`u` and `v` are adjacent and both have degree `2`. -/
def IsTrigger {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop := by
  classical
  exact ∃ u v : V, u ≠ v ∧ S = {u, v} ∧ G.Adj u v ∧
    (G.neighborSet u).ncard = 2 ∧ (G.neighborSet v).ncard = 2
lemma isTrigger_def {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    IsTrigger G S = by
      classical
      exact ∃ u v : V, u ≠ v ∧ S = {u, v} ∧ G.Adj u v ∧
        (G.neighborSet u).ncard = 2 ∧ (G.neighborSet v).ncard = 2 := rfl

lemma isTrigger_iff [DecidableEq V] {G : SimpleGraph V} {S : Finset V} :
    IsTrigger G S ↔ ∃ u v : V, u ≠ v ∧ S = {u, v} ∧ G.Adj u v ∧
      (G.neighborSet u).ncard = 2 ∧ (G.neighborSet v).ncard = 2 := by
  simp only [isTrigger_def]
  exact exists_congr fun u ↦ exists_congr fun v ↦ and_congr_right fun _ ↦
    and_congr_left fun _ ↦ by simp only [Finset.ext_iff, Finset.mem_insert, Finset.mem_singleton]

@[simp, grind =] theorem isTrigger_pair_iff [DecidableEq V] {G : SimpleGraph V} {u v : V} :
    IsTrigger G {u, v} ↔
      u ≠ v ∧ G.Adj u v ∧ (G.neighborSet u).ncard = 2 ∧ (G.neighborSet v).ncard = 2 := by
  rw [isTrigger_iff]
  refine ⟨?_, fun ⟨huv, hadj, hu, hv⟩ ↦ ⟨u, v, huv, rfl, hadj, hu, hv⟩⟩
  rintro ⟨a, b, hab, hset, hadj, ha, hb⟩
  have huv : u ≠ v := fun h ↦ by
    subst h; have hcard := congrArg Finset.card hset; simp [Finset.card_pair hab] at hcard
  have hmem : a ∈ ({u, v} : Finset V) ∧ b ∈ ({u, v} : Finset V) := by rw [hset]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with ⟨rfl | rfl, rfl | rfl⟩ <;> simp_all [hadj.symm]

theorem isTrigger_iff_degree_eq_two [DecidableEq V] {G : SimpleGraph V}
    [∀ v, Fintype (G.neighborSet v)] {S : Finset V} :
    IsTrigger G S ↔ ∃ u v : V, u ≠ v ∧ S = {u, v} ∧ G.Adj u v ∧
      G.degree u = 2 ∧ G.degree v = 2 := by
  rw [isTrigger_iff]; simp_rw [← ncard_neighborSet]

theorem isTrigger_pair_iff_degree_eq_two [DecidableEq V] {G : SimpleGraph V} {u v : V}
    [Fintype (G.neighborSet u)] [Fintype (G.neighborSet v)] :
    IsTrigger G {u, v} ↔ u ≠ v ∧ G.Adj u v ∧ G.degree u = 2 ∧ G.degree v = 2 := by
  rw [isTrigger_pair_iff, ← ncard_neighborSet, ← ncard_neighborSet]

/-- Graph isomorphisms preserve and reflect triggers. -/
theorem Iso.isTrigger_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (S : Finset V) :
    IsTrigger G S ↔ IsTrigger H (S.map e.toEquiv.toEmbedding) := by
  classical
  have himg : ∀ v : V, (H.neighborSet (e v)).ncard = (G.neighborSet v).ncard := fun v ↦ by
    rw [← show e '' G.neighborSet v = H.neighborSet (e v) from by
        ext w; simp only [Set.mem_image, mem_neighborSet]
        exact ⟨fun ⟨_, ha, h⟩ ↦ h ▸ e.map_adj_iff.mpr ha,
          fun hw ↦ ⟨e.symm w, e.map_adj_iff.mp (by simpa using hw), e.apply_symm_apply w⟩⟩,
      Set.ncard_image_of_injective _ e.injective]
  rw [arxiv_2504_04233.isTrigger_iff (G := G), arxiv_2504_04233.isTrigger_iff (G := H)]
  constructor
  · rintro ⟨u, v, huv, rfl, hadj, hu, hv⟩
    exact ⟨e u, e v, e.injective.ne huv, by ext x; simp, e.map_adj_iff.mpr hadj,
      (himg u).trans hu, (himg v).trans hv⟩
  · rintro ⟨u, v, huv, hmap, hadj, hu, hv⟩
    refine ⟨e.symm u, e.symm v, e.symm.injective.ne huv, ?_, e.map_adj_iff.mp (by simpa using hadj),
      by rw [← himg (e.symm u), e.apply_symm_apply, hu],
      by rw [← himg (e.symm v), e.apply_symm_apply, hv]⟩
    ext x; simpa only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv,
      e.injective.eq_iff, exists_eq_right, Finset.mem_insert, Finset.mem_singleton,
      e.eq_symm_apply] using Finset.ext_iff.mp hmap (e x)

/-- The finset of all triggers of a finite graph `G`. -/
noncomputable def triggersFinset [Fintype V] (G : SimpleGraph V) : Finset (Finset V) := by
  classical exact Finset.univ.filter fun S : Finset V ↦ IsTrigger G S
lemma triggersFinset_def [Fintype V] (G : SimpleGraph V) :
    triggersFinset G = by classical exact Finset.univ.filter fun S : Finset V ↦ IsTrigger G S :=
  rfl
@[simp, grind =] lemma mem_triggersFinset [Fintype V] {G : SimpleGraph V} {S : Finset V} :
    S ∈ triggersFinset G ↔ IsTrigger G S := by classical simp [triggersFinset]

theorem iso_card_triggersFinset_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : (triggersFinset G).card = (triggersFinset H).card :=
  Finset.card_bij (fun S _ ↦ S.map e.toEquiv.toEmbedding)
    (fun S hS ↦ mem_triggersFinset.mpr ((Iso.isTrigger_iff e S).mp (mem_triggersFinset.mp hS)))
    (fun _ _ _ _ h ↦ Finset.map_injective e.toEquiv.toEmbedding h) fun T hT ↦
    ⟨T.map e.symm.toEquiv.toEmbedding, mem_triggersFinset.mpr
      ((Iso.isTrigger_iff e.symm T).mp (mem_triggersFinset.mp hT)), by
      ext y; simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
      exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hy⟩ ↦ by rw [e.apply_symm_apply] at hy; exact hy ▸ hz,
        fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩⟩

/-- Adjacency predicate for `triggerExampleGraph`. -/
def triggerExampleAdj (i j : Fin 5) : Bool :=
  (i == 0 && j == 1) || (i == 1 && j == 0) || (i == 1 && j == 2) || (i == 2 && j == 1) ||
  (i == 2 && j == 3) || (i == 3 && j == 2) || (i == 3 && j == 0) || (i == 0 && j == 3) ||
  (i == 1 && j == 4) || (i == 4 && j == 1)

/-- The 5-vertex graph on `Fin 5` with edges `0-1, 1-2, 2-3, 3-0, 1-4` from Section 3.1. -/
def triggerExampleGraph : SimpleGraph (Fin 5) where
  Adj i j := triggerExampleAdj i j = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance instDecidableRelTriggerExampleGraphAdj : DecidableRel triggerExampleGraph.Adj :=
  fun i j ↦ Bool.decEq (triggerExampleAdj i j) true

/-- Section 3.1 trigger example: `{0, 3}` and `{2, 3}` are triggers, `{0, 2}` is not a trigger,
and `triggerExampleGraph` has exactly `2` triggers. -/
theorem trigger_example :
    IsTrigger triggerExampleGraph {0, 3} ∧ IsTrigger triggerExampleGraph {2, 3} ∧
      ¬ IsTrigger triggerExampleGraph {0, 2} ∧ (triggersFinset triggerExampleGraph).card = 2 := by
  have hcard : triggersFinset triggerExampleGraph = {{0, 3}, {2, 3}} := by
    ext S; rw [mem_triggersFinset, isTrigger_iff_degree_eq_two]; revert S; decide
  refine ⟨isTrigger_pair_iff_degree_eq_two.mpr (by decide),
    isTrigger_pair_iff_degree_eq_two.mpr (by decide),
    by rw [isTrigger_pair_iff_degree_eq_two]; decide, by rw [hcard]; decide⟩

/-- Corollary `\label{Jackson Cor}` (Set form, without `[Fintype V]`): if `S` is a trigger
disjoint from `C`, then `C` is not a flooding cascade set of `G`. -/
theorem not_isFloodingCascadeSet_of_isTrigger {G : SimpleGraph V} {S : Finset V} {C : Set V}
    (hS : IsTrigger G S) (hdisj : Disjoint (S : Set V) C) : ¬ IsFloodingCascadeSet G C := by
  classical
  obtain ⟨u, v, _, rfl, hadj, hu, hv⟩ := isTrigger_iff.mp hS
  refine not_isFloodingCascadeSet_of_disjoint_unstable ⟨u, by simp⟩ hdisj.symm fun x hx ↦ ?_
  have hss : ∀ {a b : V}, (G.neighborSet a).ncard = 2 → G.Adj a b → b ∈ ({u, v} : Finset V) →
      (G.neighborSet a \ (({u, v} : Finset V) : Set V)).Subsingleton := fun {a b} hdeg hab hb ↦ by
    have hfa : (G.neighborSet a).Finite := by
      by_contra hinf; have := Set.Infinite.ncard hinf; omega
    have hnc : (G.neighborSet a \ {b}).ncard = 1 := by
      have := Set.ncard_sdiff_singleton_of_mem (show b ∈ G.neighborSet a from hab); omega
    have := (hfa.sdiff (t := (({u, v} : Finset V) : Set V))).to_subtype
    exact Set.ncard_le_one_iff_subsingleton.mp ((Set.ncard_le_ncard
      (Set.sdiff_subset_sdiff_right (Set.singleton_subset_iff.mpr hb)) hfa.sdiff).trans_eq hnc)
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> [exact hss hu hadj (by simp); exact hss hv hadj.symm (by simp)]

/-- Corollary `\label{Jackson Cor}` (Finset form): if `S` is a trigger and `(S : Set V) ⊆ Cᶜ`,
then `C ∉ floodFinsets G`. -/
theorem not_mem_floodFinsets_of_isTrigger [Fintype V] {G : SimpleGraph V} {S C : Finset V}
    (hS : IsTrigger G S) (hsub : (S : Set V) ⊆ (C : Set V)ᶜ) : C ∉ floodFinsets G := by
  rw [mem_floodFinsets]
  exact not_isFloodingCascadeSet_of_isTrigger hS (Set.subset_compl_iff_disjoint_right.mp hsub)

private lemma two_le_ncard_neighborSet_of_not_iso_leaf [Finite V] {G : SimpleGraph V} {v : V}
    (hv : ¬ (G.IsIsolated v ∨ G.IsLeaf v)) : 2 ≤ (G.neighborSet v).ncard := by
  have := not_isIsolated_or_isLeaf_iff_isNonLeaf.mp hv
  rw [isNonLeaf_iff, ← Set.one_lt_ncard_iff_nontrivial] at this; omega

/-- Lemma `\label{trigger flood}` (Set form): if `u ≠ v` are neither isolated nor leaves, then
`{u, v}ᶜ` floods `G` iff `{u, v}` is not a trigger. -/
theorem isFloodingCascadeSet_compl_pair_iff_not_isTrigger [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (huv : u ≠ v)
    (hu : ¬ (G.IsIsolated u ∨ G.IsLeaf u)) (hv : ¬ (G.IsIsolated v ∨ G.IsLeaf v)) :
    IsFloodingCascadeSet G (({u, v} : Set V)ᶜ) ↔ ¬ IsTrigger G {u, v} := by
  constructor
  · exact fun hf ht ↦ not_isFloodingCascadeSet_of_isTrigger ht (by simp [disjoint_compl_right]) hf
  · intro hntrig
    let C : Set V := ({u, v} : Set V)ᶜ
    have step_mem : ∀ x : V, (G.neighborSet x ∩ C).Nontrivial → x ∈ cascadeStep G C := fun x hx ↦
      Or.inr (let ⟨a, ha, b, hb, hab⟩ := hx; ⟨a, ha.2, b, hb.2, hab, ha.1, hb.1⟩)
    by_cases hadj : G.Adj u v
    · rw [isTrigger_pair_iff] at hntrig; push Not at hntrig
      have hne : (G.neighborSet u).ncard ≠ 2 ∨ (G.neighborSet v).ncard ≠ 2 := by
        by_contra hboth; push Not at hboth; exact absurd hboth.2 (hntrig huv hadj hboth.1)
      have flood_from : ∀ {a b : V}, G.Adj a b → ¬ (G.IsIsolated a ∨ G.IsLeaf a) →
          ¬ (G.IsIsolated b ∨ G.IsLeaf b) → (G.neighborSet a).ncard ≠ 2 →
          ({a, b} : Set V) = {u, v} → IsFloodingCascadeSet G C :=
        fun {a b} hadj_ab ha hb hne_a hset ↦ by
        have h3 := two_le_ncard_neighborSet_of_not_iso_leaf ha
        have hnc := Set.ncard_sdiff_singleton_of_mem (show b ∈ G.neighborSet a from hadj_ab)
        have ha_sub : G.neighborSet a \ {b} ⊆ G.neighborSet a ∩ C := fun x ⟨hax, hxb⟩ ↦
          ⟨hax, by change x ∉ ({u, v} : Set V); rw [← hset]; simp [G.ne_of_adj hax.symm, hxb]⟩
        have ha_step : a ∈ cascadeStep G C :=
          step_mem a ((Set.one_lt_ncard_iff_nontrivial.mp (by omega)).mono ha_sub)
        obtain ⟨w, hbw, hwu⟩ := (not_isIsolated_or_isLeaf_iff_isNonLeaf.mp hb).exists_ne a
        have hwC : w ∈ C := by
          change w ∉ ({u, v} : Set V); rw [← hset]; simp [hwu, G.ne_of_adj hbw.symm]
        rw [← isFloodingCascadeSet_cascadeStep_iff]
        refine cascadeStep_eq_univ_floods (Set.eq_univ_iff_forall.mpr fun x ↦ ?_)
        by_cases hx : x ∈ ({u, v} : Set V)
        · rw [← hset] at hx; rcases hx with rfl | rfl
          · exact subset_cascadeStep G _ ha_step
          · exact Or.inr ⟨a, ha_step, w, subset_cascadeStep G C hwC, hwu.symm, hadj_ab.symm, hbw⟩
        · exact subset_cascadeStep G _ (subset_cascadeStep G _ hx)
      rcases hne with hu2 | hv2
      · exact flood_from hadj hu hv hu2 rfl
      · exact flood_from hadj.symm hv hu hv2 (Set.pair_comm v u)
    · have hsub : ∀ w ∈ ({u, v} : Set V), G.neighborSet w ⊆ G.neighborSet w ∩ C := fun w hw x hx ↦
        ⟨hx, fun h ↦ by
          rcases hw with rfl | rfl <;> rcases h with rfl | rfl <;>
            first | exact G.loopless.irrefl _ hx | exact hadj hx | exact hadj hx.symm⟩
      have hstep_uv : ∀ w ∈ ({u, v} : Set V), ¬ (G.IsIsolated w ∨ G.IsLeaf w) →
          w ∈ cascadeStep G C := fun w hw hnw ↦
        step_mem w ((not_isIsolated_or_isLeaf_iff_isNonLeaf.mp hnw).mono (hsub w hw))
      refine cascadeStep_eq_univ_floods (Set.eq_univ_iff_forall.mpr fun x ↦ ?_)
      by_cases hx : x ∈ ({u, v} : Set V)
      · rcases hx with rfl | rfl <;> [exact hstep_uv _ (by simp) hu; exact hstep_uv _ (by simp) hv]
      · exact subset_cascadeStep G C hx

/-- Lemma `\label{trigger flood}` (Finset form): if `u ≠ v` are neither isolated nor leaves,
then `Finset.univ \ {u, v} ∈ floodFinsets G ↔ ¬ IsTrigger G {u, v}`. -/
theorem sdiff_pair_mem_floodFinsets_iff_not_isTrigger [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (huv : u ≠ v)
    (hu : ¬ (G.IsIsolated u ∨ G.IsLeaf u)) (hv : ¬ (G.IsIsolated v ∨ G.IsLeaf v)) :
    Finset.univ \ {u, v} ∈ floodFinsets G ↔ ¬ IsTrigger G {u, v} := by
  rw [mem_floodFinsets]
  convert isFloodingCascadeSet_compl_pair_iff_not_isTrigger huv hu hv using 2; ext x; simp

private lemma two_mul_choose_two_int (m : ℕ) :
    2 * ((m.choose 2 : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
  induction m with
  | zero => simp
  | succ k ih => rw [Nat.choose_succ_succ, Nat.choose_one_right]; push_cast; linarith

private lemma choose_two_sub_choose_two_int {n l : ℕ} (hln : l ≤ n) :
    ((n.choose 2 : ℕ) : ℤ) - (((n - l).choose 2 : ℕ) : ℤ) =
      ((n : ℤ) - 1) * (l : ℤ) - ((l.choose 2 : ℕ) : ℤ) := by
  have h1 := two_mul_choose_two_int n; have h2 := two_mul_choose_two_int (n - l)
  have h3 := two_mul_choose_two_int l; rw [Int.ofNat_sub hln] at h2; nlinarith

private lemma not_isIsolated_or_isLeaf_of_ncard_eq_two {G : SimpleGraph V} {v : V}
    (h2 : (G.neighborSet v).ncard = 2) : ¬ (G.IsIsolated v ∨ G.IsLeaf v) := fun h ↦ by
  rcases h with hiso | hleaf
  · rw [hiso.neighborSet_eq_empty, Set.ncard_empty] at h2; omega
  · rw [isLeaf_iff_ncard_neighborSet_eq_one.mp hleaf] at h2; omega

/-- Theorem `\label{triggers}`: for a finite graph `G` with `2 ≤ Fintype.card V`, the number of
triggers is $\binom{n}{2} - (n - 1)(n - c_{n - 1}) + \binom{n - c_{n - 1}}{2} - c_{n - 2}$. -/
theorem card_triggersFinset_eq [Fintype V] (G : SimpleGraph V) (hn : 2 ≤ Fintype.card V) :
    ((triggersFinset G).card : ℤ) =
      ((Fintype.card V).choose 2 : ℤ) -
        ((Fintype.card V : ℤ) - 1) *
          ((Fintype.card V : ℤ) - (floodPolynomial G).coeff (Fintype.card V - 1)) +
        (((Fintype.card V - floodCount G (Fintype.card V - 1)).choose 2 : ℕ) : ℤ) -
        (floodPolynomial G).coeff (Fintype.card V - 2) := by
  classical
  let n := Fintype.card V; let L := isolatedOrLeafFinset G
  let P2 : Finset (Finset V) := Finset.univ.powersetCard 2
  let P2flood := P2.filter fun S ↦ Sᶜ ∈ floodFinsets G
  let P2nonflood := P2.filter fun S ↦ Sᶜ ∉ floodFinsets G
  let P2hitsL := P2.filter fun S ↦ ¬ Disjoint S L
  let P2disjL := P2.filter fun S ↦ Disjoint S L
  have hnonempty : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hP2card : P2.card = n.choose 2 := by simp [P2, n]
  have hflood_eq : P2flood.card = floodCount G (n - 2) := by
    rw [floodCount_def]
    refine Finset.card_bij (fun S _ ↦ Sᶜ) (fun S hS ↦ ?_) (fun _ _ _ _ h ↦ compl_inj_iff.mp h)
      fun C hC ↦ ?_
    · obtain ⟨hSP2, hScf⟩ := Finset.mem_filter.mp hS
      have := (Finset.mem_powersetCard.mp hSP2).2; have := Finset.card_compl S
      exact Finset.mem_filter.mpr ⟨hScf, by omega⟩
    · obtain ⟨hCf, hCcard⟩ := Finset.mem_filter.mp hC; have := Finset.card_compl C
      exact ⟨Cᶜ, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by omega⟩, by simpa [compl_compl] using hCf⟩, compl_compl C⟩
  have hsplit1 : P2flood.card + P2nonflood.card = P2.card :=
    Finset.card_filter_add_card_filter_not _
  have hdisjL_card : P2disjL.card = (n - L.card).choose 2 := by
    have heq : P2disjL = (Finset.univ \ L).powersetCard 2 := by
      ext S; simp only [P2disjL, P2, Finset.mem_filter, Finset.mem_powersetCard, true_and,
        Finset.subset_iff, Finset.mem_sdiff, Finset.mem_univ, Finset.disjoint_left]; tauto
    rw [heq, Finset.card_powersetCard, Finset.card_sdiff]; simp [n]
  have hsplit2 : P2disjL.card + P2hitsL.card = P2.card :=
    Finset.card_filter_add_card_filter_not _
  have hnonflood_eq : P2nonflood = triggersFinset G ∪ P2hitsL := by
    ext S; simp only [P2nonflood, P2hitsL, Finset.mem_union, Finset.mem_filter, mem_triggersFinset]
    refine ⟨?_, ?_⟩
    · rintro ⟨hSP2, hSnf⟩
      by_cases hdisj : Disjoint S L
      · left; obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hSP2).2
        have hnl : ∀ w ∈ ({u, v} : Finset V), ¬ (G.IsIsolated w ∨ G.IsLeaf w) := fun w hw ↦ by
          rw [← mem_isolatedOrLeafFinset]; exact Finset.disjoint_left.mp hdisj hw
        rw [← show Finset.univ \ {u, v} = ({u, v} : Finset V)ᶜ by ext x; simp] at hSnf
        exact not_not.mp ((sdiff_pair_mem_floodFinsets_iff_not_isTrigger huv
          (hnl u (by simp)) (hnl v (by simp))).not.mp hSnf)
      · exact Or.inr ⟨hSP2, hdisj⟩
    · rintro (htrig | ⟨hSP2, hdisj⟩)
      · obtain ⟨u, v, huv, rfl, _, _, _⟩ := isTrigger_iff.mp htrig
        exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair huv⟩,
          not_mem_floodFinsets_of_isTrigger htrig (by rw [Finset.coe_compl, compl_compl])⟩
      · exact ⟨hSP2, fun hScf ↦ hdisj (Finset.disjoint_left.mpr fun v hvS hvL ↦
          (Finset.mem_compl.mp (isolatedOrLeafFinset_subset_of_mem_floodFinsets hScf hvL)) hvS)⟩
  have hdisj_trig_hits : Disjoint (triggersFinset G) P2hitsL := by
    rw [Finset.disjoint_left]; intro S hS hhits
    obtain ⟨u, v, _, rfl, _, hu, hv⟩ := isTrigger_iff.mp (mem_triggersFinset.mp hS)
    refine (Finset.mem_filter.mp hhits).2 (Finset.disjoint_left.mpr fun w hw hwL ↦ ?_)
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact not_isIsolated_or_isLeaf_of_ncard_eq_two hu (mem_isolatedOrLeafFinset.mp hwL)
    · rw [Finset.mem_singleton.mp hw] at hwL
      exact not_isIsolated_or_isLeaf_of_ncard_eq_two hv (mem_isolatedOrLeafFinset.mp hwL)
  have hP2nonflood_card : P2nonflood.card = (triggersFinset G).card + P2hitsL.card :=
    hnonflood_eq ▸ Finset.card_union_of_disjoint hdisj_trig_hits
  have htrig_int : ((triggersFinset G).card : ℤ) + (floodCount G (n - 2) : ℤ) =
      (((n - L.card).choose 2 : ℕ) : ℤ) := by exact_mod_cast (by omega :
    (triggersFinset G).card + floodCount G (n - 2) = (n - L.card).choose 2)
  have hid := choose_two_sub_choose_two_int (by simpa [n] using L.card_le_univ : L.card ≤ n)
  change ((triggersFinset G).card : ℤ) =
    ((n.choose 2 : ℕ) : ℤ) - ((n : ℤ) - 1) * ((n : ℤ) - (floodPolynomial G).coeff (n - 1)) +
      (((n - floodCount G (n - 1)).choose 2 : ℕ) : ℤ) - (floodPolynomial G).coeff (n - 2)
  rw [← card_isolatedOrLeafFinset_eq_sub_floodCount G,
    ← card_isolatedOrLeafFinset_eq_sub_coeff_floodPolynomial G, coeff_floodPolynomial G (n - 2)]
  linarith [hid, htrig_int]

private lemma card_triggersFinset_eq_empty_of_card_lt_two [Fintype V] (G : SimpleGraph V)
    (hlt : Fintype.card V < 2) : triggersFinset G = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro S hS; classical
  obtain ⟨u, v, huv, _, _, _, _⟩ := isTrigger_iff.mp (mem_triggersFinset.mp hS)
  have : 2 ≤ Fintype.card V := (Finset.card_pair huv).symm.trans_le (Finset.card_le_univ _)
  omega

/-- Corollary (line 1187): the number of triggers of `G` is determined by `floodPolynomial G`. -/
theorem card_triggersFinset_eq_of_floodPolynomial_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (h : floodPolynomial G = floodPolynomial H) :
    (triggersFinset G).card = (triggersFinset H).card := by
  have hcard := card_eq_of_floodPolynomial_eq h
  by_cases h2 : 2 ≤ Fintype.card V
  · have h2W : 2 ≤ Fintype.card W := hcard ▸ h2
    have hcount : floodCount G (Fintype.card V - 1) = floodCount H (Fintype.card W - 1) :=
      Int.natCast_inj.mp <| (coeff_floodPolynomial G (Fintype.card V - 1)).symm.trans
        (by rw [h, hcard, coeff_floodPolynomial])
    exact Int.natCast_inj.mp <| (card_triggersFinset_eq G h2).trans
      (by rw [h, hcount, hcard, ← card_triggersFinset_eq H h2W])
  · simp [card_triggersFinset_eq_empty_of_card_lt_two G (by omega),
      card_triggersFinset_eq_empty_of_card_lt_two H (by omega)]

end IsolatedLeavesAndTriggers

section FreeVertices

variable {V W : Type*}

/-- A vertex `v` is **free** in `G` if it does not belong to any minimal flooding cascade set of
`G`. -/
def IsFreeVertex {V : Type*} (G : SimpleGraph V) (v : V) : Prop :=
  ∀ M : Set V, IsMinimalFloodingCascadeSet G M → v ∉ M
lemma isFreeVertex_def {V : Type*} (G : SimpleGraph V) (v : V) :
    IsFreeVertex G v = (∀ M : Set V, IsMinimalFloodingCascadeSet G M → v ∉ M) := rfl
@[simp, grind =] lemma isFreeVertex_iff {G : SimpleGraph V} {v : V} :
    IsFreeVertex G v ↔ ∀ M : Set V, IsMinimalFloodingCascadeSet G M → v ∉ M := Iff.rfl

/-- Characterization of free vertices in a finite graph in terms of `minimalFloodFinsets G`. -/
theorem isFreeVertex_iff_minimalFloodFinsets [Fintype V] {G : SimpleGraph V} {v : V} :
    IsFreeVertex G v ↔ ∀ M ∈ minimalFloodFinsets G, v ∉ M := by
  rw [isFreeVertex_iff]
  refine ⟨fun h M hM ↦ h M (mem_minimalFloodFinsets.mp hM), fun h M hM hvM ↦ ?_⟩
  have hfin : M.Finite := Set.toFinite M
  exact h hfin.toFinset (mem_minimalFloodFinsets.mpr (by rw [hfin.coe_toFinset]; exact hM))
    (hfin.mem_toFinset.mpr hvM)

/-- Graph isomorphisms preserve and reflect free vertices. -/
theorem Iso.isFreeVertex_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    IsFreeVertex G v ↔ IsFreeVertex H (e v) := by
  simp only [arxiv_2504_04233.isFreeVertex_iff]
  exact ⟨fun h M hM hev ↦ h (e.symm '' M) ((iso_isMinimalFloodingCascadeSet_image_iff e.symm M).mpr
      hM) ⟨e v, hev, e.symm_apply_apply v⟩,
    fun h M hM hv ↦ h (e '' M) ((iso_isMinimalFloodingCascadeSet_image_iff e M).mpr hM)
      ⟨v, hv, rfl⟩⟩

/-- The finset of free vertices of a finite graph `G`. -/
noncomputable def freeVertexFinset [Fintype V] (G : SimpleGraph V) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ IsFreeVertex G v
lemma freeVertexFinset_def [Fintype V] (G : SimpleGraph V) :
    freeVertexFinset G = by classical exact Finset.univ.filter fun v ↦ IsFreeVertex G v := rfl
@[simp, grind =] lemma mem_freeVertexFinset [Fintype V] {G : SimpleGraph V} {v : V} :
    v ∈ freeVertexFinset G ↔ IsFreeVertex G v := by classical simp [freeVertexFinset]

theorem iso_card_freeVertexFinset_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : (freeVertexFinset G).card = (freeVertexFinset H).card :=
  card_eq_of_equiv_mem e.toEquiv fun v ↦ by
    simpa [mem_freeVertexFinset] using Iso.isFreeVertex_iff e v

/-- Proposition (line 1212): if `v` has at least two distinct leaves as neighbors, then `v` is
free. -/
theorem isFreeVertex_of_two_leafNeighbors {G : SimpleGraph V} {v : V}
    (h : ∃ l₁ l₂ : V, l₁ ≠ l₂ ∧ G.Adj v l₁ ∧ G.Adj v l₂ ∧ G.IsLeaf l₁ ∧ G.IsLeaf l₂) :
    IsFreeVertex G v := by
  obtain ⟨l₁, l₂, hne, hadj1, hadj2, hleaf1, hleaf2⟩ := h
  intro M hM hv
  have hv_step : v ∈ cascadeStep G (M \ {v}) := Or.inr
    ⟨l₁, ⟨isolatedOrLeaf_mem_of_isFloodingCascadeSet hM.1 (Or.inr hleaf1),
      fun h ↦ G.ne_of_adj hadj1 h.symm⟩,
     l₂, ⟨isolatedOrLeaf_mem_of_isFloodingCascadeSet hM.1 (Or.inr hleaf2),
      fun h ↦ G.ne_of_adj hadj2 h.symm⟩, hne, hadj1, hadj2⟩
  have hsub_step : M ⊆ cascadeStep G (M \ {v}) := fun x hx ↦ by
    by_cases hxv : x = v
    · exact hxv ▸ hv_step
    · exact subset_cascadeStep G (M \ {v}) ⟨hx, hxv⟩
  have hflood' := (isFloodingCascadeSet_cascadeStep_iff G (M \ {v})).mp
    (isFloodingCascadeSet_mono hM.1 hsub_step)
  exact (Set.mem_sdiff v).mp ((hM.2 (M \ {v}) hflood' Set.sdiff_subset) ▸ hv) |>.2 rfl

/-- Characterization of free vertices in a disjoint union `H ⊕g K` of finite graphs. -/
theorem isFreeVertex_sum_iff [Finite V] [Finite W] (H : SimpleGraph V) (K : SimpleGraph W)
    (x : V ⊕ W) :
    IsFreeVertex (H ⊕g K) x ↔ Sum.elim (IsFreeVertex H) (IsFreeVertex K) x := by
  classical
  have : Fintype V := Fintype.ofFinite V; have : Fintype W := Fintype.ofFinite W
  obtain ⟨M₀, hM₀, _⟩ := exists_mem_minimalFloodFinsets_subset (univ_mem_floodFinsets H)
  obtain ⟨N₀, hN₀, _⟩ := exists_mem_minimalFloodFinsets_subset (univ_mem_floodFinsets K)
  rcases x with a | b
  · simp only [Sum.elim_inl, isFreeVertex_iff_minimalFloodFinsets]
    exact ⟨fun h M hM haM ↦ h (M.disjSum N₀) ((mem_minimalFloodFinsets_sum_iff H K _).mpr
        (by rw [Finset.toLeft_disjSum, Finset.toRight_disjSum]; exact ⟨hM, hN₀⟩)) (by simpa),
      fun h C hC haC ↦ h C.toLeft ((mem_minimalFloodFinsets_sum_iff H K C).mp hC).1 (by simpa)⟩
  · simp only [Sum.elim_inr, isFreeVertex_iff_minimalFloodFinsets]
    exact ⟨fun h N hN hbN ↦ h (M₀.disjSum N) ((mem_minimalFloodFinsets_sum_iff H K _).mpr
        (by rw [Finset.toLeft_disjSum, Finset.toRight_disjSum]; exact ⟨hM₀, hN⟩)) (by simpa),
      fun h C hC hbC ↦ h C.toRight ((mem_minimalFloodFinsets_sum_iff H K C).mp hC).2 (by simpa)⟩

/-- Explicit finset formula for `freeVertexFinset (H ⊕g K)`. -/
theorem freeVertexFinset_sum [Fintype V] [Fintype W] (H : SimpleGraph V) (K : SimpleGraph W) :
    freeVertexFinset (H ⊕g K) = (freeVertexFinset H).disjSum (freeVertexFinset K) := by
  ext (a | b) <;>
  · rw [mem_freeVertexFinset, isFreeVertex_sum_iff, Finset.mem_disjSum]
    simp only [Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq, exists_eq_right,
      and_false, exists_false, or_false, false_or, mem_freeVertexFinset, reduceCtorEq]

/-- Theorem `\label{free vertex theorem}` (divisibility form): $(x + 1)^{|\mathcal{S}|}$ divides
`floodPolynomial G`, where $\mathcal{S}$ is the set of free vertices of `G`. -/
theorem X_add_one_pow_card_freeVertexFinset_dvd_floodPolynomial [Fintype V] (G : SimpleGraph V) :
    (Polynomial.X + 1 : Polynomial ℤ) ^ (freeVertexFinset G).card ∣ floodPolynomial G := by
  classical
  let S := freeVertexFinset G
  let Mset := (floodFinsets G).filter fun M ↦ Disjoint M S
  have hsplit : ∀ {M T}, Disjoint M S → T ⊆ S → (M ∪ T) \ S = M ∧ (M ∪ T) ∩ S = T := by
    intro M T hMS hTS; refine ⟨?_, ?_⟩ <;> ext x <;>
    · simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
      have hm : x ∈ M → x ∉ S := fun hx ↦ Finset.disjoint_left.mp hMS hx
      have ht : x ∈ T → x ∈ S := fun hx ↦ hTS hx; tauto
  have hpart : floodFinsets G = Mset.biUnion fun M ↦ S.powerset.image (M ∪ ·) := by
    ext C; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Finset.mem_powerset, Mset]
    refine ⟨fun hC ↦ ⟨C \ S, ⟨?_, Finset.sdiff_disjoint⟩, C ∩ S, Finset.inter_subset_right,
      Finset.sdiff_union_inter C S⟩, fun ⟨M, ⟨hMf, _⟩, _, _, hC⟩ ↦
      hC ▸ superset_mem_floodFinsets hMf Finset.subset_union_left⟩
    obtain ⟨M, hMmin, hMC⟩ := exists_mem_minimalFloodFinsets_subset hC
    exact superset_mem_floodFinsets (minimalFloodFinsets_subset_floodFinsets G hMmin)
      fun v hvM ↦ Finset.mem_sdiff.mpr ⟨hMC hvM, fun hvS ↦
        isFreeVertex_iff_minimalFloodFinsets.mp (mem_freeVertexFinset.mp hvS) M hMmin hvM⟩
  have hdisj : Set.PairwiseDisjoint (Mset : Set (Finset V)) fun M ↦ S.powerset.image (M ∪ ·) := by
    intro M₁ hM₁ M₂ hM₂ hne; refine Finset.disjoint_left.mpr fun C hC₁ hC₂ ↦ ?_
    obtain ⟨T₁, hT₁, rfl⟩ := Finset.mem_image.mp hC₁
    obtain ⟨T₂, hT₂, heq⟩ := Finset.mem_image.mp hC₂
    exact hne (by rw [← (hsplit (Finset.mem_filter.mp hM₁).2 (Finset.mem_powerset.mp hT₁)).1,
      ← heq, (hsplit (Finset.mem_filter.mp hM₂).2 (Finset.mem_powerset.mp hT₂)).1])
  have hpow : (Polynomial.X + 1 : Polynomial ℤ) ^ S.card =
      ∑ T ∈ S.powerset, (Polynomial.X : Polynomial ℤ) ^ T.card := by
    rw [show (Polynomial.X + 1 : Polynomial ℤ) ^ S.card =
        ∏ _ ∈ S, (1 + (Polynomial.X : Polynomial ℤ)) by rw [Finset.prod_const, add_comm],
      Finset.prod_one_add]
    exact Finset.sum_congr rfl fun T _ ↦ Finset.prod_const _
  have hpoly : floodPolynomial G = (∑ M ∈ Mset, (Polynomial.X : Polynomial ℤ) ^ M.card) *
      (Polynomial.X + 1 : Polynomial ℤ) ^ S.card := by
    rw [floodPolynomial_def, hpart, Finset.sum_biUnion hdisj, hpow, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun M hM ↦ ?_
    have hMS : Disjoint M S := (Finset.mem_filter.mp hM).2
    rw [Finset.sum_image]
    · exact Finset.sum_congr rfl fun T hT ↦ by
        rw [Finset.card_union_of_disjoint (hMS.mono_right (Finset.mem_powerset.mp hT)), pow_add]
    · intro T₁ hT₁ T₂ hT₂ heq; dsimp only at heq
      rw [← (hsplit hMS (Finset.mem_powerset.mp hT₁)).2, heq,
        (hsplit hMS (Finset.mem_powerset.mp hT₂)).2]
  exact ⟨∑ M ∈ Mset, (Polynomial.X : Polynomial ℤ) ^ M.card, hpoly.trans (mul_comm _ _)⟩

/-- Theorem `\label{free vertex theorem}` (root-multiplicity form): the number of free vertices
of `G` is at most the multiplicity of `-1` as a root of `floodPolynomial G`. -/
theorem card_freeVertexFinset_le_rootMultiplicity_neg_one [Fintype V] (G : SimpleGraph V) :
    (freeVertexFinset G).card ≤ (floodPolynomial G).rootMultiplicity (-1) := by
  have hdvd : (Polynomial.X - Polynomial.C (-1 : ℤ)) ^ (freeVertexFinset G).card ∣
      floodPolynomial G := by
    simpa only [map_neg, map_one, sub_neg_eq_add] using
      X_add_one_pow_card_freeVertexFinset_dvd_floodPolynomial G
  have hle := Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd
    (floodPolynomial_ne_zero G) hdvd (-1)
  rwa [Polynomial.rootMultiplicity_X_sub_C_pow] at hle

/-- Adjacency predicate for `freeVertexExampleGraph`. -/
def freeVertexExampleAdj (i j : Fin 6) : Bool :=
  (i == 0 && j == 2) || (i == 2 && j == 0) || (i == 1 && j == 2) || (i == 2 && j == 1) ||
  (i == 1 && j == 3) || (i == 3 && j == 1) || (i == 2 && j == 4) || (i == 4 && j == 2) ||
  (i == 3 && j == 4) || (i == 4 && j == 3) || (i == 4 && j == 5) || (i == 5 && j == 4)

/-- The 6-vertex graph on `Fin 6` with edges `0-2, 1-2, 1-3, 2-4, 3-4, 4-5` from Example
`\label{free vertex example}`. -/
def freeVertexExampleGraph : SimpleGraph (Fin 6) where
  Adj i j := freeVertexExampleAdj i j = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance instDecidableRelFreeVertexExampleGraphAdj : DecidableRel freeVertexExampleGraph.Adj :=
  fun i j ↦ Bool.decEq (freeVertexExampleAdj i j) true

private lemma mem_floodFinsets_freeVertexExampleGraph_iff (C : Finset (Fin 6)) :
    C ∈ floodFinsets freeVertexExampleGraph ↔ 0 ∈ C ∧ 5 ∈ C ∧ (1 ∈ C ∨ 3 ∈ C) := by
  constructor
  · intro hC
    have h0 : freeVertexExampleGraph.IsLeaf 0 :=
      ⟨2, by decide, fun w hw ↦ by fin_cases w <;> revert hw <;> decide⟩
    have h5 : freeVertexExampleGraph.IsLeaf 5 :=
      ⟨4, by decide, fun w hw ↦ by fin_cases w <;> revert hw <;> decide⟩
    refine ⟨Finset.mem_coe.mp (isolatedOrLeaf_mem_of_isFloodingCascadeSet (mem_floodFinsets.mp hC)
        (Or.inr h0)), Finset.mem_coe.mp (isolatedOrLeaf_mem_of_isFloodingCascadeSet
        (mem_floodFinsets.mp hC) (Or.inr h5)), ?_⟩
    by_contra h13; push Not at h13
    have hdisj : Disjoint (C : Set (Fin 6)) ({1, 3} : Set (Fin 6)) :=
      Set.disjoint_right.mpr fun x hx ↦ by rcases hx with rfl | rfl <;> simp [h13.1, h13.2]
    refine not_isFloodingCascadeSet_of_disjoint_unstable ⟨1, by simp⟩ hdisj (fun x hx ↦ ?_)
      (mem_floodFinsets.mp hC)
    rcases hx with rfl | rfl <;>
    · refine fun a ha b hb ↦ ?_; fin_cases a <;> fin_cases b <;> revert ha hb <;> decide
  · rintro ⟨h0, h5, h13⟩
    have hfl : {0, 1, 5} ∈ floodFinsets freeVertexExampleGraph ∧
        {0, 3, 5} ∈ floodFinsets freeVertexExampleGraph := by
      simp only [mem_floodFinsets, isFloodingCascadeSet_coe_iff_cascadeFinsetSeq,
        Fintype.card_fin]; decide
    rcases h13 with h1 | h3
    · exact superset_mem_floodFinsets hfl.1 (by simp [Finset.insert_subset_iff, h0, h1, h5])
    · exact superset_mem_floodFinsets hfl.2 (by simp [Finset.insert_subset_iff, h0, h3, h5])

/-- Example `\label{free vertex example}`: `freeVertexExampleGraph` has flood polynomial
$x^3 (x + 2)(x + 1)^2$, minimal flooding cascade sets `{0, 1, 5}` and `{0, 3, 5}`, and free
vertices `{2, 4}`, even though neither `2` nor `4` has two leaf neighbors. -/
theorem free_vertex_example :
    floodPolynomial freeVertexExampleGraph =
        Polynomial.X ^ 3 * (Polynomial.X + 2) * (Polynomial.X + 1) ^ 2 ∧
      minimalFloodFinsets freeVertexExampleGraph = {{0, 1, 5}, {0, 3, 5}} ∧
      freeVertexFinset freeVertexExampleGraph = {2, 4} ∧
      (¬ ∃ l₁ l₂ : Fin 6, l₁ ≠ l₂ ∧ freeVertexExampleGraph.Adj 2 l₁ ∧
        freeVertexExampleGraph.Adj 2 l₂ ∧ freeVertexExampleGraph.IsLeaf l₁ ∧
        freeVertexExampleGraph.IsLeaf l₂) ∧
      (¬ ∃ l₁ l₂ : Fin 6, l₁ ≠ l₂ ∧ freeVertexExampleGraph.Adj 4 l₁ ∧
        freeVertexExampleGraph.Adj 4 l₂ ∧ freeVertexExampleGraph.IsLeaf l₁ ∧
        freeVertexExampleGraph.IsLeaf l₂) := by
  have hc : ∀ k, floodCount freeVertexExampleGraph k = ((Finset.univ.filter fun C : Finset (Fin 6) ↦
      (0 ∈ C ∧ 5 ∈ C ∧ (1 ∈ C ∨ 3 ∈ C)) ∧ C.card = k)).card := fun k ↦ by
    rw [floodCount_def]; congr 1; ext C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      mem_floodFinsets_freeVertexExampleGraph_iff]
  have hcnt : floodCount freeVertexExampleGraph 0 = 0 ∧
      floodCount freeVertexExampleGraph 1 = 0 ∧ floodCount freeVertexExampleGraph 2 = 0 ∧
      floodCount freeVertexExampleGraph 3 = 2 ∧ floodCount freeVertexExampleGraph 4 = 5 ∧
      floodCount freeVertexExampleGraph 5 = 4 ∧ floodCount freeVertexExampleGraph 6 = 1 := by
    simp only [hc]; decide
  have hpoly : floodPolynomial freeVertexExampleGraph =
      Polynomial.X ^ 3 * (Polynomial.X + 2) * (Polynomial.X + 1) ^ 2 := by
    rw [floodPolynomial_eq_sum_range, Fintype.card_fin]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hcnt,
      Nat.cast_zero, Nat.cast_ofNat, Nat.cast_one, map_zero, map_ofNat, map_one]; ring
  have hmin : minimalFloodFinsets freeVertexExampleGraph = {{0, 1, 5}, {0, 3, 5}} := by
    refine eq_of_minimalFloodFinsets_cover ?_ (by decide) ?_
    · intro M hM; rw [mem_floodFinsets_freeVertexExampleGraph_iff]; fin_cases hM <;> decide
    · intro C hC
      obtain ⟨h0C, h5C, h1 | h3⟩ := (mem_floodFinsets_freeVertexExampleGraph_iff C).mp hC
      · exact ⟨{0, 1, 5}, by decide, by simp [Finset.insert_subset_iff, h0C, h1, h5C]⟩
      · exact ⟨{0, 3, 5}, by decide, by simp [Finset.insert_subset_iff, h0C, h3, h5C]⟩
  have hfree : freeVertexFinset freeVertexExampleGraph = {2, 4} := by
    ext v; rw [mem_freeVertexFinset, isFreeVertex_iff_minimalFloodFinsets, hmin]
    fin_cases v <;> decide
  have hnl : ∀ v : Fin 6, v = 2 ∨ v = 4 →
      ¬ ∃ l₁ l₂ : Fin 6, l₁ ≠ l₂ ∧ freeVertexExampleGraph.Adj v l₁ ∧
        freeVertexExampleGraph.Adj v l₂ ∧ freeVertexExampleGraph.IsLeaf l₁ ∧
        freeVertexExampleGraph.IsLeaf l₂ := by
    rintro v hv ⟨l₁, l₂, hne, h1, h2, hl1, hl2⟩
    have hdeg1 := isLeaf_iff_degree_eq_one.mp hl1; have hdeg2 := isLeaf_iff_degree_eq_one.mp hl2
    rcases hv with rfl | rfl <;> fin_cases l₁ <;> fin_cases l₂ <;>
      revert hne h1 h2 hdeg1 hdeg2 <;> decide
  exact ⟨hpoly, hmin, hfree, hnl 2 (Or.inl rfl), hnl 4 (Or.inr rfl)⟩

/-- The three minimal flooding cascade finsets of `pathGraph 6`. -/
theorem minimalFloodFinsets_pathGraph_six :
    minimalFloodFinsets (pathGraph 6) = {{0, 1, 3, 5}, {0, 2, 4, 5}, {0, 2, 3, 5}} := by
  refine eq_of_minimalFloodFinsets_cover ?_ ?_ ?_
  · intro M hM; rw [mem_floodFinsets_pathGraph_iff_fin (by decide)]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hM
    rcases hM with rfl | rfl | rfl <;> decide
  · intro M hM N hN hNM
    simp only [Finset.mem_insert, Finset.mem_singleton] at hM hN
    rcases hM with rfl | rfl | rfl <;> rcases hN with rfl | rfl | rfl <;>
      first | rfl | exact absurd hNM (by decide)
  · intro C hC
    obtain ⟨⟨h0, h5⟩, hcon⟩ := (mem_floodFinsets_pathGraph_iff_fin (by decide) C).mp hC
    change (0 : Fin 6) ∈ C at h0; change (5 : Fin 6) ∈ C at h5
    have h12 : (1 : Fin 6) ∈ C ∨ 2 ∈ C := hcon 1; have h23 : (2 : Fin 6) ∈ C ∨ 3 ∈ C := hcon 2
    have h34 : (3 : Fin 6) ∈ C ∨ 4 ∈ C := hcon 3
    by_cases h3 : (3 : Fin 6) ∈ C
    · by_cases h1 : (1 : Fin 6) ∈ C
      · exact ⟨{0, 1, 3, 5}, by decide, by simp [Finset.insert_subset_iff, h0, h1, h3, h5]⟩
      · exact ⟨{0, 2, 3, 5}, by decide, by simp [Finset.insert_subset_iff,
          h0, h12.resolve_left h1, h3, h5]⟩
    · exact ⟨{0, 2, 4, 5}, by decide, by simp [Finset.insert_subset_iff,
        h0, h23.resolve_right h3, h34.resolve_left h3, h5]⟩

/-- Example `\label{free vertices example}`: `pathGraph 6` and `pathGraph 3 ⊕g cycleGraph 3` both
have flood polynomial $x^4 (x + 1)(x + 3)$, yet `pathGraph 6` has `0` free vertices while
`pathGraph 3 ⊕g cycleGraph 3` has `1` free vertex (`Sum.inl 1`). -/
theorem free_vertices_example :
    floodPolynomial (pathGraph 6) =
        Polynomial.X ^ 4 * (Polynomial.X + 1) * (Polynomial.X + 3) ∧
      floodPolynomial (pathGraph 3 ⊕g cycleGraph 3) =
        Polynomial.X ^ 4 * (Polynomial.X + 1) * (Polynomial.X + 3) ∧
      minimalFloodFinsets (pathGraph 6) = {{0, 1, 3, 5}, {0, 2, 4, 5}, {0, 2, 3, 5}} ∧
      freeVertexFinset (pathGraph 6) = ∅ ∧ (freeVertexFinset (pathGraph 6)).card = 0 ∧
      freeVertexFinset (pathGraph 3 ⊕g cycleGraph 3) = {Sum.inl 1} ∧
      (freeVertexFinset (pathGraph 3 ⊕g cycleGraph 3)).card = 1 := by
  have hc3 : floodPolynomial (cycleGraph 3) = Polynomial.X ^ 3 + 3 * Polynomial.X ^ 2 := by
    have hc : ∀ k, floodCount (cycleGraph 3) k = ((Finset.univ.filter fun C : Finset (Fin 3) ↦
        cascadeFinsetSeq (cycleGraph 3) C 3 = Finset.univ ∧ C.card = k)).card := fun k ↦ by
      rw [floodCount_def, floodFinsets_eq_filter, Fintype.card_fin, Finset.filter_filter]
    have hcnt : floodCount (cycleGraph 3) 0 = 0 ∧ floodCount (cycleGraph 3) 1 = 0 ∧
        floodCount (cycleGraph 3) 2 = 3 ∧ floodCount (cycleGraph 3) 3 = 1 := by
      simp only [hc]; decide
    rw [floodPolynomial_eq_sum_range, Fintype.card_fin]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hcnt,
      Nat.cast_zero, Nat.cast_ofNat, Nat.cast_one, map_zero, map_ofNat, map_one]; ring
  have hf6 : freeVertexFinset (pathGraph 6) = ∅ := by
    ext v; rw [mem_freeVertexFinset, isFreeVertex_iff_minimalFloodFinsets,
      minimalFloodFinsets_pathGraph_six]; fin_cases v <;> decide
  have hfp3 : freeVertexFinset (pathGraph 3) = {1} := by
    ext v; rw [mem_freeVertexFinset, isFreeVertex_iff_minimalFloodFinsets,
      show minimalFloodFinsets (pathGraph 3) = {{0, 2}} by
        rw [minimalFloodFinsets_eq_filter]; decide]
    fin_cases v <;> decide
  have hfc3 : freeVertexFinset (cycleGraph 3) = ∅ := by
    ext v; rw [mem_freeVertexFinset, isFreeVertex_iff_minimalFloodFinsets,
      show minimalFloodFinsets (cycleGraph 3) = {{0, 1}, {0, 2}, {1, 2}} by
        rw [minimalFloodFinsets_eq_filter]; decide]
    fin_cases v <;> decide
  have hfsum : freeVertexFinset (pathGraph 3 ⊕g cycleGraph 3) = {Sum.inl 1} := by
    rw [freeVertexFinset_sum, hfp3, hfc3]; ext (a | b) <;> simp
  exact ⟨by rw [floodPolynomial_pathGraph_eq_floodFibPoly (by decide), floodFibPoly_six]; ring,
    by rw [floodPolynomial_sum, floodPolynomial_pathGraph_eq_floodFibPoly (by decide),
      floodFibPoly_three, hc3]; ring,
    minimalFloodFinsets_pathGraph_six, hf6, by simp [hf6], hfsum, by simp [hfsum]⟩

end FreeVertices

end Papers.arxiv_2504_04233

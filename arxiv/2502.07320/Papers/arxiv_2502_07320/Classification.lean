/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tài Huy Hà, Takayuki Hibi, "Vertex
   connectivity of chordal graphs", arXiv:2502.07320, https://arxiv.org/abs/2502.07320, DOI:
   https://doi.org/10.1016/j.disc.2025.114777. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2502_07320.Defs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
import PaperLib.Combinatorics.SimpleGraph.ChordalMetric
import PaperLib.Combinatorics.StructuralDecomposition.Cograph
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Chord
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Papers.arxiv_2502_07320.Connectivity
import Papers.arxiv_2502_07320.Examples
import Papers.arxiv_2502_07320.MinVertexCover
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Classification of Extremal Chordal* Graphs on Perfect-Square Vertex Counts

This module formalizes Section 2 (`Classification`) of Hà–Hibi, "Vertex connectivity of chordal
graphs" (`arXiv:2502.07320`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Non-uniqueness at `n = 6`**: `not_unique_iso_chordalStar_six` packages the non-isomorphic
   six-vertex chordal$^*$ witnesses `figOneLeft` and `SimpleGraph.threeSunGraph` of vertex
   connectivity `2`.
2. **Four-vertex classification (`n = 4`)**: `pathGraph_four_isChordalStar`,
   `pathGraph_four_vertexConnectivity`, `compl_corona_two_one_iso_pathGraph_four`, and
   `iso_pathGraph_four_of_isChordalStar_vertexConnectivity_eq_one`, showing that every chordal$^*$
   graph on `4` vertices with `κ(G) = 1` is a tree of maximum degree at most `2` and hence
   isomorphic to `SimpleGraph.pathGraph 4 ≃g
   ((⊤ : SimpleGraph (Fin 2)).corona (⊥ : SimpleGraph (Fin 1)))ᶜ`.
3. **Theorem 2.2 for all perfect squares `n = m ^ 2 ≥ 4`**:
   `iso_compl_corona_of_isChordalStar_vertexConnectivity_eq`,
   `compl_corona_isChordalStar_and_connectivity`, `chordalStar_extremal_unique_of_isSquare`,
   `exists_unique_iso_chordalStar_of_isSquare`, and
   `exists_unique_iso_chordalStar_int_of_isSquare`.

## Main declarations

* `Papers.arxiv_2502_07320.not_unique_iso_chordalStar_six`
* `Papers.arxiv_2502_07320.pathGraph_four_isChordalStar`
* `Papers.arxiv_2502_07320.pathGraph_four_vertexConnectivity`
* `Papers.arxiv_2502_07320.compl_corona_two_one_iso_pathGraph_four`
* `Papers.arxiv_2502_07320.iso_pathGraph_four_of_isChordalStar_vertexConnectivity_eq_one`
* `Papers.arxiv_2502_07320.iso_compl_corona_of_isChordalStar_vertexConnectivity_eq`
* `Papers.arxiv_2502_07320.compl_corona_isChordalStar_and_connectivity`
* `Papers.arxiv_2502_07320.chordalStar_extremal_unique_of_isSquare`
* `Papers.arxiv_2502_07320.exists_unique_iso_chordalStar_of_isSquare`
* `Papers.arxiv_2502_07320.exists_unique_iso_chordalStar_int_of_isSquare`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.07320`), Section 2
(`main.tex:380-389`, Theorem 2.2 `\label{classification}`).
-/

public section

namespace Papers.arxiv_2502_07320

/-! ### 1. Non-uniqueness of extremal chordal* graphs at `n = 6` -/

section NonUniquenessSix

/-- At `n = 6`, an extremal chordal$^*$ graph satisfying
`κ(G) = (6 - 1) - ⌈2√6 - 2⌉₊ = 2` is not unique up to graph isomorphism, as witnessed by
`figOneLeft` and `SimpleGraph.threeSunGraph`. -/
theorem not_unique_iso_chordalStar_six :
    ∃ G₁ G₂ : SimpleGraph (Fin 6),
      IsChordalStar G₁ ∧ IsChordalStar G₂ ∧
      G₁.vertexConnectivity = ((6 - 1 - ⌈2 * Real.sqrt (6 : ℝ) - 2⌉₊ : ℕ) : ℕ∞) ∧
      G₂.vertexConnectivity = ((6 - 1 - ⌈2 * Real.sqrt (6 : ℝ) - 2⌉₊ : ℕ) : ℕ∞) ∧
      IsEmpty (G₁ ≃g G₂) := by
  refine ⟨figOneLeft, SimpleGraph.threeSunGraph, figOneLeft_isChordalStar,
    threeSunGraph_isChordalStar, ?_, ?_, isEmpty_figOneLeft_iso_threeSunGraph⟩
  · rw [six_chordalStar_bound_eq_two]
    exact figOneLeft_vertexConnectivity
  · rw [six_chordalStar_bound_eq_two]
    exact threeSunGraph_vertexConnectivity

end NonUniquenessSix

/-! ### 2. Classification of extremal chordal* graphs on `4` vertices -/

section FourVertices

/-- The path graph `SimpleGraph.pathGraph 4` is chordal$^*$. -/
theorem pathGraph_four_isChordalStar : IsChordalStar (SimpleGraph.pathGraph 4) := by
  rw [isChordalStar_iff]
  refine ⟨(SimpleGraph.isAcyclic_pathGraph 4).isChordal, ?_⟩
  simp only [hasNoUniversalVertex_iff, SimpleGraph.IsUniversal]
  decide

/-- The path graph `SimpleGraph.pathGraph 4` has vertex connectivity `1`. -/
theorem pathGraph_four_vertexConnectivity : (SimpleGraph.pathGraph 4).vertexConnectivity = 1 := by
  refine le_antisymm ?_ ?_
  · exact (vertexConnectivity_le_encard_of_isolated_outside
      (G := SimpleGraph.pathGraph 4) (S := ({1} : Set (Fin 4))) (u := 0) (v := 2)
      (by decide) (by decide) (by decide) fun w hadj ↦ by
        rw [SimpleGraph.pathGraph_adj] at hadj
        fin_cases w <;> simp_all).trans_eq (Set.encard_singleton 1)
  · exact ((SimpleGraph.pathGraph 4).isVertexConnected_iff_le_vertexConnectivity 1).mp
      (SimpleGraph.isVertexConnected_one.mpr
        ⟨SimpleGraph.connected_pathGraph_add_one 3, inferInstance⟩)

/-- The complement `((⊤ : SimpleGraph (Fin 2)).corona (⊥ : SimpleGraph (Fin 1)))ᶜ` of the
`2`-clique corona with `1` pendant per vertex is isomorphic to `SimpleGraph.pathGraph 4`. -/
theorem compl_corona_two_one_iso_pathGraph_four :
    Nonempty
      (((⊤ : SimpleGraph (Fin 2)).corona (⊥ : SimpleGraph (Fin 1)))ᶜ ≃g
        SimpleGraph.pathGraph 4) := by
  let toFun : Fin 2 ⊕ (Fin 2 × Fin 1) → Fin 4
    | .inl i => if i = 0 then 0 else 3
    | .inr (i, _) => if i = 0 then 2 else 1
  let invFun : Fin 4 → Fin 2 ⊕ (Fin 2 × Fin 1) :=
    ![.inl 0, .inr (1, 0), .inr (0, 0), .inl 1]
  refine ⟨{ toFun := toFun
            invFun := invFun
            left_inv := fun x ↦ by
              rcases x with i | ⟨i, q⟩
              · fin_cases i <;> rfl
              · fin_cases i <;> fin_cases q <;> rfl
            right_inv := fun i ↦ by fin_cases i <;> rfl
            map_rel_iff' := fun {x y} ↦ by
              change (SimpleGraph.pathGraph 4).Adj (toFun x) (toFun y) ↔
                ((⊤ : SimpleGraph (Fin 2)).corona (⊥ : SimpleGraph (Fin 1)))ᶜ.Adj x y
              rw [SimpleGraph.compl_adj, SimpleGraph.pathGraph_adj]
              rcases x with i | ⟨i, q₁⟩ <;> rcases y with j | ⟨j, q₂⟩
              · fin_cases i <;> fin_cases j <;> decide
              · fin_cases i <;> fin_cases j <;> fin_cases q₂ <;> decide
              · fin_cases i <;> fin_cases j <;> fin_cases q₁ <;> decide
              · fin_cases i <;> fin_cases j <;> fin_cases q₁ <;> fin_cases q₂ <;> decide }⟩

private lemma three_le_degree_of_isCycle_adj_notMem_edges {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u x y : V} {c : G.Walk u u} (hc : c.IsCycle)
    (hx : x ∈ c.support) (hxy : G.Adj x y) (hnot : s(x, y) ∉ c.edges) :
    3 ≤ G.degree x := by
  classical
  let c' := c.rotate x hx
  have hc' : c'.IsCycle := hc.rotate hx
  have hnil : ¬ c'.Nil := hc'.not_nil
  have hadj1 : G.Adj x c'.snd := c'.adj_snd hnil
  have hadj2 : G.Adj x c'.penultimate := (c'.adj_penultimate hnil).symm
  have hne12 : c'.snd ≠ c'.penultimate := hc'.snd_ne_penultimate
  have hmem1 : s(x, c'.snd) ∈ c.edges :=
    (c.rotate_edges x hx).mem_iff.mp (c'.mk_start_snd_mem_edges hnil)
  have hmem2 : s(x, c'.penultimate) ∈ c.edges := by
    rw [Sym2.eq_swap]
    exact (c.rotate_edges x hx).mem_iff.mp (c'.mk_penultimate_end_mem_edges hnil)
  have hne_y1 : y ≠ c'.snd := fun h ↦ hnot (h ▸ hmem1)
  have hne_y2 : y ≠ c'.penultimate := fun h ↦ hnot (h ▸ hmem2)
  let T : Finset V := {y, c'.snd, c'.penultimate}
  have hT_card : T.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hne12]
    simp [hne_y1, hne_y2]
  have hT_sub : T ⊆ G.neighborFinset x := by
    intro z hz
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
    rw [SimpleGraph.mem_neighborFinset]
    rcases hz with rfl | rfl | rfl
    exacts [hxy, hadj1, hadj2]
  exact hT_card ▸ (Finset.card_le_card hT_sub).trans
    (G.card_neighborFinset_eq_degree (v := x)).le

/-- Every chordal$^*$ graph on `4` vertices with vertex connectivity `1` is isomorphic to
`SimpleGraph.pathGraph 4`. -/
theorem iso_pathGraph_four_of_isChordalStar_vertexConnectivity_eq_one
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcard : Fintype.card V = 4) (hG : IsChordalStar G)
    (hκ : G.vertexConnectivity = 1) :
    Nonempty (G ≃g SimpleGraph.pathGraph 4) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hvc1 : G.IsVertexConnected 1 :=
    (G.isVertexConnected_iff_le_vertexConnectivity 1).mpr (by rw [hκ]; exact le_rfl)
  have hconn : G.Connected := hvc1.connected one_ne_zero
  obtain ⟨hch, hno⟩ := isChordalStar_iff.mp hG
  have hdeg : ∀ x : V, G.degree x ≤ 2 := fun x ↦ by
    by_contra hlt
    have hge3 : 3 ≤ G.degree x := Nat.lt_of_not_ge hlt
    have hsub : G.neighborFinset x ⊆ Finset.univ.erase x := fun w hw ↦
      Finset.mem_erase.mpr
        ⟨(SimpleGraph.mem_neighborFinset G x w).mp hw |>.ne', Finset.mem_univ w⟩
    have hcard_er : (Finset.univ.erase x).card ≤ (G.neighborFinset x).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hcard,
        G.card_neighborFinset_eq_degree]
      exact hge3
    have heq : G.neighborFinset x = Finset.univ.erase x :=
      Finset.eq_of_subset_of_card_le hsub hcard_er
    apply hasNoUniversalVertex_iff.mp hno x
    intro w hne
    have hw : w ∈ G.neighborFinset x := by
      rw [heq]
      exact Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ w⟩
    exact (SimpleGraph.mem_neighborFinset G x w).mp hw
  have hacyc : G.IsAcyclic := by
    rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle]
    intro u c hc
    have h3 : 3 ≤ c.length := hc.three_le_length
    have htail_len : c.support.tail.length = c.length := by
      rw [List.length_tail, c.length_support]; omega
    have h4 : c.length ≤ 4 := by
      simpa [htail_len, hcard] using hc.support_nodup.length_le_card
    rcases eq_or_lt_of_le h4 with hlen4 | hlt4
    · obtain ⟨e, he⟩ := SimpleGraph.isChordal_iff_exists_isChord.mp hch hc (by omega)
      induction e with | h a b =>
      obtain ⟨hab, hnot, ha, _⟩ := SimpleGraph.Walk.isChord_sym2Mk.mp he
      have := three_le_degree_of_isCycle_adj_notMem_edges hc ha hab hnot
      have := hdeg a
      omega
    · have hlen3 : c.length = 3 := by omega
      let S : Finset V := c.support.tail.toFinset
      have hS_card : S.card = 3 := by
        rw [List.toFinset_card_of_nodup hc.support_nodup, htail_len, hlen3]
      have hu_mem : u ∈ S := List.mem_toFinset.mpr (c.end_mem_tail_support hc.not_nil)
      have hmem_S : ∀ w ∈ c.support, w ∈ S := fun w hw ↦ by
        rcases List.eq_or_mem_of_mem_cons
            (List.cons_head_tail c.support_ne_nil ▸ hw) with hhead | htail
        · rw [c.head_support] at hhead; exact hhead ▸ hu_mem
        · exact List.mem_toFinset.mpr htail
      have hdiff_pos : 0 < (Finset.univ \ S).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hcard, hS_card]
        decide
      obtain ⟨d, hd⟩ := Finset.card_pos.mp hdiff_pos
      have hd_not : d ∉ S := (Finset.mem_sdiff.mp hd).2
      have hd_not_supp : d ∉ c.support := fun hds ↦ hd_not (hmem_S d hds)
      have hdu : d ≠ u := fun h ↦ hd_not (h ▸ hu_mem)
      obtain ⟨p⟩ := hconn d u
      cases p with
      | nil => exact absurd rfl hdu
      | @cons _ x _ hadj _ =>
        have huniv : insert d S = Finset.univ := Finset.eq_of_subset_of_card_le
          (Finset.subset_univ _) (by rw [Finset.card_insert_of_notMem hd_not, hS_card,
            Finset.card_univ, hcard])
        have hx_mem : x ∈ insert d S := huniv ▸ Finset.mem_univ x
        have hx_S : x ∈ S := (Finset.mem_insert.mp hx_mem).resolve_left hadj.ne'
        have hx_supp : x ∈ c.support := List.mem_of_mem_tail (List.mem_toFinset.mp hx_S)
        have hnot_edge : s(x, d) ∉ c.edges := fun he ↦
          hd_not_supp (SimpleGraph.Walk.snd_mem_support_of_mem_edges c he)
        have := three_le_degree_of_isCycle_adj_notMem_edges hc hx_supp hadj.symm hnot_edge
        have := hdeg x
        omega
  have htree : G.IsTree := ⟨hconn, hacyc⟩
  have hiso := htree.nonempty_iso_pathGraph_of_degree_le_two hdeg
  rwa [hcard] at hiso

end FourVertices

/-! ### 3. Classification on perfect squares `n = m ^ 2 ≥ 4` (Theorem 2.2) -/

section PerfectSquares

/-- Every chordal$^*$ graph `G` on `m ^ 2` vertices (`2 ≤ m`) achieving the extremal vertex
connectivity `(m ^ 2 - 1) - ⌈2√(m ^ 2) - 2⌉₊` is isomorphic to
`((⊤ : SimpleGraph (Fin m)).corona (⊥ : SimpleGraph (Fin (m - 1))))ᶜ`. -/
theorem iso_compl_corona_of_isChordalStar_vertexConnectivity_eq
    {V : Type*} [Fintype V] {G : SimpleGraph V} {m : ℕ} (hm : 2 ≤ m)
    (hcard : Fintype.card V = m ^ 2) (hG : IsChordalStar G)
    (hκ : G.vertexConnectivity =
      ((Fintype.card V - 1 - ⌈2 * Real.sqrt (Fintype.card V : ℝ) - 2⌉₊ : ℕ) : ℕ∞)) :
    Nonempty (G ≃g ((⊤ : SimpleGraph (Fin m)).corona (⊥ : SimpleGraph (Fin (m - 1))))ᶜ) := by
  rcases eq_or_lt_of_le hm with rfl | hm3
  · have hcard4 : Fintype.card V = 4 := by rw [hcard]; norm_num
    have hceil4 : ⌈2 * Real.sqrt (Fintype.card V : ℝ) - 2⌉₊ = 2 := by
      rw [hcard]
      exact nat_ceil_two_mul_sqrt_sub_two_sq (by omega)
    have hκ1 : G.vertexConnectivity = 1 := by
      rw [hκ, hceil4, hcard4]
      norm_num
    obtain ⟨e₁⟩ := iso_pathGraph_four_of_isChordalStar_vertexConnectivity_eq_one hcard4 hG hκ1
    obtain ⟨e₂⟩ := compl_corona_two_one_iso_pathGraph_four
    exact ⟨e₁.trans e₂.symm⟩
  · have : Nonempty V := Fintype.card_pos_iff.mp (by rw [hcard]; nlinarith)
    have hno : HasNoUniversalVertex G := (isChordalStar_iff.mp hG).2
    have hiso : ∀ v : V, ∃ w : V, Gᶜ.Adj v w := fun v ↦
      SimpleGraph.exists_adj_iff_not_isIsolated.mpr
        (hasNoUniversalVertex_iff_compl_no_isolated.mp hno v)
    have hceil : ⌈2 * Real.sqrt (Fintype.card V : ℝ) - 2⌉₊ = 2 * m - 2 := by
      rw [hcard]
      exact nat_ceil_two_mul_sqrt_sub_two_sq (by omega)
    have hsum := chordalStar_vertexConnectivity_add_tauMax_compl_le hG
    rw [hκ, hceil, hcard, ← Nat.cast_add, ENat.natCast_le_natCast] at hsum
    have h2m_le : 2 * m - 2 ≤ m ^ 2 - 1 := by
      have hsq : 2 * m ≤ m ^ 2 := by nlinarith
      omega
    have htau_le : tauMax Gᶜ ≤ 2 * m - 2 := by omega
    have htau_ge : 2 * m - 2 ≤ tauMax Gᶜ := by
      simpa only [hceil] using ceil_two_mul_sqrt_sub_two_le_tauMax hiso
    have htau : tauMax Gᶜ = 2 * m - 2 := le_antisymm htau_le htau_ge
    obtain ⟨e⟩ := iso_corona_top_bot_of_tauMax_eq_two_mul_sub_two hm3 hcard hiso htau
    have ec : (Gᶜ)ᶜ ≃g ((⊤ : SimpleGraph (Fin m)).corona (⊥ : SimpleGraph (Fin (m - 1))))ᶜ :=
      SimpleGraph.Iso.compl e.symm
    rw [_root_.compl_compl G] at ec
    exact ⟨ec⟩

/-- For every `2 ≤ m`, `((⊤ : SimpleGraph (Fin m)).corona (⊥ : SimpleGraph (Fin (m - 1))))ᶜ` is
itself a chordal$^*$ graph on `m ^ 2` vertices with vertex connectivity
`(m ^ 2 - 1) - (2 * m - 2)`. -/
theorem compl_corona_isChordalStar_and_connectivity {m : ℕ} (hm : 2 ≤ m) :
    IsChordalStar ((⊤ : SimpleGraph (Fin m)).corona (⊥ : SimpleGraph (Fin (m - 1))))ᶜ ∧
      ((⊤ : SimpleGraph (Fin m)).corona (⊥ : SimpleGraph (Fin (m - 1))))ᶜ.vertexConnectivity =
        ((m ^ 2 - 1 - (2 * m - 2) : ℕ) : ℕ∞) := by
  rcases eq_or_lt_of_le hm with rfl | hm3
  · obtain ⟨e⟩ := compl_corona_two_one_iso_pathGraph_four
    refine ⟨(iso_isChordalStar_iff e).mpr pathGraph_four_isChordalStar, ?_⟩
    exact e.vertexConnectivity_eq.symm.trans pathGraph_four_vertexConnectivity
  · have hn2 : 2 ≤ m ^ 2 := by nlinarith
    have hceil : ⌈2 * Real.sqrt ((m ^ 2 : ℕ) : ℝ) - 2⌉₊ = 2 * m - 2 :=
      nat_ceil_two_mul_sqrt_sub_two_sq (by omega)
    obtain ⟨G₀, hG₀, hκ₀⟩ :=
      exists_chordalStar_vertexConnectivity_eq (n := m ^ 2) (κ := m ^ 2 - 1 - (2 * m - 2))
        hn2 (by rw [hceil])
    have hcard₀ : Fintype.card (Fin (m ^ 2)) = m ^ 2 := Fintype.card_fin (m ^ 2)
    have hκ₀' : G₀.vertexConnectivity =
        ((Fintype.card (Fin (m ^ 2)) - 1 -
          ⌈2 * Real.sqrt (Fintype.card (Fin (m ^ 2)) : ℝ) - 2⌉₊ : ℕ) : ℕ∞) := by
      rw [hcard₀, hceil]
      exact hκ₀
    obtain ⟨e⟩ :=
      iso_compl_corona_of_isChordalStar_vertexConnectivity_eq hm hcard₀ hG₀ hκ₀'
    exact ⟨(iso_isChordalStar_iff e).mp hG₀, e.vertexConnectivity_eq.trans hκ₀⟩

/-- Cross-type uniqueness: any two extremal chordal$^*$ graphs on finite vertex types of the
same perfect-square cardinality `n ≥ 4` are isomorphic. -/
theorem chordalStar_extremal_unique_of_isSquare
    {V₁ : Type*} {V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {n : ℕ}
    (hsq : IsSquare n) (hn : 4 ≤ n)
    (hcard₁ : Fintype.card V₁ = n) (hcard₂ : Fintype.card V₂ = n)
    (hG₁ : IsChordalStar G₁)
    (hκ₁ : G₁.vertexConnectivity = ((n - 1 - ⌈2 * Real.sqrt (n : ℝ) - 2⌉₊ : ℕ) : ℕ∞))
    (hG₂ : IsChordalStar G₂)
    (hκ₂ : G₂.vertexConnectivity = ((n - 1 - ⌈2 * Real.sqrt (n : ℝ) - 2⌉₊ : ℕ) : ℕ∞)) :
    Nonempty (G₁ ≃g G₂) := by
  rw [isSquare_iff_exists_sq] at hsq
  obtain ⟨m, rfl⟩ := hsq
  have hm : 2 ≤ m := by
    by_contra hlt
    have : m ≤ 1 := by omega
    nlinarith
  obtain ⟨e₁⟩ := iso_compl_corona_of_isChordalStar_vertexConnectivity_eq hm hcard₁ hG₁
    (by rw [hcard₁]; exact hκ₁)
  obtain ⟨e₂⟩ := iso_compl_corona_of_isChordalStar_vertexConnectivity_eq hm hcard₂ hG₂
    (by rw [hcard₂]; exact hκ₂)
  exact ⟨e₁.trans e₂.symm⟩

/-- **Theorem 2.2 (`\label{classification}`, `ℕ`-ceiling form)**: for every finite vertex type
`V` whose cardinality `n = Fintype.card V` is a perfect square with `4 ≤ n`, there exists a
chordal$^*$ graph `G` on `V` satisfying `κ(G) = (n - 1) - ⌈2√n - 2⌉₊`, and any two such graphs
on `V` are isomorphic. -/
theorem exists_unique_iso_chordalStar_of_isSquare
    {V : Type*} [Fintype V] (hcard : 4 ≤ Fintype.card V) (hsq : IsSquare (Fintype.card V)) :
    (∃ G : SimpleGraph V, IsChordalStar G ∧
      G.vertexConnectivity =
        ((Fintype.card V - 1 - ⌈2 * Real.sqrt (Fintype.card V : ℝ) - 2⌉₊ : ℕ) : ℕ∞)) ∧
    (∀ G₁ G₂ : SimpleGraph V,
      IsChordalStar G₁ →
      G₁.vertexConnectivity =
        ((Fintype.card V - 1 - ⌈2 * Real.sqrt (Fintype.card V : ℝ) - 2⌉₊ : ℕ) : ℕ∞) →
      IsChordalStar G₂ →
      G₂.vertexConnectivity =
        ((Fintype.card V - 1 - ⌈2 * Real.sqrt (Fintype.card V : ℝ) - 2⌉₊ : ℕ) : ℕ∞) →
      Nonempty (G₁ ≃g G₂)) := by
  refine ⟨?_, fun G₁ G₂ hG₁ hκ₁ hG₂ hκ₂ ↦
    chordalStar_extremal_unique_of_isSquare hsq hcard rfl rfl hG₁ hκ₁ hG₂ hκ₂⟩
  obtain ⟨G₀, hG₀, hκ₀⟩ :=
    exists_chordalStar_vertexConnectivity_eq (n := Fintype.card V) (by omega) le_rfl
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let iso : G₀.comap eV ≃g G₀ := SimpleGraph.Iso.comap eV G₀
  exact ⟨G₀.comap eV, (iso_isChordalStar_iff iso).mpr hG₀,
    iso.vertexConnectivity_eq.symm.trans hκ₀⟩

private lemma vertexConnectivity_toNat_int_eq_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hn : 1 ≤ Fintype.card V) :
    (G.vertexConnectivity.toNat : ℤ) =
        (Fintype.card V : ℤ) - 1 - ⌈2 * Real.sqrt (Fintype.card V : ℝ) - 2⌉ ↔
      G.vertexConnectivity =
        ((Fintype.card V - 1 - ⌈2 * Real.sqrt (Fintype.card V : ℝ) - 2⌉₊ : ℕ) : ℕ∞) := by
  have hceil_le := nat_ceil_two_mul_sqrt_sub_two_le_pred hn
  rw [int_ceil_two_mul_sqrt_sub_two_eq_nat_ceil hn]
  have hκ_eq : G.vertexConnectivity = (G.vertexConnectivity.toNat : ℕ∞) :=
    (ENat.natCast_toNat G.vertexConnectivity_ne_top).symm
  constructor
  · intro h
    rw [hκ_eq, ENat.natCast_inj]
    omega
  · intro h
    rw [hκ_eq, ENat.natCast_inj] at h
    omega

/-- **Theorem 2.2 (`\label{classification}`, integer-ceiling form)**: for every finite vertex
type `V` whose cardinality `n = Fintype.card V` is a perfect square with `4 ≤ n`, there exists a
chordal$^*$ graph `G` on `V` satisfying `κ(G) = (n - 1) - ⌈2√n - 2⌉`, and any two such graphs on
`V` are isomorphic. -/
theorem exists_unique_iso_chordalStar_int_of_isSquare
    {V : Type*} [Fintype V] (hcard : 4 ≤ Fintype.card V) (hsq : IsSquare (Fintype.card V)) :
    (∃ G : SimpleGraph V, IsChordalStar G ∧
      (G.vertexConnectivity.toNat : ℤ) =
        (Fintype.card V : ℤ) - 1 - ⌈2 * Real.sqrt (Fintype.card V : ℝ) - 2⌉) ∧
    (∀ G₁ G₂ : SimpleGraph V,
      IsChordalStar G₁ →
      (G₁.vertexConnectivity.toNat : ℤ) =
        (Fintype.card V : ℤ) - 1 - ⌈2 * Real.sqrt (Fintype.card V : ℝ) - 2⌉ →
      IsChordalStar G₂ →
      (G₂.vertexConnectivity.toNat : ℤ) =
        (Fintype.card V : ℤ) - 1 - ⌈2 * Real.sqrt (Fintype.card V : ℝ) - 2⌉ →
      Nonempty (G₁ ≃g G₂)) := by
  have hn1 : 1 ≤ Fintype.card V := by omega
  obtain ⟨⟨G, hG, hκ⟩, huniq⟩ := exists_unique_iso_chordalStar_of_isSquare hcard hsq
  refine ⟨⟨G, hG, (vertexConnectivity_toNat_int_eq_iff hn1).mpr hκ⟩,
    fun G₁ G₂ hG₁ hκ₁ hG₂ hκ₂ ↦ huniq G₁ G₂ hG₁ ((vertexConnectivity_toNat_int_eq_iff hn1).mp hκ₁)
      hG₂ ((vertexConnectivity_toNat_int_eq_iff hn1).mp hκ₂)⟩

end PerfectSquares

end Papers.arxiv_2502_07320

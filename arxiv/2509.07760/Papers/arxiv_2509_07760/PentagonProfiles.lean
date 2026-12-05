module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yisai Xue, "A directed
   Andrásfai-Erdős-Sós theorem and chromatic profiles of oriented cycles", arXiv:2509.07760,
   https://arxiv.org/abs/2509.07760. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07760.Defs
public import Papers.arxiv_2509_07760.PentagonPathIntersection
public import Papers.arxiv_2509_07760.PentagonTriangleCase

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pentagon Profiles and Bipartiteness Threshold (`arxiv-2509.07760`, Section 4 & Theorem 1.4)

Formalization of the remaining pentagon cases (`oddGirth = 5` and `oddGirth ≥ 7`), the repaired
bipartiteness threshold theorem `thm:bipartite`, and Theorem 1.4 (`thm:C5`) from Yisai Xue,
*"A directed Andrásfai–Erdős–Sós theorem and chromatic profiles of oriented cycles"*
(`arXiv:2509.07760`), proved under standard Lean axioms.

## Main declarations

- `antiPath_commonOut_ncard_ge`, `exists_commonOut_notMem_of_cliqueFree_three`: Claim
  `cl:anti-path` (`N⁺(u) ∩ N⁺(v) = ∅`, `N⁺(v) ∩ N⁺(w) = ∅`, `|N⁺(u) ∩ N⁺(w)| ≥ 3 ε |V|`).
- `containsCopy_pentagons_of_oddGirth_five`: Case 2 of `thm:bipartite` (`oddGirth = 5`), morphing
  any 5-cycle into `C'_5`, `C''_5`, and `C'''_5`.
- `not_seven_le_oddGirth_of_minOutDegree`: Case 3 of `thm:bipartite` (`7 ≤ oddGirth`).
- `colorable_two_of_isFree_pentagon_of_minOutDegree`,
  `isBipartite_of_isFree_pentagon_of_minOutDegree`,
  `isBipartite_of_isFree_pentagon_of_minOutDegree_lt`: repaired `thm:bipartite`.
- `isDirChromaticAdmissible_pentagons_of_gt_third`,
  `not_isDirChromaticAdmissible_c5OneBack_of_lt_third`,
  `not_isDirChromaticAdmissible_c5TwoBack_of_lt_third`,
  `not_isDirChromaticAdmissible_c5TwoSinkTwoSource_of_lt_third`, `chromaticProfile_c5OneBack`,
  `chromaticProfile_c5TwoBack`, `chromaticProfile_c5TwoSinkTwoSource`,
  `chromaticProfile_pentagons`: Theorem 1.4 (`thm:C5`, `δ⁺_χ(H, 2) = 1 / 3`).
- `thm_bipartite_nonvacuous`: joint non-vacuity witness on `K_{m,m}`.

## Source correspondence

- `main.tex` (`arXiv:2509.07760`, lines 268–270, 1225–1507):
  - `\label{cl:anti-path}`: `antiPath_commonOut_ncard_ge`,
    `exists_commonOut_notMem_of_cliqueFree_three`.
  - `\label{thm:bipartite}`:
    `containsCopy_pentagons_of_oddGirth_five`, `not_seven_le_oddGirth_of_minOutDegree`,
    `colorable_two_of_isFree_pentagon_of_minOutDegree`,
    `isBipartite_of_isFree_pentagon_of_minOutDegree`.
  - `\label{thm:C5}`: `chromaticProfile_c5OneBack`, `chromaticProfile_c5TwoBack`,
    `chromaticProfile_c5TwoSinkTwoSource`, `chromaticProfile_pentagons`.

## Formalization Notes

See `README.md#formalization-notes` for `thm:bipartite` and `eq:profile`: the literal
statement of `thm:bipartite` omits looplessness and a lower bound `N₀ ≤ |V|` (see
`ErrataCounterexamples.lean` for `Fin 4` and `Fin 8` counterexamples); the repaired theorem here
adds those hypotheses, which suffice to establish `chromaticProfile H 2 = 1 / 3` (`thm:C5`).
-/

public section

namespace Papers.arxiv_2509_07760

open Finset Function

universe u

/-! ### Private Combinatorial Helpers -/

section Helpers

private lemma nodup_five {α : Type*} {a b c d e : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    ([a, b, c, d, e] : List α).Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true]
  exact ⟨⟨hab, hac, had, hae⟩, ⟨hbc, hbd, hbe⟩, ⟨hcd, hce⟩, hde⟩

private lemma card_insert5_le {α : Type*} [DecidableEq α] (a b c d e : α) :
    ({a, b, c, d, e} : Finset α).card ≤ 5 := by
  have h1 : ({a, b, c, d, e} : Finset α).card ≤ ({b, c, d, e} : Finset α).card + 1 :=
    Finset.card_insert_le a {b, c, d, e}
  have h2 : ({b, c, d, e} : Finset α).card ≤ ({c, d, e} : Finset α).card + 1 :=
    Finset.card_insert_le b {c, d, e}
  have h3 : ({c, d, e} : Finset α).card ≤ ({d, e} : Finset α).card + 1 :=
    Finset.card_insert_le c {d, e}
  have h4 : ({d, e} : Finset α).card ≤ 2 := Finset.card_le_two
  omega

private lemma disjoint_outNeighborSet_of_adj_of_cliqueFree_three {V : Type*} (D : Digraph V)
    (hloop : D.IsLoopless) (hcf : D.toSimpleGraphInclusive.CliqueFree 3)
    {x y : V} (hxy : D.toSimpleGraphInclusive.Adj x y) :
    Disjoint (D.outNeighborSet x) (D.outNeighborSet y) := by
  classical
  rw [Set.disjoint_left]
  intro z hzx hzy
  rw [Digraph.mem_outNeighborSet_iff] at hzx hzy
  have hxz : D.toSimpleGraphInclusive.Adj x z := ⟨hloop.ne_of_adj hzx, .inl hzx⟩
  have hyz : D.toSimpleGraphInclusive.Adj y z := ⟨hloop.ne_of_adj hzy, .inl hzy⟩
  refine hcf {x, y, z} ?_
  rw [SimpleGraph.is3Clique_iff]
  exact ⟨x, y, z, hxy, hxz, hyz, rfl⟩

end Helpers

/-! ### Claim `cl:anti-path` and Case 2 (`oddGirth = 5`) -/

section OddGirthFive

/-- Claim `cl:anti-path` (intersection bound): in a loopless digraph `D` whose underlying simple
graph is triangle-free with `δ⁺(D) ≥ (1 / 3 + ε) |V|`, any three vertices `u, v, w` with
`G.Adj u v` and `G.Adj v w` satisfy `N⁺(u) ∩ N⁺(v) = ∅`, `N⁺(v) ∩ N⁺(w) = ∅`, and
`|N⁺(u) ∩ N⁺(w)| ≥ 3 * ε * |V|`. -/
theorem antiPath_commonOut_ncard_ge {V : Type*} [Fintype V] (D : Digraph V)
    (hloop : D.IsLoopless) (hcf : D.toSimpleGraphInclusive.CliqueFree 3) {ε : ℝ}
    (hdeg : (1 / 3 + ε) * (Fintype.card V : ℝ) ≤ (D.minOutDegree : ℝ))
    {u v w : V} (huv : D.toSimpleGraphInclusive.Adj u v)
    (hvw : D.toSimpleGraphInclusive.Adj v w) :
    Disjoint (D.outNeighborSet u) (D.outNeighborSet v) ∧
      Disjoint (D.outNeighborSet v) (D.outNeighborSet w) ∧
      3 * ε * (Fintype.card V : ℝ) ≤
        ((D.outNeighborSet u ∩ D.outNeighborSet w).ncard : ℝ) := by
  classical
  have huv_disj := disjoint_outNeighborSet_of_adj_of_cliqueFree_three D hloop hcf huv
  have hvw_disj := disjoint_outNeighborSet_of_adj_of_cliqueFree_three D hloop hcf hvw
  refine ⟨huv_disj, hvw_disj, ?_⟩
  let Nu : Finset V := Finset.univ.filter (D.Adj u)
  let Nv : Finset V := Finset.univ.filter (D.Adj v)
  let Nw : Finset V := Finset.univ.filter (D.Adj w)
  have hset : ∀ x, (Finset.univ.filter (D.Adj x) : Set V) = D.outNeighborSet x := fun x ↦ by
    ext z; simp [Digraph.mem_outNeighborSet_iff]
  have hdisj_uv : Disjoint Nu Nv := by rwa [← Finset.disjoint_coe, hset u, hset v]
  have hdisj_vw : Disjoint Nv Nw := by rwa [← Finset.disjoint_coe, hset v, hset w]
  have hcu := Finset.card_union_add_card_inter Nu Nw
  have hc_all := Finset.card_union_of_disjoint
    (Finset.disjoint_union_left.mpr ⟨hdisj_uv, hdisj_vw.symm⟩)
  have hle_univ : ((Nu ∪ Nw) ∪ Nv).card ≤ Fintype.card V :=
    (Finset.card_le_univ _).trans_eq Finset.card_univ
  have hsum_real : (Nu.card : ℝ) + (Nv.card : ℝ) + (Nw.card : ℝ) ≤
      (Fintype.card V : ℝ) + ((Nu ∩ Nw).card : ℝ) := by
    exact_mod_cast (by omega : Nu.card + Nv.card + Nw.card ≤ Fintype.card V + (Nu ∩ Nw).card)
  have hcard_ge : ∀ x : V, (1 / 3 + ε) * (Fintype.card V : ℝ) ≤
      ((Finset.univ.filter (D.Adj x)).card : ℝ) := fun x ↦ by
    rw [← D.outDegree_eq_card_filter x]
    exact hdeg.trans (Nat.cast_le.mpr (D.minOutDegree_le x))
  have hinter_eq : (D.outNeighborSet u ∩ D.outNeighborSet w).ncard = (Nu ∩ Nw).card := by
    rw [← hset u, ← hset w, ← Finset.coe_inter, Set.ncard_coe_finset]
  rw [hinter_eq]
  have hNu : (1 / 3 + ε) * (Fintype.card V : ℝ) ≤ (Nu.card : ℝ) := hcard_ge u
  have hNv : (1 / 3 + ε) * (Fintype.card V : ℝ) ≤ (Nv.card : ℝ) := hcard_ge v
  have hNw : (1 / 3 + ε) * (Fintype.card V : ℝ) ≤ (Nw.card : ℝ) := hcard_ge w
  linarith

/-- Claim `cl:anti-path` (avoiding form): under the hypotheses of `antiPath_commonOut_ncard_ge`,
if `6 ≤ 3 * ε * |V|` and `S.card ≤ 5`, there exists `v' ∉ S` with `D.Adj u v'` and `D.Adj w v'`.
-/
theorem exists_commonOut_notMem_of_cliqueFree_three {V : Type*} [Fintype V] (D : Digraph V)
    (hloop : D.IsLoopless) (hcf : D.toSimpleGraphInclusive.CliqueFree 3) {ε : ℝ}
    (hdeg : (1 / 3 + ε) * (Fintype.card V : ℝ) ≤ (D.minOutDegree : ℝ))
    (h3ε : 6 ≤ 3 * ε * (Fintype.card V : ℝ))
    {u v w : V} (huv : D.toSimpleGraphInclusive.Adj u v)
    (hvw : D.toSimpleGraphInclusive.Adj v w)
    (S : Finset V) (hS : S.card ≤ 5) :
    ∃ v' : V, v' ∉ S ∧ D.Adj u v' ∧ D.Adj w v' := by
  classical
  have hncard := (antiPath_commonOut_ncard_ge D hloop hcf hdeg huv hvw).2.2
  let C : Finset V := Finset.univ.filter fun x ↦ D.Adj u x ∧ D.Adj w x
  have hC_set : (C : Set V) = D.outNeighborSet u ∩ D.outNeighborSet w := by
    ext x; simp [C, Digraph.mem_outNeighborSet_iff]
  have hC_card : 6 ≤ C.card := by
    rw [← hC_set, Set.ncard_coe_finset] at hncard
    exact_mod_cast h3ε.trans hncard
  have hsdiff := Finset.card_le_card_sdiff_add_card (s := C) (t := S)
  obtain ⟨v', hv'⟩ := Finset.card_pos.mp (by omega : 0 < (C \ S).card)
  have hv'_mem := Finset.mem_sdiff.mp hv'
  have hv'_adj := (Finset.mem_filter.mp hv'_mem.1).2
  exact ⟨v', hv'_mem.2, hv'_adj.1, hv'_adj.2⟩

private lemma exists_pentagon_of_oddGirth_five {V : Type*} {G : SimpleGraph V}
    (hg : G.oddGirth = 5) :
    ∃ a b c d e : V, ([b, c, d, e, a] : List V).Nodup ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a := by
  have hnb : ¬ G.IsBipartite := fun hb ↦ by
    rw [SimpleGraph.oddGirth_eq_zero.mpr hb] at hg
    omega
  obtain ⟨a, w, hw, _, hlen⟩ := SimpleGraph.exists_oddGirth_eq_length hnb
  rw [hg] at hlen
  rcases w with _ | ⟨hab, w₁⟩; · simp at hlen
  rcases w₁ with _ | ⟨hbc, w₂⟩; · simp at hlen
  rcases w₂ with _ | ⟨hcd, w₃⟩; · simp at hlen
  rcases w₃ with _ | ⟨hde, w₄⟩; · simp at hlen
  rcases w₄ with _ | ⟨hea, w₅⟩; · simp at hlen
  rcases w₅ with _ | ⟨_, _⟩
  · refine ⟨a, _, _, _, _, ?_, hab, hbc, hcd, hde, hea⟩
    simpa [SimpleGraph.Walk.support_cons, List.tail_cons] using hw.support_nodup
  · simp at hlen

/-- Case 2 of `thm:bipartite` (`oddGirth = 5`): every sufficiently large loopless digraph with
`oddGirth(G(D)) = 5` and `δ⁺(D) ≥ (1 / 3 + ε) |V|` contains `C'_5`, `C''_5`, and `C'''_5`. -/
theorem containsCopy_pentagons_of_oddGirth_five {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (D : Digraph V),
      N₀ ≤ Fintype.card V → D.IsLoopless →
      D.toSimpleGraphInclusive.oddGirth = 5 →
      (1 / 3 + ε) * (Fintype.card V : ℝ) ≤ (D.minOutDegree : ℝ) →
      c5OneBack.ContainsCopy D ∧ c5TwoBack.ContainsCopy D ∧
        c5TwoSinkTwoSource.ContainsCopy D := by
  refine ⟨Nat.ceil (2 / ε), fun {V} _ D hN hloop hg hdeg ↦ ?_⟩
  classical
  have h3ε : 6 ≤ 3 * ε * (Fintype.card V : ℝ) := by
    have h1 : 2 / ε ≤ (Fintype.card V : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hN)
    have h2 : 2 ≤ (Fintype.card V : ℝ) * ε := (div_le_iff₀ hε).mp h1
    linarith
  let G := D.toSimpleGraphInclusive
  have hnb : ¬ G.IsBipartite := fun hb ↦ by
    rw [SimpleGraph.oddGirth_eq_zero.mpr hb] at hg
    omega
  have hcf : G.CliqueFree 3 := by
    rw [SimpleGraph.cliqueFree_three_iff_five_le_eoddGirth,
      ← SimpleGraph.natCast_oddGirth_eq_eoddGirth hnb]
    dsimp [G]
    rw [hg]
    simp
  have hG_of_D : ∀ {x y : V}, D.Adj x y → G.Adj x y := fun h ↦ ⟨hloop.ne_of_adj h, .inl h⟩
  obtain ⟨v₁, v₂, v₃, v₄, v₅, hnodup, h12, h23, h34, h45, h51⟩ :=
    exists_pentagon_of_oddGirth_five hg
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hnodup
  rcases hnodup with ⟨⟨hv23, hv24, hv25, hv21⟩, ⟨hv34, hv35, hv31⟩, ⟨hv45, hv41⟩, hv51⟩
  have hstep : ∀ {u v w : V}, G.Adj u v → G.Adj v w → ∀ S : Finset V, S.card ≤ 5 →
      ∃ v' : V, v' ∉ S ∧ D.Adj u v' ∧ D.Adj w v' :=
    fun huv hvw S hS ↦
      exists_commonOut_notMem_of_cliqueFree_three D hloop hcf hdeg h3ε huv hvw S hS
  obtain ⟨v₅', hv₅'S, hv15', hv45'⟩ :=
    hstep h51.symm h45.symm {v₁, v₂, v₃, v₄, v₅} (card_insert5_le _ _ _ _ _)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hv₅'S
  rcases hv₅'S with ⟨hv5'1, hv5'2, hv5'3, hv5'4, _⟩
  have hC5' : c5OneBack.ContainsCopy D := by
    obtain ⟨v₄', hv₄'S, hv34', hv5'4'⟩ :=
      hstep h34 (hG_of_D hv45') {v₁, v₂, v₃, v₄, v₅'} (card_insert5_le _ _ _ _ _)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hv₄'S
    rcases hv₄'S with ⟨hv4'1, hv4'2, hv4'3, hv4'4, hv4'5'⟩
    obtain ⟨v₃', hv₃'S, hv23', hv4'3'⟩ :=
      hstep h23 (hG_of_D hv34') {v₁, v₂, v₃, v₄', v₅'} (card_insert5_le _ _ _ _ _)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hv₃'S
    rcases hv₃'S with ⟨hv3'1, hv3'2, hv3'3, hv3'4', hv3'5'⟩
    obtain ⟨v₂', hv₂'S, hv12', hv3'2'⟩ :=
      hstep h12 (hG_of_D hv23') {v₁, v₂, v₃', v₄', v₅'} (card_insert5_le _ _ _ _ _)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hv₂'S
    rcases hv₂'S with ⟨hv2'1, hv2'2, hv2'3', hv2'4', hv2'5'⟩
    refine copy_c5OneBack_of_arcs (nodup_five hv5'1.symm hv4'1.symm hv3'1.symm hv2'1.symm
      hv4'5'.symm hv3'5'.symm hv2'5'.symm hv3'4'.symm hv2'4'.symm hv2'3'.symm)
      hv15' hv5'4' hv4'3' hv3'2' hv12'
  obtain ⟨v₃'', hv₃''S, hv23'', hv43''⟩ :=
    hstep h23 h34 {v₁, v₂, v₃, v₄, v₅'} (card_insert5_le _ _ _ _ _)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hv₃''S
  rcases hv₃''S with ⟨hv3''1, hv3''2, hv3''3, hv3''4, hv3''5'⟩
  obtain ⟨v₄'', hv₄''S, hv3''4'', hv5'4''⟩ :=
    hstep (hG_of_D hv43'').symm (hG_of_D hv45') {v₁, v₂, v₃'', v₄, v₅'}
      (card_insert5_le _ _ _ _ _)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hv₄''S
  rcases hv₄''S with ⟨hv4''1, hv4''2, hv4''3'', hv4''4, hv4''5'⟩
  have hnodup3 : ([v₁, v₂, v₃'', v₄, v₅'] : List V).Nodup :=
    nodup_five hv21.symm hv3''1.symm hv41.symm hv5'1.symm
      hv3''2.symm hv24 hv5'2.symm hv3''4 hv3''5' hv5'4.symm
  have hnodup2 : ([v₁, v₂, v₃'', v₄'', v₅'] : List V).Nodup :=
    nodup_five hv21.symm hv3''1.symm hv4''1.symm hv5'1.symm
      hv3''2.symm hv4''2.symm hv5'2.symm hv4''3''.symm hv3''5' hv4''5'
  have hnodup3_rev : ([v₂, v₁, v₅', v₄, v₃''] : List V).Nodup :=
    nodup_five hv21 hv5'2.symm hv24 hv3''2.symm
      hv5'1.symm hv41.symm hv3''1.symm hv5'4 hv3''5'.symm hv3''4.symm
  have hnodup2_rev : ([v₂, v₁, v₅', v₄'', v₃''] : List V).Nodup :=
    nodup_five hv21 hv5'2.symm hv4''2.symm hv3''2.symm
      hv5'1.symm hv4''1.symm hv3''1.symm hv4''5'.symm hv3''5'.symm hv4''3''
  rcases h12.2 with h12D | h21D
  · exact ⟨hC5',
      copy_c5TwoBack_of_arcs hnodup2 h12D hv23'' hv3''4'' hv15' hv5'4'',
      copy_c5TwoSinkTwoSource_of_arcs hnodup3 h12D hv23'' hv43'' hv45' hv15'⟩
  · exact ⟨hC5',
      copy_c5TwoBack_of_arcs hnodup2_rev h21D hv15' hv5'4'' hv23'' hv3''4'',
      copy_c5TwoSinkTwoSource_of_arcs hnodup3_rev h21D hv15' hv45' hv43'' hv23''⟩

end OddGirthFive

/-! ### Case 3 (`7 ≤ oddGirth`) -/

section OddGirthSeven

private lemma odd_arc_shortcut {a b c g : ℕ} (hg : 7 ≤ g) (hodd : Odd g)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hsum : a + b + c = g) :
    (Odd a ∧ a + 2 < g) ∨ (Odd b ∧ b + 2 < g) ∨ (Odd c ∧ c + 2 < g) := by
  rcases hodd with ⟨kg, rfl⟩
  rcases Nat.even_or_odd a with ⟨ka, rfl⟩ | ⟨ka, rfl⟩ <;>
    rcases Nat.even_or_odd b with ⟨kb, rfl⟩ | ⟨kb, rfl⟩ <;>
    rcases Nat.even_or_odd c with ⟨kc, rfl⟩ | ⟨kc, rfl⟩ <;>
    try omega
  · exact .inr (.inr ⟨⟨kc, rfl⟩, by omega⟩)
  · exact .inr (.inl ⟨⟨kb, rfl⟩, by omega⟩)
  · exact .inl ⟨⟨ka, rfl⟩, by omega⟩
  · by_cases h : (2 * ka + 1) + 2 < 2 * kg + 1
    · exact .inl ⟨⟨ka, rfl⟩, h⟩
    · exact .inr (.inl ⟨⟨kb, rfl⟩, by omega⟩)

private lemma walk_segment_forward {V : Type*} {G : SimpleGraph V} {a : V}
    (w : G.Walk a a) {i j : ℕ} (hi : i ≤ j) (hj : j ≤ w.length) :
    ∃ p : G.Walk (w.getVert i) (w.getVert j), p.length = j - i := by
  let p : G.Walk (w.getVert i) (w.getVert j) :=
    ((w.drop i).take (j - i)).copy rfl (by rw [SimpleGraph.Walk.drop_getVert,
      Nat.add_sub_of_le hi])
  refine ⟨p, ?_⟩
  simp only [p, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length,
    SimpleGraph.Walk.drop_length]
  omega

private lemma walk_segment_wrap {V : Type*} {G : SimpleGraph V} {a : V}
    (w : G.Walk a a) {i j : ℕ} (hi : i ≤ w.length) (_hj : j ≤ w.length) :
    ∃ p : G.Walk (w.getVert j) (w.getVert i), p.length = (w.length - j) + i := by
  refine ⟨(w.drop j).append (w.take i), ?_⟩
  simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.drop_length,
    SimpleGraph.Walk.take_length]
  omega

private lemma contradiction_of_odd_walk_shortcut {V : Type*} {G : SimpleGraph V}
    {v p q : V} (hp : G.Adj p v) (hq : G.Adj q v) (seg : G.Walk p q)
    (hodd : Odd seg.length) (hlt : seg.length + 2 < G.oddGirth) : False := by
  let c : G.Walk v v := SimpleGraph.Walk.cons hp.symm (seg.concat hq)
  have hc_len : c.length = seg.length + 2 := by
    simp [c, SimpleGraph.Walk.length_concat]
  have hc_odd : Odd c.length := by
    rw [hc_len]
    simpa [Nat.odd_iff] using hodd
  have hle := c.oddGirth_le_length_of_odd hc_odd
  omega

private lemma cycle_getVert_injective {V : Type*} {G : SimpleGraph V} {a : V}
    {w : G.Walk a a} (hw : w.IsCycle) :
    Injective (fun i : Fin w.length ↦ w.getVert i.val) := by
  intro i j hij
  have hnodup : w.support.dropLast.Nodup := hw.nodup_dropLast_support
  have hlen_dl : w.support.dropLast.length = w.length := by
    rw [List.length_dropLast, w.length_support, Nat.add_sub_cancel]
  have hi_lt : i.val < w.support.dropLast.length := by rw [hlen_dl]; exact i.isLt
  have hj_lt : j.val < w.support.dropLast.length := by rw [hlen_dl]; exact j.isLt
  have hi_eq : w.support.dropLast[i.val] = w.getVert i.val := by
    rw [List.getElem_dropLast, w.getVert_eq_support_getElem i.isLt.le]
  have hj_eq : w.support.dropLast[j.val] = w.getVert j.val := by
    rw [List.getElem_dropLast, w.getVert_eq_support_getElem j.isLt.le]
  have hget : w.support.dropLast[i.val] = w.support.dropLast[j.val] :=
    hi_eq.trans (hij.trans hj_eq.symm)
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hget)

/-- Case 3 of `thm:bipartite` (`7 ≤ oddGirth`): no finite loopless digraph with
`7 ≤ oddGirth(G(D))` can satisfy `δ⁺(D) ≥ (1 / 3 + ε) |V|` for any `0 < ε`. -/
theorem not_seven_le_oddGirth_of_minOutDegree {V : Type*} [Fintype V] (D : Digraph V)
    (hloop : D.IsLoopless) {ε : ℝ} (hε : 0 < ε)
    (h7 : 7 ≤ D.toSimpleGraphInclusive.oddGirth)
    (hdeg : (1 / 3 + ε) * (Fintype.card V : ℝ) ≤ (D.minOutDegree : ℝ)) : False := by
  classical
  let G := D.toSimpleGraphInclusive
  have hnb : ¬ G.IsBipartite := fun hb ↦ by
    have h0 : D.toSimpleGraphInclusive.oddGirth = 0 := SimpleGraph.oddGirth_eq_zero.mpr hb
    omega
  obtain ⟨a, w, hw, hodd_w, hg_len⟩ := SimpleGraph.exists_oddGirth_eq_length hnb
  have hw7 : 7 ≤ w.length := hg_len ▸ h7
  let u : Fin w.length → V := fun i ↦ w.getVert i.val
  have hu_inj : Injective u := cycle_getVert_injective hw
  have hidx_le_two : ∀ v : V,
      (Finset.univ.filter fun i : Fin w.length ↦ G.Adj (u i) v).card ≤ 2 := by
    intro v
    by_contra hgt
    let T := Finset.univ.filter fun i : Fin w.length ↦ G.Adj (u i) v
    have h3 : 3 ≤ T.card := by change ¬ (T.card ≤ 2) at hgt; omega
    let σ := T.orderEmbOfFin rfl
    let i₀ := σ ⟨0, by omega⟩
    let i₁ := σ ⟨1, by omega⟩
    let i₂ := σ ⟨2, by omega⟩
    have h01 : i₀.val < i₁.val :=
      σ.strictMono (Fin.mk_lt_mk.mpr (by decide : 0 < 1))
    have h12 : i₁.val < i₂.val :=
      σ.strictMono (Fin.mk_lt_mk.mpr (by decide : 1 < 2))
    have hadj0 : G.Adj (u i₀) v := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem T rfl _)).2
    have hadj1 : G.Adj (u i₁) v := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem T rfl _)).2
    have hadj2 : G.Adj (u i₂) v := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem T rfl _)).2
    have hshortcuts := odd_arc_shortcut hw7 hodd_w
      (by omega : 1 ≤ i₁.val - i₀.val) (by omega : 1 ≤ i₂.val - i₁.val)
      (by have := i₂.isLt; omega : 1 ≤ (w.length - i₂.val) + i₀.val)
      (by have := i₂.isLt; omega)
    rcases hshortcuts with ⟨hoa, hla⟩ | ⟨hob, hlb⟩ | ⟨hoc, hlc⟩
    · obtain ⟨seg, hseg⟩ := walk_segment_forward w h01.le i₁.isLt.le
      exact contradiction_of_odd_walk_shortcut hadj0 hadj1 seg (hseg ▸ hoa)
        (by rw [hseg, hg_len]; exact hla)
    · obtain ⟨seg, hseg⟩ := walk_segment_forward w h12.le i₂.isLt.le
      exact contradiction_of_odd_walk_shortcut hadj1 hadj2 seg (hseg ▸ hob)
        (by rw [hseg, hg_len]; exact hlb)
    · obtain ⟨seg, hseg⟩ := walk_segment_wrap w i₀.isLt.le i₂.isLt.le
      exact contradiction_of_odd_walk_shortcut hadj2 hadj0 seg (hseg ▸ hoc)
        (by rw [hseg, hg_len]; exact hlc)
  let S : Finset V := Finset.univ.image u
  have hS_card : S.card = w.length := by
    rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin]
  have hS_in_le : ∀ v : V, (S.filter fun x ↦ D.Adj x v).card ≤ 2 := by
    intro v
    have hsub : S.filter (fun x ↦ D.Adj x v) ⊆
        (Finset.univ.filter fun i : Fin w.length ↦ G.Adj (u i) v).image u := by
      intro x hx
      obtain ⟨hxS, hxv⟩ := Finset.mem_filter.mp hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxS
      exact Finset.mem_image_of_mem u
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hloop.ne_of_adj hxv, .inl hxv⟩⟩)
    exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans (hidx_le_two v)
  have hS_out_le : ∀ x : V, (S.filter (D.Adj x)).card ≤ 2 := by
    intro x
    have hsub : S.filter (D.Adj x) ⊆
        (Finset.univ.filter fun i : Fin w.length ↦ G.Adj (u i) x).image u := by
      intro y hy
      obtain ⟨hyS, hxy⟩ := Finset.mem_filter.mp hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hyS
      exact Finset.mem_image_of_mem u
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(hloop.ne_of_adj hxy).symm, .inr hxy⟩⟩)
    exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans (hidx_le_two x)
  have hsum_dc : ∑ x ∈ S, ((D.outDegree x : ℝ) - 2) ≤
      2 * ((Fintype.card V : ℝ) - (S.card : ℝ)) := by
    have hpt : ∀ x ∈ S, D.outDegree x ≤ 2 + ((Finset.univ \ S).filter (D.Adj x)).card := by
      intro x _
      have hsub : Finset.univ.filter (D.Adj x) ⊆
          S.filter (D.Adj x) ∪ (Finset.univ \ S).filter (D.Adj x) := by
        intro y hy
        have hxy := (Finset.mem_filter.mp hy).2
        by_cases hyS : y ∈ S
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hyS, hxy⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyS⟩, hxy⟩)
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 := hS_out_le x
      rw [← D.outDegree_eq_card_filter x] at h1
      omega
    have hsum1 : ∑ x ∈ S, ((D.outDegree x : ℝ) - 2) ≤
        ∑ x ∈ S, (((Finset.univ \ S).filter (D.Adj x)).card : ℝ) :=
      Finset.sum_le_sum fun x hx ↦ by
        have hcast : (D.outDegree x : ℝ) ≤ 2 + (((Finset.univ \ S).filter (D.Adj x)).card : ℝ) :=
          by exact_mod_cast hpt x hx
        linarith
    have hswap : ∑ x ∈ S, ((Finset.univ \ S).filter (D.Adj x)).card =
        ∑ v ∈ Finset.univ \ S, (S.filter fun x ↦ D.Adj x v).card := by
      simp only [Finset.card_filter]; exact Finset.sum_comm
    have hsum2_nat : ∑ v ∈ Finset.univ \ S, (S.filter fun x ↦ D.Adj x v).card ≤
        2 * (Fintype.card V - S.card) :=
      (Finset.sum_le_sum fun v _ ↦ hS_in_le v).trans_eq (by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_sdiff_of_subset (Finset.subset_univ S),
          Finset.card_univ, mul_comm])
    have hS_le_V : S.card ≤ Fintype.card V := (Finset.card_le_univ S).trans_eq Finset.card_univ
    have hsum2_real : ∑ x ∈ S, (((Finset.univ \ S).filter (D.Adj x)).card : ℝ) ≤
        2 * ((Fintype.card V : ℝ) - (S.card : ℝ)) := by
      have hcast : (∑ x ∈ S, (((Finset.univ \ S).filter (D.Adj x)).card : ℝ)) ≤
          ((2 * (Fintype.card V - S.card) : ℕ) : ℝ) := by exact_mod_cast hswap ▸ hsum2_nat
      rwa [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hS_le_V] at hcast
    exact hsum1.trans hsum2_real
  have hsum_lb : (S.card : ℝ) * ((1 / 3 + ε) * (Fintype.card V : ℝ) - 2) ≤
      ∑ x ∈ S, ((D.outDegree x : ℝ) - 2) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have hmin : (D.minOutDegree : ℝ) ≤ (D.outDegree x : ℝ) := Nat.cast_le.mpr (D.minOutDegree_le x)
    linarith
  have hcomb : (S.card : ℝ) * ((1 / 3 + ε) * (Fintype.card V : ℝ)) ≤ 2 * (Fintype.card V : ℝ) := by
    linarith
  have hS7 : (7 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS_card ▸ hw7
  have hV7 : (7 : ℝ) ≤ (Fintype.card V : ℝ) := by
    have hle := SimpleGraph.oddGirth_le_card hnb
    exact_mod_cast h7.trans hle
  have hprod : 2 * (Fintype.card V : ℝ) < (S.card : ℝ) * ((1 / 3 + ε) * (Fintype.card V : ℝ)) := by
    have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by linarith
    have hfactor : 2 < (S.card : ℝ) * (1 / 3 + ε) := by nlinarith
    nlinarith
  linarith

end OddGirthSeven

/-! ### Repaired `thm:bipartite` and Chromatic Profile Theorem (`thm:C5`) -/

section MainTheorems

/-- Repaired `thm:bipartite` (`Colorable 2` form): for `ε > 0` and
`H ∈ {C'_5, C''_5, C'''_5}`, every sufficiently large `H`-free loopless digraph `D` with
`δ⁺(D) ≥ (1 / 3 + ε) |V|` has 2-colorable underlying simple graph. -/
theorem colorable_two_of_isFree_pentagon_of_minOutDegree {ε : ℝ} (hε : 0 < ε)
    {H : Digraph (ZMod 5)} (hH : H = c5OneBack ∨ H = c5TwoBack ∨ H = c5TwoSinkTwoSource) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] (D : Digraph V),
      N₀ ≤ Fintype.card V → D.IsLoopless → H.IsFree D →
      (1 / 3 + ε) * (Fintype.card V : ℝ) ≤ (D.minOutDegree : ℝ) →
      D.toSimpleGraphInclusive.Colorable 2 := by
  obtain ⟨N₁, hN₁⟩ := containsCopy_pentagons_of_oddGirth_three.{u} hε
  obtain ⟨N₂, hN₂⟩ := containsCopy_pentagons_of_oddGirth_five hε
  refine ⟨max N₁ N₂, fun D hN hloop hfree hdeg ↦ ?_⟩
  by_contra hnb
  have hnot_copy : ¬ (c5OneBack.ContainsCopy D ∧ c5TwoBack.ContainsCopy D ∧
      c5TwoSinkTwoSource.ContainsCopy D) := fun ⟨h1, h2, h3⟩ ↦ by
    rcases hH with rfl | rfl | rfl
    · exact hfree h1
    · exact hfree h2
    · exact hfree h3
  have h3le := SimpleGraph.three_le_oddGirth hnb
  have hodd := SimpleGraph.odd_oddGirth hnb
  have hcases : D.toSimpleGraphInclusive.oddGirth = 3 ∨
      D.toSimpleGraphInclusive.oddGirth = 5 ∨ 7 ≤ D.toSimpleGraphInclusive.oddGirth := by
    rw [Nat.odd_iff] at hodd
    omega
  rcases hcases with hg3 | hg5 | hg7
  · exact hnot_copy (hN₁ D ((le_max_left _ _).trans hN) hloop hg3 hdeg)
  · exact hnot_copy (hN₂ D ((le_max_right _ _).trans hN) hloop hg5 hdeg)
  · exact not_seven_le_oddGirth_of_minOutDegree D hloop hε hg7 hdeg

/-- Repaired `thm:bipartite` (`IsBipartite` form): for `ε > 0` and `H ∈ {C'_5, C''_5, C'''_5}`,
every sufficiently large `H`-free loopless digraph `D` with `δ⁺(D) ≥ (1 / 3 + ε) |V|` is
bipartite. -/
theorem isBipartite_of_isFree_pentagon_of_minOutDegree {ε : ℝ} (hε : 0 < ε)
    {H : Digraph (ZMod 5)} (hH : H = c5OneBack ∨ H = c5TwoBack ∨ H = c5TwoSinkTwoSource) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] (D : Digraph V),
      N₀ ≤ Fintype.card V → D.IsLoopless → H.IsFree D →
      (1 / 3 + ε) * (Fintype.card V : ℝ) ≤ (D.minOutDegree : ℝ) →
      D.toSimpleGraphInclusive.IsBipartite :=
  colorable_two_of_isFree_pentagon_of_minOutDegree hε hH

/-- Strict-inequality corollary of `isBipartite_of_isFree_pentagon_of_minOutDegree`. -/
theorem isBipartite_of_isFree_pentagon_of_minOutDegree_lt {ε : ℝ} (hε : 0 < ε)
    {H : Digraph (ZMod 5)} (hH : H = c5OneBack ∨ H = c5TwoBack ∨ H = c5TwoSinkTwoSource) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] (D : Digraph V),
      N₀ ≤ Fintype.card V → D.IsLoopless → H.IsFree D →
      (1 / 3 + ε) * (Fintype.card V : ℝ) < (D.minOutDegree : ℝ) →
      D.toSimpleGraphInclusive.IsBipartite := by
  obtain ⟨N₀, hN₀⟩ := isBipartite_of_isFree_pentagon_of_minOutDegree.{u} hε hH
  exact ⟨N₀, fun D hN hloop hfree hdeg ↦ hN₀ D hN hloop hfree hdeg.le⟩

/-- Upper-bound admissibility for `thm:C5`: every density `d > 1 / 3` is asymptotically
2-chromatically admissible for `C'_5`, `C''_5`, and `C'''_5`. -/
theorem isDirChromaticAdmissible_pentagons_of_gt_third {H : Digraph (ZMod 5)}
    (hH : H = c5OneBack ∨ H = c5TwoBack ∨ H = c5TwoSinkTwoSource) {d : ℝ} (hd : 1 / 3 < d) :
    IsDirChromaticAdmissible H 2 d := by
  rw [isDirChromaticAdmissible_iff]
  obtain ⟨N₀, hN₀⟩ := colorable_two_of_isFree_pentagon_of_minOutDegree.{0}
    (ε := d - 1 / 3) (by linarith) hH
  refine ⟨N₀, fun n D hn hloop hfree hdeg ↦ hN₀ D (by simpa using hn) hloop hfree ?_⟩
  simpa [sub_eq_add_neg, add_assoc] using hdeg

private lemma not_isDirChromaticAdmissible_of_counterexample {W U : Type*} [Fintype U]
    {H : Digraph W} {d : ℝ} {n : ℕ} (hcard : Fintype.card U = n) (D₀ : Digraph U)
    (hloop : D₀.IsLoopless) (hfree : H.IsFree D₀)
    (hdeg : d * (n : ℝ) ≤ (D₀.minOutDegree : ℝ))
    (hcol : ¬ D₀.toSimpleGraphInclusive.Colorable 2)
    (hN : ∀ D : Digraph (Fin n), D.IsLoopless → H.IsFree D →
      d * (n : ℝ) ≤ (D.minOutDegree : ℝ) → D.toSimpleGraphInclusive.Colorable 2) : False := by
  let e : U ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let D : Digraph (Fin n) := D₀.mapEquiv e
  let φ : D₀.Iso D := D₀.isoMapEquiv e
  have hD_loop : D.IsLoopless := φ.isLoopless_iff.mp hloop
  have hD_free : H.IsFree D := fun hc ↦ hfree (φ.containsCopy_iff_right.mpr hc)
  have hD_min : D₀.minOutDegree ≤ D.minOutDegree := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hempty : IsEmpty U := Fintype.card_eq_zero_iff.mp hcard
      exact absurd (SimpleGraph.Colorable.of_isEmpty 2) hcol
    · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
      rw [Digraph.le_minOutDegree_iff]
      intro v
      have hdeg_eq := φ.outDegree_eq (e.symm v)
      have hφ : φ (e.symm v) = v := e.apply_symm_apply v
      rw [hφ] at hdeg_eq
      rw [hdeg_eq]
      exact D₀.minOutDegree_le _
  have hD_col := hN D hD_loop hD_free (hdeg.trans (Nat.cast_le.mpr hD_min))
  have hG_iso : D₀.toSimpleGraphInclusive ≃g D.toSimpleGraphInclusive :=
    { toEquiv := e
      map_rel_iff' := by
        intro u v
        simp [D, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] }
  exact hcol ((SimpleGraph.colorable_congr hG_iso).mpr hD_col)

/-- Lower bound for `C'_5` (`thm:C5` via `prop:3.2`): no `d < 1 / 3` is asymptotically
2-chromatically admissible for `c5OneBack`, witnessed by `bGraph (3 * m + 2)`. -/
theorem not_isDirChromaticAdmissible_c5OneBack_of_lt_third {d : ℝ} (hd : d < 1 / 3) :
    ¬ IsDirChromaticAdmissible c5OneBack 2 d := by
  rw [isDirChromaticAdmissible_iff]
  rintro ⟨N₀, hN₀⟩
  have hgap : 0 < 1 - 3 * d := by linarith
  obtain ⟨M, hM⟩ := exists_nat_gt ((2 * d) / (1 - 3 * d))
  let m : ℕ := max M (max N₀ 1)
  let n : ℕ := 3 * m + 2
  have hm_ge_M : M ≤ m := le_max_left _ _
  have hm_ge_N₀ : N₀ ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hm_ge_1 : 1 ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have hdmul : 2 * d < (1 - 3 * d) * (m : ℝ) := by
    have hm_real : (2 * d) / (1 - 3 * d) < (m : ℝ) := hM.trans_le (Nat.cast_le.mpr hm_ge_M)
    have h1 := (div_lt_iff₀ hgap).mp hm_real
    linarith
  have hdeg : d * (n : ℝ) ≤ ((bGraph n).minOutDegree : ℝ) := by
    rw [bGraph_minOutDegree n (by omega)]
    have hmin_eq : (n - 2) / 3 = m := by dsimp [n]; omega
    rw [hmin_eq]
    have hn_cast : (n : ℝ) = 3 * (m : ℝ) + 2 := by dsimp [n]; push_cast; ring
    rw [hn_cast]
    linarith
  have hnotcol : ¬ (bGraph n).toSimpleGraphInclusive.Colorable 2 := by
    intro hcol
    have hle := hcol.chromaticNumber_le
    rw [bGraph_chromaticNumber n (by omega)] at hle
    norm_num at hle
  exact not_isDirChromaticAdmissible_of_counterexample (bGraph_card_vertex n (by omega))
    (bGraph n) (bGraph_isLoopless n) (bGraph_c5OneBack_isFree n) hdeg hnotcol
    (hN₀ n · (by omega))

private lemma not_isDirChromaticAdmissible_of_blowupC3_isFree {W : Type*} {H : Digraph W}
    (hfree : ∀ n : ℕ, H.IsFree (blowupC3 n)) {d : ℝ} (hd : d < 1 / 3) :
    ¬ IsDirChromaticAdmissible H 2 d := by
  rw [isDirChromaticAdmissible_iff]
  rintro ⟨N₀, hN₀⟩
  let m : ℕ := max N₀ 1
  let n : ℕ := 3 * m
  have hm_ge_N₀ : N₀ ≤ m := le_max_left _ _
  have hm_ge_1 : 1 ≤ m := le_max_right _ _
  have hdeg : d * (n : ℝ) ≤ ((blowupC3 n).minOutDegree : ℝ) := by
    rw [blowupC3_minOutDegree n]
    have hmin_eq : n / 3 = m := by dsimp [n]; omega
    rw [hmin_eq]
    have hn_cast : (n : ℝ) = 3 * (m : ℝ) := by dsimp [n]; push_cast; ring
    rw [hn_cast]
    nlinarith
  have hnotcol : ¬ (blowupC3 n).toSimpleGraphInclusive.Colorable 2 := by
    intro hcol
    have hle := hcol.chromaticNumber_le
    rw [blowupC3_chromaticNumber n (by omega)] at hle
    norm_num at hle
  exact not_isDirChromaticAdmissible_of_counterexample (blowupC3_card_vertex n)
    (blowupC3 n) (blowupC3_isLoopless n) (hfree n) hdeg hnotcol (hN₀ n · (by omega))

/-- Lower bound for `C''_5` (`thm:C5` via `prop:3.3`): no `d < 1 / 3` is asymptotically
2-chromatically admissible for `c5TwoBack`, witnessed by `blowupC3 (3 * m)`. -/
theorem not_isDirChromaticAdmissible_c5TwoBack_of_lt_third {d : ℝ} (hd : d < 1 / 3) :
    ¬ IsDirChromaticAdmissible c5TwoBack 2 d :=
  not_isDirChromaticAdmissible_of_blowupC3_isFree blowupC3_c5TwoBack_isFree hd

/-- Lower bound for `C'''_5` (`thm:C5` via `prop:3.3`): no `d < 1 / 3` is asymptotically
2-chromatically admissible for `c5TwoSinkTwoSource`, witnessed by `blowupC3 (3 * m)`. -/
theorem not_isDirChromaticAdmissible_c5TwoSinkTwoSource_of_lt_third {d : ℝ} (hd : d < 1 / 3) :
    ¬ IsDirChromaticAdmissible c5TwoSinkTwoSource 2 d :=
  not_isDirChromaticAdmissible_of_blowupC3_isFree blowupC3_c5TwoSinkTwoSource_isFree hd

private lemma chromaticProfile_eq_third_of_bounds {H : Digraph (ZMod 5)}
    (hH : H = c5OneBack ∨ H = c5TwoBack ∨ H = c5TwoSinkTwoSource)
    (hlower : ∀ d : ℝ, d < 1 / 3 → ¬ IsDirChromaticAdmissible H 2 d) :
    chromaticProfile H 2 = 1 / 3 := by
  rw [chromaticProfile_def]
  refine le_antisymm ?_ ?_
  · by_contra hlt
    push Not at hlt
    let d : ℝ := (1 / 3 + sInf {d : ℝ | 0 ≤ d ∧ IsDirChromaticAdmissible H 2 d}) / 2
    have hd_gt : 1 / 3 < d := by dsimp [d]; linarith
    have hd_lt : d < sInf {d : ℝ | 0 ≤ d ∧ IsDirChromaticAdmissible H 2 d} := by
      dsimp [d]; linarith
    have hd_mem : d ∈ {d : ℝ | 0 ≤ d ∧ IsDirChromaticAdmissible H 2 d} :=
      ⟨by linarith, isDirChromaticAdmissible_pentagons_of_gt_third hH hd_gt⟩
    have hle := csInf_le (bddBelow_chromaticProfileSet H 2) hd_mem
    linarith
  · refine le_csInf (nonempty_chromaticProfileSet H 2) fun d ⟨_, hd⟩ ↦ ?_
    by_contra hlt
    push Not at hlt
    exact hlower d hlt hd

/-- Theorem 1.4 (`thm:C5`), part 1: `δ⁺_χ(C'_5, 2) = 1 / 3`. -/
theorem chromaticProfile_c5OneBack : chromaticProfile c5OneBack 2 = 1 / 3 :=
  chromaticProfile_eq_third_of_bounds (.inl rfl)
    fun _ hd ↦ not_isDirChromaticAdmissible_c5OneBack_of_lt_third hd

/-- Theorem 1.4 (`thm:C5`), part 2: `δ⁺_χ(C''_5, 2) = 1 / 3`. -/
theorem chromaticProfile_c5TwoBack : chromaticProfile c5TwoBack 2 = 1 / 3 :=
  chromaticProfile_eq_third_of_bounds (.inr (.inl rfl))
    fun _ hd ↦ not_isDirChromaticAdmissible_c5TwoBack_of_lt_third hd

/-- Theorem 1.4 (`thm:C5`), part 3: `δ⁺_χ(C'''_5, 2) = 1 / 3`. -/
theorem chromaticProfile_c5TwoSinkTwoSource : chromaticProfile c5TwoSinkTwoSource 2 = 1 / 3 :=
  chromaticProfile_eq_third_of_bounds (.inr (.inr rfl))
    fun _ hd ↦ not_isDirChromaticAdmissible_c5TwoSinkTwoSource_of_lt_third hd

/-- Theorem 1.4 (`thm:C5`): `δ⁺_χ(C'_5, 2) = δ⁺_χ(C''_5, 2) = δ⁺_χ(C'''_5, 2) = 1 / 3`. -/
theorem chromaticProfile_pentagons :
    chromaticProfile c5OneBack 2 = 1 / 3 ∧
      chromaticProfile c5TwoBack 2 = 1 / 3 ∧
      chromaticProfile c5TwoSinkTwoSource 2 = 1 / 3 :=
  ⟨chromaticProfile_c5OneBack, chromaticProfile_c5TwoBack, chromaticProfile_c5TwoSinkTwoSource⟩

end MainTheorems

/-! ### Non-Vacuity Witness -/

section NonVacuity

private lemma completeBipartite_toDigraph_orientedCycle5_isFree {m : ℕ} (dirs : ZMod 5 → Bool) :
    (Digraph.orientedCycle 5 dirs).IsFree
      (completeBipartiteGraph (Fin m) (Fin m)).toDigraph := by
  rintro ⟨f⟩
  have hadj_flip : ∀ i : ZMod 5, (f (i + 1)).isLeft = !(f i).isLeft := by
    intro i
    have hxy : (completeBipartiteGraph (Fin m) (Fin m)).toDigraph.Adj (f i) (f (i + 1)) ∨
        (completeBipartiteGraph (Fin m) (Fin m)).toDigraph.Adj (f (i + 1)) (f i) := by
      cases hd : dirs i
      · exact .inr (f.map_adj ((Digraph.orientedCycle_adj 5 dirs (i + 1) i).mpr
          (.inr ⟨rfl, hd⟩)))
      · exact .inl (f.map_adj ((Digraph.orientedCycle_adj 5 dirs i (i + 1)).mpr
          (.inl ⟨rfl, hd⟩)))
    rcases hxy with h | h <;>
      · simp only [SimpleGraph.toDigraph_adj, completeBipartiteGraph_adj] at h
        cases hfi : f i <;> cases hfi1 : f (i + 1) <;> simp [hfi, hfi1] at h ⊢
  have h01 := hadj_flip 0
  have h12 := hadj_flip 1
  have h23 := hadj_flip 2
  have h34 := hadj_flip 3
  have h45 := hadj_flip 4
  have hwrap : ((4 : ZMod 5) + 1) = 0 := by decide
  rw [hwrap] at h45
  have hcontr : (f 0).isLeft = !(f 0).isLeft := by
    calc (f 0).isLeft = !(f (4 : ZMod 5)).isLeft := h45
      _ = !(!(f 3).isLeft) := by rw [show (4 : ZMod 5) = 3 + 1 by decide, h34]
      _ = !(!(!(f 2).isLeft)) := by rw [show (3 : ZMod 5) = 2 + 1 by decide, h23]
      _ = !(!(!(!(f 1).isLeft))) := by rw [show (2 : ZMod 5) = 1 + 1 by decide, h12]
      _ = !(!(!(!(!(f 0).isLeft)))) := by rw [show (1 : ZMod 5) = 0 + 1 by decide, h01]
      _ = !(f 0).isLeft := by cases (f 0).isLeft <;> rfl
  cases h : (f 0).isLeft <;> simp [h] at hcontr

private lemma completeBipartite_toDigraph_minOutDegree {m : ℕ} (hm : 1 ≤ m) :
    (completeBipartiteGraph (Fin m) (Fin m)).toDigraph.minOutDegree = m := by
  classical
  let D := (completeBipartiteGraph (Fin m) (Fin m)).toDigraph
  have : Nonempty (Fin m ⊕ Fin m) := ⟨.inl ⟨0, hm⟩⟩
  have hout : ∀ x : Fin m ⊕ Fin m, D.outDegree x = m := fun x ↦ by
    rw [D.outDegree_eq_card_filter]
    cases x with
    | inl _ =>
      rw [show (Finset.univ.filter fun y ↦ D.Adj (.inl _) y) =
          Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ from by ext y; cases y <;> simp [D],
        Finset.card_map, Finset.card_univ, Fintype.card_fin]
    | inr _ =>
      rw [show (Finset.univ.filter fun y ↦ D.Adj (.inr _) y) =
          Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ from by ext y; cases y <;> simp [D],
        Finset.card_map, Finset.card_univ, Fintype.card_fin]
  refine le_antisymm ((D.minOutDegree_le (.inl ⟨0, hm⟩)).trans_eq (hout _)) ?_
  rw [Digraph.le_minOutDegree_iff]
  exact fun x ↦ (hout x).ge

/-- Joint non-vacuity witness for repaired `thm:bipartite`
(`isBipartite_of_isFree_pentagon_of_minOutDegree`): for large `m`, the balanced complete bipartite
double orientation on `Fin m ⊕ Fin m` satisfies `N₀ ≤ 2 * m`, looplessness,
`{C'_5, C''_5, C'''_5}`-freeness, `δ⁺ = m ≥ (1 / 3 + 1 / 12) * (2 * m)`, and bipartiteness. -/
theorem thm_bipartite_nonvacuous :
    ∃ (m : ℕ) (D : Digraph (Fin m ⊕ Fin m)),
      1 ≤ m ∧ D.IsLoopless ∧
      c5OneBack.IsFree D ∧ c5TwoBack.IsFree D ∧ c5TwoSinkTwoSource.IsFree D ∧
      (1 / 3 + 1 / 12 : ℝ) * (Fintype.card (Fin m ⊕ Fin m) : ℝ) ≤ (D.minOutDegree : ℝ) ∧
      D.toSimpleGraphInclusive.IsBipartite := by
  obtain ⟨N₀, hmain⟩ := isBipartite_of_isFree_pentagon_of_minOutDegree
    (ε := 1 / 12) (by norm_num) (Or.inl rfl)
  let m : ℕ := max N₀ 1
  let D : Digraph (Fin m ⊕ Fin m) := (completeBipartiteGraph (Fin m) (Fin m)).toDigraph
  have hm1 : 1 ≤ m := le_max_right _ _
  have hN0 : N₀ ≤ Fintype.card (Fin m ⊕ Fin m) := by
    rw [Fintype.card_sum, Fintype.card_fin]
    have := le_max_left N₀ 1
    omega
  have hloop : D.IsLoopless := fun x hx ↦ by
    simp only [D, SimpleGraph.toDigraph_adj] at hx
    exact (completeBipartiteGraph (Fin m) (Fin m)).loopless.irrefl x hx
  have hfree1 : c5OneBack.IsFree D := by
    rw [c5OneBack_def]; exact completeBipartite_toDigraph_orientedCycle5_isFree _
  have hfree2 : c5TwoBack.IsFree D := by
    rw [c5TwoBack_def]; exact completeBipartite_toDigraph_orientedCycle5_isFree _
  have hfree3 : c5TwoSinkTwoSource.IsFree D := by
    rw [c5TwoSinkTwoSource_def]; exact completeBipartite_toDigraph_orientedCycle5_isFree _
  have hdeg : (1 / 3 + 1 / 12 : ℝ) * (Fintype.card (Fin m ⊕ Fin m) : ℝ) ≤
      (D.minOutDegree : ℝ) := by
    rw [completeBipartite_toDigraph_minOutDegree hm1, Fintype.card_sum, Fintype.card_fin]
    push_cast
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  exact ⟨m, D, hm1, hloop, hfree1, hfree2, hfree3, hdeg, hmain D hN0 hloop hfree1 hdeg⟩

end NonVacuity

end Papers.arxiv_2509_07760

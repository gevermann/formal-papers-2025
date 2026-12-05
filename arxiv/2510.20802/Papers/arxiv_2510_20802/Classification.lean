module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Kiefer, T. Devini de Mel, "A
   Classification of Long-Refinement Graphs for Colour Refinement", arXiv:2510.20802,
   https://arxiv.org/abs/2510.20802. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20802.MaxDegreeFourL34

/-!
# Section 6: The Classification of Long-Refinement Graphs of Maximum Degree at Most 4

This module assembles the final Section 6 classification theorems of Sandra Kiefer and T. Devini
de Mel, *A Classification of Long-Refinement Graphs for Colour Refinement* (`arXiv:2510.20802`,
`main.tex:1580-1662`), under standard Lean axioms, from the Section 5 reverse-engineering
classification (`classify_maxDeg_le_four`) and the forward verification of all families:

* **Theorem 6.1** (`thm:classification23`, `main.tex:1586-1607`): complete classification of
  even-order (`thm_classification23_even`), odd-order (`thm_classification23_odd`), and arbitrary
  (`thm_classification23`) finite long-refinement graphs with `degreeSet G = {2, 3}`.
* **Corollary 6.2** (`no-LRgraphs-n`, `main.tex:1611-1613`): `cor_no_lr_graphs_mod18` — there is no
  long-refinement graph with `degreeSet G = {2, 3}` and order `n ≠ 12` satisfying
  `n % 18 ∈ {6, 12}`.
* **Theorem 6.3** (`thm:deg-12-or-14`, `main.tex:1617-1619`): proved in `DegreeOne.lean`
  (`thm_deg_12_or_14`).
* **Theorem 6.4** (`thm:deg-24`, `main.tex:1620-1624`): `thm_deg_24` — complete classification of
  finite long-refinement graphs with `degreeSet G = {2, 4}` (the `19` sporadic templates
  `sporadicDeg24 : Fin 19 → LRTemplate`; see `README.md` `## Formalization Notes`).
* **Theorem 6.5** (`thm:deg-34`, `main.tex:1626-1630`): `thm_deg_34` — complete classification of
  finite long-refinement graphs with `degreeSet G = {3, 4}` (the `18` sporadic templates
  `sporadicDeg34 : Fin 18 → LRTemplate` and the `6` infinite families `IsInfiniteDeg34Template`;
  see `README.md` `## Formalization Notes`).
* **Theorem 6.6** (`thm:classification3`, `main.tex:1633-1635`): `thm_classification3` —
  `graphDeg13` is the unique long-refinement graph with `degreeSet G = {1, 3}`.
* **Lemma 6.7** (`lem:deg-13-singleton`, `main.tex:1643-1649`): `lem_deg_13_singleton`.
* **Lemma 6.8** (`lem:deg-13-pair`, `main.tex:1653-1659`): `lem_deg_13_pair`.
* **Concluding Corollary** (`main.tex:1661`): `cor_unique_minDeg1_maxDeg4` — `graphDeg13` is the
  unique finite long-refinement graph with `min deg(G) = 1` and `max deg(G) ≤ 4`.
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

section ClassificationHelpers

private lemma repeatWord_length (k : ℕ) (u : List LRSymbol) :
    (repeatWord k u).length = k * u.length := by
  induction k with
  | zero => simp [repeatWord_zero]
  | succ k ih => simp [repeatWord_succ, ih, Nat.succ_mul, Nat.add_comm]

private lemma repeatWord_any_hasSing (k : ℕ) (u : List LRSymbol)
    (hu : u.any LRSymbol.hasSing = false) :
    (repeatWord k u).any LRSymbol.hasSing = false := by
  induction k with
  | zero => simp [repeatWord_zero]
  | succ k ih => simp [repeatWord_succ, hu, ih]

/-- Explicit vertex counts for every even `{2, 3}` long-refinement string family. -/
theorem evenLR23_card_cases {w : List LRSymbol} (hw : IsEvenLR23String w) :
    let n := Fintype.card (LRVertex (stringTemplate w))
    n = 12 ∨ (∃ k, n = 6 * k + 14) ∨ (∃ k, n = 6 * k + 16) ∨ (∃ k, n = 18 * k + 18) := by
  dsimp only
  rw [LRTemplate.card_vertex]
  rcases hw with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · left; decide
  · right; left; refine ⟨k, ?_⟩
    have hnS : (stringTemplate (evenLR23_2 k)).nS = 0 := by
      simp [stringTemplate_nS, evenLR23_2_eq_word, LRSymbol.hasSing_eq_cases]
    have hnP : (stringTemplate (evenLR23_2 k)).nP = 3 * k + 7 := by
      simp [stringTemplate_nP, evenLR23_2_eq_word]; omega
    omega
  · right; right; left; refine ⟨k, ?_⟩
    have hnS : (stringTemplate (evenLR23_3 k)).nS = 0 := by
      simp [stringTemplate_nS, evenLR23_3_eq_word, LRSymbol.hasSing_eq_cases]
    have hnP : (stringTemplate (evenLR23_3 k)).nP = 3 * k + 8 := by
      simp [stringTemplate_nP, evenLR23_3_eq_word]; omega
    omega
  · right; right; left; refine ⟨k, ?_⟩
    have hnS : (stringTemplate (evenLR23_4 k)).nS = 0 := by
      simp [stringTemplate_nS, evenLR23_4_eq_word, LRSymbol.hasSing_eq_cases]
    have hnP : (stringTemplate (evenLR23_4 k)).nP = 3 * k + 8 := by
      simp [stringTemplate_nP, evenLR23_4_eq_word]; omega
    omega
  · right; right; right; refine ⟨k, ?_⟩
    have h1 : ([LRSymbol.d0, .d1, .d1] : List LRSymbol).any LRSymbol.hasSing = false := by decide
    have h2 : ([LRSymbol.d1, .d1, .d0] : List LRSymbol).any LRSymbol.hasSing = false := by decide
    have hnS : (stringTemplate (evenLR23_5 k)).nS = 0 := by
      simp [stringTemplate_nS, evenLR23_5_eq_word, LRSymbol.hasSing_eq_cases,
        repeatWord_any_hasSing k _ h1, repeatWord_any_hasSing k _ h2]
    have hnP : (stringTemplate (evenLR23_5 k)).nP = 9 * k + 9 := by
      simp [stringTemplate_nP, evenLR23_5_eq_word, repeatWord_length]; omega
    omega
  · right; right; right; refine ⟨k, ?_⟩
    have h1 : ([LRSymbol.d0, .d1, .d1] : List LRSymbol).any LRSymbol.hasSing = false := by decide
    have h2 : ([LRSymbol.d1, .d1, .d0] : List LRSymbol).any LRSymbol.hasSing = false := by decide
    have hnS : (stringTemplate (evenLR23_6 k)).nS = 0 := by
      simp [stringTemplate_nS, evenLR23_6_eq_word, LRSymbol.hasSing_eq_cases,
        repeatWord_any_hasSing k _ h1, repeatWord_any_hasSing k _ h2]
    have hnP : (stringTemplate (evenLR23_6 k)).nP = 9 * k + 9 := by
      simp [stringTemplate_nP, evenLR23_6_eq_word, repeatWord_length]; omega
    omega

/-- Every even `{2, 3}` long-refinement string produces an even-order graph. -/
theorem evenLR23_card_even {w : List LRSymbol} (hw : IsEvenLR23String w) :
    Even (Fintype.card (LRVertex (stringTemplate w))) := by
  rcases evenLR23_card_cases hw with h | ⟨k, h⟩ | ⟨k, h⟩ | ⟨k, h⟩ <;> rw [h]
  · exact ⟨6, by omega⟩
  · exact ⟨3 * k + 7, by omega⟩
  · exact ⟨3 * k + 8, by omega⟩
  · exact ⟨9 * k + 9, by omega⟩

/-- Every odd `{2, 3}` long-refinement string produces an odd-order graph. -/
theorem oddLR23_card_odd {w : List LRSymbol} (hw : IsOddLR23String w) :
    Odd (Fintype.card (LRVertex (stringTemplate w))) := by
  rw [LRTemplate.card_vertex]
  have hnS : (stringTemplate w).nS = 1 := by
    rcases hw with rfl | rfl | ⟨k, rfl⟩ | rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · decide
    · decide
    · simp [stringTemplate_nS, oddLR23_2_eq_word, LRSymbol.hasSing_eq_cases]
    · decide
    · simp [stringTemplate_nS, oddLR23_3_eq_word, LRSymbol.hasSing_eq_cases]
    · simp [stringTemplate_nS, oddLR23_4_eq_word, LRSymbol.hasSing_eq_cases]
    · simp [stringTemplate_nS, oddLR23_5_eq_word, LRSymbol.hasSing_eq_cases]
  exact ⟨(stringTemplate w).nP, by omega⟩

private lemma one_lt_card_of_degreeSet_pair {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] {a b : ℕ} (hab : a ≠ b) (hdeg : degreeSet G = {a, b}) :
    1 < Fintype.card V := by
  let := Classical.decEq V
  obtain ⟨u, hu⟩ := mem_degreeSet.1 (hdeg ▸ mem_insert_self a {b})
  obtain ⟨v, hv⟩ := mem_degreeSet.1 (hdeg ▸ mem_insert_of_mem (mem_singleton_self b))
  have huv : u ≠ v := fun e ↦ hab (hu.symm.trans (e ▸ hv))
  have h2 : 2 ≤ (univ : Finset V).card := by
    rw [← card_pair huv]; exact card_le_univ _
  rw [card_univ] at h2; omega

private lemma maxDeg_le_four_of_degreeSet_pair {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] {a b : ℕ} (ha : a ≤ 4) (hb : b ≤ 4) (hdeg : degreeSet G = {a, b}) :
    ∀ v : V, G.degree v ≤ 4 := fun v ↦ by
  have hm : G.degree v ∈ ({a, b} : Finset ℕ) := hdeg ▸ mem_degreeSet.2 ⟨v, rfl⟩
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with h | h <;> omega

private lemma graphDeg13_card_deg_one :
    (univ.filter (fun v : LRVertex graphDeg13 ↦ graphDeg13.toGraph.degree v = 1)).card = 1 := by
  have hle := card_degree_one_le_one graphDeg13_spec.1
  obtain ⟨v, hv⟩ := mem_degreeSet.1 (graphDeg13_spec.2 ▸ mem_insert_self 1 {3})
  have hge : 1 ≤ (univ.filter (fun u : LRVertex graphDeg13 ↦
      graphDeg13.toGraph.degree u = 1)).card :=
    card_pos.2 ⟨v, mem_filter.2 ⟨mem_univ v, hv⟩⟩
  omega

end ClassificationHelpers

section MainClassification

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]

/-- **Theorem 6.1 (Combined)** (`thm:classification23`, `main.tex:1586-1607`): A finite simple
graph `G` is a long-refinement graph with `deg(G) = {2, 3}` if and only if `G` is isomorphic to
`stringGraph w` for one of the `11` string families (`6` even-order, `5` odd-order) in
`IsLR23String`. -/
theorem thm_classification23 :
    (IsLongRefinement G ∧ degreeSet G = {2, 3}) ↔
      ∃ w, IsLR23String w ∧ Nonempty (G ≃g stringGraph w) := by
  classical
  refine ⟨fun ⟨hLR, hdeg⟩ ↦ ?_, fun ⟨w, hw, ⟨e⟩⟩ ↦ ?_⟩
  · have hcard := one_lt_card_of_degreeSet_pair (by decide : (2 : ℕ) ≠ 3) hdeg
    have hmax := maxDeg_le_four_of_degreeSet_pair (by decide) (by decide) hdeg
    rcases classify_maxDeg_le_four hLR hcard hmax with
      h23 | h13 | ⟨i, ⟨e⟩⟩ | ⟨i, ⟨e⟩⟩ | ⟨T, hT, ⟨e⟩⟩
    · exact h23
    · obtain ⟨e⟩ := h13
      have := hdeg.symm.trans ((degreeSet_eq_of_iso e).trans graphDeg13_spec.2)
      exact absurd this (by decide)
    · have := hdeg.symm.trans ((degreeSet_eq_of_iso e).trans (sporadicDeg24_spec i).2)
      exact absurd this (by decide)
    · have := hdeg.symm.trans ((degreeSet_eq_of_iso e).trans (sporadicDeg34_spec i).2)
      exact absurd this (by decide)
    · have := hdeg.symm.trans ((degreeSet_eq_of_iso e).trans (isInfiniteDeg34Template_spec hT).2)
      exact absurd this (by decide)
  · obtain ⟨_, hLR, hdeg⟩ := isLR23String_spec hw
    exact ⟨isLongRefinement_of_iso e.symm hLR, (degreeSet_eq_of_iso e).trans hdeg⟩

/-- **Theorem 6.1 (Even Orders)** (`thm:classification23`, `main.tex:1587-1596`): The even-order
long-refinement graphs `G` with `deg(G) = {2, 3}` are precisely those represented by strings in
`IsEvenLR23String`. -/
theorem thm_classification23_even (heven : Even (Fintype.card V)) :
    (IsLongRefinement G ∧ degreeSet G = {2, 3}) ↔
      ∃ w, IsEvenLR23String w ∧ Nonempty (G ≃g stringGraph w) := by
  refine ⟨fun h ↦ ?_, fun ⟨w, hw, hiso⟩ ↦ thm_classification23.2 ⟨w, Or.inl hw, hiso⟩⟩
  obtain ⟨w, hw, ⟨e⟩⟩ := thm_classification23.1 h
  rcases hw with hwe | hwo
  · exact ⟨w, hwe, ⟨e⟩⟩
  · exfalso
    have hodd := oddLR23_card_odd hwo
    rw [← Fintype.card_congr e.toEquiv] at hodd
    exact (Nat.not_even_iff_odd.2 hodd) heven

/-- **Theorem 6.1 (Odd Orders)** (`thm:classification23`, `main.tex:1598-1607`): The odd-order
long-refinement graphs `G` with `deg(G) = {2, 3}` are precisely those represented by strings in
`IsOddLR23String`. -/
theorem thm_classification23_odd (hodd : Odd (Fintype.card V)) :
    (IsLongRefinement G ∧ degreeSet G = {2, 3}) ↔
      ∃ w, IsOddLR23String w ∧ Nonempty (G ≃g stringGraph w) := by
  refine ⟨fun h ↦ ?_, fun ⟨w, hw, hiso⟩ ↦ thm_classification23.2 ⟨w, Or.inr hw, hiso⟩⟩
  obtain ⟨w, hw, ⟨e⟩⟩ := thm_classification23.1 h
  rcases hw with hwe | hwo
  · exfalso
    have heven := evenLR23_card_even hwe
    rw [← Fintype.card_congr e.toEquiv] at heven
    exact (Nat.not_even_iff_odd.2 hodd) heven
  · exact ⟨w, hwo, ⟨e⟩⟩

/-- **Corollary 6.2** (`no-LRgraphs-n`, `main.tex:1611-1613`): There is no long-refinement graph
`G` with `deg(G) = {2, 3}` and order `n ≠ 12` such that `n % 18 ∈ {6, 12}`. -/
theorem cor_no_lr_graphs_mod18 (hne12 : Fintype.card V ≠ 12)
    (hmod : Fintype.card V % 18 = 6 ∨ Fintype.card V % 18 = 12) :
    ¬ (IsLongRefinement G ∧ degreeSet G = {2, 3}) := by
  intro h
  obtain ⟨w, hw, ⟨e⟩⟩ := thm_classification23.1 h
  have hc := Fintype.card_congr e.toEquiv
  rcases hw with hwe | hwo
  · rcases evenLR23_card_cases hwe with h12 | ⟨k, h14⟩ | ⟨k, h16⟩ | ⟨k, h18⟩ <;> omega
  · obtain ⟨k, hk⟩ := oddLR23_card_odd hwo
    omega

/-- **Theorem 6.4** (`thm:deg-24`, `main.tex:1620-1624`, repaired to include all `19` sporadic
`{2, 4}` graphs; see `README.md` `## Formalization Notes` and `counterexample_thm_deg_24_and_34`):
A finite simple graph `G` is a long-refinement graph with `deg(G) = {2, 4}` if and only if `G` is
isomorphic to `(sporadicDeg24 i).toGraph` for some `i : Fin 19`. -/
theorem thm_deg_24 :
    (IsLongRefinement G ∧ degreeSet G = {2, 4}) ↔
      ∃ i : Fin 19, Nonempty (G ≃g (sporadicDeg24 i).toGraph) := by
  classical
  refine ⟨fun ⟨hLR, hdeg⟩ ↦ ?_, fun ⟨i, ⟨e⟩⟩ ↦ ?_⟩
  · have hcard := one_lt_card_of_degreeSet_pair (by decide : (2 : ℕ) ≠ 4) hdeg
    have hmax := maxDeg_le_four_of_degreeSet_pair (by decide) (by decide) hdeg
    rcases classify_maxDeg_le_four hLR hcard hmax with
      ⟨w, hw, ⟨e⟩⟩ | h13 | h24 | ⟨i, ⟨e⟩⟩ | ⟨T, hT, ⟨e⟩⟩
    · have := hdeg.symm.trans ((degreeSet_eq_of_iso e).trans (isLR23String_spec hw).2.2)
      exact absurd this (by decide)
    · obtain ⟨e⟩ := h13
      have := hdeg.symm.trans ((degreeSet_eq_of_iso e).trans graphDeg13_spec.2)
      exact absurd this (by decide)
    · exact h24
    · have := hdeg.symm.trans ((degreeSet_eq_of_iso e).trans (sporadicDeg34_spec i).2)
      exact absurd this (by decide)
    · have := hdeg.symm.trans ((degreeSet_eq_of_iso e).trans (isInfiniteDeg34Template_spec hT).2)
      exact absurd this (by decide)
  · obtain ⟨hLR, hdeg⟩ := sporadicDeg24_spec i
    exact ⟨isLongRefinement_of_iso e.symm hLR, (degreeSet_eq_of_iso e).trans hdeg⟩

/-- **Theorem 6.5** (`thm:deg-34`, `main.tex:1626-1630`, repaired to include all `18` sporadic
`{3, 4}` graphs and all `6` infinite families of Tables 1–3; see `README.md`
`## Formalization Notes` and `counterexample_thm_deg_24_and_34`): A finite simple graph `G` is a
long-refinement graph with `deg(G) = {3, 4}` if and only if `G` is isomorphic to either one of the
`18` sporadic templates `sporadicDeg34 i` or one of the `6` infinite table families
`IsInfiniteDeg34Template`. -/
theorem thm_deg_34 :
    (IsLongRefinement G ∧ degreeSet G = {3, 4}) ↔
      (∃ i : Fin 18, Nonempty (G ≃g (sporadicDeg34 i).toGraph)) ∨
      (∃ T, IsInfiniteDeg34Template T ∧ Nonempty (G ≃g T.toGraph)) := by
  classical
  refine ⟨fun ⟨hLR, hdeg⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hcard := one_lt_card_of_degreeSet_pair (by decide : (3 : ℕ) ≠ 4) hdeg
    have hmax := maxDeg_le_four_of_degreeSet_pair (by decide) (by decide) hdeg
    rcases classify_maxDeg_le_four hLR hcard hmax with
      ⟨w, hw, ⟨e⟩⟩ | h13 | ⟨i, ⟨e⟩⟩ | h34 | hinf
    · have := hdeg.symm.trans ((degreeSet_eq_of_iso e).trans (isLR23String_spec hw).2.2)
      exact absurd this (by decide)
    · obtain ⟨e⟩ := h13
      have := hdeg.symm.trans ((degreeSet_eq_of_iso e).trans graphDeg13_spec.2)
      exact absurd this (by decide)
    · have := hdeg.symm.trans ((degreeSet_eq_of_iso e).trans (sporadicDeg24_spec i).2)
      exact absurd this (by decide)
    · exact Or.inl h34
    · exact Or.inr hinf
  · rcases h with ⟨i, ⟨e⟩⟩ | ⟨T, hT, ⟨e⟩⟩
    · obtain ⟨hLR, hdeg⟩ := sporadicDeg34_spec i
      exact ⟨isLongRefinement_of_iso e.symm hLR, (degreeSet_eq_of_iso e).trans hdeg⟩
    · obtain ⟨hLR, hdeg⟩ := isInfiniteDeg34Template_spec hT
      exact ⟨isLongRefinement_of_iso e.symm hLR, (degreeSet_eq_of_iso e).trans hdeg⟩

/-- **Theorem 6.6** (`thm:classification3`, `main.tex:1633-1635`): `graphDeg13` is the unique
long-refinement graph with `deg(G) = {1, 3}`. -/
theorem thm_classification3 :
    (IsLongRefinement G ∧ degreeSet G = {1, 3}) ↔ Nonempty (G ≃g graphDeg13.toGraph) := by
  classical
  refine ⟨fun ⟨hLR, hdeg⟩ ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · have hcard := one_lt_card_of_degreeSet_pair (by decide : (1 : ℕ) ≠ 3) hdeg
    have hmax := maxDeg_le_four_of_degreeSet_pair (by decide) (by decide) hdeg
    rcases classify_maxDeg_le_four hLR hcard hmax with
      ⟨w, hw, ⟨e⟩⟩ | h13 | ⟨i, ⟨e⟩⟩ | ⟨i, ⟨e⟩⟩ | ⟨T, hT, ⟨e⟩⟩
    · have := hdeg.symm.trans ((degreeSet_eq_of_iso e).trans (isLR23String_spec hw).2.2)
      exact absurd this (by decide)
    · exact h13
    · have := hdeg.symm.trans ((degreeSet_eq_of_iso e).trans (sporadicDeg24_spec i).2)
      exact absurd this (by decide)
    · have := hdeg.symm.trans ((degreeSet_eq_of_iso e).trans (sporadicDeg34_spec i).2)
      exact absurd this (by decide)
    · have := hdeg.symm.trans ((degreeSet_eq_of_iso e).trans (isInfiniteDeg34Template_spec hT).2)
      exact absurd this (by decide)
  · exact ⟨isLongRefinement_of_iso e.symm graphDeg13_spec.1,
      (degreeSet_eq_of_iso e).trans graphDeg13_spec.2⟩

/-- **Lemma 6.7** (`lem:deg-13-singleton`, `main.tex:1643-1649`): `graphDeg13` is the unique
long-refinement graph with `deg(G) = {1, 3}` having exactly one vertex of degree `1`. -/
theorem lem_deg_13_singleton :
    (IsLongRefinement G ∧ degreeSet G = {1, 3} ∧
      (univ.filter (fun v : V ↦ G.degree v = 1)).card = 1) ↔
      Nonempty (G ≃g graphDeg13.toGraph) := by
  refine ⟨fun ⟨hLR, hdeg, _⟩ ↦ thm_classification3.1 ⟨hLR, hdeg⟩, fun ⟨e⟩ ↦ ?_⟩
  obtain ⟨hLR, hdeg⟩ := thm_classification3.2 ⟨e⟩
  refine ⟨hLR, hdeg, ?_⟩
  have hbij : (univ.filter (fun v : V ↦ G.degree v = 1)).card =
      (univ.filter (fun u : LRVertex graphDeg13 ↦ graphDeg13.toGraph.degree u = 1)).card :=
    card_bij (fun v _ ↦ e v)
      (fun v hv ↦ mem_filter.2 ⟨mem_univ _, by rw [e.degree_eq]; exact (mem_filter.1 hv).2⟩)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun u hu ↦ ⟨e.symm u, mem_filter.2 ⟨mem_univ _, by
          rw [← e.degree_eq, e.apply_symm_apply]; exact (mem_filter.1 hu).2⟩,
        e.apply_symm_apply u⟩)
  exact hbij.trans graphDeg13_card_deg_one

/-- **Lemma 6.8** (`lem:deg-13-pair`, `main.tex:1653-1659`): There is no long-refinement graph
with `deg(G) = {1, 3}` having exactly two vertices of degree `1`. -/
theorem lem_deg_13_pair :
    ¬ (IsLongRefinement G ∧ degreeSet G = {1, 3} ∧
      (univ.filter (fun v : V ↦ G.degree v = 1)).card = 2) := fun ⟨hLR, _, hcard1⟩ ↦ by
  have := card_degree_one_le_one hLR
  omega

/-- **Concluding Corollary of Section 6** (`main.tex:1661`): `graphDeg13` is the unique finite
long-refinement graph with `min deg(G) = 1` and `max deg(G) ≤ 4`. -/
theorem cor_unique_minDeg1_maxDeg4 :
    (IsLongRefinement G ∧ (∃ v : V, G.degree v = 1) ∧ (∀ v : V, 1 ≤ G.degree v ∧ G.degree v ≤ 4)) ↔
      Nonempty (G ≃g graphDeg13.toGraph) := by
  refine ⟨fun ⟨hLR, ⟨v₁, hv₁⟩, hbounds⟩ ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · have hcard : 1 < Fintype.card V := by
      by_contra hle
      have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.1 (by omega)
      have h0 : G.degree v₁ = 0 := by
        rw [← G.card_neighborFinset_eq_degree, card_eq_zero]
        ext x; simp [Subsingleton.elim x v₁]
      omega
    have hdeg_img : degreeSet G = univ.image (fun v : V ↦ G.degree v) := by
      ext d; simp [mem_degreeSet]
    have hcard2 : (degreeSet G).card = 2 := by
      rw [hdeg_img]; exact hLR.card_image_degree_eq_two hcard
    have h1mem : (1 : ℕ) ∈ degreeSet G := mem_degreeSet.2 ⟨v₁, hv₁⟩
    obtain ⟨d, hd⟩ := card_eq_one.1 (by
      rw [card_erase_of_mem h1mem, hcard2] : ((degreeSet G).erase 1).card = 1)
    have hd_mem : d ∈ (degreeSet G).erase 1 := hd ▸ mem_singleton_self d
    have hd_ne1 : d ≠ 1 := (mem_erase.1 hd_mem).1
    obtain ⟨v₂, hv₂⟩ := mem_degreeSet.1 (mem_erase.1 hd_mem).2
    have hdeg_eq : degreeSet G = {1, d} := by
      rw [← insert_erase h1mem, hd]
    have hd_le4 : d ≤ 4 := hv₂ ▸ (hbounds v₂).2
    have hd_ge1 : 1 ≤ d := hv₂ ▸ (hbounds v₂).1
    rcases (by omega : d = 2 ∨ d = 3 ∨ d = 4) with rfl | rfl | rfl
    · exact absurd hLR (thm_deg_12_or_14 (Or.inl hdeg_eq))
    · exact thm_classification3.1 ⟨hLR, hdeg_eq⟩
    · exact absurd hLR (thm_deg_12_or_14 (Or.inr hdeg_eq))
  · obtain ⟨hLR, hdeg⟩ := thm_classification3.2 ⟨e⟩
    obtain ⟨v₁, hv₁⟩ := mem_degreeSet.1 (hdeg ▸ mem_insert_self 1 {3})
    refine ⟨hLR, ⟨v₁, hv₁⟩, fun v ↦ ?_⟩
    have hm : G.degree v ∈ ({1, 3} : Finset ℕ) := hdeg ▸ mem_degreeSet.2 ⟨v, rfl⟩
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with h | h <;> omega

end MainClassification

end Papers.arxiv_2510_20802

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Becker, Giuseppa Castiglione,
   Giovanna D'Agostino, Alberto Policriti, Nicola Prezza, Antonio Restivo, Brian Riccardi,
   "Universally Wheeler Languages", arXiv:2504.19537, https://arxiv.org/abs/2504.19537. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19537.Definite
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Witness Table Characterization, Cap-2 Counterexample, and Cap-3 Repair (Section 4.1)

This module formalizes the graph characterization and witness table theory of Section 4.1 and
Appendix C (`main.tex:416-490, 855-891`) of `arXiv:2504.19537` directly under standard Lean axioms:

* **Corollary 2 (`cor:strategy`, `main.tex:417-421`)**:
  `L ∉ UW` iff `D_L²` contains a nonempty cycle from `(p, q)` with `p ≠ q` and `p ⋈ q`.
* **Corollary 3 (`cor:testingUW`, `main.tex:427-429`)**:
  `L ∈ UW` iff the directed graph `G = (V, E)` of Definition 5 is acyclic.
* **Equation (1) (`formula: equiv P`, `main.tex:450-457`)**:
  For trimmed `M` and `a ≠ b`, `(a, b) ∈ P[p, q]` iff `∃ p' q' γ, a ∈ λ(p') ∧ b ∈ λ(q') ∧
  δ(p', γ) = p ∧ δ(q', γ) = q`.
* **Lemma 7 (`lem:Pgeq2`, `main.tex:459-461, 855-875`)**:
  For `p ≠ q` in a trimmed DFA, `p ⋈ q ↔ 2 ≤ |P[p, q]|`.
* **Refutation of the cap-2 claim in Lemma 8 (`lemma:P-table-geq2`, `main.tex:468-488, 878-891`)
  and cap-2 Algorithm 1 (`main.tex:505-549`)**:
  A concrete 6-state minimal trimmed DFA over `{a, b, c}` recognizing `{a, c}(ab)* ∪ {bb}(ab)*a`
  where `λ'(p)` of size `≤ 2` (taking the two smallest incoming labels) yields
  `|P[p₀, q₀]| = 2` yet `|P_{λ'}[p₀, q₀]| = 1`, and the resulting cap-2 graph is acyclic even
  though the language is not universally Wheeler.
* **Sharp cap-3 repair of Lemma 8**:
  Replacing `|λ'(p)| ≤ 2` by `|λ'(p)| ≤ 3` (maximal subset of `λ(p)` of size at most `3`)
  restores `2 ≤ |P[p, q]| ↔ 2 ≤ |P_{λ'}[p, q]|` for every finite alphabet and every trimmed DFA.

## Main results

* `Papers.arxiv_2504_19537.not_isUniversallyWheeler_iff_prod_cycle` (Corollary 2)
* `Papers.arxiv_2504_19537.isUniversallyWheeler_iff_uwGraphAcyclic` (Corollary 3)
* `Papers.arxiv_2504_19537.PDFA.mem_pTable_letters_iff_incoming` (Equation (1))
* `Papers.arxiv_2504_19537.PDFA.intertwined_iff_two_le_ncard_pTable` (Lemma 7)
* `Papers.arxiv_2504_19537.lemma_P_table_geq2_cap2_counterexample` (Cap-2 counterexample)
* `Papers.arxiv_2504_19537.algo1_cap2_counterexample` (Cap-2 Algorithm 1 counterexample)
* `Papers.arxiv_2504_19537.PDFA.two_le_ncard_pTable_iff_two_le_ncard_pTableApprox_cap3`
  (Repaired Lemma 8)
-/

public section

namespace Papers.arxiv_2504_19537

open scoped Computability

universe u v

/-! ### Corollaries 2 and 3 (`cor:strategy`, `cor:testingUW`) -/

/-- **Corollary 2 (`cor:strategy`, `main.tex:417-421`)**: For a regular language `L` over a finite
alphabet, `L ∉ UW` if and only if `D_L²` contains a nonempty cycle from `(p, q)` with `p ≠ q`
and `p ⋈ q`. -/
theorem not_isUniversallyWheeler_iff_prod_cycle {α : Type u} [Finite α]
    {L : Language α} (hreg : L.IsRegular) :
    ¬ IsUniversallyWheeler L ↔
      ∃ p q : MinTrimmedState L, p ≠ q ∧ (minTrimmedDFA L).Intertwined p q ∧
        ∃ γ : List α, γ ≠ [] ∧ (minTrimmedDFA L).prod.evalFrom (p, q) γ = some (p, q) := by
  rw [isUniversallyWheeler_iff]
  constructor
  · intro hnotUW
    have hex : ∃ le : LinearOrder α, ¬ IsWheelerLanguage le L := by
      by_contra hall
      push Not at hall
      exact hnotUW ⟨hreg, hall⟩
    rcases hex with ⟨le, hnotW⟩
    obtain ⟨p, q, hpq, hint, γ, hγ, hcyc⟩ :=
      (not_isWheelerLanguage_iff_prod_cycle le hreg).mp hnotW
    exact ⟨p, q, hpq, (PDFA.intertwined_iff _ _ _).mpr ⟨le, hint⟩, γ, hγ, hcyc⟩
  · rintro ⟨p, q, hpq, hint, γ, hγ, hcyc⟩ hUW
    rcases (PDFA.intertwined_iff _ _ _).mp hint with ⟨le, hintAt⟩
    exact (not_isWheelerLanguage_iff_prod_cycle le hreg).mpr
      ⟨p, q, hpq, hintAt, γ, hγ, hcyc⟩ (hUW.2 le)

/-- Corollary 2 transferred to any finite minimum trimmed DFA `M`. -/
theorem not_isUniversallyWheeler_iff_prod_cycle_of_minimal {α : Type u} [Finite α]
    {Q : Type v} [Finite Q] (M : PDFA α Q) (hM : M.IsMinimalTrimmed) :
    ¬ IsUniversallyWheeler M.accepts ↔
      ∃ p q : Q, p ≠ q ∧ M.Intertwined p q ∧
        ∃ γ : List α, γ ≠ [] ∧ M.prod.evalFrom (p, q) γ = some (p, q) := by
  rw [isUniversallyWheeler_iff]
  constructor
  · intro hnotUW
    have hex : ∃ le : LinearOrder α, ¬ IsWheelerLanguage le M.accepts := by
      by_contra hall
      push Not at hall
      exact hnotUW ⟨M.isRegular_accepts, hall⟩
    rcases hex with ⟨le, hnotW⟩
    obtain ⟨p, q, hpq, hint, γ, hγ, hcyc⟩ :=
      (not_isWheelerLanguage_iff_prod_cycle_of_minimal M hM le).mp hnotW
    exact ⟨p, q, hpq, (M.intertwined_iff p q).mpr ⟨le, hint⟩, γ, hγ, hcyc⟩
  · rintro ⟨p, q, hpq, hint, γ, hγ, hcyc⟩ hUW
    rcases (M.intertwined_iff p q).mp hint with ⟨le, hintAt⟩
    exact (not_isWheelerLanguage_iff_prod_cycle_of_minimal M hM le).mpr
      ⟨p, q, hpq, hintAt, γ, hγ, hcyc⟩ (hUW.2 le)

private theorem transGen_uwGraphEdge_iff {α : Type u} {Q : Type v} (M : PDFA α Q)
    (u v : Q × Q) :
    Relation.TransGen M.uwGraphEdge u v ↔
      u ∈ M.uwGraphVerts ∧ v ∈ M.uwGraphVerts ∧
        ∃ γ : List α, γ ≠ [] ∧ M.prod.evalFrom u γ = some v := by
  constructor
  · intro h
    induction h with
    | single huv =>
      rcases (M.uwGraphEdge_iff _ _).mp huv with ⟨hu, hv, a, h1, h2⟩
      refine ⟨hu, hv, [a], List.cons_ne_nil _ _, ?_⟩
      rw [M.evalFrom_prod_eq_some]
      exact ⟨by simpa using h1, by simpa using h2⟩
    | tail _ hbc ih =>
      rcases ih with ⟨hu, _, γ, hγ, hγEv⟩
      rcases (M.uwGraphEdge_iff _ _).mp hbc with ⟨_, hc, a, h1, h2⟩
      refine ⟨hu, hc, γ ++ [a], by simp, ?_⟩
      rw [M.evalFrom_prod_eq_some] at hγEv ⊢
      exact ⟨M.evalFrom_concat_eq_some.mpr ⟨_, hγEv.1, h1⟩,
        M.evalFrom_concat_eq_some.mpr ⟨_, hγEv.2, h2⟩⟩
  · rintro ⟨hu, hv, γ, hγ, hEv⟩
    induction γ generalizing u with
    | nil => exact absurd rfl hγ
    | cons a ws ih =>
      rw [M.evalFrom_prod_eq_some] at hEv
      rw [PDFA.evalFrom_cons] at hEv
      rcases Option.bind_eq_some_iff.mp hEv.1 with ⟨p₁, hp₁, hws₁⟩
      rcases Option.bind_eq_some_iff.mp hEv.2 with ⟨q₁, hq₁, hws₂⟩
      cases ws with
      | nil =>
        have hpEq : p₁ = v.1 := Option.some.inj (by simpa using hws₁)
        have hqEq : q₁ = v.2 := Option.some.inj (by simpa using hws₂)
        exact Relation.TransGen.single ((M.uwGraphEdge_iff u v).mpr
          ⟨hu, hv, a, hpEq ▸ hp₁, hqEq ▸ hq₁⟩)
      | cons b ws' =>
        have hne₁ : p₁ ≠ q₁ := by
          intro hEq
          rw [hEq] at hws₁
          exact ((M.mem_uwGraphVerts_iff v).mp hv).1 (Option.some.inj (hws₁.symm.trans hws₂))
        have hint₁ : M.Intertwined p₁ q₁ := by
          rcases (M.intertwined_iff u.1 u.2).mp ((M.mem_uwGraphVerts_iff u).mp hu).2 with
            ⟨le, hintAt⟩
          exact (M.intertwined_iff p₁ q₁).mpr
            ⟨le, hintAt.step (M.evalFrom_singleton u.1 a ▸ hp₁)
              (M.evalFrom_singleton u.2 a ▸ hq₁)⟩
        have h1V : (p₁, q₁) ∈ M.uwGraphVerts := (M.mem_uwGraphVerts_iff _).mpr ⟨hne₁, hint₁⟩
        have hedge : M.uwGraphEdge u (p₁, q₁) := (M.uwGraphEdge_iff _ _).mpr ⟨hu, h1V, a, hp₁, hq₁⟩
        have hrest : Relation.TransGen M.uwGraphEdge (p₁, q₁) v :=
          ih (p₁, q₁) h1V (List.cons_ne_nil _ _) (M.evalFrom_prod_eq_some.mpr ⟨hws₁, hws₂⟩)
        exact Relation.TransGen.head hedge hrest

/-- **Corollary 3 (`cor:testingUW`, `main.tex:427-429`)**: For a regular language `L` over a finite
alphabet, `L ∈ UW` if and only if the graph `G = (V, E)` of Definition 5 on `D_L` is acyclic. -/
theorem isUniversallyWheeler_iff_uwGraphAcyclic {α : Type u} [Finite α]
    {L : Language α} (hreg : L.IsRegular) :
    IsUniversallyWheeler L ↔ (minTrimmedDFA L).uwGraphAcyclic := by
  rw [← not_iff_not, not_isUniversallyWheeler_iff_prod_cycle hreg, PDFA.uwGraphAcyclic_iff]
  push Not
  constructor
  · rintro ⟨p, q, hpq, hint, γ, hγ, hcyc⟩
    have hV : (p, q) ∈ (minTrimmedDFA L).uwGraphVerts :=
      ((minTrimmedDFA L).mem_uwGraphVerts_iff _).mpr ⟨hpq, hint⟩
    exact ⟨(p, q), (transGen_uwGraphEdge_iff _ _ _).mpr ⟨hV, hV, γ, hγ, hcyc⟩⟩
  · rintro ⟨⟨p, q⟩, hcyc⟩
    rcases (transGen_uwGraphEdge_iff _ _ _).mp hcyc with ⟨hV, _, γ, hγ, hEv⟩
    rcases ((minTrimmedDFA L).mem_uwGraphVerts_iff _).mp hV with ⟨hpq, hint⟩
    exact ⟨p, q, hpq, hint, γ, hγ, hEv⟩

/-- Corollary 3 transferred to any finite minimum trimmed DFA `M`. -/
theorem isUniversallyWheeler_iff_uwGraphAcyclic_of_minimal {α : Type u} [Finite α]
    {Q : Type v} [Finite Q] (M : PDFA α Q) (hM : M.IsMinimalTrimmed) :
    IsUniversallyWheeler M.accepts ↔ M.uwGraphAcyclic := by
  rw [← not_iff_not, not_isUniversallyWheeler_iff_prod_cycle_of_minimal M hM,
    PDFA.uwGraphAcyclic_iff]
  push Not
  constructor
  · rintro ⟨p, q, hpq, hint, γ, hγ, hcyc⟩
    have hV : (p, q) ∈ M.uwGraphVerts := (M.mem_uwGraphVerts_iff _).mpr ⟨hpq, hint⟩
    exact ⟨(p, q), (transGen_uwGraphEdge_iff _ _ _).mpr ⟨hV, hV, γ, hγ, hcyc⟩⟩
  · rintro ⟨⟨p, q⟩, hcyc⟩
    rcases (transGen_uwGraphEdge_iff _ _ _).mp hcyc with ⟨hV, _, γ, hγ, hEv⟩
    rcases (M.mem_uwGraphVerts_iff _).mp hV with ⟨hpq, hint⟩
    exact ⟨p, q, hpq, hint, γ, hγ, hEv⟩

/-! ### Equation (1) (`formula: equiv P`) and Lemma 7 (`lem:Pgeq2`) -/

namespace PDFA

private theorem two_le_ncard_iff_exists {β : Type*} {s : Set β} (hs : s.Finite) :
    2 ≤ s.ncard ↔ ∃ x ∈ s, ∃ y ∈ s, x ≠ y := by
  classical
  rw [Set.ncard_eq_toFinset_card s hs]
  have hiff : 2 ≤ hs.toFinset.card ↔ 1 < hs.toFinset.card := by omega
  rw [hiff, Finset.one_lt_card_iff]
  constructor
  · rintro ⟨x, y, hx, hy, hne⟩
    exact ⟨x, hs.mem_toFinset.mp hx, y, hs.mem_toFinset.mp hy, hne⟩
  · rintro ⟨x, hx, y, hy, hne⟩
    exact ⟨x, y, hs.mem_toFinset.mpr hx, hs.mem_toFinset.mpr hy, hne⟩

private theorem ncard_diff_singleton_ge {β : Type*} {s : Set β} (hs : s.Finite) (v : β) :
    s.ncard - 1 ≤ (s \ {v}).ncard := by
  classical
  have hd : (s \ {v}).Finite := hs.sdiff
  rw [Set.ncard_eq_toFinset_card s hs, Set.ncard_eq_toFinset_card (s \ {v}) hd]
  have hsub : hs.toFinset.erase v ⊆ hd.toFinset := by
    intro x hx
    rw [Finset.mem_erase, hs.mem_toFinset] at hx
    exact hd.mem_toFinset.mpr ⟨hx.2, hx.1⟩
  have hcard : hs.toFinset.card - 1 ≤ (hs.toFinset.erase v).card := by
    by_cases hv : v ∈ hs.toFinset
    · rw [Finset.card_erase_of_mem hv]
    · rw [Finset.erase_eq_of_notMem hv]; omega
  exact le_trans hcard (Finset.card_le_card hsub)

private theorem finite_witnessPair {α : Type u} [Finite α] : Finite (WitnessPair α) := by
  let f : WitnessPair α → Option (Option (α × α)) := fun w =>
    match w with
    | .letters x y => some (some (x, y))
    | .leftSuffix => some none
    | .rightSuffix => none
  refine Finite.of_injective f ?_
  intro w₁ w₂ h
  cases w₁ with
  | letters x₁ y₁ =>
    cases w₂ with
    | letters x₂ y₂ =>
      simp only [f, Option.some.injEq, Prod.mk.injEq] at h
      rw [h.1, h.2]
    | leftSuffix => cases h
    | rightSuffix => cases h
  | leftSuffix =>
    cases w₂ with
    | letters _ _ => cases h
    | leftSuffix => rfl
    | rightSuffix => cases h
  | rightSuffix =>
    cases w₂ with
    | letters _ _ => cases h
    | leftSuffix => cases h
    | rightSuffix => rfl

/-- **Equation (1) (`formula: equiv P`, `main.tex:450-457`)**: For a trimmed DFA `M` and `a ≠ b`,
`(a, b) ∈ P[p, q]` iff there exist states `p', q'` and a word `γ` with `a ∈ λ(p')`, `b ∈ λ(q')`,
`δ(p', γ) = p`, and `δ(q', γ) = q`. -/
theorem mem_pTable_letters_iff_incoming {α : Type u} {Q : Type v} {M : PDFA α Q}
    (hT : M.IsTrimmed) (p q : Q) (a b : α) :
    WitnessPair.letters a b ∈ M.pTable p q ↔
      a ≠ b ∧ ∃ p' q' : Q, ∃ γ : List α,
        a ∈ M.incomingLabels p' ∧ b ∈ M.incomingLabels q' ∧
        M.evalFrom p' γ = some p ∧ M.evalFrom q' γ = some q := by
  rw [M.mem_pTable_letters_iff]
  constructor
  · rintro ⟨hab, u, v, γ, hu, hv⟩
    refine ⟨hab, ?_⟩
    have hu' : M.eval ((u ++ [a]) ++ γ) = some p := by
      simpa [List.append_assoc] using (M.mem_reaching).mp hu
    have hv' : M.eval ((v ++ [b]) ++ γ) = some q := by
      simpa [List.append_assoc] using (M.mem_reaching).mp hv
    rcases M.eval_append_eq_some.mp hu' with ⟨p', hp'u, hp'γ⟩
    rcases M.eval_append_eq_some.mp hv' with ⟨q', hq'v, hq'γ⟩
    rcases M.eval_concat_eq_some.mp hp'u with ⟨p₀, _, hp₀a⟩
    rcases M.eval_concat_eq_some.mp hq'v with ⟨q₀, _, hq₀b⟩
    exact ⟨p', q', γ, (M.mem_incomingLabels).mpr ⟨p₀, hp₀a⟩,
      (M.mem_incomingLabels).mpr ⟨q₀, hq₀b⟩, hp'γ, hq'γ⟩
  · rintro ⟨hab, p', q', γ, ha, hb, hp'γ, hq'γ⟩
    rcases (M.mem_incomingLabels).mp ha with ⟨p₀, hp₀a⟩
    rcases (M.mem_incomingLabels).mp hb with ⟨q₀, hq₀b⟩
    obtain ⟨u, hu⟩ := hT.reachable p₀
    obtain ⟨v, hv⟩ := hT.reachable q₀
    refine ⟨hab, u, v, γ, ?_, ?_⟩
    · rw [M.mem_reaching]
      have h1 : M.eval ((u ++ [a]) ++ γ) = some p :=
        M.eval_append_eq_some.mpr
          ⟨p', M.eval_concat_eq_some.mpr ⟨p₀, (M.mem_reaching).mp hu, hp₀a⟩, hp'γ⟩
      simpa [List.append_assoc] using h1
    · rw [M.mem_reaching]
      have h2 : M.eval ((v ++ [b]) ++ γ) = some q :=
        M.eval_append_eq_some.mpr
          ⟨q', M.eval_concat_eq_some.mpr ⟨q₀, (M.mem_reaching).mp hv, hq₀b⟩, hq'γ⟩
      simpa [List.append_assoc] using h2

/-- Characterization of `StateSuffix` via backward reachability from the start state
(`main.tex:497-500`). -/
theorem stateSuffix_iff_start_evalFrom {α : Type u} {Q : Type v} {M : PDFA α Q}
    (hT : M.IsTrimmed) {p q : Q} (hpq : p ≠ q) :
    M.StateSuffix p q ↔
      ∃ s q₀ : Q, M.start = some s ∧ s ≠ q₀ ∧ ∃ γ : List α,
        M.evalFrom s γ = some p ∧ M.evalFrom q₀ γ = some q := by
  rw [M.stateSuffix_iff]
  constructor
  · rintro ⟨x, hx, y, hy, ⟨u, rfl⟩⟩
    have hx' : M.eval x = some p := (M.mem_reaching).mp hx
    have hy' : M.eval (u ++ x) = some q := (M.mem_reaching).mp hy
    rcases M.eval_eq_some_iff.mp hx' with ⟨s, hs, hsx⟩
    rcases M.eval_append_eq_some.mp hy' with ⟨q₀, hq₀, hq₀x⟩
    have hsq : s ≠ q₀ := by
      intro hEq
      rw [← hEq] at hq₀x
      exact hpq (Option.some.inj (hsx.symm.trans hq₀x))
    exact ⟨s, q₀, hs, hsq, x, hsx, hq₀x⟩
  · rintro ⟨s, q₀, hs, _, γ, hsγ, hq₀γ⟩
    obtain ⟨u, hu⟩ := hT.reachable q₀
    refine ⟨γ, (M.mem_reaching).mpr (M.eval_eq_some_iff.mpr ⟨s, hs, hsγ⟩),
      u ++ γ, (M.mem_reaching).mpr (M.eval_append_eq_some.mpr ⟨q₀, (M.mem_reaching).mp hu, hq₀γ⟩),
      List.suffix_append u γ⟩

/-- Any two non-contradictory strict inequalities `x₁ < y₁` and `x₂ < y₂` on a type `α` extend
to a linear order on `α`. -/
private theorem exists_linearOrder_two_lt {α : Type u} {x₁ y₁ x₂ y₂ : α}
    (h1 : x₁ ≠ y₁) (h2 : x₂ ≠ y₂) (hno : ¬ (x₁ = y₂ ∧ y₁ = x₂)) :
    ∃ le : LinearOrder α, le.lt x₁ y₁ ∧ le.lt x₂ y₂ := by
  classical
  obtain ⟨le₀⟩ := exists_linearOrder α
  let _ : LinearOrder α := le₀
  suffices ∃ r : α → Fin 4, r x₁ < r y₁ ∧ r x₂ < r y₂ by
    rcases this with ⟨r, hr1, hr2⟩
    let emb : α → Fin 4 ×ₗ α := fun z => toLex (r z, z)
    have hinj : Function.Injective emb := fun a b h => by
      have h2' := congrArg (fun t => (ofLex t).2) h
      exact h2'
    refine ⟨LinearOrder.lift' emb hinj, ?_, ?_⟩
    · exact Prod.Lex.left _ _ hr1
    · exact Prod.Lex.left _ _ hr2
  by_cases hx : x₁ = x₂
  · subst hx
    refine ⟨fun z => if z = x₁ then 0 else 1, ?_, ?_⟩ <;> simp [h1.symm, h2.symm]
  · by_cases hy : y₁ = y₂
    · subst hy
      refine ⟨fun z => if z = y₁ then 2 else 1, ?_, ?_⟩ <;> simp [h1, h2]
    · by_cases h12 : y₁ = x₂
      · subst h12
        have hne : x₁ ≠ y₂ := fun heq => hno ⟨heq, rfl⟩
        refine ⟨fun z => if z = x₁ then 0 else if z = y₁ then 1 else if z = y₂ then 2 else 3,
          ?_, ?_⟩
        · simp [h1.symm]
        · simp [h1.symm, h2.symm, hne.symm]
      · by_cases h21 : x₁ = y₂
        · subst h21
          have hne : x₂ ≠ y₁ := fun heq => hno ⟨rfl, heq.symm⟩
          refine ⟨fun z => if z = x₂ then 0 else if z = x₁ then 1 else if z = y₁ then 2 else 3,
            ?_, ?_⟩
          · simp [hx, h1.symm, hne.symm]
          · simp [h2.symm]
        · refine ⟨fun z => if z = x₁ ∨ z = x₂ then 0 else 1, ?_, ?_⟩
          · simp [h1.symm, h12]
          · simp [h2.symm, Ne.symm h21]

/-- **Lemma 7 (`lem:Pgeq2`, `main.tex:459-461, 855-875`)**: For distinct states `p ≠ q` of a
partial DFA `M` over a finite alphabet, `p ⋈ q` if and only if `|P[p, q]| ≥ 2`. -/
theorem intertwined_iff_two_le_ncard_pTable {α : Type u} [Finite α] {Q : Type v}
    (M : PDFA α Q) {p q : Q} (hpq : p ≠ q) :
    M.Intertwined p q ↔ 2 ≤ (M.pTable p q).ncard := by
  have : Finite (WitnessPair α) := finite_witnessPair
  have hfinP : (M.pTable p q).Finite := Set.toFinite _
  have htwo_iff : 2 ≤ (M.pTable p q).ncard ↔
      ∃ w₁ ∈ M.pTable p q, ∃ w₂ ∈ M.pTable p q, w₁ ≠ w₂ :=
    two_le_ncard_iff_exists hfinP
  rw [htwo_iff, M.intertwined_iff]
  constructor
  · rintro ⟨le, hint⟩
    rw [M.intertwinedAt_iff] at hint
    rcases hint with ⟨x, hx, x', hx', y, hy, y', hy', hxy, hy'x'⟩
    have h1 : WitnessPair.leftSuffix ∈ M.pTable p q ∨
        ∃ a b : α, le.lt a b ∧ WitnessPair.letters a b ∈ M.pTable p q := by
      rcases (colexLt_iff_suffix_or_diff le x y).mp hxy with
          ⟨hs, _⟩ | ⟨u, v, z, a, b, rfl, rfl, hab⟩
      · exact Or.inl ((M.mem_pTable_leftSuffix_iff p q).mpr
          ((M.stateSuffix_iff p q).mpr ⟨x, hx, y, hy, hs⟩))
      · exact Or.inr ⟨a, b, hab, (M.mem_pTable_letters_iff p q a b).mpr
          ⟨ne_of_lt hab, u, v, z, hx, hy⟩⟩
    have h2 : WitnessPair.rightSuffix ∈ M.pTable p q ∨
        ∃ a' b' : α, le.lt b' a' ∧ WitnessPair.letters a' b' ∈ M.pTable p q := by
      rcases (colexLt_iff_suffix_or_diff le y' x').mp hy'x' with
          ⟨hs, _⟩ | ⟨v', u', z', b', a', rfl, rfl, hba⟩
      · exact Or.inl ((M.mem_pTable_rightSuffix_iff p q).mpr
          ((M.stateSuffix_iff q p).mpr ⟨y', hy', x', hx', hs⟩))
      · exact Or.inr ⟨a', b', hba, (M.mem_pTable_letters_iff p q a' b').mpr
          ⟨ne_of_gt hba, u', v', z', hx', hy'⟩⟩
    rcases h1 with hL | ⟨a, b, hab, hmem1⟩
    · rcases h2 with hR | ⟨a', b', _, hmem2⟩
      · exact ⟨.leftSuffix, hL, .rightSuffix, hR, fun h => by cases h⟩
      · exact ⟨.leftSuffix, hL, .letters a' b', hmem2, fun h => by cases h⟩
    · rcases h2 with hR | ⟨a', b', hba', hmem2⟩
      · exact ⟨.letters a b, hmem1, .rightSuffix, hR, fun h => by cases h⟩
      · refine ⟨.letters a b, hmem1, .letters a' b', hmem2, fun hEq => ?_⟩
        cases hEq
        exact @lt_asymm α le.toPreorder _ _ hab hba'
  · rintro ⟨w₁, hw₁, w₂, hw₂, hne⟩
    have hex_left : ∀ a b : α, WitnessPair.letters a b ∈ M.pTable p q →
        ∀ le : LinearOrder α, le.lt a b →
          ∃ x ∈ M.reaching p, ∃ y ∈ M.reaching q, colexLt le x y := by
      intro a b hmem le hab
      rcases (M.mem_pTable_letters_iff p q a b).mp hmem with ⟨_, u, v, z, hu, hv⟩
      exact ⟨u ++ a :: z, hu, v ++ b :: z, hv,
        (colexLt_iff_suffix_or_diff le _ _).mpr (Or.inr ⟨u, v, z, a, b, rfl, rfl, hab⟩)⟩
    have hex_right : ∀ a b : α, WitnessPair.letters a b ∈ M.pTable p q →
        ∀ le : LinearOrder α, le.lt b a →
          ∃ y ∈ M.reaching q, ∃ x ∈ M.reaching p, colexLt le y x := by
      intro a b hmem le hba
      rcases (M.mem_pTable_letters_iff p q a b).mp hmem with ⟨_, u, v, z, hu, hv⟩
      exact ⟨v ++ b :: z, hv, u ++ a :: z, hu,
        (colexLt_iff_suffix_or_diff le _ _).mpr (Or.inr ⟨v, u, z, b, a, rfl, rfl, hba⟩)⟩
    have hsuf_left : WitnessPair.leftSuffix ∈ M.pTable p q →
        ∀ le : LinearOrder α, ∃ x ∈ M.reaching p, ∃ y ∈ M.reaching q, colexLt le x y := by
      intro hmem le
      rcases (M.stateSuffix_iff p q).mp ((M.mem_pTable_leftSuffix_iff p q).mp hmem) with
        ⟨x, hx, y, hy, hs⟩
      have hxy : x ≠ y := fun hEq =>
        hpq (Option.some.inj (((M.mem_reaching).mp hx).symm.trans (hEq ▸ (M.mem_reaching).mp hy)))
      exact ⟨x, hx, y, hy, (colexLt_iff_suffix_or_diff le x y).mpr (Or.inl ⟨hs, hxy⟩)⟩
    have hsuf_right : WitnessPair.rightSuffix ∈ M.pTable p q →
        ∀ le : LinearOrder α, ∃ y ∈ M.reaching q, ∃ x ∈ M.reaching p, colexLt le y x := by
      intro hmem le
      rcases (M.stateSuffix_iff q p).mp ((M.mem_pTable_rightSuffix_iff p q).mp hmem) with
        ⟨y, hy, x, hx, hs⟩
      have hyx : y ≠ x := fun hEq =>
        hpq (Option.some.inj (((M.mem_reaching).mp hx).symm.trans (hEq ▸ (M.mem_reaching).mp hy)))
      exact ⟨y, hy, x, hx, (colexLt_iff_suffix_or_diff le y x).mpr (Or.inl ⟨hs, hyx⟩)⟩
    cases w₁ with
    | leftSuffix =>
      cases w₂ with
      | leftSuffix => exact absurd rfl hne
      | rightSuffix =>
        obtain ⟨le⟩ := exists_linearOrder α
        obtain ⟨x, hx, y, hy, h1⟩ := hsuf_left hw₁ le
        obtain ⟨y', hy', x', hx', h2⟩ := hsuf_right hw₂ le
        exact ⟨le, (M.intertwinedAt_iff le p q).mpr ⟨x, hx, x', hx', y, hy, y', hy', h1, h2⟩⟩
      | letters a b =>
        have hab : a ≠ b := ((M.mem_pTable_letters_iff p q a b).mp hw₂).1
        obtain ⟨le, hba⟩ := exists_linearOrder_lt hab.symm
        obtain ⟨x, hx, y, hy, h1⟩ := hsuf_left hw₁ le
        obtain ⟨y', hy', x', hx', h2⟩ := hex_right a b hw₂ le hba
        exact ⟨le, (M.intertwinedAt_iff le p q).mpr ⟨x, hx, x', hx', y, hy, y', hy', h1, h2⟩⟩
    | rightSuffix =>
      cases w₂ with
      | leftSuffix =>
        obtain ⟨le⟩ := exists_linearOrder α
        obtain ⟨x, hx, y, hy, h1⟩ := hsuf_left hw₂ le
        obtain ⟨y', hy', x', hx', h2⟩ := hsuf_right hw₁ le
        exact ⟨le, (M.intertwinedAt_iff le p q).mpr ⟨x, hx, x', hx', y, hy, y', hy', h1, h2⟩⟩
      | rightSuffix => exact absurd rfl hne
      | letters a b =>
        have hab : a ≠ b := ((M.mem_pTable_letters_iff p q a b).mp hw₂).1
        obtain ⟨le, habLt⟩ := exists_linearOrder_lt hab
        obtain ⟨x, hx, y, hy, h1⟩ := hex_left a b hw₂ le habLt
        obtain ⟨y', hy', x', hx', h2⟩ := hsuf_right hw₁ le
        exact ⟨le, (M.intertwinedAt_iff le p q).mpr ⟨x, hx, x', hx', y, hy, y', hy', h1, h2⟩⟩
    | letters a b =>
      have hab : a ≠ b := ((M.mem_pTable_letters_iff p q a b).mp hw₁).1
      cases w₂ with
      | leftSuffix =>
        obtain ⟨le, hba⟩ := exists_linearOrder_lt hab.symm
        obtain ⟨x, hx, y, hy, h1⟩ := hsuf_left hw₂ le
        obtain ⟨y', hy', x', hx', h2⟩ := hex_right a b hw₁ le hba
        exact ⟨le, (M.intertwinedAt_iff le p q).mpr ⟨x, hx, x', hx', y, hy, y', hy', h1, h2⟩⟩
      | rightSuffix =>
        obtain ⟨le, habLt⟩ := exists_linearOrder_lt hab
        obtain ⟨x, hx, y, hy, h1⟩ := hex_left a b hw₁ le habLt
        obtain ⟨y', hy', x', hx', h2⟩ := hsuf_right hw₂ le
        exact ⟨le, (M.intertwinedAt_iff le p q).mpr ⟨x, hx, x', hx', y, hy, y', hy', h1, h2⟩⟩
      | letters a' b' =>
        have hab' : a' ≠ b' := ((M.mem_pTable_letters_iff p q a' b').mp hw₂).1
        have hno : ¬ (a = a' ∧ b = b') := fun ⟨h1, h2⟩ => hne (by rw [h1, h2])
        obtain ⟨le, hlt1, hlt2⟩ := exists_linearOrder_two_lt hab hab'.symm hno
        obtain ⟨x, hx, y, hy, h1⟩ := hex_left a b hw₁ le hlt1
        obtain ⟨y', hy', x', hx', h2⟩ := hex_right a' b' hw₂ le hlt2
        exact ⟨le, (M.intertwinedAt_iff le p q).mpr ⟨x, hx, x', hx', y, hy, y', hy', h1, h2⟩⟩

/-! ### Sharp cap-3 repair of Lemma 8 (`lemma:P-table-geq2`) -/

/-- A subset selection `lam' : Q → Set α` is a maximal cap-`k` incoming-label selection for `M`
if for every state `q`, `lam' q ⊆ λ(q)`, `|lam' q| ≤ k`, and either `lam' q = λ(q)` or
`|lam' q| = k`. -/
structure IsMaximalIncomingCap {α : Type u} {Q : Type v} (M : PDFA α Q) (k : ℕ)
    (lam' : Q → Set α) : Prop where
  /-- Selected labels are incoming labels. -/
  subset : ∀ q, lam' q ⊆ M.incomingLabels q
  /-- At most `k` incoming labels are selected per state. -/
  card_le : ∀ q, (lam' q).ncard ≤ k
  /-- Maximality: whenever fewer than `k` labels are selected, all incoming labels are included. -/
  eq_of_lt : ∀ q, (lam' q).ncard < k → lam' q = M.incomingLabels q

theorem pTableApprox_subset_pTable {α : Type u} {Q : Type v} {M : PDFA α Q}
    (hT : M.IsTrimmed) {lam' : Q → Set α} (hsub : ∀ q, lam' q ⊆ M.incomingLabels q)
    (p q : Q) : M.pTableApprox lam' p q ⊆ M.pTable p q := by
  intro w hw
  cases w with
  | leftSuffix =>
    exact (M.mem_pTable_leftSuffix_iff p q).mpr ((M.mem_pTableApprox_leftSuffix_iff lam' p q).mp hw)
  | rightSuffix =>
    exact (M.mem_pTable_rightSuffix_iff p q).mpr
      ((M.mem_pTableApprox_rightSuffix_iff lam' p q).mp hw)
  | letters a b =>
    rw [M.mem_pTableApprox_letters_iff] at hw
    rw [M.mem_pTable_letters_iff_incoming hT]
    rcases hw with ⟨hab, p', q', γ, ha, hb, hp', hq'⟩
    exact ⟨hab, p', q', γ, hsub p' ha, hsub q' hb, hp', hq'⟩

/-- **Repaired Lemma 8 (`lemma:P-table-geq2`, sharp cap-3 repair)**: If `lam'` selects a maximal
subset of `λ(q)` of size at most `3` for each state `q`, then for any trimmed DFA `M` over a
finite alphabet and any states `p, q`, `2 ≤ |P[p, q]| ↔ 2 ≤ |P_{lam'}[p, q]|`. -/
theorem two_le_ncard_pTable_iff_two_le_ncard_pTableApprox_cap3 {α : Type u} [Finite α]
    {Q : Type v} {M : PDFA α Q} (hT : M.IsTrimmed) {lam' : Q → Set α}
    (hcap : M.IsMaximalIncomingCap 3 lam') (p q : Q) :
    2 ≤ (M.pTable p q).ncard ↔ 2 ≤ (M.pTableApprox lam' p q).ncard := by
  have : Finite (WitnessPair α) := finite_witnessPair
  have hfinP : (M.pTable p q).Finite := Set.toFinite _
  have hfinA : (M.pTableApprox lam' p q).Finite := Set.toFinite _
  constructor
  · contrapose!
    intro hlt
    have hsub_eq : ∀ w ∈ M.pTable p q, w ∈ M.pTableApprox lam' p q := by
      intro w hw
      cases w with
      | leftSuffix =>
        exact (M.mem_pTableApprox_leftSuffix_iff lam' p q).mpr
          ((M.mem_pTable_leftSuffix_iff p q).mp hw)
      | rightSuffix =>
        exact (M.mem_pTableApprox_rightSuffix_iff lam' p q).mpr
          ((M.mem_pTable_rightSuffix_iff p q).mp hw)
      | letters a b =>
        rw [M.mem_pTable_letters_iff_incoming hT] at hw
        rcases hw with ⟨hab, p', q', γ, ha, hb, hp', hq'⟩
        have hp'_lt : (lam' p').ncard < 3 := by
          by_contra hge
          have hcard3 : 3 ≤ (lam' p').ncard := by omega
          have hq'_ne : (lam' q').Nonempty := by
            by_cases hltq : (lam' q').ncard < 3
            · rw [hcap.eq_of_lt q' hltq]; exact ⟨b, hb⟩
            · have hpos : 0 < (lam' q').ncard := by omega
              exact (Set.ncard_pos (Set.toFinite _)).mp hpos
          rcases hq'_ne with ⟨v, hv⟩
          have hdiff_ge : 2 ≤ (lam' p' \ {v}).ncard := by
            have := ncard_diff_singleton_ge (Set.toFinite (lam' p')) v
            omega
          obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ :=
            (two_le_ncard_iff_exists (Set.toFinite _)).mp hdiff_ge
          have hm1 : WitnessPair.letters u₁ v ∈ M.pTableApprox lam' p q :=
            (M.mem_pTableApprox_letters_iff lam' p q u₁ v).mpr
              ⟨hu₁.2, p', q', γ, hu₁.1, hv, hp', hq'⟩
          have hm2 : WitnessPair.letters u₂ v ∈ M.pTableApprox lam' p q :=
            (M.mem_pTableApprox_letters_iff lam' p q u₂ v).mpr
              ⟨hu₂.2, p', q', γ, hu₂.1, hv, hp', hq'⟩
          have hge2 : 2 ≤ (M.pTableApprox lam' p q).ncard :=
            (two_le_ncard_iff_exists hfinA).mpr ⟨_, hm1, _, hm2, fun hEq => hne (by cases hEq; rfl)⟩
          omega
        have hq'_lt : (lam' q').ncard < 3 := by
          by_contra hge
          have hcard3 : 3 ≤ (lam' q').ncard := by omega
          have hp'_ne : (lam' p').Nonempty := by
            rw [hcap.eq_of_lt p' hp'_lt]; exact ⟨a, ha⟩
          rcases hp'_ne with ⟨u, hu⟩
          have hdiff_ge : 2 ≤ (lam' q' \ {u}).ncard := by
            have := ncard_diff_singleton_ge (Set.toFinite (lam' q')) u
            omega
          obtain ⟨v₁, hv₁, v₂, hv₂, hne⟩ :=
            (two_le_ncard_iff_exists (Set.toFinite _)).mp hdiff_ge
          have hm1 : WitnessPair.letters u v₁ ∈ M.pTableApprox lam' p q :=
            (M.mem_pTableApprox_letters_iff lam' p q u v₁).mpr
              ⟨Ne.symm hv₁.2, p', q', γ, hu, hv₁.1, hp', hq'⟩
          have hm2 : WitnessPair.letters u v₂ ∈ M.pTableApprox lam' p q :=
            (M.mem_pTableApprox_letters_iff lam' p q u v₂).mpr
              ⟨Ne.symm hv₂.2, p', q', γ, hu, hv₂.1, hp', hq'⟩
          have hge2 : 2 ≤ (M.pTableApprox lam' p q).ncard :=
            (two_le_ncard_iff_exists hfinA).mpr ⟨_, hm1, _, hm2, fun hEq => hne (by cases hEq; rfl)⟩
          omega
        rw [M.mem_pTableApprox_letters_iff]
        refine ⟨hab, p', q', γ, ?_, ?_, hp', hq'⟩
        · rw [hcap.eq_of_lt p' hp'_lt]; exact ha
        · rw [hcap.eq_of_lt q' hq'_lt]; exact hb
    exact lt_of_le_of_lt (Set.ncard_le_ncard hsub_eq hfinA) hlt
  · intro hge
    exact le_trans hge (Set.ncard_le_ncard (M.pTableApprox_subset_pTable hT hcap.subset p q) hfinP)

end PDFA

/-! ### Counterexample to the cap-2 claim of Lemma 8 and Algorithm 1 (`main.tex:468-549`) -/

/-- The 3-letter alphabet `{a, b, c}` for the cap-2 counterexample. -/
inductive Cap2CounterAlpha : Type
  | a
  | b
  | c
  deriving DecidableEq

instance : Fintype Cap2CounterAlpha :=
  ⟨{.a, .b, .c}, by rintro (_ | _ | _) <;> simp⟩

/-- Standard order `a < b < c` on `Cap2CounterAlpha`. -/
@[expose, instance_reducible]
def cap2CounterOrder : LinearOrder Cap2CounterAlpha :=
  LinearOrder.lift' (fun | .a => (0 : Fin 3) | .b => 1 | .c => 2)
    (fun x y h => by cases x <;> cases y <;> simp_all)

/-- The 6-state minimum trimmed DFA recognizing `{a, c}(ab)* ∪ {bb}(ab)*a`:
`0 = s`, `1 = t`, `2 = p₀`, `3 = p₁`, `4 = q₀`, `5 = q₁`. -/
@[expose]
def cap2CounterDFA : PDFA Cap2CounterAlpha (Fin 6) where
  start := some 0
  step q x :=
    match q, x with
    | 0, .a => some 2
    | 0, .c => some 2
    | 0, .b => some 1
    | 1, .b => some 4
    | 2, .a => some 3
    | 3, .b => some 2
    | 4, .a => some 5
    | 5, .b => some 4
    | _, _ => none
  accept := {2, 5}

/-- The paper's exact two-smallest incoming-label selection `λ'` (`main.tex:471`) on
`cap2CounterDFA` under `a < b < c`: `λ'(p₀) = {a, b} ⊊ {a, b, c} = λ(p₀)` and
`λ'(q) = λ(q)` for all other states. -/
def cap2CounterLam : Fin 6 → Set Cap2CounterAlpha
  | 0 => ∅
  | 1 => {.b}
  | 2 => {.a, .b}
  | 3 => {.a}
  | 4 => {.b}
  | 5 => {.a}

theorem cap2CounterDFA_isMinimalTrimmed : cap2CounterDFA.IsMinimalTrimmed := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro q
    fin_cases q
    · exact ⟨[], (cap2CounterDFA.mem_reaching).mpr rfl⟩
    · exact ⟨[.b], (cap2CounterDFA.mem_reaching).mpr rfl⟩
    · exact ⟨[.a], (cap2CounterDFA.mem_reaching).mpr rfl⟩
    · exact ⟨[.a, .a], (cap2CounterDFA.mem_reaching).mpr rfl⟩
    · exact ⟨[.b, .b], (cap2CounterDFA.mem_reaching).mpr rfl⟩
    · exact ⟨[.b, .b, .a], (cap2CounterDFA.mem_reaching).mpr rfl⟩
  · intro q
    fin_cases q
    · exact ⟨[.a], (cap2CounterDFA.mem_acceptsFrom).mpr ⟨2, rfl, by simp [cap2CounterDFA]⟩⟩
    · exact ⟨[.b, .a], (cap2CounterDFA.mem_acceptsFrom).mpr ⟨5, rfl, by simp [cap2CounterDFA]⟩⟩
    · exact ⟨[], (cap2CounterDFA.mem_acceptsFrom).mpr ⟨2, rfl, by simp [cap2CounterDFA]⟩⟩
    · exact ⟨[.b], (cap2CounterDFA.mem_acceptsFrom).mpr ⟨2, rfl, by simp [cap2CounterDFA]⟩⟩
    · exact ⟨[.a], (cap2CounterDFA.mem_acceptsFrom).mpr ⟨5, rfl, by simp [cap2CounterDFA]⟩⟩
    · exact ⟨[], (cap2CounterDFA.mem_acceptsFrom).mpr ⟨5, rfl, by simp [cap2CounterDFA]⟩⟩
  · intro p q hEq
    have h0 : ∀ s : Fin 6, ([] ∈ cap2CounterDFA.acceptsFrom s) ↔ (s = 2 ∨ s = 5) := by
      intro s; fin_cases s <;> simp [cap2CounterDFA, PDFA.mem_acceptsFrom]
    have ha : ∀ s : Fin 6, ([.a] ∈ cap2CounterDFA.acceptsFrom s) ↔ (s = 0 ∨ s = 4) := by
      intro s; fin_cases s <;> simp [cap2CounterDFA, PDFA.mem_acceptsFrom]
    have hb : ∀ s : Fin 6, ([.b] ∈ cap2CounterDFA.acceptsFrom s) ↔ (s = 3) := by
      intro s; fin_cases s <;> simp [cap2CounterDFA, PDFA.mem_acceptsFrom]
    have hc : ∀ s : Fin 6, ([.c] ∈ cap2CounterDFA.acceptsFrom s) ↔ (s = 0) := by
      intro s; fin_cases s <;> simp [cap2CounterDFA, PDFA.mem_acceptsFrom]
    have hab : ∀ s : Fin 6, ([.a, .b] ∈ cap2CounterDFA.acceptsFrom s) ↔ (s = 2) := by
      intro s; fin_cases s <;> simp [cap2CounterDFA, PDFA.mem_acceptsFrom]
    have hba : ∀ s : Fin 6, ([.b, .a] ∈ cap2CounterDFA.acceptsFrom s) ↔ (s = 1 ∨ s = 5) := by
      intro s; fin_cases s <;> simp [cap2CounterDFA, PDFA.mem_acceptsFrom]
    have e0 : [] ∈ cap2CounterDFA.acceptsFrom p ↔ [] ∈ cap2CounterDFA.acceptsFrom q := by
      rw [hEq]
    have ea : [.a] ∈ cap2CounterDFA.acceptsFrom p ↔ [.a] ∈ cap2CounterDFA.acceptsFrom q := by
      rw [hEq]
    have eb : [.b] ∈ cap2CounterDFA.acceptsFrom p ↔ [.b] ∈ cap2CounterDFA.acceptsFrom q := by
      rw [hEq]
    have ec : [.c] ∈ cap2CounterDFA.acceptsFrom p ↔ [.c] ∈ cap2CounterDFA.acceptsFrom q := by
      rw [hEq]
    have eab : [.a, .b] ∈ cap2CounterDFA.acceptsFrom p ↔
        [.a, .b] ∈ cap2CounterDFA.acceptsFrom q := by
      rw [hEq]
    have eba : [.b, .a] ∈ cap2CounterDFA.acceptsFrom p ↔
        [.b, .a] ∈ cap2CounterDFA.acceptsFrom q := by
      rw [hEq]
    rw [h0 p, h0 q] at e0
    rw [ha p, ha q] at ea
    rw [hb p, hb q] at eb
    rw [hc p, hc q] at ec
    rw [hab p, hab q] at eab
    rw [hba p, hba q] at eba
    fin_cases p <;> fin_cases q <;> simp_all

theorem cap2CounterLam_isMaximalCap2 : cap2CounterDFA.IsMaximalIncomingCap 2 cap2CounterLam := by
  have hinc : ∀ (q : Fin 6) (x : Cap2CounterAlpha),
      x ∈ cap2CounterDFA.incomingLabels q ↔
        match q with
        | 0 => False
        | 1 => x = .b
        | 2 => True
        | 3 => x = .a
        | 4 => x = .b
        | 5 => x = .a := by
    intro q x
    rw [PDFA.mem_incomingLabels]
    fin_cases q <;> cases x
    all_goals
      first
      | exact ⟨fun _ => trivial, fun _ => ⟨0, rfl⟩⟩
      | exact ⟨fun _ => trivial, fun _ => ⟨3, rfl⟩⟩
      | exact ⟨fun _ => rfl, fun _ => ⟨0, rfl⟩⟩
      | exact ⟨fun _ => rfl, fun _ => ⟨1, rfl⟩⟩
      | exact ⟨fun _ => rfl, fun _ => ⟨2, rfl⟩⟩
      | exact ⟨fun _ => rfl, fun _ => ⟨4, rfl⟩⟩
      | exact ⟨by rintro ⟨p, hp⟩; fin_cases p <;> simp [cap2CounterDFA] at hp, by decide⟩
  refine ⟨?_, ?_, ?_⟩
  · intro q x hx
    rw [hinc q x]
    fin_cases q <;> cases x <;> simp [cap2CounterLam] at hx ⊢
  · intro q
    match q with
    | 0 => change (∅ : Set Cap2CounterAlpha).ncard ≤ 2; simp
    | 1 => change ({Cap2CounterAlpha.b} : Set Cap2CounterAlpha).ncard ≤ 2; simp
    | 2 =>
      have h2 : (cap2CounterLam 2).ncard = 2 := by
        change ({Cap2CounterAlpha.a, Cap2CounterAlpha.b} : Set Cap2CounterAlpha).ncard = 2
        rw [Set.ncard_pair (by decide)]
      omega
    | 3 => change ({Cap2CounterAlpha.a} : Set Cap2CounterAlpha).ncard ≤ 2; simp
    | 4 => change ({Cap2CounterAlpha.b} : Set Cap2CounterAlpha).ncard ≤ 2; simp
    | 5 => change ({Cap2CounterAlpha.a} : Set Cap2CounterAlpha).ncard ≤ 2; simp
  · intro q hlt
    match q with
    | 0 => ext x; rw [hinc 0 x]; simp [cap2CounterLam]
    | 1 => ext x; rw [hinc 1 x]; simp [cap2CounterLam]
    | 2 =>
      exfalso
      have h2 : (cap2CounterLam 2).ncard = 2 := by
        change ({Cap2CounterAlpha.a, Cap2CounterAlpha.b} : Set Cap2CounterAlpha).ncard = 2
        rw [Set.ncard_pair (by decide)]
      omega
    | 3 => ext x; rw [hinc 3 x]; simp [cap2CounterLam]
    | 4 => ext x; rw [hinc 4 x]; simp [cap2CounterLam]
    | 5 => ext x; rw [hinc 5 x]; simp [cap2CounterLam]

private theorem cap2CounterDFA_back_cone_24 :
    ∀ (p' q' : Fin 6) (γ : List Cap2CounterAlpha),
      cap2CounterDFA.evalFrom p' γ = some 2 →
      cap2CounterDFA.evalFrom q' γ = some 4 →
      (p' = 2 ∧ q' = 4) ∨ (p' = 3 ∧ q' = 5) ∨ (p' = 3 ∧ q' = 1) := by
  intro p' q' γ
  induction γ using List.reverseRecOn generalizing p' q' with
  | nil =>
    intro h1 h2
    left
    exact ⟨Option.some.inj h1, Option.some.inj h2⟩
  | append_singleton γ x ih =>
    intro h1 h2
    rw [PDFA.evalFrom_concat_eq_some] at h1 h2
    rcases h1 with ⟨r₁, hr₁, hstep₁⟩
    rcases h2 with ⟨r₂, hr₂, hstep₂⟩
    have hstep_24 : ∀ u v x,
        cap2CounterDFA.step u x = some 2 → cap2CounterDFA.step v x = some 4 →
        (u = 3 ∧ v = 5) ∨ (u = 3 ∧ v = 1) := by decide
    have hstep_35 : ∀ u v x,
        cap2CounterDFA.step u x = some 3 → cap2CounterDFA.step v x = some 5 →
        u = 2 ∧ v = 4 := by decide
    have hstep_31 : ∀ u v x,
        cap2CounterDFA.step u x = some 3 → cap2CounterDFA.step v x = some 1 →
        False := by decide
    have hback_all : ∀ (u v : Fin 6) (w : List Cap2CounterAlpha) (t₁ t₂ : Fin 6),
        ((t₁ = 2 ∧ t₂ = 4) ∨ (t₁ = 3 ∧ t₂ = 5) ∨ (t₁ = 3 ∧ t₂ = 1)) →
        cap2CounterDFA.evalFrom u w = some t₁ →
        cap2CounterDFA.evalFrom v w = some t₂ →
        (u = 2 ∧ v = 4) ∨ (u = 3 ∧ v = 5) ∨ (u = 3 ∧ v = 1) := by
      intro u v w
      induction w using List.reverseRecOn generalizing u v with
      | nil =>
        intro t₁ t₂ ht hu hv
        rw [Option.some.inj hu, Option.some.inj hv]
        exact ht
      | append_singleton w y ihw =>
        intro t₁ t₂ ht hu hv
        rw [PDFA.evalFrom_concat_eq_some] at hu hv
        rcases hu with ⟨a₁, ha₁, hsy₁⟩
        rcases hv with ⟨a₂, ha₂, hsy₂⟩
        rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hstep_24 a₁ a₂ y hsy₁ hsy₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ihw u v 3 5 (Or.inr (Or.inl ⟨rfl, rfl⟩)) ha₁ ha₂
          · exact ihw u v 3 1 (Or.inr (Or.inr ⟨rfl, rfl⟩)) ha₁ ha₂
        · rcases hstep_35 a₁ a₂ y hsy₁ hsy₂ with ⟨rfl, rfl⟩
          exact ihw u v 2 4 (Or.inl ⟨rfl, rfl⟩) ha₁ ha₂
        · exact (hstep_31 a₁ a₂ y hsy₁ hsy₂).elim
    rcases hstep_24 r₁ r₂ x hstep₁ hstep₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hback_all p' q' γ 3 5 (Or.inr (Or.inl ⟨rfl, rfl⟩)) hr₁ hr₂
    · exact hback_all p' q' γ 3 1 (Or.inr (Or.inr ⟨rfl, rfl⟩)) hr₁ hr₂

private theorem cap2CounterDFA_back_cone_35 :
    ∀ (p' q' : Fin 6) (γ : List Cap2CounterAlpha),
      cap2CounterDFA.evalFrom p' γ = some 3 →
      cap2CounterDFA.evalFrom q' γ = some 5 →
      (p' = 2 ∧ q' = 4) ∨ (p' = 3 ∧ q' = 5) ∨ (p' = 3 ∧ q' = 1) := by
  intro p' q' γ
  cases γ using List.reverseRecOn with
  | nil =>
    intro h1 h2
    exact Or.inr (Or.inl ⟨Option.some.inj h1, Option.some.inj h2⟩)
  | append_singleton γ x =>
    intro h1 h2
    rw [PDFA.evalFrom_concat_eq_some] at h1 h2
    rcases h1 with ⟨r₁, hr₁, hs₁⟩
    rcases h2 with ⟨r₂, hr₂, hs₂⟩
    have hstep_35 : ∀ u v x,
        cap2CounterDFA.step u x = some 3 → cap2CounterDFA.step v x = some 5 →
        u = 2 ∧ v = 4 := by decide
    rcases hstep_35 r₁ r₂ x hs₁ hs₂ with ⟨rfl, rfl⟩
    exact cap2CounterDFA_back_cone_24 p' q' γ hr₁ hr₂

private theorem cap2CounterDFA_pTableApprox_24_eq :
    cap2CounterDFA.pTableApprox cap2CounterLam 2 4 = {WitnessPair.letters .a .b} := by
  ext w
  simp only [Set.mem_singleton_iff]
  cases w with
  | leftSuffix =>
    simp only [PDFA.mem_pTableApprox_leftSuffix_iff, reduceCtorEq, iff_false]
    intro hs
    rcases (cap2CounterDFA.stateSuffix_iff_start_evalFrom
      cap2CounterDFA_isMinimalTrimmed.isTrimmed (by decide)).mp hs with
      ⟨s, q₀, hs0, _, γ, h1, h2⟩
    have hsEq : s = 0 := Option.some.inj hs0.symm
    rw [hsEq] at h1
    rcases cap2CounterDFA_back_cone_24 0 q₀ γ h1 h2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
      exact absurd h (by decide)
  | rightSuffix =>
    simp only [PDFA.mem_pTableApprox_rightSuffix_iff, reduceCtorEq, iff_false]
    intro hs
    rcases (cap2CounterDFA.stateSuffix_iff_start_evalFrom
      cap2CounterDFA_isMinimalTrimmed.isTrimmed (by decide)).mp hs with
      ⟨s, p₀, hs0, _, γ, h1, h2⟩
    have hsEq : s = 0 := Option.some.inj hs0.symm
    rw [hsEq] at h1
    rcases cap2CounterDFA_back_cone_24 p₀ 0 γ h2 h1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
      exact absurd h (by decide)
  | letters x y =>
    rw [PDFA.mem_pTableApprox_letters_iff]
    constructor
    · rintro ⟨hxy, p', q', γ, hx, hy, hp', hq'⟩
      rcases cap2CounterDFA_back_cone_24 p' q' γ hp' hq' with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases x <;> cases y <;> simp [cap2CounterLam] at hx hy hxy ⊢
      · cases x <;> cases y <;> simp [cap2CounterLam] at hx hy hxy ⊢
      · cases x <;> cases y <;> simp [cap2CounterLam] at hx hy hxy ⊢
    · intro hEq
      cases hEq
      exact ⟨by decide, 2, 4, [], by simp [cap2CounterLam], by simp [cap2CounterLam], rfl, rfl⟩

private theorem cap2CounterDFA_pTableApprox_35_eq :
    cap2CounterDFA.pTableApprox cap2CounterLam 3 5 = {WitnessPair.letters .a .b} := by
  ext w
  simp only [Set.mem_singleton_iff]
  cases w with
  | leftSuffix =>
    simp only [PDFA.mem_pTableApprox_leftSuffix_iff, reduceCtorEq, iff_false]
    intro hs
    rcases (cap2CounterDFA.stateSuffix_iff_start_evalFrom
      cap2CounterDFA_isMinimalTrimmed.isTrimmed (by decide)).mp hs with
      ⟨s, q₀, hs0, _, γ, h1, h2⟩
    have hsEq : s = 0 := Option.some.inj hs0.symm
    rw [hsEq] at h1
    rcases cap2CounterDFA_back_cone_35 0 q₀ γ h1 h2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
      exact absurd h (by decide)
  | rightSuffix =>
    simp only [PDFA.mem_pTableApprox_rightSuffix_iff, reduceCtorEq, iff_false]
    intro hs
    rcases (cap2CounterDFA.stateSuffix_iff_start_evalFrom
      cap2CounterDFA_isMinimalTrimmed.isTrimmed (by decide)).mp hs with
      ⟨s, p₀, hs0, _, γ, h1, h2⟩
    have hsEq : s = 0 := Option.some.inj hs0.symm
    rw [hsEq] at h1
    rcases cap2CounterDFA_back_cone_35 p₀ 0 γ h2 h1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
      exact absurd h (by decide)
  | letters x y =>
    rw [PDFA.mem_pTableApprox_letters_iff]
    constructor
    · rintro ⟨hxy, p', q', γ, hx, hy, hp', hq'⟩
      rcases cap2CounterDFA_back_cone_35 p' q' γ hp' hq' with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases x <;> cases y <;> simp [cap2CounterLam] at hx hy hxy ⊢
      · cases x <;> cases y <;> simp [cap2CounterLam] at hx hy hxy ⊢
      · cases x <;> cases y <;> simp [cap2CounterLam] at hx hy hxy ⊢
    · intro hEq
      cases hEq
      exact ⟨by decide, 2, 4, [.a], by simp [cap2CounterLam], by simp [cap2CounterLam], rfl, rfl⟩

/-- **Counterexample to cap-2 Lemma 8 (`lemma:P-table-geq2`, `main.tex:468-488, 878-891`)**:
On the 6-state minimal trimmed DFA `cap2CounterDFA` with the paper's exact two-smallest cap-2
selection `cap2CounterLam`, states `2` and `4` satisfy `2 ≠ 4` and `2 ≤ |P[2, 4]|`, yet
`|P_{λ'}[2, 4]| = 1 < 2`. -/
theorem lemma_P_table_geq2_cap2_counterexample :
    cap2CounterDFA.IsMinimalTrimmed ∧
    cap2CounterDFA.IsMaximalIncomingCap 2 cap2CounterLam ∧
    (2 : Fin 6) ≠ 4 ∧
    2 ≤ (cap2CounterDFA.pTable 2 4).ncard ∧
    (cap2CounterDFA.pTableApprox cap2CounterLam 2 4).ncard = 1 := by
  refine ⟨cap2CounterDFA_isMinimalTrimmed, cap2CounterLam_isMaximalCap2, by decide, ?_, ?_⟩
  · have : Finite (WitnessPair Cap2CounterAlpha) := PDFA.finite_witnessPair
    rw [PDFA.two_le_ncard_iff_exists (Set.toFinite _)]
    refine ⟨.letters .a .b, ?_, .letters .c .b, ?_, fun h => by cases h⟩
    · exact (cap2CounterDFA.mem_pTable_letters_iff 2 4 .a .b).mpr
        ⟨by decide, [], [.b], [], (cap2CounterDFA.mem_reaching).mpr rfl,
          (cap2CounterDFA.mem_reaching).mpr rfl⟩
    · exact (cap2CounterDFA.mem_pTable_letters_iff 2 4 .c .b).mpr
        ⟨by decide, [], [.b], [], (cap2CounterDFA.mem_reaching).mpr rfl,
          (cap2CounterDFA.mem_reaching).mpr rfl⟩
  · rw [cap2CounterDFA_pTableApprox_24_eq, Set.ncard_singleton]

/-- Symmetry of `pTableApprox` card on `(p, q)` vs `(q, p)`. -/
private theorem pTableApprox_swap_ncard {α : Type u} {Q : Type v}
    (M : PDFA α Q) (lam' : Q → Set α) (p q : Q) :
    (M.pTableApprox lam' q p).ncard = (M.pTableApprox lam' p q).ncard := by
  let swap : WitnessPair α ≃ WitnessPair α :=
    { toFun := fun
        | .letters x y => .letters y x | .leftSuffix => .rightSuffix | .rightSuffix => .leftSuffix
      invFun := fun
        | .letters x y => .letters y x | .leftSuffix => .rightSuffix | .rightSuffix => .leftSuffix
      left_inv := by rintro (_ | _ | _) <;> rfl
      right_inv := by rintro (_ | _ | _) <;> rfl }
  have hImg : swap '' (M.pTableApprox lam' p q) = M.pTableApprox lam' q p := by
    ext w
    simp only [Set.mem_image]
    constructor
    · rintro ⟨w', hw', rfl⟩
      cases w' with
      | leftSuffix =>
        exact (M.mem_pTableApprox_rightSuffix_iff lam' q p).mpr
          ((M.mem_pTableApprox_leftSuffix_iff lam' p q).mp hw')
      | rightSuffix =>
        exact (M.mem_pTableApprox_leftSuffix_iff lam' q p).mpr
          ((M.mem_pTableApprox_rightSuffix_iff lam' p q).mp hw')
      | letters x y =>
        rcases (M.mem_pTableApprox_letters_iff lam' p q x y).mp hw' with
          ⟨hxy, p', q', γ, hx, hy, hp', hq'⟩
        exact (M.mem_pTableApprox_letters_iff lam' q p y x).mpr
          ⟨hxy.symm, q', p', γ, hy, hx, hq', hp'⟩
    · intro hw
      refine ⟨swap.symm w, ?_, swap.apply_symm_apply w⟩
      cases w with
      | leftSuffix =>
        exact (M.mem_pTableApprox_rightSuffix_iff lam' p q).mpr
          ((M.mem_pTableApprox_leftSuffix_iff lam' q p).mp hw)
      | rightSuffix =>
        exact (M.mem_pTableApprox_leftSuffix_iff lam' p q).mpr
          ((M.mem_pTableApprox_rightSuffix_iff lam' q p).mp hw)
      | letters x y =>
        rcases (M.mem_pTableApprox_letters_iff lam' q p x y).mp hw with
          ⟨hxy, q', p', γ, hx, hy, hq', hp'⟩
        exact (M.mem_pTableApprox_letters_iff lam' p q y x).mpr
          ⟨hxy.symm, p', q', γ, hy, hx, hp', hq'⟩
  rw [← hImg, Set.ncard_image_of_injective _ swap.injective]

/-- **Counterexample to cap-2 Algorithm 1 (`algo:T-table-new`, `main.tex:505-549`)**:
The language of `cap2CounterDFA` is NOT universally Wheeler, yet the cap-2 approximated graph
`G₂ = (V₂, E₂)` with `V₂ = {(p, q) | p ≠ q ∧ 2 ≤ |P_{λ'}[p, q]|}` is acyclic. -/
theorem algo1_cap2_counterexample :
    ¬ IsUniversallyWheeler cap2CounterDFA.accepts ∧
    ∀ u : Fin 6 × Fin 6,
      ¬ Relation.TransGen (fun x y : Fin 6 × Fin 6 =>
          (x.1 ≠ x.2 ∧ 2 ≤ (cap2CounterDFA.pTableApprox cap2CounterLam x.1 x.2).ncard) ∧
          (y.1 ≠ y.2 ∧ 2 ≤ (cap2CounterDFA.pTableApprox cap2CounterLam y.1 y.2).ncard) ∧
          ∃ lc : Cap2CounterAlpha,
            cap2CounterDFA.step x.1 lc = some y.1 ∧ cap2CounterDFA.step x.2 lc = some y.2) u u := by
  constructor
  · intro hUW
    have hW := ((isUniversallyWheeler_iff _).mp hUW).2 cap2CounterOrder
    refine (not_isWheelerLanguage_iff_prod_cycle_of_minimal cap2CounterDFA
      cap2CounterDFA_isMinimalTrimmed cap2CounterOrder).mpr ?_ hW
    refine ⟨2, 4, by decide, ?_, [.a, .b], by decide, rfl⟩
    rw [PDFA.intertwinedAt_iff]
    refine ⟨[.a], (cap2CounterDFA.mem_reaching).mpr rfl,
      [.c], (cap2CounterDFA.mem_reaching).mpr rfl,
      [.b, .b], (cap2CounterDFA.mem_reaching).mpr rfl,
      [.b, .b], (cap2CounterDFA.mem_reaching).mpr rfl, ?_, ?_⟩
    · rw [colexLt_iff_lex_reverse]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append]
      exact List.Lex.rel (by decide)
    · rw [colexLt_iff_lex_reverse]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append]
      exact List.Lex.rel (by decide)
  · intro u hcyc
    have hprod : ∃ γ : List Cap2CounterAlpha, γ ≠ [] ∧
        cap2CounterDFA.prod.evalFrom u γ = some u ∧
        u.1 ≠ u.2 ∧ 2 ≤ (cap2CounterDFA.pTableApprox cap2CounterLam u.1 u.2).ncard := by
      have hgen : ∀ x₀ y₀, Relation.TransGen (fun x y : Fin 6 × Fin 6 =>
            (x.1 ≠ x.2 ∧ 2 ≤ (cap2CounterDFA.pTableApprox cap2CounterLam x.1 x.2).ncard) ∧
            (y.1 ≠ y.2 ∧ 2 ≤ (cap2CounterDFA.pTableApprox cap2CounterLam y.1 y.2).ncard) ∧
            ∃ lc : Cap2CounterAlpha,
              cap2CounterDFA.step x.1 lc = some y.1 ∧ cap2CounterDFA.step x.2 lc = some y.2) x₀ y₀ →
          x₀.1 ≠ x₀.2 ∧ 2 ≤ (cap2CounterDFA.pTableApprox cap2CounterLam x₀.1 x₀.2).ncard ∧
          ∃ γ : List Cap2CounterAlpha, γ ≠ [] ∧ cap2CounterDFA.prod.evalFrom x₀ γ = some y₀ := by
        intro x₀ y₀ hxy
        induction hxy with
        | single h =>
          rcases h with ⟨ha, _, lc, h1, h2⟩
          refine ⟨ha.1, ha.2, [lc], List.cons_ne_nil _ _, ?_⟩
          rw [PDFA.evalFrom_prod_eq_some]
          exact ⟨by simpa using h1, by simpa using h2⟩
        | tail _ hbc ih =>
          rcases ih with ⟨ha1, ha2, γ, hγ, hEv⟩
          rcases hbc with ⟨_, _, lc, h1, h2⟩
          refine ⟨ha1, ha2, γ ++ [lc], by simp, ?_⟩
          rw [PDFA.evalFrom_prod_eq_some] at hEv ⊢
          exact ⟨cap2CounterDFA.evalFrom_concat_eq_some.mpr ⟨_, hEv.1, h1⟩,
            cap2CounterDFA.evalFrom_concat_eq_some.mpr ⟨_, hEv.2, h2⟩⟩
      rcases hgen u u hcyc with ⟨hne, hcard, γ, hγ, hEv⟩
      exact ⟨γ, hγ, hEv, hne, hcard⟩
    rcases hprod with ⟨γ, hγ, hEv, hne, hcard⟩
    rw [PDFA.evalFrom_prod_eq_some] at hEv
    have hcyc_states : ∀ s : Fin 6, (∃ w : List Cap2CounterAlpha, w ≠ [] ∧
        cap2CounterDFA.evalFrom s w = some s) → s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by
      intro s ⟨w, hw, hs⟩
      have h01_no_in : ∀ p x, cap2CounterDFA.step p x ≠ some 0 := by decide
      have h1_from_0 : ∀ p x, cap2CounterDFA.step p x = some 1 → p = 0 := by decide
      let w₂ := wordPow w 2
      have hw₂_ne : w₂ ≠ [] := wordPow_ne_nil hw (by omega)
      have hw₂_len : 2 ≤ w₂.length := by
        rw [wordPow_length]; have := List.length_pos_of_ne_nil hw; omega
      have hs₂ : cap2CounterDFA.evalFrom s w₂ = some s := cap2CounterDFA.evalFrom_wordPow hs 2
      have hsp : w₂ = w₂.dropLast ++ [w₂.getLast hw₂_ne] :=
        (List.dropLast_append_getLast hw₂_ne).symm
      rw [hsp, PDFA.evalFrom_concat_eq_some] at hs₂
      rcases hs₂ with ⟨r, hr, hrs⟩
      have hs0 : s ≠ 0 := fun h => h01_no_in r _ (h ▸ hrs)
      have hs1 : s ≠ 1 := by
        intro h1
        rw [h1] at hrs
        have hr0 : r = 0 := h1_from_0 r _ hrs
        rw [hr0] at hr
        have hdl : w₂.dropLast ≠ [] := by
          intro hnil; have hl := congrArg List.length hsp
          rw [hnil] at hl; simp only [List.nil_append, List.length_singleton] at hl; omega
        have hsp2 : w₂.dropLast = w₂.dropLast.dropLast ++ [w₂.dropLast.getLast hdl] :=
          (List.dropLast_append_getLast hdl).symm
        rw [hsp2, PDFA.evalFrom_concat_eq_some] at hr
        rcases hr with ⟨r', _, hr'0⟩
        exact h01_no_in r' _ hr'0
      have hdec : ∀ s : Fin 6, s ≠ 0 → s ≠ 1 → s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by decide
      exact hdec s hs0 hs1
    have hstep_same_par : ∀ (s₁ s₂ : Fin 6),
        (s₁ = 2 ∨ s₁ = 4) → (s₂ = 3 ∨ s₂ = 5) →
        ¬ (∃ w : List Cap2CounterAlpha, w ≠ [] ∧
          cap2CounterDFA.evalFrom s₁ w = some s₁ ∧ cap2CounterDFA.evalFrom s₂ w = some s₂) := by
      intro s₁ s₂ hs₁ hs₂ ⟨w, hw, h1, h2⟩
      cases w with
      | nil => exact hw rfl
      | cons x ws =>
        rw [PDFA.evalFrom_cons] at h1 h2
        rcases Option.bind_eq_some_iff.mp h1 with ⟨_, hx1, _⟩
        rcases Option.bind_eq_some_iff.mp h2 with ⟨_, hx2, _⟩
        rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> cases x <;>
          simp [cap2CounterDFA] at hx1 hx2
    have hu1 := hcyc_states u.1 ⟨γ, hγ, hEv.1⟩
    have hu2 := hcyc_states u.2 ⟨γ, hγ, hEv.2⟩
    rcases hu1 with h1 | h1 | h1 | h1 <;> rcases hu2 with h2 | h2 | h2 | h2
    · exact hne (h1.trans h2.symm)
    · exact hstep_same_par u.1 u.2 (Or.inl h1) (Or.inl h2) ⟨γ, hγ, hEv.1, hEv.2⟩
    · rw [h1, h2, cap2CounterDFA_pTableApprox_24_eq, Set.ncard_singleton] at hcard; omega
    · exact hstep_same_par u.1 u.2 (Or.inl h1) (Or.inr h2) ⟨γ, hγ, hEv.1, hEv.2⟩
    · exact hstep_same_par u.2 u.1 (Or.inl h2) (Or.inl h1) ⟨γ, hγ, hEv.2, hEv.1⟩
    · exact hne (h1.trans h2.symm)
    · exact hstep_same_par u.2 u.1 (Or.inr h2) (Or.inl h1) ⟨γ, hγ, hEv.2, hEv.1⟩
    · rw [h1, h2, cap2CounterDFA_pTableApprox_35_eq, Set.ncard_singleton] at hcard; omega
    · rw [h1, h2, pTableApprox_swap_ncard, cap2CounterDFA_pTableApprox_24_eq,
        Set.ncard_singleton] at hcard; omega
    · exact hstep_same_par u.1 u.2 (Or.inr h1) (Or.inl h2) ⟨γ, hγ, hEv.1, hEv.2⟩
    · exact hne (h1.trans h2.symm)
    · exact hstep_same_par u.1 u.2 (Or.inr h1) (Or.inr h2) ⟨γ, hγ, hEv.1, hEv.2⟩
    · exact hstep_same_par u.2 u.1 (Or.inl h2) (Or.inr h1) ⟨γ, hγ, hEv.2, hEv.1⟩
    · rw [h1, h2, pTableApprox_swap_ncard, cap2CounterDFA_pTableApprox_35_eq,
        Set.ncard_singleton] at hcard; omega
    · exact hstep_same_par u.2 u.1 (Or.inr h2) (Or.inr h1) ⟨γ, hγ, hEv.2, hEv.1⟩
    · exact hne (h1.trans h2.symm)

end Papers.arxiv_2504_19537

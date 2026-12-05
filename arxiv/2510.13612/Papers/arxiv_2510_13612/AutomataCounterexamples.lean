module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. I. Farrán, J. C. Rosales, R.
   Tapia-Ramos, A. Vigneron-Tenorio, "On some affine semigroups characterized by a finite-state
   automata", arXiv:2510.13612 (v1), https://arxiv.org/abs/2510.13612. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_13612.AutomataLanguage
public import Papers.arxiv_2510_13612.TwoDimCones

/-!
# Section 2 Counterexamples for Remark 5, Lemma 7, and Theorem 8

This module provides explicit 2D cone witnesses verifying Remark 5 (the necessity of $Q_P$ for
connectedness of $M(S)$) and refuting the unguarded forms of Lemma 7 and Theorem 8 from Section 2
(`Csemig_and_automata_arXiv.tex`, lines 225–227 and 376–394) of J. I. Farrán, J. C. Rosales,
R. Tapia-Ramos, and A. Vigneron-Tenorio, *On some affine semigroups characterized by a finite-state
automata* (`arXiv:2510.13612v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_13612.remark5_reduced_not_connected`: Remark 5 witness showing `M(S)` is
  connected while the reduced automaton omitting `Q_P` is disconnected.
- `Papers.arxiv_2510_13612.lemma7_counterexample_first_letter_in_P`: 2D witness refuting
  `α₁ ∈ A \ P` and `α₁ ∈ G ∪ Q_P` in Lemma 7 when `P ∩ (S \ {0}) ≠ ∅`.
- `Papers.arxiv_2510_13612.lemma7_counterexample_path_leaves_cone`: 2D witness refuting
  cone/semigroup containment of accepted paths in Lemma 7 when `P ⊈ C`.
- `Papers.arxiv_2510_13612.theorem8_counterexample_disjoint_P_C`: 2D witness refuting literal
  Theorem 8 when `P ∩ C = ∅`.

## Source correspondence

- Section 2, Remark 5 (`Csemig_and_automata_arXiv.tex`, lines 225–227):
  `remark5_reduced_not_connected`.
- Section 2, Lemma 7 (lines 376–378): `lemma7_counterexample_first_letter_in_P`,
  `lemma7_counterexample_path_leaves_cone`.
- Section 2, Theorem 8 (`\label{MainTheoremAutomata}`, lines 382–385):
  `theorem8_counterexample_disjoint_P_C`.

## Formalization Notes

- Lemma 7 (lines 376–378): requires `Disjoint P (S \ {0})` for $\alpha_1 \in \mathcal{A} \setminus
  P$ and `P ⊆ C` for partial sums to stay inside $\mathcal{C}$ and $S$.
- Theorem 8 (`\label{MainTheoremAutomata}`, lines 382–385): requires `(P ∩ C).Nonempty`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_13612

open scoped MonomialOrder

section Counterexamples

/-- **Remark 5** (`Csemig_and_automata_arXiv.tex`, lines 225–227): omitting $Q_P$ from the
automaton alphabet can render a small-element state unreachable, so `semigroupDFAReduced` need
not be connected even for a genuine 2D $P$-semigroup where `semigroupDFA` is connected. -/
theorem remark5_reduced_not_connected :
    ∃ (C S : AddSubmonoid (Fin 2 →₀ ℕ)) (P : Set (Fin 2 →₀ ℕ)),
      HasFullDimCone C ∧ HasFiniteInitialSegments C MonomialOrder.degLex ∧
      P.Finite ∧ P.Nonempty ∧ (0 : Fin 2 →₀ ℕ) ∉ P ∧ P ⊆ (C : Set (Fin 2 →₀ ℕ)) ∧
      IsCPSemigroup C P S ∧
      ¬ IsConnectedDFA (semigroupDFAReduced C MonomialOrder.degLex S P) ∧
      IsConnectedDFA (semigroupDFA C MonomialOrder.degLex S P) := by
  let S : AddSubmonoid (Fin 2 →₀ ℕ) :=
    { carrier := {x | x = 0 ∨ x = vec2 1 1 ∨ x = vec2 2 2 ∨ x = vec2 4 1 ∨ 5 ≤ totalDeg x}
      zero_mem' := .inl rfl
      add_mem' := by
        intro a b ha hb
        rcases ha with rfl | rfl | rfl | rfl | ha5
        · simpa using hb
        · rcases hb with rfl | rfl | rfl | rfl | hb5
          · simp
          · exact .inr (.inr (.inl (vec2_add 1 1 1 1)))
          · exact .inr (.inr (.inr (.inr (by simp [totalDeg_eq_fin2]))))
          · exact .inr (.inr (.inr (.inr (by simp [totalDeg_eq_fin2]))))
          · exact .inr (.inr (.inr (.inr (by rw [totalDeg_add]; omega))))
        · rcases hb with rfl | rfl | rfl | rfl | hb5
          · simp
          · exact .inr (.inr (.inr (.inr (by simp [totalDeg_eq_fin2]))))
          · exact .inr (.inr (.inr (.inr (by simp [totalDeg_eq_fin2]))))
          · exact .inr (.inr (.inr (.inr (by simp [totalDeg_eq_fin2]))))
          · exact .inr (.inr (.inr (.inr (by rw [totalDeg_add]; omega))))
        · rcases hb with rfl | rfl | rfl | rfl | hb5
          · simp
          · exact .inr (.inr (.inr (.inr (by simp [totalDeg_eq_fin2]))))
          · exact .inr (.inr (.inr (.inr (by simp [totalDeg_eq_fin2]))))
          · exact .inr (.inr (.inr (.inr (by simp [totalDeg_eq_fin2]))))
          · exact .inr (.inr (.inr (.inr (by rw [totalDeg_add]; omega))))
        · exact .inr (.inr (.inr (.inr (by rw [totalDeg_add]; omega)))) }
  let P : Set (Fin 2 →₀ ℕ) := {vec2 3 0}
  have hS_cs : IsCSemigroup ⊤ S := by
    rw [isCSemigroup_iff]
    refine ⟨le_top, ((hasFiniteInitialSegments_iff.mp
      (hasFiniteInitialSegments_degLex (⊤ : AddSubmonoid (Fin 2 →₀ ℕ))))
        (vec2 5 0)).subset fun x ⟨_, hxS⟩ ↦ ⟨trivial, ?_⟩⟩
    rw [degLex_lt_iff_fin2]
    have hlt5 : totalDeg x < 5 := by
      by_contra hge
      exact hxS (.inr (.inr (.inr (.inr (not_lt.mp hge)))))
    rw [totalDeg_eq_fin2] at hlt5
    simp only [vec2_zero, vec2_one, add_zero]
    exact .inl hlt5
  have hS_ne : S ≠ ⊤ := by
    intro htop
    have h40 : vec2 4 0 ∈ S := htop ▸ trivial
    change vec2 4 0 = 0 ∨ vec2 4 0 = vec2 1 1 ∨ vec2 4 0 = vec2 2 2 ∨
      vec2 4 0 = vec2 4 1 ∨ 5 ≤ totalDeg (vec2 4 0) at h40
    rcases h40 with h | h | h | h | h
    · simp at h
    · rw [vec2_inj] at h; omega
    · rw [vec2_inj] at h; omega
    · rw [vec2_inj] at h; omega
    · rw [totalDeg_eq_fin2] at h; simp at h
  have hfb : frobeniusElem ⊤ MonomialOrder.degLex S = vec2 4 0 := by
    have hgap : vec2 4 0 ∈ gaps ⊤ S := by
      rw [mem_gaps_iff]
      refine ⟨trivial, fun h ↦ ?_⟩
      change vec2 4 0 = 0 ∨ vec2 4 0 = vec2 1 1 ∨ vec2 4 0 = vec2 2 2 ∨
        vec2 4 0 = vec2 4 1 ∨ 5 ≤ totalDeg (vec2 4 0) at h
      rcases h with h | h | h | h | h
      · simp at h
      · rw [vec2_inj] at h; omega
      · rw [vec2_inj] at h; omega
      · rw [vec2_inj] at h; omega
      · rw [totalDeg_eq_fin2] at h; simp at h
    have hmax : ∀ g ∈ gaps ⊤ S, g ≼[MonomialOrder.degLex] vec2 4 0 := by
      intro g hg
      rw [mem_gaps_iff] at hg
      have hg5 : totalDeg g < 5 := by
        by_contra hge
        exact hg.2 (.inr (.inr (.inr (.inr (not_lt.mp hge)))))
      rw [totalDeg_eq_fin2] at hg5
      by_cases heq : g = vec2 4 0
      · rw [heq]
      · refine le_of_lt (degLex_lt_iff_fin2.mpr ?_)
        simp only [vec2_zero, vec2_one, add_zero]
        have hg_le : g 0 + g 1 ≤ 4 := by omega
        rcases lt_or_eq_of_le hg_le with hlt | hsum
        · exact .inl hlt
        · refine .inr ⟨hsum, ?_⟩
          by_contra hge
          have h4 : g 0 = 4 := by omega
          have h0 : g 1 = 0 := by omega
          exact heq (by rw [vec2_eta g, h4, h0])
    exact MonomialOrder.degLex.toSyn.injective
      (le_antisymm (hmax _ (frobeniusElem_mem_gaps hS_cs hS_ne))
        (le_frobeniusElem_of_mem_gaps hS_cs hgap))
  have hsmall_iff : ∀ x, x ∈ smallElements ⊤ MonomialOrder.degLex S ↔
      x = 0 ∨ x = vec2 1 1 ∨ x = vec2 2 2 := by
    intro x
    rw [mem_smallElements_iff_lt hS_cs hS_ne, hfb, degLex_lt_iff_fin2]
    simp only [vec2_zero, vec2_one, add_zero]
    constructor
    · rintro ⟨hxS, hlt⟩
      have hx_le : x 0 + x 1 ≤ 4 := by omega
      change x = 0 ∨ x = vec2 1 1 ∨ x = vec2 2 2 ∨ x = vec2 4 1 ∨ 5 ≤ totalDeg x at hxS
      rcases hxS with rfl | rfl | rfl | rfl | hx5
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
      · simp at hlt
      · rw [totalDeg_eq_fin2] at hx5; omega
    · rintro (rfl | rfl | rfl)
      · exact ⟨zero_mem S, .inl (by simp)⟩
      · exact ⟨.inr (.inl rfl), .inl (by simp)⟩
      · exact ⟨.inr (.inr (.inl rfl)), .inr ⟨by simp, by simp⟩⟩
  have h22_sm : vec2 2 2 ∈ smallElements ⊤ MonomialOrder.degLex S :=
    (hsmall_iff _).mpr (.inr (.inr rfl))
  have h11_sm : vec2 1 1 ∈ smallElements ⊤ MonomialOrder.degLex S :=
    (hsmall_iff _).mpr (.inr (.inl rfl))
  have h11_msg : vec2 1 1 ∈ msg S := by
    rw [mem_msg_iff]
    refine ⟨.inr (.inl rfl), by simp, ?_⟩
    intro a ha b hb ha0 hb0 hab
    have hdeg := congrArg totalDeg hab
    rw [totalDeg_add, totalDeg_eq_fin2, totalDeg_eq_fin2, totalDeg_eq_fin2] at hdeg
    simp only [vec2_zero, vec2_one] at hdeg
    have ha_pos := totalDeg_pos_of_ne_zero ha0
    have hb_pos := totalDeg_pos_of_ne_zero hb0
    rw [totalDeg_eq_fin2] at ha_pos hb_pos
    have ha1 : a 0 + a 1 = 1 := by omega
    change a = 0 ∨ a = vec2 1 1 ∨ a = vec2 2 2 ∨ a = vec2 4 1 ∨ 5 ≤ totalDeg a at ha
    rcases ha with rfl | rfl | rfl | rfl | ha5 <;> simp_all [totalDeg_eq_fin2]
  have h22_not_msg : vec2 2 2 ∉ msg S := by
    rw [mem_msg_iff]
    push Not
    intro _ _
    exact ⟨vec2 1 1, .inr (.inl rfl), vec2 1 1, .inr (.inl rfl),
      by simp, by simp, vec2_add 1 1 1 1⟩
  have hS_P : IsCPSemigroup ⊤ P S := by
    rw [isCPSemigroup_iff]
    refine ⟨hS_cs, fun s hs hs0 ↦ ⟨vec2 3 0, rfl, ?_⟩⟩
    change s = 0 ∨ s = vec2 1 1 ∨ s = vec2 2 2 ∨ s = vec2 4 1 ∨ 5 ≤ totalDeg s at hs
    rcases hs with rfl | rfl | rfl | rfl | hs5
    · exact absurd rfl hs0
    · exact .inr (.inr (.inr (.inl (vec2_add 1 1 3 0))))
    · exact .inr (.inr (.inr (.inr (by simp [totalDeg_eq_fin2]))))
    · exact .inr (.inr (.inr (.inr (by simp [totalDeg_eq_fin2]))))
    · exact .inr (.inr (.inr (.inr (by rw [totalDeg_add]; omega))))
  have hP0 : (0 : Fin 2 →₀ ℕ) ∉ P := by
    intro h
    have h0 := Set.mem_singleton_iff.mp h
    rw [eq_comm, vec2_eq_zero_iff] at h0
    omega
  have h_not_conn : ¬ IsConnectedDFA (semigroupDFAReduced ⊤ MonomialOrder.degLex S P) := by
    intro hconn
    obtain ⟨w, hw⟩ := isReachableState_iff.mp
      (isConnectedDFA_iff.mp hconn (SemigroupDFAState.elemOfSmall h22_sm))
    let incl := Set.inclusion (reducedAlphabet_subset_automatonAlphabet ⊤ MonomialOrder.degLex S P)
    have hsub : ∀ u : List ↥(reducedAlphabet ⊤ MonomialOrder.degLex S P),
        (semigroupDFA ⊤ MonomialOrder.degLex S P).eval (u.map incl) =
          SemigroupDFAState.startState ⊤ MonomialOrder.degLex S ∨
        (semigroupDFA ⊤ MonomialOrder.degLex S P).eval (u.map incl) =
          SemigroupDFAState.elemOfSmall h11_sm ∨
        (semigroupDFA ⊤ MonomialOrder.degLex S P).eval (u.map incl) =
          SemigroupDFAState.kappaState ⊤ MonomialOrder.degLex S ∨
        (semigroupDFA ⊤ MonomialOrder.degLex S P).eval (u.map incl) =
          SemigroupDFAState.chiState ⊤ MonomialOrder.degLex S := by
      intro u
      induction u using List.reverseRecOn with
      | nil => simp
      | append_singleton u a ih =>
        rw [List.map_append, List.map_singleton, DFA.eval_append_singleton]
        have ha_mem : a.1 = vec2 3 0 ∨ a.1 = vec2 1 1 := by
          rcases mem_reducedAlphabet_iff.mp a.2 with haP | haG
          · exact .inl (Set.mem_singleton_iff.mp haP)
          · rw [mem_smallMsg_iff] at haG
            rcases (hsmall_iff a.1).mp haG.2 with h0' | h11 | h22
            · exact absurd (h0' ▸ haG.1) (zero_notMem_msg S)
            · exact .inr h11
            · exact absurd (h22 ▸ haG.1) h22_not_msg
        rcases ih with hst | hst | hst | hst
        · rw [hst]
          rcases ha_mem with ha30 | ha11
          · have ha_not_S : (incl a).1 ∉ S := by
              change a.1 ∉ S
              rw [ha30]
              change ¬ (vec2 3 0 = 0 ∨ vec2 3 0 = vec2 1 1 ∨ vec2 3 0 = vec2 2 2 ∨
                vec2 3 0 = vec2 4 1 ∨ 5 ≤ totalDeg (vec2 3 0))
              simp [vec2_inj, totalDeg_eq_fin2]
            rw [semigroupDFA_step_start_of_not_mem _ _ _ _ ha_not_S]
            exact .inr (.inr (.inr rfl))
          · have ha_sm : (incl a).1 ∈ smallElements ⊤ MonomialOrder.degLex S := by
              change a.1 ∈ _; rw [ha11]; exact h11_sm
            have ha0 : (incl a).1 ≠ 0 := by change a.1 ≠ 0; rw [ha11]; simp
            rw [semigroupDFA_step_start_of_smallElements _ _ _ _ ha_sm ha0]
            exact .inr (.inl (SemigroupDFAState.ext (by simp [incl, ha11])))
        · rw [hst, SemigroupDFAState.elemOfSmall_eq_elemState]
          rcases ha_mem with ha30 | ha11
          · have h11_0 : vec2 1 1 ≠ 0 := by simp
            have hadd_eq : vec2 1 1 + (incl a).1 = vec2 4 1 := by
              change vec2 1 1 + a.1 = vec2 4 1; rw [ha30, vec2_add]
            have hadd_not_sm : vec2 1 1 + (incl a).1 ∉
                smallElements ⊤ MonomialOrder.degLex S := by
              rw [hadd_eq, hsmall_iff]; simp [vec2_inj]
            have hadd_S : vec2 1 1 + (incl a).1 ∈ S := by
              rw [hadd_eq]; exact .inr (.inr (.inr (.inl rfl)))
            have haP : (incl a).1 ∈ P := by change a.1 ∈ P; exact ha30
            rw [semigroupDFA_step_elem_of_not_smallElements_of_mem _ _ _ _ _ h11_0 haP
              hadd_not_sm hadd_S]
            exact .inr (.inr (.inl rfl))
          · have h11_0 : vec2 1 1 ≠ 0 := by simp
            have ha_notP : (incl a).1 ∉ P := by
              change a.1 ∉ P; rw [ha11]; intro h
              have := Set.mem_singleton_iff.mp h; rw [vec2_inj] at this; omega
            rw [semigroupDFA_step_elem_of_not_mem_P _ _ _ _ _ h11_0 ha_notP]
            exact .inr (.inr (.inr rfl))
        · rw [hst]
          rcases ha_mem with ha30 | ha11
          · rw [semigroupDFA_step_kappa_of_mem _ _ _ _ (by change a.1 ∈ P; exact ha30)]
            exact .inr (.inr (.inl rfl))
          · have ha_notP : (incl a).1 ∉ P := by
              change a.1 ∉ P; rw [ha11]; intro h
              have := Set.mem_singleton_iff.mp h; rw [vec2_inj] at this; omega
            rw [semigroupDFA_step_kappa_of_not_mem _ _ _ _ ha_notP]
            exact .inr (.inr (.inr rfl))
        · rw [hst, semigroupDFA_step_chi]
          exact .inr (.inr (.inr rfl))
    rw [semigroupDFAReduced_eval] at hw
    rcases hsub w with h | h | h | h
    · rw [hw] at h
      have h' := congrArg SemigroupDFAState.toState h
      simp only [SemigroupDFAState.toState_elemOfSmall,
        SemigroupDFAState.toState_startState] at h'
      injection h' with hvec
      simp at hvec
    · rw [hw] at h
      have h' := congrArg SemigroupDFAState.toState h
      simp only [SemigroupDFAState.toState_elemOfSmall] at h'
      injection h' with hvec
      rw [vec2_inj] at hvec; omega
    · exact SemigroupDFAState.elemState_ne_kappaState (Set.mem_insert_of_mem 0 h22_sm)
        (by simpa [SemigroupDFAState.elemOfSmall_eq_elemState] using hw.symm.trans h)
    · exact SemigroupDFAState.elemState_ne_chiState (Set.mem_insert_of_mem 0 h22_sm)
        (by simpa [SemigroupDFAState.elemOfSmall_eq_elemState] using hw.symm.trans h)
  have h_conn : IsConnectedDFA (semigroupDFA ⊤ MonomialOrder.degLex S P) := by
    rw [isConnectedDFA_iff]
    intro σ
    rcases SemigroupDFAState.cases_eq σ with rfl | rfl | ⟨x, hx, rfl⟩
    · have h11_0 : vec2 1 1 ≠ 0 := by simp
      let a11 : ↥(automatonAlphabet ⊤ MonomialOrder.degLex S P) :=
        ⟨vec2 1 1,
          smallMsg_subset_automatonAlphabet _ _ _ _ (mem_smallMsg_iff.mpr ⟨h11_msg, h11_sm⟩)⟩
      let a30 : ↥(automatonAlphabet ⊤ MonomialOrder.degLex S P) :=
        ⟨vec2 3 0, subset_automatonAlphabet_left _ _ _ _ rfl⟩
      rw [isReachableState_iff]
      refine ⟨[a11, a30], ?_⟩
      rw [DFA.eval, DFA.evalFrom_cons, semigroupDFA_start,
        semigroupDFA_step_start_of_smallElements _ _ _ _ h11_sm h11_0,
        DFA.evalFrom_singleton, SemigroupDFAState.elemOfSmall_eq_elemState,
        semigroupDFA_step_elem_of_not_smallElements_of_mem _ _ _ _
          (Set.mem_insert_of_mem 0 h11_sm) h11_0 (show a30.1 ∈ P from rfl) _ _]
      · rw [show vec2 1 1 + a30.1 = vec2 4 1 from vec2_add 1 1 3 0, hsmall_iff]
        simp [vec2_inj]
      · rw [show vec2 1 1 + a30.1 = vec2 4 1 from vec2_add 1 1 3 0]
        exact .inr (.inr (.inr (.inl rfl)))
    · let a30 : ↥(automatonAlphabet ⊤ MonomialOrder.degLex S P) :=
        ⟨vec2 3 0, subset_automatonAlphabet_left _ _ _ _ rfl⟩
      rw [isReachableState_iff]
      refine ⟨[a30], ?_⟩
      rw [DFA.eval_singleton, semigroupDFA_start, semigroupDFA_step_start_of_not_mem]
      change ¬ (vec2 3 0 = 0 ∨ vec2 3 0 = vec2 1 1 ∨ vec2 3 0 = vec2 2 2 ∨
        vec2 3 0 = vec2 4 1 ∨ 5 ≤ totalDeg (vec2 3 0))
      simp [vec2_inj, totalDeg_eq_fin2]
    · exact reachable_of_mem_smallElements hP0 hx
  exact ⟨⊤, S, P, hasFullDimCone_top_fin2, hasFiniteInitialSegments_degLex ⊤,
    Set.finite_singleton _, Set.singleton_nonempty _, hP0, Set.subset_univ _, hS_P,
    h_not_conn, h_conn⟩

/-- **Case-1 counterexample for Lemma 7 (a)**: when $P \cap (S \setminus \{0\}) \neq \emptyset$,
single-letter words `[p]` with $p \in P$ are accepted by $M(S)$, refuting $\alpha_1 \in
\mathcal{A} \setminus P$ and $\alpha_1 \in G \cup Q_P$. -/
theorem lemma7_counterexample_first_letter_in_P :
    ∃ (C S : AddSubmonoid (Fin 2 →₀ ℕ)) (P : Set (Fin 2 →₀ ℕ)),
      HasFullDimCone C ∧ HasFiniteInitialSegments C MonomialOrder.degLex ∧
      P.Finite ∧ P.Nonempty ∧ (0 : Fin 2 →₀ ℕ) ∉ P ∧ P ⊆ (C : Set (Fin 2 →₀ ℕ)) ∧
      IsCPSemigroup C P S ∧
      ∃ w ∈ (semigroupDFA C MonomialOrder.degLex S P).accepts,
        ∃ a tail, w = a :: tail ∧ a.1 ∈ P ∧
          a.1 ∉ smallMsg C MonomialOrder.degLex S ∪ qPSet C MonomialOrder.degLex S P := by
  let S : AddSubmonoid (Fin 2 →₀ ℕ) :=
    { carrier := {x | x ≠ vec2 1 0}
      zero_mem' := fun h ↦ by
        have h0 := DFunLike.congr_fun h 0
        simp at h0
      add_mem' := by
        intro a b ha hb hab
        have h0 := DFunLike.congr_fun hab 0
        have h1 := DFunLike.congr_fun hab 1
        simp only [Finsupp.coe_add, Pi.add_apply, vec2_zero, vec2_one] at h0 h1
        by_cases ha0 : a 0 = 0
        · have hb0 : b 0 = 1 := by omega
          have hb1 : b 1 = 0 := by omega
          exact hb (by rw [vec2_eta b, hb0, hb1])
        · have ha0' : a 0 = 1 := by omega
          have ha1 : a 1 = 0 := by omega
          exact ha (by rw [vec2_eta a, ha0', ha1]) }
  let P : Set (Fin 2 →₀ ℕ) := {vec2 2 2}
  have hS_cs : IsCSemigroup ⊤ S := by
    rw [isCSemigroup_iff]
    refine ⟨le_top, (Set.finite_singleton (vec2 1 0)).subset fun x ⟨_, hxS⟩ ↦ ?_⟩
    exact Set.mem_singleton_iff.mpr (not_not.mp hxS)
  have hS_ne : S ≠ ⊤ := fun htop ↦ by
    have h10 : vec2 1 0 ∈ S := htop ▸ trivial
    exact h10 rfl
  have hfb : frobeniusElem ⊤ MonomialOrder.degLex S = vec2 1 0 := by
    have hgap : vec2 1 0 ∈ gaps ⊤ S := mem_gaps_iff.mpr ⟨trivial, fun h ↦ h rfl⟩
    have hmax : ∀ g ∈ gaps ⊤ S, g ≼[MonomialOrder.degLex] vec2 1 0 := by
      intro g hg
      have hg10 : g = vec2 1 0 := not_not.mp (mem_gaps_iff.mp hg).2
      rw [hg10]
    exact MonomialOrder.degLex.toSyn.injective
      (le_antisymm (hmax _ (frobeniusElem_mem_gaps hS_cs hS_ne))
        (le_frobeniusElem_of_mem_gaps hS_cs hgap))
  have h22_not_sm : vec2 2 2 ∉ smallElements ⊤ MonomialOrder.degLex S := by
    rw [mem_smallElements_iff_lt hS_cs hS_ne, hfb, degLex_lt_iff_fin2]
    simp
  have h22_S : vec2 2 2 ∈ S := fun h ↦ by
    rw [vec2_inj] at h; omega
  have hS_P : IsCPSemigroup ⊤ P S := by
    rw [isCPSemigroup_iff]
    refine ⟨hS_cs, fun s _ _ ↦ ⟨vec2 2 2, rfl, fun h ↦ ?_⟩⟩
    have h0 := DFunLike.congr_fun h 0
    simp only [Finsupp.coe_add, Pi.add_apply, vec2_zero] at h0
    omega
  have hP0 : (0 : Fin 2 →₀ ℕ) ∉ P := fun h ↦ by
    have h0 := Set.mem_singleton_iff.mp h
    rw [eq_comm, vec2_eq_zero_iff] at h0
    omega
  let a : ↥(automatonAlphabet ⊤ MonomialOrder.degLex S P) :=
    ⟨vec2 2 2, subset_automatonAlphabet_left _ _ _ _ rfl⟩
  have hacc : [a] ∈ (semigroupDFA ⊤ MonomialOrder.degLex S P).accepts := by
    rw [DFA.mem_accepts, DFA.eval_singleton, semigroupDFA_start,
      semigroupDFA_step_start_of_not_smallElements_of_mem _ _ _ _ (fun h ↦ h22_not_sm h.1) h22_S]
    exact kappaState_mem_semigroupDFA_accept _ _ _ _
  have ha_not_GQ : a.1 ∉ smallMsg ⊤ MonomialOrder.degLex S ∪ qPSet ⊤ MonomialOrder.degLex S P := by
    rintro (h | h)
    · exact h22_not_sm (smallMsg_subset_smallElements _ _ _ h)
    · exact h22_not_sm (qPSet_subset_smallElements _ _ _ _ h)
  exact ⟨⊤, S, P, hasFullDimCone_top_fin2, hasFiniteInitialSegments_degLex ⊤,
    Set.finite_singleton _, Set.singleton_nonempty _, hP0, Set.subset_univ _, hS_P,
    [a], hacc, a, [], rfl, rfl, ha_not_GQ⟩

/-- **Case-1 counterexample for Lemma 7 (b)**: when $P \not\subseteq \mathcal{C}$, even if
$\mathrm{Disjoint}\; P\; (S \setminus \{0\})$, once a recognized word enters $\kappa$ the
subsequent $P$-transitions need not stay in $\mathcal{C}$ or $S$. -/
theorem lemma7_counterexample_path_leaves_cone :
    ∃ (C S : AddSubmonoid (Fin 2 →₀ ℕ)) (P : Set (Fin 2 →₀ ℕ)),
      HasFullDimCone C ∧ HasFiniteInitialSegments C MonomialOrder.degLex ∧
      P.Finite ∧ P.Nonempty ∧ (0 : Fin 2 →₀ ℕ) ∉ P ∧
      Disjoint P ((S : Set (Fin 2 →₀ ℕ)) \ {0}) ∧ IsCSemigroup C S ∧
      ∃ w ∈ (semigroupDFA C MonomialOrder.degLex S P).accepts,
        (w.map Subtype.val).sum ∉ C ∧ (w.map Subtype.val).sum ∉ S := by
  let C := integerCone ({![1, 1], ![1, 2]} : Finset (Fin 2 → ℚ))
  have hmemC : ∀ x, x ∈ C ↔ x 0 ≤ x 1 ∧ x 1 ≤ 2 * x 0 := fun x ↦
    mem_integerCone_one_k_iff 2 (by decide)
  let bad : Set (Fin 2 →₀ ℕ) := {vec2 1 1, vec2 1 2, vec2 3 4}
  let S : AddSubmonoid (Fin 2 →₀ ℕ) :=
    { carrier := {x | x ∈ C ∧ x ∉ bad}
      zero_mem' := ⟨zero_mem C, fun h ↦ by
        simp only [bad, Set.mem_insert_iff, Set.mem_singleton_iff] at h
        rcases h with h | h | h <;> rw [eq_comm, vec2_eq_zero_iff] at h <;> omega⟩
      add_mem' := by
        intro a b ⟨haC, ha_bad⟩ ⟨hbC, hb_bad⟩
        refine ⟨add_mem haC hbC, fun hab ↦ ?_⟩
        by_cases ha0 : a = 0
        · subst ha0; simp [hb_bad] at hab
        · by_cases hb0 : b = 0
          · subst hb0; simp [ha_bad] at hab
          · obtain ⟨ha01, ha12⟩ := (hmemC a).mp haC
            obtain ⟨hb01, hb12⟩ := (hmemC b).mp hbC
            have ha0_pos : 1 ≤ a 0 := by
              by_contra hlt
              have ha0z : a 0 = 0 := by omega
              have ha1z : a 1 = 0 := by omega
              exact ha0 (by rw [vec2_eta a, ha0z, ha1z]; simp)
            have hb0_pos : 1 ≤ b 0 := by
              by_contra hlt
              have hb0z : b 0 = 0 := by omega
              have hb1z : b 1 = 0 := by omega
              exact hb0 (by rw [vec2_eta b, hb0z, hb1z]; simp)
            have hsum0 : (a + b) 0 = a 0 + b 0 := rfl
            have hsum1 : (a + b) 1 = a 1 + b 1 := rfl
            simp only [bad, Set.mem_insert_iff, Set.mem_singleton_iff] at hab
            rcases hab with h11 | h12 | h34
            · have := DFunLike.congr_fun h11 0; rw [hsum0, vec2_zero] at this; omega
            · have := DFunLike.congr_fun h12 0; rw [hsum0, vec2_zero] at this; omega
            · have h0 := DFunLike.congr_fun h34 0
              have h1 := DFunLike.congr_fun h34 1
              rw [hsum0, vec2_zero] at h0
              rw [hsum1, vec2_one] at h1
              have hcases : (a 0 = 1 ∧ b 0 = 2) ∨ (a 0 = 2 ∧ b 0 = 1) := by omega
              rcases hcases with ⟨ha01', _⟩ | ⟨_, hb01'⟩
              · have ha1_cases : a 1 = 1 ∨ a 1 = 2 := by omega
                rcases ha1_cases with ha11 | ha12'
                · exact ha_bad (.inl (by rw [vec2_eta a, ha01', ha11]))
                · exact ha_bad (.inr (.inl (by rw [vec2_eta a, ha01', ha12'])))
              · have hb1_cases : b 1 = 1 ∨ b 1 = 2 := by omega
                rcases hb1_cases with hb11 | hb12'
                · exact hb_bad (.inl (by rw [vec2_eta b, hb01', hb11]))
                · exact hb_bad (.inr (.inl (by rw [vec2_eta b, hb01', hb12']))) }
  let P : Set (Fin 2 →₀ ℕ) := {vec2 2 0}
  have hS_cs : IsCSemigroup C S := by
    rw [isCSemigroup_iff]
    refine ⟨fun _ hx ↦ hx.1, (Set.toFinite bad).subset fun x ⟨hxC, hxS⟩ ↦ ?_⟩
    by_contra hnb
    exact hxS ⟨hxC, hnb⟩
  have hS_ne : S ≠ C := fun hEq ↦ by
    have h11C : vec2 1 1 ∈ C := (hmemC _).mpr (by simp)
    have h11S : vec2 1 1 ∈ S := hEq ▸ h11C
    exact h11S.2 (.inl rfl)
  have hfb : frobeniusElem C MonomialOrder.degLex S = vec2 3 4 := by
    have h34C : vec2 3 4 ∈ C := (hmemC _).mpr (by simp)
    have hgap : vec2 3 4 ∈ gaps C S := mem_gaps_iff.mpr ⟨h34C, fun h ↦ h.2 (.inr (.inr rfl))⟩
    have hmax : ∀ g ∈ gaps C S, g ≼[MonomialOrder.degLex] vec2 3 4 := by
      intro g hg
      obtain ⟨hgC, hgS⟩ := mem_gaps_iff.mp hg
      have hg_bad : g ∈ bad := by by_contra hnb; exact hgS ⟨hgC, hnb⟩
      simp only [bad, Set.mem_insert_iff, Set.mem_singleton_iff] at hg_bad
      rcases hg_bad with rfl | rfl | rfl
      · exact le_of_lt (degLex_lt_iff_fin2.mpr (.inl (by simp)))
      · exact le_of_lt (degLex_lt_iff_fin2.mpr (.inl (by simp)))
      · exact le_rfl
    exact MonomialOrder.degLex.toSyn.injective
      (le_antisymm (hmax _ (frobeniusElem_mem_gaps hS_cs hS_ne))
        (le_frobeniusElem_of_mem_gaps hS_cs hgap))
  have hC_full : HasFullDimCone C :=
    hasFullDimCone_of_vecs ((hmemC _).mpr (by simp)) ((hmemC _).mpr (by simp))
  have hP0 : (0 : Fin 2 →₀ ℕ) ∉ P := fun h ↦ by
    have h0 := Set.mem_singleton_iff.mp h
    rw [eq_comm, vec2_eq_zero_iff] at h0
    omega
  have hdisj : Disjoint P ((S : Set (Fin 2 →₀ ℕ)) \ {0}) := by
    rw [Set.disjoint_singleton_left]
    rintro ⟨hS20, _⟩
    have hC20 := (hmemC _).mp hS20.1
    simp at hC20
  have h24_S : vec2 2 4 ∈ S := ⟨(hmemC _).mpr (by simp), by
    simp only [bad, Set.mem_insert_iff, Set.mem_singleton_iff, vec2_inj]; omega⟩
  have h24_sm : vec2 2 4 ∈ smallElements C MonomialOrder.degLex S := by
    rw [mem_smallElements_iff_lt hS_cs hS_ne, hfb, degLex_lt_iff_fin2]
    exact ⟨h24_S, .inl (by simp)⟩
  have h24_0 : vec2 2 4 ≠ 0 := by simp
  have h24_qP : vec2 2 4 ∈ qPSet C MonomialOrder.degLex S P := by
    rw [mem_qPSet_iff]
    refine ⟨h24_sm, h24_0, fun p hp ⟨t, htS, htp⟩ ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hp] at htp
    have ht1 : t 1 = 4 := by simpa using DFunLike.congr_fun htp 1
    have ht0 : t 0 = 0 := by simpa using DFunLike.congr_fun htp 0
    have htC := (hmemC _).mp htS.1
    omega
  let aq : ↥(automatonAlphabet C MonomialOrder.degLex S P) :=
    ⟨vec2 2 4, qPSet_subset_automatonAlphabet _ _ _ _ h24_qP⟩
  let ap : ↥(automatonAlphabet C MonomialOrder.degLex S P) :=
    ⟨vec2 2 0, subset_automatonAlphabet_left _ _ _ _ rfl⟩
  have h44_S : vec2 4 4 ∈ S := ⟨(hmemC _).mpr (by simp), by
    simp only [bad, Set.mem_insert_iff, Set.mem_singleton_iff, vec2_inj]; omega⟩
  have h44_not_sm : vec2 4 4 ∉ smallElements C MonomialOrder.degLex S := by
    rw [mem_smallElements_iff_lt hS_cs hS_ne, hfb, degLex_lt_iff_fin2]
    simp
  have hacc : [aq, ap, ap] ∈ (semigroupDFA C MonomialOrder.degLex S P).accepts := by
    rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_cons, semigroupDFA_start,
      semigroupDFA_step_start_of_smallElements _ _ _ _ h24_sm h24_0, DFA.evalFrom_cons,
      SemigroupDFAState.elemOfSmall_eq_elemState,
      semigroupDFA_step_elem_of_not_smallElements_of_mem _ _ _ _
        (Set.mem_insert_of_mem 0 h24_sm) h24_0 (show ap.1 ∈ P from rfl)
        (by simpa [aq, ap, vec2_add] using h44_not_sm)
        (by simpa [aq, ap, vec2_add] using h44_S),
      DFA.evalFrom_singleton, semigroupDFA_step_kappa_of_mem _ _ _ _ (show ap.1 ∈ P from rfl)]
    exact kappaState_mem_semigroupDFA_accept _ _ _ _
  have hsum_notC : ([aq, ap, ap].map Subtype.val).sum ∉ C := by
    intro hmem
    have hsum_eq : ([aq, ap, ap].map Subtype.val).sum = vec2 6 4 := by
      simp [aq, ap, vec2_add]
    rw [hsum_eq, hmemC] at hmem
    simp at hmem
  exact ⟨C, S, P, hC_full, hasFiniteInitialSegments_degLex C, Set.finite_singleton _,
    Set.singleton_nonempty _, hP0, hdisj, hS_cs, [aq, ap, ap], hacc, hsum_notC,
    fun hSmem ↦ hsum_notC (hS_cs.le hSmem)⟩

/-- **Case-1 counterexample for literal Theorem 8**: without $P \cap \mathcal{C} \neq
\emptyset$, $M(S)$ can recognize a nonempty language in which every recognized word extends
while $S$ fails to be a $P$-semigroup. -/
theorem theorem8_counterexample_disjoint_P_C :
    ∃ (C S : AddSubmonoid (Fin 2 →₀ ℕ)) (P : Set (Fin 2 →₀ ℕ)),
      HasFullDimCone C ∧ HasFiniteInitialSegments C MonomialOrder.degLex ∧
      P.Finite ∧ P.Nonempty ∧ (0 : Fin 2 →₀ ℕ) ∉ P ∧
      IsCSemigroup C S ∧ S ≠ C ∧
      ((semigroupDFA C MonomialOrder.degLex S P).accepts).Nonempty ∧
      (∀ w ∈ (semigroupDFA C MonomialOrder.degLex S P).accepts,
        ∃ a, w ++ [a] ∈ (semigroupDFA C MonomialOrder.degLex S P).accepts) ∧
      ¬ IsCPSemigroup C P S := by
  let C := integerCone ({![1, 1], ![1, 3]} : Finset (Fin 2 → ℚ))
  have hmemC : ∀ x, x ∈ C ↔ x 0 ≤ x 1 ∧ x 1 ≤ 3 * x 0 := fun x ↦
    mem_integerCone_one_k_iff 3 (by decide)
  let bad : Set (Fin 2 →₀ ℕ) := {vec2 1 1, vec2 1 2, vec2 2 2}
  let S : AddSubmonoid (Fin 2 →₀ ℕ) :=
    { carrier := {x | x ∈ C ∧ x ∉ bad}
      zero_mem' := ⟨zero_mem C, fun h ↦ by
        simp only [bad, Set.mem_insert_iff, Set.mem_singleton_iff] at h
        rcases h with h | h | h <;> rw [eq_comm, vec2_eq_zero_iff] at h <;> omega⟩
      add_mem' := by
        intro a b ⟨haC, ha_bad⟩ ⟨hbC, hb_bad⟩
        refine ⟨add_mem haC hbC, fun hab ↦ ?_⟩
        by_cases ha0 : a = 0
        · subst ha0; simp [hb_bad] at hab
        · by_cases hb0 : b = 0
          · subst hb0; simp [ha_bad] at hab
          · obtain ⟨ha01, ha13⟩ := (hmemC a).mp haC
            obtain ⟨hb01, hb13⟩ := (hmemC b).mp hbC
            have ha0_pos : 1 ≤ a 0 := by
              by_contra hlt
              have ha0z : a 0 = 0 := by omega
              have ha1z : a 1 = 0 := by omega
              exact ha0 (by rw [vec2_eta a, ha0z, ha1z]; simp)
            have hb0_pos : 1 ≤ b 0 := by
              by_contra hlt
              have hb0z : b 0 = 0 := by omega
              have hb1z : b 1 = 0 := by omega
              exact hb0 (by rw [vec2_eta b, hb0z, hb1z]; simp)
            have hsum0 : (a + b) 0 = a 0 + b 0 := rfl
            have hsum1 : (a + b) 1 = a 1 + b 1 := rfl
            simp only [bad, Set.mem_insert_iff, Set.mem_singleton_iff] at hab
            rcases hab with h11 | h12 | h22
            · have := DFunLike.congr_fun h11 0; rw [hsum0, vec2_zero] at this; omega
            · have := DFunLike.congr_fun h12 0; rw [hsum0, vec2_zero] at this; omega
            · have h0 := DFunLike.congr_fun h22 0
              have h1 := DFunLike.congr_fun h22 1
              rw [hsum0, vec2_zero] at h0
              rw [hsum1, vec2_one] at h1
              have ha01' : a 0 = 1 := by omega
              have ha11 : a 1 = 1 := by omega
              exact ha_bad (.inl (by rw [vec2_eta a, ha01', ha11])) }
  let P : Set (Fin 2 →₀ ℕ) := {vec2 1 0}
  have h11C : vec2 1 1 ∈ C := (hmemC _).mpr (by simp)
  have h12C : vec2 1 2 ∈ C := (hmemC _).mpr (by simp)
  have hC_full : HasFullDimCone C := hasFullDimCone_of_vecs h11C h12C
  have hS_cs : IsCSemigroup C S := by
    rw [isCSemigroup_iff]
    refine ⟨fun _ hx ↦ hx.1, (Set.toFinite bad).subset fun x ⟨hxC, hxS⟩ ↦ ?_⟩
    by_contra hnb
    exact hxS ⟨hxC, hnb⟩
  have hS_ne : S ≠ C := fun hEq ↦ by
    have h11S : vec2 1 1 ∈ S := hEq ▸ h11C
    exact h11S.2 (.inl rfl)
  have hfb : frobeniusElem C MonomialOrder.degLex S = vec2 2 2 := by
    have h22C : vec2 2 2 ∈ C := (hmemC _).mpr (by simp)
    have hgap : vec2 2 2 ∈ gaps C S := mem_gaps_iff.mpr ⟨h22C, fun h ↦ h.2 (.inr (.inr rfl))⟩
    have hmax : ∀ g ∈ gaps C S, g ≼[MonomialOrder.degLex] vec2 2 2 := by
      intro g hg
      obtain ⟨hgC, hgS⟩ := mem_gaps_iff.mp hg
      have hg_bad : g ∈ bad := by by_contra hnb; exact hgS ⟨hgC, hnb⟩
      simp only [bad, Set.mem_insert_iff, Set.mem_singleton_iff] at hg_bad
      rcases hg_bad with rfl | rfl | rfl
      · exact le_of_lt (degLex_lt_iff_fin2.mpr (.inl (by simp)))
      · exact le_of_lt (degLex_lt_iff_fin2.mpr (.inl (by simp)))
      · exact le_rfl
    exact MonomialOrder.degLex.toSyn.injective
      (le_antisymm (hmax _ (frobeniusElem_mem_gaps hS_cs hS_ne))
        (le_frobeniusElem_of_mem_gaps hS_cs hgap))
  have hsmall_iff : ∀ x, x ∈ smallElements C MonomialOrder.degLex S ↔
      x = 0 ∨ x = vec2 1 3 := by
    intro x
    rw [mem_smallElements_iff_lt hS_cs hS_ne, hfb, degLex_lt_iff_fin2]
    simp only [vec2_zero, vec2_one]
    constructor
    · rintro ⟨⟨hxC, hx_bad⟩, hlt⟩
      obtain ⟨hx01, hx13⟩ := (hmemC x).mp hxC
      by_cases hx0 : x 0 = 0
      · have hx1 : x 1 = 0 := by omega
        exact .inl (by rw [vec2_eta x, hx0, hx1]; simp)
      · have hx0_pos : 1 ≤ x 0 := by omega
        rcases hlt with hdeg | ⟨hdeg, hx0_lt⟩
        · have hx01' : x 0 = 1 := by omega
          have hx1_cases : x 1 = 1 ∨ x 1 = 2 := by omega
          rcases hx1_cases with hx11 | hx12
          · exact absurd (.inl (by rw [vec2_eta x, hx01', hx11])) hx_bad
          · exact absurd (.inr (.inl (by rw [vec2_eta x, hx01', hx12]))) hx_bad
        · have hx01' : x 0 = 1 := by omega
          have hx13' : x 1 = 3 := by omega
          exact .inr (by rw [vec2_eta x, hx01', hx13'])
    · rintro (rfl | rfl)
      · exact ⟨zero_mem S, .inl (by simp)⟩
      · refine ⟨⟨(hmemC _).mpr (by simp), ?_⟩, .inr ⟨by simp, by simp⟩⟩
        simp only [bad, Set.mem_insert_iff, Set.mem_singleton_iff, vec2_inj]; omega
  have h13_sm : vec2 1 3 ∈ smallElements C MonomialOrder.degLex S :=
    (hsmall_iff _).mpr (.inr rfl)
  have h13_0 : vec2 1 3 ≠ 0 := by simp
  have h13_msg : vec2 1 3 ∈ msg S := by
    rw [mem_msg_iff]
    refine ⟨smallElements_subset C MonomialOrder.degLex S h13_sm, h13_0, ?_⟩
    intro a ha b hb ha0 hb0 hab
    obtain ⟨ha01, ha13⟩ := (hmemC a).mp ha.1
    obtain ⟨hb01, hb13⟩ := (hmemC b).mp hb.1
    have ha0_pos : 1 ≤ a 0 := by
      by_contra hlt
      have ha0z : a 0 = 0 := by omega
      have ha1z : a 1 = 0 := by omega
      exact ha0 (by rw [vec2_eta a, ha0z, ha1z]; simp)
    have hb0_pos : 1 ≤ b 0 := by
      by_contra hlt
      have hb0z : b 0 = 0 := by omega
      have hb1z : b 1 = 0 := by omega
      exact hb0 (by rw [vec2_eta b, hb0z, hb1z]; simp)
    have h0 := DFunLike.congr_fun hab 0
    simp only [Finsupp.coe_add, Pi.add_apply, vec2_zero] at h0
    omega
  have hP0 : (0 : Fin 2 →₀ ℕ) ∉ P := fun h ↦ by
    have h0 := Set.mem_singleton_iff.mp h
    rw [eq_comm, vec2_eq_zero_iff] at h0
    omega
  let a13 : ↥(automatonAlphabet C MonomialOrder.degLex S P) :=
    ⟨vec2 1 3, smallMsg_subset_automatonAlphabet _ _ _ _ (mem_smallMsg_iff.mpr ⟨h13_msg, h13_sm⟩)⟩
  let a10 : ↥(automatonAlphabet C MonomialOrder.degLex S P) :=
    ⟨vec2 1 0, subset_automatonAlphabet_left _ _ _ _ rfl⟩
  have hacc13 : [a13] ∈ (semigroupDFA C MonomialOrder.degLex S P).accepts := by
    rw [DFA.mem_accepts, DFA.eval_singleton, semigroupDFA_start,
      semigroupDFA_step_start_of_smallElements _ _ _ _ h13_sm h13_0]
    exact elemOfSmall_mem_semigroupDFA_accept _ _ _ _ h13_sm h13_0
  have hacc_ne : ((semigroupDFA C MonomialOrder.degLex S P).accepts).Nonempty :=
    ⟨[a13], hacc13⟩
  have h23_S : vec2 2 3 ∈ S := ⟨(hmemC _).mpr (by simp), by
    simp only [bad, Set.mem_insert_iff, Set.mem_singleton_iff, vec2_inj]; omega⟩
  have h23_not_sm : vec2 2 3 ∉ smallElements C MonomialOrder.degLex S := by
    rw [hsmall_iff]
    simp [vec2_inj]
  have hext : ∀ w ∈ (semigroupDFA C MonomialOrder.degLex S P).accepts,
      ∃ a, w ++ [a] ∈ (semigroupDFA C MonomialOrder.degLex S P).accepts := by
    intro w hw
    rw [DFA.mem_accepts] at hw
    set σ := (semigroupDFA C MonomialOrder.degLex S P).eval w with hσ
    rcases SemigroupDFAState.cases_eq σ with hkap | hchi | ⟨x, hx, helem⟩
    · refine ⟨a10, ?_⟩
      rw [DFA.mem_accepts, DFA.eval_append_singleton, ← hσ, hkap,
        semigroupDFA_step_kappa_of_mem _ _ _ _ rfl]
      exact kappaState_mem_semigroupDFA_accept _ _ _ _
    · rw [hchi] at hw
      simp at hw
    · have hx0 : x ≠ 0 := fun hx0 ↦ by
        subst hx0
        rw [helem, SemigroupDFAState.elemState_zero_eq_startState] at hw
        simp at hw
      have hx_sm : x ∈ smallElements C MonomialOrder.degLex S :=
        (Set.mem_insert_iff.mp hx).resolve_left hx0
      rcases (hsmall_iff x).mp hx_sm with rfl | rfl
      · exact (hx0 rfl).elim
      · refine ⟨a10, ?_⟩
        rw [DFA.mem_accepts, DFA.eval_append_singleton, ← hσ, helem,
          semigroupDFA_step_elem_of_not_smallElements_of_mem _ _ _ _ hx hx0
            (show a10.1 ∈ P from rfl)
            (by simpa [a10, vec2_add] using h23_not_sm)
            (by simpa [a10, vec2_add] using h23_S)]
        exact kappaState_mem_semigroupDFA_accept _ _ _ _
  have hnot_P : ¬ IsCPSemigroup C P S := by
    intro hSP
    have h33S : vec2 3 3 ∈ S := ⟨(hmemC _).mpr (by simp), by
      simp only [bad, Set.mem_insert_iff, Set.mem_singleton_iff, vec2_inj]; omega⟩
    have h33_0 : vec2 3 3 ≠ 0 := by simp
    obtain ⟨p, hpP, haddS⟩ := hSP.exists_add_mem h33S h33_0
    rw [Set.mem_singleton_iff.mp hpP, vec2_add] at haddS
    have h43C := (hmemC _).mp haddS.1
    simp at h43C
  exact ⟨C, S, P, hC_full, hasFiniteInitialSegments_degLex C, Set.finite_singleton _,
    Set.singleton_nonempty _, hP0, hS_cs, hS_ne, hacc_ne, hext, hnot_P⟩

end Counterexamples

end Papers.arxiv_2510_13612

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

public import Papers.arxiv_2510_13612.Automata

/-!
# Language Recognized by $M(S)$ and Automaton Characterization of $P$-Semigroups

This module formalizes Lemma 7 and Theorem 8 from Section 2
(`Csemig_and_automata_arXiv.tex`, lines 374–395) of J. I. Farrán, J. C. Rosales, R. Tapia-Ramos,
and A. Vigneron-Tenorio, *On some affine semigroups characterized by a finite-state automata*
(`arXiv:2510.13612v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_13612.automatonAlphabet_inter_sdiff_zero`: exact decomposition of
  $\mathcal{A} \cap (S \setminus \{0\}) = G \cup Q_P \cup (P \cap (S \setminus \{0\}))$.
- `Papers.arxiv_2510_13612.mem_semigroupDFA_accepts_iff`,
  `Papers.arxiv_2510_13612.mem_semigroupDFA_accepts_head_tail`: unconditional language
  characterization for $M(S)$ under $0 \notin P$.
- `Papers.arxiv_2510_13612.mem_semigroupDFA_accepts_of_disjoint_of_subset`: conditional
  Lemma 7 under `Disjoint P (S \ {0})` and `P ⊆ C`.
- `Papers.arxiv_2510_13612.isCPSemigroup_iff_forall_accepts_extendable`: sharp repaired
  Theorem 8 under `(P ∩ C).Nonempty`.

## Source correspondence

- Section 2, Lemma 7 (`Csemig_and_automata_arXiv.tex`, lines 376–378):
  `automatonAlphabet_inter_sdiff_zero`, `mem_semigroupDFA_accepts_iff`,
  `mem_semigroupDFA_accepts_head_tail`, `mem_semigroupDFA_accepts_of_disjoint_of_subset`.
- Section 2, Theorem 8 (`\label{MainTheoremAutomata}`, lines 382–394):
  `isCPSemigroup_iff_forall_accepts_extendable`.

## Formalization Notes

- Lemma 7 (lines 376–378): the claim $\alpha_1 \in \mathcal{A} \setminus P$ fails when
  $P \cap (S \setminus \{0\}) \neq \emptyset$, and the claim that recognized words trace paths
  staying in $\mathcal{C}$ and $S$ fails when $P \not\subseteq \mathcal{C}$ once state $\kappa$
  is reached. Both claims hold under `Disjoint P (S \ {0})` and `P ⊆ C`
  (`mem_semigroupDFA_accepts_of_disjoint_of_subset`), and unconditionally in
  `mem_semigroupDFA_accepts_iff`. Counterexamples are formalized in `AutomataCounterexamples.lean`.
- Theorem 8 (`\label{MainTheoremAutomata}`, lines 382–385): requires $(P \cap \mathcal{C}) \neq
  \emptyset$ (stated only from Section 3 onward), because elements of $S \setminus \mathrm{N}(S)$
  are not inspected individually after entering state $\kappa$.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_13612

open scoped MonomialOrder

section Lemma7AndRepair

theorem automatonAlphabet_inter_sdiff_zero {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (S : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ)) :
    automatonAlphabet C m S P ∩ ((S : Set (Fin d →₀ ℕ)) \ {0}) =
      smallMsg C m S ∪ qPSet C m S P ∪ (P ∩ ((S : Set (Fin d →₀ ℕ)) \ {0})) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_union,
    mem_automatonAlphabet_iff]
  constructor
  · rintro ⟨hxP | hxG | hxQ, hxS, hx0⟩
    · exact .inr ⟨hxP, hxS, hx0⟩
    · exact .inl (.inl hxG)
    · exact .inl (.inr hxQ)
  · rintro ((hxG | hxQ) | ⟨hxP, hxS, hx0⟩)
    · exact ⟨.inr (.inl hxG), smallElements_subset C m S (mem_smallMsg_iff.mp hxG).2,
        fun h0 ↦ zero_notMem_smallMsg C m S (h0 ▸ hxG)⟩
    · exact ⟨.inr (.inr hxQ), smallElements_subset C m S (mem_qPSet_iff.mp hxQ).1,
        fun h0 ↦ zero_notMem_qPSet C m S P (h0 ▸ hxQ)⟩
    · exact ⟨.inl hxP, hxS, hx0⟩

private lemma evalFrom_elemOfSmall_mem_accept_iff {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} {P : Set (Fin d →₀ ℕ)}
    (t : List ↥(automatonAlphabet C m S P)) {x : Fin d →₀ ℕ}
    (hx : x ∈ smallElements C m S) (hx0 : x ≠ 0) :
    (semigroupDFA C m S P).evalFrom (SemigroupDFAState.elemOfSmall hx) t ∈
        (semigroupDFA C m S P).accept ↔
      (∀ b ∈ t, b.1 ∈ P) ∧
        ∀ k, k ≤ t.length →
          (∀ j, j < k → x + ((t.take j).map Subtype.val).sum ∈ smallElements C m S) →
            x + ((t.take k).map Subtype.val).sum ∈ S := by
  induction t generalizing x with
  | nil =>
    simp only [DFA.evalFrom_nil, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      List.length_nil, Nat.le_zero, forall_eq, List.take_nil, List.map_nil, List.sum_nil,
      add_zero, true_and]
    exact iff_of_true (elemOfSmall_mem_semigroupDFA_accept C m S P hx hx0)
      (fun _ ↦ smallElements_subset C m S hx)
  | cons b rest ih =>
    rw [DFA.evalFrom_cons]
    by_cases hbP : b.1 ∈ P
    · by_cases hsumN : x + b.1 ∈ smallElements C m S
      · have hsum0 : x + b.1 ≠ 0 := fun h ↦ hx0 (add_eq_zero.mp h).1
        rw [SemigroupDFAState.elemOfSmall_eq_elemState,
          semigroupDFA_step_elem_of_smallElements C m S P _ hx0 hbP hsumN]
        change (semigroupDFA C m S P).evalFrom (SemigroupDFAState.elemOfSmall hsumN) rest ∈
            (semigroupDFA C m S P).accept ↔ _
        rw [ih hsumN hsum0]
        constructor
        · rintro ⟨hrestP, hrest_pref⟩
          refine ⟨fun c hc ↦ (List.mem_cons.mp hc).elim (fun hcb ↦ hcb ▸ hbP) (hrestP c), ?_⟩
          intro k hk hsm
          cases k with
          | zero => simpa using smallElements_subset C m S hx
          | succ k' =>
            have hk' : k' ≤ rest.length := Nat.le_of_succ_le_succ hk
            have hsm' : ∀ j, j < k' →
                (x + b.1) + ((rest.take j).map Subtype.val).sum ∈ smallElements C m S := by
              intro j hj
              have h := hsm (j + 1) (Nat.succ_lt_succ hj)
              simpa [List.take_succ_cons, List.map_cons, List.sum_cons, add_assoc] using h
            simpa [List.take_succ_cons, List.map_cons, List.sum_cons, add_assoc] using
              hrest_pref k' hk' hsm'
        · rintro ⟨hallP, hpref⟩
          refine ⟨fun c hc ↦ hallP c (List.mem_cons_of_mem b hc), fun k' hk' hsm' ↦ ?_⟩
          have h := hpref (k' + 1) (Nat.succ_le_succ hk') (fun j hj ↦ by
            cases j with
            | zero => simpa using hx
            | succ j' =>
              simpa [List.take_succ_cons, List.map_cons, List.sum_cons, add_assoc] using
                hsm' j' (Nat.lt_of_succ_lt_succ hj))
          simpa [List.take_succ_cons, List.map_cons, List.sum_cons, add_assoc] using h
      · by_cases hsumS : x + b.1 ∈ S
        · rw [SemigroupDFAState.elemOfSmall_eq_elemState,
            semigroupDFA_step_elem_of_not_smallElements_of_mem C m S P _ hx0 hbP hsumN hsumS,
            evalFrom_kappaState_mem_accept_iff]
          constructor
          · intro hrestP
            refine ⟨fun c hc ↦ (List.mem_cons.mp hc).elim (fun hcb ↦ hcb ▸ hbP) (hrestP c), ?_⟩
            intro k _ hsm
            cases k with
            | zero => simpa using smallElements_subset C m S hx
            | succ k' =>
              cases k' with
              | zero => simpa using hsumS
              | succ k'' =>
                exfalso
                have h1 := hsm 1 (by omega)
                simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
                  List.sum_cons, List.sum_nil, add_zero] at h1
                exact hsumN h1
          · rintro ⟨hallP, _⟩ c hc
            exact hallP c (List.mem_cons_of_mem b hc)
        · rw [SemigroupDFAState.elemOfSmall_eq_elemState,
            semigroupDFA_step_elem_of_not_mem_S C m S P _ hx0 hsumS, evalFrom_chiState]
          simp only [mem_semigroupDFA_accept_iff, ne_eq, not_true_eq_false, and_false,
            false_iff, not_and, not_forall]
          intro _
          refine ⟨1, Nat.succ_le_succ (Nat.zero_le _), fun j hj ↦ ?_, ?_⟩
          · obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
            simpa using hx
          · simpa using hsumS
    · rw [SemigroupDFAState.elemOfSmall_eq_elemState,
        semigroupDFA_step_elem_of_not_mem_P C m S P _ hx0 hbP, evalFrom_chiState]
      simp only [mem_semigroupDFA_accept_iff, ne_eq, not_true_eq_false, and_false,
        false_iff, not_and]
      intro hallP
      exact False.elim (hbP (hallP b List.mem_cons_self))

/-- Sharp characterization of the language recognized by $M(S)$ under $0 \notin P$: a word
is accepted iff it is nonempty `a :: tail` with `a.1 ∈ S \ {0}`, every element of `tail` in
`P`, and every partial sum prior to leaving `smallElements C m S` staying in `S`. -/
theorem mem_semigroupDFA_accepts_iff {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} {P : Set (Fin d →₀ ℕ)} (h0 : (0 : Fin d →₀ ℕ) ∉ P)
    {w : List ↥(automatonAlphabet C m S P)} :
    w ∈ (semigroupDFA C m S P).accepts ↔
      ∃ a tail, w = a :: tail ∧ a.1 ∈ (S : Set (Fin d →₀ ℕ)) \ {0} ∧
        (∀ b ∈ tail, b.1 ∈ P) ∧
        ∀ k, 1 ≤ k → k ≤ w.length →
          (∀ j, 1 ≤ j → j < k →
            ((w.take j).map Subtype.val).sum ∈ smallElements C m S) →
          ((w.take k).map Subtype.val).sum ∈ S := by
  cases w with
  | nil => simp
  | cons a tail =>
    have ha0 : a.1 ≠ 0 := fun h ↦ zero_notMem_automatonAlphabet h0 (h ▸ a.2)
    rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_cons, semigroupDFA_start]
    by_cases haS : a.1 ∈ S
    · by_cases haN : a.1 ∈ smallElements C m S
      · rw [semigroupDFA_step_start_of_smallElements C m S P haN ha0,
          evalFrom_elemOfSmall_mem_accept_iff tail haN ha0]
        constructor
        · rintro ⟨htailP, hpref⟩
          refine ⟨a, tail, rfl, ⟨haS, ha0⟩, htailP, fun k hk1 hklen hsm ↦ ?_⟩
          cases k with
          | zero => omega
          | succ k' =>
            have h := hpref k' (Nat.le_of_succ_le_succ hklen) (fun j hj ↦ by
              have h1 := hsm (j + 1) (by omega) (Nat.succ_lt_succ hj)
              simpa [List.take_succ_cons, List.map_cons, List.sum_cons] using h1)
            simpa [List.take_succ_cons, List.map_cons, List.sum_cons] using h
        · rintro ⟨a', tail', hcons, _, htailP, hpref⟩
          cases hcons
          refine ⟨htailP, fun k' hk' hsm' ↦ ?_⟩
          have h := hpref (k' + 1) (by omega) (Nat.succ_le_succ hk') (fun j hj1 hjk ↦ by
            cases j with
            | zero => omega
            | succ j' =>
              simpa [List.take_succ_cons, List.map_cons, List.sum_cons] using
                hsm' j' (Nat.lt_of_succ_lt_succ hjk))
          simpa [List.take_succ_cons, List.map_cons, List.sum_cons] using h
      · have haN' : ¬ (a.1 ∈ smallElements C m S ∧ a.1 ≠ 0) := fun h ↦ haN h.1
        rw [semigroupDFA_step_start_of_not_smallElements_of_mem C m S P haN' haS,
          evalFrom_kappaState_mem_accept_iff]
        constructor
        · intro htailP
          refine ⟨a, tail, rfl, ⟨haS, ha0⟩, htailP, fun k hk1 _ hsm ↦ ?_⟩
          cases k with
          | zero => omega
          | succ k' =>
            cases k' with
            | zero => simpa using haS
            | succ k'' =>
              exfalso
              have h1 := hsm 1 (by omega) (by omega)
              simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
                List.sum_cons, List.sum_nil, add_zero] at h1
              exact haN h1
        · rintro ⟨a', tail', hcons, _, htailP, _⟩
          cases hcons
          exact htailP
    · rw [semigroupDFA_step_start_of_not_mem C m S P haS, evalFrom_chiState]
      simp only [mem_semigroupDFA_accept_iff, ne_eq, not_true_eq_false, and_false, false_iff,
        not_exists, not_and]
      rintro a' tail' hcons ha'S _ _
      cases hcons
      exact haS ha'S.1

/-- Unconditional head/tail characterization of recognized words in `M(S)` under $0 \notin P$:
every word accepted by `M(S)` is nonempty `a :: tail` with `a.1 ∈ A ∩ (S \ {0})` and every
letter of `tail` in `P`. -/
theorem mem_semigroupDFA_accepts_head_tail {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} {P : Set (Fin d →₀ ℕ)} (h0 : (0 : Fin d →₀ ℕ) ∉ P)
    {w : List ↥(automatonAlphabet C m S P)} (hw : w ∈ (semigroupDFA C m S P).accepts) :
    ∃ a tail, w = a :: tail ∧
      a.1 ∈ automatonAlphabet C m S P ∩ ((S : Set (Fin d →₀ ℕ)) \ {0}) ∧
      ∀ b ∈ tail, b.1 ∈ P := by
  obtain ⟨a, tail, rfl, haS, htailP, _⟩ := (mem_semigroupDFA_accepts_iff h0).mp hw
  exact ⟨a, tail, rfl, ⟨a.2, haS⟩, htailP⟩

/-- **Conditional Lemma 7** (`Csemig_and_automata_arXiv.tex`, lines 376–378): when $P$ is
disjoint from $S \setminus \{0\}$ and $P \subseteq \mathcal{C}$, every word accepted by $M(S)$
starts with a letter in $G \cup Q_P \subseteq \mathcal{A} \setminus P$, continues with letters
in $P$, and has every prefix partial sum in $S$ and $\mathcal{C}$. -/
theorem mem_semigroupDFA_accepts_of_disjoint_of_subset {d : ℕ}
    {C S : AddSubmonoid (Fin d →₀ ℕ)} {m : MonomialOrder (Fin d)} {P : Set (Fin d →₀ ℕ)}
    (h0 : (0 : Fin d →₀ ℕ) ∉ P) (hdisj : Disjoint P ((S : Set (Fin d →₀ ℕ)) \ {0}))
    (hPC_sub : P ⊆ (C : Set (Fin d →₀ ℕ))) (hS : IsCSemigroup C S)
    {w : List ↥(automatonAlphabet C m S P)} (hw : w ∈ (semigroupDFA C m S P).accepts) :
    ∃ a tail, w = a :: tail ∧
      a.1 ∈ smallMsg C m S ∪ qPSet C m S P ∧
      a.1 ∈ automatonAlphabet C m S P \ P ∧
      (∀ b ∈ tail, b.1 ∈ P) ∧
      ∀ k ≤ w.length,
        ((w.take k).map Subtype.val).sum ∈ S ∧ ((w.take k).map Subtype.val).sum ∈ C := by
  classical
  obtain ⟨a, tail, rfl, haS, htailP, hpref⟩ := (mem_semigroupDFA_accepts_iff h0).mp hw
  have ha_notP : a.1 ∉ P := Set.disjoint_right.mp hdisj haS
  have ha_GQ : a.1 ∈ smallMsg C m S ∪ qPSet C m S P := by
    rcases mem_automatonAlphabet_iff.mp a.2 with h | h | h
    · exact absurd h ha_notP
    · exact .inl h
    · exact .inr h
  refine ⟨a, tail, rfl, ha_GQ, ⟨a.2, ha_notP⟩, htailP, fun k hk ↦ ?_⟩
  have hmemS : (((a :: tail).take k).map Subtype.val).sum ∈ S := by
    cases k with
    | zero => simp [zero_mem S]
    | succ k' =>
      by_cases hsm : ∀ j, 1 ≤ j → j < k' + 1 →
          (((a :: tail).take j).map Subtype.val).sum ∈ smallElements C m S
      · exact hpref (k' + 1) (by omega) hk hsm
      · push Not at hsm
        let j₀ := Nat.find hsm
        have hj₀_spec : 1 ≤ j₀ ∧ j₀ < k' + 1 ∧
            (((a :: tail).take j₀).map Subtype.val).sum ∉ smallElements C m S :=
          Nat.find_spec hsm
        have hj₀S : (((a :: tail).take j₀).map Subtype.val).sum ∈ S := by
          refine hpref j₀ hj₀_spec.1 (le_trans (le_of_lt hj₀_spec.2.1) hk) (fun j hj1 hjj₀ ↦ ?_)
          by_contra hnot
          exact (Nat.find_min hsm hjj₀) ⟨hj1, lt_trans hjj₀ hj₀_spec.2.1, hnot⟩
        have hdrop_mem : ∀ b ∈ ((a :: tail).take (k' + 1)).drop j₀, b.1 ∈ C := by
          intro b hb
          obtain ⟨j₁, hj₁⟩ : ∃ j₁ : ℕ, j₁ + 1 = j₀ := ⟨j₀ - 1, by omega⟩
          rw [List.take_succ_cons, ← hj₁, List.drop_succ_cons] at hb
          exact hPC_sub (htailP b (List.mem_of_mem_take (List.mem_of_mem_drop hb)))
        have hdrop_sumC : ((((a :: tail).take (k' + 1)).drop j₀).map Subtype.val).sum ∈ C :=
          C.list_sum_mem fun x hx ↦ by
            obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
            exact hdrop_mem b hb
        have hsplit : ((a :: tail).take (k' + 1)).map Subtype.val =
            ((a :: tail).take j₀).map Subtype.val ++
              (((a :: tail).take (k' + 1)).drop j₀).map Subtype.val := by
          rw [← List.map_append]
          congr 1
          conv_lhs => rw [← List.take_append_drop j₀ ((a :: tail).take (k' + 1))]
          rw [List.take_take, min_eq_left (le_of_lt hj₀_spec.2.1)]
        rw [hsplit, List.sum_append]
        have hsumC : (((a :: tail).take j₀).map Subtype.val).sum +
            ((((a :: tail).take (k' + 1)).drop j₀).map Subtype.val).sum ∈ C :=
          add_mem (hS.le hj₀S) hdrop_sumC
        by_cases hSC : S = C
        · exact hSC ▸ hsumC
        · have hfb_le : frobeniusElem C m S ≼[m]
              (((a :: tail).take j₀).map Subtype.val).sum := by
            by_contra hlt
            exact hj₀_spec.2.2 ((mem_smallElements_iff_lt hS hSC).mpr ⟨hj₀S, not_le.mp hlt⟩)
          have hfb_lt : frobeniusElem C m S ≺[m]
              (((a :: tail).take j₀).map Subtype.val).sum := by
            refine lt_of_le_of_ne hfb_le fun hEq ↦ ?_
            exact (mem_gaps_iff.mp (frobeniusElem_mem_gaps hS hSC)).2
              (m.toSyn.injective hEq ▸ hj₀S)
          have hfb_lt2 : frobeniusElem C m S ≺[m]
              (((a :: tail).take j₀).map Subtype.val).sum +
                ((((a :: tail).take (k' + 1)).drop j₀).map Subtype.val).sum := by
            rw [map_add]
            exact lt_of_lt_of_le hfb_lt (le_add_of_nonneg_right (m.zero_le _))
          exact mem_of_frobeniusElem_lt hS hsumC hfb_lt2
  exact ⟨hmemS, hS.le hmemS⟩

end Lemma7AndRepair

section MainTheorem

/-- **Sharp repaired Theorem 8** (`\label{MainTheoremAutomata}`,
`Csemig_and_automata_arXiv.tex`, lines 382–394): assuming $0 \notin P$,
$P \cap \mathcal{C} \neq \emptyset$, and `IsCSemigroup C S`, $S$ is a
$\mathcal{C}$-$P$-semigroup if and only if every word recognized by $M(S)$ can be extended by one
symbol to a word still recognized by $M(S)$. -/
theorem isCPSemigroup_iff_forall_accepts_extendable {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} {P : Set (Fin d →₀ ℕ)}
    (h0 : (0 : Fin d →₀ ℕ) ∉ P) (hPC : (P ∩ (C : Set (Fin d →₀ ℕ))).Nonempty)
    (hS : IsCSemigroup C S) :
    IsCPSemigroup C P S ↔
      ∀ w ∈ (semigroupDFA C m S P).accepts,
        ∃ a, w ++ [a] ∈ (semigroupDFA C m S P).accepts := by
  constructor
  · intro hSP w hw
    rw [DFA.mem_accepts] at hw
    set σ := (semigroupDFA C m S P).eval w with hσ
    rcases SemigroupDFAState.cases_eq σ with hkap | hchi | ⟨x, hx, helem⟩
    · obtain ⟨p, hpP, _⟩ := hPC
      let ap : ↥(automatonAlphabet C m S P) :=
        ⟨p, subset_automatonAlphabet_left C m S P hpP⟩
      refine ⟨ap, ?_⟩
      rw [DFA.mem_accepts, DFA.eval_append_singleton, ← hσ, hkap,
        semigroupDFA_step_kappa_of_mem C m S P hpP]
      exact kappaState_mem_semigroupDFA_accept C m S P
    · rw [hchi] at hw
      simp at hw
    · have hx0 : x ≠ 0 := by
        intro hx0
        subst hx0
        rw [helem, SemigroupDFAState.elemState_zero_eq_startState] at hw
        simp at hw
      have hx_sm : x ∈ smallElements C m S := (Set.mem_insert_iff.mp hx).resolve_left hx0
      obtain ⟨p, hpP, hxpS⟩ := hSP.exists_add_mem (smallElements_subset C m S hx_sm) hx0
      let ap : ↥(automatonAlphabet C m S P) :=
        ⟨p, subset_automatonAlphabet_left C m S P hpP⟩
      refine ⟨ap, ?_⟩
      rw [DFA.mem_accepts, DFA.eval_append_singleton, ← hσ, helem]
      by_cases hxpN : x + p ∈ smallElements C m S
      · rw [semigroupDFA_step_elem_of_smallElements C m S P hx hx0 hpP hxpN]
        exact elemOfSmall_mem_semigroupDFA_accept C m S P hxpN
          (fun h ↦ hx0 (add_eq_zero.mp h).1)
      · rw [semigroupDFA_step_elem_of_not_smallElements_of_mem C m S P hx hx0 hpP hxpN hxpS]
        exact kappaState_mem_semigroupDFA_accept C m S P
  · intro hext
    rw [isCPSemigroup_iff]
    refine ⟨hS, fun s hs hs0 ↦ ?_⟩
    by_cases hsN : s ∈ smallElements C m S
    · obtain ⟨w, hw⟩ := isReachableState_iff.mp
        (reachable_elemOfSmall (C := C) (m := m) (S := S) (P := P) h0 hsN)
      have hw_acc : w ∈ (semigroupDFA C m S P).accepts := by
        rw [DFA.mem_accepts, hw]
        exact elemOfSmall_mem_semigroupDFA_accept C m S P hsN hs0
      obtain ⟨a, ha⟩ := hext w hw_acc
      rw [DFA.mem_accepts, DFA.eval_append_singleton, hw] at ha
      by_cases haP : a.1 ∈ P
      · by_cases hsaS : s + a.1 ∈ S
        · exact ⟨a.1, haP, hsaS⟩
        · rw [SemigroupDFAState.elemOfSmall_eq_elemState,
            semigroupDFA_step_elem_of_not_mem_S C m S P _ hs0 hsaS] at ha
          simp at ha
      · rw [SemigroupDFAState.elemOfSmall_eq_elemState,
          semigroupDFA_step_elem_of_not_mem_P C m S P _ hs0 haP] at ha
        simp at ha
    · obtain ⟨p, hpP, hpC⟩ := hPC
      refine ⟨p, hpP, ?_⟩
      by_cases hSC : S = C
      · exact hSC ▸ add_mem (hS.le hs) hpC
      · have hfb_le : frobeniusElem C m S ≼[m] s := by
          by_contra hlt
          exact hsN ((mem_smallElements_iff_lt hS hSC).mpr ⟨hs, not_le.mp hlt⟩)
        have hfb_lt : frobeniusElem C m S ≺[m] s := by
          refine lt_of_le_of_ne hfb_le fun hEq ↦ ?_
          exact (mem_gaps_iff.mp (frobeniusElem_mem_gaps hS hSC)).2
            (m.toSyn.injective hEq ▸ hs)
        have hfb_lt2 : frobeniusElem C m S ≺[m] s + p := by
          rw [map_add]
          exact lt_of_lt_of_le hfb_lt (le_add_of_nonneg_right (m.zero_le _))
        exact mem_of_frobeniusElem_lt hS (add_mem (hS.le hs) hpC) hfb_lt2

end MainTheorem

end Papers.arxiv_2510_13612

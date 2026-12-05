module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Evans Hedges, "$x$ Plays Pokemon, for
   Almost-Every $x$", arXiv:2512.23143 (v1), https://arxiv.org/abs/2512.23143. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2512_23143/README.md.
-/

public import PaperLib.Computability.Automata.DeterministicMortality
public import PaperLib.NumberTheory.NormalNumber.Disjunctive
public import Mathlib.Computability.DFA

/-!
# Synchronizing Words and Deterministic Finite-State Games

This module formalizes the deterministic game framework and results of C. Evans Hedges,
*$x$ Plays Pokémon, for Almost-Every $x$* (`arXiv:2512.23143v1`):

1. **Finite-state deterministic games on `DFA`**: sinks (`IsSink`), synchronizing words
   (`IsSynchronizingWord`, `IsSynchronizingTo`, reusing `DFA.IsSynchronizingWordTo` and
   `DFA.IsSynchronizingWord` from `PaperLib.Computability.Automata.DeterministicMortality`),
   win-reducible games (`IsWinReducible`), and uniqueness of the winning sink state
   (`IsWinReducible.unique_sink`).
2. **Quadratic synchronizing word bound**: every finite win-reducible deterministic game `M` on `V`
   admits a synchronizing word mapping all states to the winning sink `vWin` of length at most
   `(|V| - 1)^2` and hence at most `|V|^2` (`exists_synchronizing_word_le_pred_sq`,
   `exists_synchronizing_word_le_sq`, `IsWinReducible.resetThreshold_le_sq`).
3. **Disjunctive numbers win deterministic games**: every base-`b` disjunctive (in particular every
   absolutely disjunctive) real number wins every finite win-reducible deterministic game over
   `Fin b` from every starting state (`disjunctiveInBase_wins`, `disjunctive_wins`), including
   after any finite initial prefix of button presses (`disjunctiveInBase_wins_prepend`).
   Consequently, Lebesgue almost every real number wins every finite win-reducible deterministic
   game (`ae_wins_deterministic_game`, `ae_wins_all_deterministic_games`).
4. **Universal concatenation winning word**: concatenating all `b ^ (|V|^2)` words of length
   `|V|^2` produces a single explicit word `universalWord b (Fintype.card V ^ 2)` of length
   `|V|^2 * b ^ (|V|^2)` that synchronizes every finite win-reducible game over `Fin b` to its
   winning sink (`length_universalWord`, `universalWord_synchronizes`).
5. **Non-vacuity and sharpness witnesses**: a concrete 3-state, 2-button win-reducible game and a
   2-state hard-lock counterexample showing that win-reducibility is essential.

## Main declarations

* `Papers.arxiv_2512_23143.IsSink`, `Papers.arxiv_2512_23143.IsSynchronizingWord`,
  `Papers.arxiv_2512_23143.IsSynchronizingTo`, `Papers.arxiv_2512_23143.IsWinReducible`.
* `Papers.arxiv_2512_23143.exists_word_evalFrom_length_lt_card`,
  `Papers.arxiv_2512_23143.exists_synchronizing_word_le_pred_sq`,
  `Papers.arxiv_2512_23143.exists_synchronizing_word_le_sq`,
  `Papers.arxiv_2512_23143.IsWinReducible.isSynchronizing`,
  `Papers.arxiv_2512_23143.IsWinReducible.resetThreshold_le_sq`.
* `Papers.arxiv_2512_23143.WinsStream`, `Papers.arxiv_2512_23143.WinsFrom`,
  `Papers.arxiv_2512_23143.disjunctiveInBase_wins`,
  `Papers.arxiv_2512_23143.disjunctive_wins`,
  `Papers.arxiv_2512_23143.ae_wins_deterministic_game`,
  `Papers.arxiv_2512_23143.ae_wins_all_deterministic_games`.
* `Papers.arxiv_2512_23143.allWordsOfLength`, `Papers.arxiv_2512_23143.universalWord`,
  `Papers.arxiv_2512_23143.length_universalWord`,
  `Papers.arxiv_2512_23143.universalWord_synchronizes`.

## Source correspondence

* `plays_pokemon.tex` (`arXiv:2512.23143v1`):
  * Section 2 (lines 88–95) — `IsSink`, `IsSynchronizingWord`, `IsSynchronizingTo`,
    `IsWinReducible`, `IsWinReducible.unique_sink`.
  * Section 3, Theorem `\label{graph fact}` (lines 108–119) —
    `exists_synchronizing_word_le_pred_sq`, `exists_synchronizing_word_le_sq`,
    `IsWinReducible.resetThreshold_le_pred_sq`, `IsWinReducible.resetThreshold_le_sq`.
  * Section 3, second Theorem (lines 125–129) and Section 1 / 4 (lines 61, 82, 166) —
    `WinsStream`, `WinsFrom`, `disjunctiveInBase_wins`, `disjunctive_wins`,
    `ae_wins_deterministic_game`, `ae_wins_all_deterministic_games`.
  * Section 3, Observation (lines 135–136) — `allWordsOfLength`, `universalWord`,
    `length_allWordsOfLength`, `length_universalWord`, `infix_universalWord`,
    `universalWord_synchronizes`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_23143

open PaperLib

/-! ### Finite deterministic games, sinks, synchronizing words, and win-reducibility -/

section GameDefinitions

variable {α : Type*} {V : Type*}

/-- A state `v` of a deterministic automaton `M` is a *sink state* if every action leaves `v`
fixed. -/
def IsSink (M : DFA α V) (v : V) : Prop :=
  ∀ a : α, M.step v a = v

/-- Definitional expansion of `IsSink`. -/
theorem isSink_def (M : DFA α V) (v : V) :
    IsSink M v = ∀ a : α, M.step v a = v :=
  rfl

/-- Characterization of `IsSink`. -/
@[simp, grind =]
theorem isSink_iff {M : DFA α V} {v : V} :
    IsSink M v ↔ ∀ a : α, M.step v a = v :=
  Iff.rfl

/-- Applying a single action at a sink state leaves it unchanged. -/
theorem IsSink.step_eq {M : DFA α V} {v : V} (hv : IsSink M v) (a : α) :
    M.step v a = v :=
  hv a

/-- Applying any finite word starting from a sink state leaves the state unchanged. -/
theorem IsSink.evalFrom_eq {M : DFA α V} {v : V} (hv : IsSink M v) (w : List α) :
    M.evalFrom v w = v := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [DFA.evalFrom_cons, hv.step_eq, ih]

/-- A finite word `w` is *synchronizing* for `M` if traversing `w` from any two starting states
reaches the same target state. -/
def IsSynchronizingWord (M : DFA α V) (w : List α) : Prop :=
  ∀ v₁ v₂ : V, M.evalFrom v₁ w = M.evalFrom v₂ w

/-- Definitional expansion of `IsSynchronizingWord`. -/
theorem isSynchronizingWord_def (M : DFA α V) (w : List α) :
    IsSynchronizingWord M w = ∀ v₁ v₂ : V, M.evalFrom v₁ w = M.evalFrom v₂ w :=
  rfl

/-- Characterization of `IsSynchronizingWord`. -/
@[grind =]
theorem isSynchronizingWord_iff {M : DFA α V} {w : List α} :
    IsSynchronizingWord M w ↔ ∀ v₁ v₂ : V, M.evalFrom v₁ w = M.evalFrom v₂ w :=
  Iff.rfl

/-- On any nonempty state space, `IsSynchronizingWord` coincides with `DFA.IsSynchronizingWord`. -/
theorem isSynchronizingWord_iff_dfa [Nonempty V] {M : DFA α V} {w : List α} :
    IsSynchronizingWord M w ↔ M.IsSynchronizingWord w := by
  constructor
  · intro hw
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact DFA.isSynchronizingWord_iff.mpr
      ⟨M.evalFrom v₀ w, DFA.isSynchronizingWordTo_iff.mpr fun v ↦ hw v v₀⟩
  · intro hw v₁ v₂
    obtain ⟨q, hq⟩ := DFA.isSynchronizingWord_iff.mp hw
    exact (DFA.isSynchronizingWordTo_iff.mp hq v₁).trans
      (DFA.isSynchronizingWordTo_iff.mp hq v₂).symm

/-- Prepending any word to a synchronizing word yields a synchronizing word. -/
theorem IsSynchronizingWord.append_left {M : DFA α V} {w : List α}
    (hw : IsSynchronizingWord M w) (u : List α) :
    IsSynchronizingWord M (u ++ w) := fun v₁ v₂ ↦ by
  rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append]
  exact hw (M.evalFrom v₁ u) (M.evalFrom v₂ u)

/-- Appending any word to a synchronizing word yields a synchronizing word. -/
theorem IsSynchronizingWord.append_right {M : DFA α V} {w : List α}
    (hw : IsSynchronizingWord M w) (u : List α) :
    IsSynchronizingWord M (w ++ u) := fun v₁ v₂ ↦ by
  rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append, hw v₁ v₂]

/-- A finite word `w` *synchronizes `M` to `vWin`* if traversing `w` from every starting state ends
at `vWin` (canonical `DFA.IsSynchronizingWordTo`). -/
abbrev IsSynchronizingTo (M : DFA α V) (vWin : V) (w : List α) : Prop :=
  M.IsSynchronizingWordTo w vWin

/-- Definitional expansion of `IsSynchronizingTo`. -/
theorem isSynchronizingTo_def (M : DFA α V) (vWin : V) (w : List α) :
    IsSynchronizingTo M vWin w = ∀ v : V, M.evalFrom v w = vWin :=
  M.isSynchronizingWordTo_def w vWin

/-- Characterization of `IsSynchronizingTo`. -/
@[grind =]
theorem isSynchronizingTo_iff {M : DFA α V} {vWin : V} {w : List α} :
    IsSynchronizingTo M vWin w ↔ ∀ v : V, M.evalFrom v w = vWin :=
  M.isSynchronizingWordTo_iff

/-- Any word synchronizing `M` to a fixed target `vWin` satisfies `DFA.IsSynchronizingWord`. -/
theorem IsSynchronizingTo.dfa_isSynchronizingWord {M : DFA α V} {vWin : V} {w : List α}
    (hw : IsSynchronizingTo M vWin w) : M.IsSynchronizingWord w :=
  DFA.isSynchronizingWord_iff.mpr ⟨vWin, hw⟩

/-- Any word synchronizing `M` to a fixed target `vWin` is a synchronizing word. -/
theorem IsSynchronizingTo.isSynchronizingWord {M : DFA α V} {vWin : V} {w : List α}
    (hw : IsSynchronizingTo M vWin w) : IsSynchronizingWord M w := fun v₁ v₂ ↦
  (isSynchronizingTo_iff.mp hw v₁).trans (isSynchronizingTo_iff.mp hw v₂).symm

/-- Prepending any word preserves synchronization to `vWin`. -/
theorem IsSynchronizingTo.append_left {M : DFA α V} {vWin : V} {w : List α}
    (hw : IsSynchronizingTo M vWin w) (u : List α) :
    IsSynchronizingTo M vWin (u ++ w) :=
  isSynchronizingTo_iff.mpr fun v ↦ by
    rw [DFA.evalFrom_of_append]
    exact isSynchronizingTo_iff.mp hw (M.evalFrom v u)

/-- Appending any word to a word synchronizing to a sink state `vWin` still synchronizes to
`vWin`. -/
theorem IsSynchronizingTo.append_right_of_isSink {M : DFA α V} {vWin : V} {w : List α}
    (hw : IsSynchronizingTo M vWin w) (hsink : IsSink M vWin) (u : List α) :
    IsSynchronizingTo M vWin (w ++ u) :=
  isSynchronizingTo_iff.mpr fun v ↦ by
    rw [DFA.evalFrom_of_append, isSynchronizingTo_iff.mp hw v, hsink.evalFrom_eq]

/-- Any word containing a sink-synchronizing word as a contiguous factor synchronizes to the same
sink state. -/
theorem IsSynchronizingTo.of_infix_of_isSink {M : DFA α V} {vWin : V} {w u : List α}
    (hw : IsSynchronizingTo M vWin w) (hsink : IsSink M vWin) (hinf : w <:+: u) :
    IsSynchronizingTo M vWin u := by
  rcases hinf with ⟨p, q, rfl⟩
  exact (hw.append_left p).append_right_of_isSink hsink q

/-- A deterministic game `M` is *win-reducible* with winning state `vWin` if `vWin` is a sink state
and every state `v` admits a finite sequence of actions reaching `vWin`. -/
def IsWinReducible (M : DFA α V) (vWin : V) : Prop :=
  IsSink M vWin ∧ ∀ v : V, ∃ w : List α, M.evalFrom v w = vWin

/-- Definitional expansion of `IsWinReducible`. -/
theorem isWinReducible_def (M : DFA α V) (vWin : V) :
    IsWinReducible M vWin = (IsSink M vWin ∧ ∀ v : V, ∃ w : List α, M.evalFrom v w = vWin) :=
  rfl

/-- Characterization of `IsWinReducible`. -/
@[grind =]
theorem isWinReducible_iff {M : DFA α V} {vWin : V} :
    IsWinReducible M vWin ↔ IsSink M vWin ∧ ∀ v : V, ∃ w : List α, M.evalFrom v w = vWin :=
  Iff.rfl

/-- The winning state of a win-reducible game is a sink state. -/
theorem IsWinReducible.isSink {M : DFA α V} {vWin : V} (h : IsWinReducible M vWin) :
    IsSink M vWin :=
  h.1

/-- From every state of a win-reducible game there is a finite winning word reaching `vWin`. -/
theorem IsWinReducible.exists_winning_word {M : DFA α V} {vWin : V} (h : IsWinReducible M vWin)
    (v : V) : ∃ w : List α, M.evalFrom v w = vWin :=
  h.2 v

/-- In a win-reducible game, the winning state `vWin` is necessarily the unique sink state. -/
theorem IsWinReducible.unique_sink {M : DFA α V} {vWin u : V} (h : IsWinReducible M vWin)
    (hu : IsSink M u) : u = vWin := by
  obtain ⟨w, hw⟩ := h.exists_winning_word u
  rw [hu.evalFrom_eq] at hw
  exact hw

end GameDefinitions

/-! ### Existence of a quadratic-length synchronizing word -/

section SynchronizingWordBound

variable {α : Type*} {V : Type*}

/-- In a finite-state automaton, any reachable transition can be realized by a word of length
strictly smaller than the number of states. -/
theorem exists_word_evalFrom_length_lt_card [Fintype V] (M : DFA α V) {u v : V}
    (h : ∃ w : List α, M.evalFrom u w = v) :
    ∃ w : List α, M.evalFrom u w = v ∧ w.length < Fintype.card V := by
  obtain ⟨w, hw⟩ := h
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    subst hlen
    by_cases hlt : w.length < Fintype.card V
    · exact ⟨w, hw, hlt⟩
    · have hge : Fintype.card V ≤ w.length := Nat.le_of_not_lt hlt
      obtain ⟨q, a, b, c, rfl, _, hbne, ha, _, hc⟩ := M.evalFrom_split hge hw
      have hblen : 0 < b.length := List.length_pos_of_ne_nil hbne
      have hshort : (a ++ c).length < (a ++ b ++ c).length := by
        simp only [List.length_append]
        omega
      have heval : M.evalFrom u (a ++ c) = v := by
        rw [DFA.evalFrom_of_append, ha, hc]
      exact ih (a ++ c).length hshort (a ++ c) heval rfl

/-- Any reachable transition in a finite-state automaton can be realized by a word of length at
most `Fintype.card V - 1`. -/
theorem exists_word_evalFrom_length_le_pred [Fintype V] (M : DFA α V) {u v : V}
    (h : ∃ w : List α, M.evalFrom u w = v) :
    ∃ w : List α, M.evalFrom u w = v ∧ w.length ≤ Fintype.card V - 1 := by
  obtain ⟨w, hw, hlt⟩ := exists_word_evalFrom_length_lt_card M h
  exact ⟨w, hw, Nat.le_sub_one_of_lt hlt⟩

private lemma exists_word_maps_finset_to_sink [Fintype V] (M : DFA α V) {vWin : V}
    (hwin : IsWinReducible M vWin) (s : Finset V) :
    ∃ w : List α, (∀ v ∈ s, M.evalFrom v w = vWin) ∧ w.length ≤ s.card * (Fintype.card V - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨[], by simp, by simp⟩
  | @insert v s hv ih =>
    obtain ⟨W, hW_map, hW_len⟩ := ih
    obtain ⟨w', hw'_eval, hw'_len⟩ :=
      exists_word_evalFrom_length_le_pred M (hwin.exists_winning_word (M.evalFrom v W))
    refine ⟨W ++ w', ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hus
      · rw [DFA.evalFrom_of_append, hw'_eval]
      · rw [DFA.evalFrom_of_append, hW_map u hus, hwin.isSink.evalFrom_eq]
    · rw [List.length_append, Finset.card_insert_of_notMem hv]
      have hmul : (s.card + 1) * (Fintype.card V - 1) =
          s.card * (Fintype.card V - 1) + (Fintype.card V - 1) := by ring
      omega

/-- Sharp quadratic synchronizing-word bound for finite win-reducible deterministic games:
there exists a word of length at most `(Fintype.card V - 1) ^ 2` mapping every state to `vWin`. -/
theorem exists_synchronizing_word_le_pred_sq [Fintype V] (M : DFA α V) {vWin : V}
    (hwin : IsWinReducible M vWin) :
    ∃ w : List α, IsSynchronizingTo M vWin w ∧ w.length ≤ (Fintype.card V - 1) ^ 2 := by
  classical
  let s : Finset V := Finset.univ.erase vWin
  obtain ⟨w, hw_map, hw_len⟩ := exists_word_maps_finset_to_sink M hwin s
  refine ⟨w, isSynchronizingTo_iff.mpr fun v ↦ ?_, ?_⟩
  · by_cases hv : v = vWin
    · subst hv
      exact hwin.isSink.evalFrom_eq w
    · exact hw_map v (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩)
  · have hcard : s.card = Fintype.card V - 1 := by
      simp [s, Finset.card_erase_of_mem (Finset.mem_univ vWin)]
    rw [hcard, ← sq] at hw_len
    exact hw_len

/-- Every finite win-reducible deterministic game admits a synchronizing word mapping all states
to its winning sink state `vWin` with length at most `Fintype.card V ^ 2`. -/
theorem exists_synchronizing_word_le_sq [Fintype V] (M : DFA α V) {vWin : V}
    (hwin : IsWinReducible M vWin) :
    ∃ w : List α, IsSynchronizingTo M vWin w ∧ w.length ≤ Fintype.card V ^ 2 := by
  obtain ⟨w, hw, hlen⟩ := exists_synchronizing_word_le_pred_sq M hwin
  refine ⟨w, hw, hlen.trans ?_⟩
  exact Nat.pow_le_pow_left (Nat.sub_le (Fintype.card V) 1) 2

/-- Every finite win-reducible deterministic game is synchronizing in the sense of
`DFA.IsSynchronizing`. -/
theorem IsWinReducible.isSynchronizing [Finite V] {M : DFA α V} {vWin : V}
    (hwin : IsWinReducible M vWin) : M.IsSynchronizing := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨w, hw, _⟩ := exists_synchronizing_word_le_pred_sq M hwin
  exact DFA.isSynchronizing_iff.mpr ⟨w, hw.dfa_isSynchronizingWord⟩

/-- The reset threshold of a finite win-reducible deterministic game is at most
`(Fintype.card V - 1) ^ 2`. -/
theorem IsWinReducible.resetThreshold_le_pred_sq [Fintype V] {M : DFA α V} {vWin : V}
    (hwin : IsWinReducible M vWin) :
    M.resetThreshold ≤ (Fintype.card V - 1) ^ 2 := by
  obtain ⟨w, hw, hlen⟩ := exists_synchronizing_word_le_pred_sq M hwin
  rw [DFA.resetThreshold_def]
  have hmem : w.length ∈ {k : ℕ | ∃ w' : List α, w'.length = k ∧ M.IsSynchronizingWord w'} :=
    ⟨w, rfl, hw.dfa_isSynchronizingWord⟩
  exact (Nat.sInf_le hmem).trans hlen

/-- The reset threshold of a finite win-reducible deterministic game is at most
`Fintype.card V ^ 2`. -/
theorem IsWinReducible.resetThreshold_le_sq [Fintype V] {M : DFA α V} {vWin : V}
    (hwin : IsWinReducible M vWin) :
    M.resetThreshold ≤ Fintype.card V ^ 2 :=
  hwin.resetThreshold_le_pred_sq.trans
    (Nat.pow_le_pow_left (Nat.sub_le (Fintype.card V) 1) 2)

end SynchronizingWordBound

/-! ### Disjunctive numbers win deterministic games -/

section DeterministicWinning

variable {α : Type*} {V : Type*}

/-- An infinite input stream `s : ℕ → α` *wins* a deterministic game `M` with winning state `vWin`
starting from `v₀` if from some step `N` onward, every finite prefix of `s` places `M` in `vWin`. -/
def WinsStream (M : DFA α V) (vWin v₀ : V) (s : ℕ → α) : Prop :=
  ∃ N : ℕ, ∀ m : ℕ, N ≤ m → M.evalFrom v₀ (List.infPrefix s m) = vWin

/-- Definitional expansion of `WinsStream`. -/
theorem winsStream_def (M : DFA α V) (vWin v₀ : V) (s : ℕ → α) :
    WinsStream M vWin v₀ s = ∃ N : ℕ, ∀ m : ℕ, N ≤ m → M.evalFrom v₀ (List.infPrefix s m) = vWin :=
  rfl

/-- Characterization of `WinsStream`. -/
@[grind =]
theorem winsStream_iff {M : DFA α V} {vWin v₀ : V} {s : ℕ → α} :
    WinsStream M vWin v₀ s ↔ ∃ N : ℕ, ∀ m : ℕ, N ≤ m → M.evalFrom v₀ (List.infPrefix s m) = vWin :=
  Iff.rfl

/-- When `vWin` is a sink state, winning on a stream is equivalent to reaching `vWin` after some
finite prefix. -/
theorem winsStream_iff_exists_of_isSink {M : DFA α V} {vWin : V} (hsink : IsSink M vWin)
    (v₀ : V) (s : ℕ → α) :
    WinsStream M vWin v₀ s ↔ ∃ N : ℕ, M.evalFrom v₀ (List.infPrefix s N) = vWin := by
  constructor
  · rintro ⟨N, hN⟩
    exact ⟨N, hN N le_rfl⟩
  · rintro ⟨N, hN⟩
    refine ⟨N, fun m hm ↦ ?_⟩
    have hsplit : m = N + (m - N) := (Nat.add_sub_of_le hm).symm
    rw [hsplit, List.infPrefix_add, DFA.evalFrom_of_append, hN, hsink.evalFrom_eq]

/-- If `w` synchronizes `M` to a sink state `vWin` and occurs as a factor of an infinite stream `s`,
then `s` wins `M` from every starting state `v₀`. -/
theorem winsStream_of_isSynchronizingTo_of_isFactorOfInf {M : DFA α V} {vWin : V}
    (hsink : IsSink M vWin) {w : List α} (hw : IsSynchronizingTo M vWin w)
    {s : ℕ → α} (hfac : List.IsFactorOfInf w s) (v₀ : V) :
    WinsStream M vWin v₀ s := by
  rw [winsStream_iff_exists_of_isSink hsink]
  obtain ⟨i, hi⟩ := List.isFactorOfInf_iff.mp hfac
  refine ⟨i + w.length, ?_⟩
  rw [List.infPrefix_add, hi, DFA.evalFrom_of_append]
  exact isSynchronizingTo_iff.mp hw (M.evalFrom v₀ (List.infPrefix s i))

/-- Prepend a finite prefix `p : List α` (for instance, integer-part base-`b` digits before the
radix point) to an infinite stream `s : ℕ → α`. -/
def prependStream (p : List α) (s : ℕ → α) : ℕ → α :=
  fun n ↦ if h : n < p.length then p[n] else s (n - p.length)

/-- Definitional expansion of `prependStream`. -/
theorem prependStream_def (p : List α) (s : ℕ → α) :
    prependStream p s = fun n ↦ if h : n < p.length then p[n] else s (n - p.length) :=
  rfl

/-- Evaluation of `prependStream` at an index `n`. -/
@[simp]
theorem prependStream_apply (p : List α) (s : ℕ → α) (n : ℕ) :
    prependStream p s n = if h : n < p.length then p[n] else s (n - p.length) :=
  rfl

/-- Any factor of `s` remains a factor of `prependStream p s`. -/
theorem isFactorOfInf_prependStream {p w : List α} {s : ℕ → α}
    (hfac : List.IsFactorOfInf w s) :
    List.IsFactorOfInf w (prependStream p s) := by
  obtain ⟨i, hi⟩ := List.isFactorOfInf_iff.mp hfac
  refine List.isFactorOfInf_iff.mpr ⟨p.length + i, ?_⟩
  have hslice : List.infSlice (prependStream p s) (p.length + i) w.length =
      List.infSlice s i w.length := by
    refine List.ext_getElem (by simp [List.length_infSlice]) fun j hj1 hj2 ↦ ?_
    rw [List.getElem_infSlice, List.getElem_infSlice, prependStream_apply]
    have hnot : ¬ (p.length + i + j < p.length) := by omega
    simp only [hnot, ↓reduceDIte]
    congr 1
    omega
  exact hslice.trans hi

/-- A real number `x` *wins* a deterministic `b`-button game `M` with winning state `vWin` from
starting state `v₀` if its greedy base-`b` post-radix digit stream wins `M` from `v₀`. -/
def WinsFrom {b : ℕ} [NeZero b] (M : DFA (Fin b) V) (vWin v₀ : V) (x : ℝ) : Prop :=
  WinsStream M vWin v₀ (Real.digits (Int.fract x) b)

/-- Definitional expansion of `WinsFrom`. -/
theorem winsFrom_def {b : ℕ} [NeZero b] (M : DFA (Fin b) V) (vWin v₀ : V) (x : ℝ) :
    WinsFrom M vWin v₀ x = WinsStream M vWin v₀ (Real.digits (Int.fract x) b) :=
  rfl

/-- Characterization of `WinsFrom`. -/
@[grind =]
theorem winsFrom_iff {b : ℕ} [NeZero b] {M : DFA (Fin b) V} {vWin v₀ : V} {x : ℝ} :
    WinsFrom M vWin v₀ x ↔ WinsStream M vWin v₀ (Real.digits (Int.fract x) b) :=
  Iff.rfl

/-- When `vWin` is a sink state, `WinsFrom M vWin v₀ x` holds if and only if some finite
base-`b` prefix of `x` reaches `vWin`. -/
theorem winsFrom_iff_exists_of_isSink {b : ℕ} [NeZero b] {M : DFA (Fin b) V} {vWin : V}
    (hsink : IsSink M vWin) (v₀ : V) (x : ℝ) :
    WinsFrom M vWin v₀ x ↔
      ∃ N : ℕ, M.evalFrom v₀ (List.infPrefix (Real.digits (Int.fract x) b) N) = vWin :=
  winsStream_iff_exists_of_isSink hsink v₀ (Real.digits (Int.fract x) b)

/-- Every base-`b` disjunctive real number wins every finite win-reducible deterministic `b`-button
game from every starting state. -/
theorem disjunctiveInBase_wins {b : ℕ} [NeZero b] [Finite V] (M : DFA (Fin b) V) {vWin : V}
    (hwin : IsWinReducible M vWin) {x : ℝ} (hx : Real.IsDisjunctiveInBase b x) (v₀ : V) :
    WinsFrom M vWin v₀ x := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨W, hW, _⟩ := exists_synchronizing_word_le_sq M hwin
  have hfac : List.IsFactorOfInf W (Real.digits (Int.fract x) b) :=
    (Real.isDisjunctiveInBase_iff_isFactorOfInf.mp hx).2 W
  exact winsStream_of_isSynchronizingTo_of_isFactorOfInf hwin.isSink hW hfac v₀

/-- Prepending any finite initial prefix of button presses (such as integer-part base-`b` digits)
to the fractional digits of a base-`b` disjunctive real number still wins every finite
win-reducible deterministic game. -/
theorem disjunctiveInBase_wins_prepend {b : ℕ} [NeZero b] [Finite V] (M : DFA (Fin b) V)
    {vWin : V} (hwin : IsWinReducible M vWin) {x : ℝ} (hx : Real.IsDisjunctiveInBase b x)
    (p : List (Fin b)) (v₀ : V) :
    WinsStream M vWin v₀ (prependStream p (Real.digits (Int.fract x) b)) := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨W, hW, _⟩ := exists_synchronizing_word_le_sq M hwin
  have hfac : List.IsFactorOfInf W (Real.digits (Int.fract x) b) :=
    (Real.isDisjunctiveInBase_iff_isFactorOfInf.mp hx).2 W
  exact winsStream_of_isSynchronizingTo_of_isFactorOfInf hwin.isSink hW
    (isFactorOfInf_prependStream hfac) v₀

/-- Every absolutely disjunctive real number wins every finite win-reducible deterministic
`b`-button game (`b ≥ 2`) from every starting state. -/
theorem disjunctive_wins {b : ℕ} [NeZero b] (hb : 2 ≤ b) [Finite V] (M : DFA (Fin b) V) {vWin : V}
    (hwin : IsWinReducible M vWin) {x : ℝ} (hx : Real.IsDisjunctive x) (v₀ : V) :
    WinsFrom M vWin v₀ x :=
  disjunctiveInBase_wins M hwin (hx.isDisjunctiveInBase hb) v₀

/-- For any fixed finite win-reducible deterministic `b`-button game (`b ≥ 2`), Lebesgue almost
every real number wins the game from every starting state. -/
theorem ae_wins_deterministic_game {b : ℕ} [NeZero b] (hb : 2 ≤ b) [Finite V]
    (M : DFA (Fin b) V) {vWin : V} (hwin : IsWinReducible M vWin) :
    ∀ᵐ x : ℝ ∂MeasureTheory.volume, ∀ v₀ : V, WinsFrom M vWin v₀ x :=
  (Real.ae_isDisjunctiveInBase hb).mono fun _ hx v₀ ↦ disjunctiveInBase_wins M hwin hx v₀

universe u in
/-- Lebesgue almost every real number simultaneously wins every finite win-reducible deterministic
game (over any alphabet of size `b ≥ 2`) from every starting state. -/
theorem ae_wins_all_deterministic_games :
    ∀ᵐ x : ℝ ∂MeasureTheory.volume,
      ∀ (b : ℕ) [NeZero b], 2 ≤ b →
        ∀ (W : Type u) [Finite W] (M : DFA (Fin b) W) (vWin : W),
          IsWinReducible M vWin → ∀ v₀ : W, WinsFrom M vWin v₀ x :=
  Real.ae_isDisjunctive.mono fun _ hx _ _ hb _ _ M _ hwin v₀ ↦
    disjunctive_wins hb M hwin hx v₀

end DeterministicWinning

/-! ### Universal concatenation winning word -/

section UniversalWord

/-- Canonical enumeration of all `b ^ L` words of length `L` over the alphabet `Fin b`. -/
def allWordsOfLength (b : ℕ) : ℕ → List (List (Fin b))
  | 0 => [[]]
  | L + 1 => (List.finRange b).flatMap fun a ↦ (allWordsOfLength b L).map (a :: ·)

/-- Concatenation of all `b ^ L` words of length `L` over `Fin b`. -/
def universalWord (b L : ℕ) : List (Fin b) :=
  (allWordsOfLength b L).flatten

/-- Definitional expansion of `universalWord`. -/
theorem universalWord_def (b L : ℕ) :
    universalWord b L = (allWordsOfLength b L).flatten :=
  rfl

/-- There are exactly `b ^ L` words in `allWordsOfLength b L`. -/
@[simp]
theorem length_allWordsOfLength (b L : ℕ) :
    (allWordsOfLength b L).length = b ^ L := by
  induction L with
  | zero => simp [allWordsOfLength]
  | succ L ih =>
    simp [allWordsOfLength, List.length_flatMap, List.length_map, ih, pow_succ']

/-- A word belongs to `allWordsOfLength b L` if and only if its length equals `L`. -/
@[simp]
theorem mem_allWordsOfLength_iff {b L : ℕ} {w : List (Fin b)} :
    w ∈ allWordsOfLength b L ↔ w.length = L := by
  induction L generalizing w with
  | zero =>
    simp [allWordsOfLength]
  | succ L ih =>
    cases w with
    | nil =>
      simp [allWordsOfLength]
    | cons a u =>
      simp only [allWordsOfLength, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
        List.cons.injEq, List.length_cons, Nat.succ.injEq]
      constructor
      · rintro ⟨a', u', hu', rfl, rfl⟩
        exact ih.mp hu'
      · intro hlen
        exact ⟨a, u, ih.mpr hlen, rfl, rfl⟩

/-- The enumeration `allWordsOfLength b L` contains no duplicate words. -/
theorem nodup_allWordsOfLength (b L : ℕ) :
    (allWordsOfLength b L).Nodup := by
  induction L with
  | zero => simp [allWordsOfLength]
  | succ L ih =>
    simp only [allWordsOfLength]
    rw [List.nodup_flatMap]
    refine ⟨fun a _ ↦ ih.map (List.cons_injective (a := a)), ?_⟩
    refine (List.nodup_finRange b).imp fun hne w hw₁ hw₂ ↦ ?_
    simp only [List.mem_map] at hw₁ hw₂
    rcases hw₁ with ⟨u₁, _, rfl⟩
    rcases hw₂ with ⟨u₂, _, heq⟩
    exact hne (List.cons.inj heq).1.symm

/-- The universal concatenation word `universalWord b L` has length exactly `L * b ^ L`. -/
@[simp]
theorem length_universalWord (b L : ℕ) :
    (universalWord b L).length = L * b ^ L := by
  rw [universalWord_def, List.length_flatten]
  have hmap : (allWordsOfLength b L).map List.length =
      List.replicate (allWordsOfLength b L).length L := by
    refine List.eq_replicate_iff.mpr ⟨by simp, fun n hn ↦ ?_⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hn
    exact mem_allWordsOfLength_iff.mp hw
  rw [hmap, List.sum_replicate, length_allWordsOfLength, smul_eq_mul, mul_comm]

/-- Every word `w : List (Fin b)` of length `L` occurs as a contiguous factor of
`universalWord b L`. -/
theorem infix_universalWord {b L : ℕ} {w : List (Fin b)} (hw : w.length = L) :
    w <:+: universalWord b L := by
  have hmem : w ∈ allWordsOfLength b L := mem_allWordsOfLength_iff.mpr hw
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hmem
  refine ⟨l₁.flatten, l₂.flatten, ?_⟩
  rw [universalWord_def, hl, List.flatten_append, List.flatten_cons, List.append_assoc]

/-- Concatenating all `b ^ (|V|^2)` sequences of length `|V|^2` produces a single explicit word of
length `|V|^2 * b ^ (|V|^2)` that synchronizes every finite win-reducible `b`-button game to its
winning sink `vWin`. -/
theorem universalWord_synchronizes {b : ℕ} {V : Type*} [Fintype V] (M : DFA (Fin b) V) {vWin : V}
    (hwin : IsWinReducible M vWin) :
    IsSynchronizingTo M vWin (universalWord b (Fintype.card V ^ 2)) ∧
      (universalWord b (Fintype.card V ^ 2)).length =
        Fintype.card V ^ 2 * b ^ (Fintype.card V ^ 2) := by
  refine ⟨?_, length_universalWord b (Fintype.card V ^ 2)⟩
  rcases Nat.eq_zero_or_pos b with rfl | hbpos
  · refine isSynchronizingTo_iff.mpr fun v ↦ ?_
    obtain ⟨w, hw⟩ := hwin.exists_winning_word v
    cases w with
    | nil =>
      have hcard : 0 < Fintype.card V ^ 2 := by
        have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨vWin⟩
        positivity
      have huniv : universalWord 0 (Fintype.card V ^ 2) = [] := by
        rw [← List.length_eq_zero_iff, length_universalWord, zero_pow (Nat.ne_of_gt hcard),
          mul_zero]
      rw [huniv, DFA.evalFrom_nil]
      exact hw
    | cons a _ => exact Fin.elim0 a
  · obtain ⟨w, hw_sync, hw_len⟩ := exists_synchronizing_word_le_sq M hwin
    let pad : List (Fin b) := List.replicate (Fintype.card V ^ 2 - w.length) ⟨0, hbpos⟩
    have hsync' : IsSynchronizingTo M vWin (w ++ pad) :=
      hw_sync.append_right_of_isSink hwin.isSink pad
    have hlen' : (w ++ pad).length = Fintype.card V ^ 2 := by
      simp only [List.length_append, pad, List.length_replicate]
      omega
    exact hsync'.of_infix_of_isSink hwin.isSink (infix_universalWord hlen')

end UniversalWord

/-! ### Intended-domain non-vacuity and sharpness witnesses -/

section Witnesses

/-- A concrete 3-state, 2-button win-reducible deterministic game: button `1` advances `0 → 1 → 2`
while button `0` resets state `1` back to `0`, and state `2` is the unique winning sink. -/
def exampleGame : DFA (Fin 2) (Fin 3) where
  step v a :=
    match v.1, a.1 with
    | 0, 1 => 1
    | 1, 1 => 2
    | 2, _ => 2
    | _, _ => 0
  start := 0
  accept := {2}

/-- `exampleGame` is win-reducible to its winning sink state `2`. -/
theorem exampleGame_isWinReducible : IsWinReducible exampleGame 2 := by
  refine ⟨fun a ↦ ?_, fun v ↦ ?_⟩
  · fin_cases a <;> rfl
  · fin_cases v
    · exact ⟨[1, 1], rfl⟩
    · exact ⟨[1], rfl⟩
    · exact ⟨[], rfl⟩

/-- Non-degeneracy witness: states `0` and `1` of `exampleGame` are not sink states, and `[0, 1]`
does not synchronize `exampleGame` to `2`. -/
theorem exampleGame_nontrivial :
    ¬ IsSink exampleGame 0 ∧ ¬ IsSink exampleGame 1 ∧ ¬ IsSynchronizingTo exampleGame 2 [0, 1] := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := h 1
    revert h1
    decide
  · have h0 := h 0
    revert h0
    decide
  · have h2 := isSynchronizingTo_iff.mp h 0
    revert h2
    decide

/-- Joint intended-domain non-vacuity witness: there exists a disjunctive real number that wins
the nontrivial 3-state game `exampleGame` from every starting state. -/
theorem exists_disjunctive_wins_exampleGame :
    ∃ x : ℝ, Real.IsDisjunctive x ∧ ∀ v₀ : Fin 3, WinsFrom exampleGame 2 v₀ x := by
  obtain ⟨x, hx⟩ := Real.exists_isDisjunctive
  exact ⟨x, hx, disjunctive_wins le_rfl exampleGame exampleGame_isWinReducible hx⟩

/-- A 2-state, 2-button game with two distinct sink states (`0` hard-lock, `1` win), showing that
win-reducibility cannot be dropped. -/
def hardLockGame : DFA (Fin 2) (Fin 2) where
  step v _ := v
  start := 0
  accept := {1}

/-- From the hard-lock state `0`, no real number wins `hardLockGame` at state `1`. -/
theorem hardLockGame_not_wins (x : ℝ) : ¬ WinsFrom hardLockGame 1 0 x := by
  rintro ⟨N, hN⟩
  have hsink : IsSink hardLockGame 0 := fun _ ↦ rfl
  have h0 := hN N le_rfl
  rw [hsink.evalFrom_eq] at h0
  revert h0
  decide

end Witnesses

end Papers.arxiv_2512_23143

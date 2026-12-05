module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rob Burns, "Chung-Graham and Zeckendorf
   representations", arXiv:2502.18870, https://arxiv.org/abs/2502.18870. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_18870.Words
public import Mathlib.Computability.DFA
public import Mathlib.Computability.NFA
public import Mathlib.Computability.RegularExpressions

import Mathlib.Data.Fintype.Prod

/-!
# Regular-Language Combinators and Base Walnut Automata (`cgval`, `cgsplit`, `cg0`, `cgeq`)

This module develops regular-language closure lemmas for parallel tracks (suffix right quotients,
letter-by-letter preimages, equal-length existential track projections, Boolean combinations, and
word reversal) and formalizes the four basic Walnut automata and regular expressions from
Section 2 of Rob Burns, *Chung-Graham and Zeckendorf representations* (`arXiv:2502.18870`).

## Main declarations

* `Papers.arxiv_2502_18870.dfaPreimageAppend`,
  `Papers.arxiv_2502_18870.isRegular_preimage_append`,
  `Papers.arxiv_2502_18870.isRegular_comap`,
  `Papers.arxiv_2502_18870.dfaProjectFst`,
  `Papers.arxiv_2502_18870.isRegular_exists_snd`,
  `Papers.arxiv_2502_18870.isRegular_inter`,
  `Papers.arxiv_2502_18870.isRegular_reverse`,
  `Papers.arxiv_2502_18870.map_fst_zip_eq`,
  `Papers.arxiv_2502_18870.map_snd_zip_eq`: regular-language closure operations and parallel-track
  projection lemmas for first-order Walnut definitions.
* `Papers.arxiv_2502_18870.CGValState`, `Papers.arxiv_2502_18870.cgvalStep`,
  `Papers.arxiv_2502_18870.cgvalDFA`, `Papers.arxiv_2502_18870.mem_cgvalDFA_accepts_iff`,
  `Papers.arxiv_2502_18870.isRegular_isValidCGWordLanguage`: the 5-state `cgval` DFA recognizing
  valid Chung–Graham words.
* `Papers.arxiv_2502_18870.cgsplitRegEx`, `Papers.arxiv_2502_18870.cgSplitDFA`,
  `Papers.arxiv_2502_18870.mem_cgsplit_iff`,
  `Papers.arxiv_2502_18870.finWordEval_eq_add_of_mem_cgsplit`,
  `Papers.arxiv_2502_18870.isValidZeckWord_of_mem_cgsplit`,
  `Papers.arxiv_2502_18870.cgSplitLeft`, `Papers.arxiv_2502_18870.cgSplitRight`,
  `Papers.arxiv_2502_18870.zip_cgSplit_mem_cgsplit`: the `cgsplit` regular expression and DFA.
* `Papers.arxiv_2502_18870.cg0RegEx`, `Papers.arxiv_2502_18870.cg0DFA`,
  `Papers.arxiv_2502_18870.mem_cg0RegEx_iff`, `Papers.arxiv_2502_18870.isRegular_cg0Language`:
  double-zero padding language `cg0`.
* `Papers.arxiv_2502_18870.cgeqRegEx`, `Papers.arxiv_2502_18870.cgeqDFA`,
  `Papers.arxiv_2502_18870.mem_cgeqRegEx_iff`, `Papers.arxiv_2502_18870.isRegular_cgeqLanguage`:
  parallel ternary equality language `cgeq`.

## Source correspondence

* Section 2 (`\label{lsdcg}`, `cgval`): `CGValState`, `cgvalStep`, `cgvalDFA`,
  `mem_cgvalDFA_accepts_iff`, `isRegular_isValidCGWordLanguage`.
* Section 2 (`cgsplit`): `cgsplitRegEx`, `cgSplitDFA`, `mem_cgsplit_iff`,
  `isRegular_cgsplitLanguage`, `finWordEval_eq_add_of_mem_cgsplit`,
  `isValidZeckWord_of_mem_cgsplit`, `cgSplitLeft`, `cgSplitRight`, `zip_cgSplit_mem_cgsplit`.
* Section 2 (`cg0`, `cgeq`): `cg0RegEx`, `cg0DFA`, `mem_cg0RegEx_iff`, `isRegular_cg0Language`,
  `cgeqRegEx`, `cgeqDFA`, `mem_cgeqRegEx_iff`, `isRegular_cgeqLanguage`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_18870

open scoped Computability

private lemma fin3_cases (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  rcases a with ⟨_ | _ | _ | n, ha⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

/-! ### Regular-language combinators for parallel Walnut relations -/

/-- Given `M : DFA α σ` and a fixed suffix `s : List α`, `dfaPreimageAppend M s` is the DFA on `σ`
accepting `{ w | w ++ s ∈ M.accepts }`. -/
def dfaPreimageAppend {α σ : Type*} (M : DFA α σ) (s : List α) : DFA α σ where
  step := M.step
  start := M.start
  accept := { q | M.evalFrom q s ∈ M.accept }

/-- Definitional unfolding of `dfaPreimageAppend`. -/
theorem dfaPreimageAppend_def {α σ : Type*} (M : DFA α σ) (s : List α) :
    dfaPreimageAppend M s = ⟨M.step, M.start, { q | M.evalFrom q s ∈ M.accept }⟩ := rfl

@[simp, grind =]
theorem accepts_dfaPreimageAppend {α σ : Type*} (M : DFA α σ) (s : List α) :
    (dfaPreimageAppend M s).accepts = { w | w ++ s ∈ M.accepts } := by
  ext w
  simp only [DFA.mem_accepts, DFA.eval, dfaPreimageAppend, DFA.evalFrom_of_append]
  rfl

/-- Regular languages are closed under right quotient by a fixed suffix `s`. -/
theorem isRegular_preimage_append {α : Type*} {L : Language α} (hL : L.IsRegular) (s : List α) :
    Language.IsRegular { w : List α | w ++ s ∈ L } := by
  obtain ⟨σ, hfin, M, rfl⟩ := hL
  exact ⟨σ, hfin, dfaPreimageAppend M s, accepts_dfaPreimageAppend M s⟩

/-- Regular languages are closed under preimages along letter-by-letter maps `List.map f`. -/
theorem isRegular_comap {α β : Type*} (f : α → β) {L : Language β} (hL : L.IsRegular) :
    Language.IsRegular ((List.map f) ⁻¹' L) := by
  obtain ⟨σ, hfin, M, rfl⟩ := hL
  exact ⟨σ, hfin, M.comap f, M.accepts_comap f⟩

/-- Nondeterministic projection of a product-alphabet `DFA (α × β) σ` onto its first coordinate `α`,
stepping from `q` on `a` to `{ q' | ∃ b : β, M.step q (a, b) = q' }`. -/
def dfaProjectFst {α β σ : Type*} (M : DFA (α × β) σ) : NFA α σ where
  step q a := { q' | ∃ b : β, M.step q (a, b) = q' }
  start := {M.start}
  accept := M.accept

private lemma mem_evalFrom_dfaProjectFst_iff {α β σ : Type*} (M : DFA (α × β) σ) (S : Set σ)
    (u : List α) (q' : σ) :
    q' ∈ (dfaProjectFst M).evalFrom S u ↔
      ∃ q ∈ S, ∃ v : List β, u.length = v.length ∧ M.evalFrom q (List.zip u v) = q' := by
  induction u generalizing S with
  | nil =>
    simp only [NFA.evalFrom_nil, List.length_nil]
    refine ⟨fun hq' ↦ ⟨q', hq', [], rfl, rfl⟩, fun ⟨q, hq, v, hv, heval⟩ ↦ ?_⟩
    obtain rfl : v = [] := List.eq_nil_of_length_eq_zero hv.symm
    simpa using heval ▸ hq
  | cons a u ih =>
    rw [NFA.evalFrom_cons, ih]
    constructor
    · rintro ⟨q₁, hq₁, v, huv, heval⟩
      obtain ⟨q, hq, b, rfl⟩ := NFA.mem_stepSet.mp hq₁
      exact ⟨q, hq, b :: v, by simp [huv], by simpa using heval⟩
    · rintro ⟨q, hq, _ | ⟨b, v⟩, huv, heval⟩
      · simp at huv
      · simp only [List.length_cons, Nat.add_right_cancel_iff] at huv
        exact ⟨M.step q (a, b), NFA.mem_stepSet.mpr ⟨q, hq, b, rfl⟩, v, huv, by simpa using heval⟩

/-- `dfaProjectFst M` accepts `u` if and only if there exists `v : List β` of the same length such
that `List.zip u v` is accepted by `M`. -/
@[simp, grind =]
theorem mem_accepts_dfaProjectFst_iff {α β σ : Type*} (M : DFA (α × β) σ) (u : List α) :
    u ∈ (dfaProjectFst M).accepts ↔
      ∃ v : List β, u.length = v.length ∧ List.zip u v ∈ M.accepts := by
  rw [NFA.mem_accepts]
  constructor
  · rintro ⟨q', hq', heval⟩
    change q' ∈ (dfaProjectFst M).evalFrom {M.start} u at heval
    obtain ⟨q, hstart, v, huv, rfl⟩ := (mem_evalFrom_dfaProjectFst_iff M {M.start} u q').mp heval
    rw [Set.mem_singleton_iff] at hstart
    subst hstart
    exact ⟨v, huv, hq'⟩
  · rintro ⟨v, huv, hv⟩
    refine ⟨M.eval (List.zip u v), hv, ?_⟩
    change M.eval (List.zip u v) ∈ (dfaProjectFst M).evalFrom {M.start} u
    exact (mem_evalFrom_dfaProjectFst_iff M {M.start} u _).mpr ⟨M.start, rfl, v, huv, rfl⟩

/-- Regular languages over a product alphabet `α × β` are closed under existential projection of an
equal-length second track. -/
theorem isRegular_exists_snd {α β : Type*} {L : Language (α × β)} (hL : L.IsRegular) :
    Language.IsRegular { u : List α | ∃ v : List β, u.length = v.length ∧ List.zip u v ∈ L } := by
  classical
  obtain ⟨σ, _, M, rfl⟩ := hL
  refine ⟨Set σ, inferInstance, (dfaProjectFst M).toDFA, ?_⟩
  ext u
  rw [NFA.toDFA_correct, mem_accepts_dfaProjectFst_iff]
  rfl

/-- Intersection of two regular languages is regular. -/
theorem isRegular_inter {α : Type*} {L₁ L₂ : Language α} (h₁ : L₁.IsRegular)
    (h₂ : L₂.IsRegular) : Language.IsRegular { w : List α | w ∈ L₁ ∧ w ∈ L₂ } := by
  classical
  have heq : { w : List α | w ∈ L₁ ∧ w ∈ L₂ } = (L₁ᶜ + L₂ᶜ)ᶜ := by
    ext w; simp; rfl
  rw [heq]
  exact (h₁.compl.add h₂.compl).compl

private def dfaReverse {α σ : Type*} (M : DFA α σ) : NFA α σ where
  step q' a := { q | M.step q a = q' }
  start := M.accept
  accept := {M.start}

private lemma mem_evalFrom_dfaReverse_iff {α σ : Type*} (M : DFA α σ) (S : Set σ)
    (w : List α) (q : σ) :
    q ∈ (dfaReverse M).evalFrom S w ↔ M.evalFrom q w.reverse ∈ S := by
  induction w generalizing S with
  | nil => simp [NFA.evalFrom_nil, DFA.evalFrom_nil]
  | cons a w ih =>
    rw [NFA.evalFrom_cons, ih, List.reverse_cons, DFA.evalFrom_of_append, DFA.evalFrom_singleton]
    simp [dfaReverse, NFA.mem_stepSet]

/-- Reversal `{ w | w.reverse ∈ L }` of a regular language `L` is regular. -/
theorem isRegular_reverse {α : Type*} {L : Language α} (hL : L.IsRegular) :
    Language.IsRegular { w : List α | w.reverse ∈ L } := by
  classical
  obtain ⟨σ, _, M, rfl⟩ := hL
  refine ⟨Set σ, inferInstance, (dfaReverse M).toDFA, ?_⟩
  ext w
  rw [NFA.toDFA_correct]
  change (∃ q ∈ ({M.start} : Set σ), q ∈ (dfaReverse M).evalFrom M.accept w) ↔
    w.reverse ∈ M.accepts
  simp [mem_evalFrom_dfaReverse_iff, DFA.mem_accepts, DFA.eval]

/-- Every universal language `Set.univ` is regular. -/
theorem isRegular_univ {α : Type*} : Language.IsRegular (Set.univ : Language α) := by
  refine ⟨Unit, inferInstance, ⟨fun _ _ ↦ (), (), Set.univ⟩, ?_⟩
  ext w; rfl

/-- Helper lemma: `List.zip u v` maps back to `u` when `u.length = v.length`. -/
theorem map_fst_zip_eq {α β : Type*} {u : List α} {v : List β} (h : u.length = v.length) :
    (List.zip u v).map Prod.fst = u := by rw [List.map_fst_zip]; simp [h]

/-- Helper lemma: `List.zip u v` maps back to `v` when `u.length = v.length`. -/
theorem map_snd_zip_eq {α β : Type*} {u : List α} {v : List β} (h : u.length = v.length) :
    (List.zip u v).map Prod.snd = v := by rw [List.map_snd_zip]; simp [h]

/-! ### The `cgval` automaton (Figure `\ref{lsdcg}`) -/

/-- State space of the 5-state DFA `cgval` recognizing valid Chung–Graham words in LSD-first
order. -/
inductive CGValState
  /-- Next index is even and every earlier even-indexed `2` has been followed by an even `0`. -/
  | evenClosed
  /-- Next index is even and there is an unclosed earlier even-indexed `2`. -/
  | evenUnclosed
  /-- Next index is odd and every earlier even-indexed `2` has been followed by an even `0`. -/
  | oddClosed
  /-- Next index is odd and there is an unclosed earlier even-indexed `2`. -/
  | oddUnclosed
  /-- Rejecting sink state entered after an odd-index nonzero digit or an unseparated second `2`. -/
  | dead
  deriving DecidableEq

/-- Explicit finite enumeration of `CGValState`. -/
instance instFintypeCGValState : Fintype CGValState where
  elems := {.evenClosed, .evenUnclosed, .oddClosed, .oddUnclosed, .dead}
  complete q := by cases q <;> simp

/-- Transition function of `cgvalDFA`. -/
def cgvalStep : CGValState → Fin 3 → CGValState
  | .evenClosed, 0 => .oddClosed
  | .evenClosed, 1 => .oddClosed
  | .evenClosed, 2 => .oddUnclosed
  | .evenUnclosed, 0 => .oddClosed
  | .evenUnclosed, 1 => .oddUnclosed
  | .evenUnclosed, 2 => .dead
  | .oddClosed, 0 => .evenClosed
  | .oddClosed, _ => .dead
  | .oddUnclosed, 0 => .evenUnclosed
  | .oddUnclosed, _ => .dead
  | .dead, _ => .dead

/-- The 5-state DFA `cgval` recognizing valid Chung–Graham words over `Fin 3`. -/
def cgvalDFA : DFA (Fin 3) CGValState where
  step := cgvalStep
  start := .evenClosed
  accept := { q | q ≠ .dead }

/-- Definitional unfolding of `cgvalDFA`. -/
theorem cgvalDFA_def : cgvalDFA = ⟨cgvalStep, .evenClosed, { q | q ≠ .dead }⟩ := rfl

private def hasUnclosedTwoWord (w : List (Fin 3)) : Prop :=
  ∃ i, ∃ hi : i < w.length, Even i ∧ w[i] = 2 ∧
    ∀ k, (hk : k < w.length) → Even k → i < k → w[k] ≠ 0

private lemma isValidCGWord_of_append_singleton {w : List (Fin 3)} {a : Fin 3}
    (h : IsValidCGWord (w ++ [a])) : IsValidCGWord w := by
  refine ⟨fun i hi hodd ↦ ?_, fun i j hi hj hi_ev hj_ev hwi hwj hij ↦ ?_⟩
  · have h0 := h.1 i (by simp; omega) hodd
    rwa [List.getElem_append_left hi] at h0
  · obtain ⟨k, _, hk_ev, hik, hkj, hwk⟩ := h.2 i j (by simp; omega) (by simp; omega) hi_ev hj_ev
      (by rwa [List.getElem_append_left hi]) (by rwa [List.getElem_append_left hj]) hij
    have hk : k < w.length := lt_trans hkj hj
    exact ⟨k, hk, hk_ev, hik, hkj, by rwa [List.getElem_append_left hk] at hwk⟩

private lemma isValidCGWord_append_one_of_even {w : List (Fin 3)} (hw : IsValidCGWord w)
    (hev : Even w.length) : IsValidCGWord (w ++ [1]) := by
  refine ⟨fun i hi hi_odd ↦ ?_, fun i j _ hj hi_ev hj_ev hwi hwj hij ↦ ?_⟩
  · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by simpa using hi)) with hlt | rfl
    · rw [List.getElem_append_left hlt]; exact hw.1 i hlt hi_odd
    · exact False.elim ((Nat.not_odd_iff_even.mpr hev) hi_odd)
  · have hj_lt : j < w.length := by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by simpa using hj)) with hlt | rfl
      · exact hlt
      · simp at hwj
    have hi_lt : i < w.length := lt_trans hij hj_lt
    rw [List.getElem_append_left hi_lt] at hwi
    rw [List.getElem_append_left hj_lt] at hwj
    obtain ⟨k, hk, hk_ev, hik, hkj, hwk⟩ := hw.2 i j hi_lt hj_lt hi_ev hj_ev hwi hwj hij
    exact ⟨k, by simp; omega, hk_ev, hik, hkj, by simpa [List.getElem_append_left hk]⟩

private lemma hasUnclosedTwoWord_append_one_iff {w : List (Fin 3)} :
    hasUnclosedTwoWord (w ++ [1]) ↔ hasUnclosedTwoWord w := by
  constructor
  · rintro ⟨i, hi, hi_ev, hwi, hnone⟩
    have hi_lt : i < w.length := by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by simpa using hi)) with hlt | rfl
      · exact hlt
      · simp at hwi
    rw [List.getElem_append_left hi_lt] at hwi
    refine ⟨i, hi_lt, hi_ev, hwi, fun k hk hk_ev hik ↦ ?_⟩
    have hne := hnone k (by simp; omega) hk_ev hik
    rwa [List.getElem_append_left hk] at hne
  · rintro ⟨i, hi, hi_ev, hwi, hnone⟩
    refine ⟨i, by simp; omega, hi_ev, by simpa [List.getElem_append_left hi],
      fun k hk hk_ev hik ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by simpa using hk)) with hlt | rfl
    · simpa [List.getElem_append_left hlt] using hnone k hlt hk_ev hik
    · simp

private lemma not_hasUnclosedTwoWord_append_zero_of_even {w : List (Fin 3)}
    (hev : Even w.length) : ¬ hasUnclosedTwoWord (w ++ [0]) := by
  rintro ⟨i, hi, _, hwi, hnone⟩
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by simpa using hi)) with hlt | rfl
  · exact hnone w.length (by simp) hev hlt (by simp)
  · simp at hwi

private lemma hasUnclosedTwoWord_append_zero_iff_of_odd {w : List (Fin 3)} (hodd : Odd w.length) :
    hasUnclosedTwoWord (w ++ [0]) ↔ hasUnclosedTwoWord w := by
  constructor
  · rintro ⟨i, hi, hi_ev, hwi, hnone⟩
    have hi_lt : i < w.length := by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by simpa using hi)) with hlt | rfl
      · exact hlt
      · exact False.elim ((Nat.not_odd_iff_even.mpr hi_ev) hodd)
    rw [List.getElem_append_left hi_lt] at hwi
    refine ⟨i, hi_lt, hi_ev, hwi, fun k hk hk_ev hik ↦ ?_⟩
    have hne := hnone k (by simp; omega) hk_ev hik
    rwa [List.getElem_append_left hk] at hne
  · rintro ⟨i, hi, hi_ev, hwi, hnone⟩
    refine ⟨i, by simp; omega, hi_ev, by simpa [List.getElem_append_left hi],
      fun k hk hk_ev hik ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by simpa using hk)) with hlt | rfl
    · simpa [List.getElem_append_left hlt] using hnone k hlt hk_ev hik
    · exact False.elim ((Nat.not_odd_iff_even.mpr hk_ev) hodd)

private lemma not_isValidCGWord_append_of_odd_ne_zero {w : List (Fin 3)} {a : Fin 3}
    (hodd : Odd w.length) (ha : a ≠ 0) : ¬ IsValidCGWord (w ++ [a]) := fun hvalid ↦ by
  have h0 := hvalid.1 w.length (by simp) hodd; simp [ha] at h0

private lemma odd_length_append_singleton {α : Type*} {w : List α} (hev : Even w.length) (a : α) :
    Odd (w ++ [a]).length := by simpa using hev.add_one

private lemma even_length_append_singleton {α : Type*} {w : List α} (hodd : Odd w.length) (a : α) :
    Even (w ++ [a]).length := by
  rcases hodd with ⟨r, hr⟩
  exact ⟨r + 1, by simp [hr]; omega⟩

private lemma cgvalDFA_eval_spec (w : List (Fin 3)) :
    (¬ IsValidCGWord w ∧ cgvalDFA.eval w = .dead) ∨
      (IsValidCGWord w ∧
        ((Even w.length ∧ ¬ hasUnclosedTwoWord w ∧ cgvalDFA.eval w = .evenClosed) ∨
          (Even w.length ∧ hasUnclosedTwoWord w ∧ cgvalDFA.eval w = .evenUnclosed) ∨
          (Odd w.length ∧ ¬ hasUnclosedTwoWord w ∧ cgvalDFA.eval w = .oddClosed) ∨
          (Odd w.length ∧ hasUnclosedTwoWord w ∧ cgvalDFA.eval w = .oddUnclosed))) := by
  induction w using List.reverseRecOn with
  | nil => exact Or.inr ⟨isValidCGWord_nil, Or.inl ⟨⟨0, rfl⟩, fun ⟨_, hi, _⟩ ↦ by simp at hi, rfl⟩⟩
  | append_singleton w a ih =>
    have heval : cgvalDFA.eval (w ++ [a]) = cgvalStep (cgvalDFA.eval w) a :=
      DFA.eval_append_singleton cgvalDFA w a
    rcases ih with ⟨hbad, hdead⟩ | ⟨hw, hstate⟩
    · exact Or.inl ⟨fun h ↦ hbad (isValidCGWord_of_append_singleton h), by rw [heval, hdead]; rfl⟩
    · rcases hstate with ⟨hev, hno, hq⟩ | ⟨hev, huncl, hq⟩ | ⟨hodd, hno, hq⟩ | ⟨hodd, huncl, hq⟩
      · rcases fin3_cases a with rfl | rfl | rfl
        · exact Or.inr ⟨(isValidCGWord_append_zero w).mpr hw, Or.inr (Or.inr (Or.inl
            ⟨odd_length_append_singleton hev 0, not_hasUnclosedTwoWord_append_zero_of_even hev,
              by rw [heval, hq]; rfl⟩))⟩
        · exact Or.inr ⟨isValidCGWord_append_one_of_even hw hev, Or.inr (Or.inr (Or.inl
            ⟨odd_length_append_singleton hev 1, mt hasUnclosedTwoWord_append_one_iff.mp hno,
              by rw [heval, hq]; rfl⟩))⟩
        · have hw2 : IsValidCGWord (w ++ [2]) := by
            refine ⟨fun i hi hi_odd ↦ ?_, fun i j _ hj hi_ev hj_ev hwi hwj hij ↦ ?_⟩
            · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by simpa using hi)) with hlt | rfl
              · rw [List.getElem_append_left hlt]; exact hw.1 i hlt hi_odd
              · exact False.elim ((Nat.not_odd_iff_even.mpr hev) hi_odd)
            · have hi_lt : i < w.length := by simp at hj; omega
              rw [List.getElem_append_left hi_lt] at hwi
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by simpa using hj)) with hj_lt | rfl
              · rw [List.getElem_append_left hj_lt] at hwj
                obtain ⟨k, hk, hk_ev, hik, hkj, hwk⟩ :=
                  hw.2 i j hi_lt hj_lt hi_ev hj_ev hwi hwj hij
                exact ⟨k, by simp; omega, hk_ev, hik, hkj, by simpa [List.getElem_append_left hk]⟩
              · by_contra! hzero
                exact hno ⟨i, hi_lt, hi_ev, hwi, fun k hk hk_ev hik hwk0 ↦
                  hzero k (by simp; omega) hk_ev hik hk (by simpa [List.getElem_append_left hk])⟩
          have huncl2 : hasUnclosedTwoWord (w ++ [2]) :=
            ⟨w.length, by simp, hev, by simp, fun k hk _ hik ↦ by simp at hk; omega⟩
          exact Or.inr ⟨hw2, Or.inr (Or.inr (Or.inr
            ⟨odd_length_append_singleton hev 2, huncl2, by rw [heval, hq]; rfl⟩))⟩
      · rcases fin3_cases a with rfl | rfl | rfl
        · exact Or.inr ⟨(isValidCGWord_append_zero w).mpr hw, Or.inr (Or.inr (Or.inl
            ⟨odd_length_append_singleton hev 0, not_hasUnclosedTwoWord_append_zero_of_even hev,
              by rw [heval, hq]; rfl⟩))⟩
        · exact Or.inr ⟨isValidCGWord_append_one_of_even hw hev, Or.inr (Or.inr (Or.inr
            ⟨odd_length_append_singleton hev 1, hasUnclosedTwoWord_append_one_iff.mpr huncl,
              by rw [heval, hq]; rfl⟩))⟩
        · refine Or.inl ⟨fun hvalid ↦ ?_, by rw [heval, hq]; rfl⟩
          obtain ⟨i, hi, hi_ev, hwi, hnone⟩ := huncl
          obtain ⟨k, _, hk_ev, hik, hkj, hwk⟩ := hvalid.2 i w.length (by simp; omega) (by simp)
            hi_ev hev (by simpa [List.getElem_append_left hi]) (by simp) hi
          exact hnone k hkj hk_ev hik (by rwa [List.getElem_append_left hkj] at hwk)
      · rcases fin3_cases a with rfl | rfl | rfl
        · exact Or.inr ⟨(isValidCGWord_append_zero w).mpr hw, Or.inl
            ⟨even_length_append_singleton hodd 0,
              mt (hasUnclosedTwoWord_append_zero_iff_of_odd hodd).mp hno,
              by rw [heval, hq]; rfl⟩⟩
        · exact Or.inl ⟨not_isValidCGWord_append_of_odd_ne_zero hodd (by decide),
            by rw [heval, hq]; rfl⟩
        · exact Or.inl ⟨not_isValidCGWord_append_of_odd_ne_zero hodd (by decide),
            by rw [heval, hq]; rfl⟩
      · rcases fin3_cases a with rfl | rfl | rfl
        · exact Or.inr ⟨(isValidCGWord_append_zero w).mpr hw, Or.inr (Or.inl
            ⟨even_length_append_singleton hodd 0,
              (hasUnclosedTwoWord_append_zero_iff_of_odd hodd).mpr huncl,
              by rw [heval, hq]; rfl⟩)⟩
        · exact Or.inl ⟨not_isValidCGWord_append_of_odd_ne_zero hodd (by decide),
            by rw [heval, hq]; rfl⟩
        · exact Or.inl ⟨not_isValidCGWord_append_of_odd_ne_zero hodd (by decide),
            by rw [heval, hq]; rfl⟩

/-- `cgvalDFA` accepts `w` if and only if `w` is a valid Chung–Graham word. -/
@[simp, grind =]
theorem mem_cgvalDFA_accepts_iff (w : List (Fin 3)) :
    w ∈ cgvalDFA.accepts ↔ IsValidCGWord w := by
  rw [DFA.mem_accepts]
  change cgvalDFA.eval w ≠ .dead ↔ IsValidCGWord w
  rcases cgvalDFA_eval_spec w with ⟨hbad, hdead⟩ | ⟨hw, hcases⟩
  · simp [hdead, hbad]
  · rcases hcases with ⟨_, _, hq⟩ | ⟨_, _, hq⟩ | ⟨_, _, hq⟩ | ⟨_, _, hq⟩ <;> simp [hq, hw]

/-- Decidability of `IsValidCGWord` induced by `cgvalDFA`. -/
instance instDecidablePredIsValidCGWord : DecidablePred IsValidCGWord :=
  fun w ↦ decidable_of_iff (cgvalDFA.eval w ≠ .dead) (mem_cgvalDFA_accepts_iff w)

/-- The language of valid Chung–Graham words over `Fin 3` is regular. -/
theorem isRegular_isValidCGWordLanguage :
    Language.IsRegular { w : List (Fin 3) | IsValidCGWord w } :=
  ⟨CGValState, inferInstance, cgvalDFA, Language.ext mem_cgvalDFA_accepts_iff⟩

/-! ### `cgsplit`, `cg0`, and `cgeq` regular expressions and automata -/

@[simp]
private lemma mem_singleton_language {α : Type*} {x y : List α} :
    x ∈ ({y} : Language α) ↔ x = y :=
  Set.mem_singleton_iff

private lemma flatten_map_singleton {α : Type*} (w : List α) :
    (w.map (fun a ↦ [a])).flatten = w := by
  induction w with
  | nil => rfl
  | cons a u ih => simpa using ih

private lemma mem_kstar_of_singletons {α : Type*} {S : Language α} {P : α → Prop}
    (hS : ∀ x, x ∈ S ↔ ∃ a, P a ∧ x = [a]) (w : List α) :
    w ∈ S∗ ↔ ∀ a ∈ w, P a := by
  rw [Language.mem_kstar]
  constructor
  · rintro ⟨L, rfl, hL⟩ a ha
    obtain ⟨y, hyL, hay⟩ := List.mem_flatten.mp ha
    obtain ⟨b, hb, rfl⟩ := (hS y).mp (hL y hyL)
    rwa [List.mem_singleton.mp hay]
  · intro hw
    refine ⟨w.map (fun a ↦ [a]), (flatten_map_singleton w).symm, fun y hy ↦ ?_⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
    exact (hS [a]).mpr ⟨a, hw a ha, rfl⟩

private def predAllDFA {α : Type*} (p : α → Bool) : DFA α Bool where
  step b a := b && p a
  start := true
  accept := {true}

private lemma predAllDFA_evalFrom {α : Type*} (p : α → Bool) (b : Bool) (w : List α) :
    (predAllDFA p).evalFrom b w = true ↔ b = true ∧ ∀ a ∈ w, p a = true := by
  induction w generalizing b with
  | nil => simp
  | cons a w ih =>
    rw [DFA.evalFrom_cons, ih]
    cases b <;> cases hpa : p a <;> simp [predAllDFA, hpa]

/-- Regular expression `([0,0,0]|[1,0,1]|[2,1,1])*` splitting a Chung–Graham ternary word into two
binary Fibonacci words. -/
def cgsplitRegEx : RegularExpression (Fin 3 × Fin 2 × Fin 2) :=
  (RegularExpression.char ((0, 0, 0) : Fin 3 × Fin 2 × Fin 2) +
    RegularExpression.char ((1, 0, 1) : Fin 3 × Fin 2 × Fin 2) +
    RegularExpression.char ((2, 1, 1) : Fin 3 × Fin 2 × Fin 2)).star

/-- Definitional unfolding of `cgsplitRegEx`. -/
theorem cgsplitRegEx_def :
    cgsplitRegEx =
      (RegularExpression.char ((0, 0, 0) : Fin 3 × Fin 2 × Fin 2) +
        RegularExpression.char ((1, 0, 1) : Fin 3 × Fin 2 × Fin 2) +
        RegularExpression.char ((2, 1, 1) : Fin 3 × Fin 2 × Fin 2)).star := rfl

/-- Two-state `Bool` DFA recognizing `cgsplitRegEx.matches'`. -/
def cgSplitDFA : DFA (Fin 3 × Fin 2 × Fin 2) Bool where
  step b t := b && decide (t = (0, 0, 0) ∨ t = (1, 0, 1) ∨ t = (2, 1, 1))
  start := true
  accept := {true}

/-- Characterization of words matching `cgsplitRegEx`. -/
@[simp, grind =]
theorem mem_cgsplit_iff (w : List (Fin 3 × Fin 2 × Fin 2)) :
    w ∈ cgsplitRegEx.matches' ↔
      ∀ t ∈ w, t = (0, 0, 0) ∨ t = (1, 0, 1) ∨ t = (2, 1, 1) := by
  rw [cgsplitRegEx_def, RegularExpression.matches'_star]
  refine mem_kstar_of_singletons (fun x ↦ ?_) w
  simp only [RegularExpression.matches'_add, RegularExpression.matches'_char, Language.mem_add,
    mem_singleton_language]
  refine ⟨?_, fun ⟨a, h, hx⟩ ↦ by rcases h with rfl | rfl | rfl <;> simp [hx]⟩
  rintro ((rfl | rfl) | rfl)
  · exact ⟨(0, 0, 0), Or.inl rfl, rfl⟩
  · exact ⟨(1, 0, 1), Or.inr (Or.inl rfl), rfl⟩
  · exact ⟨(2, 1, 1), Or.inr (Or.inr rfl), rfl⟩

/-- `cgSplitDFA` accepts the exact language matched by `cgsplitRegEx`. -/
@[simp, grind =]
theorem cgSplitDFA_accepts_eq_matches : cgSplitDFA.accepts = cgsplitRegEx.matches' := by
  ext w
  rw [mem_cgsplit_iff, DFA.mem_accepts]
  change (predAllDFA (fun t : Fin 3 × Fin 2 × Fin 2 ↦
    decide (t = (0, 0, 0) ∨ t = (1, 0, 1) ∨ t = (2, 1, 1)))).evalFrom true w = true ↔ _
  rw [predAllDFA_evalFrom]; simp

/-- The language of `cgsplitRegEx` is regular. -/
theorem isRegular_cgsplitLanguage : Language.IsRegular cgsplitRegEx.matches' :=
  ⟨Bool, inferInstance, cgSplitDFA, cgSplitDFA_accepts_eq_matches⟩

private lemma finWordEvalFrom_map_cgsplit (offset : ℕ) {t : List (Fin 3 × Fin 2 × Fin 2)}
    (ht : ∀ x ∈ t, x = (0, 0, 0) ∨ x = (1, 0, 1) ∨ x = (2, 1, 1)) :
    finWordEvalFrom offset (t.map Prod.fst) =
      finWordEvalFrom offset (t.map (fun x ↦ x.2.1)) +
        finWordEvalFrom offset (t.map (fun x ↦ x.2.2)) := by
  induction t generalizing offset with
  | nil => simp
  | cons x t ih =>
    have hx := ht x List.mem_cons_self
    simp only [List.map_cons, finWordEvalFrom_cons,
      ih (offset + 1) (fun y hy ↦ ht y (List.mem_cons_of_mem x hy))]
    rcases hx with rfl | rfl | rfl <;>
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, one_mul] <;> omega

/-- If `(u, v, w)` matches `cgsplitRegEx` on equal-length words, then `finWordEval u` equals
`finWordEval v + finWordEval w`. -/
theorem finWordEval_eq_add_of_mem_cgsplit {u : List (Fin 3)} {v w : List (Fin 2)}
    (huv : u.length = v.length) (huw : u.length = w.length)
    (h : List.zip u (List.zip v w) ∈ cgsplitRegEx.matches') :
    finWordEval u = finWordEval v + finWordEval w := by
  have hp : u.length = (List.zip v w).length := by simp [← huv, ← huw]
  have hu_eq : (List.zip u (List.zip v w)).map Prod.fst = u := map_fst_zip_eq hp
  have hvw_eq : (List.zip u (List.zip v w)).map Prod.snd = List.zip v w := map_snd_zip_eq hp
  have hv_eq : (List.zip u (List.zip v w)).map (fun x ↦ x.2.1) = v := by
    change (List.zip u (List.zip v w)).map (Prod.fst ∘ Prod.snd) = v
    rw [← List.map_map, hvw_eq]; exact map_fst_zip_eq (huv.symm.trans huw)
  have hw_eq : (List.zip u (List.zip v w)).map (fun x ↦ x.2.2) = w := by
    change (List.zip u (List.zip v w)).map (Prod.snd ∘ Prod.snd) = w
    rw [← List.map_map, hvw_eq]; exact map_snd_zip_eq (huv.symm.trans huw)
  simpa only [finWordEval_def, hu_eq, hv_eq, hw_eq] using
    finWordEvalFrom_map_cgsplit 0 ((mem_cgsplit_iff _).mp h)

/-- If `u` is a valid Chung–Graham word and `(u, v, w)` matches `cgsplitRegEx` on equal-length
words, then both `v` and `w` are valid Zeckendorf words. -/
theorem isValidZeckWord_of_mem_cgsplit {u : List (Fin 3)} {v w : List (Fin 2)}
    (huv : u.length = v.length) (huw : u.length = w.length)
    (h : List.zip u (List.zip v w) ∈ cgsplitRegEx.matches') (hu : IsValidCGWord u) :
    IsValidZeckWord v ∧ IsValidZeckWord w := by
  rw [mem_cgsplit_iff] at h
  have hodd_zero : ∀ k, (hku : k < u.length) → Odd k →
      v[k]'(huv ▸ hku) = 0 ∧ w[k]'(huw ▸ hku) = 0 := by
    intro k hku hodd
    have huk : u[k] = 0 := hu.1 k hku hodd
    have hlen : k < (List.zip u (List.zip v w)).length := by simp [← huv, ← huw, hku]
    have hmem : (u[k], (v[k]'(huv ▸ hku), w[k]'(huw ▸ hku))) ∈ List.zip u (List.zip v w) := by
      simpa [List.getElem_zip] using List.getElem_mem hlen
    rcases h _ hmem with ht | ht | ht
    · simp only [Prod.mk.injEq] at ht; exact ht.2
    · simp [huk] at ht
    · simp [huk] at ht
  refine ⟨fun i hi ⟨hvi, hvi1⟩ ↦ ?_, fun i hi ⟨hwi, hwi1⟩ ↦ ?_⟩
  · rcases Nat.even_or_odd i with hev | hodd
    · exact absurd ((hodd_zero (i + 1) (by omega) hev.add_one).1 ▸ hvi1) (by decide)
    · exact absurd ((hodd_zero i (by omega) hodd).1 ▸ hvi) (by decide)
  · rcases Nat.even_or_odd i with hev | hodd
    · exact absurd ((hodd_zero (i + 1) (by omega) hev.add_one).2 ▸ hwi1) (by decide)
    · exact absurd ((hodd_zero i (by omega) hodd).2 ▸ hwi) (by decide)

/-- First binary digit map in the canonical `cgsplit` decomposition (`0 ↦ 0`, `1 ↦ 0`, `2 ↦ 1`). -/
def cgSplitLeftDigit : Fin 3 → Fin 2
  | 0 | 1 => 0
  | 2 => 1

/-- Second binary digit map in the canonical `cgsplit` decomposition (`0 ↦ 0`, `1 ↦ 1`, `2 ↦ 1`). -/
def cgSplitRightDigit : Fin 3 → Fin 2
  | 0 => 0
  | 1 | 2 => 1

/-- First binary word obtained by applying `cgSplitLeftDigit` letter-by-letter to `u`. -/
def cgSplitLeft (u : List (Fin 3)) : List (Fin 2) := u.map cgSplitLeftDigit

/-- Second binary word obtained by applying `cgSplitRightDigit` letter-by-letter to `u`. -/
def cgSplitRight (u : List (Fin 3)) : List (Fin 2) := u.map cgSplitRightDigit

@[simp, grind =]
theorem length_cgSplitLeft (u : List (Fin 3)) : (cgSplitLeft u).length = u.length := by
  simp [cgSplitLeft]

@[simp, grind =]
theorem length_cgSplitRight (u : List (Fin 3)) : (cgSplitRight u).length = u.length := by
  simp [cgSplitRight]

/-- For every ternary word `u`, `(u, cgSplitLeft u, cgSplitRight u)` matches `cgsplitRegEx`. -/
theorem zip_cgSplit_mem_cgsplit (u : List (Fin 3)) :
    List.zip u (List.zip (cgSplitLeft u) (cgSplitRight u)) ∈ cgsplitRegEx.matches' := by
  rw [mem_cgsplit_iff]
  induction u with
  | nil => simp
  | cons a u ih =>
    simp only [cgSplitLeft, cgSplitRight, List.map_cons, List.zip_cons_cons, List.mem_cons]
    rintro t (rfl | ht)
    · rcases fin3_cases a with rfl | rfl | rfl <;> decide
    · exact ih t ht

/-- Regular expression `[0|1|2]*00` matching ternary words that end with two trailing `0`s. -/
def cg0RegEx : RegularExpression (Fin 3) :=
  (RegularExpression.char (0 : Fin 3) + RegularExpression.char (1 : Fin 3) +
    RegularExpression.char (2 : Fin 3)).star *
    RegularExpression.char (0 : Fin 3) * RegularExpression.char (0 : Fin 3)

/-- Definitional unfolding of `cg0RegEx`. -/
theorem cg0RegEx_def :
    cg0RegEx =
      (RegularExpression.char (0 : Fin 3) + RegularExpression.char (1 : Fin 3) +
        RegularExpression.char (2 : Fin 3)).star *
        RegularExpression.char (0 : Fin 3) * RegularExpression.char (0 : Fin 3) := rfl

/-- A ternary word matches `cg0RegEx` if and only if it ends with `[0, 0]`. -/
@[simp, grind =]
theorem mem_cg0RegEx_iff (w : List (Fin 3)) :
    w ∈ cg0RegEx.matches' ↔ ∃ u, w = u ++ [0, 0] := by
  have huniv : ∀ u : List (Fin 3), u ∈ (RegularExpression.char (0 : Fin 3) +
      RegularExpression.char (1 : Fin 3) + RegularExpression.char (2 : Fin 3)).star.matches' := by
    intro u
    rw [RegularExpression.matches'_star]
    refine (mem_kstar_of_singletons (P := fun _ ↦ True) (fun x ↦ ?_) u).mpr (fun _ _ ↦ trivial)
    simp only [RegularExpression.matches'_add, RegularExpression.matches'_char, Language.mem_add,
      mem_singleton_language, true_and]
    refine ⟨fun h ↦ by rcases h with (rfl | rfl) | rfl <;> exact ⟨_, rfl⟩, ?_⟩
    rintro ⟨a, rfl⟩; rcases fin3_cases a with rfl | rfl | rfl <;> simp
  rw [cg0RegEx_def, RegularExpression.matches'_mul, RegularExpression.matches'_mul,
    RegularExpression.matches'_char, Language.mem_mul]
  constructor
  · rintro ⟨v, hv, c, hc, rfl⟩
    obtain ⟨u, _, b, hb, rfl⟩ := Language.mem_mul.mp hv
    rw [mem_singleton_language] at hb hc
    subst hb hc; exact ⟨u, by simp⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u ++ [0], Language.mem_mul.mpr ⟨u, huniv u, [0], rfl, rfl⟩, [0], rfl, by simp⟩

/-- Three-state DFA counting up to two consecutive trailing `0`s in `Fin 3`. -/
def cg0DFA : DFA (Fin 3) (Fin 3) where
  step q a := if a = 0 then if q = 0 then 1 else 2 else 0
  start := 0
  accept := {2}

private lemma cg0DFA_accepts_eq_matches : cg0DFA.accepts = cg0RegEx.matches' := by
  ext w
  rw [mem_cg0RegEx_iff, DFA.mem_accepts]
  change cg0DFA.eval w = 2 ↔ ∃ u, w = u ++ [0, 0]
  constructor
  · intro heval
    rcases w.eq_nil_or_concat with rfl | ⟨v, b, rfl⟩
    · simp [cg0DFA] at heval
    · rcases v.eq_nil_or_concat with rfl | ⟨u, a, rfl⟩
      · rcases fin3_cases b with rfl | rfl | rfl <;> simp [cg0DFA] at heval
      · rw [List.concat_eq_append, List.concat_eq_append] at heval ⊢
        rw [DFA.eval_append_singleton, DFA.eval_append_singleton] at heval
        obtain rfl : b = 0 := by by_contra hb; simp [cg0DFA, hb] at heval
        obtain rfl : a = 0 := by by_contra ha; simp [cg0DFA, ha] at heval
        exact ⟨u, by simp⟩
  · rintro ⟨u, rfl⟩
    rw [show u ++ [0, 0] = u ++ [0] ++ [0] by simp, DFA.eval_append_singleton,
      DFA.eval_append_singleton]
    rcases fin3_cases (cg0DFA.eval u) with h | h | h <;> rw [h] <;> rfl

/-- The language matched by `cg0RegEx` is regular. -/
theorem isRegular_cg0Language : Language.IsRegular cg0RegEx.matches' :=
  ⟨Fin 3, inferInstance, cg0DFA, cg0DFA_accepts_eq_matches⟩

/-- Regular expression `([0,0]|[1,1]|[2,2])*` matching pairs of identical ternary words. -/
def cgeqRegEx : RegularExpression (Fin 3 × Fin 3) :=
  (RegularExpression.char ((0, 0) : Fin 3 × Fin 3) +
    RegularExpression.char ((1, 1) : Fin 3 × Fin 3) +
    RegularExpression.char ((2, 2) : Fin 3 × Fin 3)).star

/-- Definitional unfolding of `cgeqRegEx`. -/
theorem cgeqRegEx_def :
    cgeqRegEx =
      (RegularExpression.char ((0, 0) : Fin 3 × Fin 3) +
        RegularExpression.char ((1, 1) : Fin 3 × Fin 3) +
        RegularExpression.char ((2, 2) : Fin 3 × Fin 3)).star := rfl

/-- A word over `Fin 3 × Fin 3` matches `cgeqRegEx` if and only if its first and second projections
coincide. -/
@[simp, grind =]
theorem mem_cgeqRegEx_iff (w : List (Fin 3 × Fin 3)) :
    w ∈ cgeqRegEx.matches' ↔ w.map Prod.fst = w.map Prod.snd := by
  rw [cgeqRegEx_def, RegularExpression.matches'_star]
  refine (mem_kstar_of_singletons (P := fun p : Fin 3 × Fin 3 ↦ p.1 = p.2) (fun x ↦ ?_) w).trans ?_
  · simp only [RegularExpression.matches'_add, RegularExpression.matches'_char, Language.mem_add,
      mem_singleton_language]
    refine ⟨?_, fun ⟨⟨a, b⟩, hab, hx⟩ ↦ ?_⟩
    · rintro ((rfl | rfl) | rfl) <;> exact ⟨_, rfl, rfl⟩
    · dsimp only at hab; subst hab
      rcases fin3_cases a with rfl | rfl | rfl <;> simp [hx]
  · induction w with
    | nil => simp
    | cons p w ih =>
      rcases p with ⟨a, b⟩
      rw [List.forall_mem_cons, List.map_cons, List.map_cons, List.cons_eq_cons, ih]

/-- Two-state `Bool` DFA recognizing `cgeqRegEx.matches'`. -/
def cgeqDFA : DFA (Fin 3 × Fin 3) Bool where
  step b p := b && decide (p.1 = p.2)
  start := true
  accept := {true}

private lemma cgeqDFA_accepts_eq_matches : cgeqDFA.accepts = cgeqRegEx.matches' := by
  ext w
  rw [mem_cgeqRegEx_iff, DFA.mem_accepts]
  change (predAllDFA (fun p : Fin 3 × Fin 3 ↦ decide (p.1 = p.2))).evalFrom true w = true ↔ _
  rw [predAllDFA_evalFrom]
  simp only [true_and, decide_eq_true_eq]
  induction w with
  | nil => simp
  | cons p w ih =>
    rcases p with ⟨a, b⟩
    rw [List.forall_mem_cons, List.map_cons, List.map_cons, List.cons_eq_cons, ih]

/-- The language matched by `cgeqRegEx` is regular. -/
theorem isRegular_cgeqLanguage : Language.IsRegular cgeqRegEx.matches' :=
  ⟨Bool, inferInstance, cgeqDFA, cgeqDFA_accepts_eq_matches⟩

end Papers.arxiv_2502_18870

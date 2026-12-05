module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: František Mráz, Friedrich Otto, "On
   Repetitive Finite Automata with Translucent Words", arXiv:2507.15315,
   https://arxiv.org/abs/2507.15315, DOI: https://doi.org/10.4204/EPTCS.422.5. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15315.Defs

import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Complete-Consumption Normal Form (`LemReadAll` and `LemReadAllRNFA`)

Constructs equivalent automata that accept only after reading and deleting their entire input word,
for both non-repetitive `NFAwtw`s (Lemma `LemReadAll`, `main.tex:356-359`) and repetitive `RNFAwtw`s
(Lemma `LemReadAllRNFA`, `main.tex:449-452`). Also formalizes the counterexample showing that
`LemAppend` fails for sentinel transitions (`main.tex:454-460`).

## Main definitions

* `Papers.arxiv_2507_15315.CleanState`: finite suffix-tracking states recognizing `(A.tau q)∗`.
* `Papers.arxiv_2507_15315.readAllNFAwtw`: equivalent non-repetitive `NFAwtw` accepting only on
  the empty word.
* `Papers.arxiv_2507_15315.readAllRNFAwtw`: equivalent repetitive `RNFAwtw` accepting only on the
  empty word.

## Main results

* `Papers.arxiv_2507_15315.lemReadAll`: Lemma `LemReadAll` (`main.tex:356-359`).
* `Papers.arxiv_2507_15315.lemReadAllRNFA`: Lemma `LemReadAllRNFA` (`main.tex:449-452`).
* `Papers.arxiv_2507_15315.sentinel_append_counterexample`: counterexample to extending
  `LemAppend` to sentinel transitions (`main.tex:454-460`).
-/

public section

namespace Papers.arxiv_2507_15315

open scoped Computability

universe u v

/-! ### Finite cleanup states for `(A.tau q)∗` -/

/-- States used to consume and verify membership in `(A.tau q)∗` letter-by-letter with empty
translucency sets: `rem = none` is the start/accepting state for `(A.tau q)∗`, and `rem = some v`
tracks a nonempty remaining suffix `v` of a word in `A.tau q`. -/
@[ext]
structure CleanState {Q : Type u} {α : Type v} (A : RNFAwtw Q α) : Type (max u v) where
  /-- Underlying state of `A` whose translucency set `A.tau state` is being recognized. -/
  state : Q
  /-- Optional nonempty suffix remaining to be read from a word of `A.tau state`. -/
  rem : Option (List α)
  /-- Invariant ensuring `rem` is either `none` or a nonempty suffix of a word in `A.tau state`. -/
  valid : rem = none ∨ ∃ v, rem = some v ∧ v ≠ [] ∧ ∃ u ∈ A.tau state, v <:+ u

/-- Constructor for the base cleanup state `(q, none)`. -/
def CleanState.base {Q : Type u} {α : Type v} (A : RNFAwtw Q α) (q : Q) : CleanState A :=
  ⟨q, none, Or.inl rfl⟩

/-- Constructor for a suffix cleanup state `(q, some v)`. -/
def CleanState.suffix {Q : Type u} {α : Type v} (A : RNFAwtw Q α) (q : Q) (v : List α)
    (hv : v ≠ []) (hsuf : ∃ u ∈ A.tau q, v <:+ u) : CleanState A :=
  ⟨q, some v, Or.inr ⟨v, rfl, hv, hsuf⟩⟩

/-- `CleanState A` is finite whenever `Q` is finite, because each `A.tau q` is finite and each word
has finitely many suffixes. -/
instance instFiniteCleanState {Q : Type u} {α : Type v} [Finite Q] (A : RNFAwtw Q α) :
    Finite (CleanState A) := by
  let S (q : Q) : Set (Option (List α)) :=
    {none} ∪ (Option.some '' ⋃ u ∈ (A.tau q : Set (List α)), { v | v <:+ u })
  have hSfin : ∀ q, (S q).Finite := by
    intro q
    refine (Set.finite_singleton none).union (Set.Finite.image Option.some ?_)
    refine Set.Finite.biUnion (A.tau_finite q) fun u _ ↦ ?_
    refine (Set.finite_univ.image fun k : Fin (u.length + 1) ↦ u.drop k.1).subset ?_
    rintro v ⟨t, rfl⟩
    refine ⟨⟨t.length, by simp⟩, Set.mem_univ _, ?_⟩
    simp
  have hfin : ∀ q, Finite (S q) := fun q ↦ (hSfin q).to_subtype
  let f : CleanState A → Σ q : Q, S q := fun s ↦
    ⟨s.state, ⟨s.rem, by
      rcases s.valid with hnone | ⟨v, hv, _, u, hu, hsuf⟩
      · exact Or.inl hnone
      · exact Or.inr ⟨v, Set.mem_biUnion hu hsuf, hv.symm⟩⟩⟩
  have hfinj : Function.Injective f := by
    intro s₁ s₂ h
    have hq : s₁.state = s₂.state := congrArg Sigma.fst h
    have ho : s₁.rem = s₂.rem := by
      cases s₁; cases s₂
      dsimp [f] at hq h
      subst hq
      have h2 := eq_of_heq (Sigma.ext_iff.mp h).2
      exact congrArg Subtype.val h2
    exact CleanState.ext hq ho
  exact Finite.of_injective f hfinj

/-- Transition relation on `CleanState A` consuming words of `(A.tau q)∗` letter-by-letter. -/
def cleanDelta {Q : Type u} {α : Type v} (A : RNFAwtw Q α) :
    CleanState A → α → Set (CleanState A)
  | ⟨q, none, _⟩, a =>
      { s | (s = CleanState.base A q ∧ [a] ∈ A.tau q) ∨
            (∃ v, s.state = q ∧ s.rem = some v ∧ a :: v ∈ A.tau q) }
  | ⟨_, some [], _⟩, _ => ∅
  | ⟨q, some (b :: r), _⟩, a =>
      { s | a = b ∧ ((r = [] ∧ s = CleanState.base A q) ∨
                     (r ≠ [] ∧ s.state = q ∧ s.rem = some r)) }

/-- Sentinel action on `CleanState A`: accept only in `(q, none)` (with empty `tau`), reject
otherwise. -/
def cleanSentinel {Q : Type u} {α : Type v} (A : RNFAwtw Q α) :
    CleanState A → SentinelAction (Q ⊕ CleanState A)
  | ⟨_, none, _⟩ => .accept
  | ⟨_, some _, _⟩ => .reject

/-! ### Shared cleanup simulation lemmas -/

private theorem clean_step_iff {Q : Type u} {α : Type v} {A : RNFAwtw Q α}
    {B : RNFAwtw (Q ⊕ CleanState A) α}
    (htau : ∀ s, B.tau (.inr s) = 0)
    (hdelta : ∀ s a, B.delta (.inr s) a = Sum.inr '' cleanDelta A s a)
    (hsent : ∀ s, B.sentinel (.inr s) = cleanSentinel A s)
    {s : CleanState A} {w : List α} {c : RNFAwtw.Config (Q ⊕ CleanState A) α} :
    B.Step (.state (.inr s) w) c →
      (w = [] ∧ s.rem = none ∧ c = .accept) ∨
      (∃ a w' s', w = a :: w' ∧ s' ∈ cleanDelta A s a ∧ c = .state (.inr s') w') ∨
      c = .reject := by
  intro h
  cases h with
  | read hw hu hq' =>
    rw [htau, kstar_zero_eq_one, Language.mem_one] at hu
    subst hu
    rw [List.nil_append] at hw ⊢
    rw [hdelta] at hq'
    rcases hq' with ⟨s', hs', rfl⟩
    exact Or.inr (Or.inl ⟨_, _, s', hw, hs', rfl⟩)
  | rejectRead _ _ _ _ => exact Or.inr (Or.inr rfl)
  | acceptSentinel hw hacc =>
    rw [htau, kstar_zero_eq_one, Language.mem_one] at hw
    rw [hsent] at hacc
    rcases s with ⟨q, o, hs⟩
    cases o with
    | none => exact Or.inl ⟨hw, rfl, rfl⟩
    | some v => simp [cleanSentinel] at hacc
  | rejectSentinel _ _ => exact Or.inr (Or.inr rfl)
  | gotoSentinel _ hgoto _ =>
    rw [hsent] at hgoto
    rcases s with ⟨q, o, hs⟩
    cases o <;> simp [cleanSentinel] at hgoto

private theorem clean_steps_of_suffix {Q : Type u} {α : Type v} {A : RNFAwtw Q α}
    {B : RNFAwtw (Q ⊕ CleanState A) α}
    (htau : ∀ s, B.tau (.inr s) = 0)
    (hdelta : ∀ s a, B.delta (.inr s) a = Sum.inr '' cleanDelta A s a) :
    ∀ {q : Q} {v w' : List α} (hv : v ≠ []) (hsuf : ∃ u ∈ A.tau q, v <:+ u),
      B.Steps (.state (.inr (CleanState.suffix A q v hv hsuf)) (v ++ w'))
        (.state (.inr (CleanState.base A q)) w') := by
  intro q v
  induction v with
  | nil => intro _ hv; exact absurd rfl hv
  | cons a r ih =>
    intro w' _ hsuf
    by_cases hr : r = []
    · subst hr
      refine B.steps_single ?_
      refine RNFAwtw.Step.read (u := []) (a := a) (v := w') rfl ?_ ?_
      · rw [htau]; exact Language.nil_mem_kstar _
      · rw [hdelta]
        exact ⟨CleanState.base A q, ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, rfl⟩
    · have hsuf' : ∃ u ∈ A.tau q, r <:+ u := by
        rcases hsuf with ⟨u, hu, t, rfl⟩
        exact ⟨t ++ a :: r, hu, t ++ [a], by simp⟩
      have hstep :
          B.Step (.state (.inr (CleanState.suffix A q (a :: r) (List.cons_ne_nil _ _) hsuf))
            ((a :: r) ++ w'))
            (.state (.inr (CleanState.suffix A q r hr hsuf')) (r ++ w')) := by
        refine RNFAwtw.Step.read (u := []) (a := a) (v := r ++ w') rfl ?_ ?_
        · rw [htau]; exact Language.nil_mem_kstar _
        · rw [hdelta]
          exact ⟨CleanState.suffix A q r hr hsuf', ⟨rfl, Or.inr ⟨hr, rfl, rfl⟩⟩, rfl⟩
      exact B.steps_head hstep (ih hr hsuf')

private theorem clean_steps_to_accept_of_mem_kstar {Q : Type u} {α : Type v} {A : RNFAwtw Q α}
    {B : RNFAwtw (Q ⊕ CleanState A) α}
    (htau : ∀ s, B.tau (.inr s) = 0)
    (hdelta : ∀ s a, B.delta (.inr s) a = Sum.inr '' cleanDelta A s a)
    (hsent : ∀ s, B.sentinel (.inr s) = cleanSentinel A s)
    {q : Q} {w : List α} (hw : w ∈ (A.tau q)∗) :
    B.Steps (.state (.inr (CleanState.base A q)) w) .accept := by
  rw [Language.mem_kstar] at hw
  rcases hw with ⟨S, rfl, hS⟩
  induction S with
  | nil =>
    refine B.steps_single ?_
    refine RNFAwtw.Step.acceptSentinel ?_ (by rw [hsent]; rfl)
    rw [htau]; exact Language.nil_mem_kstar _
  | cons x S' ih =>
    have hx : x ∈ A.tau q := hS x List.mem_cons_self
    have hS' : ∀ y ∈ S', y ∈ A.tau q := fun y hy ↦ hS y (List.mem_cons_of_mem x hy)
    cases x with
    | nil => exact absurd rfl ((A.tau_prefixCode q).ne_nil hx)
    | cons a r =>
      by_cases hr : r = []
      · subst hr
        have hstep : B.Step (.state (.inr (CleanState.base A q)) ([a] ++ S'.flatten))
            (.state (.inr (CleanState.base A q)) S'.flatten) := by
          refine RNFAwtw.Step.read (u := []) (a := a) (v := S'.flatten) rfl ?_ ?_
          · rw [htau]; exact Language.nil_mem_kstar _
          · rw [hdelta]
            exact ⟨CleanState.base A q, Or.inl ⟨rfl, hx⟩, rfl⟩
        exact B.steps_head hstep (ih hS')
      · have hsuf : ∃ u ∈ A.tau q, r <:+ u := ⟨a :: r, hx, [a], rfl⟩
        have hstep : B.Step (.state (.inr (CleanState.base A q)) ((a :: r) ++ S'.flatten))
            (.state (.inr (CleanState.suffix A q r hr hsuf)) (r ++ S'.flatten)) := by
          refine RNFAwtw.Step.read (u := []) (a := a) (v := r ++ S'.flatten) rfl ?_ ?_
          · rw [htau]; exact Language.nil_mem_kstar _
          · rw [hdelta]
            exact ⟨CleanState.suffix A q r hr hsuf, Or.inr ⟨r, rfl, rfl, hx⟩, rfl⟩
        exact B.steps_head hstep
          (B.steps_trans (clean_steps_of_suffix htau hdelta hr hsuf) (ih hS'))

private theorem clean_steps_sound {Q : Type u} {α : Type v} {A : RNFAwtw Q α}
    {B : RNFAwtw (Q ⊕ CleanState A) α}
    (htau : ∀ s, B.tau (.inr s) = 0)
    (hdelta : ∀ s a, B.delta (.inr s) a = Sum.inr '' cleanDelta A s a)
    (hsent : ∀ s, B.sentinel (.inr s) = cleanSentinel A s)
    {s : CleanState A} {w : List α}
    (h : B.Steps (.state (.inr s) w) .accept) :
    match s.rem with
    | none => w ∈ (A.tau s.state)∗
    | some v => ∃ w', w = v ++ w' ∧ w' ∈ (A.tau s.state)∗ := by
  rw [RNFAwtw.steps_iff_exists_stepsN] at h
  rcases h with ⟨n, hn⟩
  induction n generalizing s w with
  | zero =>
    rw [RNFAwtw.stepsN_zero_iff] at hn
    cases hn
  | succ n ih =>
    rw [RNFAwtw.stepsN_succ_iff] at hn
    rcases hn with ⟨c, hstep, hn'⟩
    rcases clean_step_iff htau hdelta hsent hstep with
      ⟨rfl, hnone, rfl⟩ | ⟨a, w', s', rfl, hs', rfl⟩ | rfl
    · rw [hnone]; exact Language.nil_mem_kstar _
    · have hih := ih hn'
      rcases s with ⟨q, o, hso⟩
      cases o with
      | none =>
        rcases hs' with ⟨rfl, ha⟩ | ⟨v, hst, hrem, ha⟩
        · exact append_mem_kstar (mem_kstar_of_mem ha) hih
        · rw [hrem, hst] at hih
          rcases hih with ⟨w'', rfl, hw''⟩
          exact append_mem_kstar (mem_kstar_of_mem ha) hw''
      | some v =>
        cases v with
        | nil => exact hs'.elim
        | cons b r =>
          rcases hs' with ⟨rfl, ⟨rfl, rfl⟩ | ⟨hr, hst, hrem⟩⟩
          · exact ⟨w', rfl, hih⟩
          · rw [hrem, hst] at hih
            rcases hih with ⟨w'', rfl, hw''⟩
            exact ⟨w'', rfl, hw''⟩
    · have hrej := (B.steps_from_reject_iff).mp ((B.steps_iff_exists_stepsN).mpr ⟨n, hn'⟩)
      cases hrej

/-! ### Lemma `LemReadAll` (non-repetitive `NFAwtw`) -/

/-- From a non-repetitive `NFAwtw` `A`, construct an equivalent non-repetitive `NFAwtw` accepting
only once it has read and deleted its entire input (`main.tex:356-359`). -/
def readAllNFAwtw {Q : Type u} {α : Type v} (A : RNFAwtw Q α) :
    RNFAwtw (Q ⊕ CleanState A) α where
  init := Sum.inl '' A.init ∪
    { s | ∃ q ∈ A.init, A.sentinel q = .accept ∧ s = .inr (CleanState.base A q) }
  tau
    | .inl q => A.tau q
    | .inr _ => 0
  delta
    | .inl q, a => Sum.inl '' A.delta q a ∪
        { s | ∃ q' ∈ A.delta q a, A.sentinel q' = .accept ∧ s = .inr (CleanState.base A q') }
    | .inr s, a => Sum.inr '' cleanDelta A s a
  sentinel
    | .inl _ => .reject
    | .inr s => cleanSentinel A s
  tau_finite
    | .inl q => A.tau_finite q
    | .inr _ => Set.finite_empty
  tau_prefixCode
    | .inl q => A.tau_prefixCode q
    | .inr _ => IsPrefixCode.empty
  tau_disjoint_readable
    | .inl q, u, hu, a, hne => by
      have hne' : (A.delta q a).Nonempty := by
        rcases hne with ⟨_, ⟨q', hq', rfl⟩ | ⟨q', hq', _, rfl⟩⟩
        · exact ⟨q', hq'⟩
        · exact ⟨q', hq'⟩
      exact A.tau_disjoint_readable q u hu a hne'
    | .inr _, _, hu, _, _ => hu.elim

theorem readAllNFAwtw_isNonRepetitive {Q : Type u} {α : Type v} (A : RNFAwtw Q α) :
    (readAllNFAwtw A).IsNonRepetitive := by
  rw [RNFAwtw.isNonRepetitive_iff]
  rintro (q | ⟨q, o, h⟩)
  · exact Or.inr rfl
  · cases o
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem readAllNFAwtw_acceptsOnlyEmpty {Q : Type u} {α : Type v} (A : RNFAwtw Q α) :
    (readAllNFAwtw A).AcceptsOnlyEmpty := by
  rw [RNFAwtw.acceptsOnlyEmpty_iff]
  intro q w hstep
  cases hstep with
  | acceptSentinel hw hacc =>
    cases q with
    | inl _ => simp [readAllNFAwtw] at hacc
    | inr s =>
      have : (readAllNFAwtw A).tau (.inr s) = 0 := rfl
      rw [this, kstar_zero_eq_one, Language.mem_one] at hw
      exact hw

theorem readAllNFAwtw_language {Q : Type u} {α : Type v} {A : RNFAwtw Q α}
    (hnr : A.IsNonRepetitive) : (readAllNFAwtw A).language = A.language := by
  let B := readAllNFAwtw A
  have htau : ∀ s, B.tau (.inr s) = 0 := fun _ ↦ rfl
  have hdelta : ∀ s a, B.delta (.inr s) a = Sum.inr '' cleanDelta A s a := fun _ _ ↦ rfl
  have hsent : ∀ s, B.sentinel (.inr s) = cleanSentinel A s := fun _ ↦ rfl
  have hsound_inl : ∀ q w, B.Steps (.state (.inl q) w) .accept → A.Steps (.state q w) .accept := by
    intro q w h
    rw [RNFAwtw.steps_iff_exists_stepsN] at h
    rcases h with ⟨n, hn⟩
    induction n generalizing q w with
    | zero =>
      rw [RNFAwtw.stepsN_zero_iff] at hn
      cases hn
    | succ n ih =>
      rw [RNFAwtw.stepsN_succ_iff] at hn
      rcases hn with ⟨c, hstep, hn'⟩
      cases hstep with
      | read hw hu hq' =>
        rcases hq' with ⟨q', hq', rfl⟩ | ⟨q', hq', hacc, rfl⟩
        · exact A.steps_head (RNFAwtw.Step.read hw hu hq') (ih _ _ hn')
        · have hmem : _ ∈ (A.tau q')∗ := clean_steps_sound htau hdelta hsent
            ((B.steps_iff_exists_stepsN).mpr ⟨n, hn'⟩)
          exact A.steps_head (RNFAwtw.Step.read hw hu hq')
            (A.steps_single (RNFAwtw.Step.acceptSentinel hmem hacc))
      | rejectRead _ _ _ _ =>
        cases (B.steps_from_reject_iff).mp ((B.steps_iff_exists_stepsN).mpr ⟨n, hn'⟩)
      | acceptSentinel _ hacc => simp [B, readAllNFAwtw] at hacc
      | rejectSentinel _ _ =>
        cases (B.steps_from_reject_iff).mp ((B.steps_iff_exists_stepsN).mpr ⟨n, hn'⟩)
      | gotoSentinel _ hgoto _ => simp [B, readAllNFAwtw] at hgoto
  have hcomp_inl : ∀ n q w, A.StepsN (n + 1) (.state q w) .accept →
      (A.sentinel q = .accept ∧ w ∈ (A.tau q)∗) ∨ B.Steps (.state (.inl q) w) .accept := by
    intro n
    induction n with
    | zero =>
      intro q w h
      rw [RNFAwtw.stepsN_succ_iff] at h
      rcases h with ⟨c, hstep, h0⟩
      rw [RNFAwtw.stepsN_zero_iff] at h0
      cases h0
      cases hstep with
      | acceptSentinel hw hacc => exact Or.inl ⟨hacc, hw⟩
    | succ n ih =>
      intro q w h
      rw [RNFAwtw.stepsN_succ_iff] at h
      rcases h with ⟨c, hstep, hn⟩
      cases hstep with
      | read hw hu hq' =>
        rcases ih _ _ hn with ⟨hacc, hw'⟩ | hB
        · right
          refine B.steps_head
            (RNFAwtw.Step.read (A := B) (q := .inl q) (q' := .inr (CleanState.base A _))
              hw hu (Or.inr ⟨_, hq', hacc, rfl⟩)) ?_
          exact clean_steps_to_accept_of_mem_kstar htau hdelta hsent hw'
        · right
          exact B.steps_head
            (RNFAwtw.Step.read (A := B) (q := .inl q) (q' := .inl _) hw hu (Or.inl ⟨_, hq', rfl⟩))
            hB
      | rejectRead _ _ _ _ =>
        cases (A.steps_from_reject_iff).mp ((A.steps_iff_exists_stepsN).mpr ⟨n + 1, hn⟩)
      | acceptSentinel hw hacc => exact Or.inl ⟨hacc, hw⟩
      | rejectSentinel _ _ =>
        cases (A.steps_from_reject_iff).mp ((A.steps_iff_exists_stepsN).mpr ⟨n + 1, hn⟩)
      | gotoSentinel _ hgoto _ =>
        rcases (RNFAwtw.isNonRepetitive_iff A).mp hnr q with hs | hs <;> simp [hs] at hgoto
  ext w
  rw [RNFAwtw.mem_language_iff, RNFAwtw.mem_language_iff]
  constructor
  · rintro ⟨s₀, ⟨q₀, hq₀, rfl⟩ | ⟨q₀, hq₀, hacc, rfl⟩, hst⟩
    · exact ⟨q₀, hq₀, hsound_inl q₀ w hst⟩
    · have hw : w ∈ (A.tau q₀)∗ := clean_steps_sound htau hdelta hsent hst
      exact ⟨q₀, hq₀, A.steps_single (RNFAwtw.Step.acceptSentinel hw hacc)⟩
  · rintro ⟨q₀, hq₀, hst⟩
    rw [RNFAwtw.steps_iff_exists_stepsN] at hst
    rcases hst with ⟨n, hn⟩
    cases n with
    | zero =>
      rw [RNFAwtw.stepsN_zero_iff] at hn
      cases hn
    | succ n =>
      rcases hcomp_inl n q₀ w hn with ⟨hacc, hw⟩ | hB
      · exact ⟨.inr (CleanState.base A q₀), Or.inr ⟨q₀, hq₀, hacc, rfl⟩,
          clean_steps_to_accept_of_mem_kstar htau hdelta hsent hw⟩
      · exact ⟨.inl q₀, Or.inl ⟨q₀, hq₀, rfl⟩, hB⟩

/-- **Lemma `LemReadAll`** (`main.tex:356-359`, citing `[otto271]`): from any non-repetitive
`NFAwtw` `A` with finitely many states, one can construct a non-repetitive `NFAwtw` `B` with
finitely many states such that `L(B) = L(A)` and `B` only accepts once it has read and deleted its
input completely. -/
theorem lemReadAll {Q : Type u} {α : Type v} [Finite Q] (A : RNFAwtw Q α)
    (hnr : A.IsNonRepetitive) :
    ∃ (Q' : Type (max u v)) (_ : Finite Q') (B : RNFAwtw Q' α),
      B.IsNonRepetitive ∧ B.AcceptsOnlyEmpty ∧ B.language = A.language :=
  ⟨Q ⊕ CleanState A, inferInstance, readAllNFAwtw A,
    readAllNFAwtw_isNonRepetitive A, readAllNFAwtw_acceptsOnlyEmpty A,
    readAllNFAwtw_language hnr⟩

/-! ### Lemma `LemReadAllRNFA` (repetitive `RNFAwtw`) -/

/-- From any repetitive `RNFAwtw` `A`, construct an equivalent `RNFAwtw` accepting only once it has
read and deleted its entire input (`main.tex:449-452`). -/
def readAllRNFAwtw {Q : Type u} {α : Type v} (A : RNFAwtw Q α) :
    RNFAwtw (Q ⊕ CleanState A) α where
  init := Sum.inl '' A.init
  tau
    | .inl q => A.tau q
    | .inr _ => 0
  delta
    | .inl q, a => Sum.inl '' A.delta q a
    | .inr s, a => Sum.inr '' cleanDelta A s a
  sentinel
    | .inl q => match A.sentinel q with
      | .accept => .goto {.inr (CleanState.base A q)}
      | .reject => .reject
      | .goto S => .goto (Sum.inl '' S)
    | .inr s => cleanSentinel A s
  tau_finite
    | .inl q => A.tau_finite q
    | .inr _ => Set.finite_empty
  tau_prefixCode
    | .inl q => A.tau_prefixCode q
    | .inr _ => IsPrefixCode.empty
  tau_disjoint_readable
    | .inl q, u, hu, a, ⟨_, q', hq', rfl⟩ => A.tau_disjoint_readable q u hu a ⟨q', hq'⟩
    | .inr _, _, hu, _, _ => hu.elim

theorem readAllRNFAwtw_acceptsOnlyEmpty {Q : Type u} {α : Type v} (A : RNFAwtw Q α) :
    (readAllRNFAwtw A).AcceptsOnlyEmpty := by
  rw [RNFAwtw.acceptsOnlyEmpty_iff]
  intro q w hstep
  cases hstep with
  | acceptSentinel hw hacc =>
    cases q with
    | inl q => cases hs : A.sentinel q <;> simp [readAllRNFAwtw, hs] at hacc
    | inr s =>
      have : (readAllRNFAwtw A).tau (.inr s) = 0 := rfl
      rw [this, kstar_zero_eq_one, Language.mem_one] at hw
      exact hw

theorem readAllRNFAwtw_language {Q : Type u} {α : Type v} (A : RNFAwtw Q α) :
    (readAllRNFAwtw A).language = A.language := by
  let B := readAllRNFAwtw A
  have htau : ∀ s, B.tau (.inr s) = 0 := fun _ ↦ rfl
  have hdelta : ∀ s a, B.delta (.inr s) a = Sum.inr '' cleanDelta A s a := fun _ _ ↦ rfl
  have hsent : ∀ s, B.sentinel (.inr s) = cleanSentinel A s := fun _ ↦ rfl
  have hsound : ∀ q w, B.Steps (.state (.inl q) w) .accept → A.Steps (.state q w) .accept := by
    intro q w h
    rw [RNFAwtw.steps_iff_exists_stepsN] at h
    rcases h with ⟨n, hn⟩
    induction n generalizing q w with
    | zero =>
      rw [RNFAwtw.stepsN_zero_iff] at hn
      cases hn
    | succ n ih =>
      rw [RNFAwtw.stepsN_succ_iff] at hn
      rcases hn with ⟨c, hstep, hn'⟩
      cases hstep with
      | read hw hu hq' =>
        rcases hq' with ⟨q', hq', rfl⟩
        exact A.steps_head (RNFAwtw.Step.read hw hu hq') (ih _ _ hn')
      | rejectRead _ _ _ _ =>
        cases (B.steps_from_reject_iff).mp ((B.steps_iff_exists_stepsN).mpr ⟨n, hn'⟩)
      | acceptSentinel _ hacc => cases hs : A.sentinel q <;> simp [B, readAllRNFAwtw, hs] at hacc
      | rejectSentinel _ _ =>
        cases (B.steps_from_reject_iff).mp ((B.steps_iff_exists_stepsN).mpr ⟨n, hn'⟩)
      | gotoSentinel hw hgoto hq' =>
        cases hs : A.sentinel q with
        | accept =>
          simp only [B, readAllRNFAwtw, hs, SentinelAction.goto.injEq] at hgoto
          subst hgoto
          exact A.steps_single (RNFAwtw.Step.acceptSentinel hw hs)
        | reject => simp [B, readAllRNFAwtw, hs] at hgoto
        | goto S₀ =>
          simp only [B, readAllRNFAwtw, hs, SentinelAction.goto.injEq] at hgoto
          subst hgoto
          rcases hq' with ⟨q', hq', rfl⟩
          exact A.steps_head (RNFAwtw.Step.gotoSentinel hw hs hq') (ih _ _ hn')
  have hcomp : ∀ q w, A.Steps (.state q w) .accept → B.Steps (.state (.inl q) w) .accept := by
    intro q w h
    rw [RNFAwtw.steps_iff_exists_stepsN] at h
    rcases h with ⟨n, hn⟩
    induction n generalizing q w with
    | zero =>
      rw [RNFAwtw.stepsN_zero_iff] at hn
      cases hn
    | succ n ih =>
      rw [RNFAwtw.stepsN_succ_iff] at hn
      rcases hn with ⟨c, hstep, hn'⟩
      cases hstep with
      | read hw hu hq' =>
        exact B.steps_head
          (RNFAwtw.Step.read (A := B) hw hu ⟨_, hq', rfl⟩) (ih _ _ hn')
      | rejectRead _ _ _ _ =>
        cases (A.steps_from_reject_iff).mp ((A.steps_iff_exists_stepsN).mpr ⟨n, hn'⟩)
      | acceptSentinel hw hacc =>
        refine B.steps_head (RNFAwtw.Step.gotoSentinel (A := B)
          (S := {.inr (CleanState.base A q)}) hw (by simp [B, readAllRNFAwtw, hacc]) rfl) ?_
        exact clean_steps_to_accept_of_mem_kstar htau hdelta hsent hw
      | rejectSentinel _ _ =>
        cases (A.steps_from_reject_iff).mp ((A.steps_iff_exists_stepsN).mpr ⟨n, hn'⟩)
      | gotoSentinel hw hgoto hq' =>
        exact B.steps_head (RNFAwtw.Step.gotoSentinel (A := B)
          (S := Sum.inl '' _) hw (by simp [B, readAllRNFAwtw, hgoto]) ⟨_, hq', rfl⟩)
          (ih _ _ hn')
  ext w
  rw [RNFAwtw.mem_language_iff, RNFAwtw.mem_language_iff]
  constructor
  · rintro ⟨s₀, ⟨q₀, hq₀, rfl⟩, hst⟩
    exact ⟨q₀, hq₀, hsound q₀ w hst⟩
  · rintro ⟨q₀, hq₀, hst⟩
    exact ⟨.inl q₀, ⟨q₀, hq₀, rfl⟩, hcomp q₀ w hst⟩

/-- **Lemma `LemReadAllRNFA`** (`main.tex:449-452`): from any `RNFAwtw` `A` with finitely many
states, one can construct an `RNFAwtw` `B` with finitely many states such that `L(B) = L(A)` and
`B` only accepts once it has read and deleted its input completely. -/
theorem lemReadAllRNFA {Q : Type u} {α : Type v} [Finite Q] (A : RNFAwtw Q α) :
    ∃ (Q' : Type (max u v)) (_ : Finite Q') (B : RNFAwtw Q' α),
      B.AcceptsOnlyEmpty ∧ B.language = A.language :=
  ⟨Q ⊕ CleanState A, inferInstance, readAllRNFAwtw A,
    readAllRNFAwtw_acceptsOnlyEmpty A, readAllRNFAwtw_language A⟩

/-! ### Counterexample to extending `LemAppend` to sentinel transitions (`main.tex:454-460`) -/

/-- Counterexample RDFAwtw over a unary alphabet `{()}` with `τ(false) = {aa}`, `δ(false, a) = ∅`,
and `δ(false, ◁) = {true}` (`main.tex:456-460`). -/
def sentinelAppendCounterexampleAutomaton : RNFAwtw Bool Unit where
  init := {false}
  tau
    | false => {[(), ()]}
    | true => 0
  delta _ _ := ∅
  sentinel
    | false => .goto {true}
    | true => .reject
  tau_finite
    | false => Set.finite_singleton _
    | true => Set.finite_empty
  tau_prefixCode
    | false => IsPrefixCode.singleton (List.cons_ne_nil _ _)
    | true => IsPrefixCode.empty
  tau_disjoint_readable _ _ _ _ hne := by simp at hne

/-- The counterexample of `main.tex:454-460`: `sentinelAppendCounterexampleAutomaton` is an
`RDFAwtw` satisfying `q aa · ◁ ⊢ q' aa · ◁` while `q aaa · ◁ ⊢ Reject`. -/
theorem sentinel_append_counterexample :
    sentinelAppendCounterexampleAutomaton.IsDeterministic ∧
    sentinelAppendCounterexampleAutomaton.Step (.state false [(), ()]) (.state true [(), ()]) ∧
    sentinelAppendCounterexampleAutomaton.Step (.state false [(), (), ()]) .reject := by
  refine ⟨?_, ?_, ?_⟩
  · rw [RNFAwtw.isDeterministic_iff]
    refine ⟨⟨false, rfl, fun _ h ↦ h⟩, fun _ _ _ h ↦ h.elim, ?_⟩
    intro q S hS
    cases q
    · simp only [sentinelAppendCounterexampleAutomaton, SentinelAction.goto.injEq] at hS
      subst hS
      exact Set.subsingleton_singleton
    · simp [sentinelAppendCounterexampleAutomaton] at hS
  · exact RNFAwtw.Step.gotoSentinel (S := {true})
      (mem_kstar_of_mem (show [(), ()] ∈ ({[(), ()]} : Language Unit) from rfl)) rfl rfl
  · refine RNFAwtw.Step.rejectRead (u := [(), ()]) (a := ()) (v := []) rfl
      (mem_kstar_of_mem (show [(), ()] ∈ ({[(), ()]} : Language Unit) from rfl)) rfl ?_
    intro x hx hp
    have hx' : x = [(), ()] := hx
    subst hx'
    have := hp.length_le
    simp at this

end Papers.arxiv_2507_15315

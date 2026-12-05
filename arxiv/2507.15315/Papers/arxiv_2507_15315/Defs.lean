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

public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Computability.Language
public import Mathlib.Data.Set.Card
public import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Defs

import Mathlib.Basic.Finite.Sum
import Mathlib.Data.List.Count
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith

/-!
# Definitions for Repetitive Finite Automata with Translucent Words

Core definitions and basic operational properties for finite automata with translucent words
(`NFAwtw`, `DFAwtw`) and their repetitive extensions (`RNFAwtw`, `RDFAwtw`), following
Definitions `DefNFAwtw` and `DefnrNFAwtw` of František Mráz and Friedrich Otto,
*On Repetitive Finite Automata with Translucent Words* (`arXiv:2507.15315`).

## Main definitions

* `Papers.arxiv_2507_15315.IsPrefixCode`: nonempty prefix-free languages.
* `Papers.arxiv_2507_15315.RNFAwtw`: repetitive finite automaton with translucent words,
  specializing to `IsNonRepetitive` (`NFAwtw`), `IsDeterministic` (`RDFAwtw` / `DFAwtw`),
  `IsCardRestricted`, `IsLenRestricted`, and `IsNFAwtl` / `IsDFAwtl`.
* `Papers.arxiv_2507_15315.RNFAwtw.Step`, `RNFAwtw.language`: single-step computation relation
  and accepted language.
* `Papers.arxiv_2507_15315.ClassNFAwtw`, `ClassDFAwtw`, `ClassRNFAwtw`, `ClassRDFAwtw`,
  `ClassNFAwtl`, `ClassDFAwtl`: accepted language classes.
* `Papers.arxiv_2507_15315.parikh`, `parikhImage`, `LetterEquiv`, `IsSemilinearLanguage`,
  `IsBoundedLanguage`: Parikh mapping, semi-linearity (via Mathlib's `IsSemilinearSet`), and
  bounded languages.
* Benchmark languages from `arXiv:2507.15315`: `SemiDyck`, `langL1`, `langLinZero`, `langLin`,
  `lang2Lin`, `lang2Lin1`, `langEq2`, `langVee`, `langEx`.

## Main results

* `Papers.arxiv_2507_15315.IsPrefixCode.existsUnique_maximal_kstar_prefix`: every word admits a
  unique maximal factorization `w = u ++ r` with `u ∈ C∗` and no `x ∈ C` a prefix of `r`.
* `Papers.arxiv_2507_15315.RNFAwtw.step_append` (`LemAppend`): appending a suffix preserves
  letter-reading transitions.
* `Papers.arxiv_2507_15315.RNFAwtw.IsDeterministic.step_deterministic`: deterministic automata
  have functional single-step computation relations.
* `Papers.arxiv_2507_15315.RNFAwtw.union`: union construction for `RNFAwtw`s.
-/

public section

namespace Papers.arxiv_2507_15315

open scoped Computability

universe u v w

/-! ### Prefix codes and unique maximal factorization -/

/-- A language `C` is a prefix code if every word in `C` is nonempty and no word in `C` is a
prefix of a distinct word in `C`. -/
def IsPrefixCode {α : Type v} (C : Language α) : Prop :=
  (∀ u ∈ C, u ≠ []) ∧ ∀ u ∈ C, ∀ v ∈ C, u <+: v → u = v

theorem isPrefixCode_iff {α : Type v} {C : Language α} :
    IsPrefixCode C ↔ (∀ u ∈ C, u ≠ []) ∧ ∀ u ∈ C, ∀ v ∈ C, u <+: v → u = v :=
  Iff.rfl

theorem IsPrefixCode.empty {α : Type v} : IsPrefixCode (0 : Language α) :=
  ⟨fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩

theorem IsPrefixCode.singleton {α : Type v} {w : List α} (hw : w ≠ []) :
    IsPrefixCode ({w} : Language α) :=
  ⟨fun _ hu ↦ by rwa [show _ = w from hu], fun _ hu _ hv _ ↦ by
    rw [show _ = w from hu, show _ = w from hv]⟩

theorem IsPrefixCode.ne_nil {α : Type v} {C : Language α} (hC : IsPrefixCode C)
    {u : List α} (hu : u ∈ C) : u ≠ [] :=
  hC.1 u hu

theorem IsPrefixCode.eq_of_isPrefix {α : Type v} {C : Language α} (hC : IsPrefixCode C)
    {u v : List α} (hu : u ∈ C) (hv : v ∈ C) (hp : u <+: v) : u = v :=
  hC.2 u hu v hv hp

theorem IsPrefixCode.eq_of_append_eq {α : Type v} {C : Language α} (hC : IsPrefixCode C)
    {u₁ u₂ v₁ v₂ : List α} (hu₁ : u₁ ∈ C) (hu₂ : u₂ ∈ C) (h : u₁ ++ v₁ = u₂ ++ v₂) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have hle : u₁.length ≤ u₂.length ∨ u₂.length ≤ u₁.length := le_total _ _
  rcases hle with h12 | h21
  · have hp : u₁ <+: u₂ := by
      have ht := congrArg (List.take u₁.length) h
      rw [List.take_left, List.take_append_of_le_length h12] at ht
      exact ht ▸ List.take_prefix u₁.length u₂
    have heq := hC.eq_of_isPrefix hu₁ hu₂ hp
    subst heq
    exact ⟨rfl, List.append_cancel_left h⟩
  · have hp : u₂ <+: u₁ := by
      have ht := congrArg (List.take u₂.length) h.symm
      rw [List.take_left, List.take_append_of_le_length h21] at ht
      exact ht ▸ List.take_prefix u₂.length u₁
    have heq := hC.eq_of_isPrefix hu₂ hu₁ hp
    subst heq
    exact ⟨rfl, List.append_cancel_left h⟩

theorem mem_kstar_iff_nil_or_cons {α : Type v} {L : Language α} {w : List α} :
    w ∈ L∗ ↔ w = [] ∨ ∃ x ∈ L, ∃ w' ∈ L∗, x ++ w' = w := by
  constructor
  · intro hw
    rw [Language.mem_kstar] at hw
    rcases hw with ⟨S, rfl, hS⟩
    cases S with
    | nil => exact Or.inl rfl
    | cons x S' =>
      refine Or.inr ⟨x, hS x List.mem_cons_self, S'.flatten, ?_, rfl⟩
      exact Language.join_mem_kstar fun y hy ↦ hS y (List.mem_cons_of_mem x hy)
  · rintro (rfl | ⟨x, hx, w', hw', rfl⟩)
    · exact Language.nil_mem_kstar L
    · rw [Language.mem_kstar] at hw' ⊢
      rcases hw' with ⟨S, rfl, hS⟩
      exact ⟨x :: S, rfl, fun y hy ↦ (List.mem_cons.mp hy).elim (· ▸ hx) (hS y)⟩

theorem append_mem_kstar {α : Type v} {L : Language α} {u v : List α}
    (hu : u ∈ L∗) (hv : v ∈ L∗) : u ++ v ∈ L∗ := by
  rw [Language.mem_kstar] at hu hv ⊢
  rcases hu with ⟨S₁, rfl, hS₁⟩
  rcases hv with ⟨S₂, rfl, hS₂⟩
  exact ⟨S₁ ++ S₂, by simp, fun y hy ↦ (List.mem_append.mp hy).elim (hS₁ y) (hS₂ y)⟩

theorem mem_kstar_of_mem {α : Type v} {L : Language α} {x : List α} (hx : x ∈ L) : x ∈ L∗ := by
  rw [Language.mem_kstar]
  exact ⟨[x], by simp, fun y hy ↦ (List.mem_singleton.mp hy) ▸ hx⟩

theorem kstar_zero_eq_one {α : Type v} : ((0 : Language α)∗) = 1 := by
  ext w
  rw [mem_kstar_iff_nil_or_cons, Language.mem_one]
  simp [Language.notMem_zero]

theorem IsPrefixCode.kstar_append_cancel_left {α : Type v} {C : Language α}
    (hC : IsPrefixCode C) {u v : List α} (hu : u ∈ C∗) (huv : u ++ v ∈ C∗) : v ∈ C∗ := by
  rw [Language.mem_kstar] at hu
  rcases hu with ⟨S, rfl, hS⟩
  induction S generalizing v with
  | nil => simpa using huv
  | cons x S' ih =>
    have hx : x ∈ C := hS x List.mem_cons_self
    have hS' : ∀ y ∈ S', y ∈ C := fun y hy ↦ hS y (List.mem_cons_of_mem x hy)
    rw [List.flatten_cons, List.append_assoc] at huv
    rcases mem_kstar_iff_nil_or_cons.mp huv with hnil | ⟨y, hy, w', hw', heq⟩
    · exact absurd (List.append_eq_nil_iff.mp hnil).1 (hC.ne_nil hx)
    · obtain ⟨rfl, hw'_eq⟩ := hC.eq_of_append_eq hy hx heq
      exact ih hS' (hw'_eq ▸ hw')

theorem IsPrefixCode.eq_of_maximal_kstar_prefix {α : Type v} {C : Language α}
    (hC : IsPrefixCode C) {u₁ r₁ u₂ r₂ : List α}
    (hu₁ : u₁ ∈ C∗) (hr₁ : ∀ x ∈ C, ¬ (x <+: r₁))
    (hu₂ : u₂ ∈ C∗) (hr₂ : ∀ x ∈ C, ¬ (x <+: r₂))
    (h : u₁ ++ r₁ = u₂ ++ r₂) : u₁ = u₂ ∧ r₁ = r₂ := by
  rw [Language.mem_kstar] at hu₁ hu₂
  rcases hu₁ with ⟨S₁, rfl, hS₁⟩
  rcases hu₂ with ⟨S₂, rfl, hS₂⟩
  induction S₁ generalizing S₂ with
  | nil =>
    cases S₂ with
    | nil => simpa using h
    | cons x S₂' =>
      exfalso
      have hx : x ∈ C := hS₂ x List.mem_cons_self
      rw [List.flatten_nil, List.nil_append, List.flatten_cons, List.append_assoc] at h
      exact hr₁ x hx ⟨S₂'.flatten ++ r₂, h.symm⟩
  | cons x S₁' ih =>
    cases S₂ with
    | nil =>
      exfalso
      have hx : x ∈ C := hS₁ x List.mem_cons_self
      rw [List.flatten_nil, List.nil_append, List.flatten_cons, List.append_assoc] at h
      exact hr₂ x hx ⟨S₁'.flatten ++ r₁, h⟩
    | cons y S₂' =>
      have hx : x ∈ C := hS₁ x List.mem_cons_self
      have hy : y ∈ C := hS₂ y List.mem_cons_self
      rw [List.flatten_cons, List.flatten_cons, List.append_assoc, List.append_assoc] at h
      obtain ⟨rfl, htail⟩ := hC.eq_of_append_eq hx hy h
      obtain ⟨hflat, hr⟩ := ih (S₂ := S₂') (fun z hz ↦ hS₁ z (List.mem_cons_of_mem _ hz))
        (fun z hz ↦ hS₂ z (List.mem_cons_of_mem _ hz)) htail
      exact ⟨by simp [hflat], hr⟩

/-- Every word admits a unique maximal factorization `w = u ++ r` with `u ∈ C∗` and no word of `C`
a prefix of `r`, whenever `C` is a prefix code. -/
theorem IsPrefixCode.existsUnique_maximal_kstar_prefix {α : Type v} {C : Language α}
    (hC : IsPrefixCode C) (w : List α) :
    ∃! p : List α × List α, p.1 ∈ C∗ ∧ (∀ x ∈ C, ¬ (x <+: p.2)) ∧ p.1 ++ p.2 = w := by
  suffices hex : ∃ u r, u ∈ C∗ ∧ (∀ x ∈ C, ¬ (x <+: r)) ∧ u ++ r = w by
    rcases hex with ⟨u, r, hu, hr, h⟩
    refine ⟨(u, r), ⟨hu, hr, h⟩, ?_⟩
    rintro ⟨u', r'⟩ ⟨hu', hr', h'⟩
    obtain ⟨rfl, rfl⟩ := hC.eq_of_maximal_kstar_prefix hu' hr' hu hr (h'.trans h.symm)
    rfl
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    classical
    by_cases hp : ∃ x ∈ C, x <+: w
    · rcases hp with ⟨x, hx, r, rfl⟩
      have hxne : x ≠ [] := hC.ne_nil hx
      have hlen : r.length < n := by
        have hxpos : 0 < x.length := List.length_pos_iff.mpr hxne
        rw [← hn, List.length_append]
        omega
      obtain ⟨u, r', hu, hr', hEq⟩ := ih r.length hlen r rfl
      refine ⟨x ++ u, r', append_mem_kstar (mem_kstar_of_mem hx) hu, hr', ?_⟩
      rw [List.append_assoc, hEq]
    · push Not at hp
      exact ⟨[], w, Language.nil_mem_kstar _, hp, rfl⟩

/-! ### Finite Automata with Translucent Words (Definitions `DefNFAwtw` and `DefnrNFAwtw`) -/

/-- Action taken by a (repetitive) finite automaton with translucent words upon reading the right
end-of-tape sentinel `◁`. -/
inductive SentinelAction (Q : Type u) : Type u where
  /-- Accept immediately on seeing `◁`. -/
  | accept : SentinelAction Q
  /-- Reject immediately on seeing `◁`. -/
  | reject : SentinelAction Q
  /-- Change into any state in `targets` and reposition the head at the left end of the tape. -/
  | goto (targets : Set Q) : SentinelAction Q

/-- A repetitive finite automaton with translucent words (`RNFAwtw`), generalizing both `NFAwtw`
(when `IsNonRepetitive`) and deterministic variants `RDFAwtw` / `DFAwtw` (when `IsDeterministic`),
following Definitions `DefNFAwtw` and `DefnrNFAwtw` of `arXiv:2507.15315`. -/
structure RNFAwtw (Q : Type u) (α : Type v) : Type (max u v) where
  /-- Set of initial states `I ⊆ Q`. -/
  init : Set Q
  /-- Translucency mapping `τ : Q → P_fin(Σ*)`. -/
  tau : Q → Language α
  /-- Letter transition function `δ : Q × Σ → P(Q)`. -/
  delta : Q → α → Set Q
  /-- End-of-tape sentinel transition `δ(q, ◁) ∈ P(Q) ∪ {Accept, Reject}`. -/
  sentinel : Q → SentinelAction Q
  /-- Each translucency set `τ(q)` is finite. -/
  tau_finite : ∀ q, (tau q : Set (List α)).Finite
  /-- Each translucency set `τ(q)` is a prefix code (empty or nonempty prefix-free). -/
  tau_prefixCode : ∀ q, IsPrefixCode (tau q)
  /-- No word in `τ(q)` starts with a letter readable in state `q`. -/
  tau_disjoint_readable : ∀ q u, u ∈ tau q → ∀ a, (delta q a).Nonempty → u.head? ≠ some a

namespace RNFAwtw

variable {Q : Type u} {α : Type v}

/-- The set `Σ_q^{(A)} = { a ∈ Σ | δ(q, a) ≠ ∅ }` of letters readable in state `q`. -/
def readableLetters (A : RNFAwtw Q α) (q : Q) : Set α :=
  { a | (A.delta q a).Nonempty }

/-- An `RNFAwtw` is non-repetitive (an `NFAwtw`) if on seeing `◁` it always halts, either accepting
or rejecting. -/
def IsNonRepetitive (A : RNFAwtw Q α) : Prop :=
  ∀ q, A.sentinel q = .accept ∨ A.sentinel q = .reject

/-- An `RNFAwtw` is deterministic (`RDFAwtw`, or `DFAwtw` when non-repetitive) if it has a unique
initial state and at most one target state for every transition. -/
def IsDeterministic (A : RNFAwtw Q α) : Prop :=
  (∃! q₀, q₀ ∈ A.init) ∧
    (∀ q a, (A.delta q a).Subsingleton) ∧
    (∀ q S, A.sentinel q = .goto S → S.Subsingleton)

/-- An `RNFAwtw` is `k`-cardinality-restricted if `|τ(q)| ≤ k` for every state `q`. -/
def IsCardRestricted (A : RNFAwtw Q α) (k : ℕ) : Prop :=
  ∀ q, (A.tau q : Set (List α)).ncard ≤ k

/-- An `RNFAwtw` is `ℓ`-length-restricted if every word in every `τ(q)` has length at most `ℓ`. -/
def IsLenRestricted (A : RNFAwtw Q α) (l : ℕ) : Prop :=
  ∀ q, ∀ u ∈ A.tau q, u.length ≤ l

/-- A finite automaton with translucent letters (`NFAwtl`) is a 1-length-restricted non-repetitive
`NFAwtw`. -/
def IsNFAwtl (A : RNFAwtw Q α) : Prop :=
  A.IsNonRepetitive ∧ A.IsLenRestricted 1

/-- A deterministic finite automaton with translucent letters (`DFAwtl`). -/
def IsDFAwtl (A : RNFAwtw Q α) : Prop :=
  A.IsNFAwtl ∧ A.IsDeterministic

/-- Configurations `Q · Σ* · ◁ ∪ {Accept, Reject}` of an `RNFAwtw`. -/
inductive Config (Q : Type u) (α : Type v) : Type (max u v) where
  /-- Active configuration `q w · ◁`. -/
  | state (q : Q) (w : List α) : Config Q α
  /-- Accepting halting configuration `Accept`. -/
  | accept : Config Q α
  /-- Rejecting halting configuration `Reject`. -/
  | reject : Config Q α
deriving DecidableEq

/-- The single-step computation relation `⊢_A` on configurations. -/
inductive Step (A : RNFAwtw Q α) : Config Q α → Config Q α → Prop where
  /-- Read and delete the first readable letter after a translucent prefix `u ∈ (τ(q))*`. -/
  | read {q q' : Q} {w u v : List α} {a : α}
      (hw : w = u ++ a :: v)
      (hu : u ∈ (A.tau q)∗)
      (hq' : q' ∈ A.delta q a) :
      Step A (.state q w) (.state q' (u ++ v))
  /-- Reject when the maximal translucent prefix is followed by an unreadable letter `a`. -/
  | rejectRead {q : Q} {w u v : List α} {a : α}
      (hw : w = u ++ a :: v)
      (hu : u ∈ (A.tau q)∗)
      (ha : A.delta q a = ∅)
      (hno : ∀ x ∈ A.tau q, ¬ (x <+: a :: v)) :
      Step A (.state q w) .reject
  /-- Accept on reaching `◁` with `w ∈ (τ(q))*` and `δ(q, ◁) = Accept`. -/
  | acceptSentinel {q : Q} {w : List α}
      (hw : w ∈ (A.tau q)∗)
      (hacc : A.sentinel q = .accept) :
      Step A (.state q w) .accept
  /-- Reject on reaching `◁` with `w ∈ (τ(q))*` and `δ(q, ◁) = Reject`. -/
  | rejectSentinel {q : Q} {w : List α}
      (hw : w ∈ (A.tau q)∗)
      (hrej : A.sentinel q = .reject) :
      Step A (.state q w) .reject
  /-- Repetitive state change on reaching `◁` with `w ∈ (τ(q))*` and `q' ∈ δ(q, ◁)`. -/
  | gotoSentinel {q q' : Q} {w : List α} {S : Set Q}
      (hw : w ∈ (A.tau q)∗)
      (hgoto : A.sentinel q = .goto S)
      (hq' : q' ∈ S) :
      Step A (.state q w) (.state q' w)

/-- Multi-step computation relation `⊢_A*`. -/
def Steps (A : RNFAwtw Q α) : Config Q α → Config Q α → Prop :=
  Relation.ReflTransGen A.Step

/-- Exact `n`-step computation relation `⊢_A^n`. -/
def StepsN (A : RNFAwtw Q α) : ℕ → Config Q α → Config Q α → Prop
  | 0, c₁, c₂ => c₁ = c₂
  | n + 1, c₁, c₂ => ∃ c, A.Step c₁ c ∧ StepsN A n c c₂

/-- The language `L(A)` accepted by `A`. -/
def language (A : RNFAwtw Q α) : Language α :=
  { w | ∃ q₀ ∈ A.init, A.Steps (.state q₀ w) .accept }

/-- `A` only accepts once it has read and deleted its entire input word. -/
def AcceptsOnlyEmpty (A : RNFAwtw Q α) : Prop :=
  ∀ q w, A.Step (.state q w) .accept → w = []

/-! ### Semantic API lemmas for `RNFAwtw` predicates and relations -/

theorem mem_readableLetters_iff (A : RNFAwtw Q α) (q : Q) (a : α) :
    a ∈ A.readableLetters q ↔ (A.delta q a).Nonempty := Iff.rfl

theorem isNonRepetitive_iff (A : RNFAwtw Q α) :
    A.IsNonRepetitive ↔ ∀ q, A.sentinel q = .accept ∨ A.sentinel q = .reject := Iff.rfl

theorem isDeterministic_iff (A : RNFAwtw Q α) :
    A.IsDeterministic ↔ (∃! q₀, q₀ ∈ A.init) ∧ (∀ q a, (A.delta q a).Subsingleton) ∧
      (∀ q S, A.sentinel q = .goto S → S.Subsingleton) := Iff.rfl

theorem isCardRestricted_iff (A : RNFAwtw Q α) (k : ℕ) :
    A.IsCardRestricted k ↔ ∀ q, (A.tau q : Set (List α)).ncard ≤ k := Iff.rfl

theorem isLenRestricted_iff (A : RNFAwtw Q α) (l : ℕ) :
    A.IsLenRestricted l ↔ ∀ q, ∀ u ∈ A.tau q, u.length ≤ l := Iff.rfl

theorem isNFAwtl_iff (A : RNFAwtw Q α) :
    A.IsNFAwtl ↔ A.IsNonRepetitive ∧ A.IsLenRestricted 1 := Iff.rfl

theorem isDFAwtl_iff (A : RNFAwtw Q α) :
    A.IsDFAwtl ↔ A.IsNFAwtl ∧ A.IsDeterministic := Iff.rfl

theorem steps_iff_reflTransGen (A : RNFAwtw Q α) {c₁ c₂ : Config Q α} :
    A.Steps c₁ c₂ ↔ Relation.ReflTransGen A.Step c₁ c₂ := Iff.rfl

theorem steps_refl (A : RNFAwtw Q α) (c : Config Q α) : A.Steps c c :=
  Relation.ReflTransGen.refl

theorem steps_single (A : RNFAwtw Q α) {c₁ c₂ : Config Q α} (h : A.Step c₁ c₂) :
    A.Steps c₁ c₂ :=
  Relation.ReflTransGen.single h

theorem steps_head (A : RNFAwtw Q α) {c₁ c₂ c₃ : Config Q α}
    (h₁ : A.Step c₁ c₂) (h₂ : A.Steps c₂ c₃) : A.Steps c₁ c₃ :=
  Relation.ReflTransGen.head h₁ h₂

theorem steps_trans (A : RNFAwtw Q α) {c₁ c₂ c₃ : Config Q α}
    (h₁ : A.Steps c₁ c₂) (h₂ : A.Steps c₂ c₃) : A.Steps c₁ c₃ :=
  Relation.ReflTransGen.trans h₁ h₂

theorem stepsN_zero_iff (A : RNFAwtw Q α) {c₁ c₂ : Config Q α} :
    A.StepsN 0 c₁ c₂ ↔ c₁ = c₂ := Iff.rfl

theorem stepsN_succ_iff (A : RNFAwtw Q α) {n : ℕ} {c₁ c₂ : Config Q α} :
    A.StepsN (n + 1) c₁ c₂ ↔ ∃ c, A.Step c₁ c ∧ A.StepsN n c c₂ := Iff.rfl

theorem mem_language_iff (A : RNFAwtw Q α) {w : List α} :
    w ∈ A.language ↔ ∃ q₀ ∈ A.init, A.Steps (.state q₀ w) .accept := Iff.rfl

theorem acceptsOnlyEmpty_iff (A : RNFAwtw Q α) :
    A.AcceptsOnlyEmpty ↔ ∀ q w, A.Step (.state q w) .accept → w = [] := Iff.rfl

/-! ### Operational lemmas for `RNFAwtw` -/

theorem tau_not_isPrefix_of_mem_delta (A : RNFAwtw Q α) {q q' : Q} {a : α}
    (hq' : q' ∈ A.delta q a) {x : List α} (hx : x ∈ A.tau q) (v : List α) :
    ¬ (x <+: a :: v) := by
  rintro ⟨r, hr⟩
  cases x with
  | nil => exact (A.tau_prefixCode q).ne_nil hx rfl
  | cons b x' =>
    simp only [List.cons_append, List.cons.injEq] at hr
    exact A.tau_disjoint_readable q (b :: x') hx a ⟨q', hq'⟩ (by simp [hr.1])

theorem step_read_unique_split (A : RNFAwtw Q α) {q q' : Q} {u₁ v₁ u₂ v₂ : List α} {a₁ a₂ : α}
    (hu₁ : u₁ ∈ (A.tau q)∗) (hq₁ : q' ∈ A.delta q a₁)
    (hu₂ : u₂ ∈ (A.tau q)∗) (hno₂ : ∀ x ∈ A.tau q, ¬ (x <+: a₂ :: v₂))
    (heq : u₁ ++ a₁ :: v₁ = u₂ ++ a₂ :: v₂) :
    u₁ = u₂ ∧ a₁ = a₂ ∧ v₁ = v₂ := by
  have hno₁ : ∀ x ∈ A.tau q, ¬ (x <+: a₁ :: v₁) :=
    fun x hx ↦ A.tau_not_isPrefix_of_mem_delta hq₁ hx v₁
  obtain ⟨rfl, htail⟩ := (A.tau_prefixCode q).eq_of_maximal_kstar_prefix hu₁ hno₁ hu₂ hno₂ heq
  exact ⟨rfl, (List.cons.inj htail).1, (List.cons.inj htail).2⟩

theorem not_mem_kstar_of_read (A : RNFAwtw Q α) {q q' : Q} {u v : List α} {a : α}
    (hu : u ∈ (A.tau q)∗) (hq' : q' ∈ A.delta q a) :
    u ++ a :: v ∉ (A.tau q)∗ := by
  intro hw
  have hno₁ : ∀ x ∈ A.tau q, ¬ (x <+: a :: v) :=
    fun x hx ↦ A.tau_not_isPrefix_of_mem_delta hq' hx v
  have hno₂ : ∀ x ∈ A.tau q, ¬ (x <+: ([] : List α)) := by
    intro x hx hp
    exact (A.tau_prefixCode q).ne_nil hx (List.prefix_nil.mp hp)
  have h := (A.tau_prefixCode q).eq_of_maximal_kstar_prefix hu hno₁ hw hno₂ (by simp)
  exact List.cons_ne_nil a v h.2

theorem not_mem_kstar_of_no_prefix (A : RNFAwtw Q α) {q : Q} {u v : List α} {a : α}
    (hu : u ∈ (A.tau q)∗) (hno : ∀ x ∈ A.tau q, ¬ (x <+: a :: v)) :
    u ++ a :: v ∉ (A.tau q)∗ := by
  intro hw
  have hno₂ : ∀ x ∈ A.tau q, ¬ (x <+: ([] : List α)) := by
    intro x hx hp
    exact (A.tau_prefixCode q).ne_nil hx (List.prefix_nil.mp hp)
  have h := (A.tau_prefixCode q).eq_of_maximal_kstar_prefix hu hno hw hno₂ (by simp)
  exact List.cons_ne_nil a v h.2

/-- **Lemma `LemAppend`** (`main.tex:334-338`, citing `[otto271]`): appending any word `w` to the
right of a letter-reading transition preserves the transition. -/
theorem step_append (A : RNFAwtw Q α) {q p : Q} {u v : List α} {a : α}
    (hu : u ∈ (A.tau q)∗) (ha : a ∈ A.readableLetters q)
    (hstep : A.Step (.state q (u ++ a :: v)) (.state p (u ++ v))) (w : List α) :
    A.Step (.state q (u ++ a :: (v ++ w))) (.state p (u ++ (v ++ w))) := by
  obtain ⟨q₁, hq₁⟩ := ha
  generalize hc : Config.state p (u ++ v) = c at hstep
  cases hstep with
  | read hw' hu' hp =>
    obtain ⟨rfl, rfl, rfl⟩ := A.step_read_unique_split hu' hp hu
      (fun x hx ↦ A.tau_not_isPrefix_of_mem_delta hq₁ hx v) hw'.symm
    cases hc
    exact Step.read rfl hu' hp
  | rejectRead _ _ _ _ => cases hc
  | acceptSentinel _ _ => cases hc
  | rejectSentinel _ _ => cases hc
  | gotoSentinel hw _ _ =>
    exact absurd hw (A.not_mem_kstar_of_read hu hq₁)

/-- For a deterministic `RNFAwtw`, the single-step computation relation is functional. -/
theorem IsDeterministic.step_deterministic {A : RNFAwtw Q α} (hdet : A.IsDeterministic)
    {c c₁ c₂ : Config Q α} (h₁ : A.Step c c₁) (h₂ : A.Step c c₂) : c₁ = c₂ := by
  cases h₁ with
  | read hw₁ hu₁ hq₁ =>
    cases h₂ with
    | read hw₂ hu₂ hq₂ =>
      obtain ⟨rfl, rfl, rfl⟩ := A.step_read_unique_split hu₁ hq₁ hu₂
        (fun x hx ↦ A.tau_not_isPrefix_of_mem_delta hq₂ hx _) (hw₁.symm.trans hw₂)
      rw [hdet.2.1 _ _ hq₁ hq₂]
    | rejectRead hw₂ hu₂ ha₂ hno₂ =>
      obtain ⟨rfl, rfl, rfl⟩ := A.step_read_unique_split hu₁ hq₁ hu₂ hno₂ (hw₁.symm.trans hw₂)
      rw [ha₂] at hq₁
      exact hq₁.elim
    | acceptSentinel hw₂ _ => exact absurd (hw₁ ▸ hw₂) (A.not_mem_kstar_of_read hu₁ hq₁)
    | rejectSentinel hw₂ _ => exact absurd (hw₁ ▸ hw₂) (A.not_mem_kstar_of_read hu₁ hq₁)
    | gotoSentinel hw₂ _ _ => exact absurd (hw₁ ▸ hw₂) (A.not_mem_kstar_of_read hu₁ hq₁)
  | rejectRead hw₁ hu₁ ha₁ hno₁ =>
    cases h₂ with
    | read hw₂ hu₂ hq₂ =>
      obtain ⟨rfl, rfl, rfl⟩ := A.step_read_unique_split hu₂ hq₂ hu₁ hno₁ (hw₂.symm.trans hw₁)
      rw [ha₁] at hq₂
      exact hq₂.elim
    | rejectRead _ _ _ _ => rfl
    | acceptSentinel hw₂ _ => exact absurd (hw₁ ▸ hw₂) (A.not_mem_kstar_of_no_prefix hu₁ hno₁)
    | rejectSentinel hw₂ _ => exact absurd (hw₁ ▸ hw₂) (A.not_mem_kstar_of_no_prefix hu₁ hno₁)
    | gotoSentinel hw₂ _ _ => exact absurd (hw₁ ▸ hw₂) (A.not_mem_kstar_of_no_prefix hu₁ hno₁)
  | acceptSentinel hw₁ hacc₁ =>
    cases h₂ with
    | read hw₂ hu₂ hq₂ => exact absurd (hw₂ ▸ hw₁) (A.not_mem_kstar_of_read hu₂ hq₂)
    | rejectRead hw₂ hu₂ _ hno₂ => exact absurd (hw₂ ▸ hw₁) (A.not_mem_kstar_of_no_prefix hu₂ hno₂)
    | acceptSentinel _ _ => rfl
    | rejectSentinel _ hrej₂ => simp [hacc₁] at hrej₂
    | gotoSentinel _ hgoto₂ _ => simp [hacc₁] at hgoto₂
  | rejectSentinel hw₁ hrej₁ =>
    cases h₂ with
    | read hw₂ hu₂ hq₂ => exact absurd (hw₂ ▸ hw₁) (A.not_mem_kstar_of_read hu₂ hq₂)
    | rejectRead hw₂ hu₂ _ hno₂ => exact absurd (hw₂ ▸ hw₁) (A.not_mem_kstar_of_no_prefix hu₂ hno₂)
    | acceptSentinel _ hacc₂ => simp [hrej₁] at hacc₂
    | rejectSentinel _ _ => rfl
    | gotoSentinel _ hgoto₂ _ => simp [hrej₁] at hgoto₂
  | gotoSentinel hw₁ hgoto₁ hq₁ =>
    cases h₂ with
    | read hw₂ hu₂ hq₂ => exact absurd (hw₂ ▸ hw₁) (A.not_mem_kstar_of_read hu₂ hq₂)
    | rejectRead hw₂ hu₂ _ hno₂ => exact absurd (hw₂ ▸ hw₁) (A.not_mem_kstar_of_no_prefix hu₂ hno₂)
    | acceptSentinel _ hacc₂ => simp [hgoto₁] at hacc₂
    | rejectSentinel _ hrej₂ => simp [hgoto₁] at hrej₂
    | gotoSentinel _ hgoto₂ hq₂ =>
      rw [hgoto₁] at hgoto₂
      injection hgoto₂ with hS
      subst hS
      rw [hdet.2.2 _ _ hgoto₁ hq₁ hq₂]

theorem no_step_from_accept (A : RNFAwtw Q α) (c : Config Q α) : ¬ A.Step .accept c := by
  intro h; cases h

theorem no_step_from_reject (A : RNFAwtw Q α) (c : Config Q α) : ¬ A.Step .reject c := by
  intro h; cases h

theorem steps_from_reject_iff (A : RNFAwtw Q α) {c : Config Q α} :
    A.Steps .reject c ↔ c = .reject := by
  constructor
  · intro h
    cases h using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head hs _ => exact absurd hs (A.no_step_from_reject _)
  · rintro rfl; exact Relation.ReflTransGen.refl

theorem steps_from_accept_iff (A : RNFAwtw Q α) {c : Config Q α} :
    A.Steps .accept c ↔ c = .accept := by
  constructor
  · intro h
    cases h using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head hs _ => exact absurd hs (A.no_step_from_accept _)
  · rintro rfl; exact Relation.ReflTransGen.refl

theorem steps_iff_exists_stepsN (A : RNFAwtw Q α) {c₁ c₂ : Config Q α} :
    A.Steps c₁ c₂ ↔ ∃ n, A.StepsN n c₁ c₂ := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, rfl⟩
    | head hs _ ih =>
      rcases ih with ⟨n, hn⟩
      exact ⟨n + 1, _, hs, hn⟩
  · rintro ⟨n, hn⟩
    induction n generalizing c₁ with
    | zero => exact hn ▸ Relation.ReflTransGen.refl
    | succ n ih =>
      rcases hn with ⟨c, hs, hn'⟩
      exact Relation.ReflTransGen.head hs (ih hn')

theorem stepsN_trans (A : RNFAwtw Q α) {m n : ℕ} {c₁ c₂ c₃ : Config Q α}
    (h₁ : A.StepsN m c₁ c₂) (h₂ : A.StepsN n c₂ c₃) : A.StepsN (m + n) c₁ c₃ := by
  induction m generalizing c₁ with
  | zero => simpa [StepsN] using h₁ ▸ h₂
  | succ m ih =>
    rcases h₁ with ⟨c, hs, h₁'⟩
    rw [Nat.succ_add]
    exact ⟨c, hs, ih h₁'⟩

theorem IsDeterministic.stepsN_deterministic {A : RNFAwtw Q α} (hdet : A.IsDeterministic)
    {n : ℕ} {c c₁ c₂ : Config Q α} (h₁ : A.StepsN n c c₁) (h₂ : A.StepsN n c c₂) :
    c₁ = c₂ := by
  induction n generalizing c with
  | zero => exact h₁.symm.trans h₂
  | succ n ih =>
    rcases h₁ with ⟨c₁', hs₁, h₁'⟩
    rcases h₂ with ⟨c₂', hs₂, h₂'⟩
    obtain rfl := hdet.step_deterministic hs₁ hs₂
    exact ih h₁' h₂'

theorem IsDeterministic.not_steps_accept_of_steps_reject {A : RNFAwtw Q α}
    (hdet : A.IsDeterministic) {c : Config Q α} (hrej : A.Steps c .reject) :
    ¬ A.Steps c .accept := by
  intro hacc
  rw [steps_iff_exists_stepsN] at hrej hacc
  rcases hrej with ⟨m, hm⟩
  rcases hacc with ⟨n, hn⟩
  induction m generalizing c n with
  | zero =>
    subst hm
    have hEq := (A.steps_from_reject_iff).mp ((A.steps_iff_exists_stepsN).mpr ⟨n, hn⟩)
    cases hEq
  | succ m ih =>
    rcases hm with ⟨c₁, hs₁, hm'⟩
    cases n with
    | zero =>
      subst hn
      exact A.no_step_from_accept _ hs₁
    | succ n =>
      rcases hn with ⟨c₂, hs₂, hn'⟩
      obtain rfl := hdet.step_deterministic hs₁ hs₂
      exact ih hm' (n := n) hn'

theorem IsDeterministic.steps_of_steps_accept {A : RNFAwtw Q α} (hdet : A.IsDeterministic)
    {c c₁ : Config Q α} (h₁ : A.Steps c c₁) (hacc : A.Steps c .accept) :
    A.Steps c₁ .accept := by
  rw [steps_iff_exists_stepsN] at h₁ hacc
  rcases h₁ with ⟨m, hm⟩
  rcases hacc with ⟨n, hn⟩
  induction m generalizing c n with
  | zero =>
    subst hm
    exact (A.steps_iff_exists_stepsN).mpr ⟨n, hn⟩
  | succ m ih =>
    rcases hm with ⟨c', hs₁, hm'⟩
    cases n with
    | zero =>
      subst hn
      exact absurd hs₁ (A.no_step_from_accept _)
    | succ n =>
      rcases hn with ⟨c'', hs₂, hn'⟩
      obtain rfl := hdet.step_deterministic hs₁ hs₂
      exact ih hm' (n := n) hn'

theorem stepsN_split (A : RNFAwtw Q α) {m n : ℕ} {c₁ c₃ : Config Q α}
    (h : A.StepsN (m + n) c₁ c₃) : ∃ c₂, A.StepsN m c₁ c₂ ∧ A.StepsN n c₂ c₃ := by
  induction m generalizing c₁ with
  | zero => exact ⟨c₁, rfl, by simpa using h⟩
  | succ m ih =>
    rw [Nat.succ_add] at h
    rcases h with ⟨c, hs, h'⟩
    obtain ⟨c₂, h₁, h₂⟩ := ih h'
    exact ⟨c₂, ⟨c, hs, h₁⟩, h₂⟩

theorem IsDeterministic.not_steps_accept_of_cycle {A : RNFAwtw Q α} (hdet : A.IsDeterministic)
    {c : Config Q α} {k : ℕ} (hk : 0 < k) (hcyc : A.StepsN k c c) :
    ¬ A.Steps c .accept := by
  intro hacc
  rw [steps_iff_exists_stepsN] at hacc
  rcases hacc with ⟨n, hn⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hkn : k ≤ n
    · obtain ⟨c', h1, h2⟩ := A.stepsN_split (m := k) (n := n - k) (by rwa [Nat.add_sub_of_le hkn])
      obtain rfl := hdet.stepsN_deterministic hcyc h1
      exact ih (n - k) (by omega) h2
    · obtain ⟨c', h1, h2⟩ := A.stepsN_split (m := n) (n := k - n)
        (by rwa [Nat.add_sub_of_le (le_of_not_ge hkn)])
      obtain rfl := hdet.stepsN_deterministic hn h1
      cases hkn' : k - n with
      | zero => omega
      | succ d =>
        rw [hkn'] at h2
        rcases h2 with ⟨c'', hs, _⟩
        exact A.no_step_from_accept c'' hs

/-! ### Reindexing and disjoint union of `RNFAwtw`s -/

/-- Reindex the state space of an `RNFAwtw` along an equivalence `Q ≃ Q'`. -/
def reindex {Q' : Type w} (A : RNFAwtw Q α) (e : Q ≃ Q') : RNFAwtw Q' α where
  init := e '' A.init
  tau q' := A.tau (e.symm q')
  delta q' a := e '' A.delta (e.symm q') a
  sentinel q' := match A.sentinel (e.symm q') with
    | .accept => .accept
    | .reject => .reject
    | .goto S => .goto (e '' S)
  tau_finite q' := A.tau_finite (e.symm q')
  tau_prefixCode q' := A.tau_prefixCode (e.symm q')
  tau_disjoint_readable q' u hu a hne := by
    rcases hne with ⟨_, q₁, hq₁, rfl⟩
    exact A.tau_disjoint_readable (e.symm q') u hu a ⟨q₁, hq₁⟩

/-- Map a configuration along a state function. -/
def Config.mapState {Q' : Type w} (e : Q → Q') : Config Q α → Config Q' α
  | .state q w => .state (e q) w
  | .accept => .accept
  | .reject => .reject

private theorem mapState_injective {Q' : Type w} {e : Q → Q'} (he : Function.Injective e) :
    Function.Injective (Config.mapState (α := α) e) := by
  intro c₁ c₂ h
  cases c₁ <;> cases c₂ <;> simp only [Config.mapState, reduceCtorEq] at h
  · exact congrArg₂ Config.state (he (Config.state.inj h).1) (Config.state.inj h).2
  · rfl
  · rfl

theorem step_reindex_iff {Q' : Type w} (A : RNFAwtw Q α) (e : Q ≃ Q')
    {c₁ c₂ : Config Q α} :
    (A.reindex e).Step (c₁.mapState e) (c₂.mapState e) ↔ A.Step c₁ c₂ := by
  constructor
  · intro h
    cases c₁ with
    | accept => exact absurd h ((A.reindex e).no_step_from_accept _)
    | reject => exact absurd h ((A.reindex e).no_step_from_reject _)
    | state q w =>
      generalize hd : c₂.mapState e = d at h
      cases h with
      | read hw hu hq' =>
        simp only [reindex, Equiv.symm_apply_apply, Set.mem_image] at hu hq'
        rcases hq' with ⟨q₁, hq₁, rfl⟩
        have hc₂ : c₂ = .state q₁ _ := mapState_injective e.injective hd
        subst hc₂
        exact Step.read hw hu hq₁
      | rejectRead hw hu ha hno =>
        simp only [reindex, Equiv.symm_apply_apply] at hu ha hno
        have hc₂ : c₂ = .reject := mapState_injective e.injective hd
        subst hc₂
        exact Step.rejectRead hw hu (Set.image_eq_empty.mp ha) hno
      | acceptSentinel hw hacc =>
        simp only [reindex, Equiv.symm_apply_apply] at hw hacc
        have hc₂ : c₂ = .accept := mapState_injective e.injective hd
        subst hc₂
        cases hs : A.sentinel q <;> simp [hs] at hacc
        exact Step.acceptSentinel hw hs
      | rejectSentinel hw hrej =>
        simp only [reindex, Equiv.symm_apply_apply] at hw hrej
        have hc₂ : c₂ = .reject := mapState_injective e.injective hd
        subst hc₂
        cases hs : A.sentinel q <;> simp [hs] at hrej
        exact Step.rejectSentinel hw hs
      | gotoSentinel hw hgoto hq' =>
        simp only [reindex, Equiv.symm_apply_apply] at hw hgoto
        cases hs : A.sentinel q with
        | accept => simp [hs] at hgoto
        | reject => simp [hs] at hgoto
        | goto S₀ =>
          simp only [hs, SentinelAction.goto.injEq] at hgoto
          subst hgoto
          rcases hq' with ⟨q₁, hq₁, rfl⟩
          have hc₂ : c₂ = .state q₁ w := mapState_injective e.injective hd
          subst hc₂
          exact Step.gotoSentinel hw hs hq₁
  · intro h
    cases h with
    | read hw hu hq' =>
      exact Step.read hw (by simpa [reindex] using hu)
        (show e _ ∈ e '' A.delta (e.symm (e _)) _ from ⟨_, by simpa using hq', rfl⟩)
    | rejectRead hw hu ha hno =>
      exact Step.rejectRead hw (by simpa [reindex] using hu) (by simp [reindex, ha])
        (by simpa [reindex] using hno)
    | acceptSentinel hw hacc =>
      exact Step.acceptSentinel (by simpa [reindex] using hw) (by simp [reindex, hacc])
    | rejectSentinel hw hrej =>
      exact Step.rejectSentinel (by simpa [reindex] using hw) (by simp [reindex, hrej])
    | gotoSentinel hw hgoto hq' =>
      exact Step.gotoSentinel (S := e '' _) (by simpa [reindex] using hw)
        (by simp [reindex, hgoto]) ⟨_, hq', rfl⟩

theorem language_reindex {Q' : Type w} (A : RNFAwtw Q α) (e : Q ≃ Q') :
    (A.reindex e).language = A.language := by
  have hinv : ∀ c' : Config Q' α, (c'.mapState e.symm).mapState e = c' := by
    intro c'; cases c' <;> simp [Config.mapState]
  have hsteps : ∀ c₁ c₂ : Config Q α,
      (A.reindex e).Steps (c₁.mapState e) (c₂.mapState e) ↔ A.Steps c₁ c₂ := by
    intro c₁ c₂
    constructor
    · intro h
      generalize hc₁ : c₁.mapState e = d₁ at h
      generalize hc₂ : c₂.mapState e = d₂ at h
      induction h using Relation.ReflTransGen.head_induction_on generalizing c₁ with
      | refl =>
        have : c₁ = c₂ := mapState_injective e.injective (hc₁.trans hc₂.symm)
        subst this
        exact Relation.ReflTransGen.refl
      | @head d₁ d' hs _ ih =>
        subst hc₁
        have hstep' : A.Step c₁ (d'.mapState e.symm) := by
          rw [← A.step_reindex_iff e, hinv]
          exact hs
        exact Relation.ReflTransGen.head hstep' (ih (d'.mapState e.symm) (hinv d'))
    · intro h
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl => exact Relation.ReflTransGen.refl
      | head hs _ ih => exact Relation.ReflTransGen.head ((A.step_reindex_iff e).mpr hs) ih
  ext w
  constructor
  · rintro ⟨q₀', ⟨q₀, hq₀, rfl⟩, hst⟩
    exact ⟨q₀, hq₀, (hsteps (.state q₀ w) .accept).mp hst⟩
  · rintro ⟨q₀, hq₀, hst⟩
    exact ⟨e q₀, ⟨q₀, hq₀, rfl⟩, (hsteps (.state q₀ w) .accept).mpr hst⟩

theorem reindex_isNonRepetitive {Q' : Type w} {A : RNFAwtw Q α} (h : A.IsNonRepetitive)
    (e : Q ≃ Q') : (A.reindex e).IsNonRepetitive := by
  intro q'
  rcases h (e.symm q') with hs | hs <;> simp [reindex, hs]

theorem reindex_isDeterministic {Q' : Type w} {A : RNFAwtw Q α} (h : A.IsDeterministic)
    (e : Q ≃ Q') : (A.reindex e).IsDeterministic := by
  rcases h with ⟨⟨q₀, hq₀, huniq⟩, hδ, hs⟩
  refine ⟨⟨e q₀, ⟨q₀, hq₀, rfl⟩, ?_⟩, ?_, ?_⟩
  · rintro q' ⟨q, hq, rfl⟩
    rw [huniq q hq]
  · intro q' a x hx y hy
    rcases hx with ⟨x₀, hx₀, rfl⟩
    rcases hy with ⟨y₀, hy₀, rfl⟩
    rw [hδ (e.symm q') a hx₀ hy₀]
  · intro q' S hS x hx y hy
    simp only [reindex] at hS
    cases hsent : A.sentinel (e.symm q') with
    | accept => simp [hsent] at hS
    | reject => simp [hsent] at hS
    | goto S₀ =>
      simp only [hsent, SentinelAction.goto.injEq] at hS
      subst hS
      rcases hx with ⟨x₀, hx₀, rfl⟩
      rcases hy with ⟨y₀, hy₀, rfl⟩
      rw [hs (e.symm q') S₀ hsent hx₀ hy₀]

theorem reindex_isLenRestricted {Q' : Type w} {A : RNFAwtw Q α} {l : ℕ}
    (h : A.IsLenRestricted l) (e : Q ≃ Q') : (A.reindex e).IsLenRestricted l :=
  fun q' u hu ↦ h (e.symm q') u hu

/-- Disjoint union of two `RNFAwtw`s over the same alphabet. -/
def union {Q₁ : Type u} {Q₂ : Type w} (A₁ : RNFAwtw Q₁ α) (A₂ : RNFAwtw Q₂ α) :
    RNFAwtw (Q₁ ⊕ Q₂) α where
  init := Sum.inl '' A₁.init ∪ Sum.inr '' A₂.init
  tau
    | .inl q => A₁.tau q
    | .inr q => A₂.tau q
  delta
    | .inl q, a => Sum.inl '' A₁.delta q a
    | .inr q, a => Sum.inr '' A₂.delta q a
  sentinel
    | .inl q => match A₁.sentinel q with
      | .accept => .accept
      | .reject => .reject
      | .goto S => .goto (Sum.inl '' S)
    | .inr q => match A₂.sentinel q with
      | .accept => .accept
      | .reject => .reject
      | .goto S => .goto (Sum.inr '' S)
  tau_finite
    | .inl q => A₁.tau_finite q
    | .inr q => A₂.tau_finite q
  tau_prefixCode
    | .inl q => A₁.tau_prefixCode q
    | .inr q => A₂.tau_prefixCode q
  tau_disjoint_readable
    | .inl q, u, hu, a, ⟨_, q₁, hq₁, rfl⟩ => A₁.tau_disjoint_readable q u hu a ⟨q₁, hq₁⟩
    | .inr q, u, hu, a, ⟨_, q₂, hq₂, rfl⟩ => A₂.tau_disjoint_readable q u hu a ⟨q₂, hq₂⟩

theorem union_isNonRepetitive {Q₁ : Type u} {Q₂ : Type w} {A₁ : RNFAwtw Q₁ α}
    {A₂ : RNFAwtw Q₂ α} (h₁ : A₁.IsNonRepetitive) (h₂ : A₂.IsNonRepetitive) :
    (A₁.union A₂).IsNonRepetitive := by
  rintro (q | q)
  · rcases h₁ q with hs | hs <;> simp [union, hs]
  · rcases h₂ q with hs | hs <;> simp [union, hs]

theorem union_isLenRestricted {Q₁ : Type u} {Q₂ : Type w} {A₁ : RNFAwtw Q₁ α}
    {A₂ : RNFAwtw Q₂ α} {l : ℕ} (h₁ : A₁.IsLenRestricted l) (h₂ : A₂.IsLenRestricted l) :
    (A₁.union A₂).IsLenRestricted l := by
  rintro (q | q) u hu
  · exact h₁ q u hu
  · exact h₂ q u hu

private theorem union_step_inl {Q₁ : Type u} {Q₂ : Type w} (A₁ : RNFAwtw Q₁ α)
    (A₂ : RNFAwtw Q₂ α) {q : Q₁} {w : List α} {c : Config (Q₁ ⊕ Q₂) α}
    (h : (A₁.union A₂).Step (.state (.inl q) w) c) :
    ∃ c₁ : Config Q₁ α, c = c₁.mapState Sum.inl ∧ A₁.Step (.state q w) c₁ := by
  cases h with
  | read hw hu hq' =>
    rcases hq' with ⟨q₁, hq₁, rfl⟩
    exact ⟨.state q₁ _, rfl, Step.read hw hu hq₁⟩
  | rejectRead hw hu ha hno =>
    exact ⟨.reject, rfl, Step.rejectRead hw hu (Set.image_eq_empty.mp ha) hno⟩
  | acceptSentinel hw hacc =>
    cases hs : A₁.sentinel q <;> simp [union, hs] at hacc
    exact ⟨.accept, rfl, Step.acceptSentinel hw hs⟩
  | rejectSentinel hw hrej =>
    cases hs : A₁.sentinel q <;> simp [union, hs] at hrej
    exact ⟨.reject, rfl, Step.rejectSentinel hw hs⟩
  | gotoSentinel hw hgoto hq' =>
    cases hs : A₁.sentinel q with
    | accept => simp [union, hs] at hgoto
    | reject => simp [union, hs] at hgoto
    | goto S₀ =>
      simp only [union, hs, SentinelAction.goto.injEq] at hgoto
      subst hgoto
      rcases hq' with ⟨q₁, hq₁, rfl⟩
      exact ⟨.state q₁ _, rfl, Step.gotoSentinel hw hs hq₁⟩

private theorem union_step_inr {Q₁ : Type u} {Q₂ : Type w} (A₁ : RNFAwtw Q₁ α)
    (A₂ : RNFAwtw Q₂ α) {q : Q₂} {w : List α} {c : Config (Q₁ ⊕ Q₂) α}
    (h : (A₁.union A₂).Step (.state (.inr q) w) c) :
    ∃ c₂ : Config Q₂ α, c = c₂.mapState Sum.inr ∧ A₂.Step (.state q w) c₂ := by
  cases h with
  | read hw hu hq' =>
    rcases hq' with ⟨q₂, hq₂, rfl⟩
    exact ⟨.state q₂ _, rfl, Step.read hw hu hq₂⟩
  | rejectRead hw hu ha hno =>
    exact ⟨.reject, rfl, Step.rejectRead hw hu (Set.image_eq_empty.mp ha) hno⟩
  | acceptSentinel hw hacc =>
    cases hs : A₂.sentinel q <;> simp [union, hs] at hacc
    exact ⟨.accept, rfl, Step.acceptSentinel hw hs⟩
  | rejectSentinel hw hrej =>
    cases hs : A₂.sentinel q <;> simp [union, hs] at hrej
    exact ⟨.reject, rfl, Step.rejectSentinel hw hs⟩
  | gotoSentinel hw hgoto hq' =>
    cases hs : A₂.sentinel q with
    | accept => simp [union, hs] at hgoto
    | reject => simp [union, hs] at hgoto
    | goto S₀ =>
      simp only [union, hs, SentinelAction.goto.injEq] at hgoto
      subst hgoto
      rcases hq' with ⟨q₂, hq₂, rfl⟩
      exact ⟨.state q₂ _, rfl, Step.gotoSentinel hw hs hq₂⟩

private theorem step_union_of_inl {Q₁ : Type u} {Q₂ : Type w} (A₁ : RNFAwtw Q₁ α)
    (A₂ : RNFAwtw Q₂ α) {c₁ c₂ : Config Q₁ α} (h : A₁.Step c₁ c₂) :
    (A₁.union A₂).Step (c₁.mapState Sum.inl) (c₂.mapState Sum.inl) := by
  cases h with
  | read hw hu hq' => exact Step.read hw hu ⟨_, hq', rfl⟩
  | rejectRead hw hu ha hno => exact Step.rejectRead hw hu (by simp [union, ha]) hno
  | acceptSentinel hw hacc => exact Step.acceptSentinel hw (by simp [union, hacc])
  | rejectSentinel hw hrej => exact Step.rejectSentinel hw (by simp [union, hrej])
  | gotoSentinel hw hgoto hq' =>
    exact Step.gotoSentinel (S := Sum.inl '' _) hw (by simp [union, hgoto]) ⟨_, hq', rfl⟩

private theorem step_union_of_inr {Q₁ : Type u} {Q₂ : Type w} (A₁ : RNFAwtw Q₁ α)
    (A₂ : RNFAwtw Q₂ α) {c₁ c₂ : Config Q₂ α} (h : A₂.Step c₁ c₂) :
    (A₁.union A₂).Step (c₁.mapState Sum.inr) (c₂.mapState Sum.inr) := by
  cases h with
  | read hw hu hq' => exact Step.read hw hu ⟨_, hq', rfl⟩
  | rejectRead hw hu ha hno => exact Step.rejectRead hw hu (by simp [union, ha]) hno
  | acceptSentinel hw hacc => exact Step.acceptSentinel hw (by simp [union, hacc])
  | rejectSentinel hw hrej => exact Step.rejectSentinel hw (by simp [union, hrej])
  | gotoSentinel hw hgoto hq' =>
    exact Step.gotoSentinel (S := Sum.inr '' _) hw (by simp [union, hgoto]) ⟨_, hq', rfl⟩

theorem language_union {Q₁ : Type u} {Q₂ : Type w} (A₁ : RNFAwtw Q₁ α) (A₂ : RNFAwtw Q₂ α) :
    (A₁.union A₂).language = A₁.language + A₂.language := by
  have hleft : ∀ c₁ : Config Q₁ α,
      (A₁.union A₂).Steps (c₁.mapState Sum.inl) .accept ↔ A₁.Steps c₁ .accept := by
    intro c₁
    constructor
    · intro h
      generalize hd : c₁.mapState Sum.inl = d at h
      induction h using Relation.ReflTransGen.head_induction_on generalizing c₁ with
      | refl =>
        cases c₁ <;> simp [Config.mapState] at hd
        exact Relation.ReflTransGen.refl
      | head hs _ ih =>
        cases c₁ with
        | accept => exact Relation.ReflTransGen.refl
        | reject =>
          simp only [Config.mapState] at hd
          subst hd
          exact absurd hs ((A₁.union A₂).no_step_from_reject _)
        | state q w =>
          simp only [Config.mapState] at hd
          subst hd
          obtain ⟨c₁', rfl, hs₁⟩ := union_step_inl A₁ A₂ hs
          exact Relation.ReflTransGen.head hs₁ (ih c₁' rfl)
    · intro h
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl => exact Relation.ReflTransGen.refl
      | head hs _ ih => exact Relation.ReflTransGen.head (step_union_of_inl A₁ A₂ hs) ih
  have hright : ∀ c₂ : Config Q₂ α,
      (A₁.union A₂).Steps (c₂.mapState Sum.inr) .accept ↔ A₂.Steps c₂ .accept := by
    intro c₂
    constructor
    · intro h
      generalize hd : c₂.mapState Sum.inr = d at h
      induction h using Relation.ReflTransGen.head_induction_on generalizing c₂ with
      | refl =>
        cases c₂ <;> simp [Config.mapState] at hd
        exact Relation.ReflTransGen.refl
      | head hs _ ih =>
        cases c₂ with
        | accept => exact Relation.ReflTransGen.refl
        | reject =>
          simp only [Config.mapState] at hd
          subst hd
          exact absurd hs ((A₁.union A₂).no_step_from_reject _)
        | state q w =>
          simp only [Config.mapState] at hd
          subst hd
          obtain ⟨c₂', rfl, hs₂⟩ := union_step_inr A₁ A₂ hs
          exact Relation.ReflTransGen.head hs₂ (ih c₂' rfl)
    · intro h
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl => exact Relation.ReflTransGen.refl
      | head hs _ ih => exact Relation.ReflTransGen.head (step_union_of_inr A₁ A₂ hs) ih
  ext w
  rw [Language.mem_add]
  constructor
  · rintro ⟨q₀, hq₀ | hq₀, hst⟩
    · rcases hq₀ with ⟨q₁, hq₁, rfl⟩
      exact Or.inl ⟨q₁, hq₁, (hleft (.state q₁ w)).mp hst⟩
    · rcases hq₀ with ⟨q₂, hq₂, rfl⟩
      exact Or.inr ⟨q₂, hq₂, (hright (.state q₂ w)).mp hst⟩
  · rintro (⟨q₁, hq₁, hst⟩ | ⟨q₂, hq₂, hst⟩)
    · exact ⟨.inl q₁, Or.inl ⟨q₁, hq₁, rfl⟩, (hleft (.state q₁ w)).mpr hst⟩
    · exact ⟨.inr q₂, Or.inr ⟨q₂, hq₂, rfl⟩, (hright (.state q₂ w)).mpr hst⟩

end RNFAwtw

/-! ### Language classes -/

/-- Class `L(RNFAwtw)` of languages accepted by repetitive `NFAwtw`s over `α`. -/
def ClassRNFAwtw (α : Type v) : Set (Language α) :=
  { L | ∃ (Q : Type) (_ : Finite Q) (A : RNFAwtw Q α), A.language = L }

/-- Class `L(RDFAwtw)` of languages accepted by repetitive `DFAwtw`s over `α`. -/
def ClassRDFAwtw (α : Type v) : Set (Language α) :=
  { L | ∃ (Q : Type) (_ : Finite Q) (A : RNFAwtw Q α), A.IsDeterministic ∧ A.language = L }

/-- Class `L(NFAwtw)` of languages accepted by non-repetitive `NFAwtw`s over `α`. -/
def ClassNFAwtw (α : Type v) : Set (Language α) :=
  { L | ∃ (Q : Type) (_ : Finite Q) (A : RNFAwtw Q α), A.IsNonRepetitive ∧ A.language = L }

/-- Class `L(DFAwtw)` of languages accepted by non-repetitive `DFAwtw`s over `α`. -/
def ClassDFAwtw (α : Type v) : Set (Language α) :=
  { L | ∃ (Q : Type) (_ : Finite Q) (A : RNFAwtw Q α),
      A.IsNonRepetitive ∧ A.IsDeterministic ∧ A.language = L }

/-- Class `L(NFAwtl)` of languages accepted by `NFAwtl`s (1-length-restricted `NFAwtw`s). -/
def ClassNFAwtl (α : Type v) : Set (Language α) :=
  { L | ∃ (Q : Type) (_ : Finite Q) (A : RNFAwtw Q α), A.IsNFAwtl ∧ A.language = L }

/-- Class `L(DFAwtl)` of languages accepted by `DFAwtl`s (1-length-restricted `DFAwtw`s). -/
def ClassDFAwtl (α : Type v) : Set (Language α) :=
  { L | ∃ (Q : Type) (_ : Finite Q) (A : RNFAwtw Q α), A.IsDFAwtl ∧ A.language = L }

theorem classDFAwtl_subset_classNFAwtl (α : Type v) : ClassDFAwtl α ⊆ ClassNFAwtl α := by
  rintro L ⟨Q, hQ, A, h, rfl⟩
  exact ⟨Q, hQ, A, h.1, rfl⟩

theorem classNFAwtl_subset_classNFAwtw (α : Type v) : ClassNFAwtl α ⊆ ClassNFAwtw α := by
  rintro L ⟨Q, hQ, A, h, rfl⟩
  exact ⟨Q, hQ, A, h.1, rfl⟩

theorem classDFAwtw_subset_classNFAwtw (α : Type v) : ClassDFAwtw α ⊆ ClassNFAwtw α := by
  rintro L ⟨Q, hQ, A, hnr, _, rfl⟩
  exact ⟨Q, hQ, A, hnr, rfl⟩

theorem classDFAwtw_subset_classRDFAwtw (α : Type v) : ClassDFAwtw α ⊆ ClassRDFAwtw α := by
  rintro L ⟨Q, hQ, A, _, hdet, rfl⟩
  exact ⟨Q, hQ, A, hdet, rfl⟩

theorem classNFAwtw_subset_classRNFAwtw (α : Type v) : ClassNFAwtw α ⊆ ClassRNFAwtw α := by
  rintro L ⟨Q, hQ, A, _, rfl⟩
  exact ⟨Q, hQ, A, rfl⟩

theorem classRDFAwtw_subset_classRNFAwtw (α : Type v) : ClassRDFAwtw α ⊆ ClassRNFAwtw α := by
  rintro L ⟨Q, hQ, A, _, rfl⟩
  exact ⟨Q, hQ, A, rfl⟩

theorem classRNFAwtw_add {α : Type v} {L₁ L₂ : Language α}
    (h₁ : L₁ ∈ ClassRNFAwtw α) (h₂ : L₂ ∈ ClassRNFAwtw α) : L₁ + L₂ ∈ ClassRNFAwtw α := by
  rcases h₁ with ⟨Q₁, hQ₁, A₁, rfl⟩
  rcases h₂ with ⟨Q₂, hQ₂, A₂, rfl⟩
  exact ⟨Q₁ ⊕ Q₂, inferInstance, A₁.union A₂, A₁.language_union A₂⟩

theorem mem_classRNFAwtw_iff {α : Type v} {L : Language α} :
    L ∈ ClassRNFAwtw α ↔ ∃ (Q : Type) (_ : Finite Q) (A : RNFAwtw Q α), A.language = L :=
  Iff.rfl

theorem mem_classRDFAwtw_iff {α : Type v} {L : Language α} :
    L ∈ ClassRDFAwtw α ↔
      ∃ (Q : Type) (_ : Finite Q) (A : RNFAwtw Q α), A.IsDeterministic ∧ A.language = L :=
  Iff.rfl

theorem mem_classNFAwtw_iff {α : Type v} {L : Language α} :
    L ∈ ClassNFAwtw α ↔
      ∃ (Q : Type) (_ : Finite Q) (A : RNFAwtw Q α), A.IsNonRepetitive ∧ A.language = L :=
  Iff.rfl

theorem mem_classDFAwtw_iff {α : Type v} {L : Language α} :
    L ∈ ClassDFAwtw α ↔ ∃ (Q : Type) (_ : Finite Q) (A : RNFAwtw Q α),
      A.IsNonRepetitive ∧ A.IsDeterministic ∧ A.language = L :=
  Iff.rfl

theorem mem_classNFAwtl_iff {α : Type v} {L : Language α} :
    L ∈ ClassNFAwtl α ↔
      ∃ (Q : Type) (_ : Finite Q) (A : RNFAwtw Q α), A.IsNFAwtl ∧ A.language = L :=
  Iff.rfl

theorem mem_classDFAwtl_iff {α : Type v} {L : Language α} :
    L ∈ ClassDFAwtl α ↔
      ∃ (Q : Type) (_ : Finite Q) (A : RNFAwtw Q α), A.IsDFAwtl ∧ A.language = L :=
  Iff.rfl

/-! ### Parikh mapping, letter-equivalence, semi-linearity, and boundedness -/

/-- The Parikh vector `Ψ(w) : α → ℕ` counting occurrences of each letter in `w`. -/
def parikh {α : Type v} [DecidableEq α] (w : List α) : α → ℕ :=
  fun a ↦ w.count a

theorem parikh_apply {α : Type v} [DecidableEq α] (w : List α) (a : α) :
    parikh w a = w.count a := by
  rw [parikh]

theorem parikh_nil {α : Type v} [DecidableEq α] : parikh ([] : List α) = 0 := by
  ext a; simp [parikh]

theorem parikh_singleton {α : Type v} [DecidableEq α] (a : α) :
    parikh [a] = Pi.single a 1 := by
  ext b
  by_cases h : b = a
  · subst h; simp [parikh]
  · simp [parikh, Ne.symm h]

theorem parikh_append {α : Type v} [DecidableEq α] (u v : List α) :
    parikh (u ++ v) = parikh u + parikh v := by
  ext a; simp [parikh, List.count_append]

theorem parikh_eq_of_perm {α : Type v} [DecidableEq α] {u v : List α} (h : u.Perm v) :
    parikh u = parikh v := by
  ext a; exact h.count_eq a

/-- The Parikh image `Ψ(L) ⊆ (α → ℕ)` of a language `L`. -/
def parikhImage {α : Type v} [DecidableEq α] (L : Language α) : Set (α → ℕ) :=
  parikh '' L

theorem mem_parikhImage_iff {α : Type v} [DecidableEq α] {L : Language α} {v : α → ℕ} :
    v ∈ parikhImage L ↔ ∃ w ∈ L, parikh w = v := Iff.rfl

/-- Two languages over the same alphabet are letter-equivalent if they have equal Parikh images. -/
def LetterEquiv {α : Type v} [DecidableEq α] (L₁ L₂ : Language α) : Prop :=
  parikhImage L₁ = parikhImage L₂

theorem letterEquiv_iff {α : Type v} [DecidableEq α] {L₁ L₂ : Language α} :
    LetterEquiv L₁ L₂ ↔ parikhImage L₁ = parikhImage L₂ := Iff.rfl

/-- A language `L` is semi-linear if its Parikh image is a semilinear subset of `α → ℕ`
(equivalently `ℕ^n` for `n = |α|`). -/
def IsSemilinearLanguage {α : Type v} [DecidableEq α] (L : Language α) : Prop :=
  IsSemilinearSet (parikhImage L)

theorem isSemilinearLanguage_iff {α : Type v} [DecidableEq α] {L : Language α} :
    IsSemilinearLanguage L ↔ IsSemilinearSet (parikhImage L) := Iff.rfl

/-- A language `L ⊆ Γ*` is bounded if there exist finitely many nonempty words `w₁, …, wₖ ∈ Γ*`
such that `L ⊆ w₁* · w₂* ⋯ wₖ*` (`main.tex:936-938`). -/
def IsBoundedLanguage {Γ : Type v} (L : Language Γ) : Prop :=
  ∃ ws : List (List Γ), (∀ w ∈ ws, w ≠ []) ∧
    L ≤ ws.foldr (fun w acc ↦ ({w} : Language Γ)∗ * acc) (1 : Language Γ)

theorem isBoundedLanguage_iff {Γ : Type v} {L : Language Γ} :
    IsBoundedLanguage L ↔ ∃ ws : List (List Γ), (∀ w ∈ ws, w ≠ []) ∧
      L ≤ ws.foldr (fun w acc ↦ ({w} : Language Γ)∗ * acc) (1 : Language Γ) := Iff.rfl

/-! ### Alphabets and benchmark languages of `arXiv:2507.15315` -/

/-- Binary alphabet `{a, b}` used throughout `arXiv:2507.15315`. -/
inductive BinChar : Type where
  /-- Letter `a`. -/
  | a : BinChar
  /-- Letter `b`. -/
  | b : BinChar
deriving DecidableEq

/-- Ternary alphabet `{a, b, c}` used for `L₁ = φ(D₁)` (`main.tex:343`). -/
inductive TriChar : Type where
  /-- Letter `a`. -/
  | a : TriChar
  /-- Letter `b`. -/
  | b : TriChar
  /-- Letter `c`. -/
  | c : TriChar
deriving DecidableEq

/-- `Fintype` instance for `BinChar`. -/
instance instFintypeBinChar : Fintype BinChar where
  elems := {.a, .b}
  complete x := by cases x <;> simp

/-- `Fintype` instance for `TriChar`. -/
instance instFintypeTriChar : Fintype TriChar where
  elems := {.a, .b, .c}
  complete x := by cases x <;> simp

/-- Repeat a word `w` `n` times: `w^n`. -/
def wordPow {α : Type v} (w : List α) : ℕ → List α
  | 0 => []
  | n + 1 => w ++ wordPow w n

theorem wordPow_zero {α : Type v} (w : List α) : wordPow w 0 = [] := by
  rw [wordPow]

theorem wordPow_succ {α : Type v} (w : List α) (n : ℕ) :
    wordPow w (n + 1) = w ++ wordPow w n := by
  rw [wordPow]

theorem wordPow_add {α : Type v} (w : List α) (m n : ℕ) :
    wordPow w (m + n) = wordPow w m ++ wordPow w n := by
  induction m with
  | zero => simp [wordPow]
  | succ m ih => rw [Nat.succ_add, wordPow_succ, wordPow_succ, ih, List.append_assoc]

theorem wordPow_succ_right {α : Type v} (w : List α) (n : ℕ) :
    wordPow w (n + 1) = wordPow w n ++ w := by
  rw [wordPow_add, wordPow_succ, wordPow_zero, List.append_nil]

theorem wordPow_singleton {α : Type v} (a : α) (n : ℕ) :
    wordPow [a] n = List.replicate n a := by
  induction n with
  | zero => rw [wordPow_zero]; rfl
  | succ n ih => simp [wordPow_succ, List.replicate_succ, ih]

theorem wordPow_mem_kstar {α : Type v} {L : Language α} {w : List α} (hw : w ∈ L) (n : ℕ) :
    wordPow w n ∈ L∗ := by
  induction n with
  | zero => rw [wordPow_zero]; exact Language.nil_mem_kstar L
  | succ n ih => rw [wordPow_succ]; exact append_mem_kstar (mem_kstar_of_mem hw) ih

theorem length_wordPow {α : Type v} (w : List α) (n : ℕ) :
    (wordPow w n).length = n * w.length := by
  induction n with
  | zero => simp [wordPow]
  | succ n ih => simp [wordPow_succ, ih, Nat.succ_mul, Nat.add_comm]

theorem count_wordPow {α : Type v} [DecidableEq α] (a : α) (w : List α) (n : ℕ) :
    (wordPow w n).count a = n * w.count a := by
  induction n with
  | zero => simp [wordPow]
  | succ n ih => simp [wordPow_succ, ih, Nat.succ_mul, Nat.add_comm]

/-- The semi-Dyck language `D₁ ⊆ {a, b}*` generated by `S → λ | SS | aSb` (`main.tex:340-342`). -/
inductive SemiDyck : List BinChar → Prop where
  /-- Production `S → λ`. -/
  | nil : SemiDyck []
  /-- Production `S → SS`. -/
  | append {u v : List BinChar} : SemiDyck u → SemiDyck v → SemiDyck (u ++ v)
  /-- Production `S → aSb`. -/
  | wrap {u : List BinChar} : SemiDyck u → SemiDyck (.a :: u ++ [.b])

/-- Equivalence between `BinChar` and Mathlib's `DyckStep` (`a ↔ U`, `b ↔ D`). -/
def binCharEquivDyckStep : BinChar ≃ DyckStep where
  toFun
    | .a => .U
    | .b => .D
  invFun
    | .U => .a
    | .D => .b
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

theorem binCharEquivDyckStep_a : binCharEquivDyckStep .a = .U := by
  rw [binCharEquivDyckStep]; rfl

theorem binCharEquivDyckStep_b : binCharEquivDyckStep .b = .D := by
  rw [binCharEquivDyckStep]; rfl

/-- `SemiDyck` coincides with the words of Mathlib's `DyckWord` under `a ↔ U`, `b ↔ D`. -/
theorem semiDyck_iff_exists_dyckWord (w : List BinChar) :
    SemiDyck w ↔ ∃ p : DyckWord, p.toList = w.map binCharEquivDyckStep := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨0, rfl⟩
    | append _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨p₁, hp₁⟩
      rcases ih₂ with ⟨p₂, hp₂⟩
      refine ⟨p₁ + p₂, ?_⟩
      change p₁.toList ++ p₂.toList = _
      rw [hp₁, hp₂, List.map_append]
    | wrap _ ih =>
      rcases ih with ⟨p, hp⟩
      refine ⟨p.nest, ?_⟩
      change .U :: p.toList ++ [.D] = _
      rw [hp]
      simp [binCharEquivDyckStep]
  · rintro ⟨p, hp⟩
    induction hn : p.semilength using Nat.strong_induction_on generalizing p w with
    | ind n ih =>
      by_cases h0 : p = 0
      · subst h0
        have hw : w = [] := List.map_eq_nil_iff.mp hp.symm
        exact hw ▸ SemiDyck.nil
      · have hdecomp := DyckWord.nest_insidePart_add_outsidePart (p := p) h0
        have hlt₁ : p.insidePart.semilength < n := hn ▸ DyckWord.semilength_insidePart_lt h0
        have hlt₂ : p.outsidePart.semilength < n := hn ▸ DyckWord.semilength_outsidePart_lt h0
        let u := p.insidePart.toList.map binCharEquivDyckStep.symm
        let v := p.outsidePart.toList.map binCharEquivDyckStep.symm
        have hu : SemiDyck u := ih _ hlt₁ u p.insidePart (by simp [u]) rfl
        have hv : SemiDyck v := ih _ hlt₂ v p.outsidePart (by simp [v]) rfl
        have hmap : w.map binCharEquivDyckStep =
            ((BinChar.a :: u ++ [BinChar.b]) ++ v).map binCharEquivDyckStep := by
          rw [← hp, ← hdecomp]
          change (.U :: p.insidePart.toList ++ [.D]) ++ p.outsidePart.toList = _
          simp only [List.map_append, List.map_cons, List.map_nil, u, v, List.map_map]
          have hid : (⇑binCharEquivDyckStep ∘ ⇑binCharEquivDyckStep.symm) = id := by
            funext x; exact binCharEquivDyckStep.apply_symm_apply x
          rw [hid, List.map_id, List.map_id]
          rfl
        have hw : w = (.a :: u ++ [.b]) ++ v :=
          List.map_injective_iff.mpr binCharEquivDyckStep.injective hmap
        rw [hw]
        exact SemiDyck.append (SemiDyck.wrap hu) hv

/-- The morphism `φ : {a, b}* → {a, b, c}*` sending `a ↦ ab`, `b ↦ c` (`main.tex:343-344`). -/
def phiMorph (w : List BinChar) : List TriChar :=
  w.flatMap fun
    | .a => [.a, .b]
    | .b => [.c]

theorem phiMorph_nil : phiMorph [] = [] := by rw [phiMorph]; rfl

theorem phiMorph_cons_a (w : List BinChar) :
    phiMorph (.a :: w) = .a :: .b :: phiMorph w := by rw [phiMorph]; rfl

theorem phiMorph_cons_b (w : List BinChar) :
    phiMorph (.b :: w) = .c :: phiMorph w := by rw [phiMorph]; rfl

theorem phiMorph_append (u v : List BinChar) :
    phiMorph (u ++ v) = phiMorph u ++ phiMorph v := List.flatMap_append

/-- The language `L₁ = φ(D₁) ⊆ {a, b, c}*` (`main.tex:345`). -/
def langL1 : Language TriChar :=
  { w | ∃ x : List BinChar, SemiDyck x ∧ phiMorph x = w }

theorem mem_langL1_iff {w : List TriChar} :
    w ∈ langL1 ↔ ∃ x : List BinChar, SemiDyck x ∧ phiMorph x = w := Iff.rfl

/-- The linear language `L_lin = { a^n b^n | n ≥ 0 }` from Section 1 (`main.tex:382`). -/
def langLinZero : Language BinChar :=
  { w | ∃ n : ℕ, w = List.replicate n .a ++ List.replicate n .b }

theorem mem_langLinZero_iff {w : List BinChar} :
    w ∈ langLinZero ↔ ∃ n : ℕ, w = List.replicate n .a ++ List.replicate n .b := Iff.rfl

/-- The linear language `L_lin = { a^n b^n | n ≥ 1 }` from Section 2 (`main.tex:463, 500`). -/
def langLin : Language BinChar :=
  { w | ∃ n : ℕ, 1 ≤ n ∧ w = List.replicate n .a ++ List.replicate n .b }

theorem mem_langLin_iff {w : List BinChar} :
    w ∈ langLin ↔ ∃ n : ℕ, 1 ≤ n ∧ w = List.replicate n .a ++ List.replicate n .b := Iff.rfl

/-- The language `L_{2lin} = { a^{2n} b^{2n} | n ≥ 1 }` (`main.tex:472`). -/
def lang2Lin : Language BinChar :=
  { w | ∃ n : ℕ, 1 ≤ n ∧ w = List.replicate (2 * n) .a ++ List.replicate (2 * n) .b }

theorem mem_lang2Lin_iff {w : List BinChar} :
    w ∈ lang2Lin ↔ ∃ n : ℕ, 1 ≤ n ∧ w = List.replicate (2 * n) .a ++ List.replicate (2 * n) .b :=
  Iff.rfl

/-- The language `L_{2lin1} = { a^{2n+1} b^{2n+1} | n ≥ 0 }` (`main.tex:493`). -/
def lang2Lin1 : Language BinChar :=
  { w | ∃ n : ℕ, w = List.replicate (2 * n + 1) .a ++ List.replicate (2 * n + 1) .b }

theorem mem_lang2Lin1_iff {w : List BinChar} :
    w ∈ lang2Lin1 ↔ ∃ n : ℕ, w = List.replicate (2 * n + 1) .a ++ List.replicate (2 * n + 1) .b :=
  Iff.rfl

/-- The language `L_{eq2} = { w ∈ {a, b}* | |w|_a = |w|_b }` (`main.tex:389`). -/
def langEq2 : Language BinChar :=
  { w | w.count .a = w.count .b }

theorem mem_langEq2_iff {w : List BinChar} : w ∈ langEq2 ↔ w.count .a = w.count .b := Iff.rfl

/-- The rational trace language `L_∨ = { w ∈ {a, b}* | ∃ n, |w|_a = n ∧ |w|_b ∈ {n, 2n} }`
(`main.tex:396, 650`). -/
def langVee : Language BinChar :=
  { w | ∃ n : ℕ, w.count .a = n ∧ (w.count .b = n ∨ w.count .b = 2 * n) }

theorem mem_langVee_iff {w : List BinChar} :
    w ∈ langVee ↔ ∃ n : ℕ, w.count .a = n ∧ (w.count .b = n ∨ w.count .b = 2 * n) := Iff.rfl

/-- The non-semi-linear language `L_ex = { (ab)^{2^n} | n ≥ 1 }` (`main.tex:539`). -/
def langEx : Language BinChar :=
  { w | ∃ n : ℕ, 1 ≤ n ∧ w = wordPow [.a, .b] (2 ^ n) }

theorem mem_langEx_iff {w : List BinChar} :
    w ∈ langEx ↔ ∃ n : ℕ, 1 ≤ n ∧ w = wordPow [.a, .b] (2 ^ n) := Iff.rfl

end Papers.arxiv_2507_15315

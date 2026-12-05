module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Purbita Jana, Prateek, "Continuous Algebra:
   Algebraic Semantics for Continuous Propositional Logic", arXiv:2501.13114,
   https://arxiv.org/abs/2501.13114. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2501_13114/README.md.
-/


public import Papers.arxiv_2501_13114.ContinuousAlgebra
public import Papers.arxiv_2501_13114.IdealsAndSubdirect

import Mathlib.Tactic.Linarith

/-!
# Generic Formation Sequences, Continuous Terms, and Continuous Equations

This module formalizes the generic prefix-freeness engine for unary/binary formation-sequence
terms together with Section 5.1 of the paper (`arXiv:2501.13114`) under standard Lean axioms:

1. **Generic prefix-freeness core (`GenSym`, `IsGenFormationStep`, `IsGenFormationSeq`,
   `IsGenTermString`)**: parenthesization balance, proper-prefix freeness
   (`not_isGenTermString_of_properPrefix`), and binary decomposition injectivity
   (`genTermString_binary_inj`).
2. **Continuous alphabet $S_t$, formation sequences, and unique readability**:
   - Alphabet `ContinuousSym V` (`zero` $\bar{0}$, `add` $\oplus$, `neg` $\neg$, `kappa` $\kappa$,
     parentheses `(`, `)`, and variables `var v`, with finite specialization `V = Fin t`), strings
     `List (ContinuousSym V)`, formation sequences `IsContinuousFormationSeq`, and well-formed
     continuous term strings `IsContinuousTermString`.
   - Proper-prefix freeness (`not_isContinuousTermString_of_properPrefix`) and the five-way
     mutually exclusive unique-readability decomposition (`continuousTermString_unique_readability`)
     of every continuous term string into variable, zero, parenthesized sum, negation, or
     $\kappa$-application with unique subterms.
   - Inductive syntax tree `ContinuousTerm V`, string serializer `ContinuousTerm.toString`,
     unique parse theorem `isContinuousTermString_iff_existsUnique_continuousTerm`, bijection
     `continuousTermEquivString : ContinuousTerm V ≃ {s // IsContinuousTermString s}`, and
     algebraic evaluation `ContinuousTerm.eval` / `evalContinuousTermString` commuting with
     continuous homomorphisms (`ContinuousHom.map_eval`).
3. **Continuous equations, distance reduction, and chain completeness**:
   - Continuous equations `ContinuousEquation V` (`τ = σ`), equation satisfaction
     `SatisfiesEquation A eq` (and string-level `SatisfiesStringEquation A τ σ`), reduction of
     `A ⊨ τ = σ` to `A ⊨ (¬(¬τ ⊕ σ) ⊕ ¬(¬σ ⊕ τ)) = 0̄` (`satisfiesEquation_iff_dist_eq_zero`),
     and universe-polymorphic reduction of equational validity across all continuous algebras to
     validity across all continuous chains (`forall_satisfiesEquation_iff_chains`).

## Main declarations

- `Papers.arxiv_2501_13114.ContinuousSym`,
  `Papers.arxiv_2501_13114.IsContinuousFormationSeq`,
  `Papers.arxiv_2501_13114.IsContinuousTermString`,
  `Papers.arxiv_2501_13114.not_isContinuousTermString_of_properPrefix`,
  `Papers.arxiv_2501_13114.continuousTermString_unique_readability`,
  `Papers.arxiv_2501_13114.ContinuousTerm`,
  `Papers.arxiv_2501_13114.isContinuousTermString_iff_existsUnique_continuousTerm`,
  `Papers.arxiv_2501_13114.continuousTermEquivString`,
  `Papers.arxiv_2501_13114.ContinuousTerm.eval`,
  `Papers.arxiv_2501_13114.evalContinuousTermString`,
  `Papers.arxiv_2501_13114.ContinuousHom.map_eval`.
- `Papers.arxiv_2501_13114.ContinuousEquation`,
  `Papers.arxiv_2501_13114.SatisfiesEquation`,
  `Papers.arxiv_2501_13114.SatisfiesStringEquation`,
  `Papers.arxiv_2501_13114.satisfiesEquation_iff_dist_eq_zero`,
  `Papers.arxiv_2501_13114.forall_satisfiesEquation_iff_chains`,
  `Papers.arxiv_2501_13114.forall_satisfiesStringEquation_iff_chains`.

## Source correspondence

Corresponds to the first half of Section 5 (lines 833–910) of
`Continuous_algebra_1.tex`:
- Alphabet $S_t$ and Definition 5.1 (lines 843–854; with routine variable-index clarification
  $\tau_i = x_k$ for some $k \le t$, since formation sequences can have length $n > t$):
  `ContinuousSym`, `ContinuousSymOn`, `IsContinuousFormationStep`, `IsContinuousFormationSeq`,
  `IsContinuousTermString`.
- Theorem 5.1 (`\label{t5.1}`, lines 855–879) and term evaluation (lines 880–881):
  `not_isContinuousTermString_of_properPrefix`, `continuousTermString_unique_readability`,
  `ContinuousTerm`, `isContinuousTermString_iff_existsUnique_continuousTerm`,
  `continuousTermEquivString`, `ContinuousTerm.eval`, `evalContinuousTermString`,
  `ContinuousHom.map_eval`.
- Definition 5.2, Proposition 5.1, and Theorem 5.2 (`\label{t5.2}`, lines 882–910):
  `ContinuousEquation`, `SatisfiesEquation`, `SatisfiesStringEquation`,
  `satisfiesEquation_iff_dist_eq_zero`, `forall_satisfiesEquation_iff_chains`,
  `forall_satisfiesStringEquation_iff_chains`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_13114

section GenericSyntaxCore

/-- Generic term-string symbol alphabet parameterized by unary operator tags `U`, binary operator
tags `B`, and variables `V`, used to factor prefix-freeness and binary injectivity. -/
inductive GenSym (U B V : Type*) : Type _
  | zero : GenSym U B V
  | unary : U → GenSym U B V
  | binary : B → GenSym U B V
  | lparen : GenSym U B V
  | rparen : GenSym U B V
  | var : V → GenSym U B V
  deriving DecidableEq

/-- Generic single formation step over `GenSym U B V`. -/
def IsGenFormationStep {U B V : Type*} (prev : List (List (GenSym U B V)))
    (s : List (GenSym U B V)) : Prop :=
  (∃ v : V, s = [.var v]) ∨
  s = [.zero] ∨
  (∃ b : B, ∃ τ₁ ∈ prev, ∃ τ₂ ∈ prev, s = [.lparen] ++ τ₁ ++ [.binary b] ++ τ₂ ++ [.rparen]) ∨
  (∃ u : U, ∃ τ₁ ∈ prev, s = [.unary u] ++ τ₁)

private lemma isGenFormationStep_mono {U B V : Type*}
    {prev₁ prev₂ : List (List (GenSym U B V))} (hsub : ∀ s ∈ prev₁, s ∈ prev₂)
    {s : List (GenSym U B V)} (hs : IsGenFormationStep prev₁ s) :
    IsGenFormationStep prev₂ s := by
  rcases hs with h | h | ⟨b, τ₁, h₁, τ₂, h₂, rfl⟩ | ⟨u, τ₁, h₁, rfl⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨b, τ₁, hsub τ₁ h₁, τ₂, hsub τ₂ h₂, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨u, τ₁, hsub τ₁ h₁, rfl⟩))

/-- Generic formation sequence over `GenSym U B V`. -/
def IsGenFormationSeq {U B V : Type*} (seq : List (List (GenSym U B V))) : Prop :=
  ∀ i : Fin seq.length, IsGenFormationStep (seq.take i.1) (seq.get i)

theorem formationSeq_take_step {α : Type*} {seq : List α}
    (P : List α → α → Prop) (hseq : ∀ i : Fin seq.length, P (seq.take i.1) (seq.get i))
    (k : ℕ) : ∀ i : Fin (seq.take k).length, P ((seq.take k).take i.1) ((seq.take k).get i) := by
  intro i
  have hi_len : i.1 < min k seq.length := by simpa [List.length_take] using i.2
  have hi_k : i.1 < k := lt_of_lt_of_le hi_len (Nat.min_le_left k seq.length)
  have hi_seq : i.1 < seq.length := lt_of_lt_of_le hi_len (Nat.min_le_right k seq.length)
  have hstep := hseq ⟨i.1, hi_seq⟩
  have htake : (seq.take k).take i.1 = seq.take i.1 := by
    rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hi_k)]
  have hget : (seq.take k).get i = seq.get ⟨i.1, hi_seq⟩ := by simp
  rwa [htake, hget]

private lemma isGenFormationSeq_take {U B V : Type*}
    {seq : List (List (GenSym U B V))} (hseq : IsGenFormationSeq seq) (k : ℕ) :
    IsGenFormationSeq (seq.take k) :=
  formationSeq_take_step IsGenFormationStep hseq k

/-- Generic well-formed term string over `GenSym U B V`. -/
def IsGenTermString {U B V : Type*} (τ : List (GenSym U B V)) : Prop :=
  ∃ (seq : List (List (GenSym U B V))) (hne : seq ≠ []),
    IsGenFormationSeq seq ∧ seq.getLast hne = τ

private lemma isGenTermString_of_mem_formationSeq {U B V : Type*}
    {seq : List (List (GenSym U B V))} (hseq : IsGenFormationSeq seq)
    {s : List (GenSym U B V)} (hs : s ∈ seq) : IsGenTermString s := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hs
  let pre := seq.take (i.1 + 1)
  have hne : pre ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp [pre] at hlen
  refine ⟨pre, hne, isGenFormationSeq_take hseq (i.1 + 1), ?_⟩
  rw [List.getLast_eq_getElem hne]
  simp [pre]

theorem last_formationStep_of_termString {α : Type*}
    {P : List α → α → Prop} {τ : α}
    (hτ : ∃ (seq : List α) (hne : seq ≠ []),
      (∀ i : Fin seq.length, P (seq.take i.1) (seq.get i)) ∧ seq.getLast hne = τ) :
    ∃ prev : List α, (∀ s ∈ prev, ∃ (seq' : List α) (hne' : seq' ≠ []),
      (∀ i : Fin seq'.length, P (seq'.take i.1) (seq'.get i)) ∧ seq'.getLast hne' = s) ∧
      P prev τ := by
  obtain ⟨seq, hne, hseq, rfl⟩ := hτ
  have hpos : 0 < seq.length := List.length_pos_iff.mpr hne
  let lastIdx : Fin seq.length := ⟨seq.length - 1, Nat.sub_lt hpos Nat.one_pos⟩
  have hlast : seq.getLast hne = seq.get lastIdx := by
    rw [List.getLast_eq_getElem hne]; rfl
  rw [hlast]
  refine ⟨seq.take lastIdx.1, fun s hs ↦ ?_, hseq lastIdx⟩
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp (List.mem_of_mem_take hs)
  let pre := seq.take (i.1 + 1)
  have hne' : pre ≠ [] := by
    intro h; have hlen := congrArg List.length h; simp [pre] at hlen
  refine ⟨pre, hne', formationSeq_take_step P hseq (i.1 + 1), ?_⟩
  rw [List.getLast_eq_getElem hne']
  simpa [pre] using hi

private lemma isGenTermString_cases {U B V : Type*} {τ : List (GenSym U B V)}
    (hτ : IsGenTermString τ) :
    (∃ v : V, τ = [.var v]) ∨
    τ = [.zero] ∨
    (∃ b : B, ∃ τ₁ τ₂, IsGenTermString τ₁ ∧ IsGenTermString τ₂ ∧
      τ = [.lparen] ++ τ₁ ++ [.binary b] ++ τ₂ ++ [.rparen]) ∨
    (∃ u : U, ∃ τ₁, IsGenTermString τ₁ ∧ τ = [.unary u] ++ τ₁) := by
  obtain ⟨prev, hmem, hstep⟩ := last_formationStep_of_termString hτ
  rcases hstep with h | h | ⟨b, τ₁, h₁, τ₂, h₂, heq⟩ | ⟨u, τ₁, h₁, heq⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨b, τ₁, τ₂, hmem τ₁ h₁, hmem τ₂ h₂, heq⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨u, τ₁, hmem τ₁ h₁, heq⟩))

private lemma not_isGenTermString_nil {U B V : Type*} :
    ¬ IsGenTermString ([] : List (GenSym U B V)) := by
  intro h
  rcases isGenTermString_cases h with
    ⟨_, heq⟩ | heq | ⟨_, _, _, _, _, heq⟩ | ⟨_, _, _, heq⟩ <;> cases heq

private lemma isGenTermString_length_pos {U B V : Type*} {τ : List (GenSym U B V)}
    (hτ : IsGenTermString τ) : 0 < τ.length :=
  List.length_pos_iff.mpr fun h ↦ not_isGenTermString_nil (h ▸ hτ)

private def genParenWeight {U B V : Type*} : GenSym U B V → ℤ
  | .lparen => 1
  | .rparen => -1
  | _ => 0

@[simp] private lemma genParenWeight_lparen {U B V : Type*} :
    genParenWeight (.lparen : GenSym U B V) = 1 := rfl
@[simp] private lemma genParenWeight_rparen {U B V : Type*} :
    genParenWeight (.rparen : GenSym U B V) = -1 := rfl
@[simp] private lemma genParenWeight_zero {U B V : Type*} :
    genParenWeight (.zero : GenSym U B V) = 0 := rfl
@[simp] private lemma genParenWeight_var {U B V : Type*} (v : V) :
    genParenWeight (.var v : GenSym U B V) = 0 := rfl
@[simp] private lemma genParenWeight_unary {U B V : Type*} (u : U) :
    genParenWeight (.unary u : GenSym U B V) = 0 := rfl
@[simp] private lemma genParenWeight_binary {U B V : Type*} (b : B) :
    genParenWeight (.binary b : GenSym U B V) = 0 := rfl

private def genParenBalance {U B V : Type*} (s : List (GenSym U B V)) : ℤ :=
  (s.map genParenWeight).sum

private lemma genParenBalance_singleton {U B V : Type*} (c : GenSym U B V) :
    genParenBalance [c] = genParenWeight c := by
  simp [genParenBalance]

private lemma genParenBalance_append {U B V : Type*} (s₁ s₂ : List (GenSym U B V)) :
    genParenBalance (s₁ ++ s₂) = genParenBalance s₁ + genParenBalance s₂ := by
  simp [genParenBalance, List.map_append, List.sum_append]

private lemma genParenBalance_singleton_prefix {U B V : Type*} {c : GenSym U B V}
    (hc : genParenWeight c = 0) {p : List (GenSym U B V)} (hp : p <+: [c]) :
    0 ≤ genParenBalance p := by
  rcases p with _ | ⟨a, p'⟩
  · simp [genParenBalance]
  · obtain ⟨q, hq⟩ := hp
    have hlen := congrArg List.length hq
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    have hp' : p' = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hp'
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hq
    rcases hq with ⟨rfl, _⟩
    simp [genParenBalance, hc]

private lemma genParenBalance_binary_step {U B V : Type*} (b : B)
    {τ₁ τ₂ : List (GenSym U B V)}
    (hb₁ : genParenBalance τ₁ = 0) (hp₁ : ∀ p, p <+: τ₁ → 0 ≤ genParenBalance p)
    (hb₂ : genParenBalance τ₂ = 0) (hp₂ : ∀ p, p <+: τ₂ → 0 ≤ genParenBalance p) :
    genParenBalance ([.lparen] ++ τ₁ ++ [.binary b] ++ τ₂ ++ [.rparen]) = 0 ∧
    (∀ p, p <+: [.lparen] ++ τ₁ ++ [.binary b] ++ τ₂ ++ [.rparen] →
      0 ≤ genParenBalance p) ∧
    (∀ p, p <+: [.lparen] ++ τ₁ ++ [.binary b] ++ τ₂ ++ [.rparen] →
      p ≠ [] → p ≠ [.lparen] ++ τ₁ ++ [.binary b] ++ τ₂ ++ [.rparen] →
      0 < genParenBalance p) := by
  have hbal : genParenBalance ([.lparen] ++ τ₁ ++ [.binary b] ++ τ₂ ++ [.rparen]) = 0 := by
    simp only [genParenBalance_append, genParenBalance_singleton, genParenWeight_lparen,
      genParenWeight_binary, genParenWeight_rparen, hb₁, hb₂]
    omega
  have hprop : ∀ p, p <+: [.lparen] ++ τ₁ ++ [.binary b] ++ τ₂ ++ [.rparen] →
      p ≠ [] → p ≠ [.lparen] ++ τ₁ ++ [.binary b] ++ τ₂ ++ [.rparen] →
      0 < genParenBalance p := by
    intro p hp hne_nil hne_full
    rcases p with _ | ⟨a, p'⟩
    · exact (hne_nil rfl).elim
    · obtain ⟨q, hq⟩ := hp
      have ha : a = .lparen ∧ p' ++ q = τ₁ ++ ([.binary b] ++ τ₂ ++ [.rparen]) := by
        simpa [List.append_assoc] using hq
      rcases ha with ⟨rfl, hpq⟩
      have hq_ne : q ≠ [] := by
        intro hq0
        apply hne_full
        rw [hq0, List.append_nil] at hpq
        simpa [List.append_assoc] using congrArg (GenSym.lparen :: ·) hpq
      change 0 < genParenBalance ([.lparen] ++ p')
      rw [genParenBalance_append, genParenBalance_singleton, genParenWeight_lparen]
      rcases List.append_eq_append_iff.mp hpq with ⟨u, hu₁, _⟩ | ⟨u, hu₁, hu₂⟩
      · linarith [hp₁ p' ⟨u, hu₁.symm⟩]
      · subst hu₁
        rw [genParenBalance_append, hb₁, zero_add]
        rcases u with _ | ⟨c, u'⟩
        · simp [genParenBalance]
        · have hc : c = .binary b ∧ u' ++ q = τ₂ ++ [.rparen] := by
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at hu₂
            exact ⟨hu₂.1.symm, hu₂.2.symm⟩
          rcases hc with ⟨rfl, huq⟩
          change 0 < 1 + genParenBalance ([.binary b] ++ u')
          rw [genParenBalance_append, genParenBalance_singleton, genParenWeight_binary, zero_add]
          rcases List.append_eq_append_iff.mp huq with ⟨w, hw₁, _⟩ | ⟨w, hw₁, hw₂⟩
          · linarith [hp₂ u' ⟨w, hw₁.symm⟩]
          · rcases w with _ | ⟨d, w'⟩
            · rw [List.append_nil] at hw₁
              subst hw₁
              linarith
            · exfalso
              have hlen_eq := congrArg List.length hw₂
              simp only [List.length_cons, List.length_nil, List.length_append] at hlen_eq
              exact hq_ne (List.eq_nil_of_length_eq_zero (by omega))
  refine ⟨hbal, fun p hp ↦ ?_, hprop⟩
  by_cases h0 : p = []
  · subst h0; simp [genParenBalance]
  · by_cases hfull : p = [.lparen] ++ τ₁ ++ [.binary b] ++ τ₂ ++ [.rparen]
    · rw [hfull, hbal]
    · exact (hprop p hp h0 hfull).le

private lemma genParenBalance_eq_zero_and_prefix_nonneg {U B V : Type*} :
    ∀ n : ℕ, ∀ τ : List (GenSym U B V), τ.length = n → IsGenTermString τ →
      genParenBalance τ = 0 ∧
      ∀ p : List (GenSym U B V), p <+: τ → 0 ≤ genParenBalance p := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro τ hlen hτ
    subst hlen
    rcases isGenTermString_cases hτ with
      ⟨v, rfl⟩ | rfl | ⟨b, τ₁, τ₂, h₁, h₂, rfl⟩ | ⟨u, τ₁, h₁, rfl⟩
    · exact ⟨by simp [genParenBalance], fun _ hp ↦ genParenBalance_singleton_prefix rfl hp⟩
    · exact ⟨by simp [genParenBalance], fun _ hp ↦ genParenBalance_singleton_prefix rfl hp⟩
    · have hl₁ : τ₁.length <
          ([GenSym.lparen] ++ τ₁ ++ [GenSym.binary b] ++ τ₂ ++ [GenSym.rparen]).length := by
        simp [List.length_append]
      have hl₂ : τ₂.length <
          ([GenSym.lparen] ++ τ₁ ++ [GenSym.binary b] ++ τ₂ ++ [GenSym.rparen]).length := by
        simp [List.length_append]; omega
      obtain ⟨hb₁, hp₁⟩ := ih τ₁.length hl₁ τ₁ rfl h₁
      obtain ⟨hb₂, hp₂⟩ := ih τ₂.length hl₂ τ₂ rfl h₂
      have h := genParenBalance_binary_step b hb₁ hp₁ hb₂ hp₂
      exact ⟨h.1, h.2.1⟩
    · have hl₁ : τ₁.length < ([GenSym.unary u] ++ τ₁).length := by simp
      obtain ⟨hb₁, hp₁⟩ := ih τ₁.length hl₁ τ₁ rfl h₁
      refine ⟨?_, fun p hp ↦ ?_⟩
      · rw [genParenBalance_append, genParenBalance_singleton, genParenWeight_unary, zero_add, hb₁]
      · rcases p with _ | ⟨a, p'⟩
        · simp [genParenBalance]
        · obtain ⟨q, hq⟩ := hp
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hq
          rcases hq with ⟨rfl, hpq⟩
          change 0 ≤ genParenBalance ([GenSym.unary u] ++ p')
          rw [genParenBalance_append, genParenBalance_singleton, genParenWeight_unary, zero_add]
          exact hp₁ p' ⟨q, hpq⟩

private lemma genParenBalance_eq_zero {U B V : Type*} {τ : List (GenSym U B V)}
    (hτ : IsGenTermString τ) : genParenBalance τ = 0 :=
  (genParenBalance_eq_zero_and_prefix_nonneg τ.length τ rfl hτ).1

private lemma genParenBalance_prefix_nonneg {U B V : Type*} {p τ : List (GenSym U B V)}
    (hτ : IsGenTermString τ) (hp : p <+: τ) : 0 ≤ genParenBalance p :=
  (genParenBalance_eq_zero_and_prefix_nonneg τ.length τ rfl hτ).2 p hp

private lemma isGenTermString_of_unary_cons {U B V : Type*} {u : U}
    {s : List (GenSym U B V)} (h : IsGenTermString (.unary u :: s)) : IsGenTermString s := by
  rcases isGenTermString_cases h with
    ⟨_, heq⟩ | heq | ⟨_, _, _, _, _, heq⟩ | ⟨_, τ₁, h₁, heq⟩ <;> cases heq
  exact h₁

theorem not_isGenTermString_of_properPrefix {U B V : Type*} :
    ∀ {p τ : List (GenSym U B V)},
      IsGenTermString τ → p <+: τ → p ≠ τ → ¬ IsGenTermString p := by
  have key : ∀ n : ℕ, ∀ τ : List (GenSym U B V), τ.length = n → IsGenTermString τ →
      ∀ p : List (GenSym U B V), p <+: τ → p ≠ τ → ¬ IsGenTermString p := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro τ hlen hτ p hp hne hp_term
      subst hlen
      have hp_ne_nil : p ≠ [] := fun h0 ↦ not_isGenTermString_nil (h0 ▸ hp_term)
      rcases isGenTermString_cases hτ with
        ⟨v, rfl⟩ | rfl | ⟨b, τ₁, τ₂, h₁, h₂, rfl⟩ | ⟨u, τ₁, h₁, rfl⟩
      · obtain ⟨q, hq⟩ := hp
        have hlen_eq := congrArg List.length hq
        have hp_pos := isGenTermString_length_pos hp_term
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen_eq
        have hq0 : q = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [hq0, List.append_nil] at hq
        exact hne hq
      · obtain ⟨q, hq⟩ := hp
        have hlen_eq := congrArg List.length hq
        have hp_pos := isGenTermString_length_pos hp_term
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen_eq
        have hq0 : q = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [hq0, List.append_nil] at hq
        exact hne hq
      · have hpos := (genParenBalance_binary_step b
          (genParenBalance_eq_zero h₁) (fun _ h ↦ genParenBalance_prefix_nonneg h₁ h)
          (genParenBalance_eq_zero h₂) (fun _ h ↦ genParenBalance_prefix_nonneg h₂ h)).2.2
          p hp hp_ne_nil hne
        have hzero := genParenBalance_eq_zero hp_term
        omega
      · rcases p with _ | ⟨a, p'⟩
        · exact hp_ne_nil rfl
        · obtain ⟨q, hq⟩ := hp
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hq
          rcases hq with ⟨rfl, hpq⟩
          have hp'_term := isGenTermString_of_unary_cons hp_term
          have hp'_ne : p' ≠ τ₁ := fun heq ↦ hne (by simpa using congrArg (.unary u :: ·) heq)
          exact ih τ₁.length (by simp) τ₁ rfl h₁ p' ⟨q, hpq⟩ hp'_ne hp'_term
  exact fun {p τ} hτ hp hne ↦ key τ.length τ rfl hτ p hp hne

theorem genTermString_binary_inj {U B V : Type*}
    {b₁ b₂ : B} {τ₁ τ₂ σ₁ σ₂ : List (GenSym U B V)}
    (hτ₁ : IsGenTermString τ₁) (hσ₁ : IsGenTermString σ₁)
    (heq : [.lparen] ++ τ₁ ++ [.binary b₁] ++ τ₂ ++ [.rparen] =
      [.lparen] ++ σ₁ ++ [.binary b₂] ++ σ₂ ++ [.rparen]) :
    b₁ = b₂ ∧ τ₁ = σ₁ ∧ τ₂ = σ₂ := by
  have hmid : τ₁ ++ ([.binary b₁] ++ τ₂ ++ [.rparen]) =
      σ₁ ++ ([.binary b₂] ++ σ₂ ++ [.rparen]) := by
    simpa [List.append_assoc] using heq
  have h1 : τ₁ = σ₁ := by
    rcases List.append_eq_append_iff.mp hmid with ⟨u, hu₁, _⟩ | ⟨u, hu₁, _⟩
    · by_contra hne
      exact not_isGenTermString_of_properPrefix hσ₁ ⟨u, hu₁.symm⟩ hne hτ₁
    · by_contra hne
      exact not_isGenTermString_of_properPrefix hτ₁ ⟨u, hu₁.symm⟩ (Ne.symm hne) hσ₁
  subst h1
  have hrest : GenSym.binary b₁ :: (τ₂ ++ [.rparen]) =
      GenSym.binary b₂ :: (σ₂ ++ [.rparen]) := by
    simpa [List.append_assoc] using List.append_cancel_left hmid
  obtain ⟨hbin, htail⟩ := List.cons.inj hrest
  exact ⟨GenSym.binary.inj hbin, rfl, List.append_cancel_right htail⟩

end GenericSyntaxCore

section ContinuousTermsSyntax

/-- Alphabet of symbols for continuous terms over a variable type `V`: constants and connectives
`0̄` (`zero`), `⊕` (`add`), `¬` (`neg`), `κ` (`kappa`), parentheses `(` (`lparen`) and `)`
(`rparen`), and variables `var v`. -/
inductive ContinuousSym (V : Type*) : Type _
  | zero : ContinuousSym V
  | add : ContinuousSym V
  | neg : ContinuousSym V
  | kappa : ContinuousSym V
  | lparen : ContinuousSym V
  | rparen : ContinuousSym V
  | var : V → ContinuousSym V
  deriving DecidableEq, Repr

/-- Finite-variable specialization $S_t = \{\bar{0}, \oplus, \neg, \kappa, (, ), x_1, \dots, x_t\}$
of the continuous-term alphabet `ContinuousSym (Fin t)`. -/
abbrev ContinuousSymOn (t : ℕ) : Type := ContinuousSym (Fin t)

/-- Strings over the continuous-term alphabet `ContinuousSym V`. -/
abbrev ContinuousSymString (V : Type*) : Type _ := List (ContinuousSym V)

/-- Single formation step (clauses S1–S5) for a string `s` given the list `prev` of earlier strings
`τ₁, …, τ_{i-1}` in a formation sequence. Note that S1 allows `s = [.var v]` for any variable
`v : V` (e.g. `v : Fin t` on $S_t$), independent of the step index `i`. -/
def IsContinuousFormationStep {V : Type*} (prev : List (List (ContinuousSym V)))
    (s : List (ContinuousSym V)) : Prop :=
  (∃ v : V, s = [.var v]) ∨
  s = [.zero] ∨
  (∃ τ₁ ∈ prev, ∃ τ₂ ∈ prev, s = [.lparen] ++ τ₁ ++ [.add] ++ τ₂ ++ [.rparen]) ∨
  (∃ τ₁ ∈ prev, s = [.neg] ++ τ₁) ∨
  (∃ τ₁ ∈ prev, s = [.kappa] ++ τ₁)

/-- Definitional expansion of `IsContinuousFormationStep`. -/
theorem isContinuousFormationStep_def {V : Type*} (prev : List (List (ContinuousSym V)))
    (s : List (ContinuousSym V)) :
    IsContinuousFormationStep prev s =
      ((∃ v : V, s = [.var v]) ∨
       s = [.zero] ∨
       (∃ τ₁ ∈ prev, ∃ τ₂ ∈ prev, s = [.lparen] ++ τ₁ ++ [.add] ++ τ₂ ++ [.rparen]) ∨
       (∃ τ₁ ∈ prev, s = [.neg] ++ τ₁) ∨
       (∃ τ₁ ∈ prev, s = [.kappa] ++ τ₁)) := rfl

private lemma isContinuousFormationStep_mono {V : Type*}
    {prev₁ prev₂ : List (List (ContinuousSym V))} (hsub : ∀ s ∈ prev₁, s ∈ prev₂)
    {s : List (ContinuousSym V)} (hs : IsContinuousFormationStep prev₁ s) :
    IsContinuousFormationStep prev₂ s := by
  rcases hs with h | h | ⟨τ₁, h₁, τ₂, h₂, rfl⟩ | ⟨τ₁, h₁, rfl⟩ | ⟨τ₁, h₁, rfl⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨τ₁, hsub τ₁ h₁, τ₂, hsub τ₂ h₂, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨τ₁, hsub τ₁ h₁, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨τ₁, hsub τ₁ h₁, rfl⟩)))

/-- A finite sequence `seq = [τ₁, …, τ_n]` of strings on `ContinuousSym V` is a *formation
sequence* if every entry `seq[i]` satisfies one of S1–S5 with respect to the prefix `seq.take i` of
strictly preceding entries. -/
def IsContinuousFormationSeq {V : Type*} (seq : List (List (ContinuousSym V))) : Prop :=
  ∀ i : Fin seq.length, IsContinuousFormationStep (seq.take i.1) (seq.get i)

/-- Definitional expansion of `IsContinuousFormationSeq`. -/
theorem isContinuousFormationSeq_def {V : Type*} (seq : List (List (ContinuousSym V))) :
    IsContinuousFormationSeq seq =
      (∀ i : Fin seq.length, IsContinuousFormationStep (seq.take i.1) (seq.get i)) := rfl

/-- Characterization of `IsContinuousFormationSeq` on `[]`. -/
@[simp]
theorem isContinuousFormationSeq_nil {V : Type*} :
    IsContinuousFormationSeq ([] : List (List (ContinuousSym V))) :=
  fun i ↦ Fin.elim0 i

/-- Characterization of `IsContinuousFormationSeq (seq ++ [s])`. -/
theorem isContinuousFormationSeq_concat_iff {V : Type*} (seq : List (List (ContinuousSym V)))
    (s : List (ContinuousSym V)) :
    IsContinuousFormationSeq (seq ++ [s]) ↔
      IsContinuousFormationSeq seq ∧ IsContinuousFormationStep seq s := by
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, ?_⟩, fun ⟨hseq, hs⟩ i ↦ ?_⟩
  · have hi : i.1 < (seq ++ [s]).length := by simp
    have hstep := h ⟨i.1, hi⟩
    rwa [List.take_append_of_le_length (Nat.le_of_lt i.2),
      List.get_eq_getElem, List.getElem_append_left i.2] at hstep
  · have hlast := h ⟨seq.length, by simp⟩
    simpa [List.take_append_of_le_length] using hlast
  · by_cases hi : i.1 < seq.length
    · have hstep := hseq ⟨i.1, hi⟩
      rwa [List.take_append_of_le_length (Nat.le_of_lt hi),
        List.get_eq_getElem, List.getElem_append_left hi]
    · have heq : i.1 = seq.length := by have := i.2; simp at this; omega
      simpa [heq, List.take_append_of_le_length] using hs

private lemma isContinuousFormationSeq_append {V : Type*}
    {seq₁ seq₂ : List (List (ContinuousSym V))}
    (h₁ : IsContinuousFormationSeq seq₁) (h₂ : IsContinuousFormationSeq seq₂) :
    IsContinuousFormationSeq (seq₁ ++ seq₂) := by
  intro i
  by_cases hi : i.1 < seq₁.length
  · have hstep := h₁ ⟨i.1, hi⟩
    rwa [List.take_append_of_le_length (Nat.le_of_lt hi),
      List.get_eq_getElem, List.getElem_append_left hi]
  · have hle : seq₁.length ≤ i.1 := Nat.le_of_not_lt hi
    have hi₂ : i.1 - seq₁.length < seq₂.length := by have := i.2; simp at this; omega
    have hstep := h₂ ⟨i.1 - seq₁.length, hi₂⟩
    have hget : (seq₁ ++ seq₂).get i = seq₂.get ⟨i.1 - seq₁.length, hi₂⟩ := by
      simp [List.getElem_append_right hle]
    rw [hget, List.take_append]
    exact isContinuousFormationStep_mono (fun _ hx ↦ List.mem_append_right _ hx) hstep

private lemma isContinuousFormationSeq_take {V : Type*}
    {seq : List (List (ContinuousSym V))} (hseq : IsContinuousFormationSeq seq) (k : ℕ) :
    IsContinuousFormationSeq (seq.take k) :=
  formationSeq_take_step IsContinuousFormationStep hseq k

/-- A string `τ` on `ContinuousSym V` is a *continuous term string* if there exists a nonempty
formation sequence `seq` whose last element is `τ`. -/
def IsContinuousTermString {V : Type*} (τ : List (ContinuousSym V)) : Prop :=
  ∃ (seq : List (List (ContinuousSym V))) (hne : seq ≠ []),
    IsContinuousFormationSeq seq ∧ seq.getLast hne = τ

/-- Definitional expansion of `IsContinuousTermString`. -/
theorem isContinuousTermString_def {V : Type*} (τ : List (ContinuousSym V)) :
    IsContinuousTermString τ =
      (∃ (seq : List (List (ContinuousSym V))) (hne : seq ≠ []),
        IsContinuousFormationSeq seq ∧ seq.getLast hne = τ) := rfl

/-- Unfolding characterization of `IsContinuousTermString`. -/
@[simp, grind =]
theorem isContinuousTermString_iff {V : Type*} {τ : List (ContinuousSym V)} :
    IsContinuousTermString τ ↔
      ∃ (seq : List (List (ContinuousSym V))) (hne : seq ≠ []),
        IsContinuousFormationSeq seq ∧ seq.getLast hne = τ := Iff.rfl

/-- Every entry occurring in a continuous formation sequence is itself a continuous term string. -/
theorem isContinuousTermString_of_mem_formationSeq {V : Type*}
    {seq : List (List (ContinuousSym V))} (hseq : IsContinuousFormationSeq seq)
    {s : List (ContinuousSym V)} (hs : s ∈ seq) : IsContinuousTermString s := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hs
  let pre := seq.take (i.1 + 1)
  have hne : pre ≠ [] := by
    intro h; have hlen := congrArg List.length h; simp [pre] at hlen
  refine ⟨pre, hne, isContinuousFormationSeq_take hseq (i.1 + 1), ?_⟩
  rw [List.getLast_eq_getElem hne]
  simp [pre]

/-- Clause S1: `[.var v]` is a continuous term string for every `v : V`. -/
theorem isContinuousTermString_var {V : Type*} (v : V) :
    IsContinuousTermString ([.var v] : List (ContinuousSym V)) :=
  ⟨[[.var v]], List.cons_ne_nil _ _, fun i ↦ by
    have hi : i.1 = 0 := by
      have := i.2; simp only [List.length_cons, List.length_nil] at this; omega
    simp [IsContinuousFormationStep], rfl⟩

/-- Clause S2: `[.zero]` is a continuous term string. -/
theorem isContinuousTermString_zero {V : Type*} :
    IsContinuousTermString ([.zero] : List (ContinuousSym V)) :=
  ⟨[[.zero]], List.cons_ne_nil _ _, fun i ↦ by
    have hi : i.1 = 0 := by
      have := i.2; simp only [List.length_cons, List.length_nil] at this; omega
    simp [IsContinuousFormationStep], rfl⟩

/-- Clause S3: if `τ₁` and `τ₂` are continuous term strings, then
`[.lparen] ++ τ₁ ++ [.add] ++ τ₂ ++ [.rparen]` is a continuous term string. -/
theorem isContinuousTermString_add {V : Type*} {τ₁ τ₂ : List (ContinuousSym V)}
    (h₁ : IsContinuousTermString τ₁) (h₂ : IsContinuousTermString τ₂) :
    IsContinuousTermString ([.lparen] ++ τ₁ ++ [.add] ++ τ₂ ++ [.rparen]) := by
  obtain ⟨seq₁, hne₁, hf₁, rfl⟩ := h₁
  obtain ⟨seq₂, hne₂, hf₂, rfl⟩ := h₂
  refine ⟨(seq₁ ++ seq₂) ++ [[.lparen] ++ seq₁.getLast hne₁ ++ [.add] ++
      seq₂.getLast hne₂ ++ [.rparen]], by simp,
    (isContinuousFormationSeq_concat_iff _ _).mpr ⟨isContinuousFormationSeq_append hf₁ hf₂,
      Or.inr (Or.inr (Or.inl ⟨_, List.mem_append_left _ (List.getLast_mem hne₁),
        _, List.mem_append_right _ (List.getLast_mem hne₂), rfl⟩))⟩, by simp⟩

/-- Clause S4: if `τ₁` is a continuous term string, then `[.neg] ++ τ₁` is a continuous term
string. -/
theorem isContinuousTermString_neg {V : Type*} {τ₁ : List (ContinuousSym V)}
    (h₁ : IsContinuousTermString τ₁) : IsContinuousTermString ([.neg] ++ τ₁) := by
  obtain ⟨seq₁, hne₁, hf₁, rfl⟩ := h₁
  refine ⟨seq₁ ++ [[.neg] ++ seq₁.getLast hne₁], by simp,
    (isContinuousFormationSeq_concat_iff _ _).mpr
      ⟨hf₁, Or.inr (Or.inr (Or.inr (Or.inl ⟨_, List.getLast_mem hne₁, rfl⟩)))⟩, by simp⟩

/-- Clause S5: if `τ₁` is a continuous term string, then `[.kappa] ++ τ₁` is a continuous term
string. -/
theorem isContinuousTermString_kappa {V : Type*} {τ₁ : List (ContinuousSym V)}
    (h₁ : IsContinuousTermString τ₁) : IsContinuousTermString ([.kappa] ++ τ₁) := by
  obtain ⟨seq₁, hne₁, hf₁, rfl⟩ := h₁
  refine ⟨seq₁ ++ [[.kappa] ++ seq₁.getLast hne₁], by simp,
    (isContinuousFormationSeq_concat_iff _ _).mpr
      ⟨hf₁, Or.inr (Or.inr (Or.inr (Or.inr ⟨_, List.getLast_mem hne₁, rfl⟩)))⟩, by simp⟩

/-- Decomposition of any continuous term string into one of S1–S5 whose immediate subterms are
themselves continuous term strings. -/
theorem isContinuousTermString_cases {V : Type*} {τ : List (ContinuousSym V)}
    (hτ : IsContinuousTermString τ) :
    (∃ v : V, τ = [.var v]) ∨
    τ = [.zero] ∨
    (∃ τ₁ τ₂, IsContinuousTermString τ₁ ∧ IsContinuousTermString τ₂ ∧
      τ = [.lparen] ++ τ₁ ++ [.add] ++ τ₂ ++ [.rparen]) ∨
    (∃ τ₁, IsContinuousTermString τ₁ ∧ τ = [.neg] ++ τ₁) ∨
    (∃ τ₁, IsContinuousTermString τ₁ ∧ τ = [.kappa] ++ τ₁) := by
  obtain ⟨prev, hmem_sub, hstep⟩ := last_formationStep_of_termString hτ
  rcases hstep with h | h | ⟨τ₁, h₁, τ₂, h₂, heq⟩ | ⟨τ₁, h₁, heq⟩ | ⟨τ₁, h₁, heq⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨τ₁, τ₂, hmem_sub τ₁ h₁, hmem_sub τ₂ h₂, heq⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨τ₁, hmem_sub τ₁ h₁, heq⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨τ₁, hmem_sub τ₁ h₁, heq⟩)))

private def continuousSymEquivGen (V : Type*) :
    ContinuousSym V ≃ GenSym (Fin 2) Unit V where
  toFun
    | .zero => .zero
    | .add => .binary ()
    | .neg => .unary 0
    | .kappa => .unary 1
    | .lparen => .lparen
    | .rparen => .rparen
    | .var v => .var v
  invFun
    | .zero => .zero
    | .binary () => .add
    | .unary 0 => .neg
    | .unary 1 => .kappa
    | .lparen => .lparen
    | .rparen => .rparen
    | .var v => .var v
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with _ | u | b | _ | _ | v
    · rfl
    · match u with | 0 => rfl | 1 => rfl
    · cases b; rfl
    · rfl
    · rfl
    · rfl

private lemma continuousFormationStep_iff_gen {V : Type*}
    (prev : List (List (ContinuousSym V))) (s : List (ContinuousSym V)) :
    IsContinuousFormationStep prev s ↔
      IsGenFormationStep (prev.map (List.map (continuousSymEquivGen V)))
        (s.map (continuousSymEquivGen V)) := by
  let e := continuousSymEquivGen V
  have hmap_inj : Function.Injective (List.map e) := List.map_injective_iff.mpr e.injective
  refine ⟨?_, ?_⟩
  · rintro (⟨v, rfl⟩ | rfl | ⟨τ₁, h₁, τ₂, h₂, rfl⟩ | ⟨τ₁, h₁, rfl⟩ | ⟨τ₁, h₁, rfl⟩)
    · exact Or.inl ⟨v, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨(), τ₁.map e, List.mem_map_of_mem h₁,
        τ₂.map e, List.mem_map_of_mem h₂, by simp [e, continuousSymEquivGen]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨0, τ₁.map e, List.mem_map_of_mem h₁,
        by simp [e, continuousSymEquivGen]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨1, τ₁.map e, List.mem_map_of_mem h₁,
        by simp [e, continuousSymEquivGen]⟩))
  · rintro (⟨v, hv⟩ | h0 | ⟨_, σ₁, h₁, σ₂, h₂, hadd⟩ | ⟨u, σ₁, h₁, hun⟩)
    · exact Or.inl ⟨v, hmap_inj hv⟩
    · exact Or.inr (Or.inl (hmap_inj h0))
    · obtain ⟨τ₁, hτ₁, rfl⟩ := List.mem_map.mp h₁
      obtain ⟨τ₂, hτ₂, rfl⟩ := List.mem_map.mp h₂
      refine Or.inr (Or.inr (Or.inl ⟨τ₁, hτ₁, τ₂, hτ₂, hmap_inj ?_⟩))
      simpa [e, continuousSymEquivGen] using hadd
    · obtain ⟨τ₁, hτ₁, rfl⟩ := List.mem_map.mp h₁
      match u with
      | 0 => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨τ₁, hτ₁, hmap_inj (by
          simpa [e, continuousSymEquivGen] using hun)⟩)))
      | 1 => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨τ₁, hτ₁, hmap_inj (by
          simpa [e, continuousSymEquivGen] using hun)⟩)))

private lemma isContinuousTermString_iff_isGenTermString {V : Type*}
    (τ : List (ContinuousSym V)) :
    IsContinuousTermString τ ↔
      IsGenTermString (τ.map (continuousSymEquivGen V)) := by
  let e := continuousSymEquivGen V
  let f : List (ContinuousSym V) → List (GenSym (Fin 2) Unit V) := List.map e
  let g : List (GenSym (Fin 2) Unit V) → List (ContinuousSym V) := List.map e.symm
  have hgf : ∀ s, g (f s) = s := fun s ↦ by simp [f, g, e]
  have hfg : ∀ s, f (g s) = s := fun s ↦ by simp [f, g, e]
  refine ⟨fun ⟨seq, hne, hseq, hlast⟩ ↦ ?_, fun ⟨seq, hne, hseq, hlast⟩ ↦ ?_⟩
  · have hne' : seq.map f ≠ [] := by simpa using hne
    refine ⟨seq.map f, hne', fun i ↦ ?_, ?_⟩
    · have hi : i.1 < seq.length := by simpa using i.2
      have htake : (seq.map f).take i.1 = (seq.take i.1).map f := List.map_take.symm
      have hget : (seq.map f).get i = f (seq.get ⟨i.1, hi⟩) := by simp
      rw [htake, hget]
      exact (continuousFormationStep_iff_gen (seq.take i.1) (seq.get ⟨i.1, hi⟩)).mp
        (hseq ⟨i.1, hi⟩)
    · rw [List.getLast_map hne', hlast]
  · have hne' : seq.map g ≠ [] := by simpa using hne
    refine ⟨seq.map g, hne', fun i ↦ ?_, ?_⟩
    · have hi : i.1 < seq.length := by simpa using i.2
      refine (continuousFormationStep_iff_gen ((seq.map g).take i.1)
        ((seq.map g).get i)).mpr ?_
      have hmap_take : ((seq.map g).take i.1).map f = seq.take i.1 := by
        rw [← List.map_take, List.map_map]
        have hid : f ∘ g = id := funext hfg
        rw [hid, List.map_id]
      have hmap_get : ((seq.map g).get i).map e = seq.get ⟨i.1, hi⟩ := by
        simp [g, e]
      rw [hmap_take, hmap_get]
      exact hseq ⟨i.1, hi⟩
    · rw [List.getLast_map hne', hlast]
      exact hgf τ

/-- **Proper-Prefix Freeness of Continuous Terms**: no proper initial segment (`p <+: τ` with
`p ≠ τ`) of a continuous term string `τ` is a continuous term string. -/
theorem not_isContinuousTermString_of_properPrefix {V : Type*}
    {p τ : List (ContinuousSym V)}
    (hτ : IsContinuousTermString τ) (hp : p <+: τ) (hne : p ≠ τ) :
    ¬ IsContinuousTermString p := by
  rw [isContinuousTermString_iff_isGenTermString] at hτ ⊢
  have hinj : Function.Injective (List.map (continuousSymEquivGen V)) :=
    List.map_injective_iff.mpr (continuousSymEquivGen V).injective
  exact not_isGenTermString_of_properPrefix hτ (hp.map _) (hinj.ne hne)

/-- Uniqueness of binary decomposition for parenthesized sums of continuous term strings: if
`([.lparen] ++ τ₁ ++ [.add] ++ τ₂ ++ [.rparen]) = ([.lparen] ++ σ₁ ++ [.add] ++ σ₂ ++ [.rparen])`
for continuous term strings `τ₁, τ₂, σ₁, σ₂`, then `τ₁ = σ₁` and `τ₂ = σ₂`. -/
theorem continuousTermString_add_inj {V : Type*}
    {τ₁ τ₂ σ₁ σ₂ : List (ContinuousSym V)}
    (hτ₁ : IsContinuousTermString τ₁) (hσ₁ : IsContinuousTermString σ₁)
    (heq : [.lparen] ++ τ₁ ++ [.add] ++ τ₂ ++ [.rparen] =
      [.lparen] ++ σ₁ ++ [.add] ++ σ₂ ++ [.rparen]) :
    τ₁ = σ₁ ∧ τ₂ = σ₂ := by
  let e := continuousSymEquivGen V
  have hmap := congrArg (List.map e) heq
  simp only [List.map_append, List.map_cons, List.map_nil] at hmap
  have hmap' :
      [.lparen] ++ τ₁.map e ++ [.binary ()] ++ τ₂.map e ++ [.rparen] =
        [.lparen] ++ σ₁.map e ++ [.binary ()] ++ σ₂.map e ++ [.rparen] := by
    simpa [e, continuousSymEquivGen] using hmap
  have h12 := genTermString_binary_inj
    ((isContinuousTermString_iff_isGenTermString τ₁).mp hτ₁)
    ((isContinuousTermString_iff_isGenTermString σ₁).mp hσ₁) hmap'
  have hinj : Function.Injective (List.map e) := List.map_injective_iff.mpr e.injective
  exact ⟨hinj h12.2.1, hinj h12.2.2⟩

/-! ### Inductive Syntax Tree `ContinuousTerm V` and Bijection with Term Strings -/

/-- Inductive syntax tree of continuous terms over a variable type `V`. -/
inductive ContinuousTerm (V : Type*) : Type _
  | var : V → ContinuousTerm V
  | zero : ContinuousTerm V
  | add : ContinuousTerm V → ContinuousTerm V → ContinuousTerm V
  | neg : ContinuousTerm V → ContinuousTerm V
  | kappa : ContinuousTerm V → ContinuousTerm V
  deriving DecidableEq, Repr

/-- Finite-variable specialization `ContinuousTerm (Fin t)` corresponding to continuous terms over
$S_t = \{\bar{0}, \oplus, \neg, \kappa, (, ), x_1, \dots, x_t\}$. -/
abbrev ContinuousTermOn (t : ℕ) : Type := ContinuousTerm (Fin t)

namespace ContinuousTerm

/-- Serialize a syntax tree `ContinuousTerm V` to its fully parenthesized symbol string in
`List (ContinuousSym V)`. -/
def toString {V : Type*} : ContinuousTerm V → List (ContinuousSym V)
  | .var v => [.var v]
  | .zero => [.zero]
  | .add t₁ t₂ => [.lparen] ++ t₁.toString ++ [.add] ++ t₂.toString ++ [.rparen]
  | .neg t₁ => [.neg] ++ t₁.toString
  | .kappa t₁ => [.kappa] ++ t₁.toString

@[simp, grind =]
theorem toString_var {V : Type*} (v : V) : (var v).toString = [.var v] := rfl

@[simp, grind =]
theorem toString_zero {V : Type*} : (zero : ContinuousTerm V).toString = [.zero] := rfl

@[simp, grind =]
theorem toString_add {V : Type*} (t₁ t₂ : ContinuousTerm V) :
    (add t₁ t₂).toString = [.lparen] ++ t₁.toString ++ [.add] ++ t₂.toString ++ [.rparen] := rfl

@[simp, grind =]
theorem toString_neg {V : Type*} (t₁ : ContinuousTerm V) :
    (neg t₁).toString = [.neg] ++ t₁.toString := rfl

@[simp, grind =]
theorem toString_kappa {V : Type*} (t₁ : ContinuousTerm V) :
    (kappa t₁).toString = [.kappa] ++ t₁.toString := rfl

/-- The serialized string `t.toString` of every `t : ContinuousTerm V` is a well-formed continuous
term string. -/
theorem isContinuousTermString_toString {V : Type*} (t : ContinuousTerm V) :
    IsContinuousTermString t.toString := by
  induction t with
  | var v => exact isContinuousTermString_var v
  | zero => exact isContinuousTermString_zero
  | add _ _ ih₁ ih₂ => exact isContinuousTermString_add ih₁ ih₂
  | neg _ ih => exact isContinuousTermString_neg ih
  | kappa _ ih => exact isContinuousTermString_kappa ih

/-- `ContinuousTerm.toString` is injective: distinct syntax trees serialize to distinct strings. -/
theorem toString_injective {V : Type*} :
    Function.Injective (toString : ContinuousTerm V → List (ContinuousSym V)) := by
  intro t₁
  induction t₁ with
  | var v =>
    intro t₂ h
    cases t₂ with
    | var w =>
      have hv : v = w := ContinuousSym.var.inj (List.cons.inj h).1
      exact congrArg var hv
    | _ => cases h
  | zero =>
    intro t₂ h
    cases t₂ with
    | zero => rfl
    | _ => cases h
  | add a₁ a₂ ih₁ ih₂ =>
    intro t₂ h
    cases t₂ with
    | add b₁ b₂ =>
      obtain ⟨hs₁, hs₂⟩ := continuousTermString_add_inj
        (isContinuousTermString_toString a₁) (isContinuousTermString_toString b₁) h
      rw [ih₁ hs₁, ih₂ hs₂]
    | _ => cases h
  | neg a ih =>
    intro t₂ h
    cases t₂ with
    | neg b => exact congrArg neg (ih (List.cons.inj h).2)
    | _ => cases h
  | kappa a ih =>
    intro t₂ h
    cases t₂ with
    | kappa b => exact congrArg kappa (ih (List.cons.inj h).2)
    | _ => cases h

/-- Every continuous term string is the serialization of at least one `ContinuousTerm V`. -/
theorem exists_continuousTerm_of_isContinuousTermString {V : Type*}
    {s : List (ContinuousSym V)} (hs : IsContinuousTermString s) :
    ∃ t : ContinuousTerm V, t.toString = s := by
  have key : ∀ n : ℕ, ∀ s : List (ContinuousSym V), s.length = n → IsContinuousTermString s →
      ∃ t : ContinuousTerm V, t.toString = s := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro s hlen hs
      subst hlen
      rcases isContinuousTermString_cases hs with
        ⟨v, rfl⟩ | rfl | ⟨τ₁, τ₂, h₁, h₂, rfl⟩ | ⟨τ₁, h₁, rfl⟩ | ⟨τ₁, h₁, rfl⟩
      · exact ⟨.var v, rfl⟩
      · exact ⟨.zero, rfl⟩
      · obtain ⟨t₁, rfl⟩ := ih τ₁.length (by simp [List.length_append]) τ₁ rfl h₁
        obtain ⟨t₂, rfl⟩ := ih τ₂.length (by simp [List.length_append]; omega) τ₂ rfl h₂
        exact ⟨.add t₁ t₂, rfl⟩
      · obtain ⟨t₁, rfl⟩ := ih τ₁.length (by simp) τ₁ rfl h₁
        exact ⟨.neg t₁, rfl⟩
      · obtain ⟨t₁, rfl⟩ := ih τ₁.length (by simp) τ₁ rfl h₁
        exact ⟨.kappa t₁, rfl⟩
  exact key s.length s rfl hs

end ContinuousTerm

/-- Characterization of continuous term strings by unique parse trees: a string `s` satisfies
`IsContinuousTermString s` if and only if there exists a unique `t : ContinuousTerm V` with
`t.toString = s`. -/
theorem isContinuousTermString_iff_existsUnique_continuousTerm {V : Type*}
    (s : List (ContinuousSym V)) :
    IsContinuousTermString s ↔ ∃! t : ContinuousTerm V, t.toString = s := by
  refine ⟨fun hs ↦ ?_, fun ⟨t, ht, _⟩ ↦ ht ▸ t.isContinuousTermString_toString⟩
  obtain ⟨t, rfl⟩ := ContinuousTerm.exists_continuousTerm_of_isContinuousTermString hs
  exact ⟨t, rfl, fun t' ht' ↦ ContinuousTerm.toString_injective ht'⟩

/-- Canonical bijection between inductive syntax trees `ContinuousTerm V` and well-formed
continuous term strings `{s : List (ContinuousSym V) // IsContinuousTermString s}`. -/
noncomputable def continuousTermEquivString (V : Type*) :
    ContinuousTerm V ≃ {s : List (ContinuousSym V) // IsContinuousTermString s} :=
  Equiv.ofBijective
    (fun t ↦ ⟨t.toString, t.isContinuousTermString_toString⟩)
    ⟨fun _ _ h ↦ ContinuousTerm.toString_injective (congrArg Subtype.val h),
     fun s ↦ let ⟨t, ht⟩ := ContinuousTerm.exists_continuousTerm_of_isContinuousTermString s.2
       ⟨t, Subtype.ext ht⟩⟩

@[simp, grind =]
theorem coe_continuousTermEquivString {V : Type*} (t : ContinuousTerm V) :
    (continuousTermEquivString V t).1 = t.toString := rfl

@[simp, grind =]
theorem toString_continuousTermEquivString_symm {V : Type*}
    (s : {s : List (ContinuousSym V) // IsContinuousTermString s}) :
    ((continuousTermEquivString V).symm s).toString = s.1 :=
  congrArg Subtype.val ((continuousTermEquivString V).apply_symm_apply s)

private def continuousTermTag {V : Type*} : ContinuousTerm V → Fin 5
  | .var _ => 0
  | .zero => 1
  | .add _ _ => 2
  | .neg _ => 3
  | .kappa _ => 4

/-- **Unique Readability Theorem for Continuous Terms**: every continuous term string `τ` satisfies
*exactly one* of the five formation clauses S1–S5, and the witnessing variable or immediate
subterm(s) are uniquely determined. -/
theorem continuousTermString_unique_readability {V : Type*} {τ : List (ContinuousSym V)}
    (hτ : IsContinuousTermString τ) :
    let P : Fin 5 → Prop
      | 0 => ∃! v : V, τ = [.var v]
      | 1 => τ = [.zero]
      | 2 => ∃! p : List (ContinuousSym V) × List (ContinuousSym V),
          IsContinuousTermString p.1 ∧ IsContinuousTermString p.2 ∧
            τ = [.lparen] ++ p.1 ++ [.add] ++ p.2 ++ [.rparen]
      | 3 => ∃! τ₁ : List (ContinuousSym V), IsContinuousTermString τ₁ ∧ τ = [.neg] ++ τ₁
      | 4 => ∃! τ₁ : List (ContinuousSym V), IsContinuousTermString τ₁ ∧ τ = [.kappa] ++ τ₁
    ∃! k : Fin 5, P k := by
  intro P
  obtain ⟨t, ht⟩ := ContinuousTerm.exists_continuousTerm_of_isContinuousTermString hτ
  have hex : P (continuousTermTag t) := by
    subst ht
    cases t with
    | var v => exact ⟨v, rfl, fun w hw ↦ (ContinuousSym.var.inj (List.cons.inj hw).1).symm⟩
    | zero => rfl
    | add t₁ t₂ =>
      refine ⟨(t₁.toString, t₂.toString),
        ⟨t₁.isContinuousTermString_toString, t₂.isContinuousTermString_toString, rfl⟩,
        fun ⟨σ₁, σ₂⟩ ⟨hσ₁, _, heq⟩ ↦ ?_⟩
      obtain ⟨h1, h2⟩ := continuousTermString_add_inj
        hσ₁ t₁.isContinuousTermString_toString heq.symm
      exact Prod.ext h1 h2
    | neg t₁ =>
      exact ⟨t₁.toString, ⟨t₁.isContinuousTermString_toString, rfl⟩,
        fun σ₁ ⟨_, heq⟩ ↦ (List.cons.inj heq).2.symm⟩
    | kappa t₁ =>
      exact ⟨t₁.toString, ⟨t₁.isContinuousTermString_toString, rfl⟩,
        fun σ₁ ⟨_, heq⟩ ↦ (List.cons.inj heq).2.symm⟩
  refine ⟨continuousTermTag t, hex, fun j hj ↦ ?_⟩
  subst ht
  match j with
  | 0 =>
    rcases hj with ⟨v, hv, _⟩
    have hv' : ContinuousTerm.var v = t := ContinuousTerm.toString_injective hv.symm
    subst hv'; rfl
  | 1 =>
    have hz : ContinuousTerm.zero = t := ContinuousTerm.toString_injective hj.symm
    subst hz; rfl
  | 2 =>
    rcases hj with ⟨⟨σ₁, σ₂⟩, ⟨h₁, h₂, hσ⟩, _⟩
    obtain ⟨t₁, rfl⟩ := ContinuousTerm.exists_continuousTerm_of_isContinuousTermString h₁
    obtain ⟨t₂, rfl⟩ := ContinuousTerm.exists_continuousTerm_of_isContinuousTermString h₂
    have ha : ContinuousTerm.add t₁ t₂ = t := ContinuousTerm.toString_injective hσ.symm
    subst ha; rfl
  | 3 =>
    rcases hj with ⟨σ₁, ⟨h₁, hσ⟩, _⟩
    obtain ⟨t₁, rfl⟩ := ContinuousTerm.exists_continuousTerm_of_isContinuousTermString h₁
    have hn : ContinuousTerm.neg t₁ = t := ContinuousTerm.toString_injective hσ.symm
    subst hn; rfl
  | 4 =>
    rcases hj with ⟨σ₁, ⟨h₁, hσ⟩, _⟩
    obtain ⟨t₁, rfl⟩ := ContinuousTerm.exists_continuousTerm_of_isContinuousTermString h₁
    have hk : ContinuousTerm.kappa t₁ = t := ContinuousTerm.toString_injective hσ.symm
    subst hk; rfl

/-! ### Evaluation of Continuous Terms and Homomorphism Commutation -/

namespace ContinuousTerm

/-- Derived constant term `1̄ := ¬0̄` (`neg zero`) in `ContinuousTerm V`. -/
def one {V : Type*} : ContinuousTerm V := .neg .zero

/-- Chang distance term `(¬(¬τ ⊕ σ) ⊕ ¬(¬σ ⊕ τ))` between two continuous terms `τ, σ`. -/
def dist {V : Type*} (τ σ : ContinuousTerm V) : ContinuousTerm V :=
  .add (.neg (.add (.neg τ) σ)) (.neg (.add (.neg σ) τ))

/-- Evaluate a continuous term `τ : ContinuousTerm V` in a continuous algebra `A` under variable
assignment `v : V → A`. -/
def eval {V A : Type*} [ContinuousAlgebra A] (v : V → A) : ContinuousTerm V → A
  | .var x => v x
  | .zero => MVAlgebra.mvZero
  | .add t₁ t₂ => MVAlgebra.mvAdd (t₁.eval v) (t₂.eval v)
  | .neg t₁ => MVAlgebra.mvNeg (t₁.eval v)
  | .kappa t₁ => ContinuousAlgebra.kappa (t₁.eval v)

@[simp, grind =]
theorem eval_var {V A : Type*} [ContinuousAlgebra A] (v : V → A) (x : V) :
    (var x).eval v = v x := rfl

@[simp, grind =]
theorem eval_zero {V A : Type*} [ContinuousAlgebra A] (v : V → A) :
    (zero : ContinuousTerm V).eval v = MVAlgebra.mvZero := rfl

@[simp, grind =]
theorem eval_one {V A : Type*} [ContinuousAlgebra A] (v : V → A) :
    (one : ContinuousTerm V).eval v = MVAlgebra.mvOne := rfl

@[simp, grind =]
theorem eval_add {V A : Type*} [ContinuousAlgebra A] (v : V → A) (t₁ t₂ : ContinuousTerm V) :
    (add t₁ t₂).eval v = MVAlgebra.mvAdd (t₁.eval v) (t₂.eval v) := rfl

@[simp, grind =]
theorem eval_neg {V A : Type*} [ContinuousAlgebra A] (v : V → A) (t₁ : ContinuousTerm V) :
    (neg t₁).eval v = MVAlgebra.mvNeg (t₁.eval v) := rfl

@[simp, grind =]
theorem eval_kappa {V A : Type*} [ContinuousAlgebra A] (v : V → A) (t₁ : ContinuousTerm V) :
    (kappa t₁).eval v = ContinuousAlgebra.kappa (t₁.eval v) := rfl

theorem eval_dist {V A : Type*} [ContinuousAlgebra A] (v : V → A) (τ σ : ContinuousTerm V) :
    (dist τ σ).eval v =
      MVAlgebra.mvAdd
        (MVAlgebra.mvNeg (MVAlgebra.mvAdd (MVAlgebra.mvNeg (τ.eval v)) (σ.eval v)))
        (MVAlgebra.mvNeg (MVAlgebra.mvAdd (MVAlgebra.mvNeg (σ.eval v)) (τ.eval v))) := rfl

/-- Rename variables in a `ContinuousTerm` along a function `f : V → W`. -/
def map {V W : Type*} (f : V → W) : ContinuousTerm V → ContinuousTerm W
  | .var x => .var (f x)
  | .zero => .zero
  | .add t₁ t₂ => .add (t₁.map f) (t₂.map f)
  | .neg t₁ => .neg (t₁.map f)
  | .kappa t₁ => .kappa (t₁.map f)

@[simp, grind =]
theorem eval_map {V W A : Type*} [ContinuousAlgebra A] (f : V → W) (v : W → A)
    (t : ContinuousTerm V) : (t.map f).eval v = t.eval (v ∘ f) := by
  induction t with
  | var _ | zero => rfl
  | add _ _ ih₁ ih₂ => simp [map, ih₁, ih₂]
  | neg _ ih => simp [map, ih]
  | kappa _ ih => simp [map, ih]

end ContinuousTerm

/-- Evaluate a well-formed continuous term string `τ` (`hτ : IsContinuousTermString τ`) in a
continuous algebra `A` under variable assignment `v : V → A`, well-defined via unique readability
(`continuousTermEquivString`). -/
noncomputable def evalContinuousTermString {V A : Type*} [ContinuousAlgebra A] (v : V → A)
    (τ : List (ContinuousSym V)) (hτ : IsContinuousTermString τ) : A :=
  ((continuousTermEquivString V).symm ⟨τ, hτ⟩).eval v

@[simp, grind =]
theorem evalContinuousTermString_toString {V A : Type*} [ContinuousAlgebra A] (v : V → A)
    (t : ContinuousTerm V) :
    evalContinuousTermString v t.toString t.isContinuousTermString_toString = t.eval v := by
  change ((continuousTermEquivString V).symm (continuousTermEquivString V t)).eval v = t.eval v
  rw [(continuousTermEquivString V).symm_apply_apply]

/-- Every continuous homomorphism `h : ContinuousHom A B` commutes with `ContinuousTerm.eval`. -/
@[simp, grind =]
theorem ContinuousHom.map_eval {V A B : Type*} [ContinuousAlgebra A] [ContinuousAlgebra B]
    (h : ContinuousHom A B) (v : V → A) (τ : ContinuousTerm V) :
    h (τ.eval v) = τ.eval (h ∘ v) := by
  induction τ with
  | var _ => rfl
  | zero => exact h.map_mvZero
  | add _ _ ih₁ ih₂ => rw [ContinuousTerm.eval_add, h.map_mvAdd, ih₁, ih₂, ContinuousTerm.eval_add]
  | neg _ ih => rw [ContinuousTerm.eval_neg, h.map_mvNeg, ih, ContinuousTerm.eval_neg]
  | kappa _ ih => rw [ContinuousTerm.eval_kappa, h.map_kappa, ih, ContinuousTerm.eval_kappa]

/-- Every continuous homomorphism `h : ContinuousHom A B` commutes with string-level term
evaluation `evalContinuousTermString`. -/
theorem ContinuousHom.map_evalContinuousTermString {V A B : Type*}
    [ContinuousAlgebra A] [ContinuousAlgebra B] (h : ContinuousHom A B) (v : V → A)
    (τ : List (ContinuousSym V)) (hτ : IsContinuousTermString τ) :
    h (evalContinuousTermString v τ hτ) = evalContinuousTermString (h ∘ v) τ hτ :=
  h.map_eval v _

end ContinuousTermsSyntax

/-! ### Section 2: Continuous Equations, Distance Reduction, and Chain Completeness -/

section ContinuousEquations

/-- A *continuous equation* `τ = σ` over variables `V` is an ordered pair of continuous terms
`lhs, rhs : ContinuousTerm V`. -/
structure ContinuousEquation (V : Type*) where
  /-- Left-hand continuous term `τ`. -/
  lhs : ContinuousTerm V
  /-- Right-hand continuous term `σ`. -/
  rhs : ContinuousTerm V
  deriving DecidableEq, Repr

/-- Satisfaction `A ⊨ τ = σ` of a continuous equation `eq : ContinuousEquation V` in a continuous
algebra `A`: for every assignment `v : V → A`, `eq.lhs.eval v = eq.rhs.eval v`. -/
def SatisfiesEquation {V : Type*} (A : Type*) [ContinuousAlgebra A]
    (eq : ContinuousEquation V) : Prop :=
  ∀ v : V → A, eq.lhs.eval v = eq.rhs.eval v

/-- Definitional expansion of `SatisfiesEquation`. -/
theorem satisfiesEquation_def {V : Type*} (A : Type*) [ContinuousAlgebra A]
    (eq : ContinuousEquation V) :
    SatisfiesEquation A eq = (∀ v : V → A, eq.lhs.eval v = eq.rhs.eval v) := rfl

/-- Unfolding characterization of `SatisfiesEquation`. -/
@[simp, grind =]
theorem satisfiesEquation_iff {V : Type*} {A : Type*} [ContinuousAlgebra A]
    {eq : ContinuousEquation V} :
    SatisfiesEquation A eq ↔ ∀ v : V → A, eq.lhs.eval v = eq.rhs.eval v := Iff.rfl

/-- String-level satisfaction `A ⊨ τ = σ` of a pair of continuous term strings `τ, σ`. -/
def SatisfiesStringEquation {V : Type*} (A : Type*) [ContinuousAlgebra A]
    (τ σ : List (ContinuousSym V))
    (hτ : IsContinuousTermString τ) (hσ : IsContinuousTermString σ) : Prop :=
  ∀ v : V → A, evalContinuousTermString v τ hτ = evalContinuousTermString v σ hσ

/-- Equivalence between string-level equation satisfaction and AST-level `SatisfiesEquation`. -/
theorem satisfiesStringEquation_iff {V : Type*} (A : Type*) [ContinuousAlgebra A]
    (τ σ : List (ContinuousSym V))
    (hτ : IsContinuousTermString τ) (hσ : IsContinuousTermString σ) :
    SatisfiesStringEquation A τ σ hτ hσ ↔
      SatisfiesEquation A
        ⟨(continuousTermEquivString V).symm ⟨τ, hτ⟩,
         (continuousTermEquivString V).symm ⟨σ, hσ⟩⟩ := Iff.rfl

/-- Reduction of arbitrary continuous equations to zero equations: for every continuous algebra `A`
and continuous terms `τ, σ`, `A ⊨ τ = σ` if and only if
`A ⊨ (¬(¬τ ⊕ σ) ⊕ ¬(¬σ ⊕ τ)) = 0̄`. -/
theorem satisfiesEquation_iff_dist_eq_zero {V : Type*} (A : Type*) [ContinuousAlgebra A]
    (τ σ : ContinuousTerm V) :
    SatisfiesEquation A ⟨τ, σ⟩ ↔
      SatisfiesEquation A
        ⟨.add (.neg (.add (.neg τ) σ)) (.neg (.add (.neg σ) τ)), .zero⟩ :=
  forall_congr' fun v ↦ eq_iff_mvAdd_mvNeg_mvImp_eq_mvZero (τ.eval v) (σ.eval v)

/-- Subdirect products preserve continuous equation satisfaction: if `A` is a subdirect product of
`{α i}` and every factor `α i` satisfies `eq`, then `A` satisfies `eq`. -/
theorem satisfiesEquation_of_isSubdirectProduct {V : Type*} {A : Type*} [ContinuousAlgebra A]
    {ι : Type*} {α : ι → Type*} [∀ i, ContinuousAlgebra (α i)]
    (hsub : IsSubdirectProduct (A := A) α) {eq : ContinuousEquation V}
    (hall : ∀ i : ι, SatisfiesEquation (α i) eq) : SatisfiesEquation A eq := by
  obtain ⟨h, hinj, _⟩ := hsub
  intro v
  apply hinj
  ext i
  let πh : ContinuousHom A (α i) := (ContinuousHom.piProj i).comp h
  calc h (eq.lhs.eval v) i
      = πh (eq.lhs.eval v) := rfl
    _ = eq.lhs.eval (πh ∘ v) := πh.map_eval v eq.lhs
    _ = eq.rhs.eval (πh ∘ v) := hall i (πh ∘ v)
    _ = πh (eq.rhs.eval v) := (πh.map_eval v eq.rhs).symm
    _ = h (eq.rhs.eval v) i := rfl

/-- **Chain Completeness for Continuous Algebras** (universe-polymorphic in `Type u`): a continuous
equation `eq : ContinuousEquation V` is satisfied by every continuous algebra in `Type u` if and
only if it is satisfied by every continuous chain in `Type u`. -/
theorem forall_satisfiesEquation_iff_chains.{u} {V : Type*} (eq : ContinuousEquation V) :
    (∀ (A : Type u) [ContinuousAlgebra A], SatisfiesEquation A eq) ↔
      (∀ (C : Type u) [ContinuousAlgebra C], IsContinuousChain C → SatisfiesEquation C eq) := by
  refine ⟨fun hall C _ _ ↦ hall C, fun hchains A _ ↦ ?_⟩
  rw [satisfiesEquation_iff_dist_eq_zero]
  let τ : ContinuousTerm V :=
    .add (.neg (.add (.neg eq.lhs) eq.rhs)) (.neg (.add (.neg eq.rhs) eq.lhs))
  have hchains_zero : ∀ (C : Type u) [ContinuousAlgebra C],
      IsContinuousChain C → SatisfiesEquation C ⟨τ, .zero⟩ :=
    fun C _ hC ↦ (satisfiesEquation_iff_dist_eq_zero C eq.lhs eq.rhs).mp (hchains C hC)
  exact satisfiesEquation_of_isSubdirectProduct (isSubdirectProduct_primeQuotients A) fun P ↦
    hchains_zero P.1.Quotient (isContinuousChain_quotient_of_isPrime P.2)

/-- String-level formulation of **Chain Completeness**: a pair of continuous term strings `τ, σ`
satisfies `A ⊨ τ = σ` in every continuous algebra `A : Type u` if and only if `C ⊨ τ = σ` in every
continuous chain `C : Type u`. -/
theorem forall_satisfiesStringEquation_iff_chains.{u} {V : Type*}
    (τ σ : List (ContinuousSym V))
    (hτ : IsContinuousTermString τ) (hσ : IsContinuousTermString σ) :
    (∀ (A : Type u) [ContinuousAlgebra A], SatisfiesStringEquation A τ σ hτ hσ) ↔
      (∀ (C : Type u) [ContinuousAlgebra C],
        IsContinuousChain C → SatisfiesStringEquation C τ σ hτ hσ) :=
  forall_satisfiesEquation_iff_chains
    ⟨(continuousTermEquivString V).symm ⟨τ, hτ⟩,
     (continuousTermEquivString V).symm ⟨σ, hσ⟩⟩

end ContinuousEquations

end Papers.arxiv_2501_13114

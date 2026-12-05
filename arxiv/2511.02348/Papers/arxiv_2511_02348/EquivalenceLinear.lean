module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusaku Nishimiya, Masaya Taniguchi,
   "Non-commutative linear logic fragments with sub-context-free complexity", arXiv:2511.02348
   (v1), https://arxiv.org/abs/2511.02348. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.ContextFree.LinearGrammar
public import Papers.arxiv_2511_02348.EquivalenceCFG

import Mathlib.Data.Finset.Union

/-!
# Equivalence of `L(/→, \→)`-Grammars over `Tp_1(/, \)` and Linear Context-Free Grammars

This module formalizes **Proposition 6** (`linear-prop`) of Nishimiya–Taniguchi
(`arXiv:2511.02348v1`): `L(/→, \→)`-grammars with types restricted to `Tp_1(/, \)` recognize
exactly the empty-word-free linear context-free languages.

- `strictLinearToLambek`: translates any strict linear grammar `g` with finitely many nonterminals
  into an equivalent `L(/→, \→)`-grammar over `Tp_1(/, \)`.
- `lambekToStrictLinear`: translates any `L(/→, \→)`-grammar over `Tp_1(/, \)` (on a finite
  alphabet `V`) into an equivalent strict linear grammar.
- `prop_strictLinear_equiv_lambek_tp1_slashBackslashLeft` and
  `prop_lcfg_equiv_lambek_tp1_slashBackslashLeft`: establish the exact language equivalence.
-/

public section

namespace Papers.arxiv_2511_02348

section LinearHelpers

private def optFinsetLin {α : Type*} : Option α → Finset α
  | some x => {x}
  | none => ∅

private lemma mem_optFinsetLin_iff {α : Type*} {o : Option α} {x : α} :
    x ∈ optFinsetLin o ↔ o = some x := by
  cases o with
  | none => simp [optFinsetLin]
  | some y => simp [optFinsetLin, eq_comm]

private lemma derives_of_rule_lin {V : Type*} {g : ContextFreeGrammar V}
    {r : ContextFreeRule V g.NT} (hr : r ∈ g.rules) :
    g.Derives [.nonterminal r.input] r.output :=
  ContextFreeGrammar.Produces.single ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩

private lemma mem_languageAt_of_rightLinear {V : Type*} {g : ContextFreeGrammar V}
    {A B : g.NT} {a : V} {w : List V}
    (hr : ⟨A, [.terminal a, .nonterminal B]⟩ ∈ g.rules) (hw : w ∈ g.languageAt B) :
    a :: w ∈ g.languageAt A := by
  rw [ContextFreeGrammar.mem_languageAt_iff] at hw ⊢
  simpa using (derives_of_rule_lin hr).trans (hw.append_left [.terminal a])

private lemma mem_languageAt_of_leftLinear {V : Type*} {g : ContextFreeGrammar V}
    {A B : g.NT} {a : V} {w : List V}
    (hr : ⟨A, [.nonterminal B, .terminal a]⟩ ∈ g.rules) (hw : w ∈ g.languageAt B) :
    w ++ [a] ∈ g.languageAt A := by
  rw [ContextFreeGrammar.mem_languageAt_iff] at hw ⊢
  simpa [List.map_append] using (derives_of_rule_lin hr).trans (hw.append_right [.terminal a])

private lemma mem_languageAt_strictLinear_iff {V : Type*} {g : ContextFreeGrammar V}
    (hg : g.IsStrictLinear) (A : g.NT) (w : List V) :
    w ∈ g.languageAt A ↔
      (∃ a : V, w = [a] ∧ ⟨A, [.terminal a]⟩ ∈ g.rules) ∨
      (∃ (a : V) (B : g.NT) (w' : List V),
        w = a :: w' ∧ ⟨A, [.terminal a, .nonterminal B]⟩ ∈ g.rules ∧ w' ∈ g.languageAt B) ∨
      (∃ (a : V) (B : g.NT) (w' : List V),
        w = w' ++ [a] ∧ ⟨A, [.nonterminal B, .terminal a]⟩ ∈ g.rules ∧ w' ∈ g.languageAt B) := by
  constructor
  · intro hw
    obtain ⟨t⟩ := ContextFreeGrammar.derives_singleton_iff_nonempty_parseTree.mp
      ((ContextFreeGrammar.mem_languageAt_iff g A w).mp hw)
    cases t with
    | node r hr f =>
      have hr_eq : ∀ {α : List (Symbol V g.NT)}, r.output = α → ⟨r.input, α⟩ ∈ g.rules := by
        intro α hout; cases r; simp only at hout; subst hout; exact hr
      have hstep := (ContextFreeGrammar.isStrictLinear_iff g).mp hg r hr
      simp only [ContextFreeRule.isRightLinear_iff, ContextFreeRule.isLeftLinear_iff] at hstep
      rcases hstep with (⟨a, hout⟩ | ⟨a, B, hout⟩) | (⟨a, hout⟩ | ⟨B, a, hout⟩)
      · have hr' := hr_eq hout
        rw [hout] at f
        cases f with
        | cons t₁ f₁ => cases t₁; cases f₁; exact Or.inl ⟨a, rfl, hr'⟩
      · have hr' := hr_eq hout
        rw [hout] at f
        cases f with
        | cons t₁ f₁ =>
          cases t₁
          cases f₁ with
          | @cons _ _ w' _ t₂ f₂ =>
            cases f₂
            refine Or.inr (Or.inl ⟨a, B, w', by simp, hr', ?_⟩)
            exact (ContextFreeGrammar.mem_languageAt_iff g B w').mpr t₂.derives
      · have hr' := hr_eq hout
        rw [hout] at f
        cases f with
        | cons t₁ f₁ => cases t₁; cases f₁; exact Or.inl ⟨a, rfl, hr'⟩
      · have hr' := hr_eq hout
        rw [hout] at f
        cases f with
        | @cons _ _ w' _ t₁ f₁ =>
          cases f₁ with
          | cons t₂ f₂ =>
            cases t₂
            cases f₂
            refine Or.inr (Or.inr ⟨a, B, w', by simp, hr', ?_⟩)
            exact (ContextFreeGrammar.mem_languageAt_iff g B w').mpr t₁.derives
  · rintro (⟨a, rfl, hr⟩ | ⟨a, B, w', rfl, hr, hw'⟩ | ⟨a, B, w', rfl, hr, hw'⟩)
    · exact ContextFreeGrammar.mem_languageAt_of_terminal_rule hr
    · exact mem_languageAt_of_rightLinear hr hw'
    · exact mem_languageAt_of_leftLinear hr hw'

/-- Characterization of singleton type assignments `G.assignWord w`. -/
theorem assignWord_singleton_iff {V : Type*} (G : LambekGrammar V) (w : List V)
    (α : LambekType G.Pr) :
    [α] ∈ G.assignWord w ↔ ∃ a : V, w = [a] ∧ α ∈ G.assign a := by
  simp only [LambekGrammar.mem_assignWord_iff, List.forall₂_cons_right_iff,
    List.forall₂_nil_right_iff]
  constructor
  · rintro ⟨a, w', hα, rfl, rfl⟩; exact ⟨a, rfl, hα⟩
  · rintro ⟨a, rfl, hα⟩; exact ⟨a, [], hα, rfl, rfl⟩

private lemma assignWord_snoc_iff {V : Type*} (G : LambekGrammar V) (w : List V)
    (Δ : List (LambekType G.Pr)) (α : LambekType G.Pr) :
    Δ ++ [α] ∈ G.assignWord w ↔
      ∃ (a : V) (w' : List V), w = w' ++ [a] ∧ Δ ∈ G.assignWord w' ∧ α ∈ G.assign a := by
  rw [G.append_mem_assignWord_iff]
  constructor
  · rintro ⟨w₁, w₂, rfl, h₁, h₂⟩
    obtain ⟨a, rfl, hα⟩ := (assignWord_singleton_iff G w₂ α).mp h₂
    exact ⟨a, w₁, rfl, h₁, hα⟩
  · rintro ⟨a, w', rfl, hΔ, hα⟩
    exact ⟨w', [a], rfl, hΔ, (assignWord_singleton_iff G [a] α).mpr ⟨a, rfl, hα⟩⟩

end LinearHelpers

/-! ### Proposition 6 (`linear-prop`): `L(/→, \→)` with `Tp_1(/, \)` ⇔ `LCFG` -/

section LinearEquivalence

/-- Shared bidirectional correspondence (Proposition 6 proof, lines 398–400): whenever a strict
linear grammar `g` and a `Tp_1(/, \)` Lambek grammar `G` share nonterminals/primitive types and
satisfy `A / B ∈ f(a) ↔ A → a B`, `B \ A ∈ f(a) ↔ A → B a`, and `A ∈ f(a) ↔ A → a`, they
recognize the same language at every nonterminal `S`. -/
private lemma strictLinear_lambek_languageAt_iff {V : Type*} (g : ContextFreeGrammar V)
    (hg : g.IsStrictLinear) (hfin : Finite g.NT) (init : g.NT)
    (assign : V → Finset (LambekType g.NT))
    (hG : (LambekGrammar.mk g.NT hfin init assign).UsesOnly LambekType.IsTp1SlashBackslash)
    (h_atom : ∀ (a : V) (A : g.NT),
      LambekType.atom A ∈ assign a ↔ ⟨A, [.terminal a]⟩ ∈ g.rules)
    (h_rslash : ∀ (a : V) (A B : g.NT),
      LambekType.rslash (.atom A) (.atom B) ∈ assign a ↔
        ⟨A, [.terminal a, .nonterminal B]⟩ ∈ g.rules)
    (h_lslash : ∀ (a : V) (A B : g.NT),
      LambekType.lslash (.atom B) (.atom A) ∈ assign a ↔
        ⟨A, [.nonterminal B, .terminal a]⟩ ∈ g.rules) :
    ∀ (n : ℕ) (w : List V) (S : g.NT), w.length ≤ n →
      (w ∈ g.languageAt S ↔
        ∃ Γ ∈ (LambekGrammar.mk g.NT hfin init assign).assignWord w,
          SequentDerives .slashBackslashLeft true Γ (.atom S)) := by
  let G : LambekGrammar V := ⟨g.NT, hfin, init, assign⟩
  intro n
  induction n with
  | zero =>
    intro w S hlen
    have hw : w = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
    subst hw
    constructor
    · intro h; exact (hg.nil_notMem_languageAt S h).elim
    · rintro ⟨Γ, hΓ, hd⟩
      have hnil : Γ = [] :=
        List.forall₂_nil_left_iff.mp ((LambekGrammar.mem_assignWord_iff ..).mp hΓ)
      exact (hd.nonempty_antecedent hnil).elim
  | succ n ih =>
    intro w S hlen
    rw [mem_languageAt_strictLinear_iff hg S w]
    constructor
    · rintro (⟨a, rfl, hr⟩ | ⟨a, B, w', rfl, hr, hw'⟩ | ⟨a, B, w', rfl, hr, hw'⟩)
      · refine ⟨[.atom S], ?_, .ax (.atom S)⟩
        exact (assignWord_singleton_iff G [a] (.atom S)).mpr ⟨a, rfl, (h_atom a S).mpr hr⟩
      · have hlen' : w'.length ≤ n := by simp only [List.length_cons] at hlen; omega
        obtain ⟨Δ, hΔ, hd⟩ := (ih w' B hlen').mp hw'
        have hcons : .rslash (.atom S) (.atom B) :: Δ ∈ G.assignWord (a :: w') :=
          (G.assignWord_cons_iff a w' _).mpr ⟨_, _, rfl, (h_rslash a S B).mpr hr, hΔ⟩
        exact ⟨_, hcons, (reducibility_slashBackslashLeft_tp1_iff
          (hG.forall_mem_assignWord hcons)).mpr (Or.inr (Or.inl ⟨B, Δ, rfl, hd⟩))⟩
      · have hlen' : w'.length ≤ n := by
          simp only [List.length_append, List.length_singleton] at hlen; omega
        obtain ⟨Δ, hΔ, hd⟩ := (ih w' B hlen').mp hw'
        have hsnoc : Δ ++ [.lslash (.atom B) (.atom S)] ∈ G.assignWord (w' ++ [a]) :=
          (assignWord_snoc_iff G (w' ++ [a]) Δ _).mpr ⟨a, w', rfl, hΔ, (h_lslash a S B).mpr hr⟩
        exact ⟨_, hsnoc, (reducibility_slashBackslashLeft_tp1_iff
          (hG.forall_mem_assignWord hsnoc)).mpr (Or.inr (Or.inr ⟨B, Δ, rfl, hd⟩))⟩
    · rintro ⟨Γ, hΓ, hd⟩
      have htp : ∀ γ ∈ Γ, γ.IsTp1SlashBackslash := hG.forall_mem_assignWord hΓ
      rcases (reducibility_slashBackslashLeft_tp1_iff htp).mp hd with
        rfl | ⟨B, Δ, rfl, hΔ⟩ | ⟨B, Δ, rfl, hΔ⟩
      · obtain ⟨a, rfl, hα⟩ := (assignWord_singleton_iff G w (.atom S)).mp hΓ
        exact Or.inl ⟨a, rfl, (h_atom a S).mp hα⟩
      · cases w with
        | nil =>
          have hnil := List.forall₂_nil_left_iff.mp ((LambekGrammar.mem_assignWord_iff ..).mp hΓ)
          exact (List.cons_ne_nil _ _ hnil).elim
        | cons a w' =>
          obtain ⟨_, _, heq, hhead, htail⟩ := (G.assignWord_cons_iff a w' _).mp hΓ
          simp only [List.cons.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          have hlen' : w'.length ≤ n := by simp only [List.length_cons] at hlen; omega
          exact Or.inr (Or.inl ⟨a, B, w', rfl, (h_rslash a S B).mp hhead,
            (ih w' B hlen').mpr ⟨Δ, htail, hΔ⟩⟩)
      · obtain ⟨a, w', rfl, hΔ', hlast⟩ := (assignWord_snoc_iff G w Δ _).mp hΓ
        have hlen' : w'.length ≤ n := by
          simp only [List.length_append, List.length_singleton] at hlen; omega
        exact Or.inr (Or.inr ⟨a, B, w', rfl, (h_lslash a S B).mp hlast,
          (ih w' B hlen').mpr ⟨Δ, hΔ', hΔ⟩⟩)

private def strictLinearRuleToLambek {V N : Type*} [DecidableEq V] (a : V)
    (r : ContextFreeRule V N) : Option (LambekType N) :=
  match r.output with
  | [.terminal b] => if b = a then some (.atom r.input) else none
  | [.terminal b, .nonterminal B] =>
    if b = a then some (.rslash (.atom r.input) (.atom B)) else none
  | [.nonterminal B, .terminal b] =>
    if b = a then some (.lslash (.atom B) (.atom r.input)) else none
  | _ => none

private lemma strictLinearRuleToLambek_eq_some_iff {V N : Type*} [DecidableEq V]
    {a : V} {r : ContextFreeRule V N} {α : LambekType N} :
    strictLinearRuleToLambek a r = some α ↔
      (r.output = [.terminal a] ∧ α = .atom r.input) ∨
      (∃ B : N, r.output = [.terminal a, .nonterminal B] ∧
        α = .rslash (.atom r.input) (.atom B)) ∨
      (∃ B : N, r.output = [.nonterminal B, .terminal a] ∧
        α = .lslash (.atom B) (.atom r.input)) := by
  unfold strictLinearRuleToLambek
  cases hout : r.output with
  | nil => simp
  | cons x xs =>
    cases x with
    | terminal b =>
      cases xs with
      | nil =>
        by_cases hba : b = a
        · subst hba; simp [eq_comm]
        · simp [hba]
      | cons y ys =>
        cases y with
        | terminal _ => simp
        | nonterminal B =>
          cases ys with
          | nil =>
            by_cases hba : b = a
            · subst hba; simp [eq_comm]
            · simp [hba]
          | cons _ _ => simp
    | nonterminal B =>
      cases xs with
      | nil => simp
      | cons y ys =>
        cases y with
        | nonterminal _ => simp
        | terminal b =>
          cases ys with
          | nil =>
            by_cases hba : b = a
            · subst hba; simp [eq_comm]
            · simp [hba]
          | cons _ _ => simp

/-- Type assignment function for `strictLinearToLambek`. -/
noncomputable def strictLinearToLambekAssign {V : Type*} (g : ContextFreeGrammar V) (a : V) :
    Finset (LambekType g.NT) := by
  classical
  exact g.rules.biUnion fun r => optFinsetLin (strictLinearRuleToLambek a r)

@[simp]
theorem mem_strictLinearToLambekAssign_iff {V : Type*} (g : ContextFreeGrammar V)
    (a : V) (α : LambekType g.NT) :
    α ∈ strictLinearToLambekAssign g a ↔
      (∃ A : g.NT, ⟨A, [.terminal a]⟩ ∈ g.rules ∧ α = .atom A) ∨
      (∃ A B : g.NT, ⟨A, [.terminal a, .nonterminal B]⟩ ∈ g.rules ∧
        α = .rslash (.atom A) (.atom B)) ∨
      (∃ A B : g.NT, ⟨A, [.nonterminal B, .terminal a]⟩ ∈ g.rules ∧
        α = .lslash (.atom B) (.atom A)) := by
  classical
  change α ∈ g.rules.biUnion (fun r => optFinsetLin (strictLinearRuleToLambek a r)) ↔ _
  simp only [Finset.mem_biUnion, mem_optFinsetLin_iff, strictLinearRuleToLambek_eq_some_iff]
  constructor
  · rintro ⟨r, hr, (⟨hout, rfl⟩ | ⟨B, hout, rfl⟩ | ⟨B, hout, rfl⟩)⟩
    · refine Or.inl ⟨r.input, ?_, rfl⟩
      cases r; simp only at hout; subst hout; exact hr
    · refine Or.inr (Or.inl ⟨r.input, B, ?_, rfl⟩)
      cases r; simp only at hout; subst hout; exact hr
    · refine Or.inr (Or.inr ⟨r.input, B, ?_, rfl⟩)
      cases r; simp only at hout; subst hout; exact hr
  · rintro (⟨A, hr, rfl⟩ | ⟨A, B, hr, rfl⟩ | ⟨A, B, hr, rfl⟩)
    · exact ⟨⟨A, [.terminal a]⟩, hr, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨⟨A, [.terminal a, .nonterminal B]⟩, hr, Or.inr (Or.inl ⟨B, rfl, rfl⟩)⟩
    · exact ⟨⟨A, [.nonterminal B, .terminal a]⟩, hr, Or.inr (Or.inr ⟨B, rfl, rfl⟩)⟩

/-- Construction of an `L(/→, \→)`-grammar over `Tp_1(/, \)` from a strict linear grammar `g`
with finitely many nonterminals (Proposition 6, `LCFG ⇒ L(/→, \→)`):
`A / B ∈ f(a)` iff `A → a B ∈ P`, `B \ A ∈ f(a)` iff `A → B a ∈ P`, `A ∈ f(a)` iff `A → a ∈ P`. -/
@[expose, reducible] noncomputable def strictLinearToLambek {V : Type*} (g : ContextFreeGrammar V)
    [Finite g.NT] : LambekGrammar V where
  Pr := g.NT
  finitePr := ‹Finite g.NT›
  initial := g.initial
  assign := strictLinearToLambekAssign g

/-- Every type assigned by `strictLinearToLambek g` belongs to `Tp_1(/, \)`. -/
theorem strictLinearToLambek_usesOnly_tp1 {V : Type*} (g : ContextFreeGrammar V) [Finite g.NT] :
    (strictLinearToLambek g).UsesOnly LambekType.IsTp1SlashBackslash := by
  rw [LambekGrammar.usesOnly_iff]
  intro a α hα
  rcases (mem_strictLinearToLambekAssign_iff g a α).mp hα with
    ⟨A, _, rfl⟩ | ⟨A, B, _, rfl⟩ | ⟨A, B, _, rfl⟩ <;> simp

/-- Exact language equality for `strictLinearToLambek` on any strict linear grammar
(Proposition 6, `LCFG ⇒ L(/→, \→)`). -/
theorem strictLinearToLambek_language {V : Type*} (g : ContextFreeGrammar V) [Finite g.NT]
    (hg : g.IsStrictLinear) :
    (strictLinearToLambek g).language .slashBackslashLeft = g.language := by
  ext w
  rw [LambekGrammar.mem_language_iff, ContextFreeGrammar.language_eq_languageAt_initial]
  exact (strictLinear_lambek_languageAt_iff g hg ‹Finite g.NT› g.initial
    (strictLinearToLambekAssign g) (strictLinearToLambek_usesOnly_tp1 g)
    (fun a A => by simp)
    (fun a A B => by simp)
    (fun a A B => by simp)
    w.length w g.initial le_rfl).symm

private def tp1TypeToStrictLinearRule {V Pr : Type*} (a : V) :
    LambekType Pr → Option (ContextFreeRule V Pr)
  | .atom A => some ⟨A, [.terminal a]⟩
  | .rslash (.atom A) (.atom B) => some ⟨A, [.terminal a, .nonterminal B]⟩
  | .lslash (.atom B) (.atom A) => some ⟨A, [.nonterminal B, .terminal a]⟩
  | _ => none

private lemma tp1TypeToStrictLinearRule_eq_some_iff {V Pr : Type*} {a : V}
    {α : LambekType Pr} {r : ContextFreeRule V Pr} :
    tp1TypeToStrictLinearRule a α = some r ↔
      (∃ A : Pr, α = .atom A ∧ r = ⟨A, [.terminal a]⟩) ∨
      (∃ A B : Pr, α = .rslash (.atom A) (.atom B) ∧
        r = ⟨A, [.terminal a, .nonterminal B]⟩) ∨
      (∃ A B : Pr, α = .lslash (.atom B) (.atom A) ∧
        r = ⟨A, [.nonterminal B, .terminal a]⟩) := by
  cases α with
  | atom A => simp [tp1TypeToStrictLinearRule, eq_comm]
  | rslash α₁ α₂ =>
    cases α₁ with
    | atom A =>
      cases α₂ with
      | atom B => simp [tp1TypeToStrictLinearRule, eq_comm]
      | _ => simp [tp1TypeToStrictLinearRule]
    | _ => simp [tp1TypeToStrictLinearRule]
  | lslash α₁ α₂ =>
    cases α₁ with
    | atom B =>
      cases α₂ with
      | atom A => simp [tp1TypeToStrictLinearRule, eq_comm]
      | _ => simp [tp1TypeToStrictLinearRule]
    | _ => simp [tp1TypeToStrictLinearRule]
  | prod _ _ => simp [tp1TypeToStrictLinearRule]

/-- Production rules for `lambekToStrictLinear`. -/
noncomputable def lambekToStrictLinearRules {V : Type*} [Finite V] (G : LambekGrammar V) :
    Finset (ContextFreeRule V G.Pr) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  exact Finset.univ.biUnion fun a : V =>
    (G.assign a).biUnion fun α => optFinsetLin (tp1TypeToStrictLinearRule a α)

@[simp]
theorem mem_lambekToStrictLinearRules_iff {V : Type*} [Finite V] (G : LambekGrammar V)
    (r : ContextFreeRule V G.Pr) :
    r ∈ lambekToStrictLinearRules G ↔
      (∃ (a : V) (A : G.Pr), .atom A ∈ G.assign a ∧ r = ⟨A, [.terminal a]⟩) ∨
      (∃ (a : V) (A B : G.Pr), .rslash (.atom A) (.atom B) ∈ G.assign a ∧
        r = ⟨A, [.terminal a, .nonterminal B]⟩) ∨
      (∃ (a : V) (A B : G.Pr), .lslash (.atom B) (.atom A) ∈ G.assign a ∧
        r = ⟨A, [.nonterminal B, .terminal a]⟩) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  unfold lambekToStrictLinearRules
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_optFinsetLin_iff,
    tp1TypeToStrictLinearRule_eq_some_iff]
  constructor
  · rintro ⟨a, α, hα, (⟨A, rfl, rfl⟩ | ⟨A, B, rfl, rfl⟩ | ⟨A, B, rfl, rfl⟩)⟩
    · exact Or.inl ⟨a, A, hα, rfl⟩
    · exact Or.inr (Or.inl ⟨a, A, B, hα, rfl⟩)
    · exact Or.inr (Or.inr ⟨a, A, B, hα, rfl⟩)
  · rintro (⟨a, A, hα, rfl⟩ | ⟨a, A, B, hα, rfl⟩ | ⟨a, A, B, hα, rfl⟩)
    · exact ⟨a, .atom A, hα, Or.inl ⟨A, rfl, rfl⟩⟩
    · exact ⟨a, .rslash (.atom A) (.atom B), hα, Or.inr (Or.inl ⟨A, B, rfl, rfl⟩)⟩
    · exact ⟨a, .lslash (.atom B) (.atom A), hα, Or.inr (Or.inr ⟨A, B, rfl, rfl⟩)⟩

/-- Construction of a strict linear grammar from an `L(/→, \→)`-grammar `G` over `Tp_1(/, \)`
with finite alphabet `V` (Proposition 6, `L(/→, \→) ⇒ LCFG`). -/
@[expose, reducible] noncomputable def lambekToStrictLinear {V : Type*} [Finite V]
    (G : LambekGrammar V) : ContextFreeGrammar V where
  NT := G.Pr
  initial := G.initial
  rules := lambekToStrictLinearRules G

/-- `lambekToStrictLinear G` is a strict linear grammar. -/
theorem lambekToStrictLinear_isStrictLinear {V : Type*} [Finite V] (G : LambekGrammar V) :
    (lambekToStrictLinear G).IsStrictLinear := by
  rw [ContextFreeGrammar.isStrictLinear_iff]
  intro r hr
  rcases (mem_lambekToStrictLinearRules_iff G r).mp hr with
    ⟨a, A, _, rfl⟩ | ⟨a, A, B, _, rfl⟩ | ⟨a, A, B, _, rfl⟩
  · exact Or.inl ((ContextFreeRule.isRightLinear_iff _).mpr (Or.inl ⟨a, rfl⟩))
  · exact Or.inl ((ContextFreeRule.isRightLinear_iff _).mpr (Or.inr ⟨a, B, rfl⟩))
  · exact Or.inr ((ContextFreeRule.isLeftLinear_iff _).mpr (Or.inr ⟨B, a, rfl⟩))

/-- Exact language equality for `lambekToStrictLinear` on any `Tp_1(/, \)` Lambek grammar
(Proposition 6, `L(/→, \→) ⇒ LCFG`). -/
theorem lambekToStrictLinear_language {V : Type*} [Finite V] {G : LambekGrammar V}
    (hG : G.UsesOnly LambekType.IsTp1SlashBackslash) :
    (lambekToStrictLinear G).language = G.language .slashBackslashLeft := by
  ext w
  rw [ContextFreeGrammar.language_eq_languageAt_initial, LambekGrammar.mem_language_iff]
  exact strictLinear_lambek_languageAt_iff (lambekToStrictLinear G)
    (lambekToStrictLinear_isStrictLinear G) G.finitePr G.initial G.assign hG
    (fun a A => by simp)
    (fun a A B => by simp)
    (fun a A B => by simp)
    w.length w G.initial le_rfl

/-- Direct grammar-level equivalence for Proposition 6 (`linear-prop`): over a finite alphabet `V`,
a language is recognized by an `L(/→, \→)`-grammar over `Tp_1(/, \)` iff it is generated by a
strict linear grammar with finitely many nonterminals. -/
theorem prop_strictLinear_equiv_lambek_tp1_slashBackslashLeft {V : Type*} [Finite V]
    (L : Language V) :
    (∃ G : LambekGrammar V,
      G.UsesOnly LambekType.IsTp1SlashBackslash ∧ G.language .slashBackslashLeft = L) ↔
      (∃ g : ContextFreeGrammar V,
        Nonempty (Fintype g.NT) ∧ g.IsStrictLinear ∧ g.language = L) := by
  constructor
  · rintro ⟨G, hG, rfl⟩
    let _ : Finite G.Pr := G.finitePr
    exact ⟨lambekToStrictLinear G, ⟨Fintype.ofFinite G.Pr⟩,
      lambekToStrictLinear_isStrictLinear G, lambekToStrictLinear_language hG⟩
  · rintro ⟨g, ⟨hfin⟩, hg, rfl⟩
    exact ⟨strictLinearToLambek g, strictLinearToLambek_usesOnly_tp1 g,
      strictLinearToLambek_language g hg⟩

/-- **Proposition 6 (`linear-prop`)**: Over any finite alphabet `V`, `L(/→, \→)`-grammars with
types restricted to `Tp_1(/, \)` recognize exactly the empty-word-free linear context-free
languages. -/
theorem prop_lcfg_equiv_lambek_tp1_slashBackslashLeft {V : Type*} [Finite V] (L : Language V) :
    (∃ G : LambekGrammar V,
      G.UsesOnly LambekType.IsTp1SlashBackslash ∧ G.language .slashBackslashLeft = L) ↔
      (L.IsLinear ∧ [] ∉ L) :=
  (prop_strictLinear_equiv_lambek_tp1_slashBackslashLeft L).trans
    Language.isLinear_and_nil_notMem_iff_exists_isStrictLinear.symm

end LinearEquivalence

end Papers.arxiv_2511_02348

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

public import Papers.arxiv_2511_02348.EquivalenceLinear

import Mathlib.Data.Finset.Union

/-!
# Equivalence for Regular Grammars, Main Theorem, and Non-Vacuity Witnesses

This module formalizes **Corollary 7** and **Theorem 2** (the main theorem) of
Nishimiya–Taniguchi (`arXiv:2511.02348v1`), together with concrete non-vacuity witnesses:

- `rightRegularToLambek` and `lambekToRightRegular`: bidirectional translations between
  right-regular grammars and `L(/→)`-grammars over `Tp_1(/)` (Corollary 7).
- `cor_reg_equiv_lambek_tp1_slashLeft`: `L(/→)`-grammars over `Tp_1(/)` recognize exactly the
  empty-word-free regular languages.
- `main_theorem` (**Theorem 2**): combines Proposition 4 (`CFG`), Proposition 6 (`LCFG`), and
  Corollary 7 (`REG`).
- Concrete non-vacuity witnesses over `Bool` inhabiting all three fragments.
-/

public section

namespace Papers.arxiv_2511_02348

section RegularHelpers

private def optFinsetReg {α : Type*} : Option α → Finset α
  | some x => {x}
  | none => ∅

private lemma mem_optFinsetReg_iff {α : Type*} {o : Option α} {x : α} :
    x ∈ optFinsetReg o ↔ o = some x := by
  cases o with
  | none => simp [optFinsetReg]
  | some y => simp [optFinsetReg, eq_comm]

private lemma derives_of_rule_reg {V : Type*} {g : ContextFreeGrammar V}
    {r : ContextFreeRule V g.NT} (hr : r ∈ g.rules) :
    g.Derives [.nonterminal r.input] r.output :=
  ContextFreeGrammar.Produces.single ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩

private lemma mem_languageAt_of_rightLinear_reg {V : Type*} {g : ContextFreeGrammar V}
    {A B : g.NT} {a : V} {w : List V}
    (hr : ⟨A, [.terminal a, .nonterminal B]⟩ ∈ g.rules) (hw : w ∈ g.languageAt B) :
    a :: w ∈ g.languageAt A := by
  rw [ContextFreeGrammar.mem_languageAt_iff] at hw ⊢
  simpa using (derives_of_rule_reg hr).trans (hw.append_left [.terminal a])

private lemma mem_languageAt_rightRegular_iff {V : Type*} {g : ContextFreeGrammar V}
    (hg : g.IsRightRegular) (A : g.NT) (w : List V) :
    w ∈ g.languageAt A ↔
      (∃ a : V, w = [a] ∧ ⟨A, [.terminal a]⟩ ∈ g.rules) ∨
      (∃ (a : V) (B : g.NT) (w' : List V),
        w = a :: w' ∧ ⟨A, [.terminal a, .nonterminal B]⟩ ∈ g.rules ∧ w' ∈ g.languageAt B) := by
  constructor
  · intro hw
    obtain ⟨t⟩ := ContextFreeGrammar.derives_singleton_iff_nonempty_parseTree.mp
      ((ContextFreeGrammar.mem_languageAt_iff g A w).mp hw)
    cases t with
    | node r hr f =>
      have hr_eq : ∀ {α : List (Symbol V g.NT)}, r.output = α → ⟨r.input, α⟩ ∈ g.rules := by
        intro α hout; cases r; simp only at hout; subst hout; exact hr
      have hstep := (ContextFreeGrammar.isRightRegular_iff g).mp hg r hr
      simp only [ContextFreeRule.isRightLinear_iff] at hstep
      rcases hstep with ⟨a, hout⟩ | ⟨a, B, hout⟩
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
            refine Or.inr ⟨a, B, w', by simp, hr', ?_⟩
            exact (ContextFreeGrammar.mem_languageAt_iff g B w').mpr t₂.derives
  · rintro (⟨a, rfl, hr⟩ | ⟨a, B, w', rfl, hr, hw'⟩)
    · exact ContextFreeGrammar.mem_languageAt_of_terminal_rule hr
    · exact mem_languageAt_of_rightLinear_reg hr hw'

end RegularHelpers

/-! ### Corollary 7: `L(/→)` with `Tp_1(/)` ⇔ `REG` -/

section RegularEquivalence

private lemma rightRegular_lambek_languageAt_iff {V : Type*} (g : ContextFreeGrammar V)
    (hg : g.IsRightRegular) (hfin : Finite g.NT) (init : g.NT)
    (assign : V → Finset (LambekType g.NT))
    (hG : (LambekGrammar.mk g.NT hfin init assign).UsesOnly LambekType.IsTp1Slash)
    (h_atom : ∀ (a : V) (A : g.NT),
      LambekType.atom A ∈ assign a ↔ ⟨A, [.terminal a]⟩ ∈ g.rules)
    (h_rslash : ∀ (a : V) (A B : g.NT),
      LambekType.rslash (.atom A) (.atom B) ∈ assign a ↔
        ⟨A, [.terminal a, .nonterminal B]⟩ ∈ g.rules) :
    ∀ (n : ℕ) (w : List V) (S : g.NT), w.length ≤ n →
      (w ∈ g.languageAt S ↔
        ∃ Γ ∈ (LambekGrammar.mk g.NT hfin init assign).assignWord w,
          SequentDerives .slashLeft true Γ (.atom S)) := by
  let G : LambekGrammar V := ⟨g.NT, hfin, init, assign⟩
  intro n
  induction n with
  | zero =>
    intro w S hlen
    have hw : w = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
    subst hw
    constructor
    · intro h; exact (hg.isStrictLinear.nil_notMem_languageAt S h).elim
    · rintro ⟨Γ, hΓ, hd⟩
      have hnil : Γ = [] :=
        List.forall₂_nil_left_iff.mp ((LambekGrammar.mem_assignWord_iff ..).mp hΓ)
      exact (hd.nonempty_antecedent hnil).elim
  | succ n ih =>
    intro w S hlen
    rw [mem_languageAt_rightRegular_iff hg S w]
    constructor
    · rintro (⟨a, rfl, hr⟩ | ⟨a, B, w', rfl, hr, hw'⟩)
      · refine ⟨[.atom S], ?_, .ax (.atom S)⟩
        exact (assignWord_singleton_iff G [a] (.atom S)).mpr ⟨a, rfl, (h_atom a S).mpr hr⟩
      · have hlen' : w'.length ≤ n := by simp only [List.length_cons] at hlen; omega
        obtain ⟨Δ, hΔ, hd⟩ := (ih w' B hlen').mp hw'
        have hcons : .rslash (.atom S) (.atom B) :: Δ ∈ G.assignWord (a :: w') :=
          (G.assignWord_cons_iff a w' _).mpr ⟨_, _, rfl, (h_rslash a S B).mpr hr, hΔ⟩
        exact ⟨_, hcons, (reducibility_slashLeft_tp1_iff
          (hG.forall_mem_assignWord hcons)).mpr (Or.inr ⟨B, Δ, rfl, hd⟩)⟩
    · rintro ⟨Γ, hΓ, hd⟩
      have htp : ∀ γ ∈ Γ, γ.IsTp1Slash := hG.forall_mem_assignWord hΓ
      rcases (reducibility_slashLeft_tp1_iff htp).mp hd with rfl | ⟨B, Δ, rfl, hΔ⟩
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
          exact Or.inr ⟨a, B, w', rfl, (h_rslash a S B).mp hhead,
            (ih w' B hlen').mpr ⟨Δ, htail, hΔ⟩⟩

private def rightLinearRuleToLambek {V N : Type*} [DecidableEq V] (a : V)
    (r : ContextFreeRule V N) : Option (LambekType N) :=
  match r.output with
  | [.terminal b] => if b = a then some (.atom r.input) else none
  | [.terminal b, .nonterminal B] =>
    if b = a then some (.rslash (.atom r.input) (.atom B)) else none
  | _ => none

private lemma rightLinearRuleToLambek_eq_some_iff {V N : Type*} [DecidableEq V]
    {a : V} {r : ContextFreeRule V N} {α : LambekType N} :
    rightLinearRuleToLambek a r = some α ↔
      (r.output = [.terminal a] ∧ α = .atom r.input) ∨
      (∃ B : N, r.output = [.terminal a, .nonterminal B] ∧
        α = .rslash (.atom r.input) (.atom B)) := by
  unfold rightLinearRuleToLambek
  cases hout : r.output with
  | nil => simp
  | cons x xs =>
    cases x with
    | nonterminal _ => simp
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

/-- Type assignment function for `rightRegularToLambek`. -/
noncomputable def rightRegularToLambekAssign {V : Type*} (g : ContextFreeGrammar V) (a : V) :
    Finset (LambekType g.NT) := by
  classical
  exact g.rules.biUnion fun r => optFinsetReg (rightLinearRuleToLambek a r)

@[simp]
theorem mem_rightRegularToLambekAssign_iff {V : Type*} (g : ContextFreeGrammar V)
    (a : V) (α : LambekType g.NT) :
    α ∈ rightRegularToLambekAssign g a ↔
      (∃ A : g.NT, ⟨A, [.terminal a]⟩ ∈ g.rules ∧ α = .atom A) ∨
      (∃ A B : g.NT, ⟨A, [.terminal a, .nonterminal B]⟩ ∈ g.rules ∧
        α = .rslash (.atom A) (.atom B)) := by
  classical
  change α ∈ g.rules.biUnion (fun r => optFinsetReg (rightLinearRuleToLambek a r)) ↔ _
  simp only [Finset.mem_biUnion, mem_optFinsetReg_iff, rightLinearRuleToLambek_eq_some_iff]
  constructor
  · rintro ⟨r, hr, (⟨hout, rfl⟩ | ⟨B, hout, rfl⟩)⟩
    · refine Or.inl ⟨r.input, ?_, rfl⟩
      cases r; simp only at hout; subst hout; exact hr
    · refine Or.inr ⟨r.input, B, ?_, rfl⟩
      cases r; simp only at hout; subst hout; exact hr
  · rintro (⟨A, hr, rfl⟩ | ⟨A, B, hr, rfl⟩)
    · exact ⟨⟨A, [.terminal a]⟩, hr, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨⟨A, [.terminal a, .nonterminal B]⟩, hr, Or.inr ⟨B, rfl, rfl⟩⟩

/-- Construction of an `L(/→)`-grammar over `Tp_1(/)` from a right-regular grammar `g` with
finitely many nonterminals (Corollary 7, `REG ⇒ L(/→)`). -/
@[expose, reducible] noncomputable def rightRegularToLambek {V : Type*} (g : ContextFreeGrammar V)
    [Finite g.NT] : LambekGrammar V where
  Pr := g.NT
  finitePr := ‹Finite g.NT›
  initial := g.initial
  assign := rightRegularToLambekAssign g

/-- Every type assigned by `rightRegularToLambek g` belongs to `Tp_1(/)`. -/
theorem rightRegularToLambek_usesOnly_tp1 {V : Type*} (g : ContextFreeGrammar V) [Finite g.NT] :
    (rightRegularToLambek g).UsesOnly LambekType.IsTp1Slash := by
  rw [LambekGrammar.usesOnly_iff]
  intro a α hα
  rcases (mem_rightRegularToLambekAssign_iff g a α).mp hα with
    ⟨A, _, rfl⟩ | ⟨A, B, _, rfl⟩ <;> simp

/-- Exact language equality for `rightRegularToLambek` on any right-regular grammar
(Corollary 7, `REG ⇒ L(/→)`). -/
theorem rightRegularToLambek_language {V : Type*} (g : ContextFreeGrammar V) [Finite g.NT]
    (hg : g.IsRightRegular) :
    (rightRegularToLambek g).language .slashLeft = g.language := by
  ext w
  rw [LambekGrammar.mem_language_iff, ContextFreeGrammar.language_eq_languageAt_initial]
  exact (rightRegular_lambek_languageAt_iff g hg ‹Finite g.NT› g.initial
    (rightRegularToLambekAssign g) (rightRegularToLambek_usesOnly_tp1 g)
    (fun a A => by simp)
    (fun a A B => by simp)
    w.length w g.initial le_rfl).symm

private def tp1SlashTypeToRightLinearRule {V Pr : Type*} (a : V) :
    LambekType Pr → Option (ContextFreeRule V Pr)
  | .atom A => some ⟨A, [.terminal a]⟩
  | .rslash (.atom A) (.atom B) => some ⟨A, [.terminal a, .nonterminal B]⟩
  | _ => none

private lemma tp1SlashTypeToRightLinearRule_eq_some_iff {V Pr : Type*} {a : V}
    {α : LambekType Pr} {r : ContextFreeRule V Pr} :
    tp1SlashTypeToRightLinearRule a α = some r ↔
      (∃ A : Pr, α = .atom A ∧ r = ⟨A, [.terminal a]⟩) ∨
      (∃ A B : Pr, α = .rslash (.atom A) (.atom B) ∧
        r = ⟨A, [.terminal a, .nonterminal B]⟩) := by
  cases α with
  | atom A => simp [tp1SlashTypeToRightLinearRule, eq_comm]
  | rslash α₁ α₂ =>
    cases α₁ with
    | atom A =>
      cases α₂ with
      | atom B => simp [tp1SlashTypeToRightLinearRule, eq_comm]
      | _ => simp [tp1SlashTypeToRightLinearRule]
    | _ => simp [tp1SlashTypeToRightLinearRule]
  | lslash _ _ => simp [tp1SlashTypeToRightLinearRule]
  | prod _ _ => simp [tp1SlashTypeToRightLinearRule]

/-- Production rules for `lambekToRightRegular`. -/
noncomputable def lambekToRightRegularRules {V : Type*} [Finite V] (G : LambekGrammar V) :
    Finset (ContextFreeRule V G.Pr) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  exact Finset.univ.biUnion fun a : V =>
    (G.assign a).biUnion fun α => optFinsetReg (tp1SlashTypeToRightLinearRule a α)

@[simp]
theorem mem_lambekToRightRegularRules_iff {V : Type*} [Finite V] (G : LambekGrammar V)
    (r : ContextFreeRule V G.Pr) :
    r ∈ lambekToRightRegularRules G ↔
      (∃ (a : V) (A : G.Pr), .atom A ∈ G.assign a ∧ r = ⟨A, [.terminal a]⟩) ∨
      (∃ (a : V) (A B : G.Pr), .rslash (.atom A) (.atom B) ∈ G.assign a ∧
        r = ⟨A, [.terminal a, .nonterminal B]⟩) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  unfold lambekToRightRegularRules
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_optFinsetReg_iff,
    tp1SlashTypeToRightLinearRule_eq_some_iff]
  constructor
  · rintro ⟨a, α, hα, (⟨A, rfl, rfl⟩ | ⟨A, B, rfl, rfl⟩)⟩
    · exact Or.inl ⟨a, A, hα, rfl⟩
    · exact Or.inr ⟨a, A, B, hα, rfl⟩
  · rintro (⟨a, A, hα, rfl⟩ | ⟨a, A, B, hα, rfl⟩)
    · exact ⟨a, .atom A, hα, Or.inl ⟨A, rfl, rfl⟩⟩
    · exact ⟨a, .rslash (.atom A) (.atom B), hα, Or.inr ⟨A, B, rfl, rfl⟩⟩

/-- Construction of a right-regular grammar from an `L(/→)`-grammar `G` over `Tp_1(/)` with
finite alphabet `V` (Corollary 7, `L(/→) ⇒ REG`). -/
@[expose, reducible] noncomputable def lambekToRightRegular {V : Type*} [Finite V]
    (G : LambekGrammar V) : ContextFreeGrammar V where
  NT := G.Pr
  initial := G.initial
  rules := lambekToRightRegularRules G

/-- `lambekToRightRegular G` is a right-regular grammar. -/
theorem lambekToRightRegular_isRightRegular {V : Type*} [Finite V] (G : LambekGrammar V) :
    (lambekToRightRegular G).IsRightRegular := by
  rw [ContextFreeGrammar.isRightRegular_iff]
  intro r hr
  rcases (mem_lambekToRightRegularRules_iff G r).mp hr with
    ⟨a, A, _, rfl⟩ | ⟨a, A, B, _, rfl⟩
  · exact (ContextFreeRule.isRightLinear_iff _).mpr (Or.inl ⟨a, rfl⟩)
  · exact (ContextFreeRule.isRightLinear_iff _).mpr (Or.inr ⟨a, B, rfl⟩)

/-- Exact language equality for `lambekToRightRegular` on any `Tp_1(/)` Lambek grammar
(Corollary 7, `L(/→) ⇒ REG`). -/
theorem lambekToRightRegular_language {V : Type*} [Finite V] {G : LambekGrammar V}
    (hG : G.UsesOnly LambekType.IsTp1Slash) :
    (lambekToRightRegular G).language = G.language .slashLeft := by
  ext w
  rw [ContextFreeGrammar.language_eq_languageAt_initial, LambekGrammar.mem_language_iff]
  exact rightRegular_lambek_languageAt_iff (lambekToRightRegular G)
    (lambekToRightRegular_isRightRegular G) G.finitePr G.initial G.assign hG
    (fun a A => by simp)
    (fun a A B => by simp)
    w.length w G.initial le_rfl

/-- Direct grammar-level equivalence for Corollary 7: over a finite alphabet `V`, a language is
recognized by an `L(/→)`-grammar over `Tp_1(/)` iff it is generated by a right-regular grammar
with finitely many nonterminals. -/
theorem cor_rightRegular_equiv_lambek_tp1_slashLeft {V : Type*} [Finite V] (L : Language V) :
    (∃ G : LambekGrammar V, G.UsesOnly LambekType.IsTp1Slash ∧ G.language .slashLeft = L) ↔
      (∃ g : ContextFreeGrammar V,
        Nonempty (Fintype g.NT) ∧ g.IsRightRegular ∧ g.language = L) := by
  constructor
  · rintro ⟨G, hG, rfl⟩
    let _ : Finite G.Pr := G.finitePr
    exact ⟨lambekToRightRegular G, ⟨Fintype.ofFinite G.Pr⟩,
      lambekToRightRegular_isRightRegular G, lambekToRightRegular_language hG⟩
  · rintro ⟨g, ⟨hfin⟩, hg, rfl⟩
    exact ⟨rightRegularToLambek g, rightRegularToLambek_usesOnly_tp1 g,
      rightRegularToLambek_language g hg⟩

/-- **Corollary 7**: Over any finite alphabet `V`, `L(/→)`-grammars with types restricted to
`Tp_1(/)` recognize exactly the empty-word-free regular languages. -/
theorem cor_reg_equiv_lambek_tp1_slashLeft {V : Type*} [Finite V] (L : Language V) :
    (∃ G : LambekGrammar V, G.UsesOnly LambekType.IsTp1Slash ∧ G.language .slashLeft = L) ↔
      (L.IsRegular ∧ [] ∉ L) :=
  (cor_rightRegular_equiv_lambek_tp1_slashLeft L).trans
    Language.isRegular_and_nil_notMem_iff_exists_isRightRegular.symm

end RegularEquivalence

/-! ### Theorem 2 (Main Theorem) -/

/-- **Theorem 2 (Main Theorem)**: Over any finite alphabet `V`, the three Lambek-fragment grammar
classes coincide in expressive power with empty-word-free context-free, linear context-free, and
regular grammars respectively:
1. `L(/→)`-grammars with `Tp(/)` ⇔ `CFG` (without `ε`);
2. `L(/→, \→)`-grammars with `Tp_1(/, \)` ⇔ `LCFG` (without `ε`);
3. `L(/→)`-grammars with `Tp_1(/)` ⇔ `REG` (without `ε`). -/
theorem main_theorem {V : Type*} [Finite V] (L : Language V) :
    ((∃ G : LambekGrammar V, G.UsesOnly LambekType.IsSlashOnly ∧ G.language .slashLeft = L) ↔
      (L.IsContextFree ∧ [] ∉ L)) ∧
    ((∃ G : LambekGrammar V,
        G.UsesOnly LambekType.IsTp1SlashBackslash ∧ G.language .slashBackslashLeft = L) ↔
      (L.IsLinear ∧ [] ∉ L)) ∧
    ((∃ G : LambekGrammar V, G.UsesOnly LambekType.IsTp1Slash ∧ G.language .slashLeft = L) ↔
      (L.IsRegular ∧ [] ∉ L)) :=
  ⟨prop_cfg_equiv_lambek_slashLeft L,
   prop_lcfg_equiv_lambek_tp1_slashBackslashLeft L,
   cor_reg_equiv_lambek_tp1_slashLeft L⟩

/-! ### Concrete Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Non-vacuity witness for Proposition 4: `gnfToLambek sampleGNFGrammar` is an `L(/→)`-grammar
over `Tp(/)` recognizing `[false, false, true, true]` (exercising degree-2 right-slash types). -/
theorem witness_cfg_lambek_slashLeft :
    ∃ G : LambekGrammar Bool, G.UsesOnly LambekType.IsSlashOnly ∧
      [false, false, true, true] ∈ G.language .slashLeft ∧
      [] ∉ G.language .slashLeft := by
  refine ⟨gnfToLambek ContextFreeGrammar.sampleGNFGrammar,
    gnfToLambek_usesOnly_isSlashOnly _, ?_, ?_⟩
  · rw [gnfToLambek_language _ ContextFreeGrammar.sampleGNFGrammar_isGreibachNormalForm]
    exact ContextFreeGrammar.sampleGNFGrammar_mem
  · exact (gnfToLambek ContextFreeGrammar.sampleGNFGrammar).nil_notMem_language .slashLeft

/-- Non-vacuity witness for Proposition 6: `strictLinearToLambek anbnStrictLinearGrammar` is an
`L(/→, \→)`-grammar over `Tp_1(/, \)` recognizing `{ falseⁿ trueⁿ | n ≥ 1 }` (exercising both
`/` and `\`). -/
theorem witness_lcfg_lambek_tp1_slashBackslashLeft :
    ∃ G : LambekGrammar Bool, G.UsesOnly LambekType.IsTp1SlashBackslash ∧
      (∀ n : ℕ, 1 ≤ n →
        List.replicate n false ++ List.replicate n true ∈ G.language .slashBackslashLeft) ∧
      [] ∉ G.language .slashBackslashLeft := by
  refine ⟨strictLinearToLambek ContextFreeGrammar.anbnStrictLinearGrammar,
    strictLinearToLambek_usesOnly_tp1 _, ?_, ?_⟩
  · intro n hn
    rw [strictLinearToLambek_language _ ContextFreeGrammar.anbnStrictLinearGrammar_isStrictLinear]
    exact ContextFreeGrammar.anbnStrictLinearGrammar_mem_replicate n hn
  · exact (strictLinearToLambek ContextFreeGrammar.anbnStrictLinearGrammar).nil_notMem_language
      .slashBackslashLeft

/-- Non-vacuity witness for Corollary 7: `rightRegularToLambek oneOrMoreTrueGrammar` is an
`L(/→)`-grammar over `Tp_1(/)` recognizing a regular language containing `[true]`. -/
theorem witness_reg_lambek_tp1_slashLeft :
    ∃ G : LambekGrammar Bool, G.UsesOnly LambekType.IsTp1Slash ∧
      [true] ∈ G.language .slashLeft ∧
      [] ∉ G.language .slashLeft := by
  refine ⟨rightRegularToLambek ContextFreeGrammar.oneOrMoreTrueGrammar,
    rightRegularToLambek_usesOnly_tp1 _, ?_, ?_⟩
  · rw [rightRegularToLambek_language _ ContextFreeGrammar.oneOrMoreTrueGrammar_isRightRegular]
    exact ContextFreeGrammar.oneOrMoreTrueGrammar_isRegular_and_mem.2
  · exact (rightRegularToLambek ContextFreeGrammar.oneOrMoreTrueGrammar).nil_notMem_language
      .slashLeft

end NonVacuityWitnesses

end Papers.arxiv_2511_02348

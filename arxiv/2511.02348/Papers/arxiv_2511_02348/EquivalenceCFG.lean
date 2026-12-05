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

public import PaperLib.Computability.ContextFree.GreibachNormalForm
public import Papers.arxiv_2511_02348.CutElimAndReducibility

import Mathlib.Data.Finset.Union

/-!
# Equivalence of `L(/→)`-Grammars over `Tp(/)` and Context-Free Grammars

This module formalizes **Proposition 4** (`CFG-Lambek`) of Nishimiya–Taniguchi
(`arXiv:2511.02348v1`): Lambek grammars based on `L(/→)` with types restricted to `Tp(/)`
recognize exactly the empty-word-free context-free languages.

- **CFG ⇒ `L(/→)`-grammar**: Given a grammar in Greibach normal form with finitely many
  nonterminals, `gnfToLambek` constructs an equivalent `L(/→)`-grammar over `Tp(/)` whose assigned
  types have primitive head and primitive arguments (matching Remark 5).
- **`L(/→)`-grammar ⇒ CFG**: Given any `L(/→)`-grammar over a finite alphabet, `lambekToCFG`
  constructs an equivalent context-free grammar in Greibach normal form whose nonterminals are
  the subtypes `N = f̄(V)` of assigned types (together with the distinguished primitive type `S_G`).
- **Proposition 4 (`prop_cfg_equiv_lambek_slashLeft`)**: Combines both translations with Greibach
  normal form existence (`Language.IsContextFree.exists_greibachNormalForm_fintype`).
-/

public section

namespace Papers.arxiv_2511_02348

section SharedHelpers

private lemma derives_of_rule {V : Type*} {g : ContextFreeGrammar V} {r : ContextFreeRule V g.NT}
    (hr : r ∈ g.rules) : g.Derives [.nonterminal r.input] r.output :=
  ContextFreeGrammar.Produces.single ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩

private lemma derives_map_nonterminal_of_forall₂ {V : Type*} {g : ContextFreeGrammar V}
    {ws : List (List V)} {Bs : List g.NT}
    (h : List.Forall₂ (fun w B => w ∈ g.languageAt B) ws Bs) :
    g.Derives (Bs.map .nonterminal) (ws.flatten.map .terminal) := by
  induction h with
  | nil => exact ContextFreeGrammar.Derives.refl _
  | @cons w B ws' Bs' hw _ ih =>
    rw [List.map_cons, List.flatten_cons, List.map_append]
    rw [ContextFreeGrammar.mem_languageAt_iff] at hw
    have h1 := hw.append_right (Bs'.map Symbol.nonterminal)
    have h2 := ih.append_left (w.map Symbol.terminal)
    simpa [List.cons_append] using h1.trans h2

private lemma mem_languageAt_of_gnf_rule {V : Type*} {g : ContextFreeGrammar V}
    {A : g.NT} {a : V} {Bs : List g.NT} {ws : List (List V)}
    (hr : ⟨A, .terminal a :: Bs.map .nonterminal⟩ ∈ g.rules)
    (h : List.Forall₂ (fun w B => w ∈ g.languageAt B) ws Bs) :
    a :: ws.flatten ∈ g.languageAt A := by
  rw [ContextFreeGrammar.mem_languageAt_iff, List.map_cons]
  have hrule : g.Derives [.nonterminal A] ([.terminal a] ++ Bs.map .nonterminal) :=
    derives_of_rule hr
  have htail := (derives_map_nonterminal_of_forall₂ h).append_left [.terminal a]
  simpa using hrule.trans htail

private lemma flatten_mem_assignWord_of_forall₂ {V : Type*} {G : LambekGrammar V}
    {ws : List (List V)} {Δs : List (List (LambekType G.Pr))}
    (h : List.Forall₂ (fun w Δ => Δ ∈ G.assignWord w) ws Δs) :
    Δs.flatten ∈ G.assignWord ws.flatten := by
  induction h with
  | nil => simp
  | cons h₁ _ ih =>
    rw [List.flatten_cons, List.flatten_cons]
    exact (G.assignWord_append_iff _ _ _).mpr ⟨_, _, rfl, h₁, ih⟩

private lemma exists_words_of_flatten_mem_assignWord {V : Type*} {G : LambekGrammar V}
    {Δs : List (List (LambekType G.Pr))} {w : List V}
    (h : Δs.flatten ∈ G.assignWord w) :
    ∃ ws : List (List V), w = ws.flatten ∧
      List.Forall₂ (fun wi Δi => Δi ∈ G.assignWord wi) ws Δs := by
  induction Δs generalizing w with
  | nil =>
    simp only [List.flatten_nil, LambekGrammar.nil_mem_assignWord_iff] at h
    exact ⟨[], h, List.Forall₂.nil⟩
  | cons Δ Δs' ih =>
    rw [List.flatten_cons] at h
    obtain ⟨w₁, w₂, rfl, h₁, h₂⟩ := (G.append_mem_assignWord_iff w Δ Δs'.flatten).mp h
    obtain ⟨ws', rfl, hf'⟩ := ih h₂
    exact ⟨w₁ :: ws', rfl, List.Forall₂.cons h₁ hf'⟩

private lemma forall₂_exists_lift {α β γ : Type*} {P : α → γ → Prop} {Q : γ → β → Prop}
    {as : List α} {bs : List β}
    (h : List.Forall₂ (fun a b => ∃ c, P a c ∧ Q c b) as bs) :
    ∃ cs : List γ, List.Forall₂ P as cs ∧ List.Forall₂ Q cs bs := by
  induction h with
  | nil => exact ⟨[], .nil, .nil⟩
  | @cons a b as' bs' h₁ _ ih =>
    obtain ⟨c, hp, hq⟩ := h₁
    obtain ⟨cs', hps, hqs⟩ := ih
    exact ⟨c :: cs', .cons hp hps, .cons hq hqs⟩

private lemma forest_map_nonterminal_elim {V : Type*} {g : ContextFreeGrammar V} {n : ℕ}
    {P : List V → g.NT → Prop}
    (ih : ∀ {B : g.NT} {w : List V} (t : g.ParseTree (.nonterminal B) w),
      t.size ≤ n → P w B)
    {Bs : List g.NT} {w : List V} (f : g.Forest (Bs.map .nonterminal) w) (hf : f.size ≤ n) :
    ∃ ws : List (List V), w = ws.flatten ∧ List.Forall₂ P ws Bs := by
  induction Bs generalizing w with
  | nil =>
    cases f
    exact ⟨[], rfl, .nil⟩
  | cons B Bs' ihB =>
    cases f with
    | cons t f' =>
      have ht : t.size ≤ n := by simp only [ContextFreeGrammar.Forest.size_cons] at hf; omega
      have hf' : f'.size ≤ n := by simp only [ContextFreeGrammar.Forest.size_cons] at hf; omega
      obtain ⟨ws', rfl, hws'⟩ := ihB f' hf'
      exact ⟨_ :: ws', rfl, .cons (ih t ht) hws'⟩

private lemma forest_gnf_elim {V : Type*} {g : ContextFreeGrammar V} {n : ℕ}
    {P : List V → g.NT → Prop}
    (ih : ∀ {B : g.NT} {w : List V} (t : g.ParseTree (.nonterminal B) w),
      t.size ≤ n → P w B)
    {s : List (Symbol V g.NT)} {w : List V} (f : g.Forest s w) {a : V} {Bs : List g.NT}
    (hout : s = .terminal a :: Bs.map .nonterminal) (hf : f.size ≤ n) :
    ∃ ws : List (List V), w = a :: ws.flatten ∧ List.Forall₂ P ws Bs := by
  subst hout
  cases f with
  | cons t₁ f₁ =>
    cases t₁
    have hf₁ : f₁.size ≤ n := by
      simp only [ContextFreeGrammar.Forest.size_cons,
        ContextFreeGrammar.ParseTree.size_leaf] at hf
      omega
    obtain ⟨ws, rfl, hws⟩ := forest_map_nonterminal_elim ih f₁ hf₁
    exact ⟨ws, rfl, hws⟩

private def optFinset {α : Type*} : Option α → Finset α
  | some x => {x}
  | none => ∅

private lemma mem_optFinset_iff {α : Type*} {o : Option α} {x : α} :
    x ∈ optFinset o ↔ o = some x := by
  cases o with
  | none => simp [optFinset]
  | some y => simp [optFinset, eq_comm]

end SharedHelpers

/-! ### Direction 1: Greibach Normal Form CFG ⇒ `L(/→)`-grammar over `Tp(/)` -/

section CFGToLambek

private def extractNonterminals {V N : Type*} : List (Symbol V N) → Option (List N)
  | [] => some []
  | .nonterminal B :: rest => (extractNonterminals rest).map (B :: ·)
  | .terminal _ :: _ => none

private lemma extractNonterminals_eq_some_iff {V N : Type*}
    {s : List (Symbol V N)} {Bs : List N} :
    extractNonterminals s = some Bs ↔ s = Bs.map .nonterminal := by
  induction s generalizing Bs with
  | nil =>
    simp only [extractNonterminals, Option.some.injEq, List.nil_eq, List.map_eq_nil_iff]
  | cons x rest ih =>
    cases x with
    | terminal a =>
      simp only [extractNonterminals, reduceCtorEq, false_iff]
      intro h
      cases Bs <;> simp at h
    | nonterminal B =>
      simp only [extractNonterminals, Option.map_eq_some_iff]
      constructor
      · rintro ⟨Bs', hrest, rfl⟩
        rw [List.map_cons, ih.mp hrest]
      · intro h
        cases Bs with
        | nil => simp at h
        | cons B' Bs' =>
          simp only [List.map_cons, List.cons.injEq, Symbol.nonterminal.injEq] at h
          rcases h with ⟨rfl, hrest⟩
          exact ⟨Bs', ih.mpr hrest, rfl⟩

private def gnfRuleToLambek {V N : Type*} [DecidableEq V] (a : V) (r : ContextFreeRule V N) :
    Option (LambekType N) :=
  match r.output with
  | .terminal b :: rest =>
    if b = a then
      (extractNonterminals rest).map fun Bs =>
        (LambekType.atom r.input).rslashIter (Bs.map LambekType.atom)
    else none
  | _ => none

private lemma gnfRuleToLambek_eq_some_iff {V N : Type*} [DecidableEq V]
    {a : V} {r : ContextFreeRule V N} {α : LambekType N} :
    gnfRuleToLambek a r = some α ↔
      ∃ Bs : List N, r.output = .terminal a :: Bs.map .nonterminal ∧
        α = (LambekType.atom r.input).rslashIter (Bs.map LambekType.atom) := by
  unfold gnfRuleToLambek
  cases hout : r.output with
  | nil => simp
  | cons x rest =>
    cases x with
    | nonterminal _ => simp
    | terminal b =>
      by_cases hba : b = a
      · subst hba
        simp only [↓reduceIte, Option.map_eq_some_iff, extractNonterminals_eq_some_iff,
          List.cons.injEq, true_and]
        constructor
        · rintro ⟨Bs, rfl, rfl⟩; exact ⟨Bs, rfl, rfl⟩
        · rintro ⟨Bs, rfl, rfl⟩; exact ⟨Bs, rfl, rfl⟩
      · simp only [hba, ↓reduceIte, reduceCtorEq, false_iff]
        rintro ⟨Bs, h, _⟩
        simp only [List.cons.injEq, Symbol.terminal.injEq] at h
        exact hba h.1

/-- Type assignment function for `gnfToLambek`. -/
noncomputable def gnfToLambekAssign {V : Type*} (g : ContextFreeGrammar V) (a : V) :
    Finset (LambekType g.NT) := by
  classical
  exact g.rules.biUnion fun r => optFinset (gnfRuleToLambek a r)

/-- Construction of an `L(/→)`-grammar over `Tp(/)` from a context-free grammar `g` in Greibach
normal form with finitely many nonterminals (Proposition 4, `CFG ⇒ L(/→)`):
`Pr = g.NT`, `S_G = g.initial`, and `f(a)` contains `(⋯((A / B_n) / ⋯) / B_1)` for every
production `A → a B_1 ⋯ B_n` in `g`. -/
@[expose, reducible] noncomputable def gnfToLambek {V : Type*} (g : ContextFreeGrammar V)
    [Finite g.NT] : LambekGrammar V where
  Pr := g.NT
  finitePr := ‹Finite g.NT›
  initial := g.initial
  assign := gnfToLambekAssign g

@[simp]
theorem mem_gnfToLambek_assign_iff {V : Type*} (g : ContextFreeGrammar V) [Finite g.NT]
    (a : V) (α : LambekType g.NT) :
    α ∈ (gnfToLambek g).assign a ↔
      ∃ (A : g.NT) (Bs : List g.NT),
        ⟨A, .terminal a :: Bs.map .nonterminal⟩ ∈ g.rules ∧
        α = (LambekType.atom A).rslashIter (Bs.map LambekType.atom) := by
  classical
  change α ∈ g.rules.biUnion (fun r => optFinset (gnfRuleToLambek a r)) ↔ _
  simp only [Finset.mem_biUnion, mem_optFinset_iff, gnfRuleToLambek_eq_some_iff]
  constructor
  · rintro ⟨r, hr, Bs, hout, rfl⟩
    refine ⟨r.input, Bs, ?_, rfl⟩
    cases r; simp only at hout; subst hout; exact hr
  · rintro ⟨A, Bs, hr, rfl⟩
    exact ⟨⟨A, .terminal a :: Bs.map .nonterminal⟩, hr, Bs, rfl, rfl⟩

/-- Every type assigned by `gnfToLambek g` lies in `Tp(/)`. -/
theorem gnfToLambek_usesOnly_isSlashOnly {V : Type*} (g : ContextFreeGrammar V) [Finite g.NT] :
    (gnfToLambek g).UsesOnly LambekType.IsSlashOnly := by
  rw [LambekGrammar.usesOnly_iff]
  intro a α hα
  obtain ⟨A, Bs, _, rfl⟩ := (mem_gnfToLambek_assign_iff g a α).mp hα
  rw [LambekType.rslashIter_isSlashOnly_iff]
  refine ⟨by simp, ?_⟩
  intro β hβ
  obtain ⟨B, _, rfl⟩ := List.mem_map.mp hβ
  simp

private lemma gnfToLambek_complete_aux {V : Type*} {g : ContextFreeGrammar V} [Finite g.NT]
    (hg : g.IsGreibachNormalForm) :
    ∀ (n : ℕ) {A : g.NT} {w : List V} (t : g.ParseTree (.nonterminal A) w),
      t.size ≤ n →
      ∃ Γ ∈ (gnfToLambek g).assignWord w,
        SequentDerives .slashLeft true Γ (.atom A) := by
  intro n
  induction n with
  | zero =>
    intro A w t hsz
    have := t.size_pos
    omega
  | succ n ih =>
    intro A w t hsz
    cases t with
    | node r hr f =>
      have hfsz : f.size ≤ n := by simp only [ContextFreeGrammar.ParseTree.size_node] at hsz; omega
      obtain ⟨a, Bs, hout⟩ := (ContextFreeGrammar.isGreibachNormalForm_iff g).mp hg r hr
      have hr' : ⟨r.input, .terminal a :: Bs.map .nonterminal⟩ ∈ g.rules := by
        cases r; simp only at hout; subst hout; exact hr
      obtain ⟨ws, rfl, hws⟩ := forest_gnf_elim (ih · ·) f hout hfsz
      obtain ⟨Δs, hassign, hder⟩ := forall₂_exists_lift hws
      have hhead : (LambekType.atom r.input).rslashIter (Bs.map LambekType.atom) ∈
          (gnfToLambek g).assign a :=
        (mem_gnfToLambek_assign_iff g a _).mpr ⟨r.input, Bs, hr', rfl⟩
      refine ⟨(LambekType.atom r.input).rslashIter (Bs.map LambekType.atom) :: Δs.flatten,
        ?_, ?_⟩
      · exact ((gnfToLambek g).assignWord_cons_iff a ws.flatten _).mpr
          ⟨_, _, rfl, hhead, flatten_mem_assignWord_of_forall₂ hassign⟩
      · exact reducibility_slashLeft_iff.mpr
          ⟨Bs.map LambekType.atom, Δs, rfl, List.forall₂_map_right_iff.mpr hder⟩

private lemma gnfToLambek_sound_aux {V : Type*} {g : ContextFreeGrammar V} [Finite g.NT] :
    ∀ (n : ℕ) {w : List V} {A : g.NT} {Γ : List (LambekType g.NT)},
      w.length ≤ n →
      Γ ∈ (gnfToLambek g).assignWord w →
      SequentDerives .slashLeft true Γ (.atom A) →
      w ∈ g.languageAt A := by
  intro n
  induction n with
  | zero =>
    intro w A Γ hlen hΓ hd
    have hw : w = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
    subst hw
    have hnil : Γ = [] := List.forall₂_nil_left_iff.mp ((LambekGrammar.mem_assignWord_iff ..).mp hΓ)
    exact (hd.nonempty_antecedent hnil).elim
  | succ n ih =>
    intro w A Γ hlen hΓ hd
    obtain ⟨βs, Δs, rfl, hf⟩ := reducibility_slashLeft_iff.mp hd
    cases w with
    | nil =>
      have hnil : (LambekType.atom A).rslashIter βs :: Δs.flatten = [] :=
        List.forall₂_nil_left_iff.mp ((LambekGrammar.mem_assignWord_iff ..).mp hΓ)
      exact (List.cons_ne_nil _ _ hnil).elim
    | cons a ws =>
      obtain ⟨_, _, heq, hhead, htail⟩ := ((gnfToLambek g).assignWord_cons_iff a ws _).mp hΓ
      simp only [List.cons.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      obtain ⟨A', Bs, hr, hty⟩ := (mem_gnfToLambek_assign_iff g a _).mp hhead
      obtain ⟨rfl, rfl⟩ := LambekType.rslashIter_atom_inj hty
      obtain ⟨ws_list, rfl, hws_assign⟩ := exists_words_of_flatten_mem_assignWord htail
      have hf' : List.Forall₂ (fun Δ B => SequentDerives .slashLeft true Δ (.atom B)) Δs Bs :=
        List.forall₂_map_right_iff.mp hf
      have hlen_tail : ws_list.flatten.length ≤ n := by
        simp only [List.length_cons] at hlen; omega
      have hlang : List.Forall₂ (fun wi B => wi ∈ g.languageAt B) ws_list Bs := by
        have hstep : ∀ {ws' : List (List V)} {Δs' : List (List (LambekType g.NT))}
            {Bs' : List g.NT},
            ws'.flatten.length ≤ n →
            List.Forall₂ (fun wi Δi => Δi ∈ (gnfToLambek g).assignWord wi) ws' Δs' →
            List.Forall₂ (fun Δi Bi => SequentDerives .slashLeft true Δi (.atom Bi)) Δs' Bs' →
            List.Forall₂ (fun wi Bi => wi ∈ g.languageAt Bi) ws' Bs' := by
          intro ws' Δs' Bs' hflat ha hd'
          induction ha generalizing Bs' with
          | nil =>
            cases hd'
            exact .nil
          | @cons w₁ Δ₁ ws₁ Δs₁ ha₁ ha_rest ih_a =>
            cases hd' with
            | cons hd₁ hd_rest =>
              rw [List.flatten_cons, List.length_append] at hflat
              exact .cons (ih (by omega) ha₁ hd₁) (ih_a (by omega) hd_rest)
        exact hstep hlen_tail hws_assign hf'
      exact mem_languageAt_of_gnf_rule hr hlang

/-- Exact language equality for `gnfToLambek` on any grammar in Greibach normal form
(Proposition 4, `CFG ⇒ L(/→)`). -/
theorem gnfToLambek_language {V : Type*} (g : ContextFreeGrammar V) [Finite g.NT]
    (hg : g.IsGreibachNormalForm) :
    (gnfToLambek g).language .slashLeft = g.language := by
  ext w
  rw [LambekGrammar.mem_language_iff, ContextFreeGrammar.language_eq_languageAt_initial]
  constructor
  · rintro ⟨Γ, hΓ, hd⟩
    exact gnfToLambek_sound_aux w.length le_rfl hΓ hd
  · intro hw
    obtain ⟨t⟩ := ContextFreeGrammar.derives_singleton_iff_nonempty_parseTree.mp
      ((ContextFreeGrammar.mem_languageAt_iff g g.initial w).mp hw)
    exact gnfToLambek_complete_aux hg t.size t le_rfl

/-- Every empty-word-free context-free language is recognized by an `L(/→)`-grammar over `Tp(/)`
(Proposition 4, forward direction, valid for arbitrary alphabets `V`). -/
theorem cfg_to_lambek_slashLeft {V : Type*} {L : Language V}
    (hL : L.IsContextFree) (hne : [] ∉ L) :
    ∃ G : LambekGrammar V, G.UsesOnly LambekType.IsSlashOnly ∧ G.language .slashLeft = L := by
  obtain ⟨g, ⟨hfin⟩, hgnf, rfl⟩ := hL.exists_greibachNormalForm_fintype hne
  exact ⟨gnfToLambek g, gnfToLambek_usesOnly_isSlashOnly g, gnfToLambek_language g hgnf⟩

end CFGToLambek

/-! ### Direction 2: `L(/→)`-grammar ⇒ Greibach Normal Form CFG -/

section LambekToCFG

private lemma mem_subtypesList_rslashIter_head {Pr : Type*}
    (α : LambekType Pr) (βs : List (LambekType Pr)) :
    α ∈ (α.rslashIter βs).subtypesList := by
  induction βs with
  | nil => simp
  | cons β βs ih =>
    simp only [LambekType.rslashIter_cons, LambekType.subtypesList_rslash, List.mem_cons,
      List.mem_append]
    exact Or.inr (Or.inl ih)

private lemma mem_subtypesList_rslashIter_arg {Pr : Type*}
    (α : LambekType Pr) {βs : List (LambekType Pr)} {β : LambekType Pr} (hβ : β ∈ βs) :
    β ∈ (α.rslashIter βs).subtypesList := by
  induction βs with
  | nil => simp at hβ
  | cons β₀ βs ih =>
    simp only [LambekType.rslashIter_cons, LambekType.subtypesList_rslash, List.mem_cons,
      List.mem_append]
    rcases List.mem_cons.mp hβ with rfl | hmem
    · exact Or.inr (Or.inr (LambekType.self_mem_subtypesList β))
    · exact Or.inr (Or.inl (ih hmem))

/-- The finite set of subtypes `f̄(V) ∪ {S_G}` of all types assigned by `G` (Proposition 4,
converse construction). -/
noncomputable def allSubtypes {V : Type*} [Finite V] (G : LambekGrammar V) :
    Finset (LambekType G.Pr) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  exact insert (.atom G.initial)
    (Finset.univ.biUnion fun a : V => (G.assign a).biUnion fun γ => γ.subtypesList.toFinset)

/-- The distinguished primitive type `S_G` lies in `allSubtypes G`. -/
theorem mem_allSubtypes_initial {V : Type*} [Finite V] (G : LambekGrammar V) :
    LambekType.atom G.initial ∈ allSubtypes G := by
  classical
  change LambekType.atom G.initial ∈ insert (LambekType.atom G.initial) _
  exact Finset.mem_insert_self _ _

private lemma mem_allSubtypes_of_assign_subtypes {V : Type*} [Finite V] (G : LambekGrammar V)
    {a : V} {γ τ : LambekType G.Pr} (hγ : γ ∈ G.assign a) (hτ : τ ∈ γ.subtypesList) :
    τ ∈ allSubtypes G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  change τ ∈ insert (LambekType.atom G.initial)
    (Finset.univ.biUnion fun b : V => (G.assign b).biUnion fun δ => δ.subtypesList.toFinset)
  refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, ?_⟩)
  exact Finset.mem_biUnion.mpr ⟨γ, hγ, List.mem_toFinset.mpr hτ⟩

private noncomputable def liftSubtype {V : Type*} [Finite V] (G : LambekGrammar V)
    (τ : LambekType G.Pr) : { σ : LambekType G.Pr // σ ∈ allSubtypes G } := by
  classical
  exact if h : τ ∈ allSubtypes G then ⟨τ, h⟩ else ⟨.atom G.initial, mem_allSubtypes_initial G⟩

private lemma liftSubtype_val_of_mem {V : Type*} [Finite V] (G : LambekGrammar V)
    {τ : LambekType G.Pr} (h : τ ∈ allSubtypes G) : (liftSubtype G τ).1 = τ := by
  classical
  unfold liftSubtype
  simp [h]

private lemma liftSubtype_of_subtype {V : Type*} [Finite V] (G : LambekGrammar V)
    (τ : { σ : LambekType G.Pr // σ ∈ allSubtypes G }) : liftSubtype G τ.1 = τ :=
  Subtype.ext (liftSubtype_val_of_mem G τ.2)

/-- Production rules for `lambekToCFG`. -/
noncomputable def lambekToCFGRules {V : Type*} [Finite V] (G : LambekGrammar V) :
    Finset (ContextFreeRule V { σ : LambekType G.Pr // σ ∈ allSubtypes G }) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  exact Finset.univ.biUnion fun a : V =>
    (G.assign a).biUnion fun γ =>
      γ.leftDecompositions.toFinset.image fun p =>
        ⟨liftSubtype G p.1, .terminal a :: p.2.map fun β => .nonterminal (liftSubtype G β)⟩

/-- Construction of a Greibach normal form context-free grammar from an `L(/→)`-grammar `G` over
a finite alphabet `V` (Proposition 4, `L(/→) ⇒ CFG`):
nonterminals are `N = f̄(V) ∪ {S_G}`, start symbol is `S_G`, and `α → a β₁ ⋯ βₙ ∈ P` whenever
`(⋯((α / βₙ) / ⋯) / β₁) ∈ f(a)`. -/
@[expose, reducible] noncomputable def lambekToCFG {V : Type*} [Finite V] (G : LambekGrammar V) :
    ContextFreeGrammar V where
  NT := { σ : LambekType G.Pr // σ ∈ allSubtypes G }
  initial := ⟨.atom G.initial, mem_allSubtypes_initial G⟩
  rules := lambekToCFGRules G

/-- `lambekToCFG G` is in Greibach normal form. -/
theorem lambekToCFG_isGreibachNormalForm {V : Type*} [Finite V] (G : LambekGrammar V) :
    (lambekToCFG G).IsGreibachNormalForm := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [ContextFreeGrammar.isGreibachNormalForm_iff]
  intro r hr
  change r ∈ lambekToCFGRules G at hr
  unfold lambekToCFGRules at hr
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hr
  obtain ⟨a, γ, _, p, _, rfl⟩ := hr
  exact ⟨a, p.2.map (liftSubtype G), by simp [List.map_map, Function.comp_def]⟩

private lemma lambekToCFG_rule_iff {V : Type*} [Finite V] (G : LambekGrammar V)
    (r : ContextFreeRule V { σ : LambekType G.Pr // σ ∈ allSubtypes G }) :
    r ∈ (lambekToCFG G).rules ↔
      ∃ (a : V) (βs : List { σ : LambekType G.Pr // σ ∈ allSubtypes G }),
        r.output = .terminal a :: βs.map .nonterminal ∧
        r.input.1.rslashIter (βs.map Subtype.val) ∈ G.assign a := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  change r ∈ lambekToCFGRules G ↔ _
  unfold lambekToCFGRules
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, List.mem_toFinset]
  constructor
  · rintro ⟨a, γ, hγ, ⟨α, βs'⟩, hdec, rfl⟩
    rw [LambekType.mem_leftDecompositions_iff] at hdec
    have hα_mem : α ∈ allSubtypes G :=
      mem_allSubtypes_of_assign_subtypes G hγ (hdec ▸ mem_subtypesList_rslashIter_head α βs')
    have hβ_mem : ∀ β ∈ βs', β ∈ allSubtypes G := fun β hβ =>
      mem_allSubtypes_of_assign_subtypes G hγ (hdec ▸ mem_subtypesList_rslashIter_arg α hβ)
    refine ⟨a, βs'.map (liftSubtype G), ?_, ?_⟩
    · simp [List.map_map, Function.comp_def]
    · have hval : (βs'.map (liftSubtype G)).map Subtype.val = βs' := by
        rw [List.map_map]
        exact (List.map_congr_left fun β hβ => liftSubtype_val_of_mem G (hβ_mem β hβ)).trans
          (List.map_id _)
      rw [liftSubtype_val_of_mem G hα_mem, hval, hdec]
      exact hγ
  · rintro ⟨a, βs, hout, hassign⟩
    refine ⟨a, r.input.1.rslashIter (βs.map Subtype.val), hassign,
      (r.input.1, βs.map Subtype.val), LambekType.mem_leftDecompositions_iff.mpr rfl, ?_⟩
    cases r with
    | mk inp out =>
      simp only at hout ⊢
      subst hout
      refine congrArg₂ ContextFreeRule.mk (liftSubtype_of_subtype G inp) ?_
      simp only [List.cons.injEq, true_and, List.map_map]
      refine List.map_congr_left fun β _ => ?_
      simp [Function.comp_apply, liftSubtype_of_subtype]

private lemma lambekToCFG_sound_aux {V : Type*} [Finite V] {G : LambekGrammar V} :
    ∀ (n : ℕ) {τ : (lambekToCFG G).NT} {w : List V}
      (t : (lambekToCFG G).ParseTree (.nonterminal τ) w),
      t.size ≤ n →
      ∃ Γ ∈ G.assignWord w, SequentDerives .slashLeft true Γ τ.1 := by
  intro n
  induction n with
  | zero =>
    intro τ w t hsz
    have := t.size_pos
    omega
  | succ n ih =>
    intro τ w t hsz
    cases t with
    | node r hr f =>
      have hfsz : f.size ≤ n := by simp only [ContextFreeGrammar.ParseTree.size_node] at hsz; omega
      obtain ⟨a, βs, hout, hassign⟩ := (lambekToCFG_rule_iff G r).mp hr
      obtain ⟨ws, rfl, hws⟩ := forest_gnf_elim (ih · ·) f hout hfsz
      obtain ⟨Δs, hΔ_assign, hΔ_der⟩ := forall₂_exists_lift hws
      refine ⟨r.input.1.rslashIter (βs.map Subtype.val) :: Δs.flatten, ?_, ?_⟩
      · exact (G.assignWord_cons_iff a ws.flatten _).mpr
          ⟨_, _, rfl, hassign, flatten_mem_assignWord_of_forall₂ hΔ_assign⟩
      · exact reducibility_slashLeft_iff.mpr
          ⟨βs.map Subtype.val, Δs, rfl, List.forall₂_map_right_iff.mpr hΔ_der⟩

private lemma lambekToCFG_complete_aux {V : Type*} [Finite V] {G : LambekGrammar V} :
    ∀ (n : ℕ) {w : List V} {τ : (lambekToCFG G).NT} {Γ : List (LambekType G.Pr)},
      w.length ≤ n →
      Γ ∈ G.assignWord w →
      SequentDerives .slashLeft true Γ τ.1 →
      w ∈ (lambekToCFG G).languageAt τ := by
  intro n
  induction n with
  | zero =>
    intro w τ Γ hlen hΓ hd
    have hw : w = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
    subst hw
    have hnil : Γ = [] := List.forall₂_nil_left_iff.mp ((LambekGrammar.mem_assignWord_iff ..).mp hΓ)
    exact (hd.nonempty_antecedent hnil).elim
  | succ n ih =>
    intro w τ Γ hlen hΓ hd
    obtain ⟨βs, Δs, rfl, hf⟩ := reducibility_slashLeft_iff.mp hd
    cases w with
    | nil =>
      have hnil : τ.1.rslashIter βs :: Δs.flatten = [] :=
        List.forall₂_nil_left_iff.mp ((LambekGrammar.mem_assignWord_iff ..).mp hΓ)
      exact (List.cons_ne_nil _ _ hnil).elim
    | cons a ws =>
      obtain ⟨_, _, heq, hhead, htail⟩ := (G.assignWord_cons_iff a ws _).mp hΓ
      simp only [List.cons.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      obtain ⟨ws_list, rfl, hws_assign⟩ := exists_words_of_flatten_mem_assignWord htail
      have hβ_mem : ∀ β ∈ βs, β ∈ allSubtypes G := fun β hβ =>
        mem_allSubtypes_of_assign_subtypes G hhead (mem_subtypesList_rslashIter_arg τ.1 hβ)
      let βs' : List (lambekToCFG G).NT := βs.map (liftSubtype G)
      have hβs'_val : βs'.map Subtype.val = βs := by
        dsimp only [βs']
        rw [List.map_map]
        exact (List.map_congr_left fun β hβ => liftSubtype_val_of_mem G (hβ_mem β hβ)).trans
          (List.map_id _)
      have hr : ⟨τ, .terminal a :: βs'.map .nonterminal⟩ ∈ (lambekToCFG G).rules :=
        (lambekToCFG_rule_iff G _).mpr ⟨a, βs', rfl, by simpa [hβs'_val] using hhead⟩
      have hlen_tail : ws_list.flatten.length ≤ n := by
        simp only [List.length_cons] at hlen; omega
      have hlang : List.Forall₂ (fun wi β' => wi ∈ (lambekToCFG G).languageAt β') ws_list βs' := by
        have hstep : ∀ {ws' : List (List V)} {Δs' : List (List (LambekType G.Pr))}
            {γs : List (LambekType G.Pr)},
            ws'.flatten.length ≤ n →
            (∀ γ ∈ γs, γ ∈ allSubtypes G) →
            List.Forall₂ (fun wi Δi => Δi ∈ G.assignWord wi) ws' Δs' →
            List.Forall₂ (fun Δi γi => SequentDerives .slashLeft true Δi γi) Δs' γs →
            List.Forall₂ (fun wi β' => wi ∈ (lambekToCFG G).languageAt β')
              ws' (γs.map (liftSubtype G)) := by
          intro ws' Δs' γs hflat hsub ha hd'
          induction ha generalizing γs with
          | nil =>
            cases hd'
            exact .nil
          | @cons w₁ Δ₁ ws₁ Δs₁ ha₁ ha_rest ih_a =>
            cases hd' with
            | @cons _ γ₁ _ γs₁ hd₁ hd_rest =>
              rw [List.flatten_cons, List.length_append] at hflat
              have hγ₁ : γ₁ ∈ allSubtypes G := hsub γ₁ (List.mem_cons_self ..)
              have hd₁' : SequentDerives .slashLeft true Δ₁ (liftSubtype G γ₁).1 := by
                rwa [liftSubtype_val_of_mem G hγ₁]
              exact .cons (ih (by omega) ha₁ hd₁')
                (ih_a (by omega) (fun γ hγ => hsub γ (List.mem_cons_of_mem _ hγ)) hd_rest)
        exact hstep hlen_tail hβ_mem hws_assign hf
      exact mem_languageAt_of_gnf_rule hr hlang

/-- Exact language equality for `lambekToCFG` (Proposition 4, `L(/→) ⇒ CFG`). -/
theorem lambekToCFG_language {V : Type*} [Finite V] (G : LambekGrammar V) :
    (lambekToCFG G).language = G.language .slashLeft := by
  ext w
  rw [ContextFreeGrammar.language_eq_languageAt_initial, LambekGrammar.mem_language_iff]
  constructor
  · intro hw
    obtain ⟨t⟩ := ContextFreeGrammar.derives_singleton_iff_nonempty_parseTree.mp
      ((ContextFreeGrammar.mem_languageAt_iff (lambekToCFG G) (lambekToCFG G).initial w).mp hw)
    exact lambekToCFG_sound_aux t.size t le_rfl
  · rintro ⟨Γ, hΓ, hd⟩
    exact lambekToCFG_complete_aux w.length le_rfl hΓ hd

/-- Every language recognized by an `L(/→)`-grammar over a finite alphabet is context-free and
excludes the empty string (Proposition 4, converse direction). -/
theorem lambek_slashLeft_to_cfg {V : Type*} [Finite V] (G : LambekGrammar V) :
    (G.language .slashLeft).IsContextFree ∧ [] ∉ G.language .slashLeft :=
  ⟨⟨lambekToCFG G, lambekToCFG_language G⟩, G.nil_notMem_language .slashLeft⟩

end LambekToCFG

/-! ### Proposition 4 (`CFG-Lambek`) -/

/-- **Proposition 4 (`CFG-Lambek`)**: Over any finite alphabet `V`, Lambek grammars based on
`L(/→)` with types restricted to `Tp(/)` recognize exactly the context-free languages without the
empty string. -/
theorem prop_cfg_equiv_lambek_slashLeft {V : Type*} [Finite V] (L : Language V) :
    (∃ G : LambekGrammar V, G.UsesOnly LambekType.IsSlashOnly ∧ G.language .slashLeft = L) ↔
      (L.IsContextFree ∧ [] ∉ L) := by
  constructor
  · rintro ⟨G, _, rfl⟩
    exact lambek_slashLeft_to_cfg G
  · rintro ⟨hcf, hne⟩
    exact cfg_to_lambek_slashLeft hcf hne

end Papers.arxiv_2511_02348

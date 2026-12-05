module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedek Nagy, "A Myhill-Nerode Type
   Characterization of 2detLIN Languages", arXiv:2507.15316, https://arxiv.org/abs/2507.15316,
   DOI: https://doi.org/10.4204/EPTCS.422.6. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15316.Defs

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-!
# Normalization of `k`-Rated Linear Grammars

This module provides the grammar-level normalization used to prove Theorem `k-ratedTHM`
and Corollary `corr` of Benedek Nagy,
*A Myhill-Nerode Type Characterization of 2detLIN Languages* (`arXiv:2507.15316`,
DOI `10.4204/EPTCS.422.6`):

- `LinDerives`: inductive characterization of derivations in linear grammars
  (`mem_language_iff_exists_linDerives`).
- `NormRatedSystem`: finite `(m, n)`-rated linear transition systems in which every
  linear production consumes `n` letters on the left and `m` letters on the right, and
  every terminating production emits a word of length `< n + m`.
- `exists_normRatedSystem_of_ratedLinear`: any `(d * m, d * n)`-rated linear grammar
  (`d > 0`, `n ≠ 0`) generates the exact same language as a finite `NormRatedSystem T m n`.
-/

public section

namespace Papers.arxiv_2507_15316

universe u

/-! ### Linear Derivations in `ContextFreeGrammar` -/

/-- Inductive linear derivation in a `ContextFreeGrammar`: `LinDerives g r A w` means
`A` derives terminal word `w` using `r` linear rules followed by one terminating rule. -/
inductive LinDerives {T : Type u} (g : ContextFreeGrammar T) :
    ℕ → g.NT → List T → Prop
  | term {A : g.NT} {w : List T} :
      ⟨A, w.map Symbol.terminal⟩ ∈ g.rules →
      LinDerives g 0 A w
  | step {r : ℕ} {A B : g.NT} {u w v : List T} :
      ⟨A, u.map Symbol.terminal ++ [Symbol.nonterminal B] ++ v.map Symbol.terminal⟩ ∈ g.rules →
      LinDerives g r B w →
      LinDerives g (r + 1) A (u ++ w ++ v)

/-- Injectivity of mapping `Symbol.terminal` on lists. -/
private theorem symbol_map_terminal_inj {T : Type u} {N : Type*} {w₁ w₂ : List T}
    (h : w₁.map (Symbol.terminal (N := N)) = w₂.map Symbol.terminal) : w₁ = w₂ :=
  List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) h

/-- A nonterminal symbol never appears in a purely terminal word. -/
private theorem terminal_not_mem_nonterminal {T : Type u} {N : Type*} (w : List T) (A : N) :
    Symbol.nonterminal A ∉ w.map (Symbol.terminal (N := N)) := by
  simp

private theorem linDerives_to_derives {T : Type u} {g : ContextFreeGrammar T}
    {r : ℕ} {A : g.NT} {w : List T} (h : LinDerives g r A w) :
    g.Derives [Symbol.nonterminal A] (w.map Symbol.terminal) := by
  induction h with
  | @term A w hr =>
    exact ContextFreeGrammar.Produces.single ⟨⟨A, w.map Symbol.terminal⟩, hr,
      ContextFreeRule.Rewrites.input_output⟩
  | @step r A B u w v hr _ ih =>
    have hp : g.Produces [Symbol.nonterminal A]
        (u.map Symbol.terminal ++ [Symbol.nonterminal B] ++ v.map Symbol.terminal) :=
      ⟨⟨A, _⟩, hr, ContextFreeRule.Rewrites.input_output⟩
    have hd1 : g.Derives
        (u.map Symbol.terminal ++ [Symbol.nonterminal B] ++ v.map Symbol.terminal)
        (u.map Symbol.terminal ++ w.map Symbol.terminal ++ v.map Symbol.terminal) :=
      (ih.append_left (u.map Symbol.terminal)).append_right (v.map Symbol.terminal)
    have hmap : u.map (Symbol.terminal (N := g.NT)) ++ w.map Symbol.terminal ++
        v.map Symbol.terminal = (u ++ w ++ v).map Symbol.terminal := by
      simp [List.map_append]
    rw [hmap] at hd1
    exact hp.trans_derives hd1

private theorem exists_linDerives_of_derives {T : Type u} {g : ContextFreeGrammar T}
    (hlin : IsLinearGrammar g) {s : List (Symbol T g.NT)} {w : List T}
    (hd : g.Derives s (w.map Symbol.terminal)) :
    ∀ (p q : List T) (A : g.NT),
      s = p.map Symbol.terminal ++ [Symbol.nonterminal A] ++ q.map Symbol.terminal →
      ∃ (r : ℕ) (w' : List T), w = p ++ w' ++ q ∧ LinDerives g r A w' := by
  rw [isLinearGrammar_iff] at hlin
  induction hd using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro p q A hs
    have hmem : Symbol.nonterminal A ∈ w.map (Symbol.terminal (N := g.NT)) := by
      rw [hs]
      simp
    exact False.elim (terminal_not_mem_nonterminal w A hmem)
  | @head s₁ s₂ hprod hrest ih =>
    intro p q A hs₁
    rcases hprod with ⟨rule, hrule, hrew⟩
    obtain ⟨pre, post, hs₁_eq, hs₂_eq⟩ := ContextFreeRule.rewrites_iff.mp hrew
    have heq_parts : p.map Symbol.terminal ++ [Symbol.nonterminal A] ++ q.map Symbol.terminal =
        pre ++ [Symbol.nonterminal rule.input] ++ post := hs₁.symm.trans hs₁_eq
    have hpre_eq : pre = p.map Symbol.terminal ∧ rule.input = A ∧ post = q.map Symbol.terminal := by
      have hlen_le : pre.length = p.length := by
        by_contra hne
        by_cases hlt : pre.length < p.length
        · have hget := congrArg (fun l ↦ l[pre.length]?) heq_parts
          have h1 : (p.map (Symbol.terminal (N := g.NT)) ++ [Symbol.nonterminal A] ++
              q.map Symbol.terminal)[pre.length]? = some (Symbol.terminal p[pre.length]) := by
            rw [List.append_assoc, List.getElem?_append_left (by simp; omega),
              List.getElem?_map, List.getElem?_eq_getElem hlt]
            rfl
          have h2 : (pre ++ [Symbol.nonterminal rule.input] ++ post)[pre.length]? =
              some (Symbol.nonterminal rule.input) := by
            rw [List.append_assoc, List.getElem?_append_right le_rfl]
            simp
          rw [h1, h2] at hget
          simp at hget
        · have hgt : p.length < pre.length := by omega
          have hget2 := congrArg (fun l ↦ l[pre.length]?) heq_parts
          have h2' : (pre ++ [Symbol.nonterminal rule.input] ++ post)[pre.length]? =
              some (Symbol.nonterminal rule.input) := by
            rw [List.append_assoc, List.getElem?_append_right le_rfl]
            simp
          have h1' : (p.map (Symbol.terminal (N := g.NT)) ++ [Symbol.nonterminal A] ++
              q.map Symbol.terminal)[pre.length]? =
              (q.map Symbol.terminal)[pre.length - (p.length + 1)]? := by
            have hge' : (p.map (Symbol.terminal (N := g.NT)) ++ [Symbol.nonterminal A]).length ≤
                pre.length := by
              simp; omega
            rw [List.getElem?_append_right hge']
            simp
          rw [h1', h2'] at hget2
          exact terminal_not_mem_nonterminal q rule.input (List.mem_of_getElem? hget2)
      have hlen' : (p.map (Symbol.terminal (N := g.NT))).length = pre.length := by simp [hlen_le]
      have heq' : p.map Symbol.terminal ++ ([Symbol.nonterminal A] ++ q.map Symbol.terminal) =
          pre ++ ([Symbol.nonterminal rule.input] ++ post) := by
        simpa [List.append_assoc] using heq_parts
      rcases List.append_inj heq' hlen' with ⟨hpre, htail⟩
      rcases List.cons.inj htail with ⟨hnt, hpost⟩
      exact ⟨hpre.symm, (Symbol.nonterminal.inj hnt).symm, hpost.symm⟩
    rcases hpre_eq with ⟨rfl, hinput, rfl⟩
    rcases hlin rule hrule with ⟨w₀, hout⟩ | ⟨u, v, B, hout⟩
    · have hs₂_term : s₂ = (p ++ w₀ ++ q).map Symbol.terminal := by
        rw [hs₂_eq, hout]
        simp [List.map_append]
      have hno_step : ∀ s', ¬ g.Produces ((p ++ w₀ ++ q).map Symbol.terminal) s' := by
        intro s' hpr
        obtain ⟨r', _, hmem'⟩ := hpr.exists_nonterminal_input_mem
        exact terminal_not_mem_nonterminal (p ++ w₀ ++ q) r'.input hmem'
      have hs₂_eq_w : s₂ = w.map Symbol.terminal := by
        rcases Relation.ReflTransGen.cases_head hrest with heq | ⟨b, hstep, _⟩
        · exact heq
        · exact False.elim (hno_step b (hs₂_term ▸ hstep))
      have hw_eq : w = p ++ w₀ ++ q := symbol_map_terminal_inj (hs₂_eq_w.symm.trans hs₂_term)
      have hr_mem : ⟨A, w₀.map Symbol.terminal⟩ ∈ g.rules := by
        have : rule = ⟨A, w₀.map Symbol.terminal⟩ := by
          cases rule
          simp only [ContextFreeRule.mk.injEq]
          exact ⟨hinput, hout⟩
        exact this ▸ hrule
      exact ⟨0, w₀, hw_eq, LinDerives.term hr_mem⟩
    · have hs₂_lin : s₂ = (p ++ u).map Symbol.terminal ++ [Symbol.nonterminal B] ++
          (v ++ q).map Symbol.terminal := by
        rw [hs₂_eq, hout]
        simp [List.map_append, List.append_assoc]
      obtain ⟨k, w', hw_eq, hder⟩ := ih (p ++ u) (v ++ q) B hs₂_lin
      have hr_mem : ⟨A, u.map Symbol.terminal ++ [Symbol.nonterminal B] ++
          v.map Symbol.terminal⟩ ∈ g.rules := by
        have : rule = ⟨A, u.map Symbol.terminal ++ [Symbol.nonterminal B] ++
            v.map Symbol.terminal⟩ := by
          cases rule
          simp only [ContextFreeRule.mk.injEq]
          exact ⟨hinput, hout⟩
        exact this ▸ hrule
      refine ⟨k + 1, u ++ w' ++ v, ?_, LinDerives.step hr_mem hder⟩
      simpa [List.append_assoc] using hw_eq

/-- Membership in the language of any linear grammar is equivalent to existence of a
`LinDerives` derivation from `g.initial`. -/
theorem mem_language_iff_exists_linDerives {T : Type u} {g : ContextFreeGrammar T}
    (hlin : IsLinearGrammar g) (w : List T) :
    w ∈ g.language ↔ ∃ r : ℕ, LinDerives g r g.initial w := by
  rw [ContextFreeGrammar.mem_language_iff]
  constructor
  · intro hd
    obtain ⟨r, w', hw, hder⟩ := exists_linDerives_of_derives hlin hd [] [] g.initial (by simp)
    have hweq : w = w' := by simpa using hw
    subst hweq
    exact ⟨r, hder⟩
  · rintro ⟨r, hder⟩
    exact linDerives_to_derives hder

/-! ### Normalized `(m, n)`-Rated Linear Systems -/

/-- A normalized finite `(m, n)`-rated linear transition system over alphabet `T`:
every linear transition consumes `n` letters on the left and `m` letters on the right,
and every terminating production emits a word of length strictly less than `n + m`. -/
structure NormRatedSystem (T : Type u) (m n : ℕ) where
  /-- Finite state (nonterminal) type. -/
  N : Type u
  /-- Finiteness of `N`. -/
  instFintype : Fintype N
  /-- Initial nonterminal. -/
  start : N
  /-- Finite set of `(n, m)`-rated linear transitions `(A, u, B, v)`. -/
  linRules : Finset (N × List T × N × List T)
  /-- Finite set of short terminating rules `(A, w)`. -/
  termRules : Finset (N × List T)
  /-- Every linear transition has `|u| = n` and `|v| = m`. -/
  lin_len : ∀ r ∈ linRules, r.2.1.length = n ∧ r.2.2.2.length = m
  /-- Every terminating rule emits a word of length `< n + m`. -/
  term_len : ∀ r ∈ termRules, r.2.length < n + m

namespace NormRatedSystem

/-- Multi-cycle reachability in a `NormRatedSystem`: starting from `A`, consuming `u` on the
left and `v` on the right in `q` cycles reaches `B`. -/
inductive CycleDerives {T : Type u} {m n : ℕ}
    (S : NormRatedSystem T m n) : ℕ → S.N → List T → S.N → List T → Prop
  | zero (A : S.N) : CycleDerives S 0 A [] A []
  | succ {q : ℕ} {A B C : S.N} {u₁ v₁ u₂ v₂ : List T} :
      (A, u₁, B, v₁) ∈ S.linRules →
      CycleDerives S q B u₂ C v₂ →
      CycleDerives S (q + 1) A (u₁ ++ u₂) C (v₂ ++ v₁)

/-- A `q`-cycle derivation consumes `q * n` letters on the left and `q * m` on the right. -/
theorem CycleDerives.length_eq {T : Type u} {m n : ℕ}
    {S : NormRatedSystem T m n} {q : ℕ} {A B : S.N} {u v : List T}
    (h : S.CycleDerives q A u B v) : u.length = q * n ∧ v.length = q * m := by
  induction h with
  | zero => simp
  | succ hr _ ih =>
    obtain ⟨hu, hv⟩ := S.lin_len _ hr
    simp only [List.length_append, hu, hv, ih.1, ih.2]
    constructor <;> ring

/-- Appending one linear transition at the end of a `q`-cycle derivation. -/
theorem CycleDerives.snoc {T : Type u} {m n : ℕ}
    {S : NormRatedSystem T m n} {q : ℕ} {A B C : S.N} {u₁ v₁ u₂ v₂ : List T}
    (h : S.CycleDerives q A u₁ B v₁) (hr : (B, u₂, C, v₂) ∈ S.linRules) :
    S.CycleDerives (q + 1) A (u₁ ++ u₂) C (v₂ ++ v₁) := by
  induction h with
  | zero => simpa using CycleDerives.succ hr (CycleDerives.zero C)
  | succ hr₀ _ ih =>
    simpa [List.append_assoc] using CycleDerives.succ hr₀ (ih hr)

/-- Concatenating two multi-cycle derivations. -/
theorem CycleDerives.trans {T : Type u} {m n : ℕ}
    {S : NormRatedSystem T m n} {q₁ q₂ : ℕ} {A B C : S.N} {u₁ v₁ u₂ v₂ : List T}
    (h₁ : S.CycleDerives q₁ A u₁ B v₁) (h₂ : S.CycleDerives q₂ B u₂ C v₂) :
    S.CycleDerives (q₁ + q₂) A (u₁ ++ u₂) C (v₂ ++ v₁) := by
  induction h₁ with
  | zero => simpa using h₂
  | succ hr₀ _ ih =>
    simpa [Nat.succ_add, List.append_assoc] using CycleDerives.succ hr₀ (ih h₂)

/-- Language generated by a `NormRatedSystem`. -/
def language {T : Type u} {m n : ℕ} (S : NormRatedSystem T m n) : Language T :=
  { w : List T | ∃ (q : ℕ) (B : S.N) (u mid v : List T),
      w = u ++ mid ++ v ∧ S.CycleDerives q S.start u B v ∧ (B, mid) ∈ S.termRules }

/-- Membership characterization for `NormRatedSystem.language`. -/
theorem mem_language_iff {T : Type u} {m n : ℕ} (S : NormRatedSystem T m n) (w : List T) :
    w ∈ S.language ↔ ∃ (q : ℕ) (B : S.N) (u mid v : List T),
      w = u ++ mid ++ v ∧ S.CycleDerives q S.start u B v ∧ (B, mid) ∈ S.termRules := by
  rfl

end NormRatedSystem

/-! ### Constructing a `NormRatedSystem T m n` from a `(d * m, d * n)`-Rated Linear Grammar -/

section Normalize

variable {T : Type u}

private noncomputable def origNTSet (g : ContextFreeGrammar T) : Finset g.NT := by
  classical
  exact insert g.initial (g.rules.biUnion fun r ↦
    insert r.input (r.output.toFinset.biUnion fun sym ↦
      match sym with
      | Symbol.terminal _ => ∅
      | Symbol.nonterminal B => {B}))

private theorem initial_mem_origNTSet (g : ContextFreeGrammar T) :
    g.initial ∈ origNTSet g := by
  classical
  exact Finset.mem_insert_self _ _

private theorem input_mem_origNTSet {g : ContextFreeGrammar T} {r : ContextFreeRule T g.NT}
    (hr : r ∈ g.rules) : r.input ∈ origNTSet g := by
  classical
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_insert_self _ _⟩)

private theorem nonterminal_mem_origNTSet {g : ContextFreeGrammar T} {r : ContextFreeRule T g.NT}
    (hr : r ∈ g.rules) {B : g.NT} (hB : Symbol.nonterminal B ∈ r.output) : B ∈ origNTSet g := by
  classical
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨r, hr,
    Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨Symbol.nonterminal B, List.mem_toFinset.mpr hB, Finset.mem_singleton_self B⟩)⟩)

private def IsLinRule {g : ContextFreeGrammar T} (m' n' : ℕ) (r : ContextFreeRule T g.NT) : Prop :=
  ∃ (u v : List T) (B : g.NT), u.length = n' ∧ v.length = m' ∧
    r.output = u.map Symbol.terminal ++ [Symbol.nonterminal B] ++ v.map Symbol.terminal

private noncomputable def termWordOf {g : ContextFreeGrammar T}
    (r : ContextFreeRule T g.NT) : List T := by
  classical
  exact if h : ∃ w : List T, r.output = w.map Symbol.terminal then h.choose else []

private theorem termWordOf_spec {g : ContextFreeGrammar T} {m' n' : ℕ}
    (hg : IsRatedLinearGrammar m' n' g) {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules)
    (hnl : ¬ IsLinRule m' n' r) :
    r.output = (termWordOf r).map Symbol.terminal := by
  classical
  rcases (isRatedLinearGrammar_iff.mp hg).2 r hr with hw | hl
  · dsimp only [termWordOf]
    split_ifs
    exact hw.choose_spec
  · exact False.elim (hnl hl)

private noncomputable def maxChainLen (g : ContextFreeGrammar T) (d m n : ℕ) : ℕ :=
  max d (g.rules.sup fun r ↦ (termWordOf r).length / (n + m) + 1)

private abbrev NormState (g : ContextFreeGrammar T) (d m n : ℕ) : Type u :=
  ULift { A : g.NT // A ∈ origNTSet g } ⊕
    ({ r : ContextFreeRule T g.NT // r ∈ g.rules } × Fin (maxChainLen g d m n + 1))

private theorem linRule_nonterminal_mem_origNTSet {g : ContextFreeGrammar T} {m' n' : ℕ}
    {r : { r : ContextFreeRule T g.NT // r ∈ g.rules }} (hl : IsLinRule m' n' r.1) :
    hl.choose_spec.choose_spec.choose ∈ origNTSet g := by
  refine nonterminal_mem_origNTSet r.2 ?_
  exact Eq.mpr
    (congrArg (Symbol.nonterminal hl.choose_spec.choose_spec.choose ∈ ·)
      hl.choose_spec.choose_spec.choose_spec.2.2)
    (by simp)

private theorem cfgRule_eq_mk {g : ContextFreeGrammar T} (r : ContextFreeRule T g.NT)
    {out : List (Symbol T g.NT)} (h : r.output = out) : r = ⟨r.input, out⟩ := by
  cases r
  simp only [ContextFreeRule.mk.injEq, true_and]
  exact h

private noncomputable def normRuleLin (g : ContextFreeGrammar T) (d m n : ℕ)
    (r : { r : ContextFreeRule T g.NT // r ∈ g.rules }) :
    Finset (NormState g d m n × List T × NormState g d m n × List T) := by
  classical
  let M := maxChainLen g d m n
  exact
    if hl : IsLinRule (d * m) (d * n) r.1 then
      let u := hl.choose
      let v := hl.choose_spec.choose
      let B := hl.choose_spec.choose_spec.choose
      have hB : B ∈ origNTSet g := linRule_nonterminal_mem_origNTSet hl
      have hdM : d ≤ M := le_max_left _ _
      Finset.univ.image fun i : Fin d ↦
        let src : NormState g d m n :=
          if i.val = 0 then Sum.inl (ULift.up ⟨r.1.input, input_mem_origNTSet r.2⟩)
          else Sum.inr (r, ⟨i.val, by omega⟩)
        let dst : NormState g d m n :=
          if i.val + 1 < d then Sum.inr (r, ⟨i.val + 1, by omega⟩)
          else Sum.inl (ULift.up ⟨B, hB⟩)
        (src, (u.drop (i.val * n)).take n, dst, (v.drop ((d - 1 - i.val) * m)).take m)
    else
      let w := termWordOf r.1
      let q := w.length / (n + m)
      have hqM : q + 1 ≤ M := le_trans (Finset.le_sup (f := fun r ↦
        (termWordOf r).length / (n + m) + 1) r.2) (le_max_right _ _)
      Finset.univ.image fun i : Fin q ↦
        let src : NormState g d m n :=
          if i.val = 0 then Sum.inl (ULift.up ⟨r.1.input, input_mem_origNTSet r.2⟩)
          else Sum.inr (r, ⟨i.val, by omega⟩)
        let dst : NormState g d m n := Sum.inr (r, ⟨i.val + 1, by omega⟩)
        (src, (w.drop (i.val * n)).take n, dst, (w.drop (w.length - (i.val + 1) * m)).take m)

private noncomputable def normRuleTerm (g : ContextFreeGrammar T) (d m n : ℕ)
    (r : { r : ContextFreeRule T g.NT // r ∈ g.rules }) :
    Finset (NormState g d m n × List T) := by
  classical
  let M := maxChainLen g d m n
  exact
    if IsLinRule (d * m) (d * n) r.1 then ∅
    else
      let w := termWordOf r.1
      let q := w.length / (n + m)
      have hqM : q + 1 ≤ M := le_trans (Finset.le_sup (f := fun r ↦
        (termWordOf r).length / (n + m) + 1) r.2) (le_max_right _ _)
      let finalN : NormState g d m n :=
        if q = 0 then Sum.inl (ULift.up ⟨r.1.input, input_mem_origNTSet r.2⟩)
        else Sum.inr (r, ⟨q, by omega⟩)
      {(finalN, (w.drop (q * n)).take (w.length - q * (n + m)))}

private lemma linRule_unique_parts {g : ContextFreeGrammar T} {u₁ v₁ u₂ v₂ : List T}
    {B₁ B₂ : g.NT}
    (h : u₁.map Symbol.terminal ++ [Symbol.nonterminal B₁] ++ v₁.map Symbol.terminal =
      u₂.map Symbol.terminal ++ [Symbol.nonterminal B₂] ++ v₂.map Symbol.terminal) :
    u₁ = u₂ ∧ v₁ = v₂ ∧ B₁ = B₂ := by
  have hlen : u₁.length = u₂.length := by
    by_contra hne
    by_cases hlt : u₁.length < u₂.length
    · have hget := congrArg (fun l ↦ l[u₁.length]?) h
      have h1 : (u₁.map (Symbol.terminal (N := g.NT)) ++ [Symbol.nonterminal B₁] ++
          v₁.map Symbol.terminal)[u₁.length]? = some (Symbol.nonterminal B₁) := by
        rw [List.append_assoc, List.getElem?_append_right (by simp)]
        simp
      have h2 : (u₂.map (Symbol.terminal (N := g.NT)) ++ [Symbol.nonterminal B₂] ++
          v₂.map Symbol.terminal)[u₁.length]? = some (Symbol.terminal u₂[u₁.length]) := by
        rw [List.append_assoc, List.getElem?_append_left (by simp; omega),
          List.getElem?_map, List.getElem?_eq_getElem hlt]
        rfl
      rw [h1, h2] at hget
      simp at hget
    · have hgt : u₂.length < u₁.length := by omega
      have hget := congrArg (fun l ↦ l[u₂.length]?) h
      have h1 : (u₁.map (Symbol.terminal (N := g.NT)) ++ [Symbol.nonterminal B₁] ++
          v₁.map Symbol.terminal)[u₂.length]? = some (Symbol.terminal u₁[u₂.length]) := by
        rw [List.append_assoc, List.getElem?_append_left (by simp; omega),
          List.getElem?_map, List.getElem?_eq_getElem hgt]
        rfl
      have h2 : (u₂.map (Symbol.terminal (N := g.NT)) ++ [Symbol.nonterminal B₂] ++
          v₂.map Symbol.terminal)[u₂.length]? = some (Symbol.nonterminal B₂) := by
        rw [List.append_assoc, List.getElem?_append_right (by simp)]
        simp
      rw [h1, h2] at hget
      simp at hget
  have h' : u₁.map Symbol.terminal ++ ([Symbol.nonterminal B₁] ++ v₁.map Symbol.terminal) =
      u₂.map Symbol.terminal ++ ([Symbol.nonterminal B₂] ++ v₂.map Symbol.terminal) := by
    simpa [List.append_assoc] using h
  rcases List.append_inj h' (by simp [hlen]) with ⟨hu, htail⟩
  rcases List.cons.inj htail with ⟨hB, hv⟩
  exact ⟨symbol_map_terminal_inj hu, symbol_map_terminal_inj hv, Symbol.nonterminal.inj hB⟩

/-- Any `(d * m, d * n)`-rated linear grammar (`d > 0`, `n ≠ 0`) generates the exact same
language as a finite normalized `(m, n)`-rated system (`NormRatedSystem T m n`). -/
theorem exists_normRatedSystem_of_ratedLinear {m n d : ℕ}
    (hn : n ≠ 0) (hd_pos : 0 < d) {g : ContextFreeGrammar T}
    (hg : IsRatedLinearGrammar (d * m) (d * n) g) :
    ∃ S : NormRatedSystem T m n, S.language = g.language := by
  classical
  have hlin_g : IsLinearGrammar g := hg.isLinearGrammar
  have hnm_pos : 0 < n + m := by omega
  let M := maxChainLen g d m n
  let allLin : Finset (NormState g d m n × List T × NormState g d m n × List T) :=
    Finset.univ.biUnion (normRuleLin g d m n)
  let allTerm : Finset (NormState g d m n × List T) :=
    Finset.univ.biUnion (normRuleTerm g d m n)
  have hlin_len : ∀ x ∈ allLin, x.2.1.length = n ∧ x.2.2.2.length = m := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨r, _, hxr⟩ := hx
    dsimp only [normRuleLin] at hxr
    split_ifs at hxr with hl
    · rw [Finset.mem_image] at hxr
      obtain ⟨i, _, rfl⟩ := hxr
      obtain ⟨hu_len, hv_len, _⟩ := hl.choose_spec.choose_spec.choose_spec
      dsimp only
      have h1 : i.val * n + n ≤ d * n := by
        have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt i.isLt)
        simpa [Nat.succ_mul] using this
      have h2 : (d - 1 - i.val) * m + m ≤ d * m := by
        have hle : d - 1 - i.val + 1 ≤ d := by omega
        have := Nat.mul_le_mul_right m hle
        simpa [Nat.succ_mul] using this
      exact ⟨by rw [List.length_take, List.length_drop, hu_len]; omega,
        by rw [List.length_take, List.length_drop, hv_len]; omega⟩
    · rw [Finset.mem_image] at hxr
      obtain ⟨i, _, rfl⟩ := hxr
      dsimp only
      let w := termWordOf r.1
      let q := w.length / (n + m)
      have hi_lt : i.val < q := i.isLt
      have hq_le : q * (n + m) ≤ w.length := Nat.div_mul_le_self w.length (n + m)
      have hi1 : (i.val + 1) * n ≤ q * n := Nat.mul_le_mul_right n hi_lt
      have hi2 : (i.val + 1) * m ≤ q * m := Nat.mul_le_mul_right m hi_lt
      have hmul : q * (n + m) = q * n + q * m := Nat.mul_add q n m
      have hstep_n : i.val * n + n = (i.val + 1) * n := by ring
      have hstep_m : (i.val + 1) * m = i.val * m + m := by ring
      change (List.take n (List.drop (i.val * n) w)).length = n ∧
        (List.take m (List.drop (w.length - (i.val + 1) * m) w)).length = m
      exact ⟨by rw [List.length_take, List.length_drop]; omega,
        by rw [List.length_take, List.length_drop]; omega⟩
  have hterm_len : ∀ x ∈ allTerm, x.2.length < n + m := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨r, _, hxr⟩ := hx
    dsimp only [normRuleTerm] at hxr
    by_cases hl : IsLinRule (d * m) (d * n) r.1
    · simp only [hl, ↓reduceIte, Finset.notMem_empty] at hxr
    · simp only [hl, ↓reduceIte, Finset.mem_singleton] at hxr
      subst hxr
      dsimp only
      let w := termWordOf r.1
      let q := w.length / (n + m)
      have hdiv : (n + m) * q + w.length % (n + m) = w.length := Nat.div_add_mod w.length (n + m)
      have hcomm : (n + m) * q = q * (n + m) := Nat.mul_comm _ _
      have hlt : w.length % (n + m) < n + m := Nat.mod_lt _ hnm_pos
      change ((w.drop (q * n)).take (w.length - q * (n + m))).length < n + m
      calc ((w.drop (q * n)).take (w.length - q * (n + m))).length
          ≤ w.length - q * (n + m) := List.length_take_le _ _
        _ < n + m := by omega
  let S : NormRatedSystem T m n :=
    { N := NormState g d m n
      instFintype := inferInstance
      start := Sum.inl (ULift.up ⟨g.initial, initial_mem_origNTSet g⟩)
      linRules := allLin
      termRules := allTerm
      lin_len := hlin_len
      term_len := hterm_len }
  -- Step 1: every linear rule of `g` chains into a `d`-cycle derivation in `S`.
  have hlin_chain : ∀ (r : { r : ContextFreeRule T g.NT // r ∈ g.rules })
      (hl : IsLinRule (d * m) (d * n) r.1),
      let u := hl.choose
      let v := hl.choose_spec.choose
      let B := hl.choose_spec.choose_spec.choose
      have hB : B ∈ origNTSet g := linRule_nonterminal_mem_origNTSet hl
      S.CycleDerives d (Sum.inl (ULift.up ⟨r.1.input, input_mem_origNTSet r.2⟩)) u
        (Sum.inl (ULift.up ⟨B, hB⟩)) v := by
    intro r hl
    dsimp only
    let u := hl.choose
    let v := hl.choose_spec.choose
    let B := hl.choose_spec.choose_spec.choose
    have hB : B ∈ origNTSet g := linRule_nonterminal_mem_origNTSet hl
    have hu_len : u.length = d * n := hl.choose_spec.choose_spec.choose_spec.1
    have hv_len : v.length = d * m := hl.choose_spec.choose_spec.choose_spec.2.1
    have hdM : d ≤ M := le_max_left _ _
    have hstep : ∀ (i : Fin d),
        ((if i.val = 0 then Sum.inl (ULift.up ⟨r.1.input, input_mem_origNTSet r.2⟩)
          else Sum.inr (r, ⟨i.val, by omega⟩)),
         (u.drop (i.val * n)).take n,
         (if i.val + 1 < d then Sum.inr (r, ⟨i.val + 1, by omega⟩)
          else Sum.inl (ULift.up ⟨B, hB⟩)),
         (v.drop ((d - 1 - i.val) * m)).take m) ∈ S.linRules := by
      intro i
      refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, ?_⟩
      dsimp only [normRuleLin]
      simp only [hl, ↓reduceDIte]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    have hpref : ∀ (k : ℕ) (hk : k ≤ d),
        S.CycleDerives k (Sum.inl (ULift.up ⟨r.1.input, input_mem_origNTSet r.2⟩))
          (u.take (k * n))
          (if k = 0 then Sum.inl (ULift.up ⟨r.1.input, input_mem_origNTSet r.2⟩)
           else if k < d then Sum.inr (r, ⟨k, by omega⟩)
           else Sum.inl (ULift.up ⟨B, hB⟩))
          (v.drop ((d - k) * m)) := by
      intro k
      induction k with
      | zero =>
        intro _
        simp only [Nat.zero_mul, List.take_zero, Nat.sub_zero, ↓reduceIte]
        rw [List.drop_eq_nil_of_le (by omega)]
        exact NormRatedSystem.CycleDerives.zero _
      | succ k ih =>
        intro hk
        have hk_lt : k < d := by omega
        have hprev := ih (Nat.le_of_lt hk_lt)
        have hst := hstep ⟨k, hk_lt⟩
        have hsrc_eq :
            ((if k = 0 then Sum.inl (ULift.up ⟨r.1.input, input_mem_origNTSet r.2⟩)
              else if k < d then Sum.inr (r, ⟨k, by omega⟩)
              else Sum.inl (ULift.up ⟨B, hB⟩)) : NormState g d m n) =
            (if k = 0 then Sum.inl (ULift.up ⟨r.1.input, input_mem_origNTSet r.2⟩)
             else Sum.inr (r, ⟨k, by omega⟩)) := by
          split_ifs <;> rfl
        rw [hsrc_eq] at hprev
        have hsnoc := hprev.snoc hst
        have hu_cat : u.take (k * n) ++ (u.drop (k * n)).take n = u.take ((k + 1) * n) := by
          have : (k + 1) * n = k * n + n := by ring
          rw [this, ← List.take_append_drop (k * n) (u.take (k * n + n)),
            List.take_take, Nat.min_eq_left (by omega), List.drop_take]
          congr 2
          omega
        have hv_cat : (v.drop ((d - 1 - k) * m)).take m ++ v.drop ((d - k) * m) =
            v.drop ((d - (k + 1)) * m) := by
          have h1 : d - 1 - k = d - (k + 1) := by omega
          have h2 : (d - k) * m = (d - (k + 1)) * m + m := by
            have : d - k = (d - (k + 1)) + 1 := by omega
            rw [this, Nat.add_mul, Nat.one_mul]
          rw [h1, h2, ← List.drop_drop, List.take_append_drop]
        rw [hu_cat, hv_cat] at hsnoc
        simpa [Nat.succ_ne_zero] using hsnoc
    have hfull := hpref d le_rfl
    have hd_ne : d ≠ 0 := by omega
    have hlt_false : ¬ d < d := Nat.lt_irrefl d
    simp only [hd_ne, hlt_false, ↓reduceIte, Nat.sub_self, Nat.zero_mul, List.drop_zero] at hfull
    rwa [List.take_of_length_le (by omega)] at hfull
  -- Step 2: every terminating rule of `g` chains into a derivation in `S`.
  have hterm_chain : ∀ (r : { r : ContextFreeRule T g.NT // r ∈ g.rules })
      (hnl : ¬ IsLinRule (d * m) (d * n) r.1),
      let w := termWordOf r.1
      let q := w.length / (n + m)
      ∃ (B : S.N) (u mid v : List T),
        w = u ++ mid ++ v ∧
        S.CycleDerives q (Sum.inl (ULift.up ⟨r.1.input, input_mem_origNTSet r.2⟩)) u B v ∧
        (B, mid) ∈ S.termRules := by
    intro r hnl
    dsimp only
    let w := termWordOf r.1
    let q := w.length / (n + m)
    have hqM : q + 1 ≤ M := le_trans (Finset.le_sup (f := fun r ↦
      (termWordOf r).length / (n + m) + 1) r.2) (le_max_right _ _)
    have hstep : ∀ (i : Fin q),
        ((if i.val = 0 then Sum.inl (ULift.up ⟨r.1.input, input_mem_origNTSet r.2⟩)
          else Sum.inr (r, ⟨i.val, by omega⟩)),
         (w.drop (i.val * n)).take n,
         Sum.inr (r, ⟨i.val + 1, by omega⟩),
         (w.drop (w.length - (i.val + 1) * m)).take m) ∈ S.linRules := by
      intro i
      refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, ?_⟩
      dsimp only [normRuleLin]
      simp only [hnl, ↓reduceDIte]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    have hpref : ∀ (k : ℕ) (hk : k ≤ q),
        S.CycleDerives k (Sum.inl (ULift.up ⟨r.1.input, input_mem_origNTSet r.2⟩))
          (w.take (k * n))
          (if k = 0 then Sum.inl (ULift.up ⟨r.1.input, input_mem_origNTSet r.2⟩)
           else Sum.inr (r, ⟨k, by omega⟩))
          (w.drop (w.length - k * m)) := by
      intro k
      induction k with
      | zero =>
        intro _
        simp only [Nat.zero_mul, List.take_zero, Nat.sub_zero, ↓reduceIte]
        rw [List.drop_eq_nil_of_le le_rfl]
        exact NormRatedSystem.CycleDerives.zero _
      | succ k ih =>
        intro hk
        have hk_lt : k < q := by omega
        have hprev := ih (Nat.le_of_lt hk_lt)
        have hsnoc := hprev.snoc (hstep ⟨k, hk_lt⟩)
        have hu_cat : w.take (k * n) ++ (w.drop (k * n)).take n = w.take ((k + 1) * n) := by
          have : (k + 1) * n = k * n + n := by ring
          rw [this, ← List.take_append_drop (k * n) (w.take (k * n + n)),
            List.take_take, Nat.min_eq_left (by omega), List.drop_take]
          congr 2
          omega
        have hq_le : q * (n + m) ≤ w.length := Nat.div_mul_le_self w.length (n + m)
        have hkm_le : (k + 1) * m ≤ w.length := by
          have h1 : (k + 1) * m ≤ q * m := Nat.mul_le_mul_right m hk
          have h2 : q * (n + m) = q * n + q * m := Nat.mul_add q n m
          omega
        have hv_cat : (w.drop (w.length - (k + 1) * m)).take m ++ w.drop (w.length - k * m) =
            w.drop (w.length - (k + 1) * m) := by
          have h1 : w.length - k * m = (w.length - (k + 1) * m) + m := by
            have : (k + 1) * m = k * m + m := by ring
            omega
          rw [h1, ← List.drop_drop, List.take_append_drop]
        rw [hu_cat, hv_cat] at hsnoc
        simpa [Nat.succ_ne_zero] using hsnoc
    let finalN : S.N :=
      if q = 0 then Sum.inl (ULift.up ⟨r.1.input, input_mem_origNTSet r.2⟩)
      else Sum.inr (r, ⟨q, by omega⟩)
    have hterm_mem : (finalN, (w.drop (q * n)).take (w.length - q * (n + m))) ∈ S.termRules := by
      refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, ?_⟩
      dsimp only [normRuleTerm]
      simp only [hnl, ↓reduceIte]
      exact Finset.mem_singleton_self _
    have hq_le : q * (n + m) ≤ w.length := Nat.div_mul_le_self w.length (n + m)
    have hmul : q * (n + m) = q * n + q * m := Nat.mul_add q n m
    have hw_split : w = w.take (q * n) ++ (w.drop (q * n)).take (w.length - q * (n + m)) ++
        w.drop (w.length - q * m) := by
      have h1 : w.length - q * m = q * n + (w.length - q * (n + m)) := by omega
      have h2 : (w.drop (q * n)).take (w.length - q * (n + m)) ++
          w.drop (w.length - q * m) = w.drop (q * n) := by
        rw [h1, ← List.drop_drop, List.take_append_drop]
      rw [List.append_assoc, h2, List.take_append_drop]
    exact ⟨finalN, w.take (q * n), (w.drop (q * n)).take (w.length - q * (n + m)),
      w.drop (w.length - q * m), hw_split, hpref q le_rfl, hterm_mem⟩
  -- Step 3: soundness — every derivation in `S` projects back to `LinDerives g`.
  have hsound : ∀ (k : ℕ) (A : S.N) (u mid v : List T) (B : S.N),
      S.CycleDerives k A u B v → (B, mid) ∈ S.termRules →
      (match A with
       | Sum.inl A₀ => ∃ r, LinDerives g r A₀.down.1 (u ++ mid ++ v)
       | Sum.inr (r, i) =>
           if hl : IsLinRule (d * m) (d * n) r.1 then
             i.val < d ∧
             ∃ (r' : ℕ) (w' : List T),
               u ++ mid ++ v = (hl.choose.drop (i.val * n)) ++ w' ++
                 (hl.choose_spec.choose.take ((d - i.val) * m)) ∧
               LinDerives g r' hl.choose_spec.choose_spec.choose w'
           else
             let w := termWordOf r.1
             let q := w.length / (n + m)
             i.val ≤ q ∧
             u ++ mid ++ v = (w.drop (i.val * n)).take (w.length - i.val * (n + m))) := by
    intro k
    induction k with
    | zero =>
      intro A u mid v B hder hterm
      cases hder
      rw [Finset.mem_biUnion] at hterm
      obtain ⟨r, _, htr⟩ := hterm
      dsimp only [normRuleTerm] at htr
      by_cases hl : IsLinRule (d * m) (d * n) r.1
      · simp only [hl, ↓reduceIte, Finset.notMem_empty] at htr
      · simp only [hl, ↓reduceIte, Finset.mem_singleton] at htr
        rcases Prod.mk.inj htr with ⟨hAeq, hmid⟩
        subst hmid
        let w := termWordOf r.1
        let q := w.length / (n + m)
        by_cases hq0 : q = 0
        · dsimp only [q, w] at hq0
          simp only [hq0, ↓reduceIte] at hAeq
          subst hAeq
          have hw_eq : ((termWordOf r.1).drop (((termWordOf r.1).length / (n + m)) * n)).take
              ((termWordOf r.1).length - ((termWordOf r.1).length / (n + m)) * (n + m)) = w := by
            simp [w, hq0]
          have hr_eq : ⟨r.1.input, w.map Symbol.terminal⟩ ∈ g.rules :=
            cfgRule_eq_mk r.1 (termWordOf_spec hg r.2 hl) ▸ r.2
          refine ⟨0, ?_⟩
          simpa [hw_eq] using LinDerives.term hr_eq
        · dsimp only [q, w] at hq0
          simp only [hq0, ↓reduceIte] at hAeq
          subst hAeq
          dsimp only
          simp only [hl, ↓reduceDIte]
          exact ⟨le_rfl, by simp⟩
    | succ k ih =>
      intro A u mid v B hder hterm
      cases hder with
      | @succ _ _ C _ u₁ v₁ u₂ v₂ hstep hrest =>
        have hih := ih C u₂ mid v₂ B hrest hterm
        rw [Finset.mem_biUnion] at hstep
        obtain ⟨r, _, hsr⟩ := hstep
        dsimp only [normRuleLin] at hsr
        by_cases hl : IsLinRule (d * m) (d * n) r.1
        · simp only [hl, ↓reduceDIte, Finset.mem_image] at hsr
          obtain ⟨i, _, heq⟩ := hsr
          rcases Prod.mk.inj heq with ⟨hA, heq2⟩
          rcases Prod.mk.inj heq2 with ⟨hu₁, heq3⟩
          rcases Prod.mk.inj heq3 with ⟨hC, hv₁⟩
          subst hu₁ hv₁
          let u₀ := hl.choose
          let v₀ := hl.choose_spec.choose
          let B₀ := hl.choose_spec.choose_spec.choose
          have hu₀_len : u₀.length = d * n := hl.choose_spec.choose_spec.choose_spec.1
          have hv₀_len : v₀.length = d * m := hl.choose_spec.choose_spec.choose_spec.2.1
          have hout : r.1.output =
              u₀.map Symbol.terminal ++ [Symbol.nonterminal B₀] ++ v₀.map Symbol.terminal :=
            hl.choose_spec.choose_spec.choose_spec.2.2
          have hcat : (u₀.drop (i.val * n)).take n ++ (u₂ ++ mid ++ v₂) ++
              (v₀.drop ((d - 1 - i.val) * m)).take m =
              (u₀.drop (i.val * n)).take n ++ u₂ ++ mid ++ (v₂ ++
                (v₀.drop ((d - 1 - i.val) * m)).take m) := by
            simp [List.append_assoc]
          have hCbody : ∃ (r' : ℕ) (w' : List T),
              (u₀.drop (i.val * n)).take n ++ (u₂ ++ mid ++ v₂) ++
                (v₀.drop ((d - 1 - i.val) * m)).take m =
              (u₀.drop (i.val * n)) ++ w' ++ (v₀.take ((d - i.val) * m)) ∧
              LinDerives g r' B₀ w' := by
            by_cases hi1 : i.val + 1 < d
            · simp only [hi1, ↓reduceIte] at hC
              subst hC
              dsimp only at hih
              simp only [hl, ↓reduceDIte] at hih
              obtain ⟨_, r', w', hw', hder'⟩ := hih
              refine ⟨r', w', ?_, hder'⟩
              have hu_join : (u₀.drop (i.val * n)).take n ++ u₀.drop ((i.val + 1) * n) =
                  u₀.drop (i.val * n) := by
                have : (i.val + 1) * n = i.val * n + n := by ring
                rw [this, ← List.drop_drop, List.take_append_drop]
              have hv_join : v₀.take ((d - (i.val + 1)) * m) ++
                  (v₀.drop ((d - 1 - i.val) * m)).take m = v₀.take ((d - i.val) * m) := by
                have h1 : d - 1 - i.val = d - (i.val + 1) := by omega
                have h2 : (d - i.val) * m = (d - (i.val + 1)) * m + m := by
                  have : d - i.val = (d - (i.val + 1)) + 1 := by omega
                  rw [this, Nat.add_mul, Nat.one_mul]
                rw [h1, h2, ← List.take_append_drop ((d - (i.val + 1)) * m)
                  (v₀.take ((d - (i.val + 1)) * m + m)),
                  List.take_take, Nat.min_eq_left (by omega), List.drop_take]
                congr 2
                omega
              calc (u₀.drop (i.val * n)).take n ++ (u₂ ++ mid ++ v₂) ++
                    (v₀.drop ((d - 1 - i.val) * m)).take m
                  = (u₀.drop (i.val * n)).take n ++
                      (u₀.drop ((i.val + 1) * n) ++ w' ++ v₀.take ((d - (i.val + 1)) * m)) ++
                      (v₀.drop ((d - 1 - i.val) * m)).take m := by rw [hw']
                _ = ((u₀.drop (i.val * n)).take n ++ u₀.drop ((i.val + 1) * n)) ++ w' ++
                      (v₀.take ((d - (i.val + 1)) * m) ++
                        (v₀.drop ((d - 1 - i.val) * m)).take m) := by simp [List.append_assoc]
                _ = u₀.drop (i.val * n) ++ w' ++ v₀.take ((d - i.val) * m) := by
                      rw [hu_join, hv_join]
            · simp only [hi1, ↓reduceIte] at hC
              subst hC
              dsimp only at hih
              obtain ⟨r', hder'⟩ := hih
              have hi_last : i.val + 1 = d := by omega
              have hu_eq : (u₀.drop (i.val * n)).take n = u₀.drop (i.val * n) := by
                apply List.take_of_length_le
                rw [List.length_drop, hu₀_len]
                have hdn : d * n = i.val * n + n := by
                  have h1 : d * n = (i.val + 1) * n := congrArg (· * n) hi_last.symm
                  rw [h1]
                  ring
                omega
              have hv_eq : (v₀.drop ((d - 1 - i.val) * m)).take m = v₀.take ((d - i.val) * m) := by
                have h1 : d - 1 - i.val = 0 := by omega
                have h2 : d - i.val = 1 := by omega
                simp [h1, h2]
              refine ⟨r', u₂ ++ mid ++ v₂, ?_, hder'⟩
              rw [hu_eq, hv_eq]
          obtain ⟨r', w', hjoin, hder'⟩ := hCbody
          rw [hcat] at hjoin
          by_cases hi0 : i.val = 0
          · simp only [hi0, ↓reduceIte] at hA
            subst hA
            have hu_full : u₀.drop (i.val * n) = u₀ := by simp [hi0]
            have hv_full : v₀.take ((d - i.val) * m) = v₀ := by
              rw [hi0, Nat.sub_zero]
              exact List.take_of_length_le (by omega)
            have hjoin' : (u₀.drop (i.val * n)).take n ++ u₂ ++ mid ++
                (v₂ ++ (v₀.drop ((d - 1 - i.val) * m)).take m) = u₀ ++ w' ++ v₀ :=
              hjoin.trans (by rw [hu_full, hv_full])
            have hr_mem : ⟨r.1.input, u₀.map Symbol.terminal ++ [Symbol.nonterminal B₀] ++
                v₀.map Symbol.terminal⟩ ∈ g.rules := cfgRule_eq_mk r.1 hout ▸ r.2
            exact ⟨r' + 1, hjoin' ▸ LinDerives.step hr_mem hder'⟩
          · simp only [hi0, ↓reduceIte] at hA
            subst hA
            dsimp only
            simp only [hl, ↓reduceDIte]
            exact ⟨i.isLt, r', w', hjoin, hder'⟩
        · simp only [hl, ↓reduceDIte, Finset.mem_image] at hsr
          obtain ⟨i, _, heq⟩ := hsr
          rcases Prod.mk.inj heq with ⟨hA, heq2⟩
          rcases Prod.mk.inj heq2 with ⟨hu₁, heq3⟩
          rcases Prod.mk.inj heq3 with ⟨hC, hv₁⟩
          subst hu₁ hv₁ hC
          dsimp only at hih
          simp only [hl, ↓reduceDIte] at hih
          obtain ⟨_, hmid_eq⟩ := hih
          let w := termWordOf r.1
          let q := w.length / (n + m)
          have hi_lt : i.val < q := i.isLt
          have hq_le : q * (n + m) ≤ w.length := Nat.div_mul_le_self w.length (n + m)
          have hi1_le : (i.val + 1) * (n + m) ≤ w.length :=
            (Nat.mul_le_mul_right (n + m) hi_lt).trans hq_le
          have hmul_i : (i.val + 1) * (n + m) = i.val * (n + m) + n + m := by ring
          have hjoin : (w.drop (i.val * n)).take n ++ u₂ ++ mid ++
              (v₂ ++ (w.drop (w.length - (i.val + 1) * m)).take m) =
              (w.drop (i.val * n)).take (w.length - i.val * (n + m)) := by
            have hassoc : (w.drop (i.val * n)).take n ++ u₂ ++ mid ++
                (v₂ ++ (w.drop (w.length - (i.val + 1) * m)).take m) =
                (w.drop (i.val * n)).take n ++ (u₂ ++ mid ++ v₂) ++
                (w.drop (w.length - (i.val + 1) * m)).take m := by
              simp [List.append_assoc]
            rw [hassoc, hmid_eq]
            have h1 : (w.drop (i.val * n)).take n ++
                (w.drop ((i.val + 1) * n)).take (w.length - (i.val + 1) * (n + m)) =
                (w.drop (i.val * n)).take (w.length - (i.val + 1) * (n + m) + n) := by
              have hlen1 : (i.val + 1) * n = i.val * n + n := by ring
              rw [hlen1, ← List.drop_drop,
                ← List.take_append_drop n
                  ((w.drop (i.val * n)).take (w.length - (i.val + 1) * (n + m) + n)),
                List.take_take, Nat.min_eq_left (by omega), List.drop_take]
              congr 2
              omega
            rw [h1]
            have h2 : w.length - (i.val + 1) * m =
                i.val * n + (w.length - (i.val + 1) * (n + m) + n) := by
              have hA1 : (i.val + 1) * (n + m) = (i.val + 1) * n + (i.val + 1) * m := by ring
              have hA2 : (i.val + 1) * n = i.val * n + n := by ring
              omega
            have h3 : w.length - i.val * (n + m) =
                (w.length - (i.val + 1) * (n + m) + n) + m := by omega
            rw [h2, ← List.drop_drop, h3,
              ← List.take_append_drop (w.length - (i.val + 1) * (n + m) + n)
                ((w.drop (i.val * n)).take ((w.length - (i.val + 1) * (n + m) + n) + m)),
              List.take_take, Nat.min_eq_left (by omega), List.drop_take]
            congr 2
            omega
          by_cases hi0 : i.val = 0
          · simp only [hi0, ↓reduceIte] at hA
            subst hA
            have hw_eq : (w.drop (i.val * n)).take (w.length - i.val * (n + m)) = w := by
              simp [hi0]
            rw [hw_eq] at hjoin
            have hr_eq : ⟨r.1.input, w.map Symbol.terminal⟩ ∈ g.rules :=
              cfgRule_eq_mk r.1 (termWordOf_spec hg r.2 hl) ▸ r.2
            exact ⟨0, hjoin ▸ LinDerives.term hr_eq⟩
          · simp only [hi0, ↓reduceIte] at hA
            subst hA
            dsimp only
            simp only [hl, ↓reduceDIte]
            exact ⟨Nat.le_of_lt hi_lt, hjoin⟩
  -- Step 4: assemble `S.language = g.language`.
  refine ⟨S, ?_⟩
  ext w
  rw [NormRatedSystem.mem_language_iff, mem_language_iff_exists_linDerives hlin_g]
  constructor
  · rintro ⟨q, B, u, mid, v, rfl, hder, hterm⟩
    exact hsound q S.start u mid v B hder hterm
  · rintro ⟨r, hder⟩
    suffices ∀ {r : ℕ} {A : g.NT} (hA : A ∈ origNTSet g) {w : List T},
        LinDerives g r A w →
        ∃ (q : ℕ) (B : S.N) (u mid v : List T),
          w = u ++ mid ++ v ∧ S.CycleDerives q (Sum.inl (ULift.up ⟨A, hA⟩)) u B v ∧
          (B, mid) ∈ S.termRules from
      this (initial_mem_origNTSet g) hder
    intro r A hA w hd
    induction hd with
    | @term A w hr =>
      have hnl : ¬ IsLinRule (d * m) (d * n) ⟨A, w.map Symbol.terminal⟩ := by
        rintro ⟨u, v, B, _, _, hout⟩
        dsimp only at hout
        have hmem : Symbol.nonterminal B ∈ w.map (Symbol.terminal (N := g.NT)) := by
          rw [hout]; simp
        exact terminal_not_mem_nonterminal w B hmem
      have htw : termWordOf ⟨A, w.map Symbol.terminal⟩ = w := by
        have hspec := termWordOf_spec hg hr hnl
        exact (symbol_map_terminal_inj hspec).symm
      obtain ⟨B, u, mid, v, hw, hcy, htm⟩ :=
        hterm_chain ⟨⟨A, w.map Symbol.terminal⟩, hr⟩ hnl
      rw [htw] at hw
      exact ⟨_, B, u, mid, v, hw, hcy, htm⟩
    | @step r A B u w v hr hrest ih =>
      have hB : B ∈ origNTSet g := nonterminal_mem_origNTSet hr (by simp)
      obtain ⟨q, C, u₂, mid, v₂, hw_eq, hcy₂, htm⟩ := ih hB
      have hrate := (isRatedLinearGrammar_iff.mp hg).2 _ hr
      have hl : IsLinRule (d * m) (d * n)
          ⟨A, u.map Symbol.terminal ++ [Symbol.nonterminal B] ++ v.map Symbol.terminal⟩ := by
        rcases hrate with ⟨w₀, hw₀⟩ | ⟨u', v', B', hu', hv', hout⟩
        · exfalso
          have hmem : Symbol.nonterminal B ∈ w₀.map (Symbol.terminal (N := g.NT)) := by
            rw [← hw₀]; simp
          exact terminal_not_mem_nonterminal w₀ B hmem
        · exact ⟨u', v', B', hu', hv', hout⟩
      obtain ⟨hu_eq, hv_eq, hB_eq⟩ :=
        linRule_unique_parts hl.choose_spec.choose_spec.choose_spec.2.2.symm
      let rSub : { r : ContextFreeRule T g.NT // r ∈ g.rules } :=
        ⟨⟨A, u.map Symbol.terminal ++ [Symbol.nonterminal B] ++ v.map Symbol.terminal⟩, hr⟩
      have hcy₁ := hlin_chain rSub hl
      have hsub : (⟨hl.choose_spec.choose_spec.choose,
          linRule_nonterminal_mem_origNTSet (r := rSub) hl⟩ : { X : g.NT // X ∈ origNTSet g }) =
          ⟨B, hB⟩ := Subtype.ext hB_eq
      have hcy₁' : S.CycleDerives d (Sum.inl (ULift.up ⟨A, hA⟩)) u
          (Sum.inl (ULift.up ⟨B, hB⟩)) v := by
        dsimp only [rSub] at hcy₁ ⊢
        have hcast : ∀ {u' v' : List T} {Y' : S.N},
            S.CycleDerives d (Sum.inl (ULift.up ⟨A, hA⟩)) u' Y' v' →
            u' = u → Y' = Sum.inl (ULift.up ⟨B, hB⟩) → v' = v →
            S.CycleDerives d (Sum.inl (ULift.up ⟨A, hA⟩)) u (Sum.inl (ULift.up ⟨B, hB⟩)) v := by
          rintro _ _ _ h rfl rfl rfl
          exact h
        exact hcast hcy₁ hu_eq (congrArg (fun x ↦ Sum.inl (ULift.up x)) hsub) hv_eq
      refine ⟨d + q, C, u ++ u₂, mid, v₂ ++ v, ?_, hcy₁'.trans hcy₂, htm⟩
      rw [hw_eq]
      simp [List.append_assoc]

end Normalize

end Papers.arxiv_2507_15316

end

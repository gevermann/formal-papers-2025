module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Yuto Nakashima, Yutaro
   Yamaguchi, Shunsuke Inenaga, "LZBE: an LZ-style compressor supporting $O(\log n)$-time random
   access", arXiv:2506.20107, https://arxiv.org/abs/2506.20107. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Push

/-!
# Core Definitions for LZ-Start-End (LZSE / LZBE) Factorizations

This module defines the fundamental mathematical objects from Sections 2–3 of
Shibata, Nakashima, Yamaguchi, and Inenaga (*LZSE/LZBE: an LZ-style compressor supporting
$O(\log n)$-time random access*, `arXiv:2506.20107`, `main.tex:162-250`):

## Main definitions

* `SingleStringCFG`: acyclic single-string context-free grammar with one production rule per
  nonterminal, unique expansion `expand`, grammar size `size`, and smallest grammar size
  `minCFGSize`.
* `SLP`: straight-line program (Chomsky normal form single-string CFG).
* `LZSEFactor`, `LZSEFactorization`: LZ-Start-End factorizations where every copy factor refers to
  a contiguous range of strictly preceding factors, together with `factorStr`, `factorLen`,
  `expand`, `posL`, `posR`, `srcL`, `srcR`, `abs`, `rel`, `jump`, `restore`, `derivationEdge`, and
  `minLZSESize`.

## Main results

* `SingleStringCFG.toContextFreeGrammar_language`: the Mathlib `ContextFreeGrammar` induced by a
  `SingleStringCFG` generates the singleton language `{g.expand g.start}`.
* `LZSEFactorization.restore_rel_eq_getElem`: following the jump sequence from `rel p` restores the
  exact character `F.expand[p]`.
-/

public section

namespace Papers.arxiv_2506_20107

open Finset

private theorem flatMap_attach_eq {α β : Type*} (l : List α)
    (f : (x : {a : α // a ∈ l}) → List β) (g : α → List β)
    (h : ∀ x : {a : α // a ∈ l}, f x = g x.1) :
    l.attach.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.attach_cons, List.flatMap_cons, List.flatMap_map]
    rw [h ⟨a, List.mem_cons_self⟩]
    congr 1
    exact ih (fun x ↦ f ⟨x.1, List.mem_cons_of_mem a x.2⟩)
      (fun x ↦ h ⟨x.1, List.mem_cons_of_mem a x.2⟩)

/-! ## Single-string Context-Free Grammars and Straight-Line Programs -/

/-- An acyclic single-string context-free grammar (Section 2, `main.tex:173-176`): each nonterminal
has exactly one production rule and the dependency relation is well-founded (acyclic), so every
nonterminal expands to a unique string. -/
structure SingleStringCFG (α : Type*) where
  /-- Type of nonterminal symbols. -/
  NT : Type
  /-- Finiteness of the nonterminal set. -/
  [fintypeNT : Fintype NT]
  /-- Decidable equality on nonterminals. -/
  [decEqNT : DecidableEq NT]
  /-- Start symbol `S ∈ X`. -/
  start : NT
  /-- Unique production rule for each nonterminal. -/
  rule : NT → List (Symbol α NT)
  /-- Acyclicity: the dependency relation `Y` occurs in `rule X` is well-founded. -/
  acyclic : WellFounded (fun Y X : NT ↦ Symbol.nonterminal Y ∈ rule X)

attribute [scoped instance] SingleStringCFG.fintypeNT SingleStringCFG.decEqNT

namespace SingleStringCFG

variable {α : Type*}

/-- Unique string expansion `exp(X)` of a nonterminal `X` in an acyclic single-string CFG. -/
def expand (g : SingleStringCFG α) (X : g.NT) : List α :=
  g.acyclic.fix
    (fun A rec ↦
      (g.rule A).attach.flatMap fun x ↦
        match h : x.1 with
        | .terminal c => [c]
        | .nonterminal Y => rec Y (by rw [← h]; exact x.2))
    X

/-- Expansion of a sentential form `u : List (Symbol α g.NT)`. -/
def expandSymbols (g : SingleStringCFG α) (u : List (Symbol α g.NT)) : List α :=
  u.flatMap fun s ↦
    match s with
    | .terminal c => [c]
    | .nonterminal Y => g.expand Y

/-- Unfolding equation for `SingleStringCFG.expand`. -/
theorem expand_eq (g : SingleStringCFG α) (X : g.NT) :
    g.expand X = g.expandSymbols (g.rule X) := by
  conv_lhs => rw [expand, WellFounded.fix_eq]
  rw [expandSymbols]
  refine flatMap_attach_eq (g.rule X) _ _ fun ⟨s, hs⟩ ↦ ?_
  cases s <;> rfl

@[simp] theorem expandSymbols_nil (g : SingleStringCFG α) :
    g.expandSymbols [] = [] := by
  simp only [expandSymbols, List.flatMap_nil]

@[simp] theorem expandSymbols_cons_terminal (g : SingleStringCFG α) (c : α)
    (u : List (Symbol α g.NT)) :
    g.expandSymbols (.terminal c :: u) = c :: g.expandSymbols u := by
  simp only [expandSymbols, List.flatMap_cons, List.singleton_append]

@[simp] theorem expandSymbols_cons_nonterminal (g : SingleStringCFG α) (Y : g.NT)
    (u : List (Symbol α g.NT)) :
    g.expandSymbols (.nonterminal Y :: u) = g.expand Y ++ g.expandSymbols u := by
  simp only [expandSymbols, List.flatMap_cons]

@[simp] theorem expandSymbols_append (g : SingleStringCFG α)
    (u v : List (Symbol α g.NT)) :
    g.expandSymbols (u ++ v) = g.expandSymbols u ++ g.expandSymbols v := by
  simp only [expandSymbols, List.flatMap_append]

/-- Grammar size: total number of symbols on the right-hand sides of all production rules
(`main.tex:175`). -/
def size (g : SingleStringCFG α) : ℕ :=
  ∑ X : g.NT, (g.rule X).length

theorem size_eq_sum (g : SingleStringCFG α) : g.size = ∑ X : g.NT, (g.rule X).length := by
  rfl

/-- Convert a `SingleStringCFG` to a Mathlib `ContextFreeGrammar`. -/
noncomputable abbrev toContextFreeGrammar (g : SingleStringCFG α) :
    ContextFreeGrammar α := by
  classical
  exact
    { NT := g.NT
      initial := g.start
      rules := Finset.univ.image (fun X : g.NT ↦ ⟨X, g.rule X⟩) }

private theorem mem_toContextFreeGrammar_rules (g : SingleStringCFG α)
    (r : ContextFreeRule α g.NT) :
    r ∈ g.toContextFreeGrammar.rules ↔
      ∃ X : g.NT, (⟨X, g.rule X⟩ : ContextFreeRule α g.NT) = r := by
  classical
  change r ∈ Finset.univ.image (fun X : g.NT ↦ (⟨X, g.rule X⟩ : ContextFreeRule α g.NT)) ↔ _
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

private theorem derives_expandSymbols (g : SingleStringCFG α) :
    ∀ X : g.NT, g.toContextFreeGrammar.Derives [.nonterminal X]
      ((g.expand X).map Symbol.terminal) := by
  intro X
  refine WellFounded.induction (C := fun A : g.NT ↦
    g.toContextFreeGrammar.Derives [.nonterminal A] ((g.expand A).map Symbol.terminal))
    g.acyclic X ?_
  intro A ih
  rw [expand_eq]
  have hprod : g.toContextFreeGrammar.Produces [.nonterminal A] (g.rule A) := by
    refine ⟨⟨A, g.rule A⟩, ?_, ContextFreeRule.Rewrites.input_output⟩
    exact (mem_toContextFreeGrammar_rules g ⟨A, g.rule A⟩).mpr ⟨A, rfl⟩
  refine hprod.trans_derives ?_
  suffices h : ∀ u : List (Symbol α g.NT),
      (∀ Y, Symbol.nonterminal Y ∈ u →
        g.toContextFreeGrammar.Derives [.nonterminal Y] ((g.expand Y).map Symbol.terminal)) →
      g.toContextFreeGrammar.Derives u ((g.expandSymbols u).map Symbol.terminal) from
    h (g.rule A) ih
  intro u hu
  induction u with
  | nil =>
    simp only [expandSymbols_nil, List.map_nil]
    exact ContextFreeGrammar.Derives.refl []
  | cons s t iht =>
    cases s with
    | terminal c =>
      simp only [expandSymbols_cons_terminal, List.map_cons]
      have hsub := (iht (fun Y hY ↦ hu Y (List.mem_cons_of_mem _ hY))).append_left [.terminal c]
      exact hsub
    | nonterminal Y =>
      simp only [expandSymbols_cons_nonterminal, List.map_append]
      have hY := hu Y List.mem_cons_self
      have hsub := iht (fun Z hZ ↦ hu Z (List.mem_cons_of_mem _ hZ))
      have h1 := hY.append_right t
      have h2 := hsub.append_left ((g.expand Y).map Symbol.terminal)
      exact h1.trans h2

private theorem expandSymbols_eq_of_produces (g : SingleStringCFG α)
    {u v : List (Symbol α g.NT)} (h : g.toContextFreeGrammar.Produces u v) :
    g.expandSymbols u = g.expandSymbols v := by
  rcases h with ⟨r, hr, hrw⟩
  have hr' : ∃ X : g.NT, (⟨X, g.rule X⟩ : ContextFreeRule α g.NT) = r :=
    (mem_toContextFreeGrammar_rules g r).mp hr
  rcases hr' with ⟨X, rfl⟩
  rw [ContextFreeRule.rewrites_iff] at hrw
  rcases hrw with ⟨p, q, rfl, rfl⟩
  simp only [expandSymbols_append, expandSymbols_cons_nonterminal, expandSymbols_nil,
    List.append_nil, ← expand_eq]

private theorem expandSymbols_eq_of_derives (g : SingleStringCFG α)
    {u v : List (Symbol α g.NT)} (h : g.toContextFreeGrammar.Derives u v) :
    g.expandSymbols u = g.expandSymbols v := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (expandSymbols_eq_of_produces g hstep)

private theorem expandSymbols_map_terminal (g : SingleStringCFG α) (w : List α) :
    g.expandSymbols (w.map Symbol.terminal) = w := by
  induction w with
  | nil => simp only [List.map_nil, expandSymbols_nil]
  | cons c t ih => simp only [List.map_cons, expandSymbols_cons_terminal, ih]

/-- The Mathlib `ContextFreeGrammar` associated with a `SingleStringCFG` generates the exact
singleton language `{g.expand g.start}`. -/
theorem toContextFreeGrammar_language (g : SingleStringCFG α) :
    g.toContextFreeGrammar.language = {g.expand g.start} := by
  ext w
  change w ∈ g.toContextFreeGrammar.language ↔ w = g.expand g.start
  rw [ContextFreeGrammar.mem_language_iff]
  constructor
  · intro hder
    have h := expandSymbols_eq_of_derives g hder
    simp only [expandSymbols_cons_nonterminal, expandSymbols_nil, List.append_nil,
      expandSymbols_map_terminal] at h
    exact h.symm
  · rintro rfl
    exact derives_expandSymbols g g.start

/-- Trivial single-nonterminal CFG generating any string `T` with size `T.length`. -/
@[expose] def trivial (T : List α) : SingleStringCFG α where
  NT := Unit
  start := ()
  rule := fun () ↦ T.map Symbol.terminal
  acyclic := ⟨fun () ↦ Acc.intro () fun _ h ↦ by
    have h' : ∃ c ∈ T, Symbol.terminal c = (Symbol.nonterminal _ : Symbol α Unit) :=
      List.mem_map.mp h
    rcases h' with ⟨_, _, hc⟩
    cases hc⟩

@[simp] theorem expand_trivial (T : List α) :
    (trivial T).expand (trivial T).start = T := by
  rw [expand_eq]
  exact expandSymbols_map_terminal (trivial T) T

@[simp] theorem size_trivial (T : List α) :
    (trivial T).size = T.length := by
  change ∑ _ : Unit, (T.map Symbol.terminal).length = T.length
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, List.length_map]

end SingleStringCFG

/-- Size `g(T)` of the smallest single-string CFG generating `T` (`main.tex:176`). -/
noncomputable def minCFGSize {α : Type*} (T : List α) : ℕ :=
  sInf { k : ℕ | ∃ g : SingleStringCFG α, g.expand g.start = T ∧ g.size = k }

theorem exists_minCFGSize {α : Type*} (T : List α) :
    ∃ g : SingleStringCFG α, g.expand g.start = T ∧ g.size = minCFGSize T :=
  Nat.sInf_mem (⟨T.length, SingleStringCFG.trivial T, SingleStringCFG.expand_trivial T,
    SingleStringCFG.size_trivial T⟩ :
    { k : ℕ | ∃ g : SingleStringCFG α, g.expand g.start = T ∧ g.size = k }.Nonempty)

theorem minCFGSize_le {α : Type*} {T : List α} (g : SingleStringCFG α)
    (h : g.expand g.start = T) : minCFGSize T ≤ g.size :=
  Nat.sInf_le ⟨g, h, rfl⟩

/-- Production rule of a straight-line program (Chomsky normal form): either a single terminal
`X → c` or a pair of nonterminals `X → Y Z` (`main.tex:177`). -/
inductive SLPRule (α NT : Type*) where
  /-- Terminal rule `X → c`. -/
  | term (c : α)
  /-- Binary nonterminal rule `X → Y Z`. -/
  | bin (left right : NT)
  deriving DecidableEq, Repr

/-- A straight-line program (SLP): an acyclic single-string CFG in Chomsky normal form
(`main.tex:177`). -/
structure SLP (α : Type*) where
  /-- Type of nonterminal symbols. -/
  NT : Type
  /-- Finiteness of the nonterminal set. -/
  [fintypeNT : Fintype NT]
  /-- Decidable equality on nonterminals. -/
  [decEqNT : DecidableEq NT]
  /-- Start nonterminal. -/
  start : NT
  /-- Production rule for each nonterminal. -/
  rule : NT → SLPRule α NT
  /-- Acyclicity of binary rule dependencies. -/
  acyclic : WellFounded (fun Y X : NT ↦
    match rule X with
    | .term _ => False
    | .bin l r => Y = l ∨ Y = r)

attribute [scoped instance] SLP.fintypeNT SLP.decEqNT

namespace SLP

variable {α : Type*}

/-- Unique string expansion `exp(X)` of a nonterminal in an SLP. -/
def expand (G : SLP α) (X : G.NT) : List α :=
  G.acyclic.fix
    (fun A rec ↦
      match h : G.rule A with
      | .term c => [c]
      | .bin l r =>
        rec l (by simp only [h, true_or]) ++ rec r (by simp only [h, or_true]))
    X

theorem expand_term (G : SLP α) {X : G.NT} {c : α} (h : G.rule X = .term c) :
    G.expand X = [c] := by
  conv_lhs => rw [expand, WellFounded.fix_eq]
  split
  next c' h' =>
    rw [h] at h'
    cases h'
    rfl
  next l r h' =>
    rw [h] at h'
    cases h'

theorem expand_bin (G : SLP α) {X l r : G.NT} (h : G.rule X = .bin l r) :
    G.expand X = G.expand l ++ G.expand r := by
  conv_lhs => rw [expand, WellFounded.fix_eq]
  split
  next c' h' =>
    rw [h] at h'
    cases h'
  next l' r' h' =>
    rw [h] at h'
    cases h'
    rfl

/-- Every nonterminal in an SLP expands to a non-empty string. -/
theorem expand_ne_nil (G : SLP α) (X : G.NT) : G.expand X ≠ [] := by
  refine WellFounded.induction (C := fun A : G.NT ↦ G.expand A ≠ []) G.acyclic X ?_
  intro A ih
  cases h : G.rule A with
  | term c => rw [expand_term G h]; simp
  | bin l r =>
    rw [expand_bin G h]
    have hl := ih l (by simp only [h, true_or])
    exact List.append_ne_nil_of_left_ne_nil hl _

/-- Number of nonterminals in an SLP. -/
def numNT (G : SLP α) : ℕ := Fintype.card G.NT

/-- Total RHS size of an SLP viewed as a CFG. -/
def size (G : SLP α) : ℕ :=
  ∑ X : G.NT, match G.rule X with | .term _ => 1 | .bin _ _ => 2

theorem size_le_two_mul_card (G : SLP α) : G.size ≤ 2 * Fintype.card G.NT := by
  calc G.size
      ≤ ∑ _X : G.NT, 2 := by
        simp only [size]
        refine Finset.sum_le_sum fun X _ ↦ ?_
        cases G.rule X <;> simp
    _ = 2 * Fintype.card G.NT := by
        simp [Finset.card_univ, Nat.mul_comm]

theorem numNT_le_size (G : SLP α) : G.numNT ≤ G.size := by
  rw [numNT, size, ← Finset.card_univ, Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun X _ ↦ ?_
  cases G.rule X
  · exact le_rfl
  · exact Nat.le_succ 1

theorem size_le_two_mul_numNT (G : SLP α) : G.size ≤ 2 * G.numNT := by
  rw [numNT, size, ← Finset.card_univ, Finset.card_eq_sum_ones, Finset.mul_sum]
  refine Finset.sum_le_sum fun X _ ↦ ?_
  cases G.rule X
  · exact Nat.le_succ 1
  · exact le_rfl

/-- View an SLP as a `SingleStringCFG`. -/
abbrev toSingleStringCFG (G : SLP α) : SingleStringCFG α where
  NT := G.NT
  start := G.start
  rule := fun X ↦
    match G.rule X with
    | .term c => [Symbol.terminal c]
    | .bin l r => [Symbol.nonterminal l, Symbol.nonterminal r]
  acyclic := by
    refine WellFounded.intro fun X ↦ ?_
    refine WellFounded.induction (C := fun A : G.NT ↦ Acc (fun Y X ↦ Symbol.nonterminal Y ∈
      match G.rule X with
      | .term c => [Symbol.terminal c]
      | .bin l r => [Symbol.nonterminal l, Symbol.nonterminal r]) A) G.acyclic X ?_
    intro A ih
    refine Acc.intro A fun Y hY ↦ ?_
    cases hA : G.rule A with
    | term c =>
      simp only [hA, List.mem_singleton, reduceCtorEq] at hY
    | bin l r =>
      simp only [hA, List.mem_cons, Symbol.nonterminal.injEq, List.not_mem_nil, or_false] at hY
      exact ih Y (by simp only [hA]; exact hY)

theorem toSingleStringCFG_expand (G : SLP α) (X : G.NT) :
    G.toSingleStringCFG.expand X = G.expand X := by
  refine WellFounded.induction (C := fun A : G.NT ↦ G.toSingleStringCFG.expand A = G.expand A)
    G.acyclic X ?_
  intro A ih
  rw [SingleStringCFG.expand_eq]
  cases h : G.rule A with
  | term c =>
    rw [expand_term G h]
    have hrule : G.toSingleStringCFG.rule A = [Symbol.terminal c] := by
      simp only [toSingleStringCFG, h]
    rw [hrule, SingleStringCFG.expandSymbols_cons_terminal, SingleStringCFG.expandSymbols_nil]
  | bin l r =>
    rw [expand_bin G h]
    have hrule : G.toSingleStringCFG.rule A = [Symbol.nonterminal l, Symbol.nonterminal r] := by
      simp only [toSingleStringCFG, h]
    have hl := ih l (by simp only [h, true_or])
    have hr := ih r (by simp only [h, or_true])
    rw [hrule, SingleStringCFG.expandSymbols_cons_nonterminal,
      SingleStringCFG.expandSymbols_cons_nonterminal, SingleStringCFG.expandSymbols_nil,
      List.append_nil, hl, hr]

theorem toSingleStringCFG_size (G : SLP α) :
    G.toSingleStringCFG.size = G.size := by
  simp only [SingleStringCFG.size, toSingleStringCFG, size]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  cases G.rule X <;> rfl

end SLP

/-! ## LZ-Start-End (LZSE) Factorizations -/

/-- A single factor in an LZ-Start-End (LZSE) factorization (Section 3, `main.tex:207-209`): either
a single character `char c` or a copy `copy l r` referring to the contiguous preceding factors
`F_l ⋯ F_r` (0-based indices with `l ≤ r < i`). -/
inductive LZSEFactor (α : Type*) where
  /-- A single-character factor. -/
  | char (c : α)
  /-- A copy factor referring to the contiguous factor range `[l, r]` (0-based, inclusive). -/
  | copy (l r : ℕ)
  deriving DecidableEq, Repr

/-- Predicate checking that every copy factor at index `i` refers to a valid non-empty contiguous
range of strictly preceding factors (`l ≤ r < i`). -/
@[expose] def LZSEValid {α : Type*} (fs : List (LZSEFactor α)) : Prop :=
  ∀ (i : ℕ) (hi : i < fs.length),
    match fs[i] with
    | .char _ => True
    | .copy l r => l ≤ r ∧ r < i

/-- An LZ-Start-End (LZSE) factorization of a string (`main.tex:207-209`). -/
@[ext] structure LZSEFactorization (α : Type*) where
  /-- Ordered list of factors `F_0, ..., F_{z-1}`. -/
  factors : List (LZSEFactor α)
  /-- Every copy factor refers to a non-empty contiguous range of strictly preceding factors. -/
  valid : LZSEValid factors

namespace LZSEFactorization

variable {α : Type*}

/-- Number of factors `z_se` in the factorization. -/
abbrev size (F : LZSEFactorization α) : ℕ := F.factors.length

/-- Whether factor `i` is a copy factor. -/
@[expose] def isCopy (F : LZSEFactorization α) (i : ℕ) : Bool :=
  match F.factors[i]? with
  | some (.copy _ _) => true
  | _ => false

/-- Auxiliary strong recursion evaluating factor `i` directly from a valid factor list. -/
private def evalFactorAux (fs : List (LZSEFactor α)) (hv : LZSEValid fs) : ℕ → List α :=
  WellFounded.fix Nat.lt_wfRel.wf fun i rec ↦
    if hi : i < fs.length then
      match h : fs[i] with
      | .char c => [c]
      | .copy l r =>
        have hlr : l ≤ r ∧ r < i := by
          have := hv i hi
          rwa [h] at this
        (List.range' l (r - l + 1)).attach.flatMap fun (x : {j // j ∈ List.range' l (r - l + 1)}) ↦
          have hji : x.1 < i := by
            have hx := x.2
            rw [List.mem_range'] at hx
            omega
          rec x.1 hji
    else []

/-- The string represented by the `i`-th factor `F_i` (returns `[]` for out-of-range `i`). -/
def factorStr (F : LZSEFactorization α) (i : ℕ) : List α :=
  evalFactorAux F.factors F.valid i

/-- Concatenation `F_l ⋯ F_r` of factors in the 0-based inclusive range `[l, r]`. -/
def concatRange (F : LZSEFactorization α) (l r : ℕ) : List α :=
  (List.range' l (r - l + 1)).flatMap F.factorStr

theorem concatRange_self (F : LZSEFactorization α) (i : ℕ) :
    F.concatRange i i = F.factorStr i := by
  simp only [concatRange, Nat.sub_self, Nat.zero_add, List.range'_one, List.flatMap_singleton]

theorem concatRange_succ (F : LZSEFactorization α) {l r : ℕ} (hlr : l ≤ r) :
    F.concatRange l (r + 1) = F.concatRange l r ++ F.factorStr (r + 1) := by
  have hr : r + 1 - l + 1 = (r - l + 1) + 1 := by omega
  simp only [concatRange]
  rw [hr, ← List.range'_append (step := 1), List.flatMap_append]
  have h1 : l + 1 * (r - l + 1) = r + 1 := by omega
  simp only [h1, List.range'_one, List.flatMap_singleton]

theorem concatRange_two (F : LZSEFactorization α) (i : ℕ) :
    F.concatRange i (i + 1) = F.factorStr i ++ F.factorStr (i + 1) := by
  rw [F.concatRange_succ le_rfl, F.concatRange_self]

theorem concatRange_prefix_of_le (F : LZSEFactorization α) {l r₁ r₂ : ℕ}
    (h1 : l ≤ r₁) (h2 : r₁ ≤ r₂) : F.concatRange l r₁ <+: F.concatRange l r₂ := by
  have hr : r₂ - l + 1 = (r₁ - l + 1) + (r₂ - r₁) := by omega
  simp only [concatRange]
  rw [hr, show List.range' l ((r₁ - l + 1) + (r₂ - r₁)) =
    List.range' l (r₁ - l + 1) ++ List.range' (l + 1 * (r₁ - l + 1)) (r₂ - r₁) from
    (List.range'_append (step := 1)).symm, List.flatMap_append]
  exact List.prefix_append _ _

theorem concatRange_congr {F₁ F₂ : LZSEFactorization α} {l r : ℕ}
    (h : ∀ j, l ≤ j → j ≤ max l r → F₁.factorStr j = F₂.factorStr j) :
    F₁.concatRange l r = F₂.concatRange l r := by
  simp only [concatRange]
  refine List.flatMap_congr fun j hj ↦ ?_
  rw [List.mem_range'] at hj
  exact h j (by omega) (by omega)

theorem factorStr_of_ge (F : LZSEFactorization α) {i : ℕ} (hi : F.size ≤ i) :
    F.factorStr i = [] := by
  rw [factorStr, evalFactorAux, WellFounded.fix_eq]
  have hnot : ¬ i < F.factors.length := not_lt.mpr hi
  simp only [hnot, ↓reduceDIte]

theorem factorStr_char (F : LZSEFactorization α) {i : ℕ} (hi : i < F.size) {c : α}
    (hc : F.factors[i] = .char c) : F.factorStr i = [c] := by
  rw [factorStr, evalFactorAux, WellFounded.fix_eq]
  have hi' : i < F.factors.length := hi
  simp only [hi', ↓reduceDIte]
  split
  next c' h' =>
    have hEq := hc.symm.trans h'
    cases hEq
    rfl
  next l r h' =>
    have hEq := hc.symm.trans h'
    cases hEq

theorem factorStr_copy (F : LZSEFactorization α) {i l r : ℕ} (hi : i < F.size)
    (hc : F.factors[i] = .copy l r) : F.factorStr i = F.concatRange l r := by
  rw [factorStr, evalFactorAux, WellFounded.fix_eq]
  have hi' : i < F.factors.length := hi
  simp only [hi', ↓reduceDIte]
  split
  next c' h' =>
    have hEq := hc.symm.trans h'
    cases hEq
  next l' r' h' =>
    have hEq := hc.symm.trans h'
    cases hEq
    rw [concatRange]
    exact flatMap_attach_eq (List.range' l (r - l + 1)) _ F.factorStr (fun _ ↦ rfl)

/-- Length `|F_i|` of the `i`-th factor. -/
@[expose] def factorLen (F : LZSEFactorization α) (i : ℕ) : ℕ :=
  (F.factorStr i).length

theorem size_eq_length_factors (F : LZSEFactorization α) :
    F.size = F.factors.length := rfl

theorem factorLen_eq_length_factorStr (F : LZSEFactorization α) (i : ℕ) :
    F.factorLen i = (F.factorStr i).length := rfl

theorem factorLen_pos (F : LZSEFactorization α) {i : ℕ} (hi : i < F.size) :
    0 < F.factorLen i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases h : F.factors[i] with
    | char c =>
      rw [factorLen, factorStr_char F hi h]
      simp
    | copy l r =>
      have hlr : l ≤ r ∧ r < i := by
        have := F.valid i hi
        rwa [h] at this
      rw [factorLen, factorStr_copy F hi h, concatRange, List.length_flatMap]
      have hl_mem : l ∈ List.range' l (r - l + 1) := by
        rw [List.mem_range']
        exact ⟨0, by omega, by omega⟩
      have hl_pos : 0 < F.factorLen l := ih l (by omega) (by omega)
      have hle : F.factorLen l ≤ ((List.range' l (r - l + 1)).map
          (fun j ↦ (F.factorStr j).length)).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem hl_mem)
      exact lt_of_lt_of_le hl_pos hle

theorem factorLen_char (F : LZSEFactorization α) {i : ℕ} (hi : i < F.size) {c : α}
    (hc : F.factors[i] = .char c) : F.factorLen i = 1 := by
  rw [factorLen, factorStr_char F hi hc]
  rfl

theorem factorLen_copy (F : LZSEFactorization α) {i l r : ℕ} (hi : i < F.size)
    (hc : F.factors[i] = .copy l r) :
    F.factorLen i = ∑ j ∈ Finset.Icc l r, F.factorLen j := by
  have hlr : l ≤ r ∧ r < i := by
    have := F.valid i hi
    rwa [hc] at this
  rw [factorLen, factorStr_copy F hi hc, concatRange, List.length_flatMap]
  have hnodup : (List.range' l (r - l + 1)).Nodup := List.nodup_range'
  have htoFinset : (List.range' l (r - l + 1)).toFinset = Finset.Icc l r := by
    ext j
    simp only [List.mem_toFinset, List.mem_range', Finset.mem_Icc]
    constructor
    · rintro ⟨k, hk, rfl⟩; omega
    · intro hj; exact ⟨j - l, by omega, by omega⟩
  rw [← htoFinset, List.sum_toFinset _ hnodup]
  rfl

theorem length_concatRange (F : LZSEFactorization α) {l r : ℕ} (hlr : l ≤ r) :
    (F.concatRange l r).length = ∑ j ∈ Finset.Icc l r, F.factorLen j := by
  rw [concatRange, List.length_flatMap]
  have hnodup : (List.range' l (r - l + 1)).Nodup := List.nodup_range'
  have htoFinset : (List.range' l (r - l + 1)).toFinset = Finset.Icc l r := by
    ext j
    simp only [List.mem_toFinset, List.mem_range', Finset.mem_Icc]
    constructor
    · rintro ⟨k, hk, rfl⟩; omega
    · intro hj; exact ⟨j - l, by omega, by omega⟩
  rw [← htoFinset, List.sum_toFinset _ hnodup]
  rfl

/-- List of all expanded factor strings `[F_0, ..., F_{z-1}]`. -/
def factorStrs (F : LZSEFactorization α) : List (List α) :=
  (List.range F.size).map F.factorStr

@[simp] theorem length_factorStrs (F : LZSEFactorization α) :
    F.factorStrs.length = F.size := by
  simp only [factorStrs, List.length_map, List.length_range]

theorem getElem_factorStrs (F : LZSEFactorization α) {i : ℕ} (hi : i < F.factorStrs.length) :
    F.factorStrs[i]'hi = F.factorStr i := by
  have hi' : i < F.size := by simpa only [length_factorStrs] using hi
  simp only [factorStrs, List.getElem_map, List.getElem_range]

theorem factorStrs_ext {F₁ F₂ : LZSEFactorization α} (hsz : F₁.size = F₂.size)
    (h : ∀ i < F₁.size, F₁.factorStr i = F₂.factorStr i) :
    F₁.factorStrs = F₂.factorStrs := by
  simp only [factorStrs, hsz]
  refine List.map_congr_left fun i hi ↦ ?_
  rw [List.mem_range] at hi
  exact h i (hsz ▸ hi)

/-- The string `T = F_0 ⋯ F_{z-1}` represented by an LZSE factorization. -/
def expand (F : LZSEFactorization α) : List α :=
  F.factorStrs.flatten

theorem length_expand (F : LZSEFactorization α) :
    F.expand.length = ∑ i ∈ Finset.range F.size, F.factorLen i := by
  rw [expand, factorStrs, List.length_flatten, List.map_map]
  have h : (List.range F.size).toFinset = Finset.range F.size := by
    ext x; simp
  rw [← h, List.sum_toFinset _ List.nodup_range]
  rfl

/-- Starting position `posL(F_i) = ∑_{j < i} |F_j|` (0-based, inclusive; corresponds to
`pos_L(F_i) - 1` in 1-based notation at `main.tex:185`). -/
def posL (F : LZSEFactorization α) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, F.factorLen j

/-- Ending position `posR(F_i) = ∑_{j ≤ i} |F_j|` (0-based, exclusive; corresponds to
`pos_R(F_i)` in 1-based notation at `main.tex:185`). -/
def posR (F : LZSEFactorization α) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (i + 1), F.factorLen j

@[simp] theorem posL_zero (F : LZSEFactorization α) : F.posL 0 = 0 := by
  simp only [posL, Finset.range_zero, Finset.sum_empty]

theorem posR_eq_posL_add (F : LZSEFactorization α) (i : ℕ) :
    F.posR i = F.posL i + F.factorLen i := by
  simp only [posL, posR, Finset.sum_range_succ]

theorem posL_succ (F : LZSEFactorization α) (i : ℕ) :
    F.posL (i + 1) = F.posR i := by
  simp only [posL, posR]

theorem posL_size (F : LZSEFactorization α) :
    F.posL F.size = F.expand.length :=
  F.length_expand.symm

theorem posL_mono (F : LZSEFactorization α) : Monotone F.posL := by
  intro a b hab
  simp only [posL]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)

theorem posL_strictMono_on (F : LZSEFactorization α) {a b : ℕ} (hab : a < b)
    (hb : b ≤ F.size) : F.posL a < F.posL b := by
  have h1 : F.posL a < F.posL (a + 1) := by
    rw [posL_succ, posR_eq_posL_add]
    have := F.factorLen_pos (lt_of_lt_of_le hab hb)
    omega
  exact lt_of_lt_of_le h1 (F.posL_mono (Nat.succ_le_of_lt hab))

theorem sum_Icc_factorLen (F : LZSEFactorization α) {l r : ℕ} (hlr : l ≤ r) :
    ∑ j ∈ Finset.Icc l r, F.factorLen j = F.posR r - F.posL l := by
  have hdisj : Disjoint (Finset.range l) (Finset.Icc l r) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_range, Finset.mem_Icc] at hx1 hx2
    omega
  have hunion : Finset.range l ∪ Finset.Icc l r = Finset.range (r + 1) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
    omega
  have hsum : F.posL l + ∑ j ∈ Finset.Icc l r, F.factorLen j = F.posR r := by
    simp only [posL, posR]
    rw [← Finset.sum_union hdisj, hunion]
  omega

theorem posL_congr {F₁ F₂ : LZSEFactorization α} {k : ℕ}
    (h : ∀ j < k, F₁.factorStr j = F₂.factorStr j) : F₁.posL k = F₂.posL k := by
  simp only [posL, factorLen]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [h j hj]

/-- Source start position `srcL(F_i)` (0-based, inclusive) for a copy factor `F_i = F_l ⋯ F_r`. -/
def srcL (F : LZSEFactorization α) (i : ℕ) : ℕ :=
  match F.factors[i]? with
  | some (.copy l _) => F.posL l
  | _ => 0

/-- Source end position `srcR(F_i)` (0-based, exclusive) for a copy factor `F_i = F_l ⋯ F_r`. -/
def srcR (F : LZSEFactorization α) (i : ℕ) : ℕ :=
  match F.factors[i]? with
  | some (.copy _ r) => F.posR r
  | _ => 0

theorem srcL_copy (F : LZSEFactorization α) {i l r : ℕ} (hi : i < F.size)
    (hc : F.factors[i] = .copy l r) : F.srcL i = F.posL l := by
  have hget : F.factors[i]? = some (.copy l r) := by rw [List.getElem?_eq_getElem hi, hc]
  simp only [srcL, hget]

theorem srcR_copy (F : LZSEFactorization α) {i l r : ℕ} (hi : i < F.size)
    (hc : F.factors[i] = .copy l r) : F.srcR i = F.posR r := by
  have hget : F.factors[i]? = some (.copy l r) := by rw [List.getElem?_eq_getElem hi, hc]
  simp only [srcR, hget]

theorem srcR_sub_srcL (F : LZSEFactorization α) {i l r : ℕ} (hi : i < F.size)
    (hc : F.factors[i] = .copy l r) :
    F.srcR i - F.srcL i = F.factorLen i ∧ F.srcL i < F.srcR i ∧ F.srcR i ≤ F.posL i := by
  have hlr : l ≤ r ∧ r < i := by
    have := F.valid i hi
    rwa [hc] at this
  have hget : F.factors[i]? = some (.copy l r) := by
    rw [List.getElem?_eq_getElem hi, hc]
  simp only [srcL, srcR, hget]
  have hlen := F.factorLen_copy hi hc
  have hsum := F.sum_Icc_factorLen hlr.1
  have hpos := F.factorLen_pos hi
  have hle : F.posR r ≤ F.posL i := by
    rw [← F.posL_succ r]
    exact F.posL_mono hlr.2
  have hlt : F.posL l < F.posR r := by
    rw [← F.posL_succ r]
    exact F.posL_strictMono_on (by omega) (by omega)
  omega

/-- Absolute position `abs(F_i, r) = posL(F_i) + r` (0-based, `main.tex:189`). -/
def abs (F : LZSEFactorization α) (i r : ℕ) : ℕ :=
  F.posL i + r

theorem abs_eq_posL_add (F : LZSEFactorization α) (i r : ℕ) :
    F.abs i r = F.posL i + r := by
  rfl

private theorem getElem_append3_mid {α : Type*} (u v w : List α) {k : ℕ} (hk : k < v.length) :
    (u ++ v ++ w)[u.length + k]'(by simp only [List.length_append]; omega) = v[k]'hk := by
  rw [List.getElem_append_left (by simp only [List.length_append]; omega),
    List.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]

/-- Character access inside the expanded string `F.expand` agrees with `F.factorStr i` at offset
`r`. -/
theorem getElem_expand_of_pos (F : LZSEFactorization α) {i r : ℕ} (hi : i < F.size)
    (hr : r < F.factorLen i) :
    ∃ hlt : F.posL i + r < F.expand.length,
      F.expand[F.posL i + r]'hlt = (F.factorStr i)[r]'hr := by
  have hlt : F.posL i + r < F.expand.length := by
    rw [← F.posL_size]
    have h1 : F.posL i + r < F.posR i := by rw [F.posR_eq_posL_add]; omega
    have h2 : F.posR i ≤ F.posL F.size := by
      rw [← F.posL_succ]
      exact F.posL_mono (Nat.succ_le_of_lt hi)
    omega
  refine ⟨hlt, ?_⟩
  set u := ((List.range i).map F.factorStr).flatten
  set v := F.factorStr i
  set w := ((List.range' (i + 1) (F.size - (i + 1))).map F.factorStr).flatten
  have hsplit : F.expand = u ++ v ++ w := by
    rw [expand, factorStrs]
    have hrange : List.range F.size =
        List.range i ++ [i] ++ List.range' (i + 1) (F.size - (i + 1)) := by
      have h1 : List.range F.size =
          List.range (i + 1) ++ List.range' (i + 1) (F.size - (i + 1)) := by
        rw [List.range_eq_range', List.range_eq_range']
        simpa only [Nat.zero_add, Nat.one_mul, show (i + 1) + (F.size - (i + 1)) = F.size by omega]
          using (List.range'_append (s := 0) (m := i + 1) (n := F.size - (i + 1)) (step := 1)).symm
      rw [h1, List.range_succ]
    rw [hrange, List.map_append, List.map_append, List.map_singleton,
      List.flatten_append, List.flatten_append, List.flatten_singleton]
  have hu : u.length = F.posL i := by
    rw [List.length_flatten, List.map_map]
    have h : (List.range i).toFinset = Finset.range i := by ext x; simp
    rw [← List.sum_toFinset _ List.nodup_range, h]
    rfl
  have hmid := getElem_append3_mid u v w hr
  have heq_idx : u.length + r = F.posL i + r := by rw [hu]
  simpa only [hsplit, hu] using hmid

/-- Concatenation of factors in `[l, r]` equals the corresponding slice of `F.expand`. -/
theorem getElem_concatRange (F : LZSEFactorization α) {l r k : ℕ} (hlr : l ≤ r)
    (hr : r < F.size) (hk : k < (F.concatRange l r).length) :
    ∃ hlt : F.posL l + k < F.expand.length,
      (F.concatRange l r)[k]'hk = F.expand[F.posL l + k]'hlt := by
  have hcrLen : (F.concatRange l r).length = F.posR r - F.posL l := by
    rw [concatRange, List.length_flatMap]
    have hnodup : (List.range' l (r - l + 1)).Nodup := List.nodup_range'
    have htoFinset : (List.range' l (r - l + 1)).toFinset = Finset.Icc l r := by
      ext j
      simp only [List.mem_toFinset, List.mem_range', Finset.mem_Icc]
      constructor
      · rintro ⟨t, ht, rfl⟩; omega
      · intro hj; exact ⟨j - l, by omega, by omega⟩
    rw [← List.sum_toFinset _ hnodup, htoFinset]
    exact F.sum_Icc_factorLen hlr
  have hlt : F.posL l + k < F.expand.length := by
    rw [← F.posL_size]
    have h1 : F.posL l + k < F.posR r := by
      have := F.posL_strictMono_on (show l < r + 1 by omega) (by omega)
      rw [posL_succ] at this
      omega
    have h2 : F.posR r ≤ F.posL F.size := by
      rw [← F.posL_succ]
      exact F.posL_mono (Nat.succ_le_of_lt hr)
    omega
  refine ⟨hlt, ?_⟩
  set u := ((List.range l).map F.factorStr).flatten
  set v := F.concatRange l r
  set w := ((List.range' (r + 1) (F.size - (r + 1))).map F.factorStr).flatten
  have hsplit : F.expand = u ++ v ++ w := by
    rw [expand, factorStrs]
    have hv : v = ((List.range' l (r - l + 1)).map F.factorStr).flatten := by
      simp only [v, concatRange, List.flatMap_def]
    rw [hv]
    have hrange : List.range F.size =
        List.range l ++ List.range' l (r - l + 1) ++ List.range' (r + 1) (F.size - (r + 1)) := by
      rw [List.range_eq_range', List.range_eq_range']
      have h1 : List.range' 0 l ++ List.range' l (r - l + 1) = List.range' 0 (r + 1) := by
        simpa only [Nat.zero_add, Nat.one_mul, show l + (r - l + 1) = r + 1 by omega] using
          (List.range'_append (s := 0) (m := l) (n := r - l + 1) (step := 1))
      rw [h1]
      simpa only [Nat.zero_add, Nat.one_mul, show (r + 1) + (F.size - (r + 1)) = F.size by omega]
        using (List.range'_append (s := 0) (m := r + 1) (n := F.size - (r + 1)) (step := 1)).symm
    rw [hrange, List.map_append, List.map_append, List.flatten_append, List.flatten_append]
  have hu : u.length = F.posL l := by
    rw [List.length_flatten, List.map_map]
    have h : (List.range l).toFinset = Finset.range l := by ext x; simp
    rw [← List.sum_toFinset _ List.nodup_range, h]
    rfl
  have hmid := getElem_append3_mid u v w hk
  symm
  simpa only [hsplit, hu] using hmid

/-- Locate the factor containing position `p` by scanning from index `i`. -/
private def findFactorAux (F : LZSEFactorization α) (p : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | i, fuel + 1 =>
    if p < F.posR i then i else findFactorAux F p (i + 1) fuel

private theorem findFactorAux_spec (F : LZSEFactorization α) (p : ℕ) :
    ∀ (i fuel : ℕ), i + fuel = F.size → F.posL i ≤ p → p < F.expand.length →
      let j := findFactorAux F p i fuel
      j < F.size ∧ F.posL j ≤ p ∧ p < F.posR j := by
  intro i fuel
  induction fuel generalizing i with
  | zero =>
    intro hsz hlo hhi
    rw [← F.posL_size, ← hsz, Nat.add_zero] at hhi
    omega
  | succ fuel ih =>
    intro hsz hlo hhi
    simp only [findFactorAux]
    split_ifs with hlt
    · exact ⟨by omega, hlo, hlt⟩
    · exact ih (i + 1) (by omega) (by rw [posL_succ]; omega) hhi

/-- Relative coordinate map `rel(p) = (i, r)` returning the factor index `i` containing `p` and
relative offset `r = p - posL(F_i)` (0-based, `main.tex:187-188`). -/
def rel (F : LZSEFactorization α) (p : ℕ) : ℕ × ℕ :=
  let i := findFactorAux F p 0 F.size
  (i, p - F.posL i)

theorem rel_spec (F : LZSEFactorization α) {p : ℕ} (hp : p < F.expand.length) :
    (F.rel p).1 < F.size ∧ (F.rel p).2 < F.factorLen (F.rel p).1 ∧
      F.abs (F.rel p).1 (F.rel p).2 = p := by
  have h := findFactorAux_spec F p 0 F.size (by omega) (by simp) hp
  rcases h with ⟨h1, h2, h3⟩
  have h4 : F.posR (findFactorAux F p 0 F.size) =
      F.posL (findFactorAux F p 0 F.size) + F.factorLen (findFactorAux F p 0 F.size) :=
    F.posR_eq_posL_add _
  refine ⟨h1, ?_, ?_⟩
  · simp only [rel]; omega
  · simp only [rel, abs]; omega

theorem rel_eq_of_abs (F : LZSEFactorization α) {i r : ℕ} (hi : i < F.size)
    (hr : r < F.factorLen i) : F.rel (F.abs i r) = (i, r) := by
  have hp : F.abs i r < F.expand.length := (F.getElem_expand_of_pos hi hr).1
  have hspec := F.rel_spec hp
  rcases hrel : F.rel (F.abs i r) with ⟨j, r'⟩
  rw [hrel] at hspec
  dsimp only at hspec
  have habs : F.posL j + r' = F.posL i + r := hspec.2.2
  have hij : j = i := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : F.posR j ≤ F.posL i := by
        rw [← F.posL_succ]
        exact F.posL_mono (Nat.succ_le_of_lt hlt)
      rw [F.posR_eq_posL_add] at h1
      omega
    · have h1 : F.posR i ≤ F.posL j := by
        rw [← F.posL_succ]
        exact F.posL_mono (Nat.succ_le_of_lt hgt)
      rw [F.posR_eq_posL_add] at h1
      omega
  subst hij
  exact Prod.ext rfl (by omega)

/-- Jump function `jump(F_i, r) = rel(srcL(F_i) + r)` for a copy factor `F_i` (`main.tex:192`). -/
def jump (F : LZSEFactorization α) (i r : ℕ) : ℕ × ℕ :=
  F.rel (F.srcL i + r)

theorem jump_spec (F : LZSEFactorization α) {i l r' r : ℕ} (hi : i < F.size)
    (hc : F.factors[i] = .copy l r') (hr : r < F.factorLen i) :
    let j := (F.jump i r).1
    let r2 := (F.jump i r).2
    l ≤ j ∧ j ≤ r' ∧ j < i ∧ r2 < F.factorLen j ∧ F.abs j r2 = F.srcL i + r := by
  have hlr : l ≤ r' ∧ r' < i := by
    have := F.valid i hi
    rwa [hc] at this
  have hsrc := F.srcR_sub_srcL hi hc
  have hp : F.srcL i + r < F.expand.length := by
    rw [← F.posL_size]
    have h1 : F.posL i ≤ F.posL F.size := F.posL_mono (le_of_lt hi)
    omega
  have hspec := F.rel_spec hp
  have hget : F.factors[i]? = some (.copy l r') := by
    rw [List.getElem?_eq_getElem hi, hc]
  have hsrcL_eq : F.srcL i = F.posL l := by simp only [srcL, hget]
  have hsrcR_eq : F.srcR i = F.posR r' := by simp only [srcR, hget]
  have habs : F.posL (F.jump i r).1 + (F.jump i r).2 = F.srcL i + r := hspec.2.2
  have hr2lt : (F.jump i r).2 < F.factorLen (F.jump i r).1 := hspec.2.1
  have hlj : l ≤ (F.jump i r).1 := by
    by_contra hlt
    push Not at hlt
    have h1 : F.posR (F.jump i r).1 ≤ F.posL l := by
      rw [← F.posL_succ]
      exact F.posL_mono (Nat.succ_le_of_lt hlt)
    rw [F.posR_eq_posL_add] at h1
    omega
  have hjr : (F.jump i r).1 ≤ r' := by
    by_contra hgt
    push Not at hgt
    have h1 : F.posR r' ≤ F.posL (F.jump i r).1 := by
      rw [← F.posL_succ]
      exact F.posL_mono (Nat.succ_le_of_lt hgt)
    omega
  exact ⟨hlj, hjr, by omega, hr2lt, habs⟩

/-- Character restoration along the jump sequence (`main.tex:193-195`): terminates because every
copy jump strictly decreases the factor index. -/
def restore (F : LZSEFactorization α) (i : ℕ) (hi : i < F.size) (r : ℕ)
    (hr : r < F.factorLen i) : α :=
  match hc : F.factors[i] with
  | .char c => c
  | .copy _ _ =>
    have hj := F.jump_spec hi hc hr
    F.restore (F.jump i r).1 (lt_trans hj.2.2.1 hi) (F.jump i r).2 hj.2.2.2.1
termination_by i
decreasing_by exact hj.2.2.1

/-- Following the jump sequence from `(i, r)` restores the exact character `F.expand[posL i + r]`
(`main.tex:193-195`). -/
theorem restore_eq_getElem (F : LZSEFactorization α) {i : ℕ} (hi : i < F.size) {r : ℕ}
    (hr : r < F.factorLen i) :
    F.restore i hi r hr = F.expand[F.posL i + r]'(F.getElem_expand_of_pos hi hr).1 := by
  induction i using Nat.strong_induction_on generalizing r with
  | ind i ih =>
    have hstr := (F.getElem_expand_of_pos hi hr).2
    rw [hstr]
    unfold restore
    split
    next c hc =>
      have hr0 : r = 0 := by
        have := F.factorLen_char hi hc
        omega
      subst hr0
      simp only [F.factorStr_char hi hc, List.getElem_cons_zero]
    next l r' hc =>
      have hj := F.jump_spec hi hc hr
      have hlr : l ≤ r' ∧ r' < i := by
        have := F.valid i hi
        rwa [hc] at this
      have hrec := ih (F.jump i r).1 hj.2.2.1 (lt_trans hj.2.2.1 hi) hj.2.2.2.1
      rw [hrec]
      have hget : F.factors[i]? = some (.copy l r') := by
        rw [List.getElem?_eq_getElem hi, hc]
      have hsrcL_eq : F.srcL i = F.posL l := by simp only [srcL, hget]
      have hcr : (F.factorStr i)[r]'hr =
          (F.concatRange l r')[r]'(by rw [← F.factorStr_copy hi hc]; exact hr) := by
        simp only [F.factorStr_copy hi hc]
      rw [hcr]
      have hce := (F.getElem_concatRange hlr.1 (lt_trans hlr.2 hi)
        (by rw [← F.factorStr_copy hi hc]; exact hr)).2
      rw [hce]
      congr 1
      have habs : F.posL (F.jump i r).1 + (F.jump i r).2 = F.posL l + r := by
        simpa only [abs, hsrcL_eq] using hj.2.2.2.2
      exact habs

/-- Restoring from `F.rel p` recovers `F.expand[p]` for every position `p < F.expand.length`. -/
theorem restore_rel_eq_getElem (F : LZSEFactorization α) {p : ℕ} (hp : p < F.expand.length) :
    F.restore (F.rel p).1 (F.rel_spec hp).1 (F.rel p).2 (F.rel_spec hp).2.1 =
      F.expand[p]'hp := by
  rw [F.restore_eq_getElem]
  congr 1
  exact (F.rel_spec hp).2.2

/-- Trivial all-character LZSE factorization of any string `T`, of size `T.length`. -/
@[expose] def ofChars (T : List α) : LZSEFactorization α where
  factors := T.map LZSEFactor.char
  valid := by
    intro i hi
    simp only [List.getElem_map]

@[simp] theorem size_ofChars (T : List α) : (ofChars T).size = T.length := by
  simp only [size, ofChars, List.length_map]

theorem factorStr_ofChars (T : List α) {i : ℕ} (hi : i < T.length) :
    (ofChars T).factorStr i = [T[i]'hi] :=
  factorStr_char (ofChars T) (by simpa only [size_ofChars] using hi) (by simp [ofChars])

@[simp] theorem expand_ofChars (T : List α) : (ofChars T).expand = T := by
  apply List.ext_getElem
  · rw [length_expand, size_ofChars]
    calc ∑ i ∈ Finset.range T.length, (ofChars T).factorLen i
        = ∑ _i ∈ Finset.range T.length, 1 := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          rw [factorLen, factorStr_ofChars T hi]
          rfl
      _ = T.length := by simp
  · intro i h1 h2
    have hpos : (ofChars T).posL i = i := by
      simp only [posL]
      calc ∑ j ∈ Finset.range i, (ofChars T).factorLen j
          = ∑ _j ∈ Finset.range i, 1 := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            rw [factorLen, factorStr_ofChars T (lt_trans hj h2)]
            rfl
        _ = i := by simp
    have hi' : i < (ofChars T).size := by simpa only [size_ofChars] using h2
    have hr : 0 < (ofChars T).factorLen i := (ofChars T).factorLen_pos hi'
    have hg := ((ofChars T).getElem_expand_of_pos hi' hr).2
    simp only [hpos, Nat.add_zero, factorStr_ofChars T h2, List.getElem_cons_zero] at hg
    exact hg

/-- Directed edge relation of the derivation DAG `D = ⟨F, E⟩` (`main.tex:197-199`): `(i, j) ∈ E`
iff `F_i` is a copy factor referring to `F_l ⋯ F_r` with `l ≤ j ≤ r`. -/
@[expose] def derivationEdge (F : LZSEFactorization α) (i j : Fin F.size) : Prop :=
  ∃ l r : ℕ, F.factors[i.1] = .copy l r ∧ l ≤ j.1 ∧ j.1 ≤ r

theorem derivationEdge_iff_copy (F : LZSEFactorization α) (i j : Fin F.size) :
    F.derivationEdge i j ↔ ∃ l r : ℕ, F.factors[i.1] = .copy l r ∧ l ≤ j.1 ∧ j.1 ≤ r :=
  Iff.rfl

theorem derivationEdge_lt (F : LZSEFactorization α) {i j : Fin F.size}
    (h : F.derivationEdge i j) : j.1 < i.1 := by
  rcases h with ⟨l, r, hc, _, hjr⟩
  have hlr : l ≤ r ∧ r < i.1 := by
    have := F.valid i.1 i.2
    rwa [hc] at this
  omega

/-- Equivalence with the interval-containment characterization `main.tex:198`:
`[posL(F_j), posR(F_j)) ⊆ [srcL(F_i), srcR(F_i))`. -/
theorem derivationEdge_iff_interval (F : LZSEFactorization α) (i j : Fin F.size) :
    F.derivationEdge i j ↔
      F.isCopy i.1 = true ∧ F.srcL i.1 ≤ F.posL j.1 ∧ F.posR j.1 ≤ F.srcR i.1 := by
  constructor
  · rintro ⟨l, r, hc, hlj, hjr⟩
    have hget : F.factors[i.1]? = some (.copy l r) := by
      rw [List.getElem?_eq_getElem i.2, hc]
    refine ⟨by simp only [isCopy, hget], ?_, ?_⟩
    · simp only [srcL, hget]
      exact F.posL_mono hlj
    · simp only [srcR, hget, ← F.posL_succ]
      exact F.posL_mono (Nat.succ_le_succ hjr)
  · rintro ⟨hcopy, hlo, hhi⟩
    have hget : F.factors[i.1]? = some F.factors[i.1] := List.getElem?_eq_getElem i.2
    cases hc : F.factors[i.1] with
    | char c =>
      simp only [isCopy, hget, hc, Bool.false_eq_true] at hcopy
    | copy l r =>
      simp only [srcL, srcR, hget, hc] at hlo hhi
      have hlr : l ≤ r ∧ r < i.1 := by
        have := F.valid i.1 i.2
        rwa [hc] at this
      have hlj : l ≤ j.1 := by
        by_contra hlt
        push Not at hlt
        have h1 := F.posL_strictMono_on hlt (by omega)
        omega
      have hjr : j.1 ≤ r := by
        by_contra hgt
        push Not at hgt
        have h1 : F.posL (r + 1) < F.posL (j.1 + 1) :=
          F.posL_strictMono_on (Nat.succ_lt_succ hgt) (Nat.succ_le_of_lt j.2)
        rw [posL_succ, posL_succ] at h1
        omega
      exact ⟨l, r, hc, hlj, hjr⟩

/-- Appending a valid factor preserves `LZSEValid` and all earlier factor strings. -/
@[expose] def push (F : LZSEFactorization α) (f : LZSEFactor α)
    (hf : match f with | .char _ => True | .copy l r => l ≤ r ∧ r < F.size) :
    LZSEFactorization α where
  factors := F.factors ++ [f]
  valid := by
    intro i hi
    rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < F.factors.length
    · rw [List.getElem_append_left hlt]
      exact F.valid i hlt
    · have heq : i = F.factors.length := by omega
      subst heq
      rw [List.getElem_append_right le_rfl]
      simpa only [Nat.sub_self, List.getElem_cons_zero] using hf

theorem factors_push (F : LZSEFactorization α) (f : LZSEFactor α) (hf) :
    (F.push f hf).factors = F.factors ++ [f] := rfl

theorem getElem_factors_push_lt (F : LZSEFactorization α) (f : LZSEFactor α) (hf) {i : ℕ}
    (hi : i < F.size) (hi' : i < (F.push f hf).factors.length) :
    (F.push f hf).factors[i]'hi' = F.factors[i]'hi := by
  simp only [factors_push]
  exact List.getElem_append_left hi

theorem getElem_factors_push_last (F : LZSEFactorization α) (f : LZSEFactor α) (hf)
    (hi' : F.size < (F.push f hf).factors.length) :
    (F.push f hf).factors[F.size]'hi' = f := by
  simp only [factors_push, size_eq_length_factors, List.getElem_append_right le_rfl,
    Nat.sub_self, List.getElem_cons_zero]

@[simp] theorem size_push (F : LZSEFactorization α) (f : LZSEFactor α) (hf) :
    (F.push f hf).size = F.size + 1 := by
  simp only [size, push, List.length_append, List.length_singleton]

theorem factorStr_push_lt (F : LZSEFactorization α) (f : LZSEFactor α) (hf) {i : ℕ}
    (hi : i < F.size) : (F.push f hf).factorStr i = F.factorStr i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hi' : i < (F.push f hf).size := by simp only [size_push]; omega
    have hget : (F.push f hf).factors[i]'hi' = F.factors[i]'hi := by
      simp only [push]
      exact List.getElem_append_left hi
    cases hc : F.factors[i]'hi with
    | char c =>
      rw [factorStr_char (F.push f hf) hi' (by rw [hget, hc]), factorStr_char F hi hc]
    | copy l r =>
      have hlr : l ≤ r ∧ r < i := by
        have := F.valid i hi
        rwa [hc] at this
      rw [factorStr_copy (F.push f hf) hi' (by rw [hget, hc]), factorStr_copy F hi hc]
      simp only [concatRange]
      refine List.flatMap_congr fun j hj ↦ ?_
      rw [List.mem_range'] at hj
      exact ih j (by omega) (by omega)

theorem factorStr_push_last_char (F : LZSEFactorization α) (c : α) :
    (F.push (.char c) trivial).factorStr F.size = [c] :=
  factorStr_char _ (by simp) (by simp [push])

theorem factorStr_push_last_copy (F : LZSEFactorization α) {l r : ℕ}
    (hlr : l ≤ r ∧ r < F.size) :
    (F.push (.copy l r) hlr).factorStr F.size = F.concatRange l r := by
  rw [factorStr_copy (F := F.push (.copy l r) hlr) (i := F.size) (l := l) (r := r)
    (by simp) (by simp [push])]
  simp only [concatRange]
  refine List.flatMap_congr fun j hj ↦ ?_
  rw [List.mem_range'] at hj
  exact factorStr_push_lt F (.copy l r) hlr (by omega)

theorem expand_push (F : LZSEFactorization α) (f : LZSEFactor α) (hf) :
    (F.push f hf).expand = F.expand ++ (F.push f hf).factorStr F.size := by
  simp only [expand, factorStrs, size_push, List.range_succ, List.map_append, List.map_singleton,
    List.flatten_append, List.flatten_singleton]
  congr 1
  congr 1
  refine List.map_congr_left fun j hj ↦ ?_
  rw [List.mem_range] at hj
  exact factorStr_push_lt F f hf hj

/-- Empty LZSE factorization of the empty string. -/
@[expose] def empty : LZSEFactorization α where
  factors := []
  valid := fun _ hi ↦ (Nat.not_lt_zero _ hi).elim

@[simp] theorem size_empty : (empty : LZSEFactorization α).size = 0 := by
  simp only [size, empty, List.length_nil]

@[simp] theorem expand_empty : (empty : LZSEFactorization α).expand = [] := by
  simp only [expand, factorStrs, size_empty, List.range_zero, List.map_nil, List.flatten_nil]

end LZSEFactorization

/-- Minimum LZSE factorization size `z_se^OPT(T)` (`main.tex:212`). -/
noncomputable def minLZSESize {α : Type*} (T : List α) : ℕ :=
  sInf { k : ℕ | ∃ F : LZSEFactorization α, F.expand = T ∧ F.size = k }

theorem exists_minLZSESize {α : Type*} (T : List α) :
    ∃ F : LZSEFactorization α, F.expand = T ∧ F.size = minLZSESize T :=
  Nat.sInf_mem (⟨T.length, LZSEFactorization.ofChars T, LZSEFactorization.expand_ofChars T,
    LZSEFactorization.size_ofChars T⟩ :
    { k : ℕ | ∃ F : LZSEFactorization α, F.expand = T ∧ F.size = k }.Nonempty)

theorem minLZSESize_le {α : Type*} {T : List α} (F : LZSEFactorization α)
    (h : F.expand = T) : minLZSESize T ≤ F.size :=
  Nat.sInf_le ⟨F, h, rfl⟩

end Papers.arxiv_2506_20107

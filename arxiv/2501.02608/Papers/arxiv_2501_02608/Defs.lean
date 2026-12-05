module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Basel Khouri, Yakir Vizel, "Revisiting
   DRUP-based Interpolants with CaDiCaL 2.0", arXiv:2501.02608,
   https://arxiv.org/abs/2501.02608. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Logics.Propositional.Defs
public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.Resolution
public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import Mathlib.Data.Finset.Max

import Mathlib.Data.Finset.Insert

/-!
# Core Definitions for DRUP-Based Interpolants (`arXiv:2501.02608`)

This module defines the propositional proof and interpolation concepts from Section 2 and
Section 3.1 of Basel Khouri and Yakir Vizel, *"Revisiting DRUP-based Interpolants with CaDiCaL 2.0"*
(`arXiv:2501.02608`), built directly on `Cslib.Logic.PL.{Literal, Clause, CNF, Proposition}` and
`Cslib.Logic.PL.{Clause.resolvent, CNF.Derives, CNF.IsProof}`.

## Main definitions

- `NonTaut`, `Subsumes`, `resolveOn`: non-tautological clauses, subsumption, and symmetric
  resolution over `Cslib.Logic.PL.Clause.resolvent` (`main.tex:193-199`).
- `IsResolutionDerivation`, `ChainResolves`, `DerivesTVRExact`, `DerivesTVR`, `IsChainDerivation`,
  `DerivationWitness`: resolution derivations, trivial resolution (`TVR`), chain resolution,
  chain derivations, and derivation witnesses (`main.tex:200-212`).
- `IsConsistentTrail`, `IsUnitClause`, `IsFalsifiedClause`, `UPDerives`, `UPConflict`, `HasRUP`:
  unit propagation, conflicts, and the Reverse Unit Propagation property (`def:rup`,
  `main.tex:214-223`).
- `DRUPStep`, `activeStep`, `activeBefore`, `IsValidDRUP`, `IsDRUPRefutation`: Delete Reverse
  Unit Propagation (DRUP) proofs and `k`-active clause databases (`main.tex:233-235`).
- `propEval`, `propVars`, `IsCraigInterpolant`: Boolean semantics of `Cslib.Logic.PL.Proposition`
  and Craig interpolants (`main.tex:238-245`).
- `ColoredCNF`, `ColoredCNF.minColor`, `ColoredCNF.maxColor`, `ColoredCNF.IsStriped`,
  `IsGeneralSequenceInterpolant`, `IsSequenceInterpolant`, `ClauseRange`: `N`-colored CNFs
  (`def:colored_cnf`, `main.tex:247-252`), variable min/max colors (`main.tex:254-262`), sequence
  interpolants (`main.tex:264-273`), and clause color ranges (`main.tex:308`).
-/

public section

namespace Papers.arxiv_2501_02608

open Cslib.Logic.PL

section ClausesAndResolution

variable {V : Type*}

/-- A clause is non-tautological if it contains no complementary pair of literals `l` and `¬l`
(`main.tex:198`). -/
def NonTaut (c : Clause V) : Prop :=
  ∀ l ∈ c, l.negate ∉ c

/-- Characterization of `NonTaut`. -/
theorem nonTaut_iff {c : Clause V} : NonTaut c ↔ ∀ l ∈ c, l.negate ∉ c := Iff.rfl

/-- Clause `c₁` subsumes `c₂` if every literal of `c₁` belongs to `c₂` (`main.tex:231`). -/
def Subsumes (c₁ c₂ : Clause V) : Prop :=
  ∀ l ∈ c₁, l ∈ c₂

/-- Characterization of `Subsumes`. -/
theorem subsumes_iff {c₁ c₂ : Clause V} : Subsumes c₁ c₂ ↔ ∀ l ∈ c₁, l ∈ c₂ := Iff.rfl

/-- Empty clause is non-tautological. -/
@[simp] theorem nonTaut_nil : NonTaut ([] : Clause V) := fun _ hl ↦ by
  simp at hl

/-- A subclause of a non-tautological clause is non-tautological. -/
theorem nonTaut_of_subsumes {c₁ c₂ : Clause V} (hsub : Subsumes c₁ c₂) (hnt : NonTaut c₂) :
    NonTaut c₁ := fun l hl hneg ↦
  hnt l (hsub l hl) (hsub l.negate hneg)

/-- Subsumption is reflexive. -/
@[simp] theorem subsumes_refl (c : Clause V) : Subsumes c c := fun _ hl ↦ hl

/-- Subsumption is transitive. -/
theorem subsumes_trans {c₁ c₂ c₃ : Clause V} (h₁ : Subsumes c₁ c₂) (h₂ : Subsumes c₂ c₃) :
    Subsumes c₁ c₃ := fun l hl ↦ h₂ l (h₁ l hl)

/-- The empty clause subsumes every clause. -/
@[simp] theorem subsumes_nil_left (c : Clause V) : Subsumes [] c := fun _ hl ↦ by
  simp at hl

/-- Only the empty clause subsumes the empty clause. -/
theorem eq_nil_of_subsumes_nil {c : Clause V} (h : Subsumes c []) : c = [] := by
  cases c with
  | nil => rfl
  | cons l _ => exact absurd (h l List.mem_cons_self) (List.not_mem_nil)

/-- If `c₁` subsumes `c₂` and `c₁` evaluates to `true`, then `c₂` evaluates to `true`. -/
theorem eval_of_subsumes {c₁ c₂ : Clause V} {σ : V → Bool} (hsub : Subsumes c₁ c₂)
    (heval : c₁.eval σ = true) : c₂.eval σ = true := by
  rw [Clause.eval_eq_true_iff] at heval ⊢
  obtain ⟨l, hl, hσ⟩ := heval
  exact ⟨l, hsub l hl, hσ⟩

/-- Symmetric resolution of `c₁` (containing `l`) and `c₂` (containing `l.negate`) on literal `l`,
delegating directly to `Cslib.Logic.PL.Clause.resolvent` (`main.tex:197-198`). -/
@[expose] def resolveOn [DecidableEq V] (c₁ c₂ : Clause V) (l : Literal V) : Clause V :=
  if l.2 then c₁.resolvent c₂ l.1 else c₂.resolvent c₁ l.1

/-- `resolveOn` on a positive literal `(v, true)`. -/
@[simp] theorem resolveOn_true [DecidableEq V] (c₁ c₂ : Clause V) (v : V) :
    resolveOn c₁ c₂ (v, true) = c₁.resolvent c₂ v := rfl

/-- `resolveOn` on a negative literal `(v, false)`. -/
@[simp] theorem resolveOn_false [DecidableEq V] (c₁ c₂ : Clause V) (v : V) :
    resolveOn c₁ c₂ (v, false) = c₂.resolvent c₁ v := rfl

/-- Membership characterization for `resolveOn`. -/
theorem mem_resolveOn [DecidableEq V] {c₁ c₂ : Clause V} {l m : Literal V} :
    m ∈ resolveOn c₁ c₂ l ↔ (m ∈ c₁ ∧ m ≠ l) ∨ (m ∈ c₂ ∧ m ≠ l.negate) := by
  rcases l with ⟨v, b⟩
  cases b <;> simp only [resolveOn, Clause.mem_resolvent, Std.Sat.Literal.negate,
    Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
  exact or_comm

/-- Soundness of symmetric resolution (`main.tex:198`): if `σ` satisfies both parents, it
satisfies their resolvent. -/
theorem eval_resolveOn [DecidableEq V] {σ : V → Bool} {c₁ c₂ : Clause V} (l : Literal V)
    (h₁ : c₁.eval σ = true) (h₂ : c₂.eval σ = true) : (resolveOn c₁ c₂ l).eval σ = true := by
  rcases l with ⟨v, b⟩
  cases b
  · simp only [resolveOn, Bool.false_eq_true, ↓reduceIte]
    exact Clause.eval_resolvent v h₂ h₁
  · simp only [resolveOn, ↓reduceIte]
    exact Clause.eval_resolvent v h₁ h₂

/-- Adding a resolvent of two clauses of `G` preserves CNF evaluation (`main.tex:198`). -/
theorem eval_cons_resolveOn [DecidableEq V] {G : CNF V} {c₁ c₂ : Clause V} (h₁ : c₁ ∈ G)
    (h₂ : c₂ ∈ G) (l : Literal V) (σ : V → Bool) :
    CNF.eval σ (resolveOn c₁ c₂ l :: G) = G.eval σ := by
  rw [CNF.eval_cons]
  cases hG : G.eval σ with
  | false => simp
  | true =>
    have hc₁ : c₁.eval σ = true := (CNF.eval_eq_true_iff σ G).1 hG c₁ h₁
    have hc₂ : c₂.eval σ = true := (CNF.eval_eq_true_iff σ G).1 hG c₂ h₂
    simp [eval_resolveOn l hc₁ hc₂]

/-- `CNF.Derives` is closed under `resolveOn`. -/
theorem derives_resolveOn [DecidableEq V] {G : CNF V} {c₁ c₂ : Clause V} {l : Literal V}
    (h₁ : G.Derives c₁) (h₂ : G.Derives c₂) (hl₁ : l ∈ c₁) (hl₂ : l.negate ∈ c₂) :
    G.Derives (resolveOn c₁ c₂ l) := by
  rcases l with ⟨v, b⟩
  cases b
  · simp only [resolveOn, Bool.false_eq_true, ↓reduceIte]
    exact CNF.Derives.resolvent v h₂ h₁ hl₂ hl₁
  · simp only [resolveOn, ↓reduceIte]
    exact CNF.Derives.resolvent v h₁ h₂ hl₁ hl₂

/-- `CNF.IsProof` is closed under `resolveOn`. -/
theorem isProof_cons_resolveOn [DecidableEq V] {G : CNF V} {ls : List (Clause V)}
    {c₁ c₂ : Clause V} {l : Literal V} (hp : G.IsProof ls) (h₁ : c₁ ∈ ls) (h₂ : c₂ ∈ ls)
    (hl₁ : l ∈ c₁) (hl₂ : l.negate ∈ c₂) :
    G.IsProof (resolveOn c₁ c₂ l :: ls) := by
  rcases l with ⟨v, b⟩
  cases b
  · simp only [resolveOn, Bool.false_eq_true, ↓reduceIte]
    exact CNF.IsProof.resolvent v hp h₂ h₁ hl₂ hl₁
  · simp only [resolveOn, ↓reduceIte]
    exact CNF.IsProof.resolvent v hp h₁ h₂ hl₁ hl₂

/-- A forward-ordered resolution derivation `π = [α₁, ..., αₙ]` from `G` (`main.tex:200`). -/
def IsResolutionDerivation [DecidableEq V] (G : CNF V) (π : List (Clause V)) : Prop :=
  ∀ (k : ℕ) (hk : k < π.length),
    π[k] ∈ G ∨ ∃ (i : ℕ) (hi : i < k) (j : ℕ) (hj : j < k) (l : Literal V),
      l ∈ π[i]'(Nat.lt_trans hi hk) ∧
      l.negate ∈ π[j]'(Nat.lt_trans hj hk) ∧
      π[k] = resolveOn (π[i]'(Nat.lt_trans hi hk)) (π[j]'(Nat.lt_trans hj hk)) l

/-- Characterization of `IsResolutionDerivation`. -/
theorem isResolutionDerivation_iff [DecidableEq V] {G : CNF V} {π : List (Clause V)} :
    IsResolutionDerivation G π ↔
      ∀ (k : ℕ) (hk : k < π.length),
        π[k] ∈ G ∨ ∃ (i : ℕ) (hi : i < k) (j : ℕ) (hj : j < k) (l : Literal V),
          l ∈ π[i]'(Nat.lt_trans hi hk) ∧
          l.negate ∈ π[j]'(Nat.lt_trans hj hk) ∧
          π[k] = resolveOn (π[i]'(Nat.lt_trans hi hk)) (π[j]'(Nat.lt_trans hj hk)) l :=
  Iff.rfl

/-- Forward resolution derivations coincide with reversed `Cslib.Logic.PL.CNF.IsProof` lists. -/
theorem isResolutionDerivation_iff_isProof_reverse [DecidableEq V] {G : CNF V}
    {π : List (Clause V)} :
    IsResolutionDerivation G π ↔ G.IsProof π.reverse := by
  induction π using List.reverseRecOn with
  | nil =>
    constructor
    · intro _; exact CNF.IsProof.nil
    · intro _ k hk; simp at hk
  | append_singleton xs c ih =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
    constructor
    · intro h
      have hxs : IsResolutionDerivation G xs := by
        intro k hk
        have h' := h k (by simp; omega)
        simp only [List.getElem_append_left hk] at h'
        rcases h' with hc | ⟨i, hi, j, hj, l, hl₁, hl₂, heq⟩
        · exact Or.inl hc
        · refine Or.inr ⟨i, hi, j, hj, l, ?_, ?_, ?_⟩
          · simpa [List.getElem_append_left (Nat.lt_trans hi hk)] using hl₁
          · simpa [List.getElem_append_left (Nat.lt_trans hj hk)] using hl₂
          · simpa [List.getElem_append_left (Nat.lt_trans hi hk),
              List.getElem_append_left (Nat.lt_trans hj hk)] using heq
      have hp : G.IsProof xs.reverse := ih.1 hxs
      have hlast := h xs.length (by simp)
      simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton] at hlast
      rcases hlast with hc | ⟨i, hi, j, hj, l, hl₁, hl₂, heq⟩
      · exact CNF.IsProof.mem hp hc
      · rw [heq]
        have hi' : xs[i] ∈ xs.reverse := List.mem_reverse.2 (List.getElem_mem hi)
        have hj' : xs[j] ∈ xs.reverse := List.mem_reverse.2 (List.getElem_mem hj)
        have hl₁' : l ∈ xs[i] := by simpa [List.getElem_append_left hi] using hl₁
        have hl₂' : l.negate ∈ xs[j] := by simpa [List.getElem_append_left hj] using hl₂
        simpa [List.getElem_append_left hi, List.getElem_append_left hj] using
          isProof_cons_resolveOn hp hi' hj' hl₁' hl₂'
    · intro hp
      cases hp with
      | mem hp' hc =>
        have hxs := ih.2 hp'
        intro k hk
        simp only [List.length_append, List.length_singleton] at hk
        by_cases hlt : k < xs.length
        · simp only [List.getElem_append_left hlt]
          rcases hxs k hlt with hmem | ⟨i, hi, j, hj, l, hl₁, hl₂, heq⟩
          · exact Or.inl hmem
          · refine Or.inr ⟨i, hi, j, hj, l, ?_, ?_, ?_⟩
            · simpa [List.getElem_append_left (Nat.lt_trans hi hlt)] using hl₁
            · simpa [List.getElem_append_left (Nat.lt_trans hj hlt)] using hl₂
            · simpa [List.getElem_append_left (Nat.lt_trans hi hlt),
                List.getElem_append_left (Nat.lt_trans hj hlt)] using heq
        · have hkeq : k = xs.length := by omega
          subst hkeq
          left
          simpa using hc
      | resolvent v hp' h₁ h₂ hv₁ hv₂ =>
        have hxs := ih.2 hp'
        intro k hk
        simp only [List.length_append, List.length_singleton] at hk
        by_cases hlt : k < xs.length
        · simp only [List.getElem_append_left hlt]
          rcases hxs k hlt with hmem | ⟨i, hi, j, hj, l, hl₁, hl₂, heq⟩
          · exact Or.inl hmem
          · refine Or.inr ⟨i, hi, j, hj, l, ?_, ?_, ?_⟩
            · simpa [List.getElem_append_left (Nat.lt_trans hi hlt)] using hl₁
            · simpa [List.getElem_append_left (Nat.lt_trans hj hlt)] using hl₂
            · simpa [List.getElem_append_left (Nat.lt_trans hi hlt),
                List.getElem_append_left (Nat.lt_trans hj hlt)] using heq
        · have hkeq : k = xs.length := by omega
          subst hkeq
          right
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_reverse.1 h₁)
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_reverse.1 h₂)
          refine ⟨i, hi, j, hj, (v, true), ?_, ?_, ?_⟩
          · simpa [List.getElem_append_left hi] using hv₁
          · simpa [List.getElem_append_left hj, Std.Sat.Literal.negate] using hv₂
          · simp [List.getElem_append_left hi, List.getElem_append_left hj, resolveOn]

/-- Trivial (chain) resolution `α₁, ..., αₖ ⊢_TVR^xs α` (`main.tex:201-202`): a linear sequence of
resolutions with pairwise distinct pivots, resolving the running clause with each subsequent input
clause in the chain. Note that a chain of `k ≥ 1` clauses uses `k - 1` pivots. -/
inductive ChainResolves [DecidableEq V] : List (Clause V) → List V → Clause V → Prop
  /-- A single-clause chain resolves trivially to itself with zero pivots. -/
  | single (c : Clause V) : ChainResolves [c] [] c
  /-- Resolve the first two clauses on pivot `x` (not reused later) and continue along the chain. -/
  | step {c₀ c₁ : Clause V} {cs : List (Clause V)} {x : V} {b : Bool}
      {xs : List V} {α : Clause V}
      (h0 : (x, b) ∈ c₀) (h1 : (x, !b) ∈ c₁) (hx : x ∉ xs)
      (htail : ChainResolves (resolveOn c₀ c₁ (x, b) :: cs) xs α) :
      ChainResolves (c₀ :: c₁ :: cs) (x :: xs) α

namespace ChainResolves

variable [DecidableEq V]

/-- Every chain resolution has pairwise distinct pivots. -/
theorem nodup_pivots {chain : List (Clause V)} {pivots : List V} {α : Clause V}
    (h : ChainResolves chain pivots α) : pivots.Nodup := by
  induction h with
  | single _ => exact List.nodup_nil
  | step _ _ hx _ ih => exact List.nodup_cons.2 ⟨hx, ih⟩

/-- A chain of `k` clauses has `k - 1` pivots (`chain.length = pivots.length + 1`). -/
theorem length_eq {chain : List (Clause V)} {pivots : List V} {α : Clause V}
    (h : ChainResolves chain pivots α) : chain.length = pivots.length + 1 := by
  induction h with
  | single _ => rfl
  | step _ _ _ _ ih => simp at ih ⊢; omega

/-- A chain resolution is nonempty. -/
theorem chain_ne_nil {chain : List (Clause V)} {pivots : List V} {α : Clause V}
    (h : ChainResolves chain pivots α) : chain ≠ [] := by
  cases h <;> simp

/-- Soundness of chain resolution: any assignment satisfying every clause in the chain satisfies
the derived clause `α`. -/
theorem eval_eq_true {chain : List (Clause V)} {pivots : List V} {α : Clause V}
    (h : ChainResolves chain pivots α) {σ : V → Bool}
    (hchain : ∀ c ∈ chain, c.eval σ = true) : α.eval σ = true := by
  induction h with
  | single c => exact hchain c List.mem_cons_self
  | step _ _ _ _ ih =>
    apply ih
    intro d hd
    rcases List.mem_cons.1 hd with rfl | hd'
    · exact eval_resolveOn _
        (hchain _ List.mem_cons_self)
        (hchain _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact hchain d (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd'))

/-- Every clause derived by chain resolution from clauses of `G` is derivable by resolution. -/
theorem derives {G : CNF V} {chain : List (Clause V)} {pivots : List V} {α : Clause V}
    (h : ChainResolves chain pivots α) (hG : ∀ c ∈ chain, G.Derives c) : G.Derives α := by
  induction h with
  | single c => exact hG c List.mem_cons_self
  | step h0 h1 _ _ ih =>
    apply ih
    intro d hd
    rcases List.mem_cons.1 hd with rfl | hd'
    · exact derives_resolveOn
        (hG _ List.mem_cons_self)
        (hG _ (List.mem_cons_of_mem _ List.mem_cons_self))
        h0 h1
    · exact hG d (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd'))

/-- Appending one resolution step at the right end of a chain preserves `ChainResolves`. -/
theorem snoc {chain : List (Clause V)} {pivots : List V} {r c : Clause V} {x : V} {b : Bool}
    (h : ChainResolves chain pivots r) (hr : (x, b) ∈ r) (hc : (x, !b) ∈ c) (hx : x ∉ pivots) :
    ChainResolves (chain ++ [c]) (pivots ++ [x]) (resolveOn r c (x, b)) := by
  induction h with
  | single c₀ =>
    exact ChainResolves.step hr hc (List.not_mem_nil) (ChainResolves.single _)
  | @step c₀ c₁ cs x' b' xs α h0 h1 hne _ ih =>
    have hx' : x ∉ xs := fun hm ↦ hx (List.mem_cons_of_mem _ hm)
    have hne' : x' ∉ xs ++ [x] := by
      intro hm
      rcases List.mem_append.1 hm with hm' | hm'
      · exact hne hm'
      · rw [List.mem_singleton] at hm'
        exact hx (hm' ▸ List.mem_cons_self)
    exact ChainResolves.step h0 h1 hne' (ih hr hx')

end ChainResolves

/-- Exact trivial-resolution derivability (`G ⊢_TVR^exact c`, without weakening). -/
def DerivesTVRExact [DecidableEq V] (G : CNF V) (c : Clause V) : Prop :=
  ∃ chain pivots, (∀ d ∈ chain, d ∈ G) ∧ ChainResolves chain pivots c

/-- Characterization of `DerivesTVRExact`. -/
theorem derivesTVRExact_iff [DecidableEq V] {G : CNF V} {c : Clause V} :
    DerivesTVRExact G c ↔ ∃ chain pivots, (∀ d ∈ chain, d ∈ G) ∧ ChainResolves chain pivots c :=
  Iff.rfl

/-- Trivial-resolution derivability up to subsumption (`G ⊢_TVR c`, matching `main.tex:227-231`):
some subclause `c'` of `c` is derivable from `G` by trivial resolution. -/
def DerivesTVR [DecidableEq V] (G : CNF V) (c : Clause V) : Prop :=
  ∃ c', DerivesTVRExact G c' ∧ Subsumes c' c

/-- Characterization of `DerivesTVR`. -/
theorem derivesTVR_iff [DecidableEq V] {G : CNF V} {c : Clause V} :
    DerivesTVR G c ↔ ∃ c', DerivesTVRExact G c' ∧ Subsumes c' c :=
  Iff.rfl

/-- Exact TVR derivability implies subsumptive TVR derivability. -/
theorem DerivesTVRExact.toDerivesTVR [DecidableEq V] {G : CNF V} {c : Clause V}
    (h : DerivesTVRExact G c) : DerivesTVR G c :=
  ⟨c, h, subsumes_refl c⟩

/-- For the empty clause, subsumptive and exact TVR derivability coincide. -/
theorem derivesTVR_nil_iff_exact [DecidableEq V] {G : CNF V} :
    DerivesTVR G [] ↔ DerivesTVRExact G [] := by
  constructor
  · rintro ⟨c', hc', hsub⟩
    rwa [eq_nil_of_subsumes_nil hsub] at hc'
  · exact DerivesTVRExact.toDerivesTVR

/-- A chain derivation `π = (α₁, ..., αₙ)` from `G` (`main.tex:203`): each clause is either in `G`
or derived by chain resolution from preceding clauses. -/
def IsChainDerivation [DecidableEq V] (G : CNF V) (π : List (Clause V)) : Prop :=
  ∀ (k : ℕ) (hk : k < π.length),
    π[k] ∈ G ∨ ∃ chain pivots, (∀ d ∈ chain, d ∈ π.take k) ∧ ChainResolves chain pivots π[k]

/-- A derivation witness `D` for a chain derivation `π` from `G` (`main.tex:204-210`), mapping
each step index to a sequence of earlier clauses (`[]` for initial clauses of `G`, and a valid
chain resolution derivation otherwise). -/
structure DerivationWitness [DecidableEq V] (G : CNF V) (π : List (Clause V)) where
  /-- Sub-sequence of earlier clauses deriving `π[k]` (`[]` if `π[k]` is initial). -/
  chain : Fin π.length → List (Clause V)
  /-- Chain pivots for step `k`. -/
  pivots : Fin π.length → List V
  /-- Every clause referenced by `chain k` appears strictly earlier in `π`. -/
  chain_earlier : ∀ k : Fin π.length, ∀ d ∈ chain k, d ∈ π.take k.val
  /-- Equation (1) (`main.tex:208`): `D(α) = [] ⇒ α` is initial (`α ∈ G`). -/
  empty_imp_initial : ∀ k : Fin π.length, chain k = [] → π[k.val] ∈ G
  /-- Equation (2) (`main.tex:209`): `D(α) ≠ [] ⇒ D(α) ⊢_TVR α`. -/
  nonempty_imp_tvr : ∀ k : Fin π.length, chain k ≠ [] →
    ChainResolves (chain k) (pivots k) π[k.val]

/-- A derivation witness immediately certifies that `π` is a chain derivation from `G`. -/
theorem DerivationWitness.isChainDerivation [DecidableEq V] {G : CNF V} {π : List (Clause V)}
    (W : DerivationWitness G π) : IsChainDerivation G π := by
  intro k hk
  let idx : Fin π.length := ⟨k, hk⟩
  by_cases hnil : W.chain idx = []
  · exact Or.inl (W.empty_imp_initial idx hnil)
  · exact Or.inr ⟨W.chain idx, W.pivots idx, W.chain_earlier idx, W.nonempty_imp_tvr idx hnil⟩

end ClausesAndResolution

section UnitPropagationAndRUP

variable {V : Type*}

/-- A partial assignment trail `τ` is consistent if it contains no complementary pair of literals.
-/
def IsConsistentTrail (τ : List (Literal V)) : Prop :=
  ∀ l ∈ τ, l.negate ∉ τ

/-- Characterization of `IsConsistentTrail`. -/
theorem isConsistentTrail_iff {τ : List (Literal V)} :
    IsConsistentTrail τ ↔ ∀ l ∈ τ, l.negate ∉ τ :=
  Iff.rfl

/-- The empty trail is consistent. -/
@[simp] theorem isConsistentTrail_nil : IsConsistentTrail ([] : List (Literal V)) := fun _ hl ↦ by
  simp at hl

/-- A clause `c` is non-tautological iff its negated literal list `c.map negate` is consistent. -/
theorem isConsistentTrail_map_negate_iff {c : Clause V} :
    IsConsistentTrail (c.map Std.Sat.Literal.negate) ↔ NonTaut c := by
  constructor
  · intro h l hl hneg
    have h1 : l.negate ∈ c.map Std.Sat.Literal.negate := List.mem_map_of_mem hl
    have h2 : l.negate.negate ∈ c.map Std.Sat.Literal.negate := by
      rw [negate_negate]
      simpa [negate_negate] using List.mem_map_of_mem (f := Std.Sat.Literal.negate) hneg
    exact h l.negate h1 h2
  · intro h l hl hneg
    rw [List.mem_map] at hl hneg
    obtain ⟨m₁, hm₁, rfl⟩ := hl
    obtain ⟨m₂, hm₂, heq⟩ := hneg
    rw [negate_negate] at heq
    have hm₂' : m₁.negate ∈ c := by
      have : m₂ = m₁.negate := by
        calc m₂ = m₂.negate.negate := (negate_negate m₂).symm
          _ = m₁.negate := congrArg Std.Sat.Literal.negate heq
      rwa [← this]
    exact h m₁ hm₁ hm₂'

/-- Clause `c` is a unit clause with unit literal `l` under partial assignment `τ`
(`main.tex:214`). -/
def IsUnitClause (τ : List (Literal V)) (c : Clause V) (l : Literal V) : Prop :=
  l ∈ c ∧ l ∉ τ ∧ l.negate ∉ τ ∧ ∀ l' ∈ c, l' ≠ l → l' ∉ τ ∧ l'.negate ∈ τ

/-- Characterization of `IsUnitClause`. -/
theorem isUnitClause_iff {τ : List (Literal V)} {c : Clause V} {l : Literal V} :
    IsUnitClause τ c l ↔
      l ∈ c ∧ l ∉ τ ∧ l.negate ∉ τ ∧ ∀ l' ∈ c, l' ≠ l → l' ∉ τ ∧ l'.negate ∈ τ :=
  Iff.rfl

/-- Clause `c` is falsified under partial assignment `τ`: every literal of `c` has its negation
in `τ`. -/
def IsFalsifiedClause (τ : List (Literal V)) (c : Clause V) : Prop :=
  ∀ l ∈ c, l.negate ∈ τ

/-- Characterization of `IsFalsifiedClause`. -/
theorem isFalsifiedClause_iff {τ : List (Literal V)} {c : Clause V} :
    IsFalsifiedClause τ c ↔ ∀ l ∈ c, l.negate ∈ τ :=
  Iff.rfl

/-- Declarative closure of Unit Propagation (BCP) from CNF `G` and initial partial assignment `τ₀`
(`main.tex:214-215`). -/
inductive UPDerives (G : CNF V) (τ₀ : List (Literal V)) : Literal V → Prop
  /-- Every literal initially in `τ₀` is derived. -/
  | init {l : Literal V} (hl : l ∈ τ₀) : UPDerives G τ₀ l
  /-- If all literals of `d ∈ G` other than `l` are falsified, then `l` is propagated. -/
  | unit {d : Clause V} {l : Literal V} (hd : d ∈ G) (hl : l ∈ d)
      (hfalse : ∀ m ∈ d, m ≠ l → UPDerives G τ₀ m.negate) :
      UPDerives G τ₀ l

/-- Unit Propagation derives a conflict from `G` and `τ₀` (`main.tex:215`): either both `l` and
`¬l` are derived, or some clause `d ∈ G` (such as `[]`) has all its literals falsified. -/
inductive UPConflict (G : CNF V) (τ₀ : List (Literal V)) : Prop
  /-- Complementary literals `l` and `¬l` are both derived. -/
  | complementary {l : Literal V} (h₁ : UPDerives G τ₀ l) (h₂ : UPDerives G τ₀ l.negate) :
      UPConflict G τ₀
  /-- Every literal of a clause `d ∈ G` is falsified by UP. -/
  | falsified {d : Clause V} (hd : d ∈ G) (hfalse : ∀ l ∈ d, UPDerives G τ₀ l.negate) :
      UPConflict G τ₀

/-- Monotonicity of `UPDerives` in both the CNF formula and the initial trail. -/
theorem UPDerives.mono {G₁ G₂ : CNF V} {τ₁ τ₂ : List (Literal V)} {l : Literal V}
    (h : UPDerives G₁ τ₁ l) (hG : G₁ ⊆ G₂) (hτ : τ₁ ⊆ τ₂) : UPDerives G₂ τ₂ l := by
  induction h with
  | init hl => exact UPDerives.init (hτ hl)
  | unit hd hl _ ih => exact UPDerives.unit (hG hd) hl ih

/-- Monotonicity of `UPConflict` in both the CNF formula and the initial trail. -/
theorem UPConflict.mono {G₁ G₂ : CNF V} {τ₁ τ₂ : List (Literal V)}
    (h : UPConflict G₁ τ₁) (hG : G₁ ⊆ G₂) (hτ : τ₁ ⊆ τ₂) : UPConflict G₂ τ₂ := by
  cases h with
  | complementary h₁ h₂ => exact UPConflict.complementary (h₁.mono hG hτ) (h₂.mono hG hτ)
  | falsified hd hf => exact UPConflict.falsified (hG hd) (fun l hl ↦ (hf l hl).mono hG hτ)

/-- **Definition (RUP)** (`def:rup`, `main.tex:221-223`): clause `c` has the Reverse Unit
Propagation (RUP) property with respect to `G` (`G ⊢_UP c`) if UP derives a conflict from `G`
under the negated literals of `c`. -/
def HasRUP (G : CNF V) (c : Clause V) : Prop :=
  UPConflict G (c.map Std.Sat.Literal.negate)

/-- Characterization of `HasRUP`. -/
theorem hasRUP_iff {G : CNF V} {c : Clause V} :
    HasRUP G c ↔ UPConflict G (c.map Std.Sat.Literal.negate) :=
  Iff.rfl

/-- `HasRUP` is monotone in the clause database `G`. -/
theorem HasRUP.mono {G₁ G₂ : CNF V} {c : Clause V} (h : HasRUP G₁ c) (hG : G₁ ⊆ G₂) :
    HasRUP G₂ c :=
  UPConflict.mono h hG (List.Subset.refl _)

/-- `HasRUP` is monotone under clause subsumption: if `c₁ ⊆ c₂` and `G ⊢_UP c₁`, then
`G ⊢_UP c₂`. -/
theorem HasRUP.of_subsumes {G : CNF V} {c₁ c₂ : Clause V} (h : HasRUP G c₁)
    (hsub : Subsumes c₁ c₂) : HasRUP G c₂ :=
  UPConflict.mono h (List.Subset.refl _) (fun _ hl ↦ by
    rw [List.mem_map] at hl ⊢
    obtain ⟨m, hm, rfl⟩ := hl
    exact ⟨m, hsub m hm, rfl⟩)

end UnitPropagationAndRUP

section DRUP

variable {V : Type*}

/-- One step `(α, d)` of a DRUP proof (`main.tex:233`), where `deleted = false` adds clause `α`
and `deleted = true` deletes clause `α` from the active clause database. -/
@[ext] structure DRUPStep (V : Type*) where
  /-- Clause added or deleted at this proof step. -/
  clause : Clause V
  /-- Boolean flag (`true` = deleted/`garbage`, `false` = active/added). -/
  deleted : Bool
deriving DecidableEq

/-- Update the active clause list with one DRUP step (`main.tex:233`). -/
@[expose] def activeStep [DecidableEq V] (active : CNF V) (s : DRUPStep V) : CNF V :=
  if s.deleted then active.filter (· ≠ s.clause) else s.clause :: active

/-- `activeStep` on a deletion step filters out `s.clause`. -/
theorem activeStep_of_deleted [DecidableEq V] (active : CNF V) {s : DRUPStep V}
    (h : s.deleted = true) : activeStep active s = active.filter (· ≠ s.clause) := by
  simp [activeStep, h]

/-- `activeStep` on an addition step prepends `s.clause`. -/
theorem activeStep_of_added [DecidableEq V] (active : CNF V) {s : DRUPStep V}
    (h : s.deleted = false) : activeStep active s = s.clause :: active := by
  simp [activeStep, h]

/-- The `k`-active clause database before step `k` of DRUP proof `π` on original formula `G`
(`main.tex:233, 339`). -/
@[expose] def activeBefore [DecidableEq V] (G : CNF V) (π : List (DRUPStep V)) (k : ℕ) : CNF V :=
  (π.take k).foldl activeStep G

/-- Initially (`k = 0`), the active clause database is `G`. -/
@[simp] theorem activeBefore_zero [DecidableEq V] (G : CNF V) (π : List (DRUPStep V)) :
    activeBefore G π 0 = G := rfl

/-- Advancing `activeBefore` by one step applies `activeStep` with `π[m]`. -/
theorem activeBefore_succ [DecidableEq V] (G : CNF V) (π : List (DRUPStep V)) {m : ℕ}
    (hm : m < π.length) :
    activeBefore G π (m + 1) = activeStep (activeBefore G π m) π[m] := by
  rw [activeBefore, activeBefore, List.take_succ_eq_append_getElem hm, List.foldl_append]
  rfl

/-- `activeStep` preserves subset inclusion of active clause databases. -/
theorem activeStep_subset [DecidableEq V] {A B : CNF V} (hAB : A ⊆ B) (s : DRUPStep V) :
    activeStep A s ⊆ activeStep B s := by
  intro c hc
  unfold activeStep at hc ⊢
  cases hd : s.deleted
  · simp only [hd, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hc ⊢
    exact hc.imp_right (fun h ↦ hAB h)
  · simp only [hd, ↓reduceIte, List.mem_filter] at hc ⊢
    exact ⟨hAB hc.1, hc.2⟩

/-- `activeBefore` is monotone in the initial formula `G`. -/
theorem activeBefore_subset [DecidableEq V] {G₁ G₂ : CNF V} (hG : G₁ ⊆ G₂)
    (π : List (DRUPStep V)) (k : ℕ) : activeBefore G₁ π k ⊆ activeBefore G₂ π k := by
  unfold activeBefore
  generalize π.take k = pref
  induction pref generalizing G₁ G₂ with
  | nil => exact hG
  | cons s rest ih => exact ih (activeStep_subset hG s)

/-- Validity of a DRUP proof sequence `π` from original CNF `G` (`main.tex:233, 339`): every
non-deleted step is either an original clause of `G` or has the RUP property with respect to the
`k`-active clauses. -/
def IsValidDRUP [DecidableEq V] (G : CNF V) (π : List (DRUPStep V)) : Prop :=
  ∀ (k : ℕ) (hk : k < π.length),
    (π[k]).deleted = false →
      (π[k]).clause ∈ G ∨ HasRUP (activeBefore G π k) (π[k]).clause

/-- Characterization of `IsValidDRUP`. -/
theorem isValidDRUP_iff [DecidableEq V] {G : CNF V} {π : List (DRUPStep V)} :
    IsValidDRUP G π ↔
      ∀ (k : ℕ) (hk : k < π.length),
        (π[k]).deleted = false →
          (π[k]).clause ∈ G ∨ HasRUP (activeBefore G π k) (π[k]).clause :=
  Iff.rfl

/-- A valid DRUP proof of unsatisfiability of `G` (`main.tex:233`): valid DRUP sequence ending in
`(□, ⊥)`. -/
def IsDRUPRefutation [DecidableEq V] (G : CNF V) (π : List (DRUPStep V)) : Prop :=
  IsValidDRUP G π ∧ π.getLast? = some ⟨[], false⟩

/-- Characterization of `IsDRUPRefutation`. -/
theorem isDRUPRefutation_iff [DecidableEq V] {G : CNF V} {π : List (DRUPStep V)} :
    IsDRUPRefutation G π ↔ IsValidDRUP G π ∧ π.getLast? = some ⟨[], false⟩ :=
  Iff.rfl

/-- Monotonicity of valid DRUP proofs under adding clauses to `G`. -/
theorem IsValidDRUP.mono [DecidableEq V] {G₁ G₂ : CNF V} {π : List (DRUPStep V)}
    (h : IsValidDRUP G₁ π) (hG : G₁ ⊆ G₂) : IsValidDRUP G₂ π := by
  intro k hk hdel
  rcases h k hk hdel with hmem | hrup
  · exact Or.inl (hG hmem)
  · exact Or.inr (hrup.mono (activeBefore_subset hG π k))

/-- Monotonicity of DRUP refutations under adding clauses to `G` (`main.tex:378-383`). -/
theorem IsDRUPRefutation.mono [DecidableEq V] {G₁ G₂ : CNF V} {π : List (DRUPStep V)}
    (h : IsDRUPRefutation G₁ π) (hG : G₁ ⊆ G₂) : IsDRUPRefutation G₂ π :=
  ⟨h.1.mono hG, h.2⟩

end DRUP

section InterpolationAndColors

variable {V : Type*}

/-- Boolean evaluation of a propositional formula `Cslib.Logic.PL.Proposition V`. -/
@[expose] def propEval (σ : V → Bool) : Proposition V → Bool
  | .atom v => σ v
  | .falsum => false
  | .and a b => propEval σ a && propEval σ b
  | .or a b => propEval σ a || propEval σ b
  | .imp a b => !propEval σ a || propEval σ b

/-- Evaluation of `⊥` (`Proposition.falsum`). -/
@[simp] theorem propEval_falsum (σ : V → Bool) : propEval σ .falsum = false := rfl

/-- Evaluation of `⊥` (`Bot.bot`). -/
@[simp] theorem propEval_bot (σ : V → Bool) : propEval σ (⊥ : Proposition V) = false := rfl

/-- Evaluation of `⊤` (`Proposition.verum`). -/
theorem propEval_verum (σ : V → Bool) : propEval σ Proposition.verum = true := rfl

/-- Evaluation of `Proposition.atom`. -/
@[simp] theorem propEval_atom (σ : V → Bool) (v : V) : propEval σ (.atom v) = σ v := rfl

/-- Evaluation of `Proposition.and`. -/
@[simp] theorem propEval_and (σ : V → Bool) (a b : Proposition V) :
    propEval σ (.and a b) = (propEval σ a && propEval σ b) := rfl

/-- Evaluation of `Proposition.or`. -/
@[simp] theorem propEval_or (σ : V → Bool) (a b : Proposition V) :
    propEval σ (.or a b) = (propEval σ a || propEval σ b) := rfl

/-- Evaluation of `Proposition.imp`. -/
@[simp] theorem propEval_imp (σ : V → Bool) (a b : Proposition V) :
    propEval σ (.imp a b) = (!propEval σ a || propEval σ b) := rfl

/-- Evaluation of `Proposition.neg`. -/
theorem propEval_neg (σ : V → Bool) (a : Proposition V) :
    propEval σ a.neg = !propEval σ a := by
  simp [propEval]

/-- Set of propositional variables occurring in a `Cslib.Logic.PL.Proposition V`. -/
@[expose] def propVars [DecidableEq V] : Proposition V → Finset V
  | .atom v => {v}
  | .falsum => ∅
  | .and a b => propVars a ∪ propVars b
  | .or a b => propVars a ∪ propVars b
  | .imp a b => propVars a ∪ propVars b

/-- `⊥` has no variables. -/
@[simp] theorem propVars_falsum [DecidableEq V] : propVars (.falsum : Proposition V) = ∅ := rfl

/-- `⊥` (`Bot.bot`) has no variables. -/
@[simp] theorem propVars_bot [DecidableEq V] : propVars (⊥ : Proposition V) = ∅ := rfl

/-- `⊤` has no variables. -/
theorem propVars_verum [DecidableEq V] :
    propVars (Proposition.verum : Proposition V) = ∅ := by
  simp [propVars]

/-- Variables of an atom. -/
@[simp] theorem propVars_atom [DecidableEq V] (v : V) : propVars (.atom v) = {v} := rfl

/-- Variables of a conjunction. -/
@[simp] theorem propVars_and [DecidableEq V] (a b : Proposition V) :
    propVars (.and a b) = propVars a ∪ propVars b := rfl

/-- Variables of a disjunction. -/
@[simp] theorem propVars_or [DecidableEq V] (a b : Proposition V) :
    propVars (.or a b) = propVars a ∪ propVars b := rfl

/-- Variables of an implication. -/
@[simp] theorem propVars_imp [DecidableEq V] (a b : Proposition V) :
    propVars (.imp a b) = propVars a ∪ propVars b := rfl

/-- Variables of a negation. -/
theorem propVars_neg [DecidableEq V] (a : Proposition V) :
    propVars a.neg = propVars a := by
  simp [propVars]

/-- `propEval` depends only on the variables occurring in `propVars`. -/
theorem propEval_congr [DecidableEq V] {σ τ : V → Bool} {φ : Proposition V}
    (h : ∀ v ∈ propVars φ, σ v = τ v) : propEval σ φ = propEval τ φ := by
  induction φ with
  | atom v => exact h v (by simp)
  | falsum => rfl
  | and a b iha ihb =>
    simp only [propEval_and]
    rw [iha (fun v hv ↦ h v (Finset.mem_union_left _ hv)),
      ihb (fun v hv ↦ h v (Finset.mem_union_right _ hv))]
  | or a b iha ihb =>
    simp only [propEval_or]
    rw [iha (fun v hv ↦ h v (Finset.mem_union_left _ hv)),
      ihb (fun v hv ↦ h v (Finset.mem_union_right _ hv))]
  | imp a b iha ihb =>
    simp only [propEval_imp]
    rw [iha (fun v hv ↦ h v (Finset.mem_union_left _ hv)),
      ihb (fun v hv ↦ h v (Finset.mem_union_right _ hv))]

/-- **Craig Interpolant** (`main.tex:238-245`): for CNF formulas `A` and `B`, a propositional
formula `I` such that (i) `A ⊨ I`, (ii) `I ⊨ ¬B`, and (iii) `Var(I) ⊆ Var(A) ∩ Var(B)`. -/
def IsCraigInterpolant [DecidableEq V] (A B : CNF V) (I : Proposition V) : Prop :=
  (∀ σ, A.eval σ = true → propEval σ I = true) ∧
  (∀ σ, propEval σ I = true → B.eval σ = false) ∧
  (∀ v ∈ propVars I, v ∈ A.vars ∧ v ∈ B.vars)

/-- Characterization of `IsCraigInterpolant`. -/
theorem isCraigInterpolant_iff [DecidableEq V] {A B : CNF V} {I : Proposition V} :
    IsCraigInterpolant A B I ↔
      (∀ σ, A.eval σ = true → propEval σ I = true) ∧
      (∀ σ, propEval σ I = true → B.eval σ = false) ∧
      (∀ v ∈ propVars I, v ∈ A.vars ∧ v ∈ B.vars) :=
  Iff.rfl

/-- Existence of a Craig interpolant implies unsatisfiability of `A ++ B`. -/
theorem IsCraigInterpolant.not_satisfiable [DecidableEq V] {A B : CNF V} {I : Proposition V}
    (h : IsCraigInterpolant A B I) : ¬ (A ++ B).Satisfiable := by
  rintro ⟨σ, hσ⟩
  rw [CNF.eval_append, Bool.and_eq_true] at hσ
  have hI := h.1 σ hσ.1
  have hB := h.2.1 σ hI
  exact Bool.noConfusion (hσ.2.symm.trans hB)

/-- **Definition (`N`-Colored CNF)** (`def:colored_cnf`, `main.tex:247-252`): a pair `(G, κ)` of a
CNF formula `G` and a coloring function `κ : Clause V → Fin N` assigning each clause a color in
`{0, ..., N - 1}` (representing `{1, ..., N}` via `i.val + 1`). -/
@[ext] structure ColoredCNF (V : Type*) (N : ℕ) where
  /-- Underlying CNF formula `G`. -/
  formula : CNF V
  /-- Coloring function `κ` assigning each clause a color in `Fin N`. -/
  color : Clause V → Fin N

namespace ColoredCNF

variable {N : ℕ}

/-- The `i`-th color partition `G_i` consisting of clauses of `G` with color `i`
(`main.tex:258`). -/
@[expose] def partition (G : ColoredCNF V N) (i : Fin N) : CNF V :=
  G.formula.filter (fun c ↦ decide (G.color c = i))

/-- Membership in partition `G_i`. -/
theorem mem_partition_iff {G : ColoredCNF V N} {i : Fin N} {c : Clause V} :
    c ∈ G.partition i ↔ c ∈ G.formula ∧ G.color c = i := by
  simp [partition]

/-- Every clause of `G_i` belongs to `G`. -/
theorem partition_subset (G : ColoredCNF V N) (i : Fin N) : G.partition i ⊆ G.formula :=
  fun _ hc ↦ (mem_partition_iff.1 hc).1

/-- Prefix subformula `A_k` of clauses with `0`-indexed color `< k` (`1`-indexed `≤ k`). -/
@[expose] def prefixCNF (G : ColoredCNF V N) (k : ℕ) : CNF V :=
  G.formula.filter (fun c ↦ decide ((G.color c).val < k))

/-- Suffix subformula `B_k` of clauses with `0`-indexed color `≥ k` (`1`-indexed `> k`). -/
@[expose] def suffixCNF (G : ColoredCNF V N) (k : ℕ) : CNF V :=
  G.formula.filter (fun c ↦ decide (k ≤ (G.color c).val))

/-- Membership in `prefixCNF`. -/
theorem mem_prefixCNF_iff {G : ColoredCNF V N} {k : ℕ} {c : Clause V} :
    c ∈ G.prefixCNF k ↔ c ∈ G.formula ∧ (G.color c).val < k := by
  simp [prefixCNF]

/-- Membership in `suffixCNF`. -/
theorem mem_suffixCNF_iff {G : ColoredCNF V N} {k : ℕ} {c : Clause V} :
    c ∈ G.suffixCNF k ↔ c ∈ G.formula ∧ k ≤ (G.color c).val := by
  simp [suffixCNF]

/-- At cut `0`, `prefixCNF` is empty. -/
@[simp] theorem prefixCNF_zero (G : ColoredCNF V N) : G.prefixCNF 0 = [] := by
  simp [prefixCNF]

/-- At cut `N`, `suffixCNF` is empty. -/
@[simp] theorem suffixCNF_end (G : ColoredCNF V N) : G.suffixCNF N = [] := by
  rw [suffixCNF, List.filter_eq_nil_iff]
  intro c _
  simp [Nat.not_le.2 (G.color c).isLt]

/-- The finite set of colors of clauses in `G` in which variable `v` occurs (`main.tex:258-261`).
-/
@[expose] def varColors [DecidableEq V] (G : ColoredCNF V N) (v : V) : Finset (Fin N) :=
  ((G.formula.filter (fun c ↦ decide (∃ b : Bool, (v, b) ∈ c))).map G.color).toFinset

/-- Membership characterization of `varColors`. -/
theorem mem_varColors_iff [DecidableEq V] {G : ColoredCNF V N} {v : V} {i : Fin N} :
    i ∈ G.varColors v ↔ ∃ c ∈ G.partition i, ∃ b : Bool, (v, b) ∈ c := by
  simp only [varColors, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq,
    mem_partition_iff]
  constructor
  · rintro ⟨c, ⟨hc, hb⟩, rfl⟩
    exact ⟨c, ⟨hc, rfl⟩, hb⟩
  · rintro ⟨c, ⟨hc, rfl⟩, hb⟩
    exact ⟨c, ⟨hc, hb⟩, rfl⟩

/-- Any variable occurring in `G.formula` has a nonempty set of colors. -/
theorem varColors_nonempty [DecidableEq V] {G : ColoredCNF V N} {v : V} (hv : v ∈ G.formula.vars) :
    (G.varColors v).Nonempty := by
  rw [CNF.mem_vars] at hv
  obtain ⟨c, hc, b, hmem⟩ := hv
  exact ⟨G.color c, mem_varColors_iff.2 ⟨c, mem_partition_iff.2 ⟨hc, rfl⟩, b, hmem⟩⟩

/-- Minimum color `κ_↓(v)` of a variable `v ∈ Var(G)` (`main.tex:258`). -/
def minColor [DecidableEq V] (G : ColoredCNF V N) (v : V) (hv : v ∈ G.formula.vars) : Fin N :=
  (G.varColors v).min' (G.varColors_nonempty hv)

/-- Maximum color `κ_↑(v)` of a variable `v ∈ Var(G)` (`main.tex:260`). -/
def maxColor [DecidableEq V] (G : ColoredCNF V N) (v : V) (hv : v ∈ G.formula.vars) : Fin N :=
  (G.varColors v).max' (G.varColors_nonempty hv)

/-- `minColor` is a lower bound on every color in which `v` appears. -/
theorem minColor_le [DecidableEq V] {G : ColoredCNF V N} {v : V} (hv : v ∈ G.formula.vars)
    {i : Fin N} (hi : i ∈ G.varColors v) : G.minColor v hv ≤ i :=
  Finset.min'_le _ _ hi

/-- `maxColor` is an upper bound on every color in which `v` appears. -/
theorem le_maxColor [DecidableEq V] {G : ColoredCNF V N} {v : V} (hv : v ∈ G.formula.vars)
    {i : Fin N} (hi : i ∈ G.varColors v) : i ≤ G.maxColor v hv :=
  Finset.le_max' _ _ hi

/-- `minColor` belongs to `varColors`. -/
theorem minColor_mem [DecidableEq V] {G : ColoredCNF V N} {v : V} (hv : v ∈ G.formula.vars) :
    G.minColor v hv ∈ G.varColors v :=
  Finset.min'_mem _ _

/-- `maxColor` belongs to `varColors`. -/
theorem maxColor_mem [DecidableEq V] {G : ColoredCNF V N} {v : V} (hv : v ∈ G.formula.vars) :
    G.maxColor v hv ∈ G.varColors v :=
  Finset.max'_mem _ _

/-- `minColor ≤ maxColor` for every variable of `G`. -/
theorem minColor_le_maxColor [DecidableEq V] {G : ColoredCNF V N} {v : V}
    (hv : v ∈ G.formula.vars) : G.minColor v hv ≤ G.maxColor v hv :=
  G.minColor_le hv (G.maxColor_mem hv)

/-- An `N`-colored CNF is **striped** (`main.tex:266`) if every variable spans at most two
adjacent colors: `κ_↑(v) ≤ κ_↓(v) + 1`. -/
def IsStriped [DecidableEq V] (G : ColoredCNF V N) : Prop :=
  ∀ (v : V) (hv : v ∈ G.formula.vars), (G.maxColor v hv).val ≤ (G.minColor v hv).val + 1

/-- Characterization of `ColoredCNF.IsStriped`. -/
theorem isStriped_iff [DecidableEq V] {G : ColoredCNF V N} :
    G.IsStriped ↔
      ∀ (v : V) (hv : v ∈ G.formula.vars), (G.maxColor v hv).val ≤ (G.minColor v hv).val + 1 :=
  Iff.rfl

/-- Restricting a colored CNF to a subformula `H ⊆ G.formula` preserves the coloring `G.color`. -/
@[expose] def restrictFormula (G : ColoredCNF V N) (H : CNF V) : ColoredCNF V N :=
  ⟨H, G.color⟩

/-- Restricting to a subformula shrinks `varColors`. -/
theorem varColors_restrictFormula_subset [DecidableEq V] {G : ColoredCNF V N} {H : CNF V}
    (hsub : H ⊆ G.formula) (v : V) : (G.restrictFormula H).varColors v ⊆ G.varColors v := by
  intro i hi
  rw [mem_varColors_iff] at hi ⊢
  obtain ⟨c, hc, b, hmem⟩ := hi
  rw [mem_partition_iff] at hc
  exact ⟨c, mem_partition_iff.2 ⟨hsub hc.1, hc.2⟩, b, hmem⟩

/-- Restricting a striped `N`-colored CNF to a subformula preserves stripedness. -/
theorem IsStriped.restrictFormula [DecidableEq V] {G : ColoredCNF V N} {H : CNF V}
    (hstr : G.IsStriped) (hsub : H ⊆ G.formula) : (G.restrictFormula H).IsStriped := by
  intro v hvH
  have hvG : v ∈ G.formula.vars := by
    rw [CNF.mem_vars] at hvH ⊢
    obtain ⟨c, hc, b, hmem⟩ := hvH
    exact ⟨c, hsub hc, b, hmem⟩
  have hmin : G.minColor v hvG ≤ (G.restrictFormula H).minColor v hvH :=
    G.minColor_le hvG
      (varColors_restrictFormula_subset hsub v ((G.restrictFormula H).minColor_mem hvH))
  have hmax : (G.restrictFormula H).maxColor v hvH ≤ G.maxColor v hvG :=
    G.le_maxColor hvG
      (varColors_restrictFormula_subset hsub v ((G.restrictFormula H).maxColor_mem hvH))
  have hG := hstr v hvG
  exact Nat.le_trans hmax (Nat.le_trans hG (Nat.add_le_add_right hmin 1))

end ColoredCNF

/-- General sequence interpolant for an arbitrary `N`-colored CNF `(G, κ)`: `I₀ ≡ ⊤`, `I_N ≡ ⊥`,
`I_{i-1} ∧ G_i ⇒ I_i`, and every variable `v ∈ Var(I_i)` spans the cut `i`
(`κ_↓(v) ≤ i < κ_↑(v)` in `1`-indexed notation, i.e., `minColor < i ≤ maxColor` in `0`-indexed
`Fin N`). -/
def IsGeneralSequenceInterpolant [DecidableEq V] {N : ℕ} (G : ColoredCNF V N)
    (I : Fin (N + 1) → Proposition V) : Prop :=
  (∀ σ, propEval σ (I 0) = true) ∧
  (∀ σ, propEval σ (I (Fin.last N)) = false) ∧
  (∀ i : Fin N, ∀ σ, propEval σ (I i.castSucc) = true → (G.partition i).eval σ = true →
    propEval σ (I i.succ) = true) ∧
  (∀ (i : Fin (N + 1)) (v : V), v ∈ propVars (I i) →
    ∃ hv : v ∈ G.formula.vars,
      (G.minColor v hv).val + 1 ≤ i.val ∧ i.val + 1 ≤ (G.maxColor v hv).val + 1)

/-- Characterization of `IsGeneralSequenceInterpolant`. -/
theorem isGeneralSequenceInterpolant_iff [DecidableEq V] {N : ℕ} {G : ColoredCNF V N}
    {I : Fin (N + 1) → Proposition V} :
    IsGeneralSequenceInterpolant G I ↔
      (∀ σ, propEval σ (I 0) = true) ∧
      (∀ σ, propEval σ (I (Fin.last N)) = false) ∧
      (∀ i : Fin N, ∀ σ, propEval σ (I i.castSucc) = true → (G.partition i).eval σ = true →
        propEval σ (I i.succ) = true) ∧
      (∀ (i : Fin (N + 1)) (v : V), v ∈ propVars (I i) →
        ∃ hv : v ∈ G.formula.vars,
          (G.minColor v hv).val + 1 ≤ i.val ∧ i.val + 1 ≤ (G.maxColor v hv).val + 1) :=
  Iff.rfl

/-- **Sequence Interpolant** for an `N`-colored striped CNF `(G, κ)` (`main.tex:264-273`):
`I₀ ≡ ⊤`, `I_N ≡ ⊥`, `I_{i-1} ∧ G_i ⇒ I_i`, and for all `v ∈ Var(I_i)`,
`κ_↓(v) = i ∧ κ_↑(v) = i + 1` (using `1`-indexed colors `c.val + 1 ∈ {1, ..., N}`). -/
def IsSequenceInterpolant [DecidableEq V] {N : ℕ} (G : ColoredCNF V N)
    (I : Fin (N + 1) → Proposition V) : Prop :=
  (∀ σ, propEval σ (I 0) = true) ∧
  (∀ σ, propEval σ (I (Fin.last N)) = false) ∧
  (∀ i : Fin N, ∀ σ, propEval σ (I i.castSucc) = true → (G.partition i).eval σ = true →
    propEval σ (I i.succ) = true) ∧
  (∀ (i : Fin (N + 1)) (v : V), v ∈ propVars (I i) →
    ∃ hv : v ∈ G.formula.vars,
      (G.minColor v hv).val + 1 = i.val ∧ (G.maxColor v hv).val + 1 = i.val + 1)

/-- Characterization of `IsSequenceInterpolant`. -/
theorem isSequenceInterpolant_iff [DecidableEq V] {N : ℕ} {G : ColoredCNF V N}
    {I : Fin (N + 1) → Proposition V} :
    IsSequenceInterpolant G I ↔
      (∀ σ, propEval σ (I 0) = true) ∧
      (∀ σ, propEval σ (I (Fin.last N)) = false) ∧
      (∀ i : Fin N, ∀ σ, propEval σ (I i.castSucc) = true → (G.partition i).eval σ = true →
        propEval σ (I i.succ) = true) ∧
      (∀ (i : Fin (N + 1)) (v : V), v ∈ propVars (I i) →
        ∃ hv : v ∈ G.formula.vars,
          (G.minColor v hv).val + 1 = i.val ∧ (G.maxColor v hv).val + 1 = i.val + 1) :=
  Iff.rfl

/-- On a striped `N`-colored CNF, any general sequence interpolant automatically satisfies the
exact adjacent-color condition `κ_↓(v) = i ∧ κ_↑(v) = i + 1` of `main.tex:271`. -/
theorem IsGeneralSequenceInterpolant.toSequenceInterpolant [DecidableEq V] {N : ℕ}
    {G : ColoredCNF V N} {I : Fin (N + 1) → Proposition V}
    (hstr : G.IsStriped) (hI : IsGeneralSequenceInterpolant G I) :
    IsSequenceInterpolant G I := by
  refine ⟨hI.1, hI.2.1, hI.2.2.1, fun i v hv ↦ ?_⟩
  obtain ⟨hvG, hlo, hhi⟩ := hI.2.2.2 i v hv
  have hband := hstr v hvG
  exact ⟨hvG, by omega, by omega⟩

/-- Existence of a general sequence interpolant implies unsatisfiability of `G.formula`. -/
theorem IsGeneralSequenceInterpolant.not_satisfiable [DecidableEq V] {N : ℕ}
    {G : ColoredCNF V N} {I : Fin (N + 1) → Proposition V}
    (hI : IsGeneralSequenceInterpolant G I) : ¬ G.formula.Satisfiable := by
  rintro ⟨σ, hσ⟩
  have hstep : ∀ k : ℕ, (hk : k ≤ N) → propEval σ (I ⟨k, Nat.lt_succ_of_le hk⟩) = true := by
    intro k hk
    induction k with
    | zero => exact hI.1 σ
    | succ m ih =>
      have hm : m < N := Nat.lt_of_succ_le hk
      have hpart : (G.partition ⟨m, hm⟩).eval σ = true := by
        rw [CNF.eval_eq_true_iff]
        intro c hc
        exact (CNF.eval_eq_true_iff σ G.formula).1 hσ c (G.partition_subset ⟨m, hm⟩ hc)
      exact hI.2.2.1 ⟨m, hm⟩ σ (ih (Nat.le_of_lt hm)) hpart
  have hlast := hstep N le_rfl
  have hfalse := hI.2.1 σ
  exact Bool.noConfusion (hlast.symm.trans hfalse)

/-- Clause color range `(κ_↓, κ_↑)` stored in each `Drup2Itp` clause object (`main.tex:308`). -/
@[ext] structure ClauseRange (N : ℕ) where
  /-- Minimum color of clauses participating in the derivation of this clause. -/
  lo : Fin N
  /-- Maximum color of clauses participating in the derivation of this clause. -/
  hi : Fin N
  /-- Invariant `lo ≤ hi`. -/
  lo_le_hi : lo ≤ hi

namespace ClauseRange

/-- Singleton color range `(k, k)` for an original clause of color `k` (`main.tex:308`). -/
@[expose] def singleton {N : ℕ} (k : Fin N) : ClauseRange N :=
  ⟨k, k, le_rfl⟩

/-- Join (bounding interval) of two clause color ranges during `replay()`. -/
@[expose] def join {N : ℕ} (r₁ r₂ : ClauseRange N) : ClauseRange N :=
  ⟨min r₁.lo r₂.lo, max r₁.hi r₂.hi,
    le_trans (min_le_left _ _) (le_trans r₁.lo_le_hi (le_max_left _ _))⟩

/-- `join` is commutative. -/
theorem join_comm {N : ℕ} (r₁ r₂ : ClauseRange N) : join r₁ r₂ = join r₂ r₁ := by
  ext <;> simp [join, min_comm, max_comm]

/-- `join` is associative. -/
theorem join_assoc {N : ℕ} (r₁ r₂ r₃ : ClauseRange N) :
    join (join r₁ r₂) r₃ = join r₁ (join r₂ r₃) := by
  ext <;> simp [join, min_assoc, max_assoc]

/-- Join of a nonempty list of clause ranges. -/
@[expose] def joinList {N : ℕ} : (rs : List (ClauseRange N)) → rs ≠ [] → ClauseRange N
  | [r], _ => r
  | r₁ :: r₂ :: rs, _ => join r₁ (joinList (r₂ :: rs) (List.cons_ne_nil _ _))

/-- Every range in `rs` lies inside `joinList rs hne`. -/
theorem mem_le_joinList {N : ℕ} {rs : List (ClauseRange N)} (hne : rs ≠ [])
    {r : ClauseRange N} (hr : r ∈ rs) :
    (joinList rs hne).lo ≤ r.lo ∧ r.hi ≤ (joinList rs hne).hi := by
  match rs with
  | [] => exact absurd rfl hne
  | [r₀] =>
    simp only [List.mem_singleton] at hr
    subst hr
    exact ⟨le_rfl, le_rfl⟩
  | r₁ :: r₂ :: rest =>
    rcases List.mem_cons.1 hr with rfl | hr'
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
    · have ih := mem_le_joinList (List.cons_ne_nil r₂ rest) hr'
      exact ⟨le_trans (min_le_right _ _) ih.1, le_trans ih.2 (le_max_right _ _)⟩

end ClauseRange

end InterpolationAndColors

end Papers.arxiv_2501_02608

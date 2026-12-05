/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kord Eickmeyer, Georg Schindling, "Deciding
   Sparseness of Regular Languages of Finite Trees and Infinite Words", arXiv:2507.03465,
   https://arxiv.org/abs/2507.03465. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Computability.Automata.NA.Basic
public import Cslib.Computability.Languages.OmegaLanguage
public import Papers.arxiv_2507_03465.OmegaPrelims
import Mathlib.Basic.Countable.Defs

/-!
# Infix Completeness, Reachability Classes, and Finite-Automaton Constructions

This module formalizes the finite-word automaton results from Section 4 of Eickmeyer & Schindling
(2025, `arXiv:2507.03465`):

* **Definition 4.1 (`infixLang`, `IsInfixComplete`, `main.tex:1045-1056`)**: the infix language
  `infix(L)` and infix completeness `infix(L) = Σ*`.
* **Lemma 4.2 (`lem_infixautomaton`, `main.tex:1067-1075`)**: a reachable finite DFA accepts an
  infix-complete language if and only if some closed reachability class contains an accepting
  state, with uniform prefix `x` and suffix length bound `k`.
* **Corollary 4.3 (`cor_infix_complete_decidable`, `main.tex:1116-1118`)**: computable
  decidability of infix completeness for any finite DFA.
* **Rich words and ω-powers (`exists_rich_omegaPow_iff_infixComplete_kstar`,
  `main.tex:1145-1152`)** and computable finite-automaton helpers (`nfaToFinsetDFA`, `dfaKStar`,
  `ltsReachFinset`).
-/

public section

namespace Papers.arxiv_2507_03465

open Cslib Cslib.Automata Filter Set
open scoped Computability

/-! ### Definition 4.1 (`def:infixlang`): Infix Languages and Infix Completeness -/

/-- The infix language `infix(L) = { w ∈ Σ* | ∃ x y ∈ Σ*, x w y ∈ L }` (Definition 4.1,
`main.tex:1045-1053`). -/
def infixLang {α : Type*} (L : Language α) : Language α :=
  { w : List α | ∃ x y : List α, x ++ w ++ y ∈ L }

@[simp]
theorem mem_infixLang {α : Type*} {L : Language α} {w : List α} :
    w ∈ infixLang L ↔ ∃ x y : List α, x ++ w ++ y ∈ L := Iff.rfl

/-- A language `L ⊆ Σ*` is *infix complete* if `infix(L) = Σ*` (Definition 4.1,
`main.tex:1054-1055`). -/
def IsInfixComplete {α : Type*} (L : Language α) : Prop :=
  infixLang L = Set.univ

theorem isInfixComplete_iff {α : Type*} {L : Language α} :
    IsInfixComplete L ↔ ∀ w : List α, ∃ x y : List α, x ++ w ++ y ∈ L := by
  rw [IsInfixComplete]
  constructor
  · intro h w
    have hw : w ∈ infixLang L := h.symm ▸ Set.mem_univ w
    exact mem_infixLang.mp hw
  · intro h
    ext w
    exact iff_of_true (h w) trivial

/-! ### DFA Reachability Classes and Lemma 4.2 (`lem:infixautomaton`) -/

/-- State `q₂` is reachable from `q₁` in deterministic automaton `da`. -/
def DfaReach {Q α : Type*} (da : DA Q α) (q₁ q₂ : Q) : Prop :=
  ∃ w : List α, da.mtr q₁ w = q₂

/-- States `q₁` and `q₂` mutually reach each other in `da`. -/
def DfaCommunicates {Q α : Type*} (da : DA Q α) (q₁ q₂ : Q) : Prop :=
  DfaReach da q₁ q₂ ∧ DfaReach da q₂ q₁

/-- The reachability (strongly connected) class of state `q` in `da`. -/
def dfaClass {Q α : Type*} (da : DA Q α) (q : Q) : Set Q :=
  { q' : Q | DfaCommunicates da q q' }

/-- A reachability class `C` of `da` is *closed* if no transition leaves `C`. -/
def IsClosedDfaClass {Q α : Type*} (da : DA Q α) (C : Set Q) : Prop :=
  (∃ q₀ : Q, C = dfaClass da q₀) ∧ ∀ q ∈ C, ∀ a : α, da.tr q a ∈ C

/-- Every state of `da` is reachable from `da.start`. -/
def DfaAllReachable {Q α : Type*} (da : DA Q α) : Prop :=
  ∀ q : Q, DfaReach da da.start q

theorem dfaReach_iff {Q α : Type*} {da : DA Q α} {q₁ q₂ : Q} :
    DfaReach da q₁ q₂ ↔ ∃ w : List α, da.mtr q₁ w = q₂ := Iff.rfl

theorem dfaCommunicates_iff {Q α : Type*} {da : DA Q α} {q₁ q₂ : Q} :
    DfaCommunicates da q₁ q₂ ↔ DfaReach da q₁ q₂ ∧ DfaReach da q₂ q₁ := Iff.rfl

theorem mem_dfaClass_iff {Q α : Type*} {da : DA Q α} {q q' : Q} :
    q' ∈ dfaClass da q ↔ DfaCommunicates da q q' := Iff.rfl

theorem isClosedDfaClass_iff {Q α : Type*} {da : DA Q α} {C : Set Q} :
    IsClosedDfaClass da C ↔
      (∃ q₀ : Q, C = dfaClass da q₀) ∧ ∀ q ∈ C, ∀ a : α, da.tr q a ∈ C := Iff.rfl

theorem dfaAllReachable_iff {Q α : Type*} {da : DA Q α} :
    DfaAllReachable da ↔ ∀ q : Q, DfaReach da da.start q := Iff.rfl

theorem dfaReach_refl {Q α : Type*} (da : DA Q α) (q : Q) : DfaReach da q q :=
  ⟨[], rfl⟩

theorem dfaReach_step {Q α : Type*} (da : DA Q α) (q : Q) (a : α) :
    DfaReach da q (da.tr q a) :=
  ⟨[a], by simp [FLTS.mtr]⟩

theorem dfaReach_trans {Q α : Type*} {da : DA Q α} {q₁ q₂ q₃ : Q}
    (h12 : DfaReach da q₁ q₂) (h23 : DfaReach da q₂ q₃) : DfaReach da q₁ q₃ := by
  obtain ⟨w₁, rfl⟩ := h12
  obtain ⟨w₂, rfl⟩ := h23
  exact ⟨w₁ ++ w₂, FLTS.mtr_append_eq⟩

theorem mem_of_isClosedDfaClass_of_reach {Q α : Type*} {da : DA Q α} {C : Set Q}
    (hC : IsClosedDfaClass da C) {q₁ q₂ : Q} (hq₁ : q₁ ∈ C) (h12 : DfaReach da q₁ q₂) :
    q₂ ∈ C := by
  obtain ⟨w, rfl⟩ := h12
  induction w generalizing q₁ with
  | nil => exact hq₁
  | cons a rest ih =>
    have hstep : da.tr q₁ a ∈ C := hC.2 q₁ hq₁ a
    exact ih hstep

theorem dfaReach_symm_of_isClosedDfaClass {Q α : Type*} {da : DA Q α} {C : Set Q}
    (hC : IsClosedDfaClass da C) {q₁ q₂ : Q} (hq₁ : q₁ ∈ C) (hq₂ : q₂ ∈ C) :
    DfaReach da q₁ q₂ := by
  obtain ⟨⟨q₀, rfl⟩, _⟩ := hC
  exact dfaReach_trans hq₁.2 hq₂.1

/-- In a finite DFA, from every state `q` one can reach some closed reachability class `C`. -/
theorem exists_reach_isClosedDfaClass {Q α : Type*} [Finite Q] (da : DA Q α) (q : Q) :
    ∃ C : Set Q, IsClosedDfaClass da C ∧ ∃ r ∈ C, DfaReach da q r := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let R : Q → Finset Q := fun x => Finset.univ.filter fun y => DfaReach da x y
  let reachFromQ : Finset Q := R q
  have hne : reachFromQ.Nonempty :=
    ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, dfaReach_refl da q⟩⟩
  obtain ⟨r, hr_mem, hr_min⟩ := Finset.exists_min_image reachFromQ (fun x => (R x).card) hne
  have hqr : DfaReach da q r := (Finset.mem_filter.mp hr_mem).2
  have hsymm : ∀ y : Q, DfaReach da r y → DfaReach da y r := by
    intro y hry
    have hqy : DfaReach da q y := dfaReach_trans hqr hry
    have hy_mem : y ∈ reachFromQ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqy⟩
    have hsub : R y ⊆ R r := by
      intro z hz
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, dfaReach_trans hry (Finset.mem_filter.mp hz).2⟩
    have hcard_le : (R r).card ≤ (R y).card := hr_min y hy_mem
    have hEq : R y = R r := Finset.eq_of_subset_of_card_le hsub hcard_le
    have hr_in_Rr : r ∈ R r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, dfaReach_refl da r⟩
    rw [← hEq] at hr_in_Rr
    exact (Finset.mem_filter.mp hr_in_Rr).2
  refine ⟨dfaClass da r, ⟨⟨r, rfl⟩, ?_⟩, r, ⟨dfaReach_refl da r, dfaReach_refl da r⟩, hqr⟩
  intro x hx a
  have hrx : DfaReach da r x := hx.1
  have hrxa : DfaReach da r (da.tr x a) := dfaReach_trans hrx (dfaReach_step da x a)
  exact ⟨hrxa, hsymm _ hrxa⟩

/-- **Lemma 4.2** (`lem:infixautomaton`, `main.tex:1067-1075`): for a finite deterministic
automaton `da` in which every state is reachable, `L(da)` is infix complete if and only if some
closed reachability class contains an accepting state; in that case there exist a fixed prefix `x`
and a length bound `k` such that every word `v` has a suffix `y` of length `≤ k` with
`x ++ v ++ y ∈ L(da)`. -/
theorem lem_infixautomaton {Q α : Type*} [Finite Q] (da : DA.FinAcc Q α)
    (hreach : DfaAllReachable da.toDA) :
    (IsInfixComplete (Acceptor.language da) ↔
      ∃ C : Set Q, IsClosedDfaClass da.toDA C ∧ ∃ q ∈ C, q ∈ da.accept) ∧
    (IsInfixComplete (Acceptor.language da) →
      ∃ (x : List α) (k : ℕ), ∀ v : List α, ∃ y : List α,
        y.length ≤ k ∧ x ++ v ++ y ∈ Acceptor.language da) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  have hfwd_strong :
      (∃ C : Set Q, IsClosedDfaClass da.toDA C ∧ ∃ q ∈ C, q ∈ da.accept) →
      ∃ (x : List α) (k : ℕ), ∀ v : List α, ∃ y : List α,
        y.length ≤ k ∧ x ++ v ++ y ∈ Acceptor.language da := by
    rintro ⟨C, hC, q, hqC, hqacc⟩
    obtain ⟨x, hx⟩ := hreach q
    have hret : ∀ r : Q, ∃ y : List α, r ∈ C → da.mtr r y = q := by
      intro r
      by_cases hr : r ∈ C
      · obtain ⟨y, hy⟩ := dfaReach_symm_of_isClosedDfaClass hC hr hqC
        exact ⟨y, fun _ => hy⟩
      · exact ⟨[], fun h => absurd h hr⟩
    choose yOf hyOf using hret
    let k : ℕ := Finset.univ.sup fun r : Q => (yOf r).length
    refine ⟨x, k, fun v => ?_⟩
    let qv : Q := da.mtr q v
    have hqvC : qv ∈ C := mem_of_isClosedDfaClass_of_reach hC hqC ⟨v, rfl⟩
    refine ⟨yOf qv, Finset.le_sup (f := fun r : Q => (yOf r).length) (Finset.mem_univ qv), ?_⟩
    rw [Acceptor.mem_language]
    change da.mtr da.start (x ++ v ++ yOf qv) ∈ da.accept
    rw [FLTS.mtr_append_eq, FLTS.mtr_append_eq, hx]
    change da.mtr qv (yOf qv) ∈ da.accept
    rw [hyOf qv hqvC]
    exact hqacc
  have hiff : IsInfixComplete (Acceptor.language da) ↔
      ∃ C : Set Q, IsClosedDfaClass da.toDA C ∧ ∃ q ∈ C, q ∈ da.accept := by
    constructor
    · intro hinc
      by_contra hno
      push Not at hno
      have hsync : ∀ s : Finset Q, ∃ v : List α,
          ∀ q ∈ s, ∃ C : Set Q, IsClosedDfaClass da.toDA C ∧ da.mtr q v ∈ C := by
        intro s
        induction s using Finset.induction with
        | empty => exact ⟨[], fun _ h => absurd h (Finset.notMem_empty _)⟩
        | @insert q₀ s' hq₀ ih =>
          obtain ⟨v₁, hv₁⟩ := ih
          obtain ⟨C₀, hC₀, r₀, hr₀C, v₂, hv₂⟩ :=
            exists_reach_isClosedDfaClass da.toDA (da.mtr q₀ v₁)
          refine ⟨v₁ ++ v₂, fun q hq => ?_⟩
          rw [Finset.mem_insert] at hq
          rcases hq with rfl | hqs'
          · refine ⟨C₀, hC₀, ?_⟩
            rw [FLTS.mtr_append_eq, hv₂]
            exact hr₀C
          · obtain ⟨C, hC, hqC⟩ := hv₁ q hqs'
            refine ⟨C, hC, ?_⟩
            rw [FLTS.mtr_append_eq]
            exact mem_of_isClosedDfaClass_of_reach hC hqC ⟨v₂, rfl⟩
      obtain ⟨v, hv⟩ := hsync Finset.univ
      obtain ⟨x, y, hxy⟩ := (isInfixComplete_iff.mp hinc) v
      rw [Acceptor.mem_language] at hxy
      change da.mtr da.start (x ++ v ++ y) ∈ da.accept at hxy
      rw [FLTS.mtr_append_eq, FLTS.mtr_append_eq] at hxy
      obtain ⟨C, hC, hCmem⟩ := hv (da.mtr da.start x) (Finset.mem_univ _)
      have hfinal : da.mtr (da.mtr (da.mtr da.start x) v) y ∈ C :=
        mem_of_isClosedDfaClass_of_reach hC hCmem ⟨y, rfl⟩
      exact hno C hC _ hfinal hxy
    · intro hC
      obtain ⟨x, _, hxy⟩ := hfwd_strong hC
      rw [isInfixComplete_iff]
      intro v
      obtain ⟨y, _, hy⟩ := hxy v
      exact ⟨x, y, hy⟩
  exact ⟨hiff, fun h => hfwd_strong (hiff.mp h)⟩

/-! ### Corollary 4.3 (`cor:infix_complete_decidable`): Computable Decidability for Finite DFAs -/

/-- One step of forward reachability from a state set `R` in a finite DFA. -/
def dfaStepFinset {Q α : Type*} [Fintype α] [DecidableEq Q]
    (da : DA Q α) (R : Finset Q) : Finset Q :=
  R ∪ (R ×ˢ (Finset.univ : Finset α)).image (fun p => da.tr p.1 p.2)

/-- Computable finite set of all states reachable from `q` in a finite DFA `da`. -/
def dfaReachFromFinset {Q α : Type*} [Fintype α] [Fintype Q] [DecidableEq Q]
    (da : DA Q α) (q : Q) : Finset Q :=
  (dfaStepFinset da)^[Fintype.card Q] {q}

private theorem subset_dfaStepFinset {Q α : Type*} [Fintype α] [DecidableEq Q]
    (da : DA Q α) (R : Finset Q) : R ⊆ dfaStepFinset da R := by
  unfold dfaStepFinset
  exact Finset.subset_union_left

private theorem iterate_dfaStepFinset_subset {Q α : Type*} [Fintype α] [DecidableEq Q]
    (da : DA Q α) (q : Q) {k m : ℕ} (h : k ≤ m) :
    (dfaStepFinset da)^[k] {q} ⊆ (dfaStepFinset da)^[m] {q} := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (subset_dfaStepFinset da _)

private theorem dfaReach_of_mem_iterate_dfaStepFinset {Q α : Type*} [Fintype α] [DecidableEq Q]
    (da : DA Q α) (q : Q) :
    ∀ (k : ℕ) (r : Q), r ∈ (dfaStepFinset da)^[k] {q} → DfaReach da q r := by
  intro k
  induction k with
  | zero =>
    intro r hr
    simp only [Function.iterate_zero, id_eq, Finset.mem_singleton] at hr
    rw [hr]
    exact dfaReach_refl da q
  | succ k ih =>
    intro r hr
    rw [Function.iterate_succ_apply'] at hr
    simp only [dfaStepFinset, Finset.mem_union, Finset.mem_image, Finset.mem_product,
      Finset.mem_univ, and_true, Prod.exists] at hr
    rcases hr with hr | ⟨s, a, hs, rfl⟩
    · exact ih r hr
    · exact dfaReach_trans (ih s hs) (dfaReach_step da s a)

private theorem dfaStepFinset_reachFrom_eq {Q α : Type*} [Fintype α] [Fintype Q] [DecidableEq Q]
    (da : DA Q α) (q : Q) :
    dfaStepFinset da (dfaReachFromFinset da q) = dfaReachFromFinset da q := by
  by_contra hne
  have hstrict : ∀ k ≤ Fintype.card Q, k + 1 ≤ ((dfaStepFinset da)^[k] {q}).card := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hsub : (dfaStepFinset da)^[k] {q} ⊆ (dfaStepFinset da)^[k + 1] {q} :=
        iterate_dfaStepFinset_subset da q (Nat.le_succ k)
      have hneq : (dfaStepFinset da)^[k] {q} ≠ (dfaStepFinset da)^[k + 1] {q} := by
        intro heq
        have hfix : ∀ m, (dfaStepFinset da)^[k + m] {q} = (dfaStepFinset da)^[k] {q} := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [show k + (m + 1) = (k + m) + 1 by omega, Function.iterate_succ_apply', ihm,
              ← Function.iterate_succ_apply' (dfaStepFinset da) k {q}]
            exact heq.symm
        have h1 := hfix (Fintype.card Q - k)
        have h2 := hfix (Fintype.card Q - k + 1)
        have hk1 : k + (Fintype.card Q - k) = Fintype.card Q := by omega
        have hk2 : k + (Fintype.card Q - k + 1) = Fintype.card Q + 1 := by omega
        rw [hk1] at h1
        rw [hk2, Function.iterate_succ_apply'] at h2
        exact hne (by rw [dfaReachFromFinset, h2, h1])
      have hlt : ((dfaStepFinset da)^[k] {q}).card < ((dfaStepFinset da)^[k + 1] {q}).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hneq⟩)
      have hih := ih (by omega)
      omega
  have hcard : Fintype.card Q + 1 ≤ (dfaReachFromFinset da q).card :=
    hstrict (Fintype.card Q) le_rfl
  have hle : (dfaReachFromFinset da q).card ≤ Fintype.card Q := Finset.card_le_univ _
  omega

theorem mem_dfaReachFromFinset_iff {Q α : Type*} [Fintype α] [Fintype Q] [DecidableEq Q]
    (da : DA Q α) (q r : Q) :
    r ∈ dfaReachFromFinset da q ↔ DfaReach da q r := by
  constructor
  · exact dfaReach_of_mem_iterate_dfaStepFinset da q (Fintype.card Q) r
  · rintro ⟨w, rfl⟩
    induction w using List.reverseRecOn with
    | nil =>
      exact iterate_dfaStepFinset_subset da q (Nat.zero_le _) (Finset.mem_singleton_self q)
    | append_singleton w a ih =>
      rw [FLTS.mtr_concat_eq, ← dfaStepFinset_reachFrom_eq da q]
      simp only [dfaStepFinset, Finset.mem_union, Finset.mem_image, Finset.mem_product,
        Finset.mem_univ, and_true, Prod.exists]
      exact Or.inr ⟨da.mtr q w, a, ih, rfl⟩

/-- Restrict a DFA to its states reachable from `da.start`. -/
def dfaReduce {Q α : Type*} (da : DA.FinAcc Q α) :
    DA.FinAcc { q : Q // DfaReach da.toDA da.start q } α where
  tr q a := ⟨da.tr q.1 a, dfaReach_trans q.2 (dfaReach_step da.toDA q.1 a)⟩
  start := ⟨da.start, dfaReach_refl da.toDA da.start⟩
  accept := { q | q.1 ∈ da.accept }

theorem dfaReduce_mtr {Q α : Type*} (da : DA.FinAcc Q α)
    (q : { q : Q // DfaReach da.toDA da.start q }) (w : List α) :
    ((dfaReduce da).mtr q w).1 = da.mtr q.1 w := by
  induction w generalizing q with
  | nil => rfl
  | cons a rest ih =>
    exact ih ⟨da.tr q.1 a, dfaReach_trans q.2 (dfaReach_step da.toDA q.1 a)⟩

theorem language_dfaReduce {Q α : Type*} (da : DA.FinAcc Q α) :
    Acceptor.language (dfaReduce da) = Acceptor.language da := by
  ext w
  simp only [Acceptor.mem_language]
  change ((dfaReduce da).mtr (dfaReduce da).start w).1 ∈ da.accept ↔ da.mtr da.start w ∈ da.accept
  rw [dfaReduce_mtr]
  rfl

theorem dfaAllReachable_dfaReduce {Q α : Type*} (da : DA.FinAcc Q α) :
    DfaAllReachable (dfaReduce da).toDA := by
  rintro ⟨q, w, hw⟩
  refine ⟨w, Subtype.ext ?_⟩
  rw [dfaReduce_mtr]
  exact hw

/-- **Corollary 4.3** (`main.tex:1116-1118`): given a finite DFA `da`, it is decidable whether
`L(da)` is infix complete. -/
def cor_infix_complete_decidable {Q α : Type*} [Fintype α] [Fintype Q] [DecidableEq Q]
    (da : DA.FinAcc Q α) [DecidablePred (· ∈ da.accept)] :
    Decidable (IsInfixComplete (Acceptor.language da)) := by
  have hiff : IsInfixComplete (Acceptor.language da) ↔
      ∃ q ∈ dfaReachFromFinset da.toDA da.start,
        q ∈ da.accept ∧
        ∀ r ∈ dfaReachFromFinset da.toDA q, q ∈ dfaReachFromFinset da.toDA r := by
    rw [← language_dfaReduce da, (lem_infixautomaton (dfaReduce da)
      (dfaAllReachable_dfaReduce da)).1]
    constructor
    · rintro ⟨C, hC, q, hqC, hqacc⟩
      refine ⟨q.1, (mem_dfaReachFromFinset_iff da.toDA da.start q.1).mpr q.2, hqacc, ?_⟩
      intro r hr
      have hqr : DfaReach da.toDA q.1 r := (mem_dfaReachFromFinset_iff da.toDA q.1 r).mp hr
      have hsr : DfaReach da.toDA da.start r := dfaReach_trans q.2 hqr
      have hqr' : DfaReach (dfaReduce da).toDA q ⟨r, hsr⟩ := by
        obtain ⟨w, hw⟩ := hqr
        exact ⟨w, Subtype.ext (by rw [dfaReduce_mtr]; exact hw)⟩
      have hrC : ⟨r, hsr⟩ ∈ C := mem_of_isClosedDfaClass_of_reach hC hqC hqr'
      obtain ⟨w', hw'⟩ := dfaReach_symm_of_isClosedDfaClass hC hrC hqC
      have hrq : DfaReach da.toDA r q.1 :=
        ⟨w', by simpa [dfaReduce_mtr] using congrArg Subtype.val hw'⟩
      exact (mem_dfaReachFromFinset_iff da.toDA r q.1).mpr hrq
    · rintro ⟨q, hqReach, hqAcc, hclosed⟩
      have hsq : DfaReach da.toDA da.start q :=
        (mem_dfaReachFromFinset_iff da.toDA da.start q).mp hqReach
      let q' : { r : Q // DfaReach da.toDA da.start r } := ⟨q, hsq⟩
      refine ⟨dfaClass (dfaReduce da).toDA q', ⟨⟨q', rfl⟩, ?_⟩, q',
        ⟨dfaReach_refl _ q', dfaReach_refl _ q'⟩, hqAcc⟩
      intro r hr a
      have hqr : DfaReach (dfaReduce da).toDA q' ((dfaReduce da).tr r a) :=
        dfaReach_trans hr.1 (dfaReach_step _ r a)
      refine ⟨hqr, ?_⟩
      obtain ⟨w, hw⟩ := hqr
      have hqr1 : DfaReach da.toDA q (da.tr r.1 a) := by
        refine ⟨w, ?_⟩
        have hv := congrArg Subtype.val hw
        rw [dfaReduce_mtr] at hv
        exact hv
      have hrq1 : DfaReach da.toDA (da.tr r.1 a) q :=
        (mem_dfaReachFromFinset_iff da.toDA _ q).mp
          (hclosed _ ((mem_dfaReachFromFinset_iff da.toDA q _).mpr hqr1))
      obtain ⟨w', hw'⟩ := hrq1
      exact ⟨w', Subtype.ext (by rw [dfaReduce_mtr]; exact hw')⟩
  exact decidable_of_iff' _ hiff

/-! ### Segment Concatenation and Rich Words in `V^ω` (`main.tex:1145-1152`) -/

theorem extract_append_extract {α : Type*} (s : ωSequence α) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    s.extract a b ++ s.extract b c = s.extract a c := by
  have htake_len : ∀ (n : ℕ) (t : ωSequence α), (t.take n).length = n := by
    intro n
    induction n with
    | zero => intro t; simp [ωSequence.take]
    | succ n ih => intro t; simp [ωSequence.take, ih]
  have htake_get : ∀ (n : ℕ) (t : ωSequence α) (i : ℕ) (hi : i < n),
      (t.take n)[i]'(by rw [htake_len]; exact hi) = t i := by
    intro n
    induction n with
    | zero => intro _ _ hi; omega
    | succ n ih =>
      intro t i hi
      cases i with
      | zero => rfl
      | succ i => simp [ωSequence.take, ωSequence.tail]
  have hex_len : ∀ x y : ℕ, (s.extract x y).length = y - x := fun x y =>
    htake_len (y - x) (s.drop x)
  apply List.ext_getElem (by simp [hex_len]; omega)
  intro i hi1 hi2
  rw [List.getElem_append]
  split_ifs with hlt
  · have hi_ab : i < b - a := by rw [hex_len] at hlt; exact hlt
    have h1 := htake_get (b - a) (s.drop a) i hi_ab
    have h2 := htake_get (c - a) (s.drop a) i (by omega)
    have h1' : (s.extract a b)[i]'hlt = s (i + a) := h1
    have h2' : (s.extract a c)[i]'hi2 = s (i + a) := h2
    exact h1'.trans h2'.symm
  · have hi_ge : b - a ≤ i := by rw [hex_len] at hlt; omega
    have hi_bc : i - (b - a) < c - b := by rw [hex_len] at hi2; omega
    have h1 := htake_get (c - b) (s.drop b) (i - (b - a)) hi_bc
    have h2 := htake_get (c - a) (s.drop a) i (by omega)
    have hidx : i - (b - a) + b = i + a := by omega
    calc
      (s.extract b c)[i - (s.extract a b).length]'(by simp [hex_len] at hi1 ⊢; omega)
        = (s.extract b c)[i - (b - a)]'(by rw [hex_len]; exact hi_bc) := by simp [hex_len]
      _ = s (i - (b - a) + b) := h1
      _ = s (i + a) := by rw [hidx]
      _ = (s.extract a c)[i]'hi2 := h2.symm

/-- `V^ω` contains a rich ω-word if and only if `V∗` is infix complete (`main.tex:1145-1152`). -/
theorem exists_rich_omegaPow_iff_infixComplete_kstar {α : Type*} [Finite α] [Inhabited α]
    (V : Language α) :
    (∃ ξ : ωSequence α, ξ ∈ V^ω ∧ IsRich ξ) ↔ IsInfixComplete (V∗) := by
  constructor
  · rintro ⟨ξ, hξV, hrich⟩
    rw [ωLanguage.omegaPow_seq_prop] at hξV
    obtain ⟨f, hmono, h0, hf⟩ := hξV
    have hpref : ∀ m : ℕ, ξ.extract 0 (f m) ∈ V∗ := by
      intro m
      induction m with
      | zero =>
        rw [h0]
        change [] ∈ V∗
        exact Language.nil_mem_kstar V
      | succ m ih =>
        have hcat := extract_append_extract ξ (Nat.zero_le (f m)) (hmono (Nat.lt_succ_self m)).le
        rw [← hcat]
        have hmem : ξ.extract 0 (f m) ++ ξ.extract (f m) (f (m + 1)) ∈ V∗ * V :=
          Language.append_mem_mul ih (hf m)
        exact (show V∗ * V ≤ V∗ from kstar_mul_le_kstar) hmem
    rw [isInfixComplete_iff]
    intro w
    obtain ⟨k, hk⟩ := hasFactor_iff_exists_extract.mp ((isRich_iff.mp hrich) w)
    have hge : k + w.length ≤ f (k + w.length) := hmono.id_le (k + w.length)
    refine ⟨ξ.extract 0 k, ξ.extract (k + w.length) (f (k + w.length)), ?_⟩
    have hcat1 := extract_append_extract ξ (Nat.zero_le k) (Nat.le_add_right k w.length)
    rw [hk] at hcat1
    rw [hcat1, extract_append_extract ξ (Nat.zero_le _) hge]
    exact hpref (k + w.length)
  · intro hinc
    let a₀ : α := default
    obtain ⟨enum, henum⟩ := exists_surjective_nat (List α)
    have hex : ∀ n : ℕ, ∃ z : List α, z ∈ V∗ ∧ z ≠ [] ∧
        ∃ x y : List α, x ++ enum n ++ y = z := by
      intro n
      obtain ⟨x, y, hxy⟩ := (isInfixComplete_iff.mp hinc) (a₀ :: enum n)
      refine ⟨x ++ (a₀ :: enum n) ++ y, hxy, ?_, x ++ [a₀], y, by simp⟩
      intro hnil
      have hlen := congrArg List.length hnil
      simp at hlen
    choose z hzV hzne hfactor using hex
    let zs : ωSequence (List α) := ⟨z⟩
    let ξ : ωSequence α := zs.flatten
    have hξVstar : ξ ∈ (V∗)^ω := by
      refine ⟨zs, rfl, fun n => ?_⟩
      change z n ∈ V∗ - 1
      exact ⟨hzV n, hzne n⟩
    have hξV : ξ ∈ V^ω := by
      rwa [ωLanguage.kstar_omegaPow_eq_omegaPow] at hξVstar
    refine ⟨ξ, hξV, isRich_iff.mpr fun u => ?_⟩
    obtain ⟨n, rfl⟩ := henum u
    obtain ⟨x, y, hxy⟩ := hfactor n
    have hpos : ∀ k : ℕ, 0 < (zs k).length := fun k => List.length_pos_of_ne_nil (hzne k)
    have hcum : ξ.extract (zs.cumLen n) (zs.cumLen (n + 1)) = z n :=
      ωSequence.extract_flatten hpos n
    have hlen_z : (z n).length = x.length + (enum n).length + y.length := by
      rw [← hxy]; simp [Nat.add_assoc]
    have htake_len : ∀ (m : ℕ) (t : ωSequence α), (t.take m).length = m := by
      intro m
      induction m with
      | zero => intro t; simp [ωSequence.take]
      | succ m ih => intro t; simp [ωSequence.take, ih]
    have htake_get : ∀ (m : ℕ) (t : ωSequence α) (i : ℕ) (hi : i < m),
        (t.take m)[i]'(by rw [htake_len]; exact hi) = t i := by
      intro m
      induction m with
      | zero => intro _ _ hi; omega
      | succ m ih =>
        intro t i hi
        cases i with
        | zero => rfl
        | succ i => simp [ωSequence.take, ωSequence.tail]
    have hdiff : zs.cumLen (n + 1) - zs.cumLen n = (z n).length := by
      have := congrArg List.length hcum
      simpa [ωSequence.extract, htake_len] using this
    refine hasFactor_iff.mpr ⟨zs.cumLen n + x.length, fun i => ?_⟩
    have hi_z : x.length + i.1 < (z n).length := by omega
    have hget_z : (z n)[x.length + i.1]'hi_z = (enum n)[i] := by
      have h1 : (x ++ enum n ++ y)[x.length + i.1]'(by simp; omega) = (enum n)[i] := by
        rw [List.getElem_append_left (by simp),
          List.getElem_append_right (Nat.le_add_right _ _)]
        simp
      simpa [hxy] using h1
    have hget_ex := htake_get (zs.cumLen (n + 1) - zs.cumLen n) (ξ.drop (zs.cumLen n))
      (x.length + i.1) (by omega)
    have hget_ex' : (z n)[x.length + i.1]'hi_z = ξ (zs.cumLen n + (x.length + i.1)) := by
      have hsub : (ξ.extract (zs.cumLen n) (zs.cumLen (n + 1)))[x.length + i.1]'(by
          rw [hcum]; exact hi_z) = ξ (zs.cumLen n + (x.length + i.1)) := by
        have h' : (ξ.extract (zs.cumLen n) (zs.cumLen (n + 1)))[x.length + i.1]'(by
            rw [hcum]; exact hi_z) = (ξ.drop (zs.cumLen n)) (x.length + i.1) := hget_ex
        rw [h']
        simp [ωSequence.drop, Nat.add_comm]
      simpa [hcum] using hsub
    rw [Nat.add_assoc, ← hget_ex', hget_z]

/-! ### Computable Finite-Automaton Constructions -/

/-- Computable Finset powerset determinization of a finite NFA. -/
def nfaToFinsetDFA {Q α : Type*} [Fintype Q]
    (na : NA.FinAcc Q α)
    [∀ q a q', Decidable (na.Tr q a q')]
    [DecidablePred (· ∈ na.start)] :
    DA.FinAcc (Finset Q) α where
  tr S a := Finset.univ.filter fun q' => ∃ q ∈ S, na.Tr q a q'
  start := Finset.univ.filter fun q => q ∈ na.start
  accept := { S : Finset Q | ∃ q ∈ S, q ∈ na.accept }

theorem mem_nfaToFinsetDFA_accept {Q α : Type*} [Fintype Q]
    (na : NA.FinAcc Q α)
    [∀ q a q', Decidable (na.Tr q a q')]
    [DecidablePred (· ∈ na.start)] (S : Finset Q) :
    S ∈ (nfaToFinsetDFA na).accept ↔ ∃ q ∈ S, q ∈ na.accept := by
  rw [nfaToFinsetDFA]
  rfl

theorem nfaToFinsetDFA_mtr {Q α : Type*} [Fintype Q]
    (na : NA.FinAcc Q α)
    [∀ q a q', Decidable (na.Tr q a q')]
    [DecidablePred (· ∈ na.start)]
    (S : Finset Q) (w : List α) (q' : Q) :
    q' ∈ (nfaToFinsetDFA na).mtr S w ↔ ∃ q ∈ S, na.MTr q w q' := by
  induction w generalizing S with
  | nil =>
    simp only [FLTS.mtr_nil_eq, LTS.MTr.nil_iff, exists_eq_right]
  | cons a rest ih =>
    change q' ∈ (nfaToFinsetDFA na).mtr ((nfaToFinsetDFA na).tr S a) rest ↔ _
    rw [ih]
    simp only [nfaToFinsetDFA, Finset.mem_filter, Finset.mem_univ, true_and, LTS.MTr.cons_iff]
    constructor
    · rintro ⟨r, ⟨q, hqS, hqr⟩, hrq'⟩
      exact ⟨q, hqS, r, hqr, hrq'⟩
    · rintro ⟨q, hqS, r, hqr, hrq'⟩
      exact ⟨r, ⟨q, hqS, hqr⟩, hrq'⟩

theorem language_nfaToFinsetDFA {Q α : Type*} [Fintype Q]
    (na : NA.FinAcc Q α)
    [∀ q a q', Decidable (na.Tr q a q')]
    [DecidablePred (· ∈ na.start)] :
    Acceptor.language (nfaToFinsetDFA na) = Acceptor.language na := by
  ext w
  simp only [Acceptor.mem_language]
  change (∃ q' ∈ (nfaToFinsetDFA na).mtr (nfaToFinsetDFA na).start w, q' ∈ na.accept) ↔
    ∃ s ∈ na.start, ∃ s' ∈ na.accept, na.MTr s w s'
  simp_rw [nfaToFinsetDFA_mtr]
  simp only [nfaToFinsetDFA, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q', ⟨q, hq, htr⟩, hq'⟩
    exact ⟨q, hq, q', hq', htr⟩
  · rintro ⟨q, hq, q', hq', htr⟩
    exact ⟨q', ⟨q, hq, htr⟩, hq'⟩

/-- Computable step finset for the Kleene star DFA construction. -/
private def dfaKStarNext {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (da : DA.FinAcc Q α) (S : Finset (Option Q)) (a : α) : Finset (Option Q) :=
  (Finset.univ.filter fun r : Q =>
    (∃ q : Q, some q ∈ S ∧ da.tr q a = r) ∨ (none ∈ S ∧ da.tr da.start a = r)).image some

/-- Computable Finset powerset DFA recognizing `(L(da))∗` for any finite DFA `da`. -/
def dfaKStar {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (da : DA.FinAcc Q α) [DecidablePred (· ∈ da.accept)] :
    DA.FinAcc (Finset (Option Q)) α where
  tr S a :=
    let next := dfaKStarNext da S a
    if ∃ r : Q, r ∈ da.accept ∧ some r ∈ next then insert none next else next
  start := {none}
  accept := { S : Finset (Option Q) | none ∈ S }

theorem mem_dfaKStar_accept {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (da : DA.FinAcc Q α) [DecidablePred (· ∈ da.accept)] (S : Finset (Option Q)) :
    S ∈ (dfaKStar da).accept ↔ none ∈ S := by
  rw [dfaKStar]
  rfl

theorem language_dfaKStar {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (da : DA.FinAcc Q α) [DecidablePred (· ∈ da.accept)] :
    Acceptor.language (dfaKStar da) = (Acceptor.language da)∗ := by
  have hinv : ∀ w : List α,
      (∀ r : Q, some r ∈ (dfaKStar da).mtr (dfaKStar da).start w ↔
        ∃ u v : List α, u ++ v = w ∧ u ∈ (Acceptor.language da)∗ ∧ v ≠ [] ∧
          da.mtr da.start v = r) ∧
      (none ∈ (dfaKStar da).mtr (dfaKStar da).start w ↔ w ∈ (Acceptor.language da)∗) := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      refine ⟨fun r => ?_, ?_⟩
      · simp only [FLTS.mtr_nil_eq, dfaKStar, Finset.mem_singleton, reduceCtorEq, false_iff]
        rintro ⟨u, v, huv, _, hv, _⟩
        exact hv (List.append_eq_nil_iff.mp huv).2
      · simp [dfaKStar, Language.nil_mem_kstar]
    | append_singleton w a ih =>
      rw [FLTS.mtr_concat_eq]
      set S := (dfaKStar da).mtr (dfaKStar da).start w
      let next := dfaKStarNext da S a
      have hnext_some : ∀ r : Q, some r ∈ next ↔
          ∃ u v : List α, u ++ v = w ++ [a] ∧ u ∈ (Acceptor.language da)∗ ∧ v ≠ [] ∧
            da.mtr da.start v = r := by
        intro r
        simp only [next, dfaKStarNext, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and, Option.some.injEq, exists_eq_right]
        constructor
        · rintro (⟨q, hqS, hqr⟩ | ⟨hnone, hstart⟩)
          · obtain ⟨u, v, huv, hu, hv, hvr⟩ := (ih.1 q).mp hqS
            refine ⟨u, v ++ [a], by rw [← List.append_assoc, huv], hu, by simp, ?_⟩
            rw [FLTS.mtr_concat_eq, hvr, hqr]
          · exact ⟨w, [a], rfl, ih.2.mp hnone, by simp, by simpa [FLTS.mtr] using hstart⟩
        · rintro ⟨u, v, huv, hu, hv, hvr⟩
          rcases List.eq_nil_or_concat' v with rfl | ⟨v', b, rfl⟩
          · exact absurd rfl hv
          rw [← List.append_assoc] at huv
          have hpair := List.append_inj_left' huv rfl
          have hba : b = a := by
            have := List.append_inj_right' huv rfl
            simpa using this
          subst hba
          cases v' with
          | nil =>
            simp only [List.append_nil] at hpair
            subst hpair
            exact Or.inr ⟨ih.2.mpr hu, by simpa [FLTS.mtr] using hvr⟩
          | cons c cs =>
            refine Or.inl ⟨da.mtr da.start (c :: cs), (ih.1 _).mpr ⟨u, c :: cs, hpair, hu,
              by simp, rfl⟩, ?_⟩
            have hvr' : da.mtr da.start ((c :: cs) ++ [b]) = r := hvr
            rwa [FLTS.mtr_concat_eq] at hvr'
      have hnext_none : none ∉ next := by
        simp [next, dfaKStarNext]
      have htr_def : (dfaKStar da).tr S a =
          if ∃ r : Q, r ∈ da.accept ∧ some r ∈ next then insert none next else next := rfl
      refine ⟨fun r => ?_, ?_⟩
      · rw [htr_def]
        split_ifs
        · simp only [Finset.mem_insert, reduceCtorEq, false_or, hnext_some]
        · exact hnext_some r
      · rw [htr_def]
        split_ifs with hacc
        · simp only [Finset.mem_insert, true_or, true_iff]
          obtain ⟨r, hrAcc, hrNext⟩ := hacc
          obtain ⟨u, v, huv, hu, _, hvr⟩ := (hnext_some r).mp hrNext
          rw [← huv]
          have hvL : v ∈ Acceptor.language da := by
            rw [Acceptor.mem_language]
            change da.mtr da.start v ∈ da.accept
            rwa [hvr]
          exact (show (Acceptor.language da)∗ * Acceptor.language da ≤ (Acceptor.language da)∗ from
            kstar_mul_le_kstar) (Language.append_mem_mul hu hvL)
        · simp only [hnext_none, false_iff]
          intro hmem
          rw [Language.mem_kstar_iff_exists_nonempty] at hmem
          obtain ⟨L, hLflat, hLall⟩ := hmem
          rcases List.eq_nil_or_concat' L with rfl | ⟨L', v, rfl⟩
          · simp at hLflat
          have hv_mem := hLall v (by simp)
          have hu_mem : L'.flatten ∈ (Acceptor.language da)∗ :=
            Language.join_mem_kstar fun y hy => (hLall y (by simp [hy])).1
          have hflat : L'.flatten ++ v = w ++ [a] := by simpa using hLflat.symm
          apply hacc
          refine ⟨da.mtr da.start v, ?_, (hnext_some _).mpr ⟨L'.flatten, v, hflat, hu_mem,
            hv_mem.2, rfl⟩⟩
          exact (Acceptor.mem_language da v).mp hv_mem.1
  ext w
  simp only [Acceptor.mem_language]
  exact (hinv w).2

/-- One step of forward reachability in a finite LTS. -/
private def ltsStepFinset {Q α : Type*} [Fintype Q] [Fintype α] [DecidableEq Q]
    (lts : LTS Q α) [∀ q a q', Decidable (lts.Tr q a q')] (R : Finset Q) : Finset Q :=
  R ∪ Finset.univ.filter fun q' => ∃ q ∈ R, ∃ a : α, lts.Tr q a q'

/-- Computable finite set of all states reachable from `s` in a finite LTS. -/
def ltsReachFinset {Q α : Type*} [Fintype Q] [Fintype α] [DecidableEq Q]
    (lts : LTS Q α) [∀ q a q', Decidable (lts.Tr q a q')] (s : Q) : Finset Q :=
  (ltsStepFinset lts)^[Fintype.card Q] {s}

theorem mem_ltsReachFinset_iff {Q α : Type*} [Fintype Q] [Fintype α] [DecidableEq Q]
    (lts : LTS Q α) [∀ q a q', Decidable (lts.Tr q a q')] (s t : Q) :
    t ∈ ltsReachFinset lts s ↔ ∃ w : List α, lts.MTr s w t := by
  have hsub_step : ∀ R : Finset Q, R ⊆ ltsStepFinset lts R := fun R => by
    unfold ltsStepFinset; exact Finset.subset_union_left
  have hmono_iter : ∀ {k m : ℕ}, k ≤ m →
      (ltsStepFinset lts)^[k] {s} ⊆ (ltsStepFinset lts)^[m] {s} := by
    intro k m h
    induction h with
    | refl => exact Finset.Subset.rfl
    | step _ ih => rw [Function.iterate_succ_apply']; exact ih.trans (hsub_step _)
  have hfix : ltsStepFinset lts (ltsReachFinset lts s) = ltsReachFinset lts s := by
    by_contra hne
    have hstrict : ∀ k ≤ Fintype.card Q, k + 1 ≤ ((ltsStepFinset lts)^[k] {s}).card := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hsub := hmono_iter (Nat.le_succ k)
        have hneq : (ltsStepFinset lts)^[k] {s} ≠ (ltsStepFinset lts)^[k + 1] {s} := by
          intro heq
          have hst : ∀ m, (ltsStepFinset lts)^[k + m] {s} = (ltsStepFinset lts)^[k] {s} := by
            intro m
            induction m with
            | zero => simp
            | succ m ihm =>
              rw [show k + (m + 1) = (k + m) + 1 by omega, Function.iterate_succ_apply', ihm,
                ← Function.iterate_succ_apply' (ltsStepFinset lts) k {s}]
              exact heq.symm
          have h1 := hst (Fintype.card Q - k)
          have h2 := hst (Fintype.card Q - k + 1)
          have hk1 : k + (Fintype.card Q - k) = Fintype.card Q := by omega
          have hk2 : k + (Fintype.card Q - k + 1) = Fintype.card Q + 1 := by omega
          rw [hk1] at h1
          rw [hk2, Function.iterate_succ_apply'] at h2
          exact hne (by rw [ltsReachFinset, h2, h1])
        have hlt : ((ltsStepFinset lts)^[k] {s}).card < ((ltsStepFinset lts)^[k + 1] {s}).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hneq⟩)
        have hih := ih (by omega)
        omega
    have hcard : Fintype.card Q + 1 ≤ (ltsReachFinset lts s).card := hstrict (Fintype.card Q) le_rfl
    have hle : (ltsReachFinset lts s).card ≤ Fintype.card Q := Finset.card_le_univ _
    omega
  constructor
  · intro ht
    have hsound : ∀ k r, r ∈ (ltsStepFinset lts)^[k] {s} → ∃ w : List α, lts.MTr s w r := by
      intro k
      induction k with
      | zero =>
        intro r hr
        simp only [Function.iterate_zero, id_eq, Finset.mem_singleton] at hr
        subst hr
        exact ⟨[], LTS.MTr.refl⟩
      | succ k ih =>
        intro r hr
        rw [Function.iterate_succ_apply'] at hr
        simp only [ltsStepFinset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and] at hr
        rcases hr with hr | ⟨q, hq, a, hqr⟩
        · exact ih r hr
        · obtain ⟨w, hw⟩ := ih q hq
          exact ⟨w ++ [a], LTS.MTr.stepR lts hw hqr⟩
    exact hsound (Fintype.card Q) t ht
  · rintro ⟨w, hw⟩
    induction w using List.reverseRecOn generalizing t with
    | nil =>
      rw [← hw.nil_eq]
      exact hmono_iter (Nat.zero_le _) (Finset.mem_singleton_self s)
    | append_singleton w a ih =>
      obtain ⟨r, hr, hra⟩ := LTS.MTr.split hw
      have hra' : lts.Tr r a t := LTS.MTr.single_invert (lts := lts) r a t hra
      rw [← hfix]
      simp only [ltsStepFinset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr ⟨r, ih r hr, a, hra'⟩

end Papers.arxiv_2507_03465

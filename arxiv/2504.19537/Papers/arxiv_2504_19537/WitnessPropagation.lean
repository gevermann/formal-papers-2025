module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Becker, Giuseppa Castiglione,
   Giovanna D'Agostino, Alberto Policriti, Nicola Prezza, Antonio Restivo, Brian Riccardi,
   "Universally Wheeler Languages", arXiv:2504.19537, https://arxiv.org/abs/2504.19537. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19537.WitnessTable
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Witness-Table Propagation Phases of Repaired Algorithm 1 (Section 4.1)

This module formalizes the product-automaton transition bound, adjacency-list representation, and
Phases 1–3 of Algorithm 1 (`main.tex:492-561`) with the sharp cap-3 incoming-label repair:

* **Product transition bound (`PDFA.numEdges_prod_le`)**:
  `|E(D²)| ≤ |Q| · |E(D)|`, matching `main.tex:553-554`.
* **Adjacency-list representation (`PDFA.AdjRep`)**:
  A duplicate-free state list `states` and per-state outgoing transition lists `outList p` matching
  `M.step`, with total adjacency length `∑ p, (outList p).length = M.numEdges` (`m`) and canonical
  constructor `PDFA.adjRepOfFintype` for any finite `PDFA`.
* **Phase 1 (`computeLam3`)**:
  Scans all transitions once in `n + m` steps to collect up to `3` distinct incoming labels per
  state (`computeLam3_isMaximalCap3`).
* **Phases 2–3 (`uwBaseQueue`, `uwPropRun`)**:
  Populates the base witness queue (at most `9 n² + 2 n` entries) and propagates witness pairs
  along transitions of `D²` while capping each table entry `T[p, q]` at size `2`. An explicit
  potential function bounds total propagation work by `9 n² + 2 n + 4 n m` and guarantees
  termination and exactness (`uwPropRun_two_le_iff`).

## Main definitions

* `Papers.arxiv_2504_19537.PDFA.AdjRep`
* `Papers.arxiv_2504_19537.computeLam3`
* `Papers.arxiv_2504_19537.uwPropRun`

## Main results

* `Papers.arxiv_2504_19537.PDFA.numEdges_prod_le`
* `Papers.arxiv_2504_19537.computeLam3_isMaximalCap3`
* `Papers.arxiv_2504_19537.uwPropRun_two_le_iff`
* `Papers.arxiv_2504_19537.uwPropRun_steps_le`
-/

public section

namespace Papers.arxiv_2504_19537

universe u v

/-! ### Product transition bound and adjacency-list representation -/

namespace PDFA

/-- **Transition count bound for `D²` (`main.tex:553-554`)**: the squared automaton `M.prod` has at
most `n · m` defined transitions, where `n = |Q|` and `m = M.numEdges`. -/
theorem numEdges_prod_le {α : Type u} {Q : Type v} [Fintype α] [Fintype Q] (M : PDFA α Q) :
    M.prod.numEdges ≤ Fintype.card Q * M.numEdges := by
  classical
  rw [numEdges_eq_ncard, numEdges_eq_ncard]
  let E2 := Finset.univ.filter fun pqa : (Q × Q) × α => (M.prod.step pqa.1 pqa.2).isSome
  let E1 := Finset.univ.filter fun qa : Q × α => (M.step qa.1 qa.2).isSome
  have hE2 : ({pqa : (Q × Q) × α | (M.prod.step pqa.1 pqa.2).isSome} : Set _).ncard = E2.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext x; simp [E2]
  have hE1 : ({qa : Q × α | (M.step qa.1 qa.2).isSome} : Set _).ncard = E1.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext x; simp [E1]
  rw [hE2, hE1, ← Finset.card_univ, ← Finset.card_product]
  let f : (Q × Q) × α → Q × (Q × α) := fun pqa => (pqa.1.2, (pqa.1.1, pqa.2))
  have hf_inj : Function.Injective f := by
    rintro ⟨⟨p₁, q₁⟩, a₁⟩ ⟨⟨p₂, q₂⟩, a₂⟩ h
    simp only [f, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl
  have hf_img : E2.image f ⊆ (Finset.univ : Finset Q) ×ˢ E1 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨⟨⟨p, q⟩, a⟩, hm, rfl⟩
    have hsome : (M.prod.step (p, q) a).isSome := (Finset.mem_filter.mp hm).2
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    cases hp : M.step p a with
    | none =>
      have hst : M.prod.step (p, q) a = none := by
        change (M.step p a).bind _ = none
        rw [hp]
        rfl
      rw [hst] at hsome
      simp at hsome
    | some _ => simp
  calc E2.card = (E2.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ ((Finset.univ : Finset Q) ×ˢ E1).card := Finset.card_le_card hf_img

/-- An adjacency-list representation of a finite partial DFA `M`: a duplicate-free enumeration of
all states together with, for each state `p`, a duplicate-free list of all outgoing transitions
`(a, p')` with `M.step p a = some p'`. -/
structure AdjRep {α : Type u} {Q : Type v} (M : PDFA α Q) where
  /-- Complete duplicate-free list of states of `M`. -/
  states : List Q
  /-- No duplicate states. -/
  states_nodup : states.Nodup
  /-- Every state appears in `states`. -/
  mem_states : ∀ q : Q, q ∈ states
  /-- Outgoing transitions `(a, p')` from state `p`. -/
  outList : Q → List (α × Q)
  /-- No duplicate entries in `outList p`. -/
  outList_nodup : ∀ p : Q, (outList p).Nodup
  /-- Exact correspondence with `M.step`. -/
  mem_outList_iff : ∀ p a p', (a, p') ∈ outList p ↔ M.step p a = some p'

/-- Canonical `AdjRep` built from `[Fintype α]` and `[Fintype Q]`. -/
noncomputable def adjRepOfFintype {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] (M : PDFA α Q) : M.AdjRep where
  states := (Finset.univ : Finset Q).toList
  states_nodup := Finset.nodup_toList _
  mem_states q := Finset.mem_toList.mpr (Finset.mem_univ q)
  outList p := (Finset.univ : Finset α).toList.filterMap fun a =>
    (M.step p a).map fun p' => (a, p')
  outList_nodup p := by
    have hnd : ((Finset.univ : Finset α).toList).Nodup := Finset.nodup_toList _
    refine List.Nodup.filterMap ?_ hnd
    intro a₁ a₂ b h₁ h₂
    cases hs₁ : M.step p a₁ with
    | none => rw [hs₁] at h₁; simp at h₁
    | some q₁ =>
      cases hs₂ : M.step p a₂ with
      | none => rw [hs₂] at h₂; simp at h₂
      | some q₂ =>
        rw [hs₁] at h₁
        rw [hs₂] at h₂
        simp only [Option.map_some] at h₁ h₂
        have heq := Option.some.inj (h₁.trans h₂.symm)
        exact (Prod.mk.inj heq).1
  mem_outList_iff p a p' := by
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨a₀, _, hmap⟩
      cases hs : M.step p a₀ with
      | none => rw [hs] at hmap; simp at hmap
      | some q₀ =>
        rw [hs] at hmap
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
        rcases hmap with ⟨rfl, rfl⟩
        exact hs
    · intro h
      refine ⟨a, Finset.mem_toList.mpr (Finset.mem_univ a), ?_⟩
      simp [h]

theorem AdjRep.states_length {α : Type u} {Q : Type v} [Fintype Q]
    {M : PDFA α Q} (rep : M.AdjRep) :
    rep.states.length = Fintype.card Q := by
  classical
  have h1 : rep.states.toFinset = Finset.univ := by
    ext q
    simp [rep.mem_states q]
  rw [← List.toFinset_card_of_nodup rep.states_nodup, h1, Finset.card_univ]

theorem AdjRep.outList_length {α : Type u} {Q : Type v} [Fintype α]
    {M : PDFA α Q} (rep : M.AdjRep) (p : Q) :
    (rep.outList p).length = (Finset.univ.filter fun a : α => (M.step p a).isSome).card := by
  classical
  let s := (rep.outList p).toFinset
  have hs : s.card = (rep.outList p).length := List.toFinset_card_of_nodup (rep.outList_nodup p)
  rw [← hs]
  let f : α × Q → α := Prod.fst
  have hf_inj : Set.InjOn f s := by
    rintro ⟨a₁, q₁⟩ h₁ ⟨a₂, q₂⟩ h₂ heq
    dsimp only [f] at heq
    subst heq
    have hm₁ := (rep.mem_outList_iff p a₁ q₁).mp (List.mem_toFinset.mp h₁)
    have hm₂ := (rep.mem_outList_iff p a₁ q₂).mp (List.mem_toFinset.mp h₂)
    rw [hm₁] at hm₂
    cases Option.some.inj hm₂
    rfl
  have hf_img : s.image f = Finset.univ.filter fun a : α => (M.step p a).isSome := by
    ext a
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨a₀, q₀⟩, hm, rfl⟩
      have hst := (rep.mem_outList_iff p a₀ q₀).mp (List.mem_toFinset.mp hm)
      rw [hst]; rfl
    · intro hsome
      rcases Option.isSome_iff_exists.mp hsome with ⟨q₀, hst⟩
      exact ⟨(a, q₀), List.mem_toFinset.mpr ((rep.mem_outList_iff p a q₀).mpr hst), rfl⟩
  rw [← hf_img, Finset.card_image_of_injOn hf_inj]

theorem AdjRep.sum_outList_length {α : Type u} {Q : Type v} [Fintype α] [Fintype Q]
    {M : PDFA α Q} (rep : M.AdjRep) :
    (rep.states.map fun p => (rep.outList p).length).sum = M.numEdges := by
  classical
  have h1 : (rep.states.map fun p => (rep.outList p).length).sum =
      ∑ p ∈ rep.states.toFinset, (rep.outList p).length := by
    rw [List.sum_toFinset _ rep.states_nodup]
  have huniv : rep.states.toFinset = Finset.univ := by
    ext q; simp [rep.mem_states q]
  rw [h1, huniv, numEdges_eq_ncard]
  simp_rw [rep.outList_length]
  have hE1 : ({qa : Q × α | (M.step qa.1 qa.2).isSome} : Set _).ncard =
      (Finset.univ.filter fun qa : Q × α => (M.step qa.1 qa.2).isSome).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext x; simp
  rw [hE1]
  have hprod : (Finset.univ.filter fun qa : Q × α => (M.step qa.1 qa.2).isSome) =
      Finset.univ.biUnion (fun p : Q =>
        (Finset.univ.filter fun a : α => (M.step p a).isSome).map
          ⟨fun a => (p, a), fun _ _ h => (Prod.mk.inj h).2⟩) := by
    ext ⟨p, a⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map]
    constructor
    · intro h; exact ⟨p, a, h, rfl⟩
    · rintro ⟨p', a', h, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact h
  rw [hprod, Finset.card_biUnion]
  · simp
  · intro p₁ _ p₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    rcases hx₁ with ⟨a₁, _, rfl⟩
    rcases hx₂ with ⟨a₂, _, hEq⟩
    exact hne (Prod.mk.inj hEq).1.symm

end PDFA

/-! ### Auxiliary list and sum lemmas -/

private theorem list_sum_map_le {β : Type*} (l : List β) (f g : β → ℕ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (List.mem_cons_self ..))
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem list_sum_map_const {β : Type*} (l : List β) (c : ℕ) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    ring

private theorem list_sum_map_add {β : Type*} (l : List β) (f g : β → ℕ) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem list_sum_map_mul_left {β : Type*} (l : List β) (c : ℕ) (f : β → ℕ) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private theorem list_sum_map_mul_right {β : Type*} (l : List β) (f : β → ℕ) (c : ℕ) :
    (l.map fun x => f x * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private theorem list_sum_map_update_sub {β : Type*} [DecidableEq β]
    {l : List β} (hnd : l.Nodup) {x₀ : β} (hx₀ : x₀ ∈ l) (f : β → ℕ) (δ : ℕ)
    (hδ : δ ≤ f x₀) :
    (l.map fun x => if x = x₀ then f x₀ - δ else f x).sum + δ = (l.map f).sum := by
  induction l with
  | nil => cases hx₀
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases heq : x = x₀
    · subst heq
      have hrest : (xs.map fun y => if y = x then f x - δ else f y) = xs.map f := by
        apply List.map_congr_left
        intro y hy
        have hne : y ≠ x := fun h => hnd.1 (h ▸ hy)
        simp [hne]
      rw [ite_eq_left rfl, hrest]
      omega
    · have hx₀' : x₀ ∈ xs := (List.mem_cons.mp hx₀).resolve_left (Ne.symm heq)
      rw [ite_eq_right heq]
      have hsub := ih hnd.2 hx₀'
      omega

private theorem list_two_le_length_of_mem_ne {β : Type*} {l : List β} {x y : β}
    (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) : 2 ≤ l.length := by
  cases l with
  | nil => cases hx
  | cons a rest =>
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at hx hy
      exact absurd (hx.trans hy.symm) hne
    | cons b _ =>
      simp

/-! ### Phase 1: Computing cap-3 incoming label sets `λ'(q)` -/

/-- Work count of Phase 1: one unit per state plus one unit per outgoing transition. -/
def lam3Work {α : Type u} {Q : Type v} {M : PDFA α Q} (rep : M.AdjRep) : ℕ :=
  rep.states.length + (rep.states.map fun p => (rep.outList p).length).sum

theorem lam3Work_eq {α : Type u} {Q : Type v} [Fintype α] [Fintype Q]
    {M : PDFA α Q} (rep : M.AdjRep) :
    lam3Work rep = Fintype.card Q + M.numEdges := by
  unfold lam3Work
  rw [rep.states_length, rep.sum_outList_length]

section AlgorithmDefs

variable {α : Type u} {Q : Type v} [DecidableEq α] [DecidableEq Q]

/-- Insert `a` into `lam q` if `(lam q).length < 3` and `a ∉ lam q`. -/
def lam3Insert (lam : Q → List α) (aq : α × Q) : Q → List α :=
  fun r =>
    if r = aq.2 then
      if (lam aq.2).length < 3 ∧ aq.1 ∉ lam aq.2 then aq.1 :: lam aq.2 else lam aq.2
    else lam r

/-- Phase 1 (repaired lines 2–5 of Algorithm 1): scan every transition `(p, a, q)` in `rep` once
and record up to `3` distinct incoming labels per state. -/
def computeLam3 {M : PDFA α Q} (rep : M.AdjRep) : Q → List α :=
  rep.states.foldl (fun lam p => (rep.outList p).foldl lam3Insert lam) (fun _ => [])

private structure Lam3Inv (M : PDFA α Q) (lam : Q → List α) : Prop where
  nodup : ∀ q, (lam q).Nodup
  len_le : ∀ q, (lam q).length ≤ 3
  sound : ∀ q a, a ∈ lam q → a ∈ M.incomingLabels q

private theorem lam3Insert_inv {M : PDFA α Q} {lam : Q → List α} (hinv : Lam3Inv M lam)
    {a : α} {q : Q} (hinc : a ∈ M.incomingLabels q) :
    Lam3Inv M (lam3Insert lam (a, q)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r
    unfold lam3Insert
    dsimp only
    split_ifs with hr hcond
    · exact List.nodup_cons.mpr ⟨hcond.2, hinv.nodup q⟩
    · exact hinv.nodup q
    · exact hinv.nodup r
  · intro r
    unfold lam3Insert
    dsimp only
    split_ifs with hr hcond
    · simp only [List.length_cons]; omega
    · exact hinv.len_le q
    · exact hinv.len_le r
  · intro r x hx
    unfold lam3Insert at hx
    dsimp only at hx
    split_ifs at hx with hr hcond
    · subst hr
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hinc
      · exact hinv.sound r x hx'
    · subst hr; exact hinv.sound r x hx
    · exact hinv.sound r x hx

private theorem lam3Insert_mono {lam : Q → List α} {aq : α × Q} {r : Q} {x : α}
    (hx : x ∈ lam r) : x ∈ lam3Insert lam aq r := by
  unfold lam3Insert
  split_ifs with hr hcond
  · subst hr; exact List.mem_cons_of_mem _ hx
  · subst hr; exact hx
  · exact hx

private theorem lam3Insert_len_mono (lam : Q → List α) (aq : α × Q) (r : Q) :
    (lam r).length ≤ (lam3Insert lam aq r).length := by
  unfold lam3Insert
  split_ifs with hr hcond
  · subst hr; simp
  · subst hr; exact le_rfl
  · exact le_rfl

private theorem lam3Insert_covered (lam : Q → List α) (a : α) (q : Q) :
    a ∈ lam3Insert lam (a, q) q ∨ 3 ≤ (lam3Insert lam (a, q) q).length := by
  unfold lam3Insert
  dsimp only
  rw [ite_eq_left rfl]
  split_ifs with hcond
  · exact Or.inl (List.mem_cons_self ..)
  · by_cases ha : a ∈ lam q
    · exact Or.inl ha
    · right
      by_contra hlt
      exact hcond ⟨by omega, ha⟩

private theorem foldl_lam3Insert_inv {M : PDFA α Q} (p : Q) (edges : List (α × Q))
    (hedges : ∀ aq ∈ edges, M.step p aq.1 = some aq.2) {lam : Q → List α} (hinv : Lam3Inv M lam) :
    Lam3Inv M (edges.foldl lam3Insert lam) := by
  induction edges generalizing lam with
  | nil => exact hinv
  | cons aq rest ih =>
    simp only [List.foldl_cons]
    have hstep := hedges aq (List.mem_cons_self ..)
    have hinc : aq.1 ∈ M.incomingLabels aq.2 := (M.mem_incomingLabels).mpr ⟨p, hstep⟩
    exact ih (fun e he => hedges e (List.mem_cons_of_mem _ he)) (lam3Insert_inv hinv hinc)

private theorem foldl_lam3Insert_mono (edges : List (α × Q)) (lam : Q → List α) (r : Q) :
    (∀ x, x ∈ lam r → x ∈ edges.foldl lam3Insert lam r) ∧
      (lam r).length ≤ (edges.foldl lam3Insert lam r).length := by
  induction edges generalizing lam with
  | nil => exact ⟨fun _ h => h, le_rfl⟩
  | cons aq rest ih =>
    simp only [List.foldl_cons]
    have h1 := ih (lam3Insert lam aq)
    exact ⟨fun x hx => h1.1 x (lam3Insert_mono hx),
      le_trans (lam3Insert_len_mono lam aq r) h1.2⟩

private theorem foldl_lam3Insert_mem_covered (edges : List (α × Q)) (lam : Q → List α)
    {a : α} {q : Q} (hm : (a, q) ∈ edges) :
    a ∈ edges.foldl lam3Insert lam q ∨ 3 ≤ (edges.foldl lam3Insert lam q).length := by
  induction edges generalizing lam with
  | nil => cases hm
  | cons aq rest ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hm with rfl | hm'
    · have hcov := lam3Insert_covered lam a q
      have hmono := foldl_lam3Insert_mono rest (lam3Insert lam (a, q)) q
      rcases hcov with hin | hlen
      · exact Or.inl (hmono.1 a hin)
      · exact Or.inr (le_trans hlen hmono.2)
    · exact ih (lam3Insert lam aq) hm'

/-- Phase 1 computes a maximal cap-3 incoming-label selection `λ' : Q → Set α`. -/
theorem computeLam3_isMaximalCap3 {M : PDFA α Q} (rep : M.AdjRep) :
    M.IsMaximalIncomingCap 3 (fun q => {a | a ∈ computeLam3 rep q}) := by
  have houter : ∀ (ps : List Q) (lam : Q → List α), Lam3Inv M lam →
      Lam3Inv M (ps.foldl (fun l p => (rep.outList p).foldl lam3Insert l) lam) ∧
      (∀ q x, x ∈ lam q →
        x ∈ ps.foldl (fun l p => (rep.outList p).foldl lam3Insert l) lam q) ∧
      (∀ q, (lam q).length ≤
        (ps.foldl (fun l p => (rep.outList p).foldl lam3Insert l) lam q).length) ∧
      (∀ p ∈ ps, ∀ a q, (a, q) ∈ rep.outList p →
        a ∈ ps.foldl (fun l p => (rep.outList p).foldl lam3Insert l) lam q ∨
        3 ≤ (ps.foldl (fun l p => (rep.outList p).foldl lam3Insert l) lam q).length) := by
    intro ps
    induction ps with
    | nil =>
      intro lam hinv
      exact ⟨hinv, fun _ _ h => h, fun _ => le_rfl, fun _ hp => by cases hp⟩
    | cons p rest ih =>
      intro lam hinv
      simp only [List.foldl_cons]
      have hstepInv : Lam3Inv M ((rep.outList p).foldl lam3Insert lam) :=
        foldl_lam3Insert_inv p (rep.outList p)
          (fun aq haq => (rep.mem_outList_iff p aq.1 aq.2).mp haq) hinv
      rcases ih _ hstepInv with ⟨hI, hM, hL, hC⟩
      refine ⟨hI, ?_, ?_, ?_⟩
      · intro q x hx
        exact hM q x ((foldl_lam3Insert_mono (rep.outList p) lam q).1 x hx)
      · intro q
        exact le_trans (foldl_lam3Insert_mono (rep.outList p) lam q).2 (hL q)
      · intro p₀ hp₀ a q hmem
        rcases List.mem_cons.mp hp₀ with rfl | hp'
        · rcases foldl_lam3Insert_mem_covered (rep.outList p₀) lam hmem with hin | hlen
          · exact Or.inl (hM q a hin)
          · exact Or.inr (le_trans hlen (hL q))
        · exact hC p₀ hp' a q hmem
  have hinit : Lam3Inv M (fun _ => []) :=
    ⟨fun _ => List.nodup_nil, fun _ => by simp, fun _ _ h => by cases h⟩
  rcases houter rep.states (fun _ => []) hinit with ⟨hInv, _, _, hCov⟩
  have hcard_eq : ∀ q, ({a | a ∈ computeLam3 rep q} : Set α).ncard =
      (computeLam3 rep q).length := by
    intro q
    have hndq : (computeLam3 rep q).Nodup := hInv.nodup q
    have hset : ({a | a ∈ computeLam3 rep q} : Set α) = ((computeLam3 rep q).toFinset : Set α) := by
      ext a; simp
    rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hndq]
  refine ⟨?_, ?_, ?_⟩
  · intro q a ha
    exact hInv.sound q a ha
  · intro q
    rw [hcard_eq q]
    exact hInv.len_le q
  · intro q hlt
    rw [hcard_eq q] at hlt
    ext a
    constructor
    · exact fun ha => hInv.sound q a ha
    · intro ha
      rcases (M.mem_incomingLabels).mp ha with ⟨p, hstep⟩
      have hmem : (a, q) ∈ rep.outList p := (rep.mem_outList_iff p a q).mpr hstep
      have hc : a ∈ computeLam3 rep q ∨ 3 ≤ (computeLam3 rep q).length :=
        hCov p (rep.mem_states p) a q hmem
      rcases hc with hin | hge
      · exact hin
      · omega

theorem computeLam3_len_le {M : PDFA α Q} (rep : M.AdjRep) (q : Q) :
    (computeLam3 rep q).length ≤ 3 := by
  have hcap := computeLam3_isMaximalCap3 rep
  have hnd : (computeLam3 rep q).Nodup := by
    have houter : ∀ (ps : List Q) (lam : Q → List α), Lam3Inv M lam →
        Lam3Inv M (ps.foldl (fun l p => (rep.outList p).foldl lam3Insert l) lam) := by
      intro ps
      induction ps with
      | nil => intro _ h; exact h
      | cons p rest ih =>
        intro lam h
        exact ih _ (foldl_lam3Insert_inv p (rep.outList p)
          (fun aq haq => (rep.mem_outList_iff p aq.1 aq.2).mp haq) h)
    exact (houter rep.states (fun _ => [])
      ⟨fun _ => List.nodup_nil, fun _ => by simp, fun _ _ h => by cases h⟩).nodup q
  have hset : ({a | a ∈ computeLam3 rep q} : Set α) = ((computeLam3 rep q).toFinset : Set α) := by
    ext a; simp
  have hc := hcap.card_le q
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd] at hc
  exact hc

/-! ### Phases 2–3: Base queue construction and witness propagation -/

/-- Base witness items pushed for a single ordered pair `(p, q)` with `p ≠ q`. -/
def uwBaseForPair (M : PDFA α Q) (lam3 : Q → List α) (p q : Q) : List (Q × Q × WitnessPair α) :=
  if p = q then []
  else
    let sufL := if M.start = some p then [(p, q, WitnessPair.leftSuffix)] else []
    let sufR := if M.start = some q then [(p, q, WitnessPair.rightSuffix)] else []
    let lets := (lam3 p).flatMap fun a =>
      (lam3 q).filterMap fun b =>
        if a ≠ b then some (p, q, WitnessPair.letters a b) else none
    sufL ++ sufR ++ lets

/-- Phase 2 (lines 6–18 of Algorithm 1): build the initial witness queue `A`. -/
def uwBaseQueue (M : PDFA α Q) (rep : M.AdjRep) (lam3 : Q → List α) :
    List (Q × Q × WitnessPair α) :=
  rep.states.flatMap fun p => rep.states.flatMap fun q => uwBaseForPair M lam3 p q

omit [DecidableEq α] [DecidableEq Q] in
/-- Work count of Phase 2: iterating over `(p, q)` and `lam3 p × lam3 q`. -/
def uwBaseWork {M : PDFA α Q} (rep : M.AdjRep) (lam3 : Q → List α) : ℕ :=
  (rep.states.map fun p =>
    (rep.states.map fun q => 1 + (lam3 p).length * (lam3 q).length).sum).sum

private theorem uwBaseForPair_length_le (M : PDFA α Q) (lam3 : Q → List α)
    (hlen : ∀ r, (lam3 r).length ≤ 3) (p q : Q) :
    (uwBaseForPair M lam3 p q).length ≤
      (if M.start = some p then 1 else 0) + (if M.start = some q then 1 else 0) + 9 := by
  unfold uwBaseForPair
  by_cases hpq : p = q
  · rw [ite_eq_left hpq]; simp
  · rw [ite_eq_right hpq]
    dsimp only
    simp only [List.length_append]
    have hL : (if M.start = some p then [(p, q, (WitnessPair.leftSuffix : WitnessPair α))]
        else []).length = if M.start = some p then 1 else 0 := by split_ifs <;> simp
    have hR : (if M.start = some q then [(p, q, (WitnessPair.rightSuffix : WitnessPair α))]
        else []).length = if M.start = some q then 1 else 0 := by split_ifs <;> simp
    have hlets : ((lam3 p).flatMap fun a =>
        (lam3 q).filterMap fun b =>
          if a ≠ b then some (p, q, WitnessPair.letters a b) else none).length ≤
        (lam3 p).length * (lam3 q).length := by
      rw [List.length_flatMap]
      calc ((lam3 p).map fun a => ((lam3 q).filterMap fun b =>
            if a ≠ b then some (p, q, WitnessPair.letters a b) else none).length).sum
          ≤ ((lam3 p).map fun _ => (lam3 q).length).sum := by
            refine list_sum_map_le _ _ _ fun a _ => List.length_filterMap_le _ _
        _ = (lam3 p).length * (lam3 q).length := list_sum_map_const _ _
    have h9 : (lam3 p).length * (lam3 q).length ≤ 9 := by
      have hp := hlen p
      have hq := hlen q
      nlinarith
    omega

theorem uwBaseQueue_length_le [Fintype Q] (M : PDFA α Q) (rep : M.AdjRep) (lam3 : Q → List α)
    (hlen : ∀ r, (lam3 r).length ≤ 3) :
    (uwBaseQueue M rep lam3).length ≤ 9 * (Fintype.card Q) ^ 2 + 2 * Fintype.card Q := by
  unfold uwBaseQueue
  rw [List.length_flatMap]
  have hinner : ∀ p ∈ rep.states,
      ((rep.states.flatMap fun q => uwBaseForPair M lam3 p q).length) ≤
        (if M.start = some p then rep.states.length else 0) + 1 + 9 * rep.states.length := by
    intro p _
    rw [List.length_flatMap]
    have h1 : (rep.states.map fun q => (uwBaseForPair M lam3 p q).length).sum ≤
        (rep.states.map fun q =>
          (if M.start = some p then 1 else 0) + (if M.start = some q then 1 else 0) + 9).sum :=
      list_sum_map_le _ _ _ fun q _ => uwBaseForPair_length_le M lam3 hlen p q
    have h2 : (rep.states.map fun q =>
          (if M.start = some p then 1 else 0) + (if M.start = some q then 1 else 0) + 9).sum =
        (rep.states.map fun _ => if M.start = some p then 1 else 0).sum +
        (rep.states.map fun q => if M.start = some q then 1 else 0).sum +
        (rep.states.map fun _ => 9).sum := by
      rw [list_sum_map_add, list_sum_map_add]
    have hstart_sum : ∀ (l : List Q), l.Nodup →
        (l.map fun q => if M.start = some q then 1 else 0).sum ≤ 1 := by
      intro l hnd
      induction l with
      | nil => simp
      | cons q qs ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.sum_cons]
        split_ifs with hs
        · have hzero : (qs.map fun r => if M.start = some r then 1 else 0).sum = 0 := by
            have hcongr : (qs.map fun r => if M.start = some r then 1 else 0) =
                qs.map fun _ => 0 := by
              apply List.map_congr_left
              intro r hr
              have hne : M.start ≠ some r := by
                rw [hs]
                intro hEq
                exact hnd.1 ((Option.some.inj hEq) ▸ hr)
              simp [hne]
            rw [hcongr, list_sum_map_const, mul_zero]
          omega
        · have := ih hnd.2
          omega
    rw [list_sum_map_const, list_sum_map_const] at h2
    have hstart := hstart_sum rep.states rep.states_nodup
    have hleft : rep.states.length * (if M.start = some p then 1 else 0) =
        if M.start = some p then rep.states.length else 0 := by split_ifs <;> simp
    omega
  have hstart_outer : ∀ (l : List Q), l.Nodup →
      (l.map fun p => if M.start = some p then rep.states.length else 0).sum ≤
        rep.states.length := by
    intro l hnd
    induction l with
    | nil => simp
    | cons p ps ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons]
      split_ifs with hs
      · have hzero : (ps.map fun r =>
            if M.start = some r then rep.states.length else 0).sum = 0 := by
          have hcongr : (ps.map fun r => if M.start = some r then rep.states.length else 0) =
              ps.map fun _ => 0 := by
            apply List.map_congr_left
            intro r hr
            have hne : M.start ≠ some r := by
              rw [hs]
              intro hEq
              exact hnd.1 ((Option.some.inj hEq) ▸ hr)
            simp [hne]
          rw [hcongr, list_sum_map_const, mul_zero]
        omega
      · have := ih hnd.2
        omega
  calc (rep.states.map fun p => (rep.states.flatMap fun q => uwBaseForPair M lam3 p q).length).sum
      ≤ (rep.states.map fun p =>
          (if M.start = some p then rep.states.length else 0) + 1 + 9 * rep.states.length).sum :=
        list_sum_map_le _ _ _ hinner
    _ = (rep.states.map fun p => if M.start = some p then rep.states.length else 0).sum +
          rep.states.length * 1 + rep.states.length * (9 * rep.states.length) := by
        rw [list_sum_map_add, list_sum_map_add, list_sum_map_const, list_sum_map_const]
    _ ≤ rep.states.length + rep.states.length * 1 +
          rep.states.length * (9 * rep.states.length) := by
        have := hstart_outer rep.states rep.states_nodup
        omega
    _ = 9 * (Fintype.card Q) ^ 2 + 2 * Fintype.card Q := by
        rw [rep.states_length]
        ring

omit [DecidableEq α] [DecidableEq Q] in
theorem uwBaseWork_le [Fintype Q] {M : PDFA α Q} (rep : M.AdjRep) (lam3 : Q → List α)
    (hlen : ∀ r, (lam3 r).length ≤ 3) :
    uwBaseWork rep lam3 ≤ 10 * (Fintype.card Q) ^ 2 := by
  unfold uwBaseWork
  calc (rep.states.map fun p =>
        (rep.states.map fun q => 1 + (lam3 p).length * (lam3 q).length).sum).sum
      ≤ (rep.states.map fun _ => (rep.states.map fun _ => 10).sum).sum := by
        refine list_sum_map_le _ _ _ fun p _ => list_sum_map_le _ _ _ fun q _ => ?_
        have hp := hlen p
        have hq := hlen q
        nlinarith
    _ = 10 * (Fintype.card Q) ^ 2 := by
        rw [list_sum_map_const, list_sum_map_const, rep.states_length]
        ring

/-- State of the Phase 3 witness-propagation worklist (lines 19–29 of Algorithm 1). -/
structure UWPropState (α : Type u) (Q : Type v) where
  /-- Current table `T[p, q]` capped at `2` distinct witness pairs. -/
  table : Q → Q → List (WitnessPair α)
  /-- Pending propagation queue `A`. -/
  queue : List (Q × Q × WitnessPair α)
  /-- Exact elementary step counter. -/
  steps : ℕ

/-- Outgoing off-diagonal transitions of `(p, q)` in `D²`, enumerated by scanning `rep.outList p`
and querying `M.step q a`. -/
def prodOffDiagOut (M : PDFA α Q) (rep : M.AdjRep) (p q : Q) (w : WitnessPair α) :
    List (Q × Q × WitnessPair α) :=
  (rep.outList p).filterMap fun ap' =>
    match M.step q ap'.1 with
    | some q' => if ap'.2 ≠ q' then some (ap'.2, q', w) else none
    | none => none

/-- One pop step of Phase 3 (lines 20–29 of Algorithm 1). -/
def uwPropStep (M : PDFA α Q) (rep : M.AdjRep) (st : UWPropState α Q) : UWPropState α Q :=
  match st.queue with
  | [] => st
  | (p, q, w) :: rest =>
    if (st.table p q).length < 2 ∧ w ∉ st.table p q then
      let pushed := prodOffDiagOut M rep p q w
      { table := fun r t => if r = p ∧ t = q then w :: st.table p q else st.table r t
        queue := pushed ++ rest
        steps := st.steps + 1 + (rep.outList p).length }
    else
      { table := st.table
        queue := rest
        steps := st.steps + 1 }

/-- Run `uwPropStep` for `fuel` iterations, halting immediately once `queue = []`. -/
def uwPropLoop (M : PDFA α Q) (rep : M.AdjRep) : ℕ → UWPropState α Q → UWPropState α Q
  | 0, st => st
  | fuel + 1, st =>
    match st.queue with
    | [] => st
    | _ :: _ => uwPropLoop M rep fuel (uwPropStep M rep st)

/-- Initial state of Phase 3. -/
def uwPropInit (M : PDFA α Q) (rep : M.AdjRep) (lam3 : Q → List α) : UWPropState α Q where
  table := fun _ _ => []
  queue := uwBaseQueue M rep lam3
  steps := 0

/-- Deterministic fuel sufficient for guaranteed termination of Phase 3 (`O(n² + nm)`). -/
def uwPropFuel (M : PDFA α Q) (rep : M.AdjRep) (lam3 : Q → List α) : ℕ :=
  (uwBaseQueue M rep lam3).length +
    4 * rep.states.length * (rep.states.map fun p => (rep.outList p).length).sum + 1

/-- Execute Phase 3 to completion. -/
def uwPropRun (M : PDFA α Q) (rep : M.AdjRep) (lam3 : Q → List α) : UWPropState α Q :=
  uwPropLoop M rep (uwPropFuel M rep lam3) (uwPropInit M rep lam3)

/-! ### Conservation potential and invariants for Phase 3 -/

private def uwPropPot {M : PDFA α Q} (rep : M.AdjRep) (st : UWPropState α Q) : ℕ :=
  st.steps + st.queue.length +
    2 * (rep.states.map fun p =>
      (rep.states.map fun q => (2 - (st.table p q).length) * (rep.outList p).length).sum).sum

private theorem uwPropStep_pot_le (M : PDFA α Q) (rep : M.AdjRep) (st : UWPropState α Q) :
    uwPropPot rep (uwPropStep M rep st) ≤ uwPropPot rep st := by
  cases hq : st.queue with
  | nil => simp [uwPropStep, hq]
  | cons item rest =>
    rcases item with ⟨p, q, w⟩
    unfold uwPropStep
    rw [hq]
    dsimp only
    split_ifs with hcond
    · have hp_mem : p ∈ rep.states := rep.mem_states p
      have hq_mem : q ∈ rep.states := rep.mem_states q
      have hpush_le : (prodOffDiagOut M rep p q w).length ≤ (rep.outList p).length :=
        List.length_filterMap_le _ _
      let f : Q → Q → ℕ := fun r t => (2 - (st.table r t).length) * (rep.outList r).length
      have hinner_eq : ∀ r : Q,
          (rep.states.map fun t =>
            (2 - (if r = p ∧ t = q then w :: st.table p q else st.table r t).length) *
              (rep.outList r).length).sum =
          if r = p then
            (rep.states.map fun t =>
              if t = q then f p q - (rep.outList p).length else f p t).sum
          else
            (rep.states.map fun t => f r t).sum := by
        intro r
        by_cases hr : r = p
        · subst hr
          rw [ite_eq_left rfl]
          congr 1
          apply List.map_congr_left
          intro t _
          by_cases ht : t = q
          · subst ht
            simp only [and_self, ↓reduceIte, List.length_cons, f]
            have hlt : (st.table r t).length < 2 := hcond.1
            have hsub : 2 - ((st.table r t).length + 1) = (2 - (st.table r t).length) - 1 := by
              omega
            rw [hsub, Nat.sub_mul, one_mul]
          · simp [ht, f]
        · rw [ite_eq_right hr]
          congr 1
          apply List.map_congr_left
          intro t _
          simp [hr, f]
      have hsub_inner :
          (rep.states.map fun t =>
            if t = q then f p q - (rep.outList p).length else f p t).sum +
            (rep.outList p).length = (rep.states.map fun t => f p t).sum := by
        refine list_sum_map_update_sub rep.states_nodup hq_mem (f p) (rep.outList p).length ?_
        have hlt : (st.table p q).length < 2 := hcond.1
        have h1 : 1 ≤ 2 - (st.table p q).length := by omega
        calc (rep.outList p).length = 1 * (rep.outList p).length := (one_mul _).symm
          _ ≤ (2 - (st.table p q).length) * (rep.outList p).length := Nat.mul_le_mul_right _ h1
      have hsub_outer :
          (rep.states.map fun r =>
            (rep.states.map fun t =>
              (2 - (if r = p ∧ t = q then w :: st.table p q else st.table r t).length) *
                (rep.outList r).length).sum).sum + (rep.outList p).length =
          (rep.states.map fun r => (rep.states.map fun t => f r t).sum).sum := by
        simp_rw [hinner_eq]
        have hfp : (rep.outList p).length ≤ (rep.states.map fun t => f p t).sum := by omega
        have heq_sub : ∀ r : Q,
            (if r = p then
              (rep.states.map fun t =>
                if t = q then f p q - (rep.outList p).length else f p t).sum
            else (rep.states.map fun t => f r t).sum) =
            if r = p then (rep.states.map fun t => f p t).sum - (rep.outList p).length
            else (rep.states.map fun t => f r t).sum := by
          intro r
          split_ifs
          · omega
          · rfl
        simp_rw [heq_sub]
        exact list_sum_map_update_sub rep.states_nodup hp_mem
          (fun r => (rep.states.map fun t => f r t).sum) (rep.outList p).length hfp
      unfold uwPropPot
      simp only [hq, List.length_append, List.length_cons]
      change (st.steps + 1 + (rep.outList p).length) +
        ((prodOffDiagOut M rep p q w).length + rest.length) +
        2 * (rep.states.map fun r =>
          (rep.states.map fun t =>
            (2 - (if r = p ∧ t = q then w :: st.table p q else st.table r t).length) *
              (rep.outList r).length).sum).sum ≤
        st.steps + (rest.length + 1) +
        2 * (rep.states.map fun r => (rep.states.map fun t => f r t).sum).sum
      omega
    · unfold uwPropPot
      simp only [hq, List.length_cons]
      omega

private theorem uwPropLoop_pot_and_term (M : PDFA α Q) (rep : M.AdjRep)
    (fuel : ℕ) (st : UWPropState α Q) :
    uwPropPot rep (uwPropLoop M rep fuel st) ≤ uwPropPot rep st ∧
    ((uwPropLoop M rep fuel st).queue = [] ∨
      st.steps + fuel ≤ (uwPropLoop M rep fuel st).steps) := by
  induction fuel generalizing st with
  | zero => exact ⟨le_rfl, Or.inr (by simp [uwPropLoop])⟩
  | succ k ih =>
    unfold uwPropLoop
    cases hq : st.queue with
    | nil =>
      exact ⟨le_rfl, Or.inl hq⟩
    | cons item rest =>
      dsimp only
      rcases item with ⟨p, q, w⟩
      have hpot1 : uwPropPot rep (uwPropStep M rep st) ≤ uwPropPot rep st :=
        uwPropStep_pot_le M rep st
      have hstep1 : st.steps + 1 ≤ (uwPropStep M rep st).steps := by
        unfold uwPropStep
        rw [hq]
        dsimp only
        split_ifs <;> simp
      rcases ih (uwPropStep M rep st) with ⟨hpot2, hterm⟩
      refine ⟨le_trans hpot2 hpot1, ?_⟩
      rcases hterm with hnil | hge
      · exact Or.inl hnil
      · exact Or.inr (by omega)

theorem uwPropRun_queue_nil (M : PDFA α Q) (rep : M.AdjRep) (lam3 : Q → List α) :
    (uwPropRun M rep lam3).queue = [] := by
  unfold uwPropRun
  rcases uwPropLoop_pot_and_term M rep (uwPropFuel M rep lam3) (uwPropInit M rep lam3) with
    ⟨hpot, hterm⟩
  rcases hterm with hnil | hge
  · exact hnil
  · exfalso
    have hinit_pot : uwPropPot rep (uwPropInit M rep lam3) =
        (uwBaseQueue M rep lam3).length +
          4 * rep.states.length * (rep.states.map fun p => (rep.outList p).length).sum := by
      unfold uwPropPot uwPropInit
      simp only [List.length_nil, Nat.sub_zero, zero_add]
      have h1 : (rep.states.map fun p =>
          (rep.states.map fun _ => 2 * (rep.outList p).length).sum).sum =
          2 * rep.states.length * (rep.states.map fun p => (rep.outList p).length).sum := by
        simp_rw [list_sum_map_const]
        have heq : (rep.states.map fun p => rep.states.length * (2 * (rep.outList p).length)) =
            (rep.states.map fun p => (2 * rep.states.length) * (rep.outList p).length) := by
          apply List.map_congr_left
          intro p _; ring
        rw [heq, list_sum_map_mul_left]
      rw [h1]
      ring
    have hsteps_le : (uwPropLoop M rep (uwPropFuel M rep lam3) (uwPropInit M rep lam3)).steps ≤
        uwPropPot rep (uwPropLoop M rep (uwPropFuel M rep lam3) (uwPropInit M rep lam3)) := by
      unfold uwPropPot; omega
    have hfuel : uwPropFuel M rep lam3 =
        (uwBaseQueue M rep lam3).length +
          4 * rep.states.length * (rep.states.map fun p => (rep.outList p).length).sum + 1 := rfl
    have h0 : (uwPropInit M rep lam3).steps = 0 := rfl
    omega

theorem uwPropRun_steps_le [Fintype α] [Fintype Q] (M : PDFA α Q) (rep : M.AdjRep)
    (lam3 : Q → List α) (hlen : ∀ r, (lam3 r).length ≤ 3) :
    (uwPropRun M rep lam3).steps ≤
      9 * (Fintype.card Q) ^ 2 + 2 * Fintype.card Q + 4 * Fintype.card Q * M.numEdges := by
  unfold uwPropRun
  rcases uwPropLoop_pot_and_term M rep (uwPropFuel M rep lam3) (uwPropInit M rep lam3) with
    ⟨hpot, _⟩
  have hsteps_le : (uwPropLoop M rep (uwPropFuel M rep lam3) (uwPropInit M rep lam3)).steps ≤
      uwPropPot rep (uwPropLoop M rep (uwPropFuel M rep lam3) (uwPropInit M rep lam3)) := by
    unfold uwPropPot; omega
  have hinit_pot : uwPropPot rep (uwPropInit M rep lam3) =
      (uwBaseQueue M rep lam3).length +
        4 * rep.states.length * (rep.states.map fun p => (rep.outList p).length).sum := by
    unfold uwPropPot uwPropInit
    simp only [List.length_nil, Nat.sub_zero, zero_add]
    have h1 : (rep.states.map fun p =>
        (rep.states.map fun _ => 2 * (rep.outList p).length).sum).sum =
        2 * rep.states.length * (rep.states.map fun p => (rep.outList p).length).sum := by
      simp_rw [list_sum_map_const]
      have heq : (rep.states.map fun p => rep.states.length * (2 * (rep.outList p).length)) =
          (rep.states.map fun p => (2 * rep.states.length) * (rep.outList p).length) := by
        apply List.map_congr_left
        intro p _; ring
      rw [heq, list_sum_map_mul_left]
    rw [h1]
    ring
  have hbase := uwBaseQueue_length_le M rep lam3 hlen
  rw [rep.states_length, rep.sum_outList_length] at hinit_pot
  omega

/-! ### Correctness invariant for Phase 3 -/

private def UWPropCovered (st : UWPropState α Q) (p q : Q) (w : WitnessPair α) : Prop :=
  (p, q, w) ∈ st.queue ∨ w ∈ st.table p q ∨ 2 ≤ (st.table p q).length

private structure UWPropInv (M : PDFA α Q) (rep : M.AdjRep) (lam3 : Q → List α)
    (st : UWPropState α Q) : Prop where
  nodup : ∀ p q, (st.table p q).Nodup
  len_le : ∀ p q, (st.table p q).length ≤ 2
  sound_table : ∀ p q w, w ∈ st.table p q →
    p ≠ q ∧ w ∈ M.pTableApprox (fun r => {a | a ∈ lam3 r}) p q
  sound_queue : ∀ p q w, (p, q, w) ∈ st.queue →
    p ≠ q ∧ w ∈ M.pTableApprox (fun r => {a | a ∈ lam3 r}) p q
  base_covered : ∀ p q w, (p, q, w) ∈ uwBaseQueue M rep lam3 → UWPropCovered st p q w
  edge_closed : ∀ p q p' q' a w, w ∈ st.table p q →
    M.step p a = some p' → M.step q a = some q' → p' ≠ q' → UWPropCovered st p' q' w

omit [DecidableEq α] [DecidableEq Q] in
private theorem mem_pTableApprox_step {M : PDFA α Q} {lam' : Q → Set α}
    {p q p' q' : Q} {a : α} {w : WitnessPair α}
    (hw : w ∈ M.pTableApprox lam' p q)
    (hp : M.step p a = some p') (hq : M.step q a = some q') :
    w ∈ M.pTableApprox lam' p' q' := by
  cases w with
  | letters c d =>
    rw [M.mem_pTableApprox_letters_iff] at hw ⊢
    rcases hw with ⟨hcd, r₁, r₂, γ, hc, hd, hr₁, hr₂⟩
    exact ⟨hcd, r₁, r₂, γ ++ [a], hc, hd,
      M.evalFrom_concat_eq_some.mpr ⟨p, hr₁, hp⟩,
      M.evalFrom_concat_eq_some.mpr ⟨q, hr₂, hq⟩⟩
  | leftSuffix =>
    rw [M.mem_pTableApprox_leftSuffix_iff, M.stateSuffix_iff] at hw ⊢
    rcases hw with ⟨x, hx, y, hy, hsuf⟩
    have hx' : x ++ [a] ∈ M.reaching p' :=
      (M.mem_reaching).mpr (M.eval_concat_eq_some.mpr ⟨p, (M.mem_reaching).mp hx, hp⟩)
    have hy' : y ++ [a] ∈ M.reaching q' :=
      (M.mem_reaching).mpr (M.eval_concat_eq_some.mpr ⟨q, (M.mem_reaching).mp hy, hq⟩)
    rcases hsuf with ⟨t, rfl⟩
    exact ⟨x ++ [a], hx', (t ++ x) ++ [a], hy', ⟨t, by simp [List.append_assoc]⟩⟩
  | rightSuffix =>
    rw [M.mem_pTableApprox_rightSuffix_iff, M.stateSuffix_iff] at hw ⊢
    rcases hw with ⟨y, hy, x, hx, hsuf⟩
    have hx' : x ++ [a] ∈ M.reaching p' :=
      (M.mem_reaching).mpr (M.eval_concat_eq_some.mpr ⟨p, (M.mem_reaching).mp hx, hp⟩)
    have hy' : y ++ [a] ∈ M.reaching q' :=
      (M.mem_reaching).mpr (M.eval_concat_eq_some.mpr ⟨q, (M.mem_reaching).mp hy, hq⟩)
    rcases hsuf with ⟨t, rfl⟩
    exact ⟨y ++ [a], hy', (t ++ y) ++ [a], hx', ⟨t, by simp [List.append_assoc]⟩⟩

private theorem uwPropInit_inv {M : PDFA α Q} (hT : M.IsTrimmed) (rep : M.AdjRep)
    (lam3 : Q → List α) : UWPropInv M rep lam3 (uwPropInit M rep lam3) := by
  refine ⟨fun _ _ => List.nodup_nil, fun _ _ => by simp [uwPropInit],
    (fun _ _ _ h => by cases h), ?_, fun p q w h => Or.inl h,
    (fun _ _ _ _ _ _ h => by cases h)⟩
  intro p q w hmem
  unfold uwPropInit uwBaseQueue at hmem
  rw [List.mem_flatMap] at hmem
  rcases hmem with ⟨p₀, _, hmem⟩
  rw [List.mem_flatMap] at hmem
  rcases hmem with ⟨q₀, _, hmem⟩
  unfold uwBaseForPair at hmem
  by_cases hpq₀ : p₀ = q₀
  · rw [ite_eq_left hpq₀] at hmem; cases hmem
  · rw [ite_eq_right hpq₀] at hmem
    dsimp only at hmem
    simp only [List.mem_append] at hmem
    rcases hmem with (hL | hR) | hlets
    · split_ifs at hL with hs
      · simp only [List.mem_singleton, Prod.mk.injEq] at hL
        rcases hL with ⟨rfl, rfl, rfl⟩
        refine ⟨hpq₀, (M.mem_pTableApprox_leftSuffix_iff _ _ _).mpr ?_⟩
        obtain ⟨y, hy⟩ := hT.reachable q
        exact (M.stateSuffix_iff p q).mpr
          ⟨[], (M.mem_reaching).mpr (by rw [M.eval_nil]; exact hs), y, hy, List.nil_suffix⟩
      · cases hL
    · split_ifs at hR with hs
      · simp only [List.mem_singleton, Prod.mk.injEq] at hR
        rcases hR with ⟨rfl, rfl, rfl⟩
        refine ⟨hpq₀, (M.mem_pTableApprox_rightSuffix_iff _ _ _).mpr ?_⟩
        obtain ⟨x, hx⟩ := hT.reachable p
        exact (M.stateSuffix_iff q p).mpr
          ⟨[], (M.mem_reaching).mpr (by rw [M.eval_nil]; exact hs), x, hx, List.nil_suffix⟩
      · cases hR
    · rw [List.mem_flatMap] at hlets
      rcases hlets with ⟨a, ha, hlets⟩
      rw [List.mem_filterMap] at hlets
      rcases hlets with ⟨b, hb, hsome⟩
      split_ifs at hsome with hab
      simp only [Option.some.injEq, Prod.mk.injEq] at hsome
      rcases hsome with ⟨rfl, rfl, rfl⟩
      exact ⟨hpq₀, (M.mem_pTableApprox_letters_iff _ _ _ _ _).mpr
        ⟨hab, p₀, q₀, [], ha, hb, rfl, rfl⟩⟩

private theorem uwPropStep_covered_mono (M : PDFA α Q) (rep : M.AdjRep) (st : UWPropState α Q)
    {p q : Q} {w : WitnessPair α} (hc : UWPropCovered st p q w) :
    UWPropCovered (uwPropStep M rep st) p q w := by
  cases hq : st.queue with
  | nil =>
    simpa [uwPropStep, hq] using hc
  | cons item rest =>
    rcases item with ⟨p₀, q₀, w₀⟩
    unfold uwPropStep
    rw [hq]
    dsimp only
    split_ifs with hcond
    · rcases hc with hmem | htab | hlen
      · rw [hq] at hmem
        rcases List.mem_cons.mp hmem with hEq | hrest
        · simp only [Prod.mk.injEq] at hEq
          rcases hEq with ⟨rfl, rfl, rfl⟩
          right; left
          simp
        · left
          exact List.mem_append_right _ hrest
      · right; left
        dsimp only
        split_ifs with hEq
        · rcases hEq with ⟨rfl, rfl⟩
          exact List.mem_cons_of_mem _ htab
        · exact htab
      · right; right
        dsimp only
        split_ifs with hEq
        · rcases hEq with ⟨rfl, rfl⟩; simp; omega
        · exact hlen
    · rcases hc with hmem | htab | hlen
      · rw [hq] at hmem
        rcases List.mem_cons.mp hmem with hEq | hrest
        · simp only [Prod.mk.injEq] at hEq
          rcases hEq with ⟨rfl, rfl, rfl⟩
          by_cases hin : w ∈ st.table p q
          · exact Or.inr (Or.inl hin)
          · right; right
            dsimp only
            by_contra hlt
            exact hcond ⟨by omega, hin⟩
        · exact Or.inl hrest
      · exact Or.inr (Or.inl htab)
      · exact Or.inr (Or.inr hlen)

private theorem uwPropStep_inv (M : PDFA α Q) (rep : M.AdjRep) (lam3 : Q → List α)
    {st : UWPropState α Q} (hinv : UWPropInv M rep lam3 st) :
    UWPropInv M rep lam3 (uwPropStep M rep st) := by
  cases hq : st.queue with
  | nil => simpa [uwPropStep, hq] using hinv
  | cons item rest =>
    rcases item with ⟨p₀, q₀, w₀⟩
    have hq₀ : p₀ ≠ q₀ ∧ w₀ ∈ M.pTableApprox (fun r => {a | a ∈ lam3 r}) p₀ q₀ :=
      hinv.sound_queue p₀ q₀ w₀ (hq ▸ List.mem_cons_self ..)
    have hcov_mono : ∀ p q w, UWPropCovered st p q w → UWPropCovered (uwPropStep M rep st) p q w :=
      fun _ _ _ h => uwPropStep_covered_mono M rep st h
    unfold uwPropStep
    rw [hq]
    dsimp only
    split_ifs with hcond
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro p q
        dsimp only
        split_ifs with hEq
        · rcases hEq with ⟨rfl, rfl⟩
          exact List.nodup_cons.mpr ⟨hcond.2, hinv.nodup p q⟩
        · exact hinv.nodup p q
      · intro p q
        dsimp only
        split_ifs with hEq
        · rcases hEq with ⟨rfl, rfl⟩
          simp only [List.length_cons]; omega
        · exact hinv.len_le p q
      · intro p q w hw
        dsimp only at hw
        split_ifs at hw with hEq
        · rcases hEq with ⟨rfl, rfl⟩
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact hq₀
          · exact hinv.sound_table p q w hw'
        · exact hinv.sound_table p q w hw
      · intro p q w hw
        dsimp only at hw
        rcases List.mem_append.mp hw with hpush | hrest
        · unfold prodOffDiagOut at hpush
          rw [List.mem_filterMap] at hpush
          rcases hpush with ⟨⟨a, p'⟩, ha, hsome⟩
          have hp_step : M.step p₀ a = some p' := (rep.mem_outList_iff p₀ a p').mp ha
          cases hq_step : M.step q₀ a with
          | none => rw [hq_step] at hsome; simp at hsome
          | some q' =>
            rw [hq_step] at hsome
            dsimp only at hsome
            split_ifs at hsome with hne
            simp only [Option.some.injEq, Prod.mk.injEq] at hsome
            rcases hsome with ⟨rfl, rfl, rfl⟩
            exact ⟨hne, mem_pTableApprox_step hq₀.2 hp_step hq_step⟩
        · exact hinv.sound_queue p q w (hq ▸ List.mem_cons_of_mem _ hrest)
      · intro p q w hb
        have hc := hcov_mono p q w (hinv.base_covered p q w hb)
        unfold uwPropStep at hc; rw [hq] at hc; dsimp only at hc
        rwa [ite_eq_left hcond] at hc
      · intro p q p' q' a w hw hp' hq' hne
        dsimp only at hw
        split_ifs at hw with hEq
        · rcases hEq with ⟨rfl, rfl⟩
          rcases List.mem_cons.mp hw with rfl | hw'
          · left
            dsimp only
            apply List.mem_append_left
            unfold prodOffDiagOut
            rw [List.mem_filterMap]
            refine ⟨(a, p'), (rep.mem_outList_iff p a p').mpr hp', ?_⟩
            simp [hq', hne]
          · have hc := hcov_mono p' q' w (hinv.edge_closed p q p' q' a w hw' hp' hq' hne)
            unfold uwPropStep at hc; rw [hq] at hc; dsimp only at hc
            rwa [ite_eq_left hcond] at hc
        · have hc := hcov_mono p' q' w (hinv.edge_closed p q p' q' a w hw hp' hq' hne)
          unfold uwPropStep at hc; rw [hq] at hc; dsimp only at hc
          rwa [ite_eq_left hcond] at hc
    · refine ⟨hinv.nodup, hinv.len_le, hinv.sound_table, ?_, ?_, ?_⟩
      · intro p q w hw
        exact hinv.sound_queue p q w (hq ▸ List.mem_cons_of_mem _ hw)
      · intro p q w hb
        have hc := hcov_mono p q w (hinv.base_covered p q w hb)
        unfold uwPropStep at hc; rw [hq] at hc; dsimp only at hc
        rwa [ite_eq_right hcond] at hc
      · intro p q p' q' a w hw hp' hq' hne
        have hc := hcov_mono p' q' w (hinv.edge_closed p q p' q' a w hw hp' hq' hne)
        unfold uwPropStep at hc; rw [hq] at hc; dsimp only at hc
        rwa [ite_eq_right hcond] at hc

private theorem uwPropLoop_inv (M : PDFA α Q) (rep : M.AdjRep) (lam3 : Q → List α)
    (fuel : ℕ) {st : UWPropState α Q} (hinv : UWPropInv M rep lam3 st) :
    UWPropInv M rep lam3 (uwPropLoop M rep fuel st) := by
  induction fuel generalizing st with
  | zero => exact hinv
  | succ k ih =>
    unfold uwPropLoop
    cases hq : st.queue with
    | nil => exact hinv
    | cons _ _ => exact ih (uwPropStep_inv M rep lam3 hinv)

private theorem uwProp_propagate_path {M : PDFA α Q} {rep : M.AdjRep} {lam3 : Q → List α}
    {st : UWPropState α Q} (hinv : UWPropInv M rep lam3 st) (hnil : st.queue = [])
    {r t p q : Q} {γ : List α} (hr : M.evalFrom r γ = some p) (ht : M.evalFrom t γ = some q)
    (hpq : p ≠ q) {w : WitnessPair α}
    (hstart : w ∈ st.table r t ∨ 2 ≤ (st.table r t).length) :
    w ∈ st.table p q ∨ 2 ≤ (st.table p q).length := by
  have hstep_two : ∀ u v u' v' a, M.step u a = some u' → M.step v a = some v' → u' ≠ v' →
      2 ≤ (st.table u v).length → 2 ≤ (st.table u' v').length := by
    intro u v u' v' a hu hv hne hlen
    cases htab : st.table u v with
    | nil => rw [htab] at hlen; simp at hlen
    | cons w₁ rest =>
      cases rest with
      | nil => rw [htab] at hlen; simp at hlen
      | cons w₂ rest' =>
        have hnd := hinv.nodup u v
        rw [htab, List.nodup_cons] at hnd
        have hwne : w₁ ≠ w₂ := fun h => hnd.1 (h ▸ List.mem_cons_self ..)
        have hc₁ := hinv.edge_closed u v u' v' a w₁ (htab ▸ List.mem_cons_self ..) hu hv hne
        have hc₂ := hinv.edge_closed u v u' v' a w₂
          (htab ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..)) hu hv hne
        unfold UWPropCovered at hc₁ hc₂
        rw [hnil] at hc₁ hc₂
        rcases hc₁ with h | hm₁ | hge
        · cases h
        · rcases hc₂ with h | hm₂ | hge
          · cases h
          · exact list_two_le_length_of_mem_ne hm₁ hm₂ hwne
          · exact hge
        · exact hge
  induction γ generalizing r t with
  | nil =>
    cases Option.some.inj hr
    cases Option.some.inj ht
    exact hstart
  | cons a γ' ih =>
    rw [M.evalFrom_cons, Option.bind_eq_some_iff] at hr ht
    rcases hr with ⟨r₁, hr₁, hr'⟩
    rcases ht with ⟨t₁, ht₁, ht'⟩
    have hne₁ : r₁ ≠ t₁ := by
      intro hEq
      rw [hEq, ht'] at hr'
      exact hpq (Option.some.inj hr'.symm)
    have hnext : w ∈ st.table r₁ t₁ ∨ 2 ≤ (st.table r₁ t₁).length := by
      rcases hstart with hmem | hge
      · have hc := hinv.edge_closed r t r₁ t₁ a w hmem hr₁ ht₁ hne₁
        unfold UWPropCovered at hc
        rw [hnil] at hc
        rcases hc with h | h1 | h2
        · cases h
        · exact Or.inl h1
        · exact Or.inr h2
      · exact Or.inr (hstep_two r t r₁ t₁ a hr₁ ht₁ hne₁ hge)
    exact ih hr' ht' hnext

/-- **Correctness of Phase 3 (`uwPropRun`)**: for any trimmed finite `PDFA` and distinct states
`p ≠ q`, the computed table entry `T[p, q]` has length `≥ 2` if and only if
`|P_{λ'}[p, q]| ≥ 2`. -/
theorem uwPropRun_two_le_iff [Finite α] {M : PDFA α Q} (hT : M.IsTrimmed) (rep : M.AdjRep)
    (lam3 : Q → List α) {p q : Q} (hpq : p ≠ q) :
    2 ≤ ((uwPropRun M rep lam3).table p q).length ↔
      2 ≤ (M.pTableApprox (fun r => {a | a ∈ lam3 r}) p q).ncard := by
  set st := uwPropRun M rep lam3
  have hinv : UWPropInv M rep lam3 st :=
    uwPropLoop_inv M rep lam3 (uwPropFuel M rep lam3) (uwPropInit_inv hT rep lam3)
  have hnil : st.queue = [] := uwPropRun_queue_nil M rep lam3
  have hfinW : Finite (WitnessPair α) := by
    let f : WitnessPair α → Option (Option (α × α)) := fun
      | .letters x y => some (some (x, y))
      | .leftSuffix => some none
      | .rightSuffix => none
    refine Finite.of_injective f ?_
    intro w₁ w₂ h
    cases w₁ with
    | letters x₁ y₁ =>
      cases w₂ with
      | letters x₂ y₂ =>
        simp only [f, Option.some.injEq, Prod.mk.injEq] at h
        rw [h.1, h.2]
      | leftSuffix => cases h
      | rightSuffix => cases h
    | leftSuffix =>
      cases w₂ with
      | letters _ _ => cases h
      | leftSuffix => rfl
      | rightSuffix => cases h
    | rightSuffix =>
      cases w₂ with
      | letters _ _ => cases h
      | leftSuffix => cases h
      | rightSuffix => rfl
  have hfinA : (M.pTableApprox (fun r => {a | a ∈ lam3 r}) p q).Finite := Set.toFinite _
  have htwo_set : 2 ≤ (M.pTableApprox (fun r => {a | a ∈ lam3 r}) p q).ncard ↔
      ∃ w₁ ∈ M.pTableApprox (fun r => {a | a ∈ lam3 r}) p q,
      ∃ w₂ ∈ M.pTableApprox (fun r => {a | a ∈ lam3 r}) p q, w₁ ≠ w₂ := by
    classical
    rw [Set.ncard_eq_toFinset_card _ hfinA]
    have hiff : 2 ≤ hfinA.toFinset.card ↔ 1 < hfinA.toFinset.card := by omega
    rw [hiff, Finset.one_lt_card_iff]
    constructor
    · rintro ⟨x, y, hx, hy, hne⟩
      exact ⟨x, hfinA.mem_toFinset.mp hx, y, hfinA.mem_toFinset.mp hy, hne⟩
    · rintro ⟨x, hx, y, hy, hne⟩
      exact ⟨x, y, hfinA.mem_toFinset.mpr hx, hfinA.mem_toFinset.mpr hy, hne⟩
  rw [htwo_set]
  constructor
  · intro hlen
    cases htab : st.table p q with
    | nil => rw [htab] at hlen; simp at hlen
    | cons w₁ rest =>
      cases rest with
      | nil => rw [htab] at hlen; simp at hlen
      | cons w₂ rest' =>
        have hnd := hinv.nodup p q
        rw [htab, List.nodup_cons] at hnd
        have hwne : w₁ ≠ w₂ := fun h => hnd.1 (h ▸ List.mem_cons_self ..)
        exact ⟨w₁, (hinv.sound_table p q w₁ (htab ▸ List.mem_cons_self ..)).2,
          w₂, (hinv.sound_table p q w₂
            (htab ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))).2, hwne⟩
  · rintro ⟨w₁, hw₁, w₂, hw₂, hne⟩
    have hmem_cov : ∀ w ∈ M.pTableApprox (fun r => {a | a ∈ lam3 r}) p q,
        w ∈ st.table p q ∨ 2 ≤ (st.table p q).length := by
      intro w hw
      have hbase_to : ∀ r t, (r, t, w) ∈ uwBaseQueue M rep lam3 →
          w ∈ st.table r t ∨ 2 ≤ (st.table r t).length := by
        intro r t hb
        have hc := hinv.base_covered r t w hb
        unfold UWPropCovered at hc
        rw [hnil] at hc
        rcases hc with h | h1 | h2
        · cases h
        · exact Or.inl h1
        · exact Or.inr h2
      cases w with
      | letters a b =>
        rcases (M.mem_pTableApprox_letters_iff _ p q a b).mp hw with
          ⟨hab, p', q', γ, ha, hb, hp', hq'⟩
        have hp'q' : p' ≠ q' := by
          intro hEq
          rw [hEq, hq'] at hp'
          exact hpq (Option.some.inj hp'.symm)
        have hin_base : (p', q', WitnessPair.letters a b) ∈ uwBaseQueue M rep lam3 := by
          unfold uwBaseQueue
          rw [List.mem_flatMap]
          refine ⟨p', rep.mem_states p', List.mem_flatMap.mpr ⟨q', rep.mem_states q', ?_⟩⟩
          unfold uwBaseForPair
          rw [ite_eq_right hp'q']
          apply List.mem_append_right
          rw [List.mem_flatMap]
          refine ⟨a, ha, List.mem_filterMap.mpr ⟨b, hb, ?_⟩⟩
          simp [hab]
        exact uwProp_propagate_path hinv hnil hp' hq' hpq (hbase_to p' q' hin_base)
      | leftSuffix =>
        have hsuf : M.StateSuffix p q := (M.mem_pTableApprox_leftSuffix_iff _ p q).mp hw
        rcases (M.stateSuffix_iff_start_evalFrom hT hpq).mp hsuf with ⟨s, q', hs, hsq', γ, hp', hq'⟩
        have hin_base : (s, q', WitnessPair.leftSuffix) ∈ uwBaseQueue M rep lam3 := by
          unfold uwBaseQueue
          rw [List.mem_flatMap]
          refine ⟨s, rep.mem_states s, List.mem_flatMap.mpr ⟨q', rep.mem_states q', ?_⟩⟩
          unfold uwBaseForPair
          rw [ite_eq_right hsq']
          apply List.mem_append_left
          apply List.mem_append_left
          simp [hs]
        exact uwProp_propagate_path hinv hnil hp' hq' hpq (hbase_to s q' hin_base)
      | rightSuffix =>
        have hsuf : M.StateSuffix q p := (M.mem_pTableApprox_rightSuffix_iff _ p q).mp hw
        rcases (M.stateSuffix_iff_start_evalFrom hT hpq.symm).mp hsuf with
          ⟨s, p', hs, hsp', γ, hq', hp'⟩
        have hp's : p' ≠ s := hsp'.symm
        have hin_base : (p', s, WitnessPair.rightSuffix) ∈ uwBaseQueue M rep lam3 := by
          unfold uwBaseQueue
          rw [List.mem_flatMap]
          refine ⟨p', rep.mem_states p', List.mem_flatMap.mpr ⟨s, rep.mem_states s, ?_⟩⟩
          unfold uwBaseForPair
          rw [ite_eq_right hp's]
          apply List.mem_append_left
          apply List.mem_append_right
          simp [hs]
        exact uwProp_propagate_path hinv hnil hp' hq' hpq (hbase_to p' s hin_base)
    rcases hmem_cov w₁ hw₁ with hm₁ | hge
    · rcases hmem_cov w₂ hw₂ with hm₂ | hge
      · exact list_two_le_length_of_mem_ne hm₁ hm₂ hne
      · exact hge
    · exact hge


end AlgorithmDefs

end Papers.arxiv_2504_19537

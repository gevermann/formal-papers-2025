module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dildar Ali, Suman Banerjee, Yamuna Prasad,
   "Approximately Bisubmodular Regret Minimization in Billboard and Social Media Advertising",
   arXiv:2510.09084v1, https://arxiv.org/abs/2510.09084v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_09084.Defs

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximate Bisubmodular Local Search (ABLS) (`arXiv:2510.09084`, Section 3.2)

This module formalizes Algorithm `Algo:ABLS` (`main.tex:543-585`), its complexity analysis
(Theorem `Th:TC2`, `main.tex:589-593`), and the refutation of the Section 3.2 approximation
guarantee theorem (`main.tex:595-615`).

## Main definitions

* `argMaxFinset`: deterministic `argmax` on a finite linearly ordered set.
* `advOrder`: descending sort permutation of advertisers by budget-to-demand ratio `K_i / σ_i`
  (`main.tex:550`).
* `abls`, `ablsInfluence`, `ablsCost`: terminating executable formalizations of Algorithm
  `Algo:ABLS` (`main.tex:543-585`) under arbitrary scoring, under per-influence scoring
  (`main.tex:555-562`), and under per-cost scoring (`main.tex:604`).
* `ablsIterOps`, `ablsTimeOps`, `ablsAuxSpace`, `ablsTotalSpace`: operation-count and space-cell
  models for Theorem `Th:TC2` (`main.tex:589-593`).

## Main results

* `abls_feasible`, `abls_budget_respecting`: Algorithm `Algo:ABLS` always produces a feasible
  (`Allocation.IsFeasible`) and budget-respecting allocation.
* `theorem_abls_single_iter_time_bound`, `theorem_abls_claimed_time_fails_in_n`,
  `theorem_abls_claimed_time_fails_in_m`, `theorem_abls_repaired_time_bound`,
  `theorem_abls_aux_space_bound`, `theorem_abls_total_space_bound`: refutation of the literal
  total-time claim in Theorem `Th:TC2` (`main.tex:591-593`) and sharp repaired bounds.
* `abls_standing_hypotheses_nonvacuous`: unconditional non-degenerate witness inhabiting all
  standing and local hypotheses of the Section 3.2 theorem (`main.tex:595-599`).
* `theorem_abls_guarantee_refuted_budget`: public disproof of the Section 3.2 theorem
  (`main.tex:595-599`) for `n = 1, ε = 0` (exact modular `R`, budget knapsack obstruction),
  refuting both per-influence (`main.tex:555-562`) and per-cost (`main.tex:604`) variants.
* `theorem_abls_guarantee_refuted_multi_advertiser`: public disproof of the Section 3.2 theorem
  (`main.tex:595-599`) for `n = 2, ε = 0` (exact submodular `R`, non-binding unit costs),
  showing the failure persists even when budgets never bind.
-/

public section

namespace Papers.arxiv_2510_09084

/-! ## Deterministic `argmax` and Advertiser Ordering -/

section Helpers

/-- Fold-based deterministic `argmax` over a nonempty list: keeps the first element attaining
the maximum of `score`. -/
noncomputable def argMaxList {α : Type*} (score : α → ℝ) : List α → Option α
  | [] => none
  | a :: l =>
    some <| l.foldl (fun best x ↦ if score best < score x then x else best) a

private theorem argMaxList_foldl_mem {α : Type*} (score : α → ℝ) (a : α) (l : List α) :
    l.foldl (fun best x ↦ if score best < score x then x else best) a ∈ a :: l := by
  induction l generalizing a with
  | nil => simp
  | cons b t ih =>
    simp only [List.foldl_cons]
    split_ifs
    · exact List.mem_cons_of_mem a (ih b)
    · have h := ih a
      rcases List.mem_cons.mp h with heq | ht
      · rw [heq]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (List.mem_cons_of_mem b ht)

private theorem argMaxList_foldl_ge_init {α : Type*} (score : α → ℝ) (a : α) (l : List α) :
    score a ≤ score (l.foldl (fun best x ↦ if score best < score x then x else best) a) := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons b t ih =>
    simp only [List.foldl_cons]
    split_ifs with h
    · exact le_trans h.le (ih b)
    · exact ih a

private theorem argMaxList_foldl_ge_mem {α : Type*} (score : α → ℝ) (a : α) (l : List α)
    {x : α} (hx : x ∈ a :: l) :
    score x ≤ score (l.foldl (fun best y ↦ if score best < score y then y else best) a) := by
  induction l generalizing a with
  | nil =>
    have hEq : x = a := by simpa using hx
    subst hEq; exact le_rfl
  | cons b t ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hbt
    · split_ifs with h
      · exact le_trans h.le (argMaxList_foldl_ge_init score b t)
      · exact argMaxList_foldl_ge_init score x t
    · rcases List.mem_cons.mp hbt with rfl | ht
      · split_ifs with h
        · exact argMaxList_foldl_ge_init score x t
        · exact le_trans (not_lt.mp h) (argMaxList_foldl_ge_init score a t)
      · split_ifs with h
        · exact ih b (List.mem_cons_of_mem b ht)
        · exact ih a (List.mem_cons_of_mem a ht)

private theorem argMaxList_foldl_eq_of_strict {α : Type*} (score : α → ℝ) {a best : α}
    {l : List α} (hbest : best ∈ a :: l)
    (hstrict : ∀ x ∈ a :: l, x ≠ best → score x < score best) :
    l.foldl (fun cur y ↦ if score cur < score y then y else cur) a = best := by
  have hmem := argMaxList_foldl_mem score a l
  have hge := argMaxList_foldl_ge_mem score a l hbest
  by_contra hne
  have hlt := hstrict _ hmem hne
  linarith

/-- Deterministic `argmax` on a finite linearly ordered set `s : Finset α`, returning the
smallest element of `s` attaining the maximum of `score` (or `none` if `s = ∅`). -/
noncomputable def argMaxFinset {α : Type*} [LinearOrder α] (s : Finset α) (score : α → ℝ) :
    Option α :=
  argMaxList score (s.sort (· ≤ ·))

/-- `argMaxFinset s score` is `none` if and only if `s = ∅`. -/
theorem argMaxFinset_eq_none_iff {α : Type*} [LinearOrder α] (s : Finset α) (score : α → ℝ) :
    argMaxFinset s score = none ↔ s = ∅ := by
  unfold argMaxFinset
  cases h : s.sort (· ≤ ·) with
  | nil =>
    have hs : s = ∅ := by
      ext x
      have hx : x ∉ s.sort (· ≤ ·) := by simp [h]
      simpa using hx
    simp [argMaxList, hs]
  | cons a t =>
    have hne : s ≠ ∅ := by
      intro hs
      subst hs
      simp at h
    simp [argMaxList, hne]

/-- If `s.Nonempty`, then `argMaxFinset s score` returns `some a` for some `a ∈ s`. -/
theorem argMaxFinset_isSome {α : Type*} [LinearOrder α] {s : Finset α} (hs : s.Nonempty)
    (score : α → ℝ) :
    ∃ a ∈ s, argMaxFinset s score = some a := by
  unfold argMaxFinset
  cases h : s.sort (· ≤ ·) with
  | nil =>
    obtain ⟨x, hx⟩ := hs
    have hx' : x ∈ s.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hx
    simp [h] at hx'
  | cons a t =>
    refine ⟨t.foldl (fun best y ↦ if score best < score y then y else best) a, ?_, rfl⟩
    have hmem : t.foldl (fun best y ↦ if score best < score y then y else best) a ∈ a :: t :=
      argMaxList_foldl_mem score a t
    exact (Finset.mem_sort (· ≤ ·)).mp (h ▸ hmem)

/-- Any element returned by `argMaxFinset s score` belongs to `s`. -/
theorem argMaxFinset_mem {α : Type*} [LinearOrder α] {s : Finset α} {score : α → ℝ} {a : α}
    (h : argMaxFinset s score = some a) : a ∈ s := by
  unfold argMaxFinset at h
  cases hl : s.sort (· ≤ ·) with
  | nil => simp [hl, argMaxList] at h
  | cons b t =>
    rw [hl, argMaxList] at h
    have hEq := Option.some.inj h
    subst hEq
    exact (Finset.mem_sort (· ≤ ·)).mp (hl ▸ argMaxList_foldl_mem score b t)

/-- Any element returned by `argMaxFinset s score` maximizes `score` over `s`. -/
theorem argMaxFinset_ge {α : Type*} [LinearOrder α] {s : Finset α} {score : α → ℝ} {a : α}
    (h : argMaxFinset s score = some a) {x : α} (hx : x ∈ s) :
    score x ≤ score a := by
  unfold argMaxFinset at h
  cases hl : s.sort (· ≤ ·) with
  | nil => simp [hl, argMaxList] at h
  | cons b t =>
    rw [hl, argMaxList] at h
    have hEq := Option.some.inj h
    subst hEq
    have hx' : x ∈ b :: t := hl ▸ (Finset.mem_sort (· ≤ ·)).mpr hx
    exact argMaxList_foldl_ge_mem score b t hx'

/-- If `a ∈ s` is the unique strict maximizer of `score` on `s`, then
`argMaxFinset s score = some a`. -/
theorem argMaxFinset_eq_of_strict {α : Type*} [LinearOrder α] {s : Finset α} {score : α → ℝ}
    {a : α} (ha : a ∈ s) (hstrict : ∀ x ∈ s, x ≠ a → score x < score a) :
    argMaxFinset s score = some a := by
  unfold argMaxFinset
  cases hl : s.sort (· ≤ ·) with
  | nil =>
    have ha' : a ∈ s.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr ha
    simp [hl] at ha'
  | cons b t =>
    simp only [argMaxList, Option.some.injEq]
    have ha' : a ∈ b :: t := hl ▸ (Finset.mem_sort (· ≤ ·)).mpr ha
    refine argMaxList_foldl_eq_of_strict score ha' fun x hx hne ↦ ?_
    exact hstrict x ((Finset.mem_sort (· ≤ ·)).mp (hl ▸ hx)) hne

/-- On a singleton `{a}`, `argMaxFinset {a} score = some a`. -/
@[simp]
theorem argMaxFinset_singleton {α : Type*} [LinearOrder α] (a : α) (score : α → ℝ) :
    argMaxFinset {a} score = some a :=
  argMaxFinset_eq_of_strict (Finset.mem_singleton_self a) fun _ hx hne ↦
    absurd (Finset.mem_singleton.mp hx) hne

/-- Descending advertiser order by budget-to-demand ratio `K_i / σ_i` (Algorithm `Algo:ABLS`,
`main.tex:550`). -/
noncomputable def advOrder {n : ℕ} (adv : Fin n → Advertiser) : Equiv.Perm (Fin n) :=
  Tuple.sort (fun i : Fin n ↦ OrderDual.toDual ((adv i).payment / (adv i).demand))

/-- Advertisers ordered by `advOrder` have non-increasing budget-to-demand ratios `K_i / σ_i`. -/
theorem advOrder_antitone {n : ℕ} (adv : Fin n → Advertiser) :
    Antitone (fun k : Fin n ↦ (adv (advOrder adv k)).payment / (adv (advOrder adv k)).demand) := by
  intro i j hij
  exact Tuple.monotone_sort
    (fun idx : Fin n ↦ OrderDual.toDual ((adv idx).payment / (adv idx).demand)) hij

end Helpers

/-! ## Algorithm `Algo:ABLS`: Terminating Executable Formalization -/

section ABLSAlgorithm

variable {BS V : Type*} [LinearOrder BS] [LinearOrder V]

/-- Single-advertiser inner greedy loop of Algorithm `Algo:ABLS` (`main.tex:553-580`),
parameterized by slot/seed score functions and terminating cleanly when the best candidate fails
the threshold or budget test (fixing the missing `else break` in lines 565–568 of the pseudocode).
Returns `(S_i, P_i, remBS', remH', remBudget')`. -/
noncomputable def ablsSingleAdv
    (Φ : Finset BS → Finset V → ℝ)
    (slotScore : Finset BS → Finset V → BS → ℝ)
    (seedScore : Finset BS → Finset V → V → ℝ)
    (slotCost : BS → ℝ) (seedCost : V → ℝ)
    (ε demand : ℝ) :
    Finset BS → Finset V → Finset BS → Finset V → ℝ →
      Finset BS × Finset V × Finset BS × Finset V × ℝ :=
  fun S P remBS remH remBudget ↦
    if Φ S P < demand ∧ remBS.Nonempty ∧ remH.Nonempty ∧ 0 < remBudget then
      match hB : argMaxFinset remBS (slotScore S P),
          hH : argMaxFinset remH (seedScore S P) with
      | some bStar, some sStar =>
        if seedScore S P sStar ≤ slotScore S P bStar then
          if ε < slotScore S P bStar ∧ slotCost bStar < remBudget then
            have _hdec : (remBS.erase bStar).card + remH.card < remBS.card + remH.card := by
              have hb : bStar ∈ remBS := argMaxFinset_mem hB
              have hlt : (remBS.erase bStar).card < remBS.card := Finset.card_erase_lt_of_mem hb
              omega
            ablsSingleAdv Φ slotScore seedScore slotCost seedCost ε demand
              (insert bStar S) P (remBS.erase bStar) remH (remBudget - slotCost bStar)
          else
            (S, P, remBS, remH, remBudget)
        else
          if ε < seedScore S P sStar ∧ seedCost sStar < remBudget then
            have _hdec : remBS.card + (remH.erase sStar).card < remBS.card + remH.card := by
              have hs : sStar ∈ remH := argMaxFinset_mem hH
              have hlt : (remH.erase sStar).card < remH.card := Finset.card_erase_lt_of_mem hs
              omega
            ablsSingleAdv Φ slotScore seedScore slotCost seedCost ε demand
              S (insert sStar P) remBS (remH.erase sStar) (remBudget - seedCost sStar)
          else
            (S, P, remBS, remH, remBudget)
      | _, _ => (S, P, remBS, remH, remBudget)
    else
      (S, P, remBS, remH, remBudget)
termination_by _ _ remBS remH _ => remBS.card + remH.card

private theorem ablsSingleAdv_stop_cond
    {Φ : Finset BS → Finset V → ℝ}
    {slotScore : Finset BS → Finset V → BS → ℝ}
    {seedScore : Finset BS → Finset V → V → ℝ}
    {slotCost : BS → ℝ} {seedCost : V → ℝ} {ε demand : ℝ}
    {S : Finset BS} {P : Finset V} {remBS : Finset BS} {remH : Finset V} {remBudget : ℝ}
    (hcond : ¬ (Φ S P < demand ∧ remBS.Nonempty ∧ remH.Nonempty ∧ 0 < remBudget)) :
    ablsSingleAdv Φ slotScore seedScore slotCost seedCost ε demand S P remBS remH remBudget =
      (S, P, remBS, remH, remBudget) := by
  rw [ablsSingleAdv]
  dsimp only
  simp only [hcond, ↓reduceIte]

private theorem ablsSingleAdv_step_slot
    {Φ : Finset BS → Finset V → ℝ}
    {slotScore : Finset BS → Finset V → BS → ℝ}
    {seedScore : Finset BS → Finset V → V → ℝ}
    {slotCost : BS → ℝ} {seedCost : V → ℝ} {ε demand : ℝ}
    {S : Finset BS} {P : Finset V} {remBS : Finset BS} {remH : Finset V} {remBudget : ℝ}
    {bStar : BS} {sStar : V}
    (hcond : Φ S P < demand ∧ remBS.Nonempty ∧ remH.Nonempty ∧ 0 < remBudget)
    (hB : argMaxFinset remBS (slotScore S P) = some bStar)
    (hH : argMaxFinset remH (seedScore S P) = some sStar)
    (hcmp : seedScore S P sStar ≤ slotScore S P bStar)
    (hacc : ε < slotScore S P bStar ∧ slotCost bStar < remBudget) :
    ablsSingleAdv Φ slotScore seedScore slotCost seedCost ε demand S P remBS remH remBudget =
      ablsSingleAdv Φ slotScore seedScore slotCost seedCost ε demand
        (insert bStar S) P (remBS.erase bStar) remH (remBudget - slotCost bStar) := by
  rw [ablsSingleAdv]
  dsimp only
  simp only [hcond, and_self, ↓reduceIte]
  cases hB' : argMaxFinset remBS (slotScore S P) with
  | none => simp [hB] at hB'
  | some b =>
    cases hH' : argMaxFinset remH (seedScore S P) with
    | none => simp [hH] at hH'
    | some s =>
      have hb : b = bStar := Option.some.inj (hB'.symm.trans hB)
      have hs : s = sStar := Option.some.inj (hH'.symm.trans hH)
      subst hb; subst hs
      dsimp only
      simp only [hcmp, hacc, and_self, ↓reduceIte]

private theorem ablsSingleAdv_stop_slot
    {Φ : Finset BS → Finset V → ℝ}
    {slotScore : Finset BS → Finset V → BS → ℝ}
    {seedScore : Finset BS → Finset V → V → ℝ}
    {slotCost : BS → ℝ} {seedCost : V → ℝ} {ε demand : ℝ}
    {S : Finset BS} {P : Finset V} {remBS : Finset BS} {remH : Finset V} {remBudget : ℝ}
    {bStar : BS} {sStar : V}
    (hcond : Φ S P < demand ∧ remBS.Nonempty ∧ remH.Nonempty ∧ 0 < remBudget)
    (hB : argMaxFinset remBS (slotScore S P) = some bStar)
    (hH : argMaxFinset remH (seedScore S P) = some sStar)
    (hcmp : seedScore S P sStar ≤ slotScore S P bStar)
    (hfail : ¬ (ε < slotScore S P bStar ∧ slotCost bStar < remBudget)) :
    ablsSingleAdv Φ slotScore seedScore slotCost seedCost ε demand S P remBS remH remBudget =
      (S, P, remBS, remH, remBudget) := by
  rw [ablsSingleAdv]
  dsimp only
  simp only [hcond, and_self, ↓reduceIte]
  cases hB' : argMaxFinset remBS (slotScore S P) with
  | none => simp [hB] at hB'
  | some b =>
    cases hH' : argMaxFinset remH (seedScore S P) with
    | none => simp [hH] at hH'
    | some s =>
      have hb : b = bStar := Option.some.inj (hB'.symm.trans hB)
      have hs : s = sStar := Option.some.inj (hH'.symm.trans hH)
      subst hb; subst hs
      dsimp only
      simp only [hcmp, hfail, ↓reduceIte]

private theorem ablsSingleAdv_invariants
    (Φ : Finset BS → Finset V → ℝ)
    (slotScore : Finset BS → Finset V → BS → ℝ)
    (seedScore : Finset BS → Finset V → V → ℝ)
    (slotCost : BS → ℝ) (seedCost : V → ℝ)
    (ε demand : ℝ)
    (S : Finset BS) (P : Finset V) (remBS : Finset BS) (remH : Finset V) (remBudget : ℝ)
    (hDisjS : Disjoint S remBS) (hDisjP : Disjoint P remH) (hB0 : 0 ≤ remBudget) :
    let res := ablsSingleAdv Φ slotScore seedScore slotCost seedCost ε demand
      S P remBS remH remBudget
    let S' := res.1
    let P' := res.2.1
    let remBS' := res.2.2.1
    let remH' := res.2.2.2.1
    let remBudget' := res.2.2.2.2
    S ⊆ S' ∧ P ⊆ P' ∧ remBS' ⊆ remBS ∧ remH' ⊆ remH ∧
      S' ⊆ S ∪ remBS ∧ P' ⊆ P ∪ remH ∧
      Disjoint S' remBS' ∧ Disjoint P' remH' ∧
      0 ≤ remBudget' ∧
      (∑ b ∈ S', slotCost b) + (∑ s ∈ P', seedCost s) + remBudget' =
        (∑ b ∈ S, slotCost b) + (∑ s ∈ P, seedCost s) + remBudget := by
  induction hn : remBS.card + remH.card using Nat.strong_induction_on
    generalizing S P remBS remH remBudget with
  | _ k ih =>
    rw [ablsSingleAdv]
    dsimp only
    split_ifs with hcond
    · cases hB : argMaxFinset remBS (slotScore S P) with
      | none =>
        refine ⟨le_rfl, le_rfl, le_rfl, le_rfl, Finset.subset_union_left,
          Finset.subset_union_left, hDisjS, hDisjP, hB0, rfl⟩
      | some bStar =>
        cases hH : argMaxFinset remH (seedScore S P) with
        | none =>
          refine ⟨le_rfl, le_rfl, le_rfl, le_rfl, Finset.subset_union_left,
            Finset.subset_union_left, hDisjS, hDisjP, hB0, rfl⟩
        | some sStar =>
          dsimp only
          split_ifs with hcmp haccB haccS
          · have hb_mem : bStar ∈ remBS := argMaxFinset_mem hB
            have hb_notS : bStar ∉ S := Finset.disjoint_right.mp hDisjS hb_mem
            have hlt : (remBS.erase bStar).card + remH.card < k := by
              have := Finset.card_erase_lt_of_mem hb_mem; omega
            have hDisjS' : Disjoint (insert bStar S) (remBS.erase bStar) := by
              rw [Finset.disjoint_insert_left]
              exact ⟨Finset.notMem_erase _ _,
                Disjoint.mono_right (Finset.erase_subset _ _) hDisjS⟩
            have hrec := ih _ hlt (insert bStar S) P (remBS.erase bStar) remH
              (remBudget - slotCost bStar) hDisjS' hDisjP (by linarith [haccB.2]) rfl
            rcases hrec with ⟨hS1, hP1, hR1, hH1, hSu, hPu, hDS, hDP, hB', hSum⟩
            have hSubU : insert bStar S ∪ remBS.erase bStar ⊆ S ∪ remBS := by
              intro x hx
              rcases Finset.mem_union.mp hx with hx' | hx'
              · rcases Finset.mem_insert.mp hx' with rfl | hxS
                · exact Finset.mem_union_right _ hb_mem
                · exact Finset.mem_union_left _ hxS
              · exact Finset.mem_union_right _ (Finset.erase_subset _ _ hx')
            refine ⟨(Finset.subset_insert _ _).trans hS1, hP1,
              hR1.trans (Finset.erase_subset _ _), hH1,
              hSu.trans hSubU, hPu, hDS, hDP, hB', ?_⟩
            rw [Finset.sum_insert hb_notS] at hSum
            linarith
          · refine ⟨le_rfl, le_rfl, le_rfl, le_rfl, Finset.subset_union_left,
              Finset.subset_union_left, hDisjS, hDisjP, hB0, rfl⟩
          · have hs_mem : sStar ∈ remH := argMaxFinset_mem hH
            have hs_notP : sStar ∉ P := Finset.disjoint_right.mp hDisjP hs_mem
            have hlt : remBS.card + (remH.erase sStar).card < k := by
              have := Finset.card_erase_lt_of_mem hs_mem; omega
            have hDisjP' : Disjoint (insert sStar P) (remH.erase sStar) := by
              rw [Finset.disjoint_insert_left]
              exact ⟨Finset.notMem_erase _ _,
                Disjoint.mono_right (Finset.erase_subset _ _) hDisjP⟩
            have hrec := ih _ hlt S (insert sStar P) remBS (remH.erase sStar)
              (remBudget - seedCost sStar) hDisjS hDisjP' (by linarith [haccS.2]) rfl
            rcases hrec with ⟨hS1, hP1, hR1, hH1, hSu, hPu, hDS, hDP, hB', hSum⟩
            have hSubU : insert sStar P ∪ remH.erase sStar ⊆ P ∪ remH := by
              intro x hx
              rcases Finset.mem_union.mp hx with hx' | hx'
              · rcases Finset.mem_insert.mp hx' with rfl | hxP
                · exact Finset.mem_union_right _ hs_mem
                · exact Finset.mem_union_left _ hxP
              · exact Finset.mem_union_right _ (Finset.erase_subset _ _ hx')
            refine ⟨hS1, (Finset.subset_insert _ _).trans hP1,
              hR1, hH1.trans (Finset.erase_subset _ _),
              hSu, hPu.trans hSubU, hDS, hDP, hB', ?_⟩
            rw [Finset.sum_insert hs_notP] at hSum
            linarith
          · refine ⟨le_rfl, le_rfl, le_rfl, le_rfl, Finset.subset_union_left,
              Finset.subset_union_left, hDisjS, hDisjP, hB0, rfl⟩
    · refine ⟨le_rfl, le_rfl, le_rfl, le_rfl, Finset.subset_union_left,
        Finset.subset_union_left, hDisjS, hDisjP, hB0, rfl⟩

/-- Outer advertiser loop of Algorithm `Algo:ABLS` (`main.tex:552-581`) processing the first `k`
advertisers in `advOrder adv` order. -/
noncomputable def ablsOuter {n : ℕ}
    (Φ : Finset BS → Finset V → ℝ)
    (slotScore : Finset BS → Finset V → BS → ℝ)
    (seedScore : Finset BS → Finset V → V → ℝ)
    (slotCost : BS → ℝ) (seedCost : V → ℝ)
    (adv : Fin n → Advertiser) (ε : ℝ)
    (initBS : Finset BS) (initH : Finset V) :
    (k : ℕ) → k ≤ n → Allocation (Fin n) BS V × Finset BS × Finset V
  | 0, _ => ({ slots := fun _ ↦ ∅, seeds := fun _ ↦ ∅ }, initBS, initH)
  | k + 1, hk =>
    let prev := ablsOuter Φ slotScore seedScore slotCost seedCost adv ε initBS initH k
      (Nat.le_of_succ_le hk)
    let L := prev.1
    let remBS := prev.2.1
    let remH := prev.2.2
    let idx : Fin n := advOrder adv ⟨k, hk⟩
    let res := ablsSingleAdv Φ slotScore seedScore slotCost seedCost ε (adv idx).demand
      ∅ ∅ remBS remH (adv idx).payment
    let L' : Allocation (Fin n) BS V :=
      { slots := fun j ↦ if j = idx then res.1 else L.slots j
        seeds := fun j ↦ if j = idx then res.2.1 else L.seeds j }
    (L', res.2.2.1, res.2.2.2.1)

/-- General terminating Algorithm `Algo:ABLS` (`main.tex:543-585`) parameterized by slot and seed
scoring functions. -/
noncomputable def abls {n : ℕ} [Fintype BS] [Fintype V]
    (Φ : Finset BS → Finset V → ℝ)
    (slotScore : Finset BS → Finset V → BS → ℝ)
    (seedScore : Finset BS → Finset V → V → ℝ)
    (slotCost : BS → ℝ) (seedCost : V → ℝ)
    (adv : Fin n → Advertiser) (ε : ℝ) : Allocation (Fin n) BS V :=
  (ablsOuter Φ slotScore seedScore slotCost seedCost adv ε Finset.univ Finset.univ n le_rfl).1

private theorem ablsOuter_invariants {n : ℕ}
    (Φ : Finset BS → Finset V → ℝ)
    (slotScore : Finset BS → Finset V → BS → ℝ)
    (seedScore : Finset BS → Finset V → V → ℝ)
    (slotCost : BS → ℝ) (seedCost : V → ℝ)
    (adv : Fin n → Advertiser) (ε : ℝ)
    (initBS : Finset BS) (initH : Finset V) (k : ℕ) (hk : k ≤ n) :
    let st := ablsOuter Φ slotScore seedScore slotCost seedCost adv ε initBS initH k hk
    let L := st.1
    let remBS := st.2.1
    let remH := st.2.2
    L.IsFeasible ∧
      (∀ i : Fin n, Disjoint (L.slots i) remBS ∧ Disjoint (L.seeds i) remH) ∧
      (∀ j : Fin n, k ≤ j.val → L.slots (advOrder adv j) = ∅ ∧ L.seeds (advOrder adv j) = ∅) ∧
      (∀ i : Fin n,
        (∑ b ∈ L.slots i, slotCost b) + (∑ s ∈ L.seeds i, seedCost s) ≤ (adv i).payment) := by
  induction k with
  | zero =>
    simp only [ablsOuter]
    refine ⟨⟨fun _ _ _ ↦ Finset.disjoint_empty_left _, fun _ _ _ ↦ Finset.disjoint_empty_left _⟩,
      fun _ ↦ ⟨Finset.disjoint_empty_left _, Finset.disjoint_empty_left _⟩,
      fun _ _ ↦ by simp,
      fun i ↦ ?_⟩
    simpa using (adv i).payment_nonneg
  | succ m ih =>
    have hm : m ≤ n := Nat.le_of_succ_le hk
    obtain ⟨hFeas, hDisj, hEmpty, hBud⟩ := ih hm
    simp only [ablsOuter]
    set prev := ablsOuter Φ slotScore seedScore slotCost seedCost adv ε initBS initH m hm
    set idx : Fin n := advOrder adv ⟨m, hk⟩
    have hinv := ablsSingleAdv_invariants Φ slotScore seedScore slotCost seedCost ε
      (adv idx).demand ∅ ∅ prev.2.1 prev.2.2 (adv idx).payment
      (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) (adv idx).payment_nonneg
    rcases hinv with ⟨_, _, hRsub, hHsub, hSu, hPu, hDS, hDP, hB', hSum⟩
    rw [Finset.empty_union] at hSu hPu
    simp only [Finset.sum_empty, add_zero] at hSum
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · intro i j hij
      by_cases hi : i = idx
      · subst hi
        have hj : j ≠ idx := hij.symm
        simp only [↓reduceIte, hj]
        exact Disjoint.mono_left hSu (hDisj j).1.symm
      · by_cases hj : j = idx
        · subst hj
          simp only [hi, ↓reduceIte]
          exact Disjoint.mono_right hSu (hDisj i).1
        · simp only [hi, hj, ↓reduceIte]
          exact hFeas.1 i j hij
    · intro i j hij
      by_cases hi : i = idx
      · subst hi
        have hj : j ≠ idx := hij.symm
        simp only [↓reduceIte, hj]
        exact Disjoint.mono_left hPu (hDisj j).2.symm
      · by_cases hj : j = idx
        · subst hj
          simp only [hi, ↓reduceIte]
          exact Disjoint.mono_right hPu (hDisj i).2
        · simp only [hi, hj, ↓reduceIte]
          exact hFeas.2 i j hij
    · intro i
      by_cases hi : i = idx
      · subst hi
        simp only [↓reduceIte]
        exact ⟨hDS, hDP⟩
      · simp only [hi, ↓reduceIte]
        exact ⟨Disjoint.mono_right hRsub (hDisj i).1, Disjoint.mono_right hHsub (hDisj i).2⟩
    · intro j hj
      have hne : advOrder adv j ≠ idx := by
        intro hEq
        have := (advOrder adv).injective hEq
        have hval : j.val = m := congrArg Fin.val this
        omega
      simp only [hne, ↓reduceIte]
      exact hEmpty j (Nat.le_of_succ_le hj)
    · intro i
      by_cases hi : i = idx
      · subst hi
        simp only [↓reduceIte]
        linarith
      · simp only [hi, ↓reduceIte]
        exact hBud i

/-- Algorithm `Algo:ABLS` always returns a feasible allocation (`Def:FA`, `main.tex:355-357`). -/
theorem abls_feasible {n : ℕ} [Fintype BS] [Fintype V]
    (Φ : Finset BS → Finset V → ℝ)
    (slotScore : Finset BS → Finset V → BS → ℝ)
    (seedScore : Finset BS → Finset V → V → ℝ)
    (slotCost : BS → ℝ) (seedCost : V → ℝ)
    (adv : Fin n → Advertiser) (ε : ℝ) :
    (abls Φ slotScore seedScore slotCost seedCost adv ε).IsFeasible :=
  (ablsOuter_invariants Φ slotScore seedScore slotCost seedCost adv ε
    Finset.univ Finset.univ n le_rfl).1

/-- Algorithm `Algo:ABLS` respects every advertiser's budget `K_i` (`main.tex:565-573`). -/
theorem abls_budget_respecting {n : ℕ} [Fintype BS] [Fintype V]
    (Φ : Finset BS → Finset V → ℝ)
    (slotScore : Finset BS → Finset V → BS → ℝ)
    (seedScore : Finset BS → Finset V → V → ℝ)
    (slotCost : BS → ℝ) (seedCost : V → ℝ)
    (adv : Fin n → Advertiser) (ε : ℝ) (i : Fin n) :
    let L := abls Φ slotScore seedScore slotCost seedCost adv ε
    (∑ b ∈ L.slots i, slotCost b) + (∑ s ∈ L.seeds i, seedCost s) ≤ (adv i).payment :=
  (ablsOuter_invariants Φ slotScore seedScore slotCost seedCost adv ε
    Finset.univ Finset.univ n le_rfl).2.2.2 i

/-- Marginal regret reduction per unit influence for billboard slots (Algorithm `Algo:ABLS`,
`main.tex:555`). -/
noncomputable def slotInfluenceScore (R Φ : Finset BS → Finset V → ℝ)
    (S : Finset BS) (P : Finset V) (b : BS) : ℝ :=
  (R S P - R (insert b S) P) / Φ {b} ∅

/-- Marginal regret reduction per unit influence for social seed nodes (Algorithm `Algo:ABLS`,
`main.tex:557`). -/
noncomputable def seedInfluenceScore (R Φ : Finset BS → Finset V → ℝ)
    (S : Finset BS) (P : Finset V) (s : V) : ℝ :=
  (R S P - R S (insert s P)) / Φ ∅ {s}

/-- Marginal regret reduction per unit cost for billboard slots (ABLS proof, `main.tex:604`). -/
noncomputable def slotCostScore (R : Finset BS → Finset V → ℝ) (slotCost : BS → ℝ)
    (S : Finset BS) (P : Finset V) (b : BS) : ℝ :=
  (R S P - R (insert b S) P) / slotCost b

/-- Marginal regret reduction per unit cost for social seed nodes (ABLS proof, `main.tex:604`). -/
noncomputable def seedCostScore (R : Finset BS → Finset V → ℝ) (seedCost : V → ℝ)
    (S : Finset BS) (P : Finset V) (s : V) : ℝ :=
  (R S P - R S (insert s P)) / seedCost s

/-- Exact Algorithm `Algo:ABLS` (`main.tex:543-585`) using per-influence marginal gain scores. -/
noncomputable def ablsInfluence {n : ℕ} [Fintype BS] [Fintype V]
    (R Φ : Finset BS → Finset V → ℝ)
    (slotCost : BS → ℝ) (seedCost : V → ℝ)
    (adv : Fin n → Advertiser) (ε : ℝ) : Allocation (Fin n) BS V :=
  abls Φ (slotInfluenceScore R Φ) (seedInfluenceScore R Φ) slotCost seedCost adv ε

/-- Proof-line-604 variant of Algorithm `Algo:ABLS` (`main.tex:604`) using per-cost marginal gain
scores. -/
noncomputable def ablsCost {n : ℕ} [Fintype BS] [Fintype V]
    (R Φ : Finset BS → Finset V → ℝ)
    (slotCost : BS → ℝ) (seedCost : V → ℝ)
    (adv : Fin n → Advertiser) (ε : ℝ) : Allocation (Fin n) BS V :=
  abls Φ (slotCostScore R slotCost) (seedCostScore R seedCost) slotCost seedCost adv ε

end ABLSAlgorithm

/-! ## Theorem `Th:TC2`: Complexity Analysis (Repaired Bounds & Counterexamples) -/

section ABLSComplexity

/-- Single while-loop iteration operation count of Algorithm `Algo:ABLS` (`main.tex:589`):
line 5 (`m² t + m r t + m² r t`), line 6 (`m r t + r² t + m r² t`), line 7
(`m r² t + m² r t`), and lines 8–19 (`m t + r t + m r t`). -/
def ablsIterOps (m r t : ℕ) : ℕ :=
  (m ^ 2 * t + m * r * t + m ^ 2 * r * t) +
    (m * r * t + r ^ 2 * t + m * r ^ 2 * t) +
    (m * r ^ 2 * t + m ^ 2 * r * t) +
    (m * t + r * t + m * r * t)

/-- Total worst-case operation count of Algorithm `Algo:ABLS` (`main.tex:548-582`):
`O(n)` initialization, `O(n log n)` advertiser sorting, and `m + r + n` while-loop scans
(at most `m + r` successful removals across all advertisers plus at most `n` exit checks). -/
def ablsTimeOps (n m r t : ℕ) : ℕ :=
  n + n * (Nat.log 2 n + 1) + (m + r + n) * ablsIterOps m r t

/-- Auxiliary working space of Algorithm `Algo:ABLS` beyond the output allocation (`main.tex:589`):
available ground sets `BS` and `H` plus current candidate variables. -/
def ablsAuxSpace (m r : ℕ) : ℕ :=
  2 * (m + r)

/-- Total space including the output allocation `L` for `n` advertisers. -/
def ablsTotalSpace (n m r : ℕ) : ℕ :=
  n + 2 * (m + r)

/-- A *single* while-loop iteration of Algorithm `Algo:ABLS` indeed runs in
`O(m · r² · t + m² · r · t)` time (`main.tex:589`). -/
theorem theorem_abls_single_iter_time_bound :
    ∃ C : ℕ, ∀ m r t : ℕ, 1 ≤ m → 1 ≤ r → 1 ≤ t →
      ablsIterOps m r t ≤ C * (m * r ^ 2 * t + m ^ 2 * r * t) := by
  refine ⟨8, fun m r t hm hr ht ↦ ?_⟩
  unfold ablsIterOps
  have hmt : m * t ≤ m ^ 2 * r * t := by
    have hmr : 1 ≤ m * r := Nat.mul_pos hm hr
    have h1 := Nat.mul_le_mul_left (m * t) hmr
    have hEq : m * t * (m * r) = m ^ 2 * r * t := by ring
    omega
  have hrt : r * t ≤ m * r ^ 2 * t := by
    have hmr : 1 ≤ m * r := Nat.mul_pos hm hr
    have h1 := Nat.mul_le_mul_left (r * t) hmr
    have hEq : r * t * (m * r) = m * r ^ 2 * t := by ring
    omega
  have hm2t : m ^ 2 * t ≤ m ^ 2 * r * t := by
    have h1 := Nat.mul_le_mul_left (m ^ 2 * t) hr
    have hEq : m ^ 2 * t * r = m ^ 2 * r * t := by ring
    omega
  have hr2t : r ^ 2 * t ≤ m * r ^ 2 * t := by
    have h1 := Nat.mul_le_mul_left (r ^ 2 * t) hm
    have hEq : r ^ 2 * t * m = m * r ^ 2 * t := by ring
    omega
  have hmrt : m * r * t ≤ m ^ 2 * r * t := by
    have h1 := Nat.mul_le_mul_left (m * r * t) hm
    have hEq : m * r * t * m = m ^ 2 * r * t := by ring
    omega
  omega

/-- **Counterexample to literal Theorem `Th:TC2` (`main.tex:591-593`, scaling in `n`)**:
total time `ablsTimeOps n m r t` is NOT `O(m · r² · t + m² · r · t)` because the paper's bound
drops advertiser initialization/sorting `O(n log n)` and the `n` outer-loop passes. -/
theorem theorem_abls_claimed_time_fails_in_n :
    ¬ ∃ C : ℕ, ∀ n m r t : ℕ, 1 ≤ n → 1 ≤ m → 1 ≤ r → 1 ≤ t →
      ablsTimeOps n m r t ≤ C * (m * r ^ 2 * t + m ^ 2 * r * t) := by
  rintro ⟨C, hC⟩
  have h := hC (2 * C + 1) 1 1 1 (by omega) le_rfl le_rfl le_rfl
  unfold ablsTimeOps ablsIterOps at h
  simp only [one_pow, mul_one] at h
  omega

/-- **Counterexample to literal Theorem `Th:TC2` (`main.tex:591-593`, scaling in `m` at `n = 1`)**:
even for a single advertiser (`n = 1`), total time `ablsTimeOps 1 m r t` is NOT
`O(m · r² · t + m² · r · t)` because up to `m` slots can be selected sequentially, multiplying
the single-iteration cost by `Θ(m)`. -/
theorem theorem_abls_claimed_time_fails_in_m :
    ¬ ∃ C : ℕ, ∀ m r t : ℕ, 1 ≤ m → 1 ≤ r → 1 ≤ t →
      ablsTimeOps 1 m r t ≤ C * (m * r ^ 2 * t + m ^ 2 * r * t) := by
  rintro ⟨C, hC⟩
  set m : ℕ := 2 * C + 2
  have h := hC m 1 1 (by omega) le_rfl le_rfl
  unfold ablsTimeOps ablsIterOps at h
  have hlow : m ^ 3 ≤ ablsTimeOps 1 m 1 1 := by
    unfold ablsTimeOps ablsIterOps
    have h1 : m ^ 2 ≤
        (m ^ 2 * 1 + m * 1 * 1 + m ^ 2 * 1 * 1) +
        (m * 1 * 1 + 1 ^ 2 * 1 + m * 1 ^ 2 * 1) +
        (m * 1 ^ 2 * 1 + m ^ 2 * 1 * 1) +
        (m * 1 + 1 * 1 + m * 1 * 1) := by omega
    have h2 : m * m ^ 2 ≤ (m + 1 + 1) *
        ((m ^ 2 * 1 + m * 1 * 1 + m ^ 2 * 1 * 1) +
        (m * 1 * 1 + 1 ^ 2 * 1 + m * 1 ^ 2 * 1) +
        (m * 1 ^ 2 * 1 + m ^ 2 * 1 * 1) +
        (m * 1 + 1 * 1 + m * 1 * 1)) :=
      Nat.mul_le_mul (by omega) h1
    have hEq : m * m ^ 2 = m ^ 3 := by ring
    omega
  have hbound : ablsTimeOps 1 m 1 1 ≤ C * (m + m ^ 2) := by
    simpa [ablsTimeOps, ablsIterOps] using h
  have hle : m ^ 3 ≤ C * (m + m ^ 2) := hlow.trans hbound
  have hm_sq : m + m ^ 2 ≤ 2 * m ^ 2 := by
    have : m ≤ m ^ 2 := Nat.le_self_pow (by decide) m
    omega
  have hstep : m * m ^ 2 ≤ (2 * C) * m ^ 2 := by
    calc
      m * m ^ 2 = m ^ 3 := by ring
      _ ≤ C * (m + m ^ 2) := hle
      _ ≤ C * (2 * m ^ 2) := Nat.mul_le_mul_left C hm_sq
      _ = (2 * C) * m ^ 2 := by ring
  have hm2_pos : 0 < m ^ 2 := pow_pos (by omega) 2
  have hcontr : m ≤ 2 * C := Nat.le_of_mul_le_mul_right hstep hm2_pos
  omega

/-- **Repaired Theorem `Th:TC2` (Time Complexity)** (`main.tex:591-593`):
accounting for advertiser initialization/sorting and the up to `m + r + n` while-loop scans,
`ablsTimeOps n m r t = O(n log n + (m + r + n)(m · r² · t + m² · r · t))`. -/
theorem theorem_abls_repaired_time_bound :
    ∃ C : ℕ, ∀ n m r t : ℕ, 1 ≤ n → 1 ≤ m → 1 ≤ r → 1 ≤ t →
      ablsTimeOps n m r t ≤
        C * (n * (Nat.log 2 n + 1) + (m + r + n) * (m * r ^ 2 * t + m ^ 2 * r * t)) := by
  obtain ⟨C₁, hC₁⟩ := theorem_abls_single_iter_time_bound
  refine ⟨C₁ + 2, fun n m r t hn hm hr ht ↦ ?_⟩
  unfold ablsTimeOps
  have hiter := hC₁ m r t hm hr ht
  have hmul : (m + r + n) * ablsIterOps m r t ≤
      C₁ * ((m + r + n) * (m * r ^ 2 * t + m ^ 2 * r * t)) := by
    calc
      (m + r + n) * ablsIterOps m r t
        ≤ (m + r + n) * (C₁ * (m * r ^ 2 * t + m ^ 2 * r * t)) :=
          Nat.mul_le_mul_left _ hiter
      _ = C₁ * ((m + r + n) * (m * r ^ 2 * t + m ^ 2 * r * t)) := by ring
  have hn_le : n ≤ n * (Nat.log 2 n + 1) :=
    Nat.le_mul_of_pos_right n (Nat.succ_pos _)
  have h1 : n + n * (Nat.log 2 n + 1) ≤ (C₁ + 2) * (n * (Nat.log 2 n + 1)) := by
    have h2 : 2 * (n * (Nat.log 2 n + 1)) ≤ (C₁ + 2) * (n * (Nat.log 2 n + 1)) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have h2 : C₁ * ((m + r + n) * (m * r ^ 2 * t + m ^ 2 * r * t)) ≤
      (C₁ + 2) * ((m + r + n) * (m * r ^ 2 * t + m ^ 2 * r * t)) :=
    Nat.mul_le_mul_right _ (by omega)
  have hdist : (C₁ + 2) * (n * (Nat.log 2 n + 1) + (m + r + n) * (m * r ^ 2 * t + m ^ 2 * r * t)) =
      (C₁ + 2) * (n * (Nat.log 2 n + 1)) +
        (C₁ + 2) * ((m + r + n) * (m * r ^ 2 * t + m ^ 2 * r * t)) :=
    mul_add _ _ _
  omega

/-- **Theorem `Th:TC2` (Auxiliary Space Complexity)** (`main.tex:591-593`):
auxiliary working space beyond the output allocation is `O(m + r)`. -/
theorem theorem_abls_aux_space_bound :
    ∃ C : ℕ, ∀ m r : ℕ, ablsAuxSpace m r ≤ C * (m + r) :=
  ⟨2, fun _ _ ↦ le_rfl⟩

/-- **Theorem `Th:TC2` (Total Space Complexity)** (`main.tex:591-593`):
including the output allocation `L` for `n` advertisers, total space is `O(n + m + r)`. -/
theorem theorem_abls_total_space_bound :
    ∃ C : ℕ, ∀ n m r : ℕ, ablsTotalSpace n m r ≤ C * (n + m + r) :=
  ⟨2, fun n m r ↦ by unfold ablsTotalSpace; omega⟩

end ABLSComplexity

/-! ## Section 3.2 ABLS Approximation Guarantee: Non-Vacuity & Public Disproofs -/

section ABLSRefutation

/-- Total regret of an allocation under a general biset regret function `R`
(`main.tex:595-598`). -/
def totalBisetRegret {n : ℕ} {BS V : Type*}
    (R : Finset BS → Finset V → ℝ) (L : Allocation (Fin n) BS V) : ℝ :=
  ∑ i : Fin n, R (L.slots i) (L.seeds i)

/-- Maximum advertiser budget `K_max = max_{i ∈ [n]} K_i` (`main.tex:595`). -/
noncomputable def maxBudget {n : ℕ} (hn : 0 < n) (adv : Fin n → Advertiser) : ℝ :=
  (Finset.univ.image fun i : Fin n ↦ (adv i).payment).max'
    (Finset.image_nonempty.mpr ⟨⟨0, hn⟩, Finset.mem_univ _⟩)

private theorem isApproxBisubmodular_zero_of_modular {α β : Type*}
    [DecidableEq α] [DecidableEq β] (c : ℝ) (w₁ : α → ℝ) (w₂ : β → ℝ) :
    IsApproxBisubmodular
      (fun (S : Finset α) (P : Finset β) ↦ c - (∑ b ∈ S, w₁ b) - (∑ s ∈ P, w₂ s)) 0 := by
  refine isApproxBisubmodular_mk le_rfl (fun X₁ X₁' X₂ X₂' x h₁ _ hx ↦ ?_)
    (fun X₁ X₁' X₂ X₂' y _ h₂ hy ↦ ?_)
  · have hx₁ : x ∉ X₁ := fun h ↦ hx (h₁ h)
    rw [Finset.sum_insert hx₁, Finset.sum_insert hx]
    linarith
  · have hy₁ : y ∉ X₂ := fun h ↦ hy (h₂ h)
    rw [Finset.sum_insert hy₁, Finset.sum_insert hy]
    linarith

private theorem isApproxBisubmodular_zero_neg_sq {α β : Type*}
    [DecidableEq α] [DecidableEq β] (c : ℝ) :
    IsApproxBisubmodular
      (fun (S : Finset α) (P : Finset β) ↦ c - ((S.card : ℝ) + (P.card : ℝ)) ^ 2) 0 := by
  refine isApproxBisubmodular_mk le_rfl (fun X₁ X₁' X₂ X₂' x h₁ h₂ hx ↦ ?_)
    (fun X₁ X₁' X₂ X₂' y h₁ h₂ hy ↦ ?_)
  · have hx₁ : x ∉ X₁ := fun h ↦ hx (h₁ h)
    have hc1 : (X₁.card : ℝ) ≤ (X₁'.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card h₁)
    have hc2 : (X₂.card : ℝ) ≤ (X₂'.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card h₂)
    simp only [Finset.card_insert_of_notMem hx₁, Finset.card_insert_of_notMem hx, Nat.cast_add,
      Nat.cast_one]
    nlinarith
  · have hy₁ : y ∉ X₂ := fun h ↦ hy (h₂ h)
    have hc1 : (X₁.card : ℝ) ≤ (X₁'.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card h₁)
    have hc2 : (X₂.card : ℝ) ≤ (X₂'.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card h₂)
    simp only [Finset.card_insert_of_notMem hy₁, Finset.card_insert_of_notMem hy, Nat.cast_add,
      Nat.cast_one]
    nlinarith

/-- **Joint non-vacuity witness for the Section 3.2 theorem (`main.tex:595-599`)**:
all standing and local hypotheses (non-negative, antitone, `0`-approximately bisubmodular regret
`R`, positive singleton influences `Φ`, positive item costs, multiple advertisers with positive
demands and budgets) are jointly inhabited on `m = 2, r = 1, n = 2`. -/
theorem abls_standing_hypotheses_nonvacuous :
    ∃ (R Φ : Finset (Fin 2) → Finset (Fin 1) → ℝ)
      (slotCost : Fin 2 → ℝ) (seedCost : Fin 1 → ℝ) (adv : Fin 2 → Advertiser),
      IsNonnegBiset R ∧ IsAntitoneBiset R ∧ IsApproxBisubmodular R 0 ∧
      (∀ b, 0 < Φ {b} ∅) ∧ (∀ s, 0 < Φ ∅ {s}) ∧
      (∀ b, 0 < slotCost b) ∧ (∀ s, 0 < seedCost s) ∧
      (∀ i, 0 < (adv i).payment) := by
  let R : Finset (Fin 2) → Finset (Fin 1) → ℝ :=
    fun S P ↦ 10 - ((S.card : ℝ) + (P.card : ℝ)) ^ 2
  let Φ : Finset (Fin 2) → Finset (Fin 1) → ℝ :=
    fun S P ↦ (S.card : ℝ) + (P.card : ℝ)
  refine ⟨R, Φ, fun _ ↦ 1, fun _ ↦ 1,
    fun _ ↦ ⟨1, by norm_num, 10, by norm_num⟩, ?_, ?_, ?_, ?_, ?_, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  · intro S P
    have hS : (S.card : ℝ) ≤ 2 := by
      have : S.card ≤ 2 := by simpa using Finset.card_le_univ S
      exact_mod_cast this
    have hP : (P.card : ℝ) ≤ 1 := by
      have : P.card ≤ 1 := by simpa using Finset.card_le_univ P
      exact_mod_cast this
    have hnn : 0 ≤ (S.card : ℝ) + (P.card : ℝ) := by positivity
    dsimp only [R]
    nlinarith
  · intro S₁ S₂ P₁ P₂ hS hP
    have hc1 : (S₁.card : ℝ) ≤ (S₂.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hS)
    have hc2 : (P₁.card : ℝ) ≤ (P₂.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hP)
    have hnn1 : 0 ≤ (S₁.card : ℝ) + (P₁.card : ℝ) := by positivity
    dsimp only [R]
    nlinarith
  · exact isApproxBisubmodular_zero_neg_sq 10
  · intro b; simp [Φ]
  · intro s; simp [Φ]

/-- **Public Disproof 1 of the Section 3.2 ABLS Approximation Guarantee
(`main.tex:595-599`, budget/knapsack obstruction at `n = 1, ε = 0`)**:
There exists a concrete instance (`m = 2, r = 1, n = 1, ε = 0`) with a non-negative,
monotonically non-increasing, *exact* `0`-approximately bisubmodular (in fact modular) regret
function `R`, positive singleton influences `Φ`, positive item costs, and a feasible strictly
budget-respecting allocation `L*` such that **both** Algorithm `Algo:ABLS` (`ablsInfluence`,
`main.tex:555-562`) and the proof's per-cost variant (`ablsCost`, `main.tex:604`) return an
allocation whose regret strictly exceeds `totalBisetRegret R L* + 0 * 1 * K_max` (`9 > 9/2`). -/
theorem theorem_abls_guarantee_refuted_budget :
    ∃ (R Φ : Finset (Fin 2) → Finset (Fin 1) → ℝ)
      (slotCost : Fin 2 → ℝ) (seedCost : Fin 1 → ℝ) (adv : Fin 1 → Advertiser)
      (Lstar : Allocation (Fin 1) (Fin 2) (Fin 1)),
      IsNonnegBiset R ∧ IsAntitoneBiset R ∧ IsApproxBisubmodular R 0 ∧
      (∀ b, 0 < Φ {b} ∅) ∧ (∀ s, 0 < Φ ∅ {s}) ∧
      (∀ b, 0 < slotCost b) ∧ (∀ s, 0 < seedCost s) ∧
      Lstar.IsFeasible ∧
      (∀ i : Fin 1,
        (∑ b ∈ Lstar.slots i, slotCost b) + (∑ s ∈ Lstar.seeds i, seedCost s) ≤
          (adv i).payment) ∧
      ¬ (totalBisetRegret R (ablsInfluence R Φ slotCost seedCost adv 0) ≤
          totalBisetRegret R Lstar + 0 * (1 : ℝ) * maxBudget (by norm_num) adv) ∧
      ¬ (totalBisetRegret R (ablsCost R Φ slotCost seedCost adv 0) ≤
          totalBisetRegret R Lstar + 0 * (1 : ℝ) * maxBudget (by norm_num) adv) := by
  let wB : Fin 2 → ℝ := fun b ↦ if b = 0 then 4 else 17 / 2
  let wP : Fin 1 → ℝ := fun _ ↦ 0
  let R : Finset (Fin 2) → Finset (Fin 1) → ℝ :=
    fun S P ↦ 13 - (∑ b ∈ S, wB b) - (∑ s ∈ P, wP s)
  let Φ : Finset (Fin 2) → Finset (Fin 1) → ℝ :=
    fun S P ↦ (∑ b ∈ S, if b = 0 then (4 : ℝ) else 9) + (P.card : ℝ)
  let slotCost : Fin 2 → ℝ := fun b ↦ if b = 0 then 3 else 8
  let seedCost : Fin 1 → ℝ := fun _ ↦ 100
  let adv : Fin 1 → Advertiser := fun _ ↦ ⟨20, by norm_num, 10, by norm_num⟩
  let Lstar : Allocation (Fin 1) (Fin 2) (Fin 1) :=
    { slots := fun _ ↦ {1}
      seeds := fun _ ↦ ∅ }
  have hnn : IsNonnegBiset R := by
    intro S P
    have hsumP : ∑ s ∈ P, wP s = 0 := by simp [wP]
    have hsumB : ∑ b ∈ S, wB b ≤ ∑ b : Fin 2, wB b := by
      refine Finset.sum_le_univ_sum_of_nonneg fun b ↦ ?_
      fin_cases b <;> simp [wB]; norm_num
    have huniv : ∑ b : Fin 2, wB b = 25 / 2 := by
      rw [Fin.sum_univ_two]
      simp [wB]
      norm_num
    dsimp only [R]
    linarith
  have hanti : IsAntitoneBiset R := by
    intro S₁ S₂ P₁ P₂ hS hP
    have hsumP1 : ∑ s ∈ P₁, wP s = 0 := by simp [wP]
    have hsumP2 : ∑ s ∈ P₂, wP s = 0 := by simp [wP]
    have hsumB : ∑ b ∈ S₁, wB b ≤ ∑ b ∈ S₂, wB b := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hS fun b _ _ ↦ ?_
      fin_cases b <;> simp [wB]; norm_num
    dsimp only [R]
    linarith
  have hab : IsApproxBisubmodular R 0 := isApproxBisubmodular_zero_of_modular 13 wB wP
  have hΦB : ∀ b : Fin 2, 0 < Φ {b} ∅ := by
    intro b; fin_cases b <;> simp [Φ]
  have hΦP : ∀ s : Fin 1, 0 < Φ ∅ {s} := by
    intro s; simp [Φ]
  have hSc : ∀ b : Fin 2, 0 < slotCost b := by
    intro b; fin_cases b <;> simp [slotCost]
  have hVc : ∀ s : Fin 1, 0 < seedCost s := by
    intro s; simp [seedCost]
  have hLstar_feas : Lstar.IsFeasible :=
    ⟨fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
      fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
  have hLstar_bud : ∀ i : Fin 1,
      (∑ b ∈ Lstar.slots i, slotCost b) + (∑ s ∈ Lstar.seeds i, seedCost s) ≤
        (adv i).payment := by
    intro i
    simp [Lstar, slotCost, adv]
    norm_num
  have hord0 : advOrder adv 0 = 0 := Subsingleton.elim _ _
  have hR_empty : R ∅ ∅ = 13 := by simp [R]
  have hR_0 : R {0} ∅ = 9 := by simp [R, wB]; norm_num
  have hR_1 : R {1} ∅ = 9 / 2 := by simp [R, wB]; norm_num
  have hR_s0 : R ∅ {0} = 13 := by simp [R, wP]
  have hLstar_reg : totalBisetRegret R Lstar = 9 / 2 := by
    simp [totalBisetRegret, Lstar, hR_1]
  have hErase0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have hΦ_empty : Φ ∅ ∅ = 0 := by simp [Φ]
  have hΦ_0 : Φ {0} ∅ = 4 := by simp [Φ]
  have hΦ_1 : Φ {1} ∅ = 9 := by simp [Φ]
  have hΦ_s0 : Φ ∅ {0} = 1 := by simp [Φ]
  have hUniv1 : (Finset.univ : Finset (Fin 1)) = {0} := by decide
  have hins0 : insert (0 : Fin 2) (∅ : Finset (Fin 2)) = {0} := by ext; simp
  have hins1 : insert (1 : Fin 2) (∅ : Finset (Fin 2)) = {1} := by ext; simp
  have hinss : insert (0 : Fin 1) (∅ : Finset (Fin 1)) = {0} := by ext; simp
  have hR_01 : R {1, 0} ∅ = 1 / 2 := by
    have h01 : ({1, 0} : Finset (Fin 2)) = Finset.univ := by decide
    rw [h01]
    simp [R, Fin.sum_univ_two, wB]
    norm_num
  have hR_0s : R {0} {0} = 9 := by simp [R, wB, wP]; norm_num
  have hcond1 : Φ ∅ ∅ < 20 ∧ (Finset.univ : Finset (Fin 2)).Nonempty ∧
      (Finset.univ : Finset (Fin 1)).Nonempty ∧ (0 : ℝ) < 10 :=
    ⟨by linarith [hΦ_empty], Finset.univ_nonempty, Finset.univ_nonempty, by norm_num⟩
  have hcond2 : Φ {0} ∅ < 20 ∧ ({1} : Finset (Fin 2)).Nonempty ∧
      (Finset.univ : Finset (Fin 1)).Nonempty ∧ (0 : ℝ) < 10 - slotCost 0 :=
    ⟨by linarith [hΦ_0], Finset.singleton_nonempty _, Finset.univ_nonempty,
      by simp [slotCost]; norm_num⟩
  -- Evaluate `ablsInfluence`: picks `0` at step 1, then stops because `slotCost 1 = 8 > 7`
  -- and `seedCost 0 = 100 > 7`.
  have hInf_step : ablsSingleAdv Φ (slotInfluenceScore R Φ) (seedInfluenceScore R Φ)
      slotCost seedCost 0 20 ∅ ∅ Finset.univ Finset.univ 10 =
      ({0}, ∅, {1}, Finset.univ, 10 - slotCost 0) := by
    have hB1 : argMaxFinset (Finset.univ : Finset (Fin 2)) (slotInfluenceScore R Φ ∅ ∅) =
        some 0 := by
      refine argMaxFinset_eq_of_strict (Finset.mem_univ 0) fun x _ hx ↦ ?_
      fin_cases x
      · exact absurd rfl hx
      · change slotInfluenceScore R Φ ∅ ∅ 1 < slotInfluenceScore R Φ ∅ ∅ 0
        simp only [slotInfluenceScore, hins0, hins1, hR_empty, hR_0, hR_1, hΦ_0, hΦ_1]
        norm_num
    have hH1 : argMaxFinset (Finset.univ : Finset (Fin 1)) (seedInfluenceScore R Φ ∅ ∅) =
        some 0 := by
      rw [hUniv1, argMaxFinset_singleton]
    have hcmp1 : seedInfluenceScore R Φ ∅ ∅ 0 ≤ slotInfluenceScore R Φ ∅ ∅ 0 := by
      simp only [seedInfluenceScore, slotInfluenceScore, hins0, hinss,
        hR_empty, hR_0, hR_s0, hΦ_0, hΦ_s0]
      norm_num
    have hacc1 : 0 < slotInfluenceScore R Φ ∅ ∅ 0 ∧ slotCost 0 < 10 := by
      simp only [slotInfluenceScore, hins0, hR_empty, hR_0, hΦ_0, slotCost, ↓reduceIte]
      norm_num
    rw [ablsSingleAdv_step_slot hcond1 hB1 hH1 hcmp1 hacc1, hins0, hErase0]
    have hH2 : argMaxFinset (Finset.univ : Finset (Fin 1)) (seedInfluenceScore R Φ {0} ∅) =
        some 0 := by
      rw [hUniv1, argMaxFinset_singleton]
    have hcmp2 : seedInfluenceScore R Φ {0} ∅ 0 ≤ slotInfluenceScore R Φ {0} ∅ 1 := by
      simp only [seedInfluenceScore, slotInfluenceScore, hinss,
        hR_0, hR_01, hR_0s, hΦ_1, hΦ_s0]
      norm_num
    have hfail2 : ¬ (0 < slotInfluenceScore R Φ {0} ∅ 1 ∧ slotCost 1 < 10 - slotCost 0) := by
      intro h
      have hsc : slotCost 1 < 10 - slotCost 0 := h.2
      simp [slotCost] at hsc
      linarith
    exact ablsSingleAdv_stop_slot hcond2 (argMaxFinset_singleton _ _) hH2 hcmp2 hfail2
  have hInf_both :
      (ablsInfluence R Φ slotCost seedCost adv 0).slots 0 = {0} ∧
        (ablsInfluence R Φ slotCost seedCost adv 0).seeds 0 = ∅ := by
    simp only [ablsInfluence, abls, ablsOuter, adv, hInf_step]
    rw [show advOrder adv ⟨0, by omega⟩ = 0 from hord0]
    simp
  -- Evaluate `ablsCost`: likewise picks `0` (`4/3 > 17/16`), then stops on remaining budget `7`.
  have hCost_step : ablsSingleAdv Φ (slotCostScore R slotCost) (seedCostScore R seedCost)
      slotCost seedCost 0 20 ∅ ∅ Finset.univ Finset.univ 10 =
      ({0}, ∅, {1}, Finset.univ, 10 - slotCost 0) := by
    have hB1 : argMaxFinset (Finset.univ : Finset (Fin 2)) (slotCostScore R slotCost ∅ ∅) =
        some 0 := by
      refine argMaxFinset_eq_of_strict (Finset.mem_univ 0) fun x _ hx ↦ ?_
      fin_cases x
      · exact absurd rfl hx
      · change slotCostScore R slotCost ∅ ∅ 1 < slotCostScore R slotCost ∅ ∅ 0
        simp only [slotCostScore, hins0, hins1, hR_empty, hR_0, hR_1, slotCost,
          ↓reduceIte, one_ne_zero]
        norm_num
    have hH1 : argMaxFinset (Finset.univ : Finset (Fin 1)) (seedCostScore R seedCost ∅ ∅) =
        some 0 := by
      rw [hUniv1, argMaxFinset_singleton]
    have hcmp1 : seedCostScore R seedCost ∅ ∅ 0 ≤ slotCostScore R slotCost ∅ ∅ 0 := by
      simp only [seedCostScore, slotCostScore, hins0, hinss, hR_empty, hR_0, hR_s0,
        slotCost, seedCost, ↓reduceIte]
      norm_num
    have hacc1 : 0 < slotCostScore R slotCost ∅ ∅ 0 ∧ slotCost 0 < 10 := by
      simp only [slotCostScore, hins0, hR_empty, hR_0, slotCost, ↓reduceIte]
      norm_num
    rw [ablsSingleAdv_step_slot hcond1 hB1 hH1 hcmp1 hacc1, hins0, hErase0]
    have hH2 : argMaxFinset (Finset.univ : Finset (Fin 1)) (seedCostScore R seedCost {0} ∅) =
        some 0 := by
      rw [hUniv1, argMaxFinset_singleton]
    have hcmp2 : seedCostScore R seedCost {0} ∅ 0 ≤ slotCostScore R slotCost {0} ∅ 1 := by
      simp only [seedCostScore, slotCostScore, hinss, hR_0, hR_01, hR_0s,
        slotCost, seedCost, one_ne_zero, ↓reduceIte]
      norm_num
    have hfail2 : ¬ (0 < slotCostScore R slotCost {0} ∅ 1 ∧ slotCost 1 < 10 - slotCost 0) := by
      intro h
      have hsc : slotCost 1 < 10 - slotCost 0 := h.2
      simp [slotCost] at hsc
      linarith
    exact ablsSingleAdv_stop_slot hcond2 (argMaxFinset_singleton _ _) hH2 hcmp2 hfail2
  have hCost_both :
      (ablsCost R Φ slotCost seedCost adv 0).slots 0 = {0} ∧
        (ablsCost R Φ slotCost seedCost adv 0).seeds 0 = ∅ := by
    simp only [ablsCost, abls, ablsOuter, adv, hCost_step]
    rw [show advOrder adv ⟨0, by omega⟩ = 0 from hord0]
    simp
  refine ⟨R, Φ, slotCost, seedCost, adv, Lstar,
    hnn, hanti, hab, hΦB, hΦP, hSc, hVc, hLstar_feas, hLstar_bud, ?_, ?_⟩
  · intro hle
    have hreg : totalBisetRegret R (ablsInfluence R Φ slotCost seedCost adv 0) = 9 := by
      simp [totalBisetRegret, hInf_both.1, hInf_both.2, hR_0]
    rw [hreg, hLstar_reg] at hle
    linarith
  · intro hle
    have hreg : totalBisetRegret R (ablsCost R Φ slotCost seedCost adv 0) = 9 := by
      simp [totalBisetRegret, hCost_both.1, hCost_both.2, hR_0]
    rw [hreg, hLstar_reg] at hle
    linarith

/-- **Public Disproof 2 of the Section 3.2 ABLS Approximation Guarantee**
(`main.tex:595-599`, multi-advertiser sequential obstruction at `n = 2, ε = 0`, non-binding costs):
Even with uniform unit costs (`slotCost = 1, seedCost = 1`) and budgets `K_0 = K_1 = 10` exceeding
the total cost of the entire ground set (`3 < 10`), there exists a non-negative, monotonically
non-increasing, *exact* `0`-approximately bisubmodular regret function
`R(S, P) = 10 - (|S| + |P|)^2` where **both** `ablsInfluence` and `ablsCost` produce total regret
`18`, while a feasible budget-respecting allocation `L*` achieves total regret `11`
(`18 > 11 + 0 * 2 * 10`). -/
theorem theorem_abls_guarantee_refuted_multi_advertiser :
    ∃ (R Φ : Finset (Fin 2) → Finset (Fin 1) → ℝ)
      (slotCost : Fin 2 → ℝ) (seedCost : Fin 1 → ℝ) (adv : Fin 2 → Advertiser)
      (Lstar : Allocation (Fin 2) (Fin 2) (Fin 1)),
      IsNonnegBiset R ∧ IsAntitoneBiset R ∧ IsApproxBisubmodular R 0 ∧
      (∀ b, 0 < Φ {b} ∅) ∧ (∀ s, 0 < Φ ∅ {s}) ∧
      (∀ b, 0 < slotCost b) ∧ (∀ s, 0 < seedCost s) ∧
      Lstar.IsFeasible ∧
      (∀ i : Fin 2,
        (∑ b ∈ Lstar.slots i, slotCost b) + (∑ s ∈ Lstar.seeds i, seedCost s) ≤
          (adv i).payment) ∧
      ¬ (totalBisetRegret R (ablsInfluence R Φ slotCost seedCost adv 0) ≤
          totalBisetRegret R Lstar + 0 * (2 : ℝ) * maxBudget (by norm_num) adv) ∧
      ¬ (totalBisetRegret R (ablsCost R Φ slotCost seedCost adv 0) ≤
          totalBisetRegret R Lstar + 0 * (2 : ℝ) * maxBudget (by norm_num) adv) := by
  let R : Finset (Fin 2) → Finset (Fin 1) → ℝ :=
    fun S P ↦ 10 - ((S.card : ℝ) + (P.card : ℝ)) ^ 2
  let Φ : Finset (Fin 2) → Finset (Fin 1) → ℝ :=
    fun S P ↦ (S.card : ℝ) + (P.card : ℝ)
  let slotCost : Fin 2 → ℝ := fun _ ↦ 1
  let seedCost : Fin 1 → ℝ := fun _ ↦ 1
  let adv : Fin 2 → Advertiser := fun _ ↦ ⟨1, by norm_num, 10, by norm_num⟩
  let Lstar : Allocation (Fin 2) (Fin 2) (Fin 1) :=
    { slots := fun i ↦ if i = 0 then Finset.univ else ∅
      seeds := fun i ↦ if i = 0 then Finset.univ else ∅ }
  have hnn : IsNonnegBiset R := by
    intro S P
    have hS : (S.card : ℝ) ≤ 2 := by
      have : S.card ≤ 2 := by simpa using Finset.card_le_univ S
      exact_mod_cast this
    have hP : (P.card : ℝ) ≤ 1 := by
      have : P.card ≤ 1 := by simpa using Finset.card_le_univ P
      exact_mod_cast this
    have h0 : 0 ≤ (S.card : ℝ) + (P.card : ℝ) := by positivity
    dsimp only [R]
    nlinarith
  have hanti : IsAntitoneBiset R := by
    intro S₁ S₂ P₁ P₂ hS hP
    have hc1 : (S₁.card : ℝ) ≤ (S₂.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hS)
    have hc2 : (P₁.card : ℝ) ≤ (P₂.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hP)
    have h0 : 0 ≤ (S₁.card : ℝ) + (P₁.card : ℝ) := by positivity
    dsimp only [R]
    nlinarith
  have hab : IsApproxBisubmodular R 0 := isApproxBisubmodular_zero_neg_sq 10
  have hLstar_feas : Lstar.IsFeasible := by
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [Lstar] at hij ⊢
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [Lstar] at hij ⊢
  have hLstar_bud : ∀ i : Fin 2,
      (∑ b ∈ Lstar.slots i, slotCost b) + (∑ s ∈ Lstar.seeds i, seedCost s) ≤
        (adv i).payment := by
    intro i
    fin_cases i <;> simp [Lstar, slotCost, seedCost, adv]
    norm_num
  have hLstar_reg : totalBisetRegret R Lstar = 11 := by
    rw [totalBisetRegret, Fin.sum_univ_two]
    simp [Lstar, R]
    norm_num
  -- Both `slotInfluenceScore`/`seedInfluenceScore` and `slotCostScore`/`seedCostScore` coincide
  -- identically here because `Φ {b} ∅ = 1 = slotCost b` and `Φ ∅ {s} = 1 = seedCost s`.
  have hScoreEq : slotInfluenceScore R Φ = slotCostScore R slotCost ∧
      seedInfluenceScore R Φ = seedCostScore R seedCost := by
    constructor
    · funext S P b
      simp [slotInfluenceScore, slotCostScore, Φ, slotCost]
    · funext S P s
      simp [seedInfluenceScore, seedCostScore, Φ, seedCost]
  have hUniv1 : (Finset.univ : Finset (Fin 1)) = {0} := by decide
  obtain ⟨bStar, _, hB1⟩ := argMaxFinset_isSome
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin 2)).Nonempty)
    (slotInfluenceScore R Φ ∅ ∅)
  obtain ⟨bOther, hErase⟩ : ∃ b' : Fin 2, (Finset.univ : Finset (Fin 2)).erase bStar = {b'} := by
    fin_cases bStar
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  have hSingle1 : ablsSingleAdv Φ (slotInfluenceScore R Φ) (seedInfluenceScore R Φ)
      slotCost seedCost 0 1 ∅ ∅ Finset.univ Finset.univ 10 =
      ({bStar}, ∅, {bOther}, Finset.univ, 9) := by
    have hcond1 : Φ ∅ ∅ < 1 ∧ (Finset.univ : Finset (Fin 2)).Nonempty ∧
        (Finset.univ : Finset (Fin 1)).Nonempty ∧ (0 : ℝ) < 10 :=
      ⟨by simp [Φ], Finset.univ_nonempty, Finset.univ_nonempty, by norm_num⟩
    have hH1 : argMaxFinset (Finset.univ : Finset (Fin 1)) (seedInfluenceScore R Φ ∅ ∅) =
        some 0 := by
      rw [hUniv1, argMaxFinset_singleton]
    have hinsB : insert bStar (∅ : Finset (Fin 2)) = {bStar} := by ext; simp
    have hcmp1 : seedInfluenceScore R Φ ∅ ∅ 0 ≤ slotInfluenceScore R Φ ∅ ∅ bStar := by
      simp [seedInfluenceScore, slotInfluenceScore, R, Φ]
    have hacc1 : 0 < slotInfluenceScore R Φ ∅ ∅ bStar ∧ slotCost bStar < 10 := by
      simp only [slotInfluenceScore, hinsB, R, Φ, slotCost, Finset.card_empty,
        Finset.card_singleton, Nat.cast_zero, Nat.cast_one]
      norm_num
    rw [ablsSingleAdv_step_slot hcond1 hB1 hH1 hcmp1 hacc1, hinsB, hErase]
    have hstop1 : ¬ (Φ {bStar} ∅ < 1 ∧ ({bOther} : Finset (Fin 2)).Nonempty ∧
        (Finset.univ : Finset (Fin 1)).Nonempty ∧ (0 : ℝ) < 10 - slotCost bStar) := by
      intro h; simp [Φ] at h
    rw [ablsSingleAdv_stop_cond hstop1]
    simp only [slotCost]
    norm_num
  have hSingle2 : ablsSingleAdv Φ (slotInfluenceScore R Φ) (seedInfluenceScore R Φ)
      slotCost seedCost 0 1 ∅ ∅ {bOther} Finset.univ 10 =
      ({bOther}, ∅, ∅, Finset.univ, 9) := by
    have hcond2 : Φ ∅ ∅ < 1 ∧ ({bOther} : Finset (Fin 2)).Nonempty ∧
        (Finset.univ : Finset (Fin 1)).Nonempty ∧ (0 : ℝ) < 10 :=
      ⟨by simp [Φ], Finset.singleton_nonempty _, Finset.univ_nonempty, by norm_num⟩
    have hH2 : argMaxFinset (Finset.univ : Finset (Fin 1)) (seedInfluenceScore R Φ ∅ ∅) =
        some 0 := by
      rw [hUniv1, argMaxFinset_singleton]
    have hinsO : insert bOther (∅ : Finset (Fin 2)) = {bOther} := by ext; simp
    have hcmp2 : seedInfluenceScore R Φ ∅ ∅ 0 ≤ slotInfluenceScore R Φ ∅ ∅ bOther := by
      simp [seedInfluenceScore, slotInfluenceScore, R, Φ]
    have hacc2 : 0 < slotInfluenceScore R Φ ∅ ∅ bOther ∧ slotCost bOther < 10 := by
      simp only [slotInfluenceScore, hinsO, R, Φ, slotCost, Finset.card_empty,
        Finset.card_singleton, Nat.cast_zero, Nat.cast_one]
      norm_num
    rw [ablsSingleAdv_step_slot hcond2 (argMaxFinset_singleton _ _) hH2 hcmp2 hacc2, hinsO,
      Finset.erase_singleton]
    have hstop2 : ¬ (Φ {bOther} ∅ < 1 ∧ (∅ : Finset (Fin 2)).Nonempty ∧
        (Finset.univ : Finset (Fin 1)).Nonempty ∧ (0 : ℝ) < 10 - slotCost bOther) := by
      intro h; simp [Φ] at h
    rw [ablsSingleAdv_stop_cond hstop2]
    simp only [slotCost]
    norm_num
  have hInf_reg : totalBisetRegret R (ablsInfluence R Φ slotCost seedCost adv 0) = 18 := by
    let σ := advOrder adv
    have hne : σ 0 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
    have hsum : totalBisetRegret R (ablsInfluence R Φ slotCost seedCost adv 0) =
        R ((ablsInfluence R Φ slotCost seedCost adv 0).slots (σ 0))
          ((ablsInfluence R Φ slotCost seedCost adv 0).seeds (σ 0)) +
        R ((ablsInfluence R Φ slotCost seedCost adv 0).slots (σ 1))
          ((ablsInfluence R Φ slotCost seedCost adv 0).seeds (σ 1)) := by
      rw [totalBisetRegret, ← Equiv.sum_comp σ, Fin.sum_univ_two]
    rw [hsum]
    have hEval : ∀ i : Fin 2,
        (ablsInfluence R Φ slotCost seedCost adv 0).slots i =
          (if i = σ 1 then {bOther} else if i = σ 0 then {bStar} else ∅) ∧
        (ablsInfluence R Φ slotCost seedCost adv 0).seeds i = ∅ := by
      intro i
      simp only [ablsInfluence, abls, ablsOuter, adv, hSingle1, hSingle2, σ, ite_self]
      exact ⟨rfl, trivial⟩
    have h0 := hEval (σ 0)
    have h1 := hEval (σ 1)
    have h0s : (ablsInfluence R Φ slotCost seedCost adv 0).slots (σ 0) = {bStar} := by
      rw [h0.1]; simp [hne]
    have h1s : (ablsInfluence R Φ slotCost seedCost adv 0).slots (σ 1) = {bOther} := by
      rw [h1.1]; simp
    rw [h0s, h0.2, h1s, h1.2]
    simp [R]
    norm_num
  have hCostEq : ablsCost R Φ slotCost seedCost adv 0 =
      ablsInfluence R Φ slotCost seedCost adv 0 := by
    unfold ablsCost ablsInfluence
    rw [hScoreEq.1, hScoreEq.2]
  refine ⟨R, Φ, slotCost, seedCost, adv, Lstar,
    hnn, hanti, hab, fun _ ↦ by simp [Φ], fun _ ↦ by simp [Φ],
    fun _ ↦ by norm_num [slotCost], fun _ ↦ by norm_num [seedCost],
    hLstar_feas, hLstar_bud, ?_, ?_⟩
  · intro hle
    rw [hInf_reg, hLstar_reg] at hle
    linarith
  · intro hle
    rw [hCostEq, hInf_reg, hLstar_reg] at hle
    linarith

end ABLSRefutation

end Papers.arxiv_2510_09084

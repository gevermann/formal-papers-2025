module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Gourvès, Michael Lampis, Nikolaos
   Melissinos, Aris Pagourtzis, "Satisfactory Budget Division", arXiv:2502.00484,
   https://arxiv.org/abs/2502.00484. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00484.ComputationalModel
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Foundations.Data.Nat.BinarySize
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.2 (Part 1): Residual Demands, Greedy Alternating Partition, and Branching Operators

This module formalizes **Observation 2**, **Observation 3**, and the computable rational branching
operators and potential-function foundations for **Theorem 5** in Section 4.2
(`techreport.tex:860-1000`) of Gourvès, Lampis, Melissinos, and Pagourtzis, *Satisfactory Budget
Division* (`arXiv:2502.00484`).

## Main definitions

* `residualBudget`, `residualDemand` — residual budget `b_r(x) = 1 - ∑_j x_j` and residual demand
  `d_r(i, j, x) = max (d^i_j - x_j, 0)` (`techreport.tex:877-888`).
* `splitAlternating`, `greedyResidualPartition`, `IsGoodResidualPartition` — the sorted alternating
  partition of agent `i`'s unsatisfied projects and its `b_r(x) / 4`-balancedness predicate
  (`techreport.tex:930-936`).
* `BranchFrame`, `BranchState`, `ratGreedyPart`, `raiseOnSet`, `expProject`, `forceAllExceptExp`,
  `expChildAlloc`, `maxInputDen`, `branchStepBound`, `FrameWF`, `FrameSolvable`, `framePot`,
  `stackPot` — branching state, subproblem transitions, and potential function for Theorem 5.

## Main results

* `sum_residualDemand_ge_residualBudget` — **Observation 2** (`\label{obs:3}`,
  `techreport.tex:894-901`): for every tight instance, agent `i`, and initial vector `x`,
  `∑_j d_r(i, j, x) ≥ b_r(x)`.
* `existsUnique_expensive_of_not_goodResidualPartition` — **Observation 3**
  (`\label{obser_proc_fails}`, `techreport.tex:948-963`): if the greedy alternating procedure fails
  to produce a good partition for agent `i`, there exists a unique project `j` with
  `d_r(i, j, x) > b_r(x) / 2`.
* `rat_sub_ge_inv_sq`, `raiseOnSet_props`, `forceAllExceptExp_props`,
  `computableInPolyTime_ratGreedyPart`, `computableInPolyTime_expProject`,
  `computableInPolyTime_forceAllExceptExp`, `computableInPolyTime_maxInputDen` — algebraic and
  certified polynomial-time lemmas powering the Theorem 5 branching decision procedure.
-/

public section

namespace Papers.arxiv_2502_00484

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open Cslib.Complexity
open scoped BigOperators

/-! ### Observation 2 (`techreport.tex:877-902`) -/

/-- Residual budget `b_r(x) = 1 - ∑_{j ∈ [m]} x_j` remaining above a base vector `x`
(`techreport.tex:877-879`). -/
noncomputable def residualBudget {m : ℕ} (x : Fin m → ℝ) : ℝ :=
  1 - totalBudget x

/-- Residual demand `d_r(i, j, x) = max(d^i_j - x_j, 0)` of agent `i` on project `j` relative to a
base vector `x` (`techreport.tex:884-886`). -/
noncomputable def residualDemand {n m : ℕ} (I : BudgetDivisionInstance n m)
    (i : Fin n) (j : Fin m) (x : Fin m → ℝ) : ℝ :=
  max (I.demand i j - x j) 0

/-- **Observation 2** (`\label{obs:3}`, `techreport.tex:894-901`): in any tight budget-division
instance (`∑_j d^i_j = 1`), for every agent `i` and every initial vector `x`,
`∑_{j ∈ [m]} d_r(i, j, x) ≥ b_r(x)`. -/
theorem sum_residualDemand_ge_residualBudget {n m : ℕ} {I : BudgetDivisionInstance n m}
    (htight : I.IsTight) (i : Fin n) (x : Fin m → ℝ) :
    residualBudget x ≤ ∑ j : Fin m, residualDemand I i j x := by
  calc
    residualBudget x = (∑ j : Fin m, I.demand i j) - (∑ j : Fin m, x j) := by
      rw [residualBudget, htight i, totalBudget_eq_sum]
    _ = ∑ j : Fin m, (I.demand i j - x j) := (Finset.sum_sub_distrib _ _).symm
    _ ≤ ∑ j : Fin m, residualDemand I i j x :=
      Finset.sum_le_sum fun j _ => le_max_left _ _

/-- Polymorphic list form of Observation 2 over any linearly ordered commutative ring (applied to
`ℚ` in Theorem 5). -/
theorem list_sum_residual_ge {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {m : ℕ} {d x : List K} (hd_len : d.length = m) (hd_sum : d.sum = 1) (hx_len : x.length = m) :
    1 - x.sum ≤ ((List.range m).map fun j => max (d.getD j 0 - x.getD j 0) 0).sum := by
  have hsum_getD : ∀ (l : List K), l.length = m →
      ((List.range m).map fun j => l.getD j 0).sum = l.sum := by
    intro l hl
    have heq : ((List.range m).map fun j => l.getD j 0) = l :=
      List.ext_getElem (by simp [hl]) fun j _ hj2 => by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2]
    rw [heq]
  have hsub : ∀ r : ℕ,
      ((List.range r).map fun j => d.getD j 0).sum -
        ((List.range r).map fun j => x.getD j 0).sum ≤
      ((List.range r).map fun j => max (d.getD j 0 - x.getD j 0) 0).sum := by
    intro r; induction r with
    | zero => simp
    | succ s ih =>
      simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton]
      have hm := le_max_left (d.getD s 0 - x.getD s 0) 0
      linarith
  have h := hsub m
  rw [hsum_getD d hd_len, hsum_getD x hx_len, hd_sum] at h
  exact h

/-! ### Alternating sorted partition & Observation 3 (`techreport.tex:930-964`) -/

/-- Recursive alternating split of a list into even-indexed and odd-indexed elements. -/
def splitAlternating {α : Type*} : List α → List α × List α
  | [] => ([], [])
  | [a] => ([a], [])
  | a :: b :: tl =>
    let p := splitAlternating tl
    (a :: p.1, b :: p.2)

/-- Unary parity test deciding whether `k` is even. -/
@[expose] def isEvenUnary (k : ℕ) : Bool :=
  ((List.range (k + 1)).filter fun t => 2 * t == k).length == 1

private lemma isEvenUnary_eq (k : ℕ) : isEvenUnary k = decide (k % 2 = 0) := by
  unfold isEvenUnary
  by_cases hk : k % 2 = 0
  · have hfilt : ((List.range (k + 1)).filter fun t => 2 * t == k) = [k / 2] := by
      have haux : ∀ r : ℕ, k / 2 < r →
          ((List.range r).filter fun t => 2 * t == k) = [k / 2] := by
        intro r hr; induction r with
        | zero => omega
        | succ s ih =>
          rw [List.range_succ, List.filter_append]
          by_cases hlt : k / 2 < s
          · rw [ih hlt]
            have hne : (2 * s == k) = false := beq_eq_false_iff_ne.mpr (by omega)
            simp [hne]
          · have heq : s = k / 2 := by omega
            subst heq
            have hnil : ((List.range (k / 2)).filter fun t => 2 * t == k) = [] :=
              List.filter_eq_nil_iff.mpr fun t ht => by
                have := List.mem_range.mp ht; simp; omega
            have htrue : (2 * (k / 2) == k) = true := beq_iff_eq.mpr (by omega)
            simp [hnil, htrue]
      exact haux (k + 1) (by omega)
    simp [hfilt, hk]
  · have hnil : ((List.range (k + 1)).filter fun t => 2 * t == k) = [] :=
      List.filter_eq_nil_iff.mpr fun t _ => by simp; omega
    simp [hnil, hk]

private lemma splitAlternating_eq_zipIdx {α : Type*} (l : List α) :
    splitAlternating l =
      (((l.zipIdx.filter fun p => isEvenUnary p.2).map Prod.fst),
       ((l.zipIdx.filter fun p => !isEvenUnary p.2).map Prod.fst)) := by
  have hshift : ∀ (xs : List α) (s : ℕ),
      (((xs.zipIdx (s + 2)).filter fun p => isEvenUnary p.2).map Prod.fst =
        ((xs.zipIdx s).filter fun p => isEvenUnary p.2).map Prod.fst) ∧
      (((xs.zipIdx (s + 2)).filter fun p => !isEvenUnary p.2).map Prod.fst =
        ((xs.zipIdx s).filter fun p => !isEvenUnary p.2).map Prod.fst) := by
    intro xs
    induction xs with
    | nil => intro _; simp
    | cons a xs ih =>
      intro s
      obtain ⟨h1, h2⟩ := ih (s + 1)
      have hev : isEvenUnary (s + 2) = isEvenUnary s := by
        simp only [isEvenUnary_eq, decide_eq_decide]; omega
      simp only [List.zipIdx_cons, List.filter_cons, hev]
      constructor <;> (split_ifs <;> simp [show s + 2 + 1 = s + 1 + 2 by omega, h1, h2])
  match l with
  | [] => simp [splitAlternating]
  | [a] => simp [splitAlternating, isEvenUnary_eq]
  | a :: b :: tl =>
    have ih := splitAlternating_eq_zipIdx tl
    obtain ⟨hs1, hs2⟩ := hshift tl 0
    simp only [splitAlternating, List.zipIdx_cons, List.filter_cons,
      show isEvenUnary 0 = true by simp [isEvenUnary_eq],
      show isEvenUnary 1 = false by simp [isEvenUnary_eq],
      ↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false, List.map_cons,
      show (0 : ℕ) + 1 + 1 = 0 + 2 from rfl, hs1, hs2]
    rw [ih]

theorem splitAlternating_perm {α : Type*} :
    ∀ l : List α, ((splitAlternating l).1 ++ (splitAlternating l).2).Perm l
  | [] => by simp [splitAlternating]
  | [a] => by simp [splitAlternating]
  | a :: b :: tl => by
    have ih := splitAlternating_perm tl
    simp only [splitAlternating, List.cons_append]
    have hmid : ((splitAlternating tl).1 ++ b :: (splitAlternating tl).2).Perm
        (b :: ((splitAlternating tl).1 ++ (splitAlternating tl).2)) :=
      List.perm_middle
    exact (hmid.trans (ih.cons b)).cons a

private lemma splitAlternating_sum_bounds {α K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (w : α → K) :
    ∀ (l : List α),
      l.Pairwise (fun a b => w b ≤ w a) →
      (∀ a ∈ l, 0 ≤ w a) →
      (((splitAlternating l).1.map w).sum + ((splitAlternating l).2.map w).sum = (l.map w).sum) ∧
      (((splitAlternating l).2.map w).sum ≤ ((splitAlternating l).1.map w).sum) ∧
      (∀ B : K, 0 ≤ B → (∀ a ∈ l, w a ≤ B) →
        ((splitAlternating l).1.map w).sum - B ≤ ((splitAlternating l).2.map w).sum)
  | [], _, _ => by
    refine ⟨by simp [splitAlternating], by simp [splitAlternating], fun B hB _ => ?_⟩
    simp only [splitAlternating, List.map_nil, List.sum_nil]; linarith
  | [a], _, hnn => by
    refine ⟨by simp [splitAlternating],
      by simpa [splitAlternating] using hnn a List.mem_cons_self, fun B _ hle => ?_⟩
    have ha := hle a List.mem_cons_self
    simp only [splitAlternating, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    linarith
  | a :: b :: tl, hpw, hnn => by
    rw [List.pairwise_cons] at hpw
    obtain ⟨ha_ge, hpw_b⟩ := hpw
    rw [List.pairwise_cons] at hpw_b
    obtain ⟨hb_ge, hpw_tl⟩ := hpw_b
    have hnn_tl : ∀ u ∈ tl, 0 ≤ w u :=
      fun u hu => hnn u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))
    obtain ⟨hsum, hge, hdiff⟩ := splitAlternating_sum_bounds w tl hpw_tl hnn_tl
    have hab : w b ≤ w a := ha_ge b List.mem_cons_self
    have hwb : 0 ≤ w b := hnn b (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [splitAlternating, List.map_cons, List.sum_cons]
    refine ⟨by linarith, by linarith, fun B _ hle => ?_⟩
    have haB : w a ≤ B := hle a List.mem_cons_self
    rcases tl with _ | ⟨c, tl'⟩
    · simp only [splitAlternating, List.map_nil, List.sum_nil]; linarith
    · have hbc : w c ≤ w b := hb_ge c List.mem_cons_self
      have hwc : 0 ≤ w c := hnn_tl c List.mem_cons_self
      have hc_top : ∀ u ∈ c :: tl', w u ≤ w c := by
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hut
        · exact le_rfl
        · exact (List.pairwise_cons.mp hpw_tl).1 u hut
      have htl_diff := hdiff (w c) hwc hc_top
      linarith

/-- Polymorphic Observation 3 over any linearly ordered field `K` (instantiated at `K = ℝ` for
Observation 3 and at `K = ℚ` for Theorem 5). -/
theorem existsUnique_expensive_of_not_good_generic {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {m : ℕ} (res : ℕ → K) (br : K)
    (hres_nn : ∀ j < m, 0 ≤ res j) (hbr_nn : 0 ≤ br)
    (hsum_ge : br ≤ ((List.range m).map res).sum)
    (hnot_good :
      let unsat := (List.range m).filter fun j => decide (0 < res j)
      let sorted := unsat.mergeSort fun j₁ j₂ => decide (res j₂ ≤ res j₁)
      let p := splitAlternating sorted
      ¬ (br / 4 ≤ (p.1.map res).sum ∧ br / 4 ≤ (p.2.map res).sum)) :
    ∃! j : ℕ, j < m ∧ br / 2 < res j := by
  set unsat := (List.range m).filter fun j => decide (0 < res j)
  set sorted := unsat.mergeSort fun j₁ j₂ => decide (res j₂ ≤ res j₁)
  set p := splitAlternating sorted
  have hsum_nonneg_list : ∀ l : List ℕ, (∀ j ∈ l, j < m) → 0 ≤ (l.map res).sum := fun l hl =>
    List.sum_nonneg fun v hv => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv; exact hres_nn j (hl j hj)
  have hperm_s : sorted.Perm unsat := List.mergeSort_perm unsat _
  have hsorted_lt : ∀ j ∈ sorted, j < m := fun j hj =>
    List.mem_range.mp (List.mem_of_mem_filter (hperm_s.mem_iff.mp hj))
  have hperm_p : (p.1 ++ p.2).Perm sorted := splitAlternating_perm sorted
  have hp1_lt : ∀ j ∈ p.1, j < m :=
    fun j hj => hsorted_lt j (hperm_p.mem_iff.mp (List.mem_append_left _ hj))
  have hp2_lt : ∀ j ∈ p.2, j < m :=
    fun j hj => hsorted_lt j (hperm_p.mem_iff.mp (List.mem_append_right _ hj))
  have hbr_pos : 0 < br := by
    rcases eq_or_lt_of_le hbr_nn with rfl | hpos
    · exfalso; refine hnot_good ⟨?_, ?_⟩
      · simpa using hsum_nonneg_list p.1 hp1_lt
      · simpa using hsum_nonneg_list p.2 hp2_lt
    · exact hpos
  have hpw : sorted.Pairwise (fun a b => res b ≤ res a) := by
    have htr : IsTrans ℕ (fun j₁ j₂ : ℕ => res j₂ ≤ res j₁) :=
      ⟨fun _ _ _ hab hbc => hbc.trans hab⟩
    have htot : Std.Total (fun j₁ j₂ : ℕ => res j₂ ≤ res j₁) :=
      ⟨fun a b => le_total (res b) (res a)⟩
    exact List.pairwise_mergeSort' (r := fun j₁ j₂ : ℕ => res j₂ ≤ res j₁) unsat
  have hsorted_sum : (sorted.map res).sum = ((List.range m).map res).sum := by
    rw [(hperm_s.map res).sum_eq]
    have haux : ∀ r : ℕ, (∀ j < r, 0 ≤ res j) →
        (((List.range r).filter fun j => decide (0 < res j)).map res).sum =
          ((List.range r).map res).sum := by
      intro r hr; induction r with
      | zero => simp
      | succ s ih =>
        rw [List.range_succ, List.filter_append, List.map_append, List.sum_append,
          ih (fun j hj => hr j (by omega)), List.map_append, List.sum_append]
        by_cases hs : 0 < res s
        · simp [hs]
        · have h0 : res s = 0 := le_antisymm (not_lt.mp hs) (hr s (by omega))
          simp [h0]
    exact haux m hres_nn
  have hat_most_one : ∀ j₁ j₂ : ℕ,
      (j₁ < m ∧ br / 2 < res j₁) → (j₂ < m ∧ br / 2 < res j₂) → j₁ = j₂ := by
    intro j₁ j₂ ⟨h1m, h1e⟩ ⟨h2m, h2e⟩
    by_contra hne
    have hm1 : j₁ ∈ sorted :=
      hperm_s.mem_iff.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr h1m,
        decide_eq_true (by linarith)⟩)
    have hm2 : j₂ ∈ sorted :=
      hperm_s.mem_iff.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr h2m,
        decide_eq_true (by linarith)⟩)
    rcases hs_eq : sorted with _ | ⟨a, _ | ⟨b, tl⟩⟩
    · simp [hs_eq] at hm1
    · rw [hs_eq, List.mem_singleton] at hm1 hm2; exact hne (hm1.trans hm2.symm)
    · rw [hs_eq] at hpw hm1 hm2
      have hab : res b ≤ res a := (List.pairwise_cons.mp hpw).1 b List.mem_cons_self
      have hpw_b := (List.pairwise_cons.mp hpw).2
      have hb_big : br / 2 < res b := by
        have htail : j₁ ∈ b :: tl ∨ j₂ ∈ b :: tl := by
          rcases List.mem_cons.mp hm1 with rfl | ht1
          · rcases List.mem_cons.mp hm2 with rfl | ht2
            · exact absurd rfl hne
            · exact Or.inr ht2
          · exact Or.inl ht1
        have hge_b : ∀ u ∈ b :: tl, res u ≤ res b := fun u hu => by
          rcases List.mem_cons.mp hu with rfl | hut
          · exact le_rfl
          · exact (List.pairwise_cons.mp hpw_b).1 u hut
        rcases htail with ht1 | ht2
        · exact h1e.trans_le (hge_b j₁ ht1)
        · exact h2e.trans_le (hge_b j₂ ht2)
      have ha_mem : a ∈ p.1 := by simp [p, hs_eq, splitAlternating]
      have hb_mem : b ∈ p.2 := by simp [p, hs_eq, splitAlternating]
      have hs1_ge : res a ≤ (p.1.map res).sum :=
        List.single_le_sum (fun v hv => by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv; exact hres_nn j (hp1_lt j hj))
          (res a) (List.mem_map_of_mem ha_mem)
      have hs2_ge : res b ≤ (p.2.map res).sum :=
        List.single_le_sum (fun v hv => by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv; exact hres_nn j (hp2_lt j hj))
          (res b) (List.mem_map_of_mem hb_mem)
      exact hnot_good ⟨by linarith, by linarith⟩
  have hat_least_one : ∃ j : ℕ, j < m ∧ br / 2 < res j := by
    by_contra hnone
    push Not at hnone
    obtain ⟨hsum_p, h2_le_1, hdiff⟩ :=
      splitAlternating_sum_bounds res sorted hpw (fun j hj => hres_nn j (hsorted_lt j hj))
    have hdiff_b := hdiff (br / 2) (by linarith) (fun j hj => hnone j (hsorted_lt j hj))
    rw [hsorted_sum] at hsum_p
    exact hnot_good ⟨by linarith, by linarith⟩
  obtain ⟨j, hj⟩ := hat_least_one
  exact ⟨j, hj, fun j' hj' => hat_most_one j' j hj' hj⟩

/-- Sorted alternating greedy partition `(J₁, J₂)` of the unsatisfied projects
`{j : Fin m | x_j < d^i_j}` of agent `i` in non-increasing order of `residualDemand I i j x`
(`techreport.tex:930-935`). -/
noncomputable def greedyResidualPartition {n m : ℕ} (I : BudgetDivisionInstance n m)
    (i : Fin n) (x : Fin m → ℝ) : List (Fin m) × List (Fin m) := by
  classical
  exact
    let res (t : ℕ) : ℝ := if ht : t < m then residualDemand I i ⟨t, ht⟩ x else 0
    let unsat := (List.range m).filter fun t => decide (0 < res t)
    let sorted := unsat.mergeSort fun t₁ t₂ => decide (res t₂ ≤ res t₁)
    let p := splitAlternating sorted
    let toFin : List ℕ → List (Fin m) := List.filterMap fun t =>
      if ht : t < m then some ⟨t, ht⟩ else none
    (toFin p.1, toFin p.2)

/-- A partition `(J₁, J₂)` is *good* (`techreport.tex:933-936`) if both halves have total residual
demand at least `b_r(x) / 4`. -/
noncomputable def IsGoodResidualPartition {n m : ℕ} (I : BudgetDivisionInstance n m)
    (i : Fin n) (x : Fin m → ℝ) (P : List (Fin m) × List (Fin m)) : Prop :=
  residualBudget x / 4 ≤ (P.1.map fun j => residualDemand I i j x).sum ∧
  residualBudget x / 4 ≤ (P.2.map fun j => residualDemand I i j x).sum

/-- **Observation 3** (`\label{obser_proc_fails}`, `techreport.tex:948-963`): in any tight
instance, for any agent `i` and any initial vector `x` with `totalBudget x ≤ 1`, if the greedy
alternating partition `greedyResidualPartition I i x` fails to be good, then there exists a unique
project `j : Fin m` with `d_r(i, j, x) > b_r(x) / 2`. -/
theorem existsUnique_expensive_of_not_goodResidualPartition {n m : ℕ}
    {I : BudgetDivisionInstance n m} (htight : I.IsTight) (i : Fin n) {x : Fin m → ℝ}
    (hx : totalBudget x ≤ 1)
    (hnot_good : ¬ IsGoodResidualPartition I i x (greedyResidualPartition I i x)) :
    ∃! j : Fin m, residualBudget x / 2 < residualDemand I i j x := by
  let _ := Classical.decPred (fun r : ℝ => 0 < r)
  let _ := Classical.decRel (fun a b : ℝ => a ≤ b)
  let res (t : ℕ) : ℝ := if ht : t < m then residualDemand I i ⟨t, ht⟩ x else 0
  have hres_nn : ∀ t < m, 0 ≤ res t := fun t ht => by
    simp [res, dite_eq_left ht, residualDemand]
  have hbr_nn : 0 ≤ residualBudget x := by simp [residualBudget]; linarith
  have hsum_eq : ((List.range m).map res).sum = ∑ j : Fin m, residualDemand I i j x := by
    have haux : ∀ r : ℕ, ((List.range r).map res).sum = ∑ t ∈ Finset.range r, res t := by
      intro r; induction r with
      | zero => simp
      | succ s ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
    rw [haux m, ← Fin.sum_univ_eq_sum_range res]
    exact Finset.sum_congr rfl fun j _ => dite_eq_left j.isLt
  have hsum_ge : residualBudget x ≤ ((List.range m).map res).sum := by
    rw [hsum_eq]; exact sum_residualDemand_ge_residualBudget htight i x
  have htoFin_sum : ∀ l : List ℕ, (∀ t ∈ l, t < m) →
      ((l.filterMap fun t => if ht : t < m then some (⟨t, ht⟩ : Fin m) else none).map
        (fun j => residualDemand I i j x)).sum = (l.map res).sum := by
    intro l hl; induction l with
    | nil => simp
    | cons t ts ih =>
      have htl : t < m := hl t List.mem_cons_self
      simp [dite_eq_left htl, res, ih fun u hu => hl u (List.mem_cons_of_mem _ hu)]
  let unsat := (List.range m).filter fun t => decide (0 < res t)
  let sorted := unsat.mergeSort fun t₁ t₂ => decide (res t₂ ≤ res t₁)
  let p := splitAlternating sorted
  have hnot_nat :
      ¬ (residualBudget x / 4 ≤ (p.1.map res).sum ∧
         residualBudget x / 4 ≤ (p.2.map res).sum) := by
    intro hgood
    apply hnot_good
    have hperm_s : sorted.Perm unsat := List.mergeSort_perm unsat _
    have hperm_p := splitAlternating_perm sorted
    have hlt1 : ∀ t ∈ p.1, t < m := fun t ht =>
      List.mem_range.mp (List.mem_of_mem_filter
        (hperm_s.mem_iff.mp (hperm_p.mem_iff.mp (List.mem_append_left _ ht))))
    have hlt2 : ∀ t ∈ p.2, t < m := fun t ht =>
      List.mem_range.mp (List.mem_of_mem_filter
        (hperm_s.mem_iff.mp (hperm_p.mem_iff.mp (List.mem_append_right _ ht))))
    have hg1 : ((greedyResidualPartition I i x).1.map fun j => residualDemand I i j x).sum =
        (p.1.map res).sum := by
      dsimp [greedyResidualPartition, p, sorted, unsat, res]
      exact htoFin_sum _ hlt1
    have hg2 : ((greedyResidualPartition I i x).2.map fun j => residualDemand I i j x).sum =
        (p.2.map res).sum := by
      dsimp [greedyResidualPartition, p, sorted, unsat, res]
      exact htoFin_sum _ hlt2
    exact ⟨hg1 ▸ hgood.1, hg2 ▸ hgood.2⟩
  obtain ⟨t, ⟨htm, hte⟩, huniq⟩ :=
    existsUnique_expensive_of_not_good_generic res (residualBudget x) hres_nn hbr_nn hsum_ge
      hnot_nat
  refine ⟨⟨t, htm⟩, by simpa [res, dite_eq_left htm] using hte, fun j hj => ?_⟩
  exact Fin.ext (huniq j.val ⟨j.isLt, by simpa [res, dite_eq_left j.isLt] using hj⟩)

/-! ### Branching subproblem operators and structural invariants for Theorem 5 -/

/-- One subproblem `(S, x)` in the explicit recursion stack of Theorem 5: `S` is the list of
remaining agent indices and `x` is the current dominating base allocation of length `m`. -/
abbrev BranchFrame : Type := List ℕ × List ℚ

/-- Explicit stack machine state `(found, stack)` for the Theorem 5 branching search. -/
abbrev BranchState : Type := Bool × List BranchFrame

/-- Bitstring encoding of a single `BranchFrame`. -/
@[expose] def encBranchFrame : BranchFrame ↪ List Bool :=
  encPair (encList encUnary) (encList encRat)

/-- Bitstring encoding of a `BranchState`. -/
@[expose] def encBranchState : BranchState ↪ List Bool :=
  encPair encBool (encList encBranchFrame)

/-- Rational residual demand `max(d^i_j - x_j, 0)` on instance `I`. -/
@[expose] def ratResDem (I : RatBudgetInstance) (x : List ℚ) (i j : ℕ) : ℚ :=
  max ((I.demands.getD i []).getD j 0 - x.getD j 0) 0

/-- List of project indices `j < m` on which agent `i` is not yet locally satisfied by `x`. -/
@[expose] def unsatList (I : RatBudgetInstance) (x : List ℚ) (i : ℕ) : List ℕ :=
  (List.range I.numProjects).filter fun j => decide (x.getD j 0 < (I.demands.getD i []).getD j 0)

/-- Computable greedy alternating partition of `unsatList I x i` sorted by non-increasing rational
residual demand (`techreport.tex:930-935`). -/
@[expose] def ratGreedyPart (I : RatBudgetInstance) (x : List ℚ) (i : ℕ) : List ℕ × List ℕ :=
  let sorted := (unsatList I x i).mergeSort fun j₁ j₂ =>
    decide (ratResDem I x i j₂ ≤ ratResDem I x i j₁)
  (((sorted.zipIdx.filter fun p => isEvenUnary p.2).map Prod.fst),
   ((sorted.zipIdx.filter fun p => !isEvenUnary p.2).map Prod.fst))

theorem ratGreedyPart_eq_splitAlt (I : RatBudgetInstance) (x : List ℚ) (i : ℕ) :
    ratGreedyPart I x i =
      splitAlternating ((unsatList I x i).mergeSort fun j₁ j₂ =>
        decide (ratResDem I x i j₂ ≤ ratResDem I x i j₁)) :=
  (splitAlternating_eq_zipIdx _).symm

/-- Boolean check whether `ratGreedyPart I x i` has residual weight at least `br / 4` on both
parts (`techreport.tex:933-936`). -/
@[expose] def ratIsGoodPart (I : RatBudgetInstance) (x : List ℚ) (br : ℚ) (i : ℕ) : Bool :=
  let p := ratGreedyPart I x i
  decide (br / 4 ≤ (p.1.map (ratResDem I x i)).sum) &&
  decide (br / 4 ≤ (p.2.map (ratResDem I x i)).sum)

/-- Raise base vector `x` to match agent `i`'s demands on all projects `j ∈ J`
(`techreport.tex:937-942`). -/
@[expose] def raiseOnSet (I : RatBudgetInstance) (x : List ℚ) (i : ℕ) (J : List ℕ) : List ℚ :=
  (List.range I.numProjects).map fun j =>
    if J.any (· == j) then (I.demands.getD i []).getD j 0 else x.getD j 0

/-- Unique expensive project `j < m` of agent `i` with residual demand strictly above `br / 2`
(`techreport.tex:948-963`), defaulting to `0`. -/
@[expose] def expProject (I : RatBudgetInstance) (x : List ℚ) (br : ℚ) (i : ℕ) : ℕ :=
  ((List.range I.numProjects).find? fun j => decide (br / 2 < ratResDem I x i j)).getD 0

/-- Fold-free maximum of `init :: vals` (polytime via `findWithInput` + `allWithInput`). -/
@[expose] def ratListMaxInit (init : ℚ) (vals : List ℚ) : ℚ :=
  let cs := init :: vals
  (cs.find? fun a => cs.all fun b => decide (b ≤ a)).getD init

/-- Fold-free minimum of `vals` with fallback `0` (polytime via `findWithInput` +
`allWithInput`). -/
@[expose] def ratListMin0 (vals : List ℚ) : ℚ :=
  (vals.find? fun a => vals.all fun b => decide (a ≤ b)).getD 0

private lemma exists_max_list : ∀ {l : List ℚ}, l ≠ [] → ∃ m ∈ l, ∀ y ∈ l, y ≤ m
  | [], h => absurd rfl h
  | [a], _ => ⟨a, List.mem_cons_self, fun y hy => by rw [List.mem_singleton.mp hy]⟩
  | a :: b :: tl, _ => by
    obtain ⟨m, hm, hle⟩ := exists_max_list (List.cons_ne_nil b tl)
    rcases le_total a m with ham | hma
    · refine ⟨m, List.mem_cons_of_mem _ hm, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hyt
      · exact ham
      · exact hle y hyt
    · refine ⟨a, List.mem_cons_self, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hyt
      · exact le_rfl
      · exact (hle y hyt).trans hma

private lemma exists_min_list : ∀ {l : List ℚ}, l ≠ [] → ∃ m ∈ l, ∀ y ∈ l, m ≤ y
  | [], h => absurd rfl h
  | [a], _ => ⟨a, List.mem_cons_self, fun y hy => by rw [List.mem_singleton.mp hy]⟩
  | a :: b :: tl, _ => by
    obtain ⟨m, hm, hle⟩ := exists_min_list (List.cons_ne_nil b tl)
    rcases le_total a m with ham | hma
    · refine ⟨a, List.mem_cons_self, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hyt
      · exact le_rfl
      · exact ham.trans (hle y hyt)
    · refine ⟨m, List.mem_cons_of_mem _ hm, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hyt
      · exact hma
      · exact hle y hyt

theorem ratListMaxInit_spec (init : ℚ) (vals : List ℚ) :
    ratListMaxInit init vals ∈ init :: vals ∧
    init ≤ ratListMaxInit init vals ∧
    ∀ v ∈ vals, v ≤ ratListMaxInit init vals := by
  unfold ratListMaxInit
  dsimp only
  obtain ⟨m, hm, hle⟩ := exists_max_list (List.cons_ne_nil init vals)
  have hok : (init :: vals).all (fun b => decide (b ≤ m)) = true :=
    List.all_eq_true.mpr fun b hb => decide_eq_true (hle b hb)
  cases hf : (init :: vals).find? (fun a => (init :: vals).all fun b => decide (b ≤ a)) with
  | none => exact absurd hok (by simp [(List.find?_eq_none.mp hf) m hm])
  | some q =>
    simp only [Option.getD_some]
    have hall := List.find?_some hf
    rw [List.all_eq_true] at hall
    exact ⟨List.mem_of_find?_eq_some hf,
      of_decide_eq_true (hall init List.mem_cons_self),
      fun v hv => of_decide_eq_true (hall v (List.mem_cons_of_mem _ hv))⟩

theorem ratListMin0_spec {vals : List ℚ} (hne : vals ≠ []) :
    ratListMin0 vals ∈ vals ∧ ∀ v ∈ vals, ratListMin0 vals ≤ v := by
  unfold ratListMin0
  obtain ⟨m, hm, hle⟩ := exists_min_list hne
  have hok : vals.all (fun b => decide (m ≤ b)) = true :=
    List.all_eq_true.mpr fun b hb => decide_eq_true (hle b hb)
  cases hf : vals.find? (fun a => vals.all fun b => decide (a ≤ b)) with
  | none => exact absurd hok (by simp [(List.find?_eq_none.mp hf) m hm])
  | some q =>
    simp only [Option.getD_some]
    have hall := List.find?_some hf
    rw [List.all_eq_true] at hall
    exact ⟨List.mem_of_find?_eq_some hf, fun v hv => of_decide_eq_true (hall v hv)⟩

/-- Raise `x` on every project `r` to satisfy all demands of `agents` except each agent's own
expensive project (`techreport.tex:970-976`). -/
@[expose] def forceAllExceptExp (I : RatBudgetInstance) (x : List ℚ) (br : ℚ)
    (agents : List ℕ) : List ℚ :=
  (List.range I.numProjects).map fun r =>
    ratListMaxInit (x.getD r 0)
      ((agents.filter fun i => !(expProject I x br i == r)).map fun i =>
        (I.demands.getD i []).getD r 0)

/-- Case-(ii) child allocation for expensive project `j` (`techreport.tex:972-980`): satisfies all
agents in `S'` with `expProject ≠ j` outside their own expensive project, and also satisfies the
least expensive demand on project `j` among `Sj = {i ∈ S' | expProject i = j}`. -/
@[expose] def expChildAlloc (I : RatBudgetInstance) (x : List ℚ) (br : ℚ)
    (S' : List ℕ) (j : ℕ) : List ℚ :=
  let Sj := S'.filter fun i => expProject I x br i == j
  let others := S'.filter fun i => !(expProject I x br i == j)
  let base := forceAllExceptExp I x br others
  let minExp := ratListMin0 (Sj.map fun i => (I.demands.getD i []).getD j 0)
  (List.range I.numProjects).map fun r =>
    if r == j then ratListMaxInit (base.getD j 0) [minExp] else base.getD r 0

/-- Maximum denominator `Q ≥ 1` among all rational demand entries of `I`. -/
@[expose] def maxInputDen (I : RatBudgetInstance) : ℕ :=
  (I.demands.flatMap fun row => row.map Rat.den).foldl max 1

/-- Potential-function step bound `10 · n · Q^6` for `decideTightAllButOne`. -/
@[expose] def branchStepBound (I : RatBudgetInstance) : ℕ :=
  10 * I.demands.length * maxInputDen I ^ 6

theorem maxInputDen_pos (I : RatBudgetInstance) : 1 ≤ maxInputDen I := by
  unfold maxInputDen
  have haux : ∀ (l : List ℕ) (a : ℕ), a ≤ l.foldl max a := by
    intro l; induction l with
    | nil => intro a; exact le_rfl
    | cons x xs ih => intro a; exact (le_max_left a x).trans (ih (max a x))
  exact haux _ 1

theorem den_le_maxInputDen {I : RatBudgetInstance} {q : ℚ}
    (hq : q = 0 ∨ ∃ row ∈ I.demands, q ∈ row) :
    q.den ≤ maxInputDen I := by
  rcases hq with rfl | ⟨row, hrow, hqr⟩
  · simpa using maxInputDen_pos I
  · unfold maxInputDen
    have hmem : q.den ∈ I.demands.flatMap (fun r => r.map Rat.den) :=
      List.mem_flatMap.mpr ⟨row, hrow, List.mem_map_of_mem hqr⟩
    have haux : ∀ (l : List ℕ) (a : ℕ), a ≤ l.foldl max a ∧ ∀ u ∈ l, u ≤ l.foldl max a := by
      intro l; induction l with
      | nil => intro a; exact ⟨le_rfl, fun _ h => nomatch h⟩
      | cons x xs ih =>
        intro a
        obtain ⟨h1, h2⟩ := ih (max a x)
        refine ⟨(le_max_left a x).trans h1, fun u hu => ?_⟩
        rcases List.mem_cons.mp hu with rfl | hux
        · exact (le_max_right a u).trans h1
        · exact h2 u hux
    exact (haux _ 1).2 q.den hmem

/-- Two rationals with denominators at most `Q` satisfying `p < q` differ by at least `1 / Q^2`
(`techreport.tex:996-999`). -/
theorem rat_sub_ge_inv_sq {p q : ℚ} {Q : ℕ} (hp : p.den ≤ Q) (hq : q.den ≤ Q) (hlt : p < q) :
    (1 : ℚ) / ((Q : ℚ) ^ 2) ≤ q - p := by
  have hpd : (0 : ℚ) < (p.den : ℚ) := Nat.cast_pos.mpr p.pos
  have hqd : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr q.pos
  have hdiff_eq : q - p = ((q.num * (p.den : ℤ) - p.num * (q.den : ℤ) : ℤ) : ℚ) /
      ((q.den : ℚ) * (p.den : ℚ)) := by
    have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    have hp_eq : p = (p.num : ℚ) / (p.den : ℚ) := (Rat.num_div_den p).symm
    conv_lhs => rw [hq_eq, hp_eq]
    push_cast
    field_simp
  have hpos_diff : 0 < q - p := sub_pos.mpr hlt
  rw [hdiff_eq, div_pos_iff_of_pos_right (mul_pos hqd hpd)] at hpos_diff
  have hint_pos : (0 : ℤ) < q.num * (p.den : ℤ) - p.num * (q.den : ℤ) := by
    exact_mod_cast hpos_diff
  have hint_ge1 : (1 : ℚ) ≤ ((q.num * (p.den : ℤ) - p.num * (q.den : ℤ) : ℤ) : ℚ) := by
    exact_mod_cast (show (1 : ℤ) ≤ _ by omega)
  have hden_le : (q.den : ℚ) * (p.den : ℚ) ≤ (Q : ℚ) ^ 2 := by
    rw [sq]
    exact mul_le_mul (by exact_mod_cast hq) (by exact_mod_cast hp) hpd.le
      (by exact_mod_cast (p.pos.le.trans hp))
  rw [hdiff_eq]
  exact (one_div_le_one_div_of_le (mul_pos hqd hpd) hden_le).trans
    (div_le_div_of_nonneg_right hint_ge1 (mul_pos hqd hpd).le)

/-- Well-formedness of a stack frame `(S, x)` for instance `I`. -/
@[expose] def FrameWF (I : RatBudgetInstance) (fr : BranchFrame) : Prop :=
  fr.1 ≠ [] ∧
  fr.1.Nodup ∧
  (∀ i ∈ fr.1, i < I.demands.length) ∧
  fr.2.length = I.numProjects ∧
  (∀ q ∈ fr.2, 0 ≤ q) ∧
  fr.2.sum ≤ 1 ∧
  (∀ q ∈ fr.2, q = 0 ∨ ∃ row ∈ I.demands, q ∈ row)

/-- Semantic solvability of a frame `(S, x)`: there exists a real budget-feasible allocation `y`
dominating `x` coordinatewise and locally satisfying every agent `i ∈ S` on at least `m - 1`
projects (`techreport.tex:871-875`). -/
@[expose] def FrameSolvable (I : RatBudgetInstance) (fr : BranchFrame) : Prop :=
  ∃ y : Fin I.numProjects → ℝ,
    IsAllocation y ∧
    totalBudget y ≤ 1 ∧
    (∀ j : Fin I.numProjects, ((fr.2.getD j.val 0 : ℚ) : ℝ) ≤ y j) ∧
    (∀ i ∈ fr.1,
      (Finset.univ.filter fun j : Fin I.numProjects =>
        y j < (((I.demands.getD i []).getD j.val 0 : ℚ) : ℝ)).card ≤ 1)

/-- Real potential weight of a frame `(S, x)`: at least `1` on every nonempty frame, scaling as
`10 · |S| · (b_r(x) · Q^2)^3` (since `2 · (3/4)^3 = 27/32 < 9/10` and `(1/2)^3 = 1/8 < 9/10`). -/
@[expose] noncomputable def framePot (Q : ℕ) (fr : BranchFrame) : ℝ :=
  if fr.1 = [] then 0
  else max 1 (10 * (fr.1.length : ℝ) * (((1 - fr.2.sum : ℚ) : ℝ) * (Q : ℝ) ^ 2) ^ 3)

/-- Total potential weight of an explicit recursion stack of `BranchFrame`s. -/
@[expose] noncomputable def stackPot (Q : ℕ) (stk : List BranchFrame) : ℝ :=
  (stk.map (framePot Q)).sum

theorem stackPot_append (Q : ℕ) (a b : List BranchFrame) :
    stackPot Q (a ++ b) = stackPot Q a + stackPot Q b := by
  simp [stackPot]

/-- Empty stack has zero potential. -/
theorem stackPot_nil (Q : ℕ) : stackPot Q [] = 0 := rfl

/-- Singleton stack potential equals its single frame's potential. -/
theorem stackPot_singleton (Q : ℕ) (fr : BranchFrame) :
    stackPot Q [fr] = framePot Q fr := by simp [stackPot]

/-- Cons formula for `stackPot`. -/
theorem stackPot_cons (Q : ℕ) (fr : BranchFrame) (rest : List BranchFrame) :
    stackPot Q (fr :: rest) = framePot Q fr + stackPot Q rest := by simp [stackPot]

/-- Formula for `framePot` on a frame with nonempty agent list. -/
theorem framePot_of_ne_nil {Q : ℕ} {fr : BranchFrame} (h : fr.1 ≠ []) :
    framePot Q fr =
      max 1 (10 * (fr.1.length : ℝ) * (((1 - fr.2.sum : ℚ) : ℝ) * (Q : ℝ) ^ 2) ^ 3) :=
  ite_eq_right h

/-- Every frame with nonempty agent list has potential at least `1`. -/
theorem one_le_framePot {Q : ℕ} {fr : BranchFrame} (h : fr.1 ≠ []) :
    1 ≤ framePot Q fr := by rw [framePot_of_ne_nil h]; exact le_max_left _ _

/-- Product formula for `branchStepBound`. -/
theorem branchStepBound_eq_mul (I : RatBudgetInstance) :
    branchStepBound I = 10 * I.demands.length * maxInputDen I ^ 6 := rfl

/-- Positive-part characterization of `ratResDem`. -/
theorem ratResDem_eq_max (I : RatBudgetInstance) (x : List ℚ) (i j : ℕ) :
    ratResDem I x i j = max ((I.demands.getD i []).getD j 0 - x.getD j 0) 0 := rfl

/-- `unsatList` equals the indices in `range m` with positive `ratResDem`. -/
theorem unsatList_eq_filter_ratResDem_pos (I : RatBudgetInstance) (x : List ℚ) (i : ℕ) :
    unsatList I x i = (List.range I.numProjects).filter fun j => decide (0 < ratResDem I x i j) :=
  List.filter_congr fun j _ => by simp [ratResDem, sub_pos]

/-- Boolean conjunction characterization of `ratIsGoodPart`. -/
theorem ratIsGoodPart_eq_and (I : RatBudgetInstance) (x : List ℚ) (br : ℚ) (i : ℕ) :
    ratIsGoodPart I x br i =
      (decide (br / 4 ≤ ((ratGreedyPart I x i).1.map (ratResDem I x i)).sum) &&
        decide (br / 4 ≤ ((ratGreedyPart I x i).2.map (ratResDem I x i)).sum)) := rfl

/-- Characterization of `ratIsGoodPart I x br i = true`. -/
theorem ratIsGoodPart_eq_true_iff (I : RatBudgetInstance) (x : List ℚ) (br : ℚ) (i : ℕ) :
    ratIsGoodPart I x br i = true ↔
      br / 4 ≤ ((ratGreedyPart I x i).1.map (ratResDem I x i)).sum ∧
        br / 4 ≤ ((ratGreedyPart I x i).2.map (ratResDem I x i)).sum := by
  simp [ratIsGoodPart]

/-- Lookup formula for `expProject`. -/
theorem expProject_eq_find_getD (I : RatBudgetInstance) (x : List ℚ) (br : ℚ) (i : ℕ) :
    expProject I x br i =
      ((List.range I.numProjects).find? fun j => decide (br / 2 < ratResDem I x i j)).getD 0 := rfl

/-- Length of `expChildAlloc`. -/
theorem expChildAlloc_length (I : RatBudgetInstance) (x : List ℚ) (br : ℚ)
    (S' : List ℕ) (j : ℕ) :
    (expChildAlloc I x br S' j).length = I.numProjects := by simp [expChildAlloc]

/-- Coordinate lookup of `expChildAlloc` for `r < I.numProjects`. -/
theorem expChildAlloc_getD (I : RatBudgetInstance) (x : List ℚ) (br : ℚ)
    (S' : List ℕ) (j : ℕ) {r : ℕ} (hr : r < I.numProjects) :
    let Sj := S'.filter fun i => expProject I x br i == j
    let others := S'.filter fun i => !(expProject I x br i == j)
    let base := forceAllExceptExp I x br others
    let minExp := ratListMin0 (Sj.map fun i => (I.demands.getD i []).getD j 0)
    (expChildAlloc I x br S' j).getD r 0 =
      if r == j then ratListMaxInit (base.getD j 0) [minExp] else base.getD r 0 := by
  simp [expChildAlloc, List.getD_eq_getElem?_getD, hr]

/-- Every entry of `expChildAlloc` comes from the coordinate formula at some `r < I.numProjects`. -/
theorem mem_expChildAlloc {I : RatBudgetInstance} {x : List ℚ} {br : ℚ}
    {S' : List ℕ} {j : ℕ} {q : ℚ} (hq : q ∈ expChildAlloc I x br S' j) :
    ∃ r < I.numProjects, q = (expChildAlloc I x br S' j).getD r 0 := by
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hq
  have hrm : r < I.numProjects := by simpa [expChildAlloc] using hr
  exact ⟨r, hrm, by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]⟩

/-- Encoded length of `encBranchFrame`. -/
theorem length_encBranchFrame (fr : BranchFrame) :
    (encBranchFrame fr).length =
      2 * (encList encUnary fr.1).length + 1 + (encList encRat fr.2).length := by
  simp [encBranchFrame, encPair_apply, length_frame]

/-- Encoded length of `encBranchState`. -/
theorem length_encBranchState (st : BranchState) :
    (encBranchState st).length = 3 + (encList encBranchFrame st.2).length := by
  have hb : (encBool st.1).length = 1 := by cases st.1 <;> rfl
  simp only [encBranchState, encPair_apply, List.length_append, length_frame, hb]

theorem length_le_stackPot {Q : ℕ} {stk : List BranchFrame}
    (hne : ∀ fr ∈ stk, fr.1 ≠ []) :
    (stk.length : ℝ) ≤ stackPot Q stk := by
  induction stk with
  | nil => simp [stackPot]
  | cons fr tl ih =>
    have hfr : 1 ≤ framePot Q fr := by
      simp [framePot, hne fr List.mem_cons_self]
    have htl := ih fun u hu => hne u (List.mem_cons_of_mem _ hu)
    simp only [stackPot, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one] at htl ⊢
    linarith

theorem input_entry_mem {I : RatBudgetInstance} {i j : ℕ}
    (hi : i < I.demands.length) :
    (I.demands.getD i []).getD j 0 = 0 ∨
      ∃ row ∈ I.demands, (I.demands.getD i []).getD j 0 ∈ row := by
  have hrow : I.demands.getD i [] = I.demands[i] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rw [hrow]
  by_cases hj : j < I.demands[i].length
  · refine Or.inr ⟨I.demands[i], List.getElem_mem hi, ?_⟩
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  · left
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.not_lt.mp hj)]

theorem input_entry_nonneg {I : RatBudgetInstance} (hv : I.IsValid) {i j : ℕ}
    (hi : i < I.demands.length) :
    0 ≤ (I.demands.getD i []).getD j 0 := by
  rcases input_entry_mem (j := j) hi with h0 | ⟨row, hrow, hqr⟩
  · rw [h0]
  · exact (hv row hrow).2.1 _ hqr

theorem unsatList_length_eq_card {I : RatBudgetInstance} (x : List ℚ) (i : ℕ) :
    (unsatList I x i).length =
      (Finset.univ.filter fun j : Fin I.numProjects =>
        ((x.getD j.val 0 : ℚ) : ℝ) < (((I.demands.getD i []).getD j.val 0 : ℚ) : ℝ)).card := by
  classical
  unfold unsatList
  rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun t =>
    if ((x.getD t 0 : ℚ) : ℝ) < (((I.demands.getD i []).getD t 0 : ℚ) : ℝ) then 1 else 0)]
  have haux : ∀ r : ℕ,
      ((List.range r).filter fun t =>
        decide (x.getD t 0 < (I.demands.getD i []).getD t 0)).length =
      ∑ t ∈ Finset.range r,
        (if ((x.getD t 0 : ℚ) : ℝ) < (((I.demands.getD i []).getD t 0 : ℚ) : ℝ) then 1 else 0) := by
    intro r; induction r with
    | zero => simp
    | succ s ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.sum_range_succ]
      simp only [List.filter_cons, List.filter_nil, Rat.cast_lt, decide_eq_true_eq]
      split_ifs <;> simp
  exact haux I.numProjects

theorem raiseOnSet_props {I : RatBudgetInstance} (hv : I.IsValid) {x : List ℚ}
    (hx_len : x.length = I.numProjects) (hx_nn : ∀ q ∈ x, 0 ≤ q)
    (hx_mem : ∀ q ∈ x, q = 0 ∨ ∃ row ∈ I.demands, q ∈ row)
    {i : ℕ} (hi : i < I.demands.length) {J : List ℕ} (hJ_nd : J.Nodup)
    (hJ_sub : ∀ j ∈ J, j ∈ unsatList I x i) :
    let x' := raiseOnSet I x i J
    x'.length = I.numProjects ∧
    (∀ q ∈ x', 0 ≤ q) ∧
    (∀ q ∈ x', q = 0 ∨ ∃ row ∈ I.demands, q ∈ row) ∧
    (∀ j < I.numProjects, x.getD j 0 ≤ x'.getD j 0) ∧
    (∀ j ∈ J, x'.getD j 0 = (I.demands.getD i []).getD j 0) ∧
    (∀ j < I.numProjects, j ∉ J → x'.getD j 0 = x.getD j 0) ∧
    x'.sum = x.sum + (J.map (ratResDem I x i)).sum := by
  intro x'
  have hJ_lt : ∀ j ∈ J, j < I.numProjects := fun j hj =>
    List.mem_range.mp (List.mem_of_mem_filter (hJ_sub j hj))
  have hJ_gt : ∀ j ∈ J, x.getD j 0 < (I.demands.getD i []).getD j 0 := fun j hj =>
    of_decide_eq_true (List.mem_filter.mp (hJ_sub j hj)).2
  have hx_get_nn : ∀ j < I.numProjects, 0 ≤ x.getD j 0 := fun j hj => by
    have hjl : j < x.length := hx_len ▸ hj
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl, Option.getD_some]
    exact hx_nn _ (List.getElem_mem hjl)
  have hx_get_mem : ∀ j < I.numProjects,
      x.getD j 0 = 0 ∨ ∃ row ∈ I.demands, x.getD j 0 ∈ row := fun j hj => by
    have hjl : j < x.length := hx_len ▸ hj
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl, Option.getD_some]
    exact hx_mem _ (List.getElem_mem hjl)
  have hx'_get : ∀ j < I.numProjects,
      x'.getD j 0 = if j ∈ J then (I.demands.getD i []).getD j 0 else x.getD j 0 := by
    intro j hj
    have hany : J.any (· == j) = decide (j ∈ J) := by
      cases h : decide (j ∈ J)
      · rw [Bool.eq_false_iff]; intro ha
        obtain ⟨u, hu, heq⟩ := List.any_eq_true.mp ha
        rw [beq_iff_eq.mp heq] at hu
        exact of_decide_eq_false h hu
      · exact List.any_eq_true.mpr ⟨j, of_decide_eq_true h, beq_self_eq_true j⟩
    simp only [x', raiseOnSet, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hj, Option.map_some, Option.getD_some, hany, decide_eq_true_eq]
  refine ⟨by simp [x', raiseOnSet], fun q hq => ?_, fun q hq => ?_, fun j hj => ?_,
    fun j hj => by rw [hx'_get j (hJ_lt j hj), ite_eq_left hj],
    fun j hj hnj => by rw [hx'_get j hj, ite_eq_right hnj], ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    split_ifs
    · exact input_entry_nonneg hv hi
    · exact hx_get_nn j (List.mem_range.mp hj)
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    split_ifs
    · exact input_entry_mem hi
    · exact hx_get_mem j (List.mem_range.mp hj)
  · rw [hx'_get j hj]
    split_ifs with hmem
    · exact (hJ_gt j hmem).le
    · exact le_rfl
  · classical
    have hx_sum : x.sum = ∑ j ∈ Finset.range I.numProjects, x.getD j 0 := by
      have heq : x = (List.range I.numProjects).map (fun j => x.getD j 0) :=
        List.ext_getElem (by simp [hx_len]) fun j hj1 _ => by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1]
      conv_lhs => rw [heq]
      have haux : ∀ r : ℕ, ((List.range r).map fun j => x.getD j 0).sum =
          ∑ j ∈ Finset.range r, x.getD j 0 := by
        intro r; induction r with
        | zero => simp
        | succ s ih =>
          rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
      exact haux I.numProjects
    have hx'_sum : x'.sum = ∑ j ∈ Finset.range I.numProjects,
        (x.getD j 0 + if j ∈ J then ratResDem I x i j else 0) := by
      have heq : x' = (List.range I.numProjects).map (fun j => x'.getD j 0) :=
        List.ext_getElem (by simp [x', raiseOnSet]) fun j hj1 _ => by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1]
      conv_lhs => rw [heq]
      have haux : ∀ r : ℕ, ((List.range r).map fun j => x'.getD j 0).sum =
          ∑ j ∈ Finset.range r, x'.getD j 0 := by
        intro r; induction r with
        | zero => simp
        | succ s ih =>
          rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
      rw [haux I.numProjects]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hx'_get j (Finset.mem_range.mp hj)]
      by_cases hmem : j ∈ J
      · have hpos : 0 ≤ (I.demands.getD i []).getD j 0 - x.getD j 0 :=
          sub_nonneg.mpr (hJ_gt j hmem).le
        simp only [hmem, ↓reduceIte, ratResDem, max_eq_left hpos]
        ring
      · simp only [hmem, ↓reduceIte, add_zero]
    rw [hx'_sum, Finset.sum_add_distrib, ← hx_sum]
    congr 1
    rw [← Finset.sum_filter]
    have hfilt_eq : (Finset.range I.numProjects).filter (· ∈ J) = J.toFinset := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
      exact ⟨fun h => h.2, fun h => ⟨hJ_lt j h, h⟩⟩
    rw [hfilt_eq, List.sum_toFinset _ hJ_nd]

theorem forceAllExceptExp_props {I : RatBudgetInstance} (hv : I.IsValid) {x : List ℚ}
    (hx_len : x.length = I.numProjects) (hx_nn : ∀ q ∈ x, 0 ≤ q)
    (hx_mem : ∀ q ∈ x, q = 0 ∨ ∃ row ∈ I.demands, q ∈ row)
    (br : ℚ) {agents : List ℕ} (hag : ∀ i ∈ agents, i < I.demands.length) :
    let z := forceAllExceptExp I x br agents
    z.length = I.numProjects ∧
    (∀ q ∈ z, 0 ≤ q) ∧
    (∀ q ∈ z, q = 0 ∨ ∃ row ∈ I.demands, q ∈ row) ∧
    (∀ r < I.numProjects, x.getD r 0 ≤ z.getD r 0) ∧
    (∀ i ∈ agents, ∀ r < I.numProjects, r ≠ expProject I x br i →
      (I.demands.getD i []).getD r 0 ≤ z.getD r 0) ∧
    (∀ (y : Fin I.numProjects → ℝ),
      (∀ j : Fin I.numProjects, ((x.getD j.val 0 : ℚ) : ℝ) ≤ y j) →
      (∀ i ∈ agents, ∀ j : Fin I.numProjects, j.val ≠ expProject I x br i →
        (((I.demands.getD i []).getD j.val 0 : ℚ) : ℝ) ≤ y j) →
      ∀ j : Fin I.numProjects, ((z.getD j.val 0 : ℚ) : ℝ) ≤ y j) := by
  intro z
  have hx_get_nn : ∀ r < I.numProjects, 0 ≤ x.getD r 0 := fun r hr => by
    have hrl : r < x.length := hx_len ▸ hr
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrl, Option.getD_some]
    exact hx_nn _ (List.getElem_mem hrl)
  have hx_get_mem : ∀ r < I.numProjects,
      x.getD r 0 = 0 ∨ ∃ row ∈ I.demands, x.getD r 0 ∈ row := fun r hr => by
    have hrl : r < x.length := hx_len ▸ hr
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrl, Option.getD_some]
    exact hx_mem _ (List.getElem_mem hrl)
  have hz_get : ∀ r < I.numProjects, z.getD r 0 =
      ratListMaxInit (x.getD r 0)
        ((agents.filter fun i => !(expProject I x br i == r)).map fun i =>
          (I.demands.getD i []).getD r 0) := fun r hr => by
    simp [z, forceAllExceptExp, List.getD_eq_getElem?_getD, hr]
  refine ⟨by simp [z, forceAllExceptExp], fun q hq => ?_, fun q hq => ?_, fun r hr => ?_,
    fun i hi r hr hne => ?_, fun y hyx hyd j => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    obtain ⟨hmem, _, _⟩ := ratListMaxInit_spec (x.getD r 0) _
    rcases List.mem_cons.mp hmem with h1 | h2
    · rw [h1]; exact hx_get_nn r (List.mem_range.mp hr)
    · obtain ⟨i, hi, heq⟩ := List.mem_map.mp h2
      rw [← heq]; exact input_entry_nonneg hv (hag i (List.mem_of_mem_filter hi))
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    obtain ⟨hmem, _, _⟩ := ratListMaxInit_spec (x.getD r 0) _
    rcases List.mem_cons.mp hmem with h1 | h2
    · rw [h1]; exact hx_get_mem r (List.mem_range.mp hr)
    · obtain ⟨i, hi, heq⟩ := List.mem_map.mp h2
      rw [← heq]; exact input_entry_mem (hag i (List.mem_of_mem_filter hi))
  · rw [hz_get r hr]; exact (ratListMaxInit_spec _ _).2.1
  · rw [hz_get r hr]
    refine (ratListMaxInit_spec _ _).2.2 _ (List.mem_map_of_mem ?_)
    exact List.mem_filter.mpr ⟨hi, by simp [beq_eq_false_iff_ne.mpr hne.symm]⟩
  · rw [hz_get j.val j.isLt]
    obtain ⟨hmem, _, _⟩ := ratListMaxInit_spec (x.getD j.val 0) _
    rcases List.mem_cons.mp hmem with h1 | h2
    · rw [h1]; exact hyx j
    · obtain ⟨i, hi, heq⟩ := List.mem_map.mp h2
      rw [← heq]
      obtain ⟨hi_mem, hi_ne⟩ := List.mem_filter.mp hi
      refine hyd i hi_mem j fun hje => ?_
      simp [hje] at hi_ne

/-! ### Certified polynomial-time complexity of the branching subproblem operators -/

theorem computableInPolyTime_isEvenUnary :
    ComputableInPolyTime isEvenUnary encUnary encBool := by
  have hfl := filterWithInput (test := fun (k t : ℕ) => 2 * t == k)
    (range.comp (unary_add' id' (const 1)))
    (unary_beq (unary_mul' (const 2) (snd encUnary encUnary)) (fst encUnary encUnary))
  exact unary_beq ((length_list encUnary).comp hfl) (const 1)

theorem computableInPolyTime_ratListMaxInit :
    ComputableInPolyTime (fun p : ℚ × List ℚ => ratListMaxInit p.1 p.2)
      (encPair encRat (encList encRat)) encRat := by
  have hcs : ComputableInPolyTime (fun p : ℚ × List ℚ => p.1 :: p.2)
      (encPair encRat (encList encRat)) (encList encRat) :=
    cons' (fst _ _) (snd _ _)
  have hf : ComputableInPolyTime
      (fun p : ℚ × List ℚ => (p.1 :: p.2).find? fun a => (p.1 :: p.2).all fun b => decide (b ≤ a))
      (encPair encRat (encList encRat)) (encOption encRat) :=
    findWithInput hcs
      (allWithInput (test := fun (q : (ℚ × List ℚ) × ℚ) (b : ℚ) => decide (b ≤ q.2))
        (hcs.comp (fst _ _)) (rat_le' (snd _ _) (fst _ _).snd'))
  exact optionGetDWithInput hf (fst _ _)

theorem computableInPolyTime_ratListMin0 :
    ComputableInPolyTime ratListMin0 (encList encRat) encRat := by
  have hf : ComputableInPolyTime
      (fun l : List ℚ => l.find? fun a => l.all fun b => decide (a ≤ b))
      (encList encRat) (encOption encRat) :=
    findWithInput (id' (encIn := encList encRat))
      (allWithInput (test := fun (q : List ℚ × ℚ) (b : ℚ) => decide (q.2 ≤ b))
        (fst _ _) (rat_le' (fst _ _).snd' (snd _ _)))
  exact optionGetDWithInput hf (const 0)

theorem computableInPolyTime_ratResDem :
    ComputableInPolyTime
      (fun p : ((RatBudgetInstance × List ℚ) × ℕ) × ℕ =>
        ratResDem p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encRatBudgetInstance (encList encRat)) encUnary) encUnary)
      encRat := by
  let encP := encPair (encPair (encPair encRatBudgetInstance (encList encRat)) encUnary) encUnary
  have hI : ComputableInPolyTime (fun p : ((RatBudgetInstance × List ℚ) × ℕ) × ℕ => p.1.1.1)
      encP encRatBudgetInstance := (fst _ _).fst'.fst'
  have hdem := encRatBudgetInstance_demands_polyTime hI
  have hx : ComputableInPolyTime (fun p : ((RatBudgetInstance × List ℚ) × ℕ) × ℕ => p.1.1.2)
      encP (encList encRat) := (fst _ _).fst'.snd'
  have hi : ComputableInPolyTime (fun p : ((RatBudgetInstance × List ℚ) × ℕ) × ℕ => p.1.2)
      encP encUnary := (fst _ _).snd'
  have hj : ComputableInPolyTime (fun p : ((RatBudgetInstance × List ℚ) × ℕ) × ℕ => p.2)
      encP encUnary := snd _ _
  have hd := listGetDWithInput (listGetDWithInput hdem hi ([] : List ℚ)) hj (0 : ℚ)
  have hxj := listGetDWithInput hx hj (0 : ℚ)
  have hdiff := rat_sub' hd hxj
  refine (ite (rat_le' (const (0 : ℚ)) hdiff) hdiff (const (0 : ℚ))).of_enc_eq fun p => ?_
  simp only [ratResDem, decide_eq_true_eq]
  split_ifs with h0
  · rw [max_eq_left h0]
  · rw [max_eq_right (not_le.mp h0).le]

theorem computableInPolyTime_ratGreedyPart :
    ComputableInPolyTime
      (fun p : (RatBudgetInstance × List ℚ) × ℕ => ratGreedyPart p.1.1 p.1.2 p.2)
      (encPair (encPair encRatBudgetInstance (encList encRat)) encUnary)
      (encPair (encList encUnary) (encList encUnary)) := by
  have hI : ComputableInPolyTime (fun p : (RatBudgetInstance × List ℚ) × ℕ => p.1.1)
      (encPair (encPair encRatBudgetInstance (encList encRat)) encUnary) encRatBudgetInstance :=
    (fst _ _).fst'
  have hrng : ComputableInPolyTime
      (fun p : (RatBudgetInstance × List ℚ) × ℕ => List.range p.1.1.numProjects)
      (encPair (encPair encRatBudgetInstance (encList encRat)) encUnary) (encList encUnary) :=
    range.comp (encRatBudgetInstance_numProjects_polyTime hI)
  have hrowJ : ComputableInPolyTime
      (fun q : ((RatBudgetInstance × List ℚ) × ℕ) × ℕ => q.1.1.1.demands.getD q.1.2 [])
      (encPair (encPair (encPair encRatBudgetInstance (encList encRat)) encUnary) encUnary)
      (encList encRat) :=
    listGetDWithInput ((encRatBudgetInstance_demands_polyTime hI).comp (fst _ _))
      (fst _ _).snd' []
  have hutest : ComputableInPolyTime
      (fun q : ((RatBudgetInstance × List ℚ) × ℕ) × ℕ =>
        decide (q.1.1.2.getD q.2 0 < (q.1.1.1.demands.getD q.1.2 []).getD q.2 0))
      (encPair (encPair (encPair encRatBudgetInstance (encList encRat)) encUnary) encUnary)
      encBool :=
    (rat_lt' (listGetDWithInput (fst _ _).fst'.snd' (snd _ _) 0)
      (listGetDWithInput hrowJ (snd _ _) 0)).of_enc_eq fun _ => by congr
  have hunsat : ComputableInPolyTime
      (fun p : (RatBudgetInstance × List ℚ) × ℕ => unsatList p.1.1 p.1.2 p.2)
      (encPair (encPair encRatBudgetInstance (encList encRat)) encUnary) (encList encUnary) :=
    (filterWithInput (test := fun (p : (RatBudgetInstance × List ℚ) × ℕ) (j : ℕ) =>
        decide (p.1.2.getD j 0 < (p.1.1.demands.getD p.2 []).getD j 0))
      hrng hutest).of_enc_eq fun _ => by unfold unsatList; congr
  have hcmp : ComputableInPolyTime
      (fun q : (((RatBudgetInstance × List ℚ) × ℕ) × ℕ) × ℕ =>
        decide (ratResDem q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.2 ≤
          ratResDem q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2))
      (encPair (encPair (encPair (encPair encRatBudgetInstance (encList encRat)) encUnary)
        encUnary) encUnary) encBool :=
    (rat_le' (computableInPolyTime_ratResDem.comp ((fst _ _).fst'.prod (snd _ _)))
      (computableInPolyTime_ratResDem.comp (fst _ _))).of_enc_eq fun _ => by congr
  have hsorted := mergeSortWithInput
    (r := fun (p : (RatBudgetInstance × List ℚ) × ℕ) (j₁ j₂ : ℕ) =>
      ratResDem p.1.1 p.1.2 p.2 j₂ ≤ ratResDem p.1.1 p.1.2 p.2 j₁)
    hunsat hcmp (fun _ _ _ _ h1 h2 => h2.trans h1)
    (fun p a b => le_total (ratResDem p.1.1 p.1.2 p.2 b) (ratResDem p.1.1 p.1.2 p.2 a))
  have hzi := (ComputableInPolyTime.zipIdx encUnary).comp hsorted
  have hev := (ComputableInPolyTime.map (fst encUnary encUnary)).comp
    ((ComputableInPolyTime.filter
      (computableInPolyTime_isEvenUnary.comp (snd encUnary encUnary))).comp hzi)
  have hod := (ComputableInPolyTime.map (fst encUnary encUnary)).comp
    ((ComputableInPolyTime.filter
      (bool_not.comp (computableInPolyTime_isEvenUnary.comp (snd encUnary encUnary)))).comp hzi)
  exact (hev.prod hod).of_enc_eq fun _ => rfl

private abbrev encInstVec : RatBudgetInstance × List ℚ ↪ List Bool :=
  encPair encRatBudgetInstance (encList encRat)
private abbrev encInstVecRat : (RatBudgetInstance × List ℚ) × ℚ ↪ List Bool :=
  encPair encInstVec encRat
private abbrev encExpIn : ((RatBudgetInstance × List ℚ) × ℚ) × ℕ ↪ List Bool :=
  encPair encInstVecRat encUnary
private abbrev encForceIn : ((RatBudgetInstance × List ℚ) × ℚ) × List ℕ ↪ List Bool :=
  encPair encInstVecRat (encList encUnary)

theorem computableInPolyTime_expProject :
    ComputableInPolyTime
      (fun p : ((RatBudgetInstance × List ℚ) × ℚ) × ℕ =>
        expProject p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encRatBudgetInstance (encList encRat)) encRat) encUnary)
      encUnary := by
  have hp1 := fst encInstVecRat encUnary
  have hp11 := (fst encInstVec encRat).comp hp1
  have hI := (fst encRatBudgetInstance (encList encRat)).comp hp11
  have hrng := range.comp (encRatBudgetInstance_numProjects_polyTime hI)
  have hq1 := fst encExpIn encUnary
  have hq2 := snd encExpIn encUnary
  have hres := computableInPolyTime_ratResDem.comp
    (((hp11.comp hq1).prod ((snd encInstVecRat encUnary).comp hq1)).prod hq2)
  have hbr := ((snd encInstVec encRat).comp hp1).comp hq1
  have htest := rat_lt' hbr (rat_add' hres hres)
  have hf := findWithInput
    (test := fun (p : ((RatBudgetInstance × List ℚ) × ℚ) × ℕ) (j : ℕ) =>
      decide (p.1.2 < ratResDem p.1.1.1 p.1.1.2 p.2 j + ratResDem p.1.1.1 p.1.1.2 p.2 j))
    hrng htest
  refine (optionGetDWithInput hf (const 0)).of_enc_eq fun p => ?_
  unfold expProject
  have heq : (fun j : ℕ => decide (p.1.2 < ratResDem p.1.1.1 p.1.1.2 p.2 j +
        ratResDem p.1.1.1 p.1.1.2 p.2 j)) =
      (fun j : ℕ => decide (p.1.2 / 2 < ratResDem p.1.1.1 p.1.1.2 p.2 j)) := by
    funext j; exact decide_eq_decide.mpr ⟨fun h => by linarith, fun h => by linarith⟩
  simp only [Function.comp_apply, heq]

theorem computableInPolyTime_forceAllExceptExp :
    ComputableInPolyTime
      (fun p : ((RatBudgetInstance × List ℚ) × ℚ) × List ℕ =>
        forceAllExceptExp p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encRatBudgetInstance (encList encRat)) encRat)
        (encList encUnary))
      (encList encRat) := by
  have hp1 := fst encInstVecRat (encList encUnary)
  have hp11 := (fst encInstVec encRat).comp hp1
  have hI := (fst encRatBudgetInstance (encList encRat)).comp hp11
  have hx := (snd encRatBudgetInstance (encList encRat)).comp hp11
  have hag := snd encInstVecRat (encList encUnary)
  have hrng := range.comp (encRatBudgetInstance_numProjects_polyTime hI)
  have hdem := encRatBudgetInstance_demands_polyTime hI
  refine (mapWithInput
    (f := fun (p : ((RatBudgetInstance × List ℚ) × ℚ) × List ℕ) (r : ℕ) =>
      ratListMaxInit (p.1.1.2.getD r 0)
        ((p.2.filter fun i => !(expProject p.1.1.1 p.1.1.2 p.1.2 i == r)).map fun i =>
          (p.1.1.1.demands.getD i []).getD r 0))
    hrng ?_).of_enc_eq fun _ => rfl
  have hs1 := fst encForceIn encUnary
  have hr := snd encForceIn encUnary
  have ht1 := fst (encPair encForceIn encUnary) encUnary
  have hi := snd (encPair encForceIn encUnary) encUnary
  have hexp' : ComputableInPolyTime
      (fun t : ((((RatBudgetInstance × List ℚ) × ℚ) × List ℕ) × ℕ) × ℕ =>
        expProject t.1.1.1.1.1 t.1.1.1.1.2 t.1.1.1.2 t.2)
      (encPair (encPair encForceIn encUnary) encUnary) encUnary :=
    (computableInPolyTime_expProject.comp (((hp1.comp hs1).comp ht1).prod hi)).of_enc_eq
      fun _ => rfl
  have htest : ComputableInPolyTime
      (fun t : ((((RatBudgetInstance × List ℚ) × ℚ) × List ℕ) × ℕ) × ℕ =>
        !(expProject t.1.1.1.1.1 t.1.1.1.1.2 t.1.1.1.2 t.2 == t.1.2))
      (encPair (encPair encForceIn encUnary) encUnary) encBool :=
    (bool_not.comp (unary_beq hexp' (hr.comp ht1))).of_enc_eq fun _ => by simp
  have hfl : ComputableInPolyTime
      (fun s : (((RatBudgetInstance × List ℚ) × ℚ) × List ℕ) × ℕ =>
        s.1.2.filter fun i => !(expProject s.1.1.1.1 s.1.1.1.2 s.1.1.2 i == s.2))
      (encPair encForceIn encUnary) (encList encUnary) :=
    (filterWithInput
      (test := fun (s : (((RatBudgetInstance × List ℚ) × ℚ) × List ℕ) × ℕ) (i : ℕ) =>
        !(expProject s.1.1.1.1 s.1.1.1.2 s.1.1.2 i == s.2))
      (hag.comp hs1) htest).of_enc_eq fun _ => rfl
  have hget : ComputableInPolyTime
      (fun t : ((((RatBudgetInstance × List ℚ) × ℚ) × List ℕ) × ℕ) × ℕ =>
        (t.1.1.1.1.1.demands.getD t.2 []).getD t.1.2 0)
      (encPair (encPair encForceIn encUnary) encUnary) encRat :=
    (listGetDWithInput (listGetDWithInput ((hdem.comp hs1).comp ht1) hi [])
      (hr.comp ht1) 0).of_enc_eq fun _ => rfl
  have hvals : ComputableInPolyTime
      (fun s : (((RatBudgetInstance × List ℚ) × ℚ) × List ℕ) × ℕ =>
        (s.1.2.filter fun i => !(expProject s.1.1.1.1 s.1.1.1.2 s.1.1.2 i == s.2)).map fun i =>
          (s.1.1.1.1.demands.getD i []).getD s.2 0)
      (encPair encForceIn encUnary) (encList encRat) :=
    (mapWithInput
      (f := fun (s : (((RatBudgetInstance × List ℚ) × ℚ) × List ℕ) × ℕ) (i : ℕ) =>
        (s.1.1.1.1.demands.getD i []).getD s.2 0)
      hfl hget).of_enc_eq fun _ => rfl
  exact (computableInPolyTime_ratListMaxInit.comp
    ((listGetDWithInput (hx.comp hs1) hr 0).prod hvals)).of_enc_eq fun _ => rfl

theorem computableInPolyTime_maxInputDen :
    ComputableInPolyTime maxInputDen encRatBudgetUnary encUnary := by
  have hdem : ComputableInPolyTime RatBudgetInstance.demands
      encRatBudgetUnary (encList (encList encRatUnary)) :=
    encRatBudgetUnary_demands_polyTime id'
  have hdens := flatMapWithInput
    (f := fun (_ : RatBudgetInstance) (row : List ℚ) => row.map Rat.den) hdem
    ((ComputableInPolyTime.map computableInPolyTime_ratUnary_den).comp
      (snd encRatBudgetUnary (encList encRatUnary)))
  refine (foldl_spec hdens (const (1 : ℕ)) unary_max
    (fun I _ acc => acc ≤ (encRatBudgetUnary I).length + 1)
    (fun _ => by omega)
    (fun I consumed acc v hpref hacc => ?_)
    (PolyBounded.self.add (PolyBounded.const 1))
    (fun _ _ acc _ hacc => by simpa [encUnary_apply] using hacc)).1
  refine max_le hacc ?_
  have hv_mem : v ∈ I.demands.flatMap (fun row => row.map Rat.den) :=
    hpref.subset (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨row, hrow, hvr⟩ := List.mem_flatMap.mp hv_mem
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hvr
  have h1 := den_le_length_encRatUnary q
  have h2 := SizedListEncoding.length_elem_le (encA := encRatUnary)
    (encL := encList encRatUnary) row q hq
  have h3 := SizedListEncoding.length_elem_le (encA := encList encRatUnary)
    (encL := encList (encList encRatUnary)) I.demands row hrow
  have h4 : (encList (encList encRatUnary) I.demands).length ≤ (encRatBudgetUnary I).length := by
    simp [encRatBudgetUnary_apply, encPair_apply]
  omega

theorem maxInputDen_le_length (I : RatBudgetInstance) :
    maxInputDen I ≤ (encRatBudgetUnary I).length + 1 := by
  unfold maxInputDen
  have haux : ∀ (l : List ℕ) (acc : ℕ),
      acc ≤ (encRatBudgetUnary I).length + 1 →
      (∀ v ∈ l, v ≤ (encRatBudgetUnary I).length + 1) →
      l.foldl max acc ≤ (encRatBudgetUnary I).length + 1 := by
    intro l; induction l with
    | nil => intro acc ha _; exact ha
    | cons x xs ih =>
      intro acc ha hl
      exact ih (max acc x) (max_le ha (hl x List.mem_cons_self))
        (fun v hv => hl v (List.mem_cons_of_mem _ hv))
  refine haux _ 1 (by omega) fun v hv => ?_
  obtain ⟨row, hrow, hvr⟩ := List.mem_flatMap.mp hv
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hvr
  have h1 := den_le_length_encRatUnary q
  have h2 := SizedListEncoding.length_elem_le (encA := encRatUnary)
    (encL := encList encRatUnary) row q hq
  have h3 := SizedListEncoding.length_elem_le (encA := encList encRatUnary)
    (encL := encList (encList encRatUnary)) I.demands row hrow
  have h4 : (encList (encList encRatUnary) I.demands).length ≤ (encRatBudgetUnary I).length := by
    simp [encRatBudgetUnary_apply, encPair_apply]
  omega

theorem length_encRat_le_encRatUnary (q : ℚ) :
    (encRat q).length ≤ 2 * (encRatUnary q).length + 4 := by
  have hsz : ∀ k : ℕ, k.size ≤ k := fun k => Nat.size_le.mpr (Nat.lt_two_pow_self (n := k))
  have h1 := hsz q.num.natAbs
  have h2 := hsz q.den
  rw [length_encRat, length_encRatUnary]
  omega

end Papers.arxiv_2502_00484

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

public import Papers.arxiv_2502_00484.ResidualPartition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.2 (Part 2): Pseudopolynomial-Time Algorithm for Tight `ALL-AGENTS-SAT(m - 1)`

This module completes **Theorem 5** in Section 4.2 (`techreport.tex:860-1000`) of Gourvès, Lampis,
Melissinos, and Pagourtzis, *Satisfactory Budget Division* (`arXiv:2502.00484`), proving that when
every agent has total demand equal to `1`, `ALL-AGENTS-SAT(m - 1)` is decidable in pseudopolynomial
time (i.e., belongs to `P` under the unary numerical encoding `encRatBudgetUnary` on a multi-tape
Turing machine).

## Main definitions

* `decideTightAllButOne` — the exact recursive branching decision procedure of Theorem 5, executed
  via an explicit stack with potential-bounded step budget `10 · n · Q^6`, where `Q` is the maximum
  input denominator (`techreport.tex:907-999`).

## Main results

* `decideTightAllButOne_eq_true_iff`, `computableInPolyTime_decideTightAllButOne`,
  `tightAllAgentsSatAllButOne_unary_mem_P` — **Theorem 5** (`\label{thm:mminus1p}`,
  `techreport.tex:864-999`, Table 1): `TightAllAgentsSatAllButOne ∈ P encRatBudgetUnary`.
* `P_eq_NP_of_tightAllAgentsSatAllButOne_strongly_npComplete` — `TightAllAgentsSatAllButOne` is
  not strongly NP-complete unless `P = NP` (`techreport.tex:835`, Table 1).
-/

public section

namespace Papers.arxiv_2502_00484

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open Cslib.Complexity
open scoped BigOperators

/-! ### Branching step, decision procedure, and master potential invariant -/

/-- Single branching transition of the Theorem 5 algorithm (`techreport.tex:907-981`). -/
private def branchStep (I : RatBudgetInstance) (st : BranchState) : BranchState :=
  if st.1 then (true, [])
  else
    (st.2.head?).elim (false, []) fun fr =>
      let S := fr.1
      let x := fr.2
      let rest := st.2.drop 1
      let br : ℚ := 1 - x.sum
      -- Base case 1: remove all agents already `(m - 1)`-satisfied (`techreport.tex:907-912`).
      let S' := S.filter fun i => decide (2 ≤ (unsatList I x i).length)
      if S'.length == 0 then (true, [])
      -- Base case 2: residual budget too small to satisfy any unsatisfied demand
      -- (`techreport.tex:913-917`).
      else if S'.all fun i => (List.range I.numProjects).all fun j =>
          let d := (I.demands.getD i []).getD j 0
          decide (d ≤ x.getD j 0) || decide (x.getD j 0 + br < d) then
        (false, rest)
      else
        -- General case 1: branch on an agent with a good partition (`techreport.tex:937-942`).
        (S'.find? (ratIsGoodPart I x br)).elim
          (-- General case 2: expensive pairs (`techreport.tex:970-981`).
           let x0 := forceAllExceptExp I x br S'
           if decide (x0.sum ≤ 1) then (true, [])
           else
             let children : List BranchFrame := (List.range I.numProjects).flatMap fun j =>
               let Sj := S'.filter fun i => expProject I x br i == j
               if decide (1 ≤ Sj.length) then
                 let xj := expChildAlloc I x br S' j
                 if decide (xj.sum ≤ 1) then [(Sj, xj)] else []
               else []
             (false, children ++ rest))
          (fun i =>
            let p := ratGreedyPart I x i
            let x1 := raiseOnSet I x i p.1
            let x2 := raiseOnSet I x i p.2
            let c1 : List BranchFrame := if decide (x1.sum ≤ 1) then [(S', x1)] else []
            let c2 : List BranchFrame := if decide (x2.sum ≤ 1) then [(S', x2)] else []
            (false, c1 ++ c2 ++ rest))

/-- Exact pseudopolynomial-time decision procedure for `TightAllAgentsSatAllButOne`
(**Theorem 5**, `techreport.tex:864-999`). -/
def decideTightAllButOne (I : RatBudgetInstance) : Bool :=
  if I.isTightBool && decide (1 ≤ I.numProjects) then
    if I.demands.length == 0 then true
    else
      let init : BranchState :=
        (false, [(List.range I.demands.length, List.replicate I.numProjects 0)])
      ((branchStep I)^[branchStepBound I] init).1
  else false

/-- Master one-step invariant of `branchStep`: preserves frame well-formedness, strictly preserves
the exact answer `st.1 = true ∨ ∃ fr ∈ st.2, FrameSolvable I fr`, and decreases `stackPot` by at
least `1` whenever `st.2 ≠ []`. -/
private lemma branchStep_invariant {I : RatBudgetInstance} (htight : I.IsTight)
    (st : BranchState) (hwf : ∀ fr ∈ st.2, FrameWF I fr) :
    let st' := branchStep I st
    (∀ fr ∈ st'.2, FrameWF I fr) ∧
    ((st'.1 = true ∨ ∃ fr ∈ st'.2, FrameSolvable I fr) ↔
      (st.1 = true ∨ ∃ fr ∈ st.2, FrameSolvable I fr)) ∧
    (st'.2 = [] ∨ stackPot (maxInputDen I) st'.2 ≤ stackPot (maxInputDen I) st.2 - 1) := by
  classical
  dsimp only
  rcases st with ⟨found, stack⟩
  by_cases hf : found = true
  · have hstep : branchStep I (found, stack) = (true, []) := by simp [branchStep, hf]
    rw [hstep]; dsimp only
    exact ⟨(fun _ h => False.elim (List.not_mem_nil h)), by simp [hf], Or.inl rfl⟩
  · have hff : found = false := Bool.eq_false_iff.mpr hf
    subst hff
    rcases stack with _ | ⟨⟨S, x⟩, rest⟩
    · have hstep : branchStep I (false, []) = (false, []) := by simp [branchStep]
      rw [hstep]; dsimp only; exact ⟨(fun _ h => False.elim (List.not_mem_nil h)), Iff.rfl,
        Or.inl rfl⟩
    · have hfr : FrameWF I (S, x) := hwf (S, x) List.mem_cons_self
      have hrest_wf : ∀ fr ∈ rest, FrameWF I fr :=
        fun fr h => hwf fr (List.mem_cons_of_mem _ h)
      obtain ⟨hS_ne, hS_nd, hS_lt, hx_len, hx_nn, hx_sum, hx_mem⟩ := hfr
      set Q := maxInputDen I
      have hQ1 : 1 ≤ Q := maxInputDen_pos I
      have hQ_pos_q : (0 : ℚ) < (Q : ℚ) := Nat.cast_pos.mpr (by omega)
      have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
      set br : ℚ := 1 - x.sum
      have hbr_nn : 0 ≤ br := sub_nonneg.mpr hx_sum
      set S' := S.filter fun i => decide (2 ≤ (unsatList I x i).length)
      have hS'_sub : ∀ i ∈ S', i ∈ S := fun i hi => List.mem_of_mem_filter hi
      have hS'_lt : ∀ i ∈ S', i < I.demands.length := fun i hi => hS_lt i (hS'_sub i hi)
      have hS'_nd : S'.Nodup := hS_nd.filter _
      have hS'_len : S'.length ≤ S.length := List.length_filter_le _ _
      have hsat_removed : ∀ (y : Fin I.numProjects → ℝ),
          (∀ j : Fin I.numProjects, ((x.getD j.val 0 : ℚ) : ℝ) ≤ y j) →
          ∀ i ∈ S, i ∉ S' →
            (Finset.univ.filter fun j : Fin I.numProjects =>
              y j < (((I.demands.getD i []).getD j.val 0 : ℚ) : ℝ)).card ≤ 1 := by
        intro y hyx i hi hni
        have hlt2 : (unsatList I x i).length ≤ 1 := by
          have : ¬ (2 ≤ (unsatList I x i).length) :=
            fun h2 => hni (List.mem_filter.mpr ⟨hi, decide_eq_true h2⟩)
          omega
        rw [unsatList_length_eq_card] at hlt2
        refine (Finset.card_le_card fun j hj => ?_).trans hlt2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j,
          (hyx j).trans_lt (Finset.mem_filter.mp hj).2⟩
      have hfr_pot_ge1 : 1 ≤ framePot Q (S, x) := one_le_framePot hS_ne
      have hstk_pot : stackPot Q ((S, x) :: rest) = framePot Q (S, x) + stackPot Q rest :=
        stackPot_cons Q (S, x) rest
      -- Case 1: `S'.length == 0` (`x` itself is a valid solution!).
      by_cases hS'0 : S'.length = 0
      · have hS'0t : (S'.length == 0) = true := beq_iff_eq.mpr hS'0
        have hstep : branchStep I (false, (S, x) :: rest) = (true, []) := by
          unfold branchStep
          simp only [Bool.false_eq_true, ↓reduceIte, List.head?_cons, Option.elim_some]
          change (if (S'.length == 0) = true then _ else _) = _
          simp [hS'0t]
        rw [hstep]
        have hS'_nil : S' = [] := List.eq_nil_of_length_eq_zero hS'0
        have hsolv : FrameSolvable I (S, x) := by
          let y := RatBudgetInstance.listToRealAlloc I.numProjects x
          refine ⟨y, fun j => ?_, ?_, fun _ => le_rfl, fun i hi =>
            hsat_removed y (fun _ => le_rfl) i hi (by simp [hS'_nil])⟩
          · have hjl : j.val < x.length := by rw [hx_len]; exact j.isLt
            simp only [y, RatBudgetInstance.listToRealAlloc_getD, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hjl, Option.getD_some]
            exact_mod_cast hx_nn _ (List.getElem_mem hjl)
          · rw [RatBudgetInstance.totalBudget_listToRealAlloc hx_len]; exact_mod_cast hx_sum
        dsimp only; refine ⟨(fun _ h => False.elim (List.not_mem_nil h)), ?_, Or.inl rfl⟩
        simp only [Bool.false_eq_true, true_or, false_or, true_iff]
        exact ⟨(S, x), List.mem_cons_self, hsolv⟩
      · have hS'_ne : S' ≠ [] := fun h => hS'0 (by simp [h])
        have hS'0b : (S'.length == 0) = false := beq_eq_false_iff_ne.mpr hS'0
        -- Case 2: Base case 2 (`br` too small for every unsatisfied demand).
        set bc2 : Bool := S'.all fun i => (List.range I.numProjects).all fun j =>
          let d := (I.demands.getD i []).getD j 0
          decide (d ≤ x.getD j 0) || decide (x.getD j 0 + br < d)
        by_cases hbc2 : bc2 = true
        · have hstep : branchStep I (false, (S, x) :: rest) = (false, rest) := by
            unfold branchStep
            simp only [Bool.false_eq_true, ↓reduceIte, List.head?_cons, Option.elim_some,
              List.drop_succ_cons, List.drop_zero]
            change (if (S'.length == 0) = true then _ else if bc2 = true then _ else _) = _
            simp [hS'0b, hbc2]
          rw [hstep]
          have hnot_solv : ¬ FrameSolvable I (S, x) := by
            rintro ⟨y, _, hyb, hyx, hysat⟩
            rcases hS'_eq : S' with _ | ⟨i₀, _⟩
            · exact hS'_ne hS'_eq
            · have hi₀_mem : i₀ ∈ S' := hS'_eq ▸ List.mem_cons_self
              have h2 : 2 ≤ (unsatList I x i₀).length :=
                of_decide_eq_true (List.mem_filter.mp hi₀_mem).2
              have hall_j := List.all_eq_true.mp ((List.all_eq_true.mp hbc2) i₀ hi₀_mem)
              have hy_ub : ∀ j : Fin I.numProjects,
                  y j ≤ ((x.getD j.val 0 + br : ℚ) : ℝ) := by
                intro j
                have hdiff_le : y j - ((x.getD j.val 0 : ℚ) : ℝ) ≤
                    ∑ r : Fin I.numProjects, (y r - ((x.getD r.val 0 : ℚ) : ℝ)) :=
                  Finset.single_le_sum (fun r _ => sub_nonneg.mpr (hyx r)) (Finset.mem_univ j)
                have hsum_x : ∑ r : Fin I.numProjects, ((x.getD r.val 0 : ℚ) : ℝ) =
                    (x.sum : ℝ) := by
                  rw [← RatBudgetInstance.totalBudget_listToRealAlloc hx_len, totalBudget_eq_sum]
                  rfl
                rw [Finset.sum_sub_distrib, hsum_x, ← totalBudget_eq_sum] at hdiff_le
                have hbr_r : (br : ℝ) = 1 - (x.sum : ℝ) := by simp [br]
                push_cast; linarith
              rw [unsatList_length_eq_card] at h2
              have hsub : (Finset.univ.filter fun j : Fin I.numProjects =>
                  ((x.getD j.val 0 : ℚ) : ℝ) <
                    (((I.demands.getD i₀ []).getD j.val 0 : ℚ) : ℝ)) ⊆
                Finset.univ.filter (fun j : Fin I.numProjects =>
                  y j < (((I.demands.getD i₀ []).getD j.val 0 : ℚ) : ℝ)) := by
                intro j hj
                have hlt_r : ((x.getD j.val 0 : ℚ) : ℝ) <
                    (((I.demands.getD i₀ []).getD j.val 0 : ℚ) : ℝ) :=
                  (Finset.mem_filter.mp hj).2
                have hlt_q : x.getD j.val 0 < (I.demands.getD i₀ []).getD j.val 0 := by
                  exact_mod_cast hlt_r
                have hor := hall_j j.val (List.mem_range.mpr j.isLt)
                simp only [Bool.or_eq_true, decide_eq_true_eq] at hor
                have hgt_br : x.getD j.val 0 + br < (I.demands.getD i₀ []).getD j.val 0 :=
                  hor.resolve_left (not_le.mpr hlt_q)
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, (hy_ub j).trans_lt ?_⟩
                exact_mod_cast hgt_br
              have hc := h2.trans
                ((Finset.card_le_card hsub).trans (hysat i₀ (hS'_sub i₀ hi₀_mem)))
              omega
          refine ⟨hrest_wf, ?_, Or.inr (by linarith)⟩
          simp only [false_or, List.mem_cons, exists_eq_or_imp, hnot_solv]
        · have hbc2f : bc2 = false := Bool.eq_false_iff.mpr hbc2
          have hbr_ge : (1 : ℚ) / ((Q : ℚ) ^ 2) ≤ br := by
            by_contra hlt_br
            push Not at hlt_br
            have hall : bc2 = true := by
              refine List.all_eq_true.mpr fun i hi => List.all_eq_true.mpr fun j hj => ?_
              simp only [Bool.or_eq_true, decide_eq_true_eq]
              set d := (I.demands.getD i []).getD j 0
              by_cases hle : d ≤ x.getD j 0
              · exact Or.inl hle
              · right
                have hgt : x.getD j 0 < d := not_le.mp hle
                have hjl : j < x.length := by rw [hx_len]; exact List.mem_range.mp hj
                have hxj_mem : x.getD j 0 = 0 ∨ ∃ row ∈ I.demands, x.getD j 0 ∈ row := by
                  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl,
                    Option.getD_some]
                  exact hx_mem _ (List.getElem_mem hjl)
                have hgap := rat_sub_ge_inv_sq
                  (den_le_maxInputDen hxj_mem)
                  (den_le_maxInputDen (input_entry_mem (hS'_lt i hi))) hgt
                linarith
            exact hbc2 hall
          have hbr_pos_q : (0 : ℚ) < br :=
            lt_of_lt_of_le (div_pos one_pos (pow_pos hQ_pos_q 2)) hbr_ge
          set u : ℝ := (br : ℝ) * (Q : ℝ) ^ 2
          have hu_ge1 : 1 ≤ u := by
            have hq : (1 : ℚ) ≤ br * (Q : ℚ) ^ 2 :=
              (div_le_iff₀ (pow_pos hQ_pos_q 2)).mp hbr_ge
            have hr : (1 : ℝ) ≤ ((br * (Q : ℚ) ^ 2 : ℚ) : ℝ) := by exact_mod_cast hq
            simpa [u] using hr
          have hS_len_r : (1 : ℝ) ≤ (S.length : ℝ) := by
            exact_mod_cast (List.length_pos_iff.mpr hS_ne)
          have hu3_ge1 : 1 ≤ u ^ 3 := one_le_pow₀ hu_ge1
          have hfr_pot_eq : framePot Q (S, x) = 10 * (S.length : ℝ) * u ^ 3 := by
            rw [framePot_of_ne_nil hS_ne]
            exact max_eq_right (by nlinarith)
          -- Case 3 vs Case 4: check `S'.find? (ratIsGoodPart I x br)`.
          cases hgood : S'.find? (ratIsGoodPart I x br) with
          | some iStar =>
            -- Case 3: Good partition on `iStar ∈ S'` (`techreport.tex:937-942`).
            have hi_mem : iStar ∈ S' := List.mem_of_find?_eq_some hgood
            have hi_lt : iStar < I.demands.length := hS'_lt iStar hi_mem
            have hi_good := (ratIsGoodPart_eq_true_iff I x br iStar).mp (List.find?_some hgood)
            set p := ratGreedyPart I x iStar
            set x1 := raiseOnSet I x iStar p.1
            set x2 := raiseOnSet I x iStar p.2
            set c1 : List BranchFrame := if decide (x1.sum ≤ 1) then [(S', x1)] else []
            set c2 : List BranchFrame := if decide (x2.sum ≤ 1) then [(S', x2)] else []
            have hstep : branchStep I (false, (S, x) :: rest) = (false, c1 ++ c2 ++ rest) := by
              unfold branchStep
              simp only [Bool.false_eq_true, ↓reduceIte, List.head?_cons, Option.elim_some,
                List.drop_succ_cons, List.drop_zero]
              change (if (S'.length == 0) = true then _ else if bc2 = true then _ else
                (S'.find? (ratIsGoodPart I x br)).elim _ _) = _
              rw [hS'0b, hbc2f, hgood]
              rfl
            rw [hstep]
            have hperm_all : (p.1 ++ p.2).Perm (unsatList I x iStar) := by
              rw [show p = _ from ratGreedyPart_eq_splitAlt I x iStar]
              exact (splitAlternating_perm _).trans (List.mergeSort_perm _ _)
            have hnd_all : (p.1 ++ p.2).Nodup :=
              hperm_all.nodup_iff.mpr (List.nodup_range.filter _)
            have hp1_nd : p.1.Nodup := hnd_all.of_append_left
            have hp2_nd : p.2.Nodup := hnd_all.of_append_right
            have hp1_sub : ∀ j ∈ p.1, j ∈ unsatList I x iStar :=
              fun j hj => hperm_all.mem_iff.mp (List.mem_append_left _ hj)
            have hp2_sub : ∀ j ∈ p.2, j ∈ unsatList I x iStar :=
              fun j hj => hperm_all.mem_iff.mp (List.mem_append_right _ hj)
            have hp_disj : ∀ j, j ∈ p.1 → j ∈ p.2 → False := by
              rw [List.nodup_append] at hnd_all
              exact fun j h1 h2 => hnd_all.2.2 j h1 j h2 rfl
            obtain ⟨hx1_l, hx1_nn, hx1_m, hx1_ge, hx1_on, hx1_off, hx1_sum⟩ :=
              raiseOnSet_props htight.1 hx_len hx_nn hx_mem hi_lt hp1_nd hp1_sub
            obtain ⟨hx2_l, hx2_nn, hx2_m, hx2_ge, hx2_on, hx2_off, hx2_sum⟩ :=
              raiseOnSet_props htight.1 hx_len hx_nn hx_mem hi_lt hp2_nd hp2_sub
            have hchild_pot : ∀ (xr : List ℚ), xr.sum ≤ 1 → (1 - xr.sum) ≤ (3 / 4 : ℚ) * br →
                framePot Q (S', xr) ≤ (270 / 64 : ℝ) * (S.length : ℝ) * u ^ 3 := by
              intro xr hxr_s hxr_br
              rw [framePot_of_ne_nil hS'_ne]
              refine max_le (by nlinarith [hS_len_r, hu3_ge1]) ?_
              set ur : ℝ := ((1 - xr.sum : ℚ) : ℝ) * (Q : ℝ) ^ 2
              have hur_nn : 0 ≤ ur :=
                mul_nonneg (by exact_mod_cast sub_nonneg.mpr hxr_s) (sq_nonneg _)
              have hur_le : ur ≤ (3 / 4 : ℝ) * u := by
                have hq0 : ((1 - xr.sum : ℚ) : ℝ) ≤ (((3 / 4 : ℚ) * br : ℚ) : ℝ) :=
                  Rat.cast_le.mpr hxr_br
                have hq : ((1 - xr.sum : ℚ) : ℝ) ≤ (3 / 4 : ℝ) * (br : ℝ) := by
                  simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using hq0
                calc ((1 - xr.sum : ℚ) : ℝ) * (Q : ℝ) ^ 2
                    ≤ ((3 / 4 : ℝ) * (br : ℝ)) * (Q : ℝ) ^ 2 :=
                      mul_le_mul_of_nonneg_right hq (sq_nonneg _)
                  _ = (3 / 4 : ℝ) * u := by dsimp [u]; ring
              have hur3 : ur ^ 3 ≤ ((3 / 4 : ℝ) * u) ^ 3 :=
                pow_le_pow_left₀ hur_nn hur_le 3
              have hsl : (S'.length : ℝ) ≤ (S.length : ℝ) := by exact_mod_cast hS'_len
              calc 10 * (S'.length : ℝ) * ur ^ 3
                  ≤ 10 * (S.length : ℝ) * ((3 / 4 : ℝ) * u) ^ 3 := by
                    nlinarith [pow_nonneg hur_nn 3]
                _ = (270 / 64 : ℝ) * (S.length : ℝ) * u ^ 3 := by ring
            have hc1_pot : stackPot Q c1 ≤ (270 / 64 : ℝ) * (S.length : ℝ) * u ^ 3 := by
              dsimp [c1]; split_ifs with hs1
              · rw [stackPot_singleton]
                exact hchild_pot x1 (of_decide_eq_true hs1) (by linarith [hi_good.1, hx1_sum])
              · rw [stackPot_nil]; nlinarith [hS_len_r, hu3_ge1]
            have hc2_pot : stackPot Q c2 ≤ (270 / 64 : ℝ) * (S.length : ℝ) * u ^ 3 := by
              dsimp [c2]; split_ifs with hs2
              · rw [stackPot_singleton]
                exact hchild_pot x2 (of_decide_eq_true hs2) (by linarith [hi_good.2, hx2_sum])
              · rw [stackPot_nil]; nlinarith [hS_len_r, hu3_ge1]
            dsimp only; refine ⟨fun fr hfr_mem => ?_, ?_, Or.inr ?_⟩
            · simp only [List.mem_append] at hfr_mem
              rcases hfr_mem with (hm1 | hm2) | hmr
              · dsimp [c1] at hm1; split_ifs at hm1 with hs1
                · rw [List.mem_singleton.mp hm1]
                  exact ⟨hS'_ne, hS'_nd, hS'_lt, hx1_l, hx1_nn, of_decide_eq_true hs1, hx1_m⟩
                · simp at hm1
              · dsimp [c2] at hm2; split_ifs at hm2 with hs2
                · rw [List.mem_singleton.mp hm2]
                  exact ⟨hS'_ne, hS'_nd, hS'_lt, hx2_l, hx2_nn, of_decide_eq_true hs2, hx2_m⟩
                · simp at hm2
              · exact hrest_wf fr hmr
            · simp only [Bool.false_eq_true, false_or]
              constructor
              · rintro ⟨fr, hfr_mem, hsol⟩
                simp only [List.mem_append] at hfr_mem
                rcases hfr_mem with (hm1 | hm2) | hmr
                · dsimp [c1] at hm1; split_ifs at hm1
                  · rw [List.mem_singleton.mp hm1] at hsol
                    rcases hsol with ⟨y, hya, hyb, hy1, hys⟩
                    have hyx : ∀ j : Fin I.numProjects, ((x.getD j.val 0 : ℚ) : ℝ) ≤ y j :=
                      fun j => (Rat.cast_le.mpr (hx1_ge j.val j.isLt)).trans (hy1 j)
                    refine ⟨(S, x), List.mem_cons_self, y, hya, hyb, hyx, fun i hi => ?_⟩
                    by_cases hi' : i ∈ S'
                    · exact hys i hi'
                    · exact hsat_removed y hyx i hi hi'
                  · simp at hm1
                · dsimp [c2] at hm2; split_ifs at hm2
                  · rw [List.mem_singleton.mp hm2] at hsol
                    rcases hsol with ⟨y, hya, hyb, hy2, hys⟩
                    have hyx : ∀ j : Fin I.numProjects, ((x.getD j.val 0 : ℚ) : ℝ) ≤ y j :=
                      fun j => (Rat.cast_le.mpr (hx2_ge j.val j.isLt)).trans (hy2 j)
                    refine ⟨(S, x), List.mem_cons_self, y, hya, hyb, hyx, fun i hi => ?_⟩
                    by_cases hi' : i ∈ S'
                    · exact hys i hi'
                    · exact hsat_removed y hyx i hi hi'
                  · simp at hm2
                · exact ⟨fr, List.mem_cons_of_mem _ hmr, hsol⟩
              · rintro ⟨fr, hfr_mem, hsol⟩
                rcases List.mem_cons.mp hfr_mem with rfl | hmr
                · rcases hsol with ⟨y, hya, hyb, hyx, hys⟩
                  have hfail := hys iStar (hS'_sub iStar hi_mem)
                  by_cases hall1 : ∀ j ∈ p.1, ∀ (hj : j < I.numProjects),
                      (((I.demands.getD iStar []).getD j 0 : ℚ) : ℝ) ≤ y ⟨j, hj⟩
                  · have hy1 : ∀ j : Fin I.numProjects, ((x1.getD j.val 0 : ℚ) : ℝ) ≤ y j := by
                      intro j
                      by_cases hj1 : j.val ∈ p.1
                      · rw [hx1_on j.val hj1]; exact hall1 j.val hj1 j.isLt
                      · rw [hx1_off j.val j.isLt hj1]; exact hyx j
                    have hs1 : x1.sum ≤ 1 := by
                      have hr : (x1.sum : ℝ) ≤ totalBudget y := by
                        rw [← RatBudgetInstance.totalBudget_listToRealAlloc hx1_l]
                        simp only [totalBudget_eq_sum]; exact Finset.sum_le_sum fun j _ => hy1 j
                      exact_mod_cast hr.trans hyb
                    refine ⟨(S', x1), List.mem_append_left _ (List.mem_append_left _ ?_),
                      y, hya, hyb, hy1, fun i hi => hys i (hS'_sub i hi)⟩
                    simp [c1, hs1]
                  · push Not at hall1
                    obtain ⟨j₁, hj₁, hj₁_lt, hj₁_fail⟩ := hall1
                    have hall2 : ∀ j ∈ p.2, ∀ (hj : j < I.numProjects),
                        (((I.demands.getD iStar []).getD j 0 : ℚ) : ℝ) ≤ y ⟨j, hj⟩ := by
                      intro j₂ hj₂ hj₂_lt
                      by_contra hj₂_fail
                      have hne : (⟨j₁, hj₁_lt⟩ : Fin I.numProjects) ≠ ⟨j₂, hj₂_lt⟩ :=
                        fun h => hp_disj j₁ hj₁ (by
                          have hv : j₁ = j₂ := congrArg Fin.val h; exact hv ▸ hj₂)
                      have hsub : ({⟨j₁, hj₁_lt⟩, ⟨j₂, hj₂_lt⟩} : Finset _) ⊆
                          Finset.univ.filter (fun j : Fin I.numProjects =>
                            y j < (((I.demands.getD iStar []).getD j.val 0 : ℚ) : ℝ)) := by
                        intro u hu
                        rcases Finset.mem_insert.mp hu with rfl | hu'
                        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁_fail⟩
                        · rw [Finset.mem_singleton.mp hu']
                          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hj₂_fail⟩
                      have hc := (Finset.card_le_card hsub).trans hfail
                      rw [Finset.card_pair hne] at hc; omega
                    have hy2 : ∀ j : Fin I.numProjects, ((x2.getD j.val 0 : ℚ) : ℝ) ≤ y j := by
                      intro j
                      by_cases hj2 : j.val ∈ p.2
                      · rw [hx2_on j.val hj2]; exact hall2 j.val hj2 j.isLt
                      · rw [hx2_off j.val j.isLt hj2]; exact hyx j
                    have hs2 : x2.sum ≤ 1 := by
                      have hr : (x2.sum : ℝ) ≤ totalBudget y := by
                        rw [← RatBudgetInstance.totalBudget_listToRealAlloc hx2_l]
                        simp only [totalBudget_eq_sum]; exact Finset.sum_le_sum fun j _ => hy2 j
                      exact_mod_cast hr.trans hyb
                    refine ⟨(S', x2), List.mem_append_left _ (List.mem_append_right _ ?_),
                      y, hya, hyb, hy2, fun i hi => hys i (hS'_sub i hi)⟩
                    simp [c2, hs2]
                · exact ⟨fr, List.mem_append_right _ hmr, hsol⟩
            · rw [stackPot_append, stackPot_append, hstk_pot, hfr_pot_eq]
              nlinarith
          | none =>
            -- Case 4: Expensive pairs (`techreport.tex:965-981`).
            have hexp_spec : ∀ i ∈ S',
                expProject I x br i < I.numProjects ∧
                br / 2 < (I.demands.getD i []).getD (expProject I x br i) 0 -
                  x.getD (expProject I x br i) 0 ∧
                ∀ j < I.numProjects, br / 2 < ratResDem I x i j → j = expProject I x br i := by
              intro i hi
              have hfg : ¬ (ratIsGoodPart I x br i = true) :=
                (List.find?_eq_none.mp hgood) i hi
              have hi_lt : i < I.demands.length := hS'_lt i hi
              have hrow_eq : I.demands.getD i [] = I.demands[i] := by
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]
              have hrow_mem : I.demands[i] ∈ I.demands := List.getElem_mem hi_lt
              have hsum_ge : br ≤ ((List.range I.numProjects).map (ratResDem I x i)).sum := by
                have hres := list_sum_residual_ge (htight.1 _ hrow_mem).1
                  (htight.2 _ hrow_mem) hx_len
                have hmap : (List.range I.numProjects).map (ratResDem I x i) =
                    (List.range I.numProjects).map
                      (fun j => max (I.demands[i].getD j 0 - x.getD j 0) 0) :=
                  List.map_congr_left fun j _ => by rw [ratResDem_eq_max, hrow_eq]
                dsimp only [br]; rwa [hmap]
              have hunsat_eq := unsatList_eq_filter_ratResDem_pos I x i
              have hnot_g : ¬ (br / 4 ≤
                    ((splitAlternating (((List.range I.numProjects).filter fun j =>
                      decide (0 < ratResDem I x i j)).mergeSort fun j₁ j₂ =>
                      decide (ratResDem I x i j₂ ≤ ratResDem I x i j₁))).1.map
                      (ratResDem I x i)).sum ∧
                  br / 4 ≤
                    ((splitAlternating (((List.range I.numProjects).filter fun j =>
                      decide (0 < ratResDem I x i j)).mergeSort fun j₁ j₂ =>
                      decide (ratResDem I x i j₂ ≤ ratResDem I x i j₁))).2.map
                      (ratResDem I x i)).sum) := by
                rw [← hunsat_eq, ← ratGreedyPart_eq_splitAlt]
                rwa [ratIsGoodPart_eq_true_iff] at hfg
              obtain ⟨jStar, ⟨hjm, hje⟩, huniq⟩ :=
                existsUnique_expensive_of_not_good_generic (ratResDem I x i) br
                  (fun _ _ => le_max_right _ _) hbr_nn hsum_ge hnot_g
              rw [expProject_eq_find_getD]
              cases hf : (List.range I.numProjects).find?
                  (fun j => decide (br / 2 < ratResDem I x i j)) with
              | none =>
                have := (List.find?_eq_none.mp hf) jStar (List.mem_range.mpr hjm)
                simp [hje] at this
              | some j₀ =>
                have hj₀_m : j₀ < I.numProjects :=
                  List.mem_range.mp (List.mem_of_find?_eq_some hf)
                have hj₀_e : br / 2 < ratResDem I x i j₀ :=
                  of_decide_eq_true
                    (List.find?_some (p := fun j => decide (br / 2 < ratResDem I x i j)) hf)
                have hj₀_pos : 0 < ratResDem I x i j₀ := (half_pos hbr_pos_q).trans hj₀_e
                have hj₀_sub : br / 2 < (I.demands.getD i []).getD j₀ 0 - x.getD j₀ 0 := by
                  rw [ratResDem_eq_max] at hj₀_e hj₀_pos
                  rwa [max_eq_left (by
                    by_contra hneg
                    rw [max_eq_right (not_le.mp hneg).le] at hj₀_pos
                    exact lt_irrefl 0 hj₀_pos)] at hj₀_e
                simp only [Option.getD_some]
                exact ⟨hj₀_m, hj₀_sub, fun j hjm' hje' =>
                  (huniq j ⟨hjm', hje'⟩).trans (huniq j₀ ⟨hj₀_m, hj₀_e⟩).symm⟩
            set x0 := forceAllExceptExp I x br S'
            obtain ⟨hx0_l, hx0_nn, hx0_m, hx0_ge, hx0_sat, hx0_le_y⟩ :=
              forceAllExceptExp_props htight.1 hx_len hx_nn hx_mem br hS'_lt
            -- Subcase 4(i): `x0.sum ≤ 1` (`x0` satisfies all agents!).
            by_cases hx0_s : x0.sum ≤ 1
            · have hstep : branchStep I (false, (S, x) :: rest) = (true, []) := by
                unfold branchStep
                simp only [Bool.false_eq_true, ↓reduceIte, List.head?_cons, Option.elim_some,
                  List.drop_succ_cons, List.drop_zero]
                change (if (S'.length == 0) = true then _ else if bc2 = true then _ else
                  (S'.find? (ratIsGoodPart I x br)).elim _ _) = _
                rw [hS'0b, hbc2f, hgood]
                simp only [Bool.false_eq_true, ↓reduceIte, Option.elim_none]
                exact ite_eq_left (decide_eq_true hx0_s)
              rw [hstep]
              have hsolv : FrameSolvable I (S, x) := by
                let y := RatBudgetInstance.listToRealAlloc I.numProjects x0
                have hyx : ∀ j : Fin I.numProjects, ((x.getD j.val 0 : ℚ) : ℝ) ≤ y j :=
                  fun j => Rat.cast_le.mpr (hx0_ge j.val j.isLt)
                refine ⟨y, fun j => ?_, ?_, hyx, fun i hi => ?_⟩
                · have hjl : j.val < x0.length := by rw [hx0_l]; exact j.isLt
                  simp only [y, RatBudgetInstance.listToRealAlloc_getD, List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem hjl, Option.getD_some]
                  exact_mod_cast hx0_nn _ (List.getElem_mem hjl)
                · rw [RatBudgetInstance.totalBudget_listToRealAlloc hx0_l]
                  exact_mod_cast hx0_s
                · by_cases hi' : i ∈ S'
                  · obtain ⟨he_lt, _, _⟩ := hexp_spec i hi'
                    let bad : Fin I.numProjects := ⟨expProject I x br i, he_lt⟩
                    refine (Finset.card_le_card (t := {bad}) fun j hj => ?_).trans (by simp)
                    by_contra hne
                    have hne_v : j.val ≠ expProject I x br i :=
                      fun h => hne (Finset.mem_singleton.mpr (Fin.ext h))
                    have hge : (((I.demands.getD i []).getD j.val 0 : ℚ) : ℝ) ≤ y j :=
                      Rat.cast_le.mpr (hx0_sat i hi' j.val j.isLt hne_v)
                    exact not_lt.mpr hge (Finset.mem_filter.mp hj).2
                  · exact hsat_removed y hyx i hi hi'
              dsimp only; refine ⟨(fun _ h => False.elim (List.not_mem_nil h)), ?_, Or.inl rfl⟩
              simp only [Bool.false_eq_true, true_or, false_or, true_iff]
              exact ⟨(S, x), List.mem_cons_self, hsolv⟩
            · -- Subcase 4(ii): branch on every project `j < m` with nonempty `Sj`
              -- (`techreport.tex:972-981`).
              let childList (j : ℕ) : List BranchFrame :=
                let Sj := S'.filter fun i => expProject I x br i == j
                if decide (1 ≤ Sj.length) then
                  let xj := expChildAlloc I x br S' j
                  if decide (xj.sum ≤ 1) then [(Sj, xj)] else []
                else []
              set children := (List.range I.numProjects).flatMap childList
              have hstep : branchStep I (false, (S, x) :: rest) = (false, children ++ rest) := by
                unfold branchStep
                simp only [Bool.false_eq_true, ↓reduceIte, List.head?_cons, Option.elim_some,
                  List.drop_succ_cons, List.drop_zero]
                change (if (S'.length == 0) = true then _ else if bc2 = true then _ else
                  (S'.find? (ratIsGoodPart I x br)).elim _ _) = _
                rw [hS'0b, hbc2f, hgood]
                simp only [Bool.false_eq_true, ↓reduceIte, Option.elim_none]
                exact ite_eq_right (fun h => hx0_s (of_decide_eq_true h))
              rw [hstep]
              have hchild_props : ∀ (j : ℕ) (hjm : j < I.numProjects),
                  let Sj := S'.filter fun i => expProject I x br i == j
                  Sj ≠ [] →
                  let xj := expChildAlloc I x br S' j
                  xj.length = I.numProjects ∧
                  (∀ q ∈ xj, 0 ≤ q) ∧
                  (∀ q ∈ xj, q = 0 ∨ ∃ row ∈ I.demands, q ∈ row) ∧
                  (∀ r < I.numProjects, x.getD r 0 ≤ xj.getD r 0) ∧
                  (∀ i ∈ S', expProject I x br i ≠ j →
                    ∀ r < I.numProjects, r ≠ expProject I x br i →
                      (I.demands.getD i []).getD r 0 ≤ xj.getD r 0) ∧
                  (1 - xj.sum ≤ (1 / 2 : ℚ) * br) ∧
                  (∀ (y : Fin I.numProjects → ℝ),
                    (∀ r : Fin I.numProjects, ((x.getD r.val 0 : ℚ) : ℝ) ≤ y r) →
                    (∀ i ∈ S', expProject I x br i ≠ j →
                      ∀ r : Fin I.numProjects, r.val ≠ expProject I x br i →
                        (((I.demands.getD i []).getD r.val 0 : ℚ) : ℝ) ≤ y r) →
                    (∃ iStar ∈ Sj,
                      (((I.demands.getD iStar []).getD j 0 : ℚ) : ℝ) ≤ y ⟨j, hjm⟩) →
                    ∀ r : Fin I.numProjects, ((xj.getD r.val 0 : ℚ) : ℝ) ≤ y r) := by
                intro j hjm Sj hSj_ne xj
                let others := S'.filter fun i => !(expProject I x br i == j)
                let base := forceAllExceptExp I x br others
                obtain ⟨hb_l, hb_nn, hb_m, hb_ge, hb_sat, hb_le_y⟩ :=
                  forceAllExceptExp_props htight.1 hx_len hx_nn hx_mem br
                    (fun i hi => hS'_lt i (List.mem_of_mem_filter hi))
                let vals := Sj.map fun i => (I.demands.getD i []).getD j 0
                have hvals_ne : vals ≠ [] := by simp [vals, hSj_ne]
                obtain ⟨hmin_mem, hmin_le⟩ := ratListMin0_spec hvals_ne
                obtain ⟨iMin, hiMin, hmin_eq⟩ := List.mem_map.mp hmin_mem
                have hiMin_S' : iMin ∈ S' := List.mem_of_mem_filter hiMin
                have hiMin_exp : expProject I x br iMin = j :=
                  beq_iff_eq.mp (List.mem_filter.mp hiMin).2
                have hmin_nn : 0 ≤ ratListMin0 vals :=
                  hmin_eq ▸ input_entry_nonneg htight.1 (hS'_lt iMin hiMin_S')
                have hmin_inp :
                    ratListMin0 vals = 0 ∨ ∃ row ∈ I.demands, ratListMin0 vals ∈ row :=
                  hmin_eq ▸ input_entry_mem (hS'_lt iMin hiMin_S')
                have hmin_big : br / 2 < ratListMin0 vals - x.getD j 0 := by
                  have hsp := (hexp_spec iMin hiMin_S').2.1
                  rw [hiMin_exp, hmin_eq] at hsp; exact hsp
                obtain ⟨hm_mem, hm_ge_b, hm_ge_list⟩ :=
                  ratListMaxInit_spec (base.getD j 0) [ratListMin0 vals]
                have hm_ge_min : ratListMin0 vals ≤
                    ratListMaxInit (base.getD j 0) [ratListMin0 vals] :=
                  hm_ge_list _ List.mem_cons_self
                have hxj_get : ∀ r < I.numProjects, xj.getD r 0 =
                    if r = j then ratListMaxInit (base.getD j 0) [ratListMin0 vals]
                    else base.getD r 0 := fun r hr => by
                  rw [show xj = expChildAlloc I x br S' j from rfl,
                    expChildAlloc_getD I x br S' j hr]
                  simp only [beq_iff_eq]; rfl
                have hb_get_nn : ∀ r < I.numProjects, 0 ≤ base.getD r 0 := fun r hr => by
                  have hrl : r < base.length := by rw [hb_l]; exact hr
                  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrl,
                    Option.getD_some]
                  exact hb_nn _ (List.getElem_mem hrl)
                have hb_get_m : ∀ r < I.numProjects,
                    base.getD r 0 = 0 ∨ ∃ row ∈ I.demands, base.getD r 0 ∈ row := fun r hr => by
                  have hrl : r < base.length := by rw [hb_l]; exact hr
                  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrl,
                    Option.getD_some]
                  exact hb_m _ (List.getElem_mem hrl)
                have hge_base : ∀ r < I.numProjects, base.getD r 0 ≤ xj.getD r 0 := fun r hr => by
                  rw [hxj_get r hr]; split_ifs with heq
                  · subst heq; exact hm_ge_b
                  · exact le_rfl
                have hge_x : ∀ r < I.numProjects, x.getD r 0 ≤ xj.getD r 0 :=
                  fun r hr => (hb_ge r hr).trans (hge_base r hr)
                have hsum_drop : br / 2 ≤ xj.sum - x.sum := by
                  have hlist_sum : ∀ (l : List ℚ), l.length = I.numProjects →
                      l.sum = ∑ r : Fin I.numProjects, l.getD r.val 0 := by
                    intro l hl
                    rw [Fin.sum_univ_eq_sum_range (fun r => l.getD r 0)]
                    have heq : l = (List.range I.numProjects).map (fun r => l.getD r 0) :=
                      List.ext_getElem (by simp [hl]) fun r hr1 _ => by
                        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr1]
                    conv_lhs => rw [heq]
                    have haux : ∀ s : ℕ, ((List.range s).map fun r => l.getD r 0).sum =
                        ∑ r ∈ Finset.range s, l.getD r 0 := by
                      intro s; induction s with
                      | zero => simp
                      | succ t ih =>
                        rw [List.range_succ, List.map_append, List.sum_append, ih,
                          Finset.sum_range_succ]; simp
                    exact haux I.numProjects
                  rw [hlist_sum xj (expChildAlloc_length I x br S' j), hlist_sum x hx_len,
                    ← Finset.sum_sub_distrib]
                  have hsingle := Finset.single_le_sum
                    (f := fun r : Fin I.numProjects => xj.getD r.val 0 - x.getD r.val 0)
                    (fun r _ => sub_nonneg.mpr (hge_x r.val r.isLt))
                    (Finset.mem_univ ⟨j, hjm⟩)
                  have hjj : xj.getD j 0 = ratListMaxInit (base.getD j 0) [ratListMin0 vals] := by
                    rw [hxj_get j hjm, ite_eq_left rfl]
                  dsimp only at hsingle
                  rw [hjj] at hsingle
                  linarith
                refine ⟨expChildAlloc_length I x br S' j, fun q hq => ?_, fun q hq => ?_, hge_x,
                  fun i hi hne r hr hrne => ?_, by linarith [show br = 1 - x.sum from rfl],
                  fun y hyx hyo ⟨iStar, hiStar, hyj⟩ r => ?_⟩
                · obtain ⟨r, hr, rfl⟩ := mem_expChildAlloc hq
                  rw [hxj_get r hr]; split_ifs
                  · rcases List.mem_cons.mp hm_mem with h1 | h2
                    · rw [h1]; exact hb_get_nn j hjm
                    · rw [List.mem_singleton.mp h2]; exact hmin_nn
                  · exact hb_get_nn r hr
                · obtain ⟨r, hr, rfl⟩ := mem_expChildAlloc hq
                  rw [hxj_get r hr]; split_ifs
                  · rcases List.mem_cons.mp hm_mem with h1 | h2
                    · rw [h1]; exact hb_get_m j hjm
                    · rw [List.mem_singleton.mp h2]; exact hmin_inp
                  · exact hb_get_m r hr
                · refine (hb_sat i ?_ r hr hrne).trans (hge_base r hr)
                  exact List.mem_filter.mpr ⟨hi, by simp [beq_eq_false_iff_ne.mpr hne]⟩
                · have hbase_y := hb_le_y y hyx (fun i hi =>
                    hyo i (List.mem_of_mem_filter hi) (by
                      have := (List.mem_filter.mp hi).2; simpa [beq_iff_eq] using this))
                  rw [hxj_get r.val r.isLt]
                  split_ifs with hrj
                  · have hrf : r = ⟨j, hjm⟩ := Fin.ext hrj
                    subst hrf
                    rcases List.mem_cons.mp hm_mem with h1 | h2
                    · rw [h1]; exact hbase_y ⟨j, hjm⟩
                    · rw [List.mem_singleton.mp h2]
                      have hle_star : ratListMin0 vals ≤ (I.demands.getD iStar []).getD j 0 :=
                        hmin_le _ (List.mem_map_of_mem hiStar)
                      exact (Rat.cast_le.mpr hle_star).trans hyj
                  · exact hbase_y r
              have hfiber_sum :
                  ((List.range I.numProjects).map fun j =>
                    (S'.filter fun i => expProject I x br i == j).length).sum = S'.length := by
                have haux : ∀ l : List ℕ, (∀ i ∈ l, expProject I x br i < I.numProjects) →
                    ((List.range I.numProjects).map fun j =>
                      (l.filter fun i => expProject I x br i == j).length).sum = l.length := by
                  intro l hl; induction l with
                  | nil => simp
                  | cons a l ih =>
                    have ha := hl a List.mem_cons_self
                    have hih := ih fun u hu => hl u (List.mem_cons_of_mem _ hu)
                    have hadd : ∀ r : ℕ,
                        ((List.range r).map fun j =>
                          ((a :: l).filter fun i => expProject I x br i == j).length).sum =
                        ((List.range r).map fun j =>
                          (l.filter fun i => expProject I x br i == j).length).sum +
                        (if expProject I x br a < r then 1 else 0) := by
                      intro r; induction r with
                      | zero => simp
                      | succ s ihs =>
                        rw [List.range_succ, List.map_append, List.sum_append, ihs,
                          List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
                          List.map_singleton, List.sum_singleton, List.filter_cons]
                        by_cases heq : expProject I x br a = s
                        · subst heq; simp; omega
                        · have hbf : (expProject I x br a == s) = false :=
                            beq_eq_false_iff_ne.mpr heq
                          simp only [hbf, Bool.false_eq_true, ↓reduceIte]
                          have hiff : expProject I x br a < s + 1 ↔ expProject I x br a < s := by
                            omega
                          simp only [hiff]; ring
                    rw [hadd I.numProjects, hih, ite_eq_left ha, List.length_cons]
                exact haux S' fun i hi => (hexp_spec i hi).1
              have hchildren_pot :
                  stackPot Q children ≤ (5 / 4 : ℝ) * (S.length : ℝ) * u ^ 3 := by
                have hper_j : ∀ j < I.numProjects,
                    stackPot Q (childList j) ≤
                      (5 / 4 : ℝ) *
                        (((S'.filter fun i => expProject I x br i == j).length : ℕ) : ℝ) *
                        u ^ 3 := by
                  intro j hjm
                  set Sj := S'.filter fun i => expProject I x br i == j
                  dsimp only [childList]
                  change stackPot Q (if decide (1 ≤ Sj.length) = true then _ else []) ≤ _
                  split_ifs with h1 hsum_j
                  · have hSj_ne : Sj ≠ [] :=
                      List.ne_nil_of_length_pos (of_decide_eq_true h1)
                    have hSj_r : (1 : ℝ) ≤ (Sj.length : ℝ) := by
                      exact_mod_cast (of_decide_eq_true h1)
                    obtain ⟨_, _, _, _, _, hbr_j, _⟩ := hchild_props j hjm hSj_ne
                    set xj := expChildAlloc I x br S' j
                    rw [stackPot_singleton, framePot_of_ne_nil hSj_ne]
                    refine max_le (by nlinarith [hSj_r, hu3_ge1]) ?_
                    set uj : ℝ := ((1 - xj.sum : ℚ) : ℝ) * (Q : ℝ) ^ 2
                    have huj_nn : 0 ≤ uj :=
                      mul_nonneg (by exact_mod_cast sub_nonneg.mpr (of_decide_eq_true hsum_j))
                        (sq_nonneg _)
                    have huj_le : uj ≤ (1 / 2 : ℝ) * u := by
                      have hq0 : ((1 - xj.sum : ℚ) : ℝ) ≤ (((1 / 2 : ℚ) * br : ℚ) : ℝ) :=
                        Rat.cast_le.mpr hbr_j
                      have hq : ((1 - xj.sum : ℚ) : ℝ) ≤ (1 / 2 : ℝ) * (br : ℝ) := by
                        simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
                          using hq0
                      calc ((1 - xj.sum : ℚ) : ℝ) * (Q : ℝ) ^ 2
                          ≤ ((1 / 2 : ℝ) * (br : ℝ)) * (Q : ℝ) ^ 2 :=
                            mul_le_mul_of_nonneg_right hq (sq_nonneg _)
                        _ = (1 / 2 : ℝ) * u := by dsimp [u]; ring
                    have huj3 : uj ^ 3 ≤ ((1 / 2 : ℝ) * u) ^ 3 :=
                      pow_le_pow_left₀ huj_nn huj_le 3
                    calc 10 * (Sj.length : ℝ) * uj ^ 3
                        ≤ 10 * (Sj.length : ℝ) * ((1 / 2 : ℝ) * u) ^ 3 := by
                          nlinarith [pow_nonneg huj_nn 3]
                      _ = (5 / 4 : ℝ) * (Sj.length : ℝ) * u ^ 3 := by ring
                  · rw [stackPot_nil]
                    exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
                      (by linarith [hu3_ge1])
                  · rw [stackPot_nil]
                    exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
                      (by linarith [hu3_ge1])
                have hsum_flat : ∀ r ≤ I.numProjects,
                    stackPot Q ((List.range r).flatMap childList) ≤
                      (5 / 4 : ℝ) *
                        ((((List.range r).map fun j =>
                          (S'.filter fun i => expProject I x br i == j).length).sum : ℕ) : ℝ) *
                        u ^ 3 := by
                  intro r hr; induction r with
                  | zero => simp [stackPot_nil]
                  | succ s ih =>
                    rw [List.range_succ, List.flatMap_append, stackPot_append, List.flatMap_cons,
                      List.flatMap_nil, List.append_nil, List.map_append, List.sum_append,
                      List.map_singleton, List.sum_singleton, Nat.cast_add]
                    have h1 := ih (by omega)
                    have h2 := hper_j s (by omega)
                    linarith
                have htot := hsum_flat I.numProjects le_rfl
                rw [hfiber_sum] at htot
                have hsl : (S'.length : ℝ) ≤ (S.length : ℝ) := by exact_mod_cast hS'_len
                exact htot.trans (by nlinarith [hu3_ge1])
              dsimp only; refine ⟨fun fr hfr_mem => ?_, ?_, Or.inr ?_⟩
              · rcases List.mem_append.mp hfr_mem with hmc | hmr
                · obtain ⟨j, hjm, hfj⟩ := List.mem_flatMap.mp hmc
                  dsimp only [childList] at hfj
                  split_ifs at hfj with h1 hsj
                  · rw [List.mem_singleton.mp hfj]
                    have hSj_ne : (S'.filter fun i => expProject I x br i == j) ≠ [] :=
                      List.ne_nil_of_length_pos (of_decide_eq_true h1)
                    obtain ⟨hl, hnn, hm, _, _, _, _⟩ :=
                      hchild_props j (List.mem_range.mp hjm) hSj_ne
                    exact ⟨hSj_ne, hS'_nd.filter _,
                      fun i hi => hS'_lt i (List.mem_of_mem_filter hi),
                      hl, hnn, of_decide_eq_true hsj, hm⟩
                  · simp at hfj
                  · simp at hfj
                · exact hrest_wf fr hmr
              · simp only [Bool.false_eq_true, false_or]
                constructor
                · rintro ⟨fr, hfr_mem, hsol⟩
                  rcases List.mem_append.mp hfr_mem with hmc | hmr
                  · obtain ⟨j, hjm, hfj⟩ := List.mem_flatMap.mp hmc
                    dsimp only [childList] at hfj
                    split_ifs at hfj with h1 _
                    · rw [List.mem_singleton.mp hfj] at hsol
                      have hSj_ne : (S'.filter fun i => expProject I x br i == j) ≠ [] :=
                        List.ne_nil_of_length_pos (of_decide_eq_true h1)
                      obtain ⟨_, _, _, hge_x, hsat_o, _, _⟩ :=
                        hchild_props j (List.mem_range.mp hjm) hSj_ne
                      rcases hsol with ⟨y, hya, hyb, hyj, hysj⟩
                      have hyx : ∀ r : Fin I.numProjects, ((x.getD r.val 0 : ℚ) : ℝ) ≤ y r :=
                        fun r => (Rat.cast_le.mpr (hge_x r.val r.isLt)).trans (hyj r)
                      refine ⟨(S, x), List.mem_cons_self, y, hya, hyb, hyx, fun i hi => ?_⟩
                      by_cases hi' : i ∈ S'
                      · by_cases hij : expProject I x br i = j
                        · exact hysj i (List.mem_filter.mpr ⟨hi', beq_iff_eq.mpr hij⟩)
                        · obtain ⟨he_lt, _, _⟩ := hexp_spec i hi'
                          let bad : Fin I.numProjects := ⟨expProject I x br i, he_lt⟩
                          refine (Finset.card_le_card (t := {bad}) fun r hr => ?_).trans (by simp)
                          by_contra hne
                          have hrne : r.val ≠ expProject I x br i :=
                            fun h => hne (Finset.mem_singleton.mpr (Fin.ext h))
                          have hge : (((I.demands.getD i []).getD r.val 0 : ℚ) : ℝ) ≤ y r :=
                            (Rat.cast_le.mpr (hsat_o i hi' hij r.val r.isLt hrne)).trans (hyj r)
                          exact not_lt.mpr hge (Finset.mem_filter.mp hr).2
                      · exact hsat_removed y hyx i hi hi'
                    · simp at hfj
                    · simp at hfj
                  · exact ⟨fr, List.mem_cons_of_mem _ hmr, hsol⟩
                · rintro ⟨fr, hfr_mem, hsol⟩
                  rcases List.mem_cons.mp hfr_mem with rfl | hmr
                  · rcases hsol with ⟨y, hya, hyb, hyx, hys⟩
                    by_cases hex_sat : ∃ iStar ∈ S',
                      ∃ (hj : expProject I x br iStar < I.numProjects),
                        (((I.demands.getD iStar []).getD (expProject I x br iStar) 0 : ℚ) : ℝ) ≤
                          y ⟨expProject I x br iStar, hj⟩
                    · obtain ⟨iStar, hiStar, hjm, hy_exp⟩ := hex_sat
                      set j := expProject I x br iStar
                      set Sj := S'.filter fun i => expProject I x br i == j
                      have hiStar_Sj : iStar ∈ Sj :=
                        List.mem_filter.mpr ⟨hiStar, beq_self_eq_true j⟩
                      have hSj_ne : Sj ≠ [] := List.ne_nil_of_mem hiStar_Sj
                      have hSj_1 : 1 ≤ Sj.length := List.length_pos_iff.mpr hSj_ne
                      have hyj_gap : (br : ℝ) / 2 < y ⟨j, hjm⟩ - ((x.getD j 0 : ℚ) : ℝ) := by
                        have hq := (hexp_spec iStar hiStar).2.1
                        have hr : (br : ℝ) / 2 <
                            (((I.demands.getD iStar []).getD j 0 : ℚ) : ℝ) -
                              ((x.getD j 0 : ℚ) : ℝ) := by
                          exact_mod_cast hq
                        linarith
                      have hsum_diff : ∑ r : Fin I.numProjects,
                          (y r - ((x.getD r.val 0 : ℚ) : ℝ)) ≤ (br : ℝ) := by
                        have hsum_x : ∑ r : Fin I.numProjects, ((x.getD r.val 0 : ℚ) : ℝ) =
                            (x.sum : ℝ) := by
                          rw [← RatBudgetInstance.totalBudget_listToRealAlloc hx_len,
                            totalBudget_eq_sum]; rfl
                        rw [Finset.sum_sub_distrib, hsum_x, ← totalBudget_eq_sum]
                        have : (br : ℝ) = 1 - (x.sum : ℝ) := by simp [br]
                        linarith
                      have hy_others : ∀ i ∈ S', expProject I x br i ≠ j →
                          ∀ r : Fin I.numProjects, r.val ≠ expProject I x br i →
                            (((I.demands.getD i []).getD r.val 0 : ℚ) : ℝ) ≤ y r := by
                        intro i hi hne_j r hrne
                        obtain ⟨hji_m, hji_gap, _⟩ := hexp_spec i hi
                        let ji : Fin I.numProjects := ⟨expProject I x br i, hji_m⟩
                        have hne_fin : ji ≠ ⟨j, hjm⟩ := fun h => hne_j (congrArg Fin.val h)
                        have hpair_le :
                            (y ji - ((x.getD ji.val 0 : ℚ) : ℝ)) +
                            (y ⟨j, hjm⟩ - ((x.getD j 0 : ℚ) : ℝ)) ≤ (br : ℝ) := by
                          rw [← Finset.sum_pair (f := fun u : Fin I.numProjects =>
                            y u - ((x.getD u.val 0 : ℚ) : ℝ)) hne_fin]
                          exact (Finset.sum_le_univ_sum_of_nonneg
                            fun u => sub_nonneg.mpr (hyx u)).trans hsum_diff
                        have hji_gap_r : (br : ℝ) / 2 <
                            (((I.demands.getD i []).getD ji.val 0 : ℚ) : ℝ) -
                              ((x.getD ji.val 0 : ℚ) : ℝ) := by
                          exact_mod_cast hji_gap
                        have hy_fail_ji :
                            y ji < (((I.demands.getD i []).getD ji.val 0 : ℚ) : ℝ) :=
                          by linarith
                        by_contra hy_fail_r
                        have hr_ne_ji : r ≠ ji := fun h => hrne (congrArg Fin.val h)
                        have hsub : ({r, ji} : Finset _) ⊆ Finset.univ.filter
                            (fun u : Fin I.numProjects =>
                              y u < (((I.demands.getD i []).getD u.val 0 : ℚ) : ℝ)) := by
                          intro u hu
                          rcases Finset.mem_insert.mp hu with rfl | hu'
                          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hy_fail_r⟩
                          · rw [Finset.mem_singleton.mp hu']
                            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_fail_ji⟩
                        have hc := (Finset.card_le_card hsub).trans (hys i (hS'_sub i hi))
                        rw [Finset.card_pair hr_ne_ji] at hc; omega
                      obtain ⟨hxj_l, _, _, _, _, _, hxj_le_y⟩ := hchild_props j hjm hSj_ne
                      have hyj := hxj_le_y y hyx hy_others ⟨iStar, hiStar_Sj, hy_exp⟩
                      set xj := expChildAlloc I x br S' j
                      have hxj_s : xj.sum ≤ 1 := by
                        have hr : (xj.sum : ℝ) ≤ totalBudget y := by
                          rw [← RatBudgetInstance.totalBudget_listToRealAlloc hxj_l]
                          simp only [totalBudget_eq_sum]; exact Finset.sum_le_sum fun r _ => hyj r
                        exact_mod_cast hr.trans hyb
                      refine ⟨(Sj, xj), List.mem_append_left _ ?_, y, hya, hyb, hyj,
                        fun i hi => hys i (hS'_sub i (List.mem_of_mem_filter hi))⟩
                      refine List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hjm, ?_⟩
                      dsimp only [childList]
                      change _ ∈ (if decide (1 ≤ Sj.length) = true then
                        (if decide (xj.sum ≤ 1) = true then [(Sj, xj)] else []) else [])
                      simp [hSj_1, hxj_s]
                    · exfalso
                      push Not at hex_sat
                      have hall_nonexp : ∀ i ∈ S', ∀ r : Fin I.numProjects,
                          r.val ≠ expProject I x br i →
                            (((I.demands.getD i []).getD r.val 0 : ℚ) : ℝ) ≤ y r := by
                        intro i hi r hrne
                        obtain ⟨hji_m, _, _⟩ := hexp_spec i hi
                        have hfail_exp := hex_sat i hi hji_m
                        by_contra hfail_r
                        let ji : Fin I.numProjects := ⟨expProject I x br i, hji_m⟩
                        have hne : r ≠ ji := fun h => hrne (congrArg Fin.val h)
                        have hsub : ({r, ji} : Finset _) ⊆ Finset.univ.filter
                            (fun u : Fin I.numProjects =>
                              y u < (((I.demands.getD i []).getD u.val 0 : ℚ) : ℝ)) := by
                          intro u hu
                          rcases Finset.mem_insert.mp hu with rfl | hu'
                          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hfail_r⟩
                          · rw [Finset.mem_singleton.mp hu']
                            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfail_exp⟩
                        have hc := (Finset.card_le_card hsub).trans (hys i (hS'_sub i hi))
                        rw [Finset.card_pair hne] at hc; omega
                      have hy0 := hx0_le_y y hyx hall_nonexp
                      have hr : (x0.sum : ℝ) ≤ totalBudget y := by
                        rw [← RatBudgetInstance.totalBudget_listToRealAlloc hx0_l]
                        simp only [totalBudget_eq_sum]; exact Finset.sum_le_sum fun r _ => hy0 r
                      exact hx0_s (by exact_mod_cast hr.trans hyb)
                  · exact ⟨fr, List.mem_append_right _ hmr, hsol⟩
              · rw [stackPot_append, hstk_pot, hfr_pot_eq]
                nlinarith

/-- Exact correctness of `decideTightAllButOne` (`techreport.tex:864-999`). -/
theorem decideTightAllButOne_eq_true_iff (I : RatBudgetInstance) :
    decideTightAllButOne I = true ↔ I ∈ TightAllAgentsSatAllButOne := by
  classical
  unfold decideTightAllButOne
  by_cases hcond : (I.isTightBool && decide (1 ≤ I.numProjects)) = true
  · rw [ite_eq_left hcond]
    simp only [Bool.and_eq_true, RatBudgetInstance.isTightBool_eq_true_iff,
      decide_eq_true_eq] at hcond
    obtain ⟨htight, hm1⟩ := hcond
    by_cases hn0 : I.demands.length = 0
    · rw [ite_eq_left (beq_iff_eq.mpr hn0)]
      simp only [true_iff]
      refine ⟨htight.1, htight, hm1, 0, isBudgetFeasible_zero I.numProjects, fun i => ?_⟩
      exact absurd i.isLt (by simp [RatBudgetInstance.numAgents_eq_length, hn0])
    · have hn0b : (I.demands.length == 0) = false := beq_eq_false_iff_ne.mpr hn0
      rw [hn0b]; simp only [Bool.false_eq_true, ↓reduceIte]
      let init : BranchState :=
        (false, [(List.range I.demands.length, List.replicate I.numProjects 0)])
      have hinit_wf : ∀ fr ∈ init.2, FrameWF I fr := by
        intro fr hfr
        rw [List.mem_singleton.mp hfr]
        refine ⟨by simp [hn0], List.nodup_range, fun i hi => List.mem_range.mp hi,
          List.length_replicate, fun q hq => by rw [List.eq_of_mem_replicate hq],
          by simp, fun q hq => Or.inl (List.eq_of_mem_replicate hq)⟩
      have hinit_pot : stackPot (maxInputDen I) init.2 = (branchStepBound I : ℝ) := by
        have hne : List.range I.demands.length ≠ [] := by simp [hn0]
        have hn1 : (1 : ℝ) ≤ (I.demands.length : ℝ) := by exact_mod_cast (by omega : 1 ≤ _)
        have hQ1 : (1 : ℝ) ≤ (maxInputDen I : ℝ) := by exact_mod_cast maxInputDen_pos I
        have hQ6 : (1 : ℝ) ≤ ((maxInputDen I : ℝ) ^ 2) ^ 3 :=
          one_le_pow₀ (one_le_pow₀ hQ1)
        simp only [init, stackPot_singleton,
          framePot_of_ne_nil (fr := (List.range I.demands.length, List.replicate I.numProjects 0))
            hne,
          List.length_range, List.sum_replicate, nsmul_zero, sub_zero, Rat.cast_one, one_mul,
          branchStepBound_eq_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
        rw [max_eq_right (by nlinarith)]
        ring
      have hiter : ∀ t : ℕ,
          let st := (branchStep I)^[t] init
          (∀ fr ∈ st.2, FrameWF I fr) ∧
          ((st.1 = true ∨ ∃ fr ∈ st.2, FrameSolvable I fr) ↔
            FrameSolvable I (List.range I.demands.length, List.replicate I.numProjects 0)) ∧
          (st.2 = [] ∨
            stackPot (maxInputDen I) st.2 ≤ (branchStepBound I : ℝ) - (t : ℝ)) := by
        intro t; induction t with
        | zero =>
          simp only [Function.iterate_zero_apply, hinit_pot, Nat.cast_zero, sub_zero]
          refine ⟨hinit_wf, ?_, Or.inr le_rfl⟩
          simp [init]
        | succ s ih =>
          obtain ⟨hwf_s, hiff_s, hpot_s⟩ := ih
          obtain ⟨hwf_n, hiff_n, hpot_n⟩ := branchStep_invariant htight _ hwf_s
          dsimp only
          rw [Function.iterate_succ_apply']
          refine ⟨hwf_n, hiff_n.trans hiff_s, ?_⟩
          rcases hpot_s with hnil | hle
          · left
            set st_s := (branchStep I)^[s] init
            rcases hst : st_s with ⟨b, stk⟩
            have hstk : stk = [] := by simpa [hst] using hnil
            subst hstk
            cases b <;> simp [branchStep]
          · rcases hpot_n with hnil | hdec
            · exact Or.inl hnil
            · right; push_cast; linarith
      obtain ⟨hwf_end, hiff_end, hpot_end⟩ := hiter (branchStepBound I)
      set stEnd := (branchStep I)^[branchStepBound I] init
      have hend_nil : stEnd.2 = [] := by
        rcases hpot_end with hnil | hle
        · exact hnil
        · by_contra hne
          have hlen1 : (1 : ℝ) ≤ (stEnd.2.length : ℝ) := by
            exact_mod_cast (List.length_pos_iff.mpr hne)
          have hge := length_le_stackPot (Q := maxInputDen I) (fun fr h => (hwf_end fr h).1)
          linarith
      have hend_iff : stEnd.1 = true ↔
          FrameSolvable I (List.range I.demands.length, List.replicate I.numProjects 0) := by
        simpa [hend_nil] using hiff_end
      rw [hend_iff]
      constructor
      · rintro ⟨y, hya, hyb, _, hys⟩
        refine ⟨htight.1, htight, hm1, y, ⟨hya, hyb⟩, fun i => ?_⟩
        rw [BudgetDivisionInstance.satisfies_iff_covers, Nat.cast_one, covers_allButOne_iff]
        have hc := hys i.val (List.mem_range.mpr i.isLt)
        have hcongr : (Finset.univ.filter fun j : Fin I.numProjects =>
            y j < (I.toRealInstance htight.1).demand i j) =
          (Finset.univ.filter fun j : Fin I.numProjects =>
            y j < (((I.demands.getD i.val []).getD j.val 0 : ℚ) : ℝ)) := by
          have hil : i.val < I.demands.length := i.isLt
          have hri : I.demands.getD i.val [] = I.demands[i.val] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil, Option.getD_some]
          ext j; simp only [Finset.mem_filter, RatBudgetInstance.toRealInstance_demand,
            RatBudgetInstance.demandAt_eq_row_getD hil, hri]
        rwa [hcongr]
      · rintro ⟨_, _, _, y, ⟨hya, hyb⟩, hys⟩
        refine ⟨y, hya, hyb, fun j => ?_, fun i hi => ?_⟩
        · have h0 : (List.replicate I.numProjects (0 : ℚ)).getD j.val 0 = 0 := by
            simp [List.getD_eq_getElem?_getD, j.isLt]
          rw [h0]; simpa using hya j
        · have hil : i < I.demands.length := List.mem_range.mp hi
          have hsi := hys ⟨i, hil⟩
          rw [BudgetDivisionInstance.satisfies_iff_covers, Nat.cast_one,
            covers_allButOne_iff] at hsi
          have hri : I.demands.getD i [] = I.demands[i] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil, Option.getD_some]
          have hcongr : (Finset.univ.filter fun j : Fin I.numProjects =>
              y j < (((I.demands.getD i []).getD j.val 0 : ℚ) : ℝ)) =
            (Finset.univ.filter fun j : Fin I.numProjects =>
              y j < (I.toRealInstance htight.1).demand ⟨i, hil⟩ j) := by
            ext j; simp only [Finset.mem_filter, RatBudgetInstance.toRealInstance_demand,
              RatBudgetInstance.demandAt_eq_row_getD hil, hri]
          rwa [hcongr]
  · have hcf : (I.isTightBool && decide (1 ≤ I.numProjects)) = false :=
      Bool.eq_false_iff.mpr hcond
    rw [hcf]; simp only [Bool.false_eq_true, ↓reduceIte, false_iff]
    rintro ⟨_, ht, hm, _⟩
    exact hcond (by simp [(RatBudgetInstance.isTightBool_eq_true_iff I).mpr ht, hm])

/-! ### Certified polynomial-time complexity of `decideTightAllButOne` under `encRatBudgetUnary` -/

private abbrev StepF := (RatBudgetInstance × BranchState) × BranchFrame
private abbrev StepFU := StepF × ℕ
private abbrev encStepIn : RatBudgetInstance × BranchState ↪ List Bool :=
  encPair encRatBudgetInstance encBranchState
private abbrev encStepF : StepF ↪ List Bool := encPair encStepIn encBranchFrame
private abbrev encStepFU : StepFU ↪ List Bool := encPair encStepF encUnary

private lemma computableInPolyTime_branchStep :
    ComputableInPolyTime (fun p : RatBudgetInstance × BranchState => branchStep p.1 p.2)
      (encPair encRatBudgetInstance encBranchState) encBranchState := by
  have hp2 := snd encRatBudgetInstance encBranchState
  have hfound := (fst encBool (encList encBranchFrame)).comp hp2
  have hstk := (snd encBool (encList encBranchFrame)).comp hp2
  have hhead : ComputableInPolyTime (fun p : RatBudgetInstance × BranchState => p.2.2.head?)
      encStepIn (encOption encBranchFrame) :=
    (findWithInput (test := fun _ _ => true) hstk (const true)).of_enc_eq fun p => by
      simp only [Function.comp_apply]; cases p.2.2 <;> rfl
  have hq1 := fst encStepIn encBranchFrame; have hq2 := snd encStepIn encBranchFrame
  have hI := (fst encRatBudgetInstance encBranchState).comp hq1
  have hrest := listDropWithInput (hstk.comp hq1) (const 1)
  have hS := (fst (encList encUnary) (encList encRat)).comp hq2
  have hx := (snd (encList encUnary) (encList encRat)).comp hq2
  have hm := encRatBudgetInstance_numProjects_polyTime hI
  have hdem := encRatBudgetInstance_demands_polyTime hI
  have hbr := rat_sub' (const (1 : ℚ)) (computableInPolyTime_rat_listSum' hx)
  have hs1 := fst encStepF encUnary; have hsi := snd encStepF encUnary
  have ht1 := fst encStepFU encUnary; have ht2 := snd encStepFU encUnary
  have hIJ := hI.comp hs1; have hxJ := hx.comp hs1; have hbrJ := hbr.comp hs1
  have hmJ := hm.comp hs1; have hdemJ := hdem.comp hs1
  have hd_ij := listGetDWithInput (listGetDWithInput (hdemJ.comp ht1) (hsi.comp ht1) ([] : List ℚ))
    ht2 (0 : ℚ)
  have hx_j := listGetDWithInput (hxJ.comp ht1) ht2 (0 : ℚ)
  have hS' : ComputableInPolyTime
      (fun q : StepF => q.2.1.filter fun i => decide (2 ≤ (unsatList q.1.1 q.2.2 i).length))
      encStepF (encList encUnary) := by
    have hfl := filterWithInput (test := fun (s : StepFU) (j : ℕ) =>
        decide (s.1.2.2.getD j 0 < (s.1.1.1.demands.getD s.2 []).getD j 0))
      (range.comp hmJ) ((rat_lt' hx_j hd_ij).of_enc_eq fun _ => rfl)
    exact (filterWithInput (test := fun (q : StepF) (i : ℕ) =>
      decide (2 ≤ (unsatList q.1.1 q.2.2 i).length))
      hS (unary_le' (const 2) ((length_list encUnary).comp hfl))).of_enc_eq fun _ => rfl
  have hbc2 : ComputableInPolyTime
      (fun q : StepF => (q.2.1.filter fun i => decide (2 ≤ (unsatList q.1.1 q.2.2 i).length)).all
        fun i => (List.range q.1.1.numProjects).all fun j =>
          decide ((q.1.1.demands.getD i []).getD j 0 ≤ q.2.2.getD j 0) ||
            decide (q.2.2.getD j 0 + (1 - q.2.2.sum) < (q.1.1.demands.getD i []).getD j 0))
      encStepF encBool :=
    (allWithInput hS' (allWithInput (test := fun (s : StepFU) (j : ℕ) =>
        decide ((s.1.1.1.demands.getD s.2 []).getD j 0 ≤ s.1.2.2.getD j 0) ||
          decide (s.1.2.2.getD j 0 + (1 - s.1.2.2.sum) < (s.1.1.1.demands.getD s.2 []).getD j 0))
      (range.comp hmJ) ((bool_or' (rat_le' hd_ij hx_j)
        (rat_lt' (rat_add' hx_j (hbrJ.comp ht1)) hd_ij)).of_enc_eq fun _ => rfl))).of_enc_eq
      fun _ => rfl
  have hfindGood : ComputableInPolyTime
      (fun q : StepF => (q.2.1.filter fun i => decide (2 ≤ (unsatList q.1.1 q.2.2 i).length)).find?
        fun i => ratIsGoodPart q.1.1 q.2.2 (1 - q.2.2.sum) i) encStepF (encOption encUnary) := by
    have hp := computableInPolyTime_ratGreedyPart.comp ((hIJ.prod hxJ).prod hsi)
    have hresFn : ComputableInPolyTime (fun t : StepFU × ℕ =>
        ratResDem t.1.1.1.1 t.1.1.2.2 t.1.2 t.2) (encPair encStepFU encUnary) encRat :=
      (computableInPolyTime_ratResDem.comp
        ((((hIJ.comp ht1).prod (hxJ.comp ht1)).prod (hsi.comp ht1)).prod ht2)).of_enc_eq
        fun _ => rfl
    have hsA := computableInPolyTime_rat_listSum' (mapWithInput
      (f := fun (s : StepFU) j => ratResDem s.1.1.1 s.1.2.2 s.2 j)
      ((fst (encList encUnary) (encList encUnary)).comp hp) hresFn)
    have hsB := computableInPolyTime_rat_listSum' (mapWithInput
      (f := fun (s : StepFU) j => ratResDem s.1.1.1 s.1.2.2 s.2 j)
      ((snd (encList encUnary) (encList encUnary)).comp hp) hresFn)
    have hgoodTest : ComputableInPolyTime
        (fun s : StepFU => ratIsGoodPart s.1.1.1 s.1.2.2 (1 - s.1.2.2.sum) s.2)
        encStepFU encBool := by
      refine (bool_and' (rat_le' hbrJ (rat_add' (rat_add' hsA hsA) (rat_add' hsA hsA)))
        (rat_le' hbrJ (rat_add' (rat_add' hsB hsB) (rat_add' hsB hsB)))).of_enc_eq fun _ => ?_
      rw [ratIsGoodPart_eq_and]
      have h4 : ∀ a b : ℚ, decide (a / 4 ≤ b) = decide (a ≤ (b + b) + (b + b)) := fun _ _ =>
        decide_eq_decide.mpr ⟨fun h => by linarith, fun h => by linarith⟩
      simp only [Function.comp_apply, h4]
    exact findWithInput (test := fun (q : StepF) (i : ℕ) =>
      ratIsGoodPart q.1.1 q.2.2 (1 - q.2.2.sum) i) hS' hgoodTest
  have hS'J := hS'.comp hs1; have hrestJ := hrest.comp hs1
  have hexpBranch : ComputableInPolyTime
      (fun q : StepF =>
        let S' := q.2.1.filter fun i => decide (2 ≤ (unsatList q.1.1 q.2.2 i).length)
        let br := 1 - q.2.2.sum
        if decide ((forceAllExceptExp q.1.1 q.2.2 br S').sum ≤ 1) then ((true, []) : BranchState)
        else (false, ((List.range q.1.1.numProjects).flatMap fun j =>
          let Sj := S'.filter fun i => expProject q.1.1 q.2.2 br i == j
          if decide (1 ≤ Sj.length) then
            let xj := expChildAlloc q.1.1 q.2.2 br S' j
            if decide (xj.sum ≤ 1) then [(Sj, xj)] else []
          else []) ++ q.1.2.2.drop 1)) encStepF encBranchState := by
    have hx0 := computableInPolyTime_forceAllExceptExp.comp (((hI.prod hx).prod hbr).prod hS')
    have htest : ComputableInPolyTime (fun t : StepFU × ℕ =>
        expProject t.1.1.1.1 t.1.1.2.2 (1 - t.1.1.2.2.sum) t.2 == t.1.2)
        (encPair encStepFU encUnary) encBool :=
      (unary_beq (computableInPolyTime_expProject.comp
        ((((hIJ.comp ht1).prod (hxJ.comp ht1)).prod (hbrJ.comp ht1)).prod ht2))
        (hsi.comp ht1)).of_enc_eq fun _ => by simp
    have hSj := (filterWithInput (test := fun (r : StepFU) i =>
      expProject r.1.1.1 r.1.2.2 (1 - r.1.2.2.sum) i == r.2) hS'J htest).of_enc_eq fun _ => rfl
    have hoth := (filterWithInput (test := fun (r : StepFU) i =>
      !(expProject r.1.1.1 r.1.2.2 (1 - r.1.2.2.sum) i == r.2)) hS'J
      (bool_not.comp htest)).of_enc_eq fun _ => rfl
    let baseFn (r : StepFU) : List ℚ := forceAllExceptExp r.1.1.1 r.1.2.2 (1 - r.1.2.2.sum)
      ((r.1.2.1.filter fun i => decide (2 ≤ (unsatList r.1.1.1 r.1.2.2 i).length)).filter
        fun i => !(expProject r.1.1.1 r.1.2.2 (1 - r.1.2.2.sum) i == r.2))
    have hbase : ComputableInPolyTime baseFn encStepFU (encList encRat) :=
      (computableInPolyTime_forceAllExceptExp.comp
        (((hIJ.prod hxJ).prod hbrJ).prod hoth)).of_enc_eq fun _ => rfl
    have hdj : ComputableInPolyTime (fun t : StepFU × ℕ =>
        (t.1.1.1.1.demands.getD t.2 []).getD t.1.2 0) (encPair encStepFU encUnary) encRat :=
      (listGetDWithInput (listGetDWithInput (hdemJ.comp ht1) ht2 ([] : List ℚ))
        (hsi.comp ht1) (0 : ℚ)).of_enc_eq fun _ => rfl
    have hminE := computableInPolyTime_ratListMin0.comp (mapWithInput
      (f := fun (r : StepFU) i => (r.1.1.1.demands.getD i []).getD r.2 0) hSj hdj)
    let maxFn (r : StepFU) : ℚ := ratListMaxInit ((baseFn r).getD r.2 0)
      [ratListMin0 (((r.1.2.1.filter fun i =>
        decide (2 ≤ (unsatList r.1.1.1 r.1.2.2 i).length)).filter
          fun i => expProject r.1.1.1 r.1.2.2 (1 - r.1.2.2.sum) i == r.2).map
            fun i => (r.1.1.1.demands.getD i []).getD r.2 0)]
    have hmaxJ : ComputableInPolyTime maxFn encStepFU encRat :=
      (computableInPolyTime_ratListMaxInit.comp
        ((listGetDWithInput hbase hsi (0 : ℚ)).prod
          (cons' hminE (const ([] : List ℚ))))).of_enc_eq fun _ => rfl
    have hxj : ComputableInPolyTime (fun r : StepFU => expChildAlloc r.1.1.1 r.1.2.2
        (1 - r.1.2.2.sum)
        (r.1.2.1.filter fun i => decide (2 ≤ (unsatList r.1.1.1 r.1.2.2 i).length)) r.2)
        encStepFU (encList encRat) :=
      (mapWithInput (f := fun (r : StepFU) col => if col == r.2 then maxFn r
          else (baseFn r).getD col 0) (range.comp hmJ)
        ((ite (unary_beq ht2 (hsi.comp ht1)) (hmaxJ.comp ht1)
          (listGetDWithInput (hbase.comp ht1) ht2 (0 : ℚ))).of_enc_eq fun _ => rfl)).of_enc_eq
        fun _ => rfl
    have hnilC : ComputableInPolyTime (fun _ : StepFU => ([] : List BranchFrame))
        encStepFU (encList encBranchFrame) := const []
    let chFn (q : StepF) (j : ℕ) : List BranchFrame :=
      let S' := q.2.1.filter fun i => decide (2 ≤ (unsatList q.1.1 q.2.2 i).length)
      let Sj := S'.filter fun i => expProject q.1.1 q.2.2 (1 - q.2.2.sum) i == j
      if decide (1 ≤ Sj.length) then
        let xj := expChildAlloc q.1.1 q.2.2 (1 - q.2.2.sum) S' j
        if decide (xj.sum ≤ 1) then [(Sj, xj)] else []
      else []
    have hch := flatMapWithInput (f := chFn) (range.comp hm)
      ((ite (unary_le' (const 1) ((length_list encUnary).comp hSj))
        (ite (rat_le' (computableInPolyTime_rat_listSum' hxj) (const (1 : ℚ)))
          (cons' (hSj.prod hxj) hnilC) hnilC) hnilC).of_enc_eq fun _ => rfl)
    exact (ite (rat_le' (computableInPolyTime_rat_listSum' hx0) (const (1 : ℚ)))
      (const ((true, []) : BranchState))
      ((const false).prod (listAppend' hch hrest))).of_enc_eq fun _ => rfl
  let goodFn (q : StepF) (i : ℕ) : BranchState :=
    let S' := q.2.1.filter fun u => decide (2 ≤ (unsatList q.1.1 q.2.2 u).length)
    let p := ratGreedyPart q.1.1 q.2.2 i
    let x1 := raiseOnSet q.1.1 q.2.2 i p.1; let x2 := raiseOnSet q.1.1 q.2.2 i p.2
    (false, (if decide (x1.sum ≤ 1) then [(S', x1)] else []) ++
      (if decide (x2.sum ≤ 1) then [(S', x2)] else []) ++ q.1.2.2.drop 1)
  have hgoodBranch : ComputableInPolyTime (fun r : StepFU => goodFn r.1 r.2)
      encStepFU encBranchState := by
    have hp := computableInPolyTime_ratGreedyPart.comp ((hIJ.prod hxJ).prod hsi)
    have hu1 := fst (encPair encStepFU encUnary) encUnary
    have hu2 := snd (encPair encStepFU encUnary) encUnary
    have hraise : ∀ {fJ : StepFU → List ℕ}, ComputableInPolyTime fJ encStepFU (encList encUnary) →
        ComputableInPolyTime (fun r : StepFU => raiseOnSet r.1.1.1 r.1.2.2 r.2 (fJ r))
          encStepFU (encList encRat) := fun {fJ} hfJ =>
      (mapWithInput (f := fun (r : StepFU) col => if (fJ r).any (· == col) then
          (r.1.1.1.demands.getD r.2 []).getD col 0 else r.1.2.2.getD col 0) (range.comp hmJ)
        ((ite (anyWithInput (test := fun t u => u == t.2) (hfJ.comp ht1)
              (unary_beq hu2 (ht2.comp hu1))) hd_ij hx_j).of_enc_eq fun _ => rfl)).of_enc_eq
        fun _ => rfl
    have hx1 := hraise ((fst (encList encUnary) (encList encUnary)).comp hp)
    have hx2 := hraise ((snd (encList encUnary) (encList encUnary)).comp hp)
    have hnilG : ComputableInPolyTime (fun _ : StepFU => ([] : List BranchFrame))
        encStepFU (encList encBranchFrame) := const []
    have hc1 := ite (rat_le' (computableInPolyTime_rat_listSum' hx1) (const (1 : ℚ)))
      (cons' (hS'J.prod hx1) hnilG) hnilG
    have hc2 := ite (rat_le' (computableInPolyTime_rat_listSum' hx2) (const (1 : ℚ)))
      (cons' (hS'J.prod hx2) hnilG) hnilG
    exact ((const false).prod (listAppend' (listAppend' hc1 hc2) hrestJ)).of_enc_eq fun _ => rfl
  have hbody := ite (unary_beq ((length_list encUnary).comp hS') (const 0))
    (const ((true, []) : BranchState))
    (ite hbc2 ((const false).prod hrest)
      (optionElimWithInput (body := goodFn) hfindGood hexpBranch hgoodBranch))
  exact (ite hfound (const ((true, []) : BranchState))
    (optionElimWithInput hhead (const ((false, []) : BranchState)) hbody)).of_enc_eq fun p => by
      unfold branchStep; simp only [Function.comp_apply]; rfl

/-- **Theorem 5 (polynomial-time certificate under unary numerical encoding)**
(`\label{thm:mminus1p}`, `techreport.tex:864-999`): `decideTightAllButOne` runs in polynomial time
on a multi-tape Turing machine with respect to `encRatBudgetUnary`. -/
theorem computableInPolyTime_decideTightAllButOne :
    ComputableInPolyTime decideTightAllButOne encRatBudgetUnary encBool := by
  have htoBin := computableInPolyTime_budgetUnary_to_binary
  have htightB := RatBudgetInstance.computableInPolyTime_isTightBool.comp htoBin
  have hm : ComputableInPolyTime RatBudgetInstance.numProjects encRatBudgetUnary encUnary :=
    encRatBudgetUnary_numProjects_polyTime id'
  have hn := (length_list (encList encRatUnary)).comp (encRatBudgetUnary_demands_polyTime id')
  have hguard := bool_and' htightB (unary_le' (const 1) hm)
  let active (I : RatBudgetInstance) : Bool :=
    I.isTightBool && decide (1 ≤ I.numProjects) && !(I.demands.length == 0)
  have hactive := bool_and' hguard (bool_not.comp (unary_beq hn (const 0)))
  have hcount : ComputableInPolyTime
      (fun I : RatBudgetInstance => if active I then branchStepBound I else 0)
      encRatBudgetUnary encUnary :=
    (ite hactive
      (unary_mul' (unary_mul' (const 10) hn)
        ((unary_pow 6).comp computableInPolyTime_maxInputDen))
      (const 0)).of_enc_eq fun _ => rfl
  have hinit : ComputableInPolyTime
      (fun I : RatBudgetInstance =>
        if active I then
          ((false, [(List.range I.demands.length, List.replicate I.numProjects 0)]) : BranchState)
        else (false, []))
      encRatBudgetUnary encBranchState :=
    (ite hactive
      ((const false).prod
        (cons' ((range.comp hn).prod (replicate (encA := encRat) hm (const (0 : ℚ))))
          (const ([] : List BranchFrame))))
      (const ((false, []) : BranchState))).of_enc_eq fun _ => rfl
  let inv (I : RatBudgetInstance) (t : ℕ) (st : BranchState) : Prop :=
    if active I then
      (∀ fr ∈ st.2, FrameWF I fr) ∧
      stackPot (maxInputDen I) st.2 ≤ (branchStepBound I : ℝ)
    else st = (false, [])
  have hbase : ∀ I : RatBudgetInstance, inv I 0
      (if active I then (false, [(List.range I.demands.length, List.replicate I.numProjects 0)])
       else (false, [])) := by
    intro I; dsimp [inv]
    by_cases ha : active I = true
    · simp only [ha, ↓reduceIte]
      have hn0 : I.demands.length ≠ 0 := fun h0 => by simp [active, h0] at ha
      have hne : List.range I.demands.length ≠ [] := by simp [hn0]
      have hn1 : (1 : ℝ) ≤ (I.demands.length : ℝ) := by exact_mod_cast (by omega : 1 ≤ _)
      have hQ1 : (1 : ℝ) ≤ (maxInputDen I : ℝ) := by exact_mod_cast maxInputDen_pos I
      have hQ6 : (1 : ℝ) ≤ ((maxInputDen I : ℝ) ^ 2) ^ 3 := one_le_pow₀ (one_le_pow₀ hQ1)
      refine ⟨fun fr hfr => ?_, ?_⟩
      · rw [List.mem_singleton.mp hfr]
        exact ⟨hne, List.nodup_range, fun i hi => List.mem_range.mp hi,
          List.length_replicate, fun q hq => by rw [List.eq_of_mem_replicate hq],
          by simp, fun q hq => Or.inl (List.eq_of_mem_replicate hq)⟩
      · simp only [stackPot_singleton,
          framePot_of_ne_nil (fr := (List.range I.demands.length, List.replicate I.numProjects 0))
            hne,
          List.length_range, List.sum_replicate, nsmul_zero, sub_zero, Rat.cast_one, one_mul,
          branchStepBound_eq_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
        rw [max_eq_right (by nlinarith)]
        exact le_of_eq (by ring)
    · have haf : active I = false := Bool.eq_false_iff.mpr ha
      simp [haf]
  have hpres : ∀ (I : RatBudgetInstance) (t : ℕ) (st : BranchState),
      t < (if active I then branchStepBound I else 0) →
      inv I t st → inv I (t + 1) (branchStep I st) := by
    intro I t st ht hinv
    by_cases ha : active I = true
    · simp only [inv, ha, ↓reduceIte] at hinv ⊢
      have htight : I.IsTight := by
        simp only [active, Bool.and_eq_true, RatBudgetInstance.isTightBool_eq_true_iff] at ha
        exact ha.1.1
      obtain ⟨hwf', _, hpot'⟩ := branchStep_invariant htight st hinv.1
      refine ⟨hwf', ?_⟩
      rcases hpot' with hnil | hdec
      · rw [hnil, stackPot_nil]; positivity
      · linarith [hinv.2]
    · have haf : active I = false := Bool.eq_false_iff.mpr ha
      simp [haf] at ht
  let sizeFn (I : RatBudgetInstance) : ℕ :=
    let M := (encRatBudgetUnary I).length + 1
    let M2 := M * M
    let M7 := M2 * M2 * (M2 * M)
    10 * M7 * (26 * M2 + 25) + 10
  have hsize : PolyBounded (fun I => (encRatBudgetUnary I).length) sizeFn := by
    have hM : PolyBounded (fun I : RatBudgetInstance => (encRatBudgetUnary I).length)
        (fun I => (encRatBudgetUnary I).length + 1) :=
      PolyBounded.self.add (.const 1)
    have hM2 := hM.mul hM
    have hM7 := (hM2.mul hM2).mul (hM2.mul hM)
    exact (((PolyBounded.const 10).mul hM7).mul
      (((PolyBounded.const 26).mul hM2).add (.const 25))).add (.const 10)
  have hbound : ∀ (I : RatBudgetInstance) (t : ℕ) (st : BranchState),
      t ≤ (if active I then branchStepBound I else 0) → inv I t st →
      (encBranchState st).length ≤ sizeFn I := by
    intro I t st _ hinv
    set L := (encRatBudgetUnary I).length
    set M := L + 1
    have hsize_eq : sizeFn I = 10 * M ^ 7 * (26 * M ^ 2 + 25) + 10 := by
      dsimp [sizeFn, M, L]; ring
    rw [hsize_eq]
    by_cases ha : active I = true
    · simp only [inv, ha, ↓reduceIte] at hinv
      obtain ⟨hwf, hpot⟩ := hinv
      have hm_le : I.numProjects ≤ L := by
        simp [L, encRatBudgetUnary_apply, encPair_apply, length_frame, encUnary_apply]; omega
      have hn_le : I.demands.length ≤ L :=
        (SizedListEncoding.length_le (encA := encList encRatUnary)
          (encL := encList (encList encRatUnary)) I.demands).trans
          (by simp [L, encRatBudgetUnary_apply, encPair_apply])
      have hQ_le : maxInputDen I ≤ M := maxInputDen_le_length I
      have hstk_len : st.2.length ≤ 10 * M ^ 7 := by
        have hlen_r : (st.2.length : ℝ) ≤ (branchStepBound I : ℝ) :=
          (length_le_stackPot fun fr h => (hwf fr h).1).trans hpot
        have hlen_n : st.2.length ≤ branchStepBound I := by exact_mod_cast hlen_r
        refine hlen_n.trans ?_
        rw [branchStepBound_eq_mul]
        have hnM : I.demands.length ≤ M := by omega
        calc 10 * I.demands.length * maxInputDen I ^ 6
            ≤ 10 * M * M ^ 6 :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 10 hnM) (Nat.pow_le_pow_left hQ_le 6)
          _ = 10 * M ^ 7 := by ring
      have hframe_le : ∀ fr ∈ st.2, (frame (encBranchFrame fr)).length ≤ 26 * M ^ 2 + 25 := by
        intro fr hfr
        obtain ⟨_, hnd, hlt, hxl, _, _, hxm⟩ := hwf fr hfr
        have hS_card : fr.1.length ≤ I.demands.length := by
          classical
          have hsub : fr.1.toFinset ⊆ Finset.range I.demands.length := fun i hi =>
            Finset.mem_range.mpr (hlt i (List.mem_toFinset.mp hi))
          simpa [List.toFinset_card_of_nodup hnd] using Finset.card_le_card hsub
        have hS_enc : (encList encUnary fr.1).length ≤ fr.1.length * (2 * L + 1) := by
          have haux : ∀ l : List ℕ, (∀ i ∈ l, i ≤ L) →
              (encList encUnary l).length ≤ l.length * (2 * L + 1) := by
            intro l; induction l with
            | nil => intro _; simp
            | cons a as ih =>
              intro hle
              have h1 := hle a List.mem_cons_self
              have h2 := ih fun u hu => hle u (List.mem_cons_of_mem _ hu)
              simp only [encList_cons, List.length_append, length_frame, encUnary_apply,
                List.length_replicate, List.length_cons, Nat.add_mul, Nat.one_mul]
              omega
          exact haux fr.1 fun i hi => (hlt i hi).le.trans hn_le
        have hS_M : (encList encUnary fr.1).length ≤ 2 * M ^ 2 := by
          have h1 : fr.1.length ≤ M := hS_card.trans (by omega)
          have h2 : 2 * L + 1 ≤ 2 * M := by omega
          calc (encList encUnary fr.1).length ≤ M * (2 * M) :=
                hS_enc.trans (Nat.mul_le_mul h1 h2)
            _ = 2 * M ^ 2 := by ring
        have hx_enc : (encList encRat fr.2).length ≤ fr.2.length * (4 * L + 9) := by
          have hq_le : ∀ q ∈ fr.2, (encRat q).length ≤ 2 * L + 4 := by
            intro q hq
            rcases hxm q hq with rfl | ⟨row, hrow, hqr⟩
            · have : (encRat 0).length ≤ 4 := by decide
              omega
            · have h1 := length_encRat_le_encRatUnary q
              have h2 := SizedListEncoding.length_elem_le (encA := encRatUnary)
                (encL := encList encRatUnary) row q hqr
              have h3 := SizedListEncoding.length_elem_le (encA := encList encRatUnary)
                (encL := encList (encList encRatUnary)) I.demands row hrow
              have h4 : (encList (encList encRatUnary) I.demands).length ≤ L := by
                simp [L, encRatBudgetUnary_apply, encPair_apply]
              omega
          have haux : ∀ l : List ℚ, (∀ q ∈ l, (encRat q).length ≤ 2 * L + 4) →
              (encList encRat l).length ≤ l.length * (4 * L + 9) := by
            intro l; induction l with
            | nil => intro _; simp
            | cons q qs ih =>
              intro hle
              have h1 := hle q List.mem_cons_self
              have h2 := ih fun u hu => hle u (List.mem_cons_of_mem _ hu)
              simp only [encList_cons, List.length_append, length_frame, List.length_cons,
                Nat.add_mul, Nat.one_mul]
              omega
          exact haux fr.2 hq_le
        have hx_M : (encList encRat fr.2).length ≤ 4 * M ^ 2 + 5 * M := by
          have h1 : fr.2.length ≤ M := by omega
          have h2 : 4 * L + 9 = 4 * M + 5 := by omega
          rw [h2] at hx_enc
          calc (encList encRat fr.2).length ≤ M * (4 * M + 5) :=
                hx_enc.trans (Nat.mul_le_mul_right _ h1)
            _ = 4 * M ^ 2 + 5 * M := by ring
        have hM_le_M2 : M ≤ M ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left M (by omega)
        simp only [length_frame, length_encBranchFrame]
        linarith
      have hlist_enc : (encList encBranchFrame st.2).length ≤
          st.2.length * (26 * M ^ 2 + 25) := by
        have haux : ∀ l : List BranchFrame,
            (∀ fr ∈ l, (frame (encBranchFrame fr)).length ≤ 26 * M ^ 2 + 25) →
            (encList encBranchFrame l).length ≤ l.length * (26 * M ^ 2 + 25) := by
          intro l; induction l with
          | nil => intro _; simp
          | cons fr tl ih =>
            intro hle
            have h1 := hle fr List.mem_cons_self
            have h2 := ih fun u hu => hle u (List.mem_cons_of_mem _ hu)
            simp only [encList_cons, List.length_append, List.length_cons, Nat.add_mul,
              Nat.one_mul]
            omega
        exact haux st.2 hframe_le
      have htot := hlist_enc.trans (Nat.mul_le_mul_right _ hstk_len)
      rw [length_encBranchState]
      omega
    · have haf : active I = false := Bool.eq_false_iff.mpr ha
      simp only [inv, haf, Bool.false_eq_true, ↓reduceIte] at hinv
      rw [hinv]
      have : (encBranchState (false, [])).length = 3 := rfl
      rw [this]; omega
  have hloop := (iterateWith_spec htoBin hcount hinit computableInPolyTime_branchStep
    inv hbase hpres hsize hbound).1.fst'
  refine (ite hguard (ite (unary_beq hn (const 0)) (const true) hloop) (const false)).of_enc_eq
    fun I => ?_
  unfold decideTightAllButOne
  simp only [Function.comp_apply]
  by_cases hg : (I.isTightBool && decide (1 ≤ I.numProjects)) = true
  · simp only [hg, ↓reduceIte]
    by_cases hn0 : (I.demands.length == 0) = true
    · simp only [hn0, ↓reduceIte]
    · have hn0f : (I.demands.length == 0) = false := Bool.eq_false_iff.mpr hn0
      have ha : active I = true := by simp [active, hg, hn0f]
      simp only [hn0f, Bool.false_eq_true, ↓reduceIte, ha]
  · have hgf : (I.isTightBool && decide (1 ≤ I.numProjects)) = false := Bool.eq_false_iff.mpr hg
    simp only [hgf, Bool.false_eq_true, ↓reduceIte]

/-- **Theorem 5** (`\label{thm:mminus1p}`, `techreport.tex:864-999`, Table 1): there is a
pseudopolynomial-time algorithm that decides `ALL-AGENTS-SAT(m - 1)` under the condition that each
agent has total demand equal to `1` (formally, `TightAllAgentsSatAllButOne ∈ P encRatBudgetUnary`
on a multi-tape Turing machine). -/
theorem tightAllAgentsSatAllButOne_unary_mem_P :
    TightAllAgentsSatAllButOne ∈ P encRatBudgetUnary :=
  ⟨decideTightAllButOne, computableInPolyTime_decideTightAllButOne,
    fun I => (decideTightAllButOne_eq_true_iff I).symm⟩

/-- **Corollary of Theorem 5** (`techreport.tex:835`, Table 1): `TightAllAgentsSatAllButOne` is not
strongly NP-complete unless `P = NP`. -/
theorem P_eq_NP_of_tightAllAgentsSatAllButOne_strongly_npComplete
    (hnpc : NPComplete encRatBudgetUnary TightAllAgentsSatAllButOne) :
    ∀ {α : Type} (enc : α ↪ List Bool), P enc = NP enc :=
  fun enc => hnpc.P_eq_NP_of_mem_P tightAllAgentsSatAllButOne_unary_mem_P enc

end Papers.arxiv_2502_00484

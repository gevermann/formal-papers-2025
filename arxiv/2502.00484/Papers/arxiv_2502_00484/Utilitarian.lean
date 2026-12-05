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

public import Papers.arxiv_2502_00484.PolyTimeAlgorithms
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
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
import Mathlib.Tactic.Ring

/-!
# Appendix 7.3: Polynomial-Time Utilitarian Maximum and Non-Vacuity Witnesses

This module formalizes **Theorem 12** (Appendix 7.3, `techreport.tex:1773-1799`) of Gourvès,
Lampis, Melissinos, and Pagourtzis, *Satisfactory Budget Division* (`arXiv:2502.00484`), together
with unconditional non-degenerate (`n ≥ 3, m = 3`) joint-hypothesis non-vacuity witnesses for the
tight decision languages and constructive polynomial-time solvers.

## Main definitions

* `projectMinCost` — minimum investment `z_j(b) ∈ {0} ∪ {d^i_j}` locally satisfying at least `b`
  agents on project `j` (Appendix 7.3, `techreport.tex:1782-1784`).
* `utilitarianOpt` — dynamic-programming solver maximizing total local satisfactions
  `f_{util}(x) = ∑_i |{j | x_j ≥ d^i_j}|` in polynomial time (Appendix 7.3,
  `techreport.tex:1773-1799`).
* `tightThreeByThreeYesInstance`, `ratLibraryInstance` — concrete tight `3 × 3` and `4 × 3`
  rational budget-division instances witnessing non-triviality of the decision languages and
  constructive solvers.

## Main results

* `computableInPolyTime_utilitarianOpt`, `utilitarianOpt_spec`,
  `exists_utilitarian_maximizer` — **Theorem 12** (Appendix 7.3, `techreport.tex:1773-1799`): a
  budget-feasible solution maximizing `f_{util}` (`BudgetDivisionInstance.localSatCount`) exists and
  can be constructed in polynomial time on a multi-tape Turing machine.
* `nonvacuity_tight_languages_and_solvers` — unconditional non-degenerate (`n ≥ 3, m = 3`) YES/NO
  witnesses for `TightAllAgentsSatAllButOne`, `TightMinBudgetSatHalf`,
  `TightMinBudgetSatAllButOne`, `TightMinBudgetSatOne`, `solveThreeAgentsHalf`, and
  `utilitarianOpt`.
-/

public section

namespace Papers.arxiv_2502_00484

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open Cslib.Complexity
open scoped BigOperators

/-! ### Theorem 12: Polynomial-time utilitarian maximum (Appendix 7.3) -/

/-- Minimum coordinate value `z_j(b) ∈ {0} ∪ {d^i_j}` in `[0, 1]` that locally satisfies at least
`b` agents of `I` on project `j` (`techreport.tex:1782-1784`), returning `none` if infeasible. -/
def projectMinCost (I : RatBudgetInstance) (j b : ℕ) : Option ℚ :=
  let cands : List ℚ := (0 : ℚ) :: I.demands.map (fun row => row.getD j 0)
  let feas : List ℚ := cands.filter fun e =>
    decide (0 ≤ e) && decide (e ≤ 1) &&
      decide (b ≤ (I.demands.filter fun row => decide (row.getD j 0 ≤ e)).length)
  feas.find? fun e => feas.all fun e' => decide (e ≤ e')

private lemma exists_min_of_ne_nil {α β : Type*} [LinearOrder β] (f : α → β) :
    ∀ {l : List α}, l ≠ [] → ∃ x ∈ l, ∀ y ∈ l, f x ≤ f y
  | [], h => absurd rfl h
  | [a], _ => ⟨a, List.mem_cons_self, fun y hy => by rw [List.mem_singleton.mp hy]⟩
  | a :: b :: tl, _ => by
    obtain ⟨m, hm, hle⟩ := exists_min_of_ne_nil f (List.cons_ne_nil b tl)
    rcases le_total (f a) (f m) with ham | hma
    · refine ⟨a, List.mem_cons_self, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hyt
      · exact le_rfl
      · exact ham.trans (hle y hyt)
    · refine ⟨m, List.mem_cons_of_mem _ hm, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hyt
      · exact hma
      · exact hle y hyt

private lemma list_find_min_spec {α β : Type*} [LinearOrder β] (f : α → β) (l : List α) :
    (∀ x, l.find? (fun a => l.all fun b => decide (f a ≤ f b)) = some x →
      x ∈ l ∧ ∀ b ∈ l, f x ≤ f b) ∧
    (∀ a ∈ l, ∃ x, l.find? (fun u => l.all fun b => decide (f u ≤ f b)) = some x ∧
      f x ≤ f a) := by
  constructor
  · intro x hx
    refine ⟨List.mem_of_find?_eq_some hx, fun b hb => ?_⟩
    have hall := List.find?_some hx
    rw [List.all_eq_true] at hall
    exact of_decide_eq_true (hall b hb)
  · intro a ha
    have hne : l ≠ [] := List.ne_nil_of_mem ha
    obtain ⟨m, hm, hle⟩ := exists_min_of_ne_nil f hne
    have hok : l.all (fun b => decide (f m ≤ f b)) = true :=
      List.all_eq_true.mpr fun b hb => decide_eq_true (hle b hb)
    cases hfind : l.find? (fun u => l.all fun b => decide (f u ≤ f b)) with
    | none => exact absurd hok (by simp [(List.find?_eq_none.mp hfind) m hm])
    | some x =>
      have hall := List.find?_some hfind
      rw [List.all_eq_true] at hall
      exact ⟨x, rfl, of_decide_eq_true (hall a ha)⟩

private lemma projectMinCost_sound {I : RatBudgetInstance} {j b : ℕ} {e : ℚ}
    (he : projectMinCost I j b = some e) :
    (e = 0 ∨ ∃ row ∈ I.demands, e ∈ row) ∧
    0 ≤ e ∧ e ≤ 1 ∧
    b ≤ (I.demands.filter fun row => decide (row.getD j 0 ≤ e)).length := by
  unfold projectMinCost at he
  obtain ⟨hmem, _⟩ := (list_find_min_spec id _).1 e he
  obtain ⟨hcand, hpred⟩ := List.mem_filter.mp hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
  refine ⟨?_, hpred.1.1, hpred.1.2, hpred.2⟩
  rcases List.mem_cons.mp hcand with rfl | hmap
  · exact Or.inl rfl
  · obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hmap
    by_cases hj : j < row.length
    · refine Or.inr ⟨row, hrow, ?_⟩
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    · left
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.not_lt.mp hj)]

/-- For any real coordinate value `v ≥ 0` locally satisfying at least `b` agents of a valid `I` on
project `j < m`, `projectMinCost I j b` returns some `e ≤ v`. -/
private lemma projectMinCost_complete {I : RatBudgetInstance} (h : I.IsValid) {j : ℕ}
    (hj : j < I.numProjects) (b : ℕ) {v : ℝ} (hv : 0 ≤ v)
    (hcnt : b ≤ (I.demands.filter fun row => decide (((row.getD j 0 : ℚ) : ℝ) ≤ v)).length) :
    ∃ e : ℚ, projectMinCost I j b = some e ∧ (e : ℝ) ≤ v := by
  let S := I.demands.filter fun row => decide (((row.getD j 0 : ℚ) : ℝ) ≤ v)
  let e₀ : ℚ := (S.map fun row => row.getD j 0).foldl max 0
  have he₀_cand : e₀ ∈ (0 : ℚ) :: I.demands.map (fun row => row.getD j 0) := by
    have haux : ∀ (l : List (List ℚ)) (acc : ℚ),
        (∀ r ∈ l, r ∈ I.demands) →
        acc ∈ (0 : ℚ) :: I.demands.map (fun row => row.getD j 0) →
        (l.map fun row => row.getD j 0).foldl max acc ∈
          (0 : ℚ) :: I.demands.map (fun row => row.getD j 0) := by
      intro l; induction l with
      | nil => intro acc _ ha; exact ha
      | cons r rs ih =>
        intro acc hsub ha
        refine ih (max acc (r.getD j 0)) (fun u hu => hsub u (List.mem_cons_of_mem _ hu)) ?_
        rcases max_choice acc (r.getD j 0) with h1 | h2
        · rwa [h1]
        · rw [h2]; exact List.mem_cons_of_mem _ (List.mem_map_of_mem (hsub r List.mem_cons_self))
    exact haux S 0 (fun r hr => List.mem_of_mem_filter hr) List.mem_cons_self
  have he₀_bounds : 0 ≤ e₀ ∧ e₀ ≤ 1 ∧ (e₀ : ℝ) ≤ v := by
    have haux : ∀ (l : List (List ℚ)) (acc : ℚ),
        0 ≤ acc ∧ acc ≤ 1 ∧ (acc : ℝ) ≤ v →
        (∀ r ∈ l, r ∈ I.demands ∧ ((r.getD j 0 : ℚ) : ℝ) ≤ v) →
        let res := (l.map fun row => row.getD j 0).foldl max acc
        0 ≤ res ∧ res ≤ 1 ∧ (res : ℝ) ≤ v := by
      intro l; induction l with
      | nil => intro acc ha _; exact ha
      | cons r rs ih =>
        intro acc ha hsub
        obtain ⟨hr_mem, hr_le⟩ := hsub r List.mem_cons_self
        obtain ⟨hr_len, hr_nn, hr_sum⟩ := h r hr_mem
        have hjl : j < r.length := by omega
        have hget : r.getD j 0 = r[j] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl]
        have hq0 : 0 ≤ r.getD j 0 := hget ▸ hr_nn r[j] (List.getElem_mem hjl)
        have hq1 : r.getD j 0 ≤ 1 := hget ▸
          (List.single_le_sum hr_nn r[j] (List.getElem_mem hjl)).trans hr_sum
        refine ih (max acc (r.getD j 0))
          ⟨le_max_of_le_left ha.1, max_le ha.2.1 hq1, ?_⟩
          (fun u hu => hsub u (List.mem_cons_of_mem _ hu))
        rw [Rat.cast_max]; exact max_le ha.2.2 hr_le
    exact haux S 0 ⟨le_rfl, zero_le_one, by simpa using hv⟩ fun r hr =>
      ⟨List.mem_of_mem_filter hr, of_decide_eq_true (List.mem_filter.mp hr).2⟩
  have he₀_ge : ∀ r ∈ S, r.getD j 0 ≤ e₀ := by
    have haux : ∀ (l : List (List ℚ)) (acc : ℚ),
        acc ≤ (l.map fun row => row.getD j 0).foldl max acc ∧
        ∀ r ∈ l, r.getD j 0 ≤ (l.map fun row => row.getD j 0).foldl max acc := by
      intro l; induction l with
      | nil => intro acc; exact ⟨le_rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
      | cons q qs ih =>
        intro acc
        obtain ⟨h1, h2⟩ := ih (max acc (q.getD j 0))
        refine ⟨(le_max_left acc (q.getD j 0)).trans h1, fun u hu => ?_⟩
        rcases List.mem_cons.mp hu with rfl | hus
        · exact (le_max_right acc (u.getD j 0)).trans h1
        · exact h2 u hus
    exact (haux S 0).2
  have he₀_sat : b ≤ (I.demands.filter fun row => decide (row.getD j 0 ≤ e₀)).length := by
    refine hcnt.trans ?_
    have haux : ∀ l : List (List ℚ),
        (∀ r ∈ l, ((r.getD j 0 : ℚ) : ℝ) ≤ v → r.getD j 0 ≤ e₀) →
        (l.filter fun row => decide (((row.getD j 0 : ℚ) : ℝ) ≤ v)).length ≤
          (l.filter fun row => decide (row.getD j 0 ≤ e₀)).length := by
      intro l; induction l with
      | nil => intro _; simp
      | cons r rs ih =>
        intro hsub
        have ih' := ih fun u hu => hsub u (List.mem_cons_of_mem _ hu)
        simp only [List.filter_cons]
        by_cases hrv : ((r.getD j 0 : ℚ) : ℝ) ≤ v
        · have hre := hsub r List.mem_cons_self hrv
          rw [ite_eq_left (decide_eq_true hrv), ite_eq_left (decide_eq_true hre)]
          simp only [List.length_cons]; omega
        · rw [ite_eq_right (by simpa using hrv)]
          split_ifs
          · simp only [List.length_cons]; omega
          · exact ih'
    exact haux I.demands fun r hr hrv =>
      he₀_ge r (List.mem_filter.mpr ⟨hr, decide_eq_true hrv⟩)
  let feas := ((0 : ℚ) :: I.demands.map fun row => row.getD j 0).filter
    (fun e => decide (0 ≤ e) && decide (e ≤ 1) &&
      decide (b ≤ (I.demands.filter fun row => decide (row.getD j 0 ≤ e)).length))
  have hmem_feas : e₀ ∈ feas :=
    List.mem_filter.mpr ⟨he₀_cand, by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨he₀_bounds.1, he₀_bounds.2.1⟩, he₀_sat⟩⟩
  unfold projectMinCost
  obtain ⟨e, he_eq, he_le⟩ := (list_find_min_spec id feas).2 e₀ hmem_feas
  exact ⟨e, he_eq, (Rat.cast_le.mpr he_le).trans he₀_bounds.2.2⟩

/-- One DP cell `dpCell I T j k`: minimum-sum budget-feasible prefix vector of length `j + 1`
achieving at least `k` local satisfactions on projects `0, …, j` (`techreport.tex:1786-1788`). -/
private def dpCell (I : RatBudgetInstance) (T : List (Option (List ℚ))) (j k : ℕ) :
    Option (List ℚ) :=
  let cands : List (List ℚ) := (List.range (I.demands.length + 1)).flatMap fun b =>
    if decide (b ≤ k) && decide (k - b < T.length) then
      (T.getD (k - b) none).elim [] fun prev =>
        (projectMinCost I j b).elim [] fun e =>
          let next := prev ++ [e]
          if decide (next.sum ≤ 1) then [next] else []
    else []
  cands.find? fun xs => cands.all fun ys => decide (xs.sum ≤ ys.sum)

/-- Transition from prefix table `T` (for `j` projects) to the table for `j + 1` projects. -/
private def dpStep (I : RatBudgetInstance) (T : List (Option (List ℚ))) (j : ℕ) :
    List (Option (List ℚ)) :=
  (List.range (T.length + I.demands.length)).map fun k => dpCell I T j k

/-- Full utilitarian DP table after processing all `m` projects (`techreport.tex:1785-1798`). -/
private def utilitarianTable (I : RatBudgetInstance) : List (Option (List ℚ)) :=
  (List.range I.numProjects).foldl (dpStep I) [some []]

/-- Constructive polynomial-time dynamic-programming solver maximizing total local satisfactions
`f_{util}` (**Theorem 12**, Appendix 7.3, `techreport.tex:1773-1799`). -/
def utilitarianOpt (I : RatBudgetInstance) : List ℚ :=
  if I.isValidBool then
    let T := utilitarianTable I
    let bestK := ((List.range T.length).reverse.find? fun k =>
      (T.getD k none).elim false fun _ => true).getD 0
    (T.getD bestK none).getD (List.replicate I.numProjects 0)
  else
    List.replicate I.numProjects 0

private def encDPTable : List (Option (List ℚ)) ↪ List Bool :=
  encList (encOption (encList encRat))

private lemma length_encRat_of_input_or_zero {I : RatBudgetInstance} {q : ℚ}
    (hq : q = 0 ∨ ∃ row ∈ I.demands, q ∈ row) :
    (encRat q).length ≤ (encRatBudgetInstance I).length + 4 := by
  rcases hq with rfl | ⟨row, hrow, hqr⟩
  · have h0 : (encRat 0).length ≤ 4 := by decide
    omega
  · have h1 := SizedListEncoding.length_elem_le (encA := encRat) (encL := encList encRat) row q hqr
    have h2 := SizedListEncoding.length_elem_le (encA := encList encRat)
      (encL := encList (encList encRat)) I.demands row hrow
    have h3 : (encList (encList encRat) I.demands).length ≤ (encRatBudgetInstance I).length := by
      simp [encRatBudgetInstance_apply, encPair_apply]
    omega

private lemma computableInPolyTime_projectMinCost :
    ComputableInPolyTime
      (fun p : (RatBudgetInstance × ℕ) × ℕ => projectMinCost p.1.1 p.1.2 p.2)
      (encPair (encPair encRatBudgetInstance encUnary) encUnary) (encOption encRat) := by
  let encP := encPair (encPair encRatBudgetInstance encUnary) encUnary
  have hI : ComputableInPolyTime (fun p : (RatBudgetInstance × ℕ) × ℕ => p.1.1)
      encP encRatBudgetInstance := (fst _ _).fst'
  have hj : ComputableInPolyTime (fun p : (RatBudgetInstance × ℕ) × ℕ => p.1.2)
      encP encUnary := (fst _ _).snd'
  have hb : ComputableInPolyTime (fun p : (RatBudgetInstance × ℕ) × ℕ => p.2)
      encP encUnary := snd _ _
  have hdem := encRatBudgetInstance_demands_polyTime hI
  have hcands := cons' (const (0 : ℚ))
    (mapWithInput (f := fun (p : (RatBudgetInstance × ℕ) × ℕ) (row : List ℚ) => row.getD p.1.2 0)
      hdem (listGetDWithInput (snd encP (encList encRat))
        (hj.comp (fst encP (encList encRat))) (0 : ℚ)))
  have hfeas : ComputableInPolyTime
      (fun p : (RatBudgetInstance × ℕ) × ℕ =>
        (((0 : ℚ) :: p.1.1.demands.map fun row => row.getD p.1.2 0).filter fun e =>
          decide (0 ≤ e) && decide (e ≤ 1) &&
            decide (p.2 ≤ (p.1.1.demands.filter fun row =>
              decide (row.getD p.1.2 0 ≤ e)).length)))
      encP (encList encRat) := by
    refine filterWithInput hcands ?_
    let encE := encPair encP encRat
    have he : ComputableInPolyTime (fun s : ((RatBudgetInstance × ℕ) × ℕ) × ℚ => s.2)
        encE encRat := snd _ _
    have hcnt := (length_list (encList encRat)).comp
      (filterWithInput
        (test := fun (q : ((RatBudgetInstance × ℕ) × ℕ) × ℚ) (row : List ℚ) =>
          decide (row.getD q.1.1.2 0 ≤ q.2))
        (hdem.comp (fst encP encRat))
        (rat_le'
          (listGetDWithInput (snd encE (encList encRat))
            (hj.comp ((fst encE (encList encRat)).fst')) (0 : ℚ))
          (he.comp (fst encE (encList encRat)))))
    exact bool_and' (bool_and' (rat_le' (const (0 : ℚ)) he) (rat_le' he (const (1 : ℚ))))
      (unary_le' (hb.comp (fst encP encRat)) hcnt)
  refine findWithInput hfeas ?_
  let encE := encPair encP encRat
  exact allWithInput (hfeas.comp (fst _ _))
    (rat_le' ((fst encE encRat).snd') (snd encE encRat))

private lemma computableInPolyTime_dpStep :
    ComputableInPolyTime
      (fun p : (RatBudgetInstance × List (Option (List ℚ))) × ℕ => dpStep p.1.1 p.1.2 p.2)
      (encPair (encPair encRatBudgetInstance encDPTable) encUnary) encDPTable := by
  let encS := encPair (encPair encRatBudgetInstance encDPTable) encUnary
  have hI : ComputableInPolyTime
      (fun p : (RatBudgetInstance × List (Option (List ℚ))) × ℕ => p.1.1)
      encS encRatBudgetInstance := (fst _ _).fst'
  have hT : ComputableInPolyTime
      (fun p : (RatBudgetInstance × List (Option (List ℚ))) × ℕ => p.1.2)
      encS encDPTable := (fst _ _).snd'
  have hj : ComputableInPolyTime
      (fun p : (RatBudgetInstance × List (Option (List ℚ))) × ℕ => p.2)
      encS encUnary := snd _ _
  have hTlen := (length_list (encOption (encList encRat))).comp hT
  have hn := (length_list (encList encRat)).comp (encRatBudgetInstance_demands_polyTime hI)
  refine mapWithInput (range.comp (unary_add' hTlen hn)) ?_
  let encK := encPair encS encUnary
  have hk : ComputableInPolyTime
      (fun q : ((RatBudgetInstance × List (Option (List ℚ))) × ℕ) × ℕ => q.2)
      encK encUnary := snd _ _
  have hcands : ComputableInPolyTime
      (fun q : ((RatBudgetInstance × List (Option (List ℚ))) × ℕ) × ℕ =>
        (List.range (q.1.1.1.demands.length + 1)).flatMap fun b =>
          if decide (b ≤ q.2) && decide (q.2 - b < q.1.1.2.length) then
            (q.1.1.2.getD (q.2 - b) none).elim [] fun prev =>
              (projectMinCost q.1.1.1 q.1.2 b).elim [] fun e =>
                let next := prev ++ [e]
                if decide (next.sum ≤ 1) then [next] else []
          else [])
      encK (encList (encList encRat)) := by
    refine flatMapWithInput (range.comp (unary_add' (hn.comp (fst _ _)) (const 1))) ?_
    let encB := encPair encK encUnary
    have hb : ComputableInPolyTime (fun r : _ × ℕ => r.2) encB encUnary := snd _ _
    have hkB := hk.comp (fst encK encUnary)
    have hTlenB := hTlen.comp ((fst encK encUnary).fst')
    have hTB := hT.comp ((fst encK encUnary).fst')
    have hIB := hI.comp ((fst encK encUnary).fst')
    have hjB := hj.comp ((fst encK encUnary).fst')
    have ha := unary_sub' hkB hb
    have hcell := listGetDWithInput hTB ha (none : Option (List ℚ))
    have hnilL : ∀ {α : Type} {enc : α ↪ List Bool},
        ComputableInPolyTime (fun _ : α => ([] : List (List ℚ))) enc (encList (encList encRat)) :=
      const []
    refine ite (bool_and' (unary_le' hb hkB) (unary_lt' ha hTlenB))
      (optionElimWithInput hcell hnilL ?_) hnilL
    let encPrev := encPair encB (encList encRat)
    have hp1 := fst encB (encList encRat)
    have hz := computableInPolyTime_projectMinCost.comp
      (((hIB.comp hp1).prod (hjB.comp hp1)).prod (hb.comp hp1))
    refine optionElimWithInput hz hnilL ?_
    let encE := encPair encPrev encRat
    have hprev : ComputableInPolyTime (fun u : _ × ℚ => u.1.2) encE (encList encRat) :=
      (fst encPrev encRat).snd'
    have he : ComputableInPolyTime (fun u : _ × ℚ => u.2) encE encRat := snd encPrev encRat
    have hnext := listAppend' hprev (cons' he (const ([] : List ℚ)))
    exact ite (rat_le' (computableInPolyTime_rat_listSum' hnext) (const (1 : ℚ)))
      (cons' hnext hnilL) hnilL
  refine findWithInput hcands ?_
  let encX := encPair encK (encList encRat)
  exact allWithInput (hcands.comp (fst encK (encList encRat)))
    (by simpa only [Function.comp_def] using
      (rat_le'
        (computableInPolyTime_rat_listSum' ((fst encX (encList encRat)).snd'))
        (computableInPolyTime_rat_listSum' (snd encX (encList encRat)))))

private lemma computableInPolyTime_utilitarianTable :
    ComputableInPolyTime utilitarianTable encRatBudgetInstance encDPTable := by
  let inv (I : RatBudgetInstance) (consumed : List ℕ) (T : List (Option (List ℚ))) : Prop :=
    T.length = consumed.length * I.demands.length + 1 ∧
    ∀ o ∈ T, ∀ xs : List ℚ, o = some xs →
      xs.length = consumed.length ∧ ∀ q ∈ xs, q = 0 ∨ ∃ row ∈ I.demands, q ∈ row
  have hbase : ∀ I : RatBudgetInstance, inv I [] [some []] := fun I => by
    refine ⟨by simp, fun o ho xs hxs => ?_⟩
    rw [List.mem_singleton.mp ho] at hxs
    cases Option.some.inj hxs
    exact ⟨rfl, fun _ h => nomatch h⟩
  have hpres : ∀ (I : RatBudgetInstance) (consumed : List ℕ)
      (T : List (Option (List ℚ))) (j : ℕ),
      consumed ++ [j] <+: List.range I.numProjects →
      inv I consumed T → inv I (consumed ++ [j]) (dpStep I T j) := by
    intro I consumed T j _ ⟨hTl, hTmem⟩
    refine ⟨by simp [dpStep, hTl]; ring, fun o ho xs hxs => ?_⟩
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp ho
    unfold dpCell at hxs
    obtain ⟨hmem_c, _⟩ := (list_find_min_spec List.sum _).1 xs hxs
    obtain ⟨b, _, hb_mem⟩ := List.mem_flatMap.mp hmem_c
    split_ifs at hb_mem with hbk
    · cases hprev : T.getD (k - b) none with
      | none => rw [hprev] at hb_mem; simp at hb_mem
      | some prev =>
        cases hz : projectMinCost I j b with
        | none => rw [hprev, hz] at hb_mem; simp at hb_mem
        | some e =>
          simp only [hprev, hz, Option.elim_some] at hb_mem
          split_ifs at hb_mem with hsum
          · cases List.mem_singleton.mp hb_mem
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hbk
            have hprev_mem : (some prev : Option (List ℚ)) ∈ T := by
              have hget : T.getD (k - b) none = T[k - b] := by
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbk.2]
              rw [hget] at hprev
              exact hprev ▸ List.getElem_mem hbk.2
            obtain ⟨hpl, hpq⟩ := hTmem (some prev) hprev_mem prev rfl
            obtain ⟨heq, _, _, _⟩ := projectMinCost_sound hz
            refine ⟨by simp [hpl], fun q hq => ?_⟩
            rcases List.mem_append.mp hq with h1 | h2
            · exact hpq q h1
            · rw [List.mem_singleton.mp h2]; exact heq
          · simp at hb_mem
    · simp at hb_mem
  let sizeFn (I : RatBudgetInstance) : ℕ :=
    let L := (encRatBudgetInstance I).length
    (L * L + 1) * (4 * L * (2 * L + 9) + 7)
  have hsize : PolyBounded (fun I => (encRatBudgetInstance I).length) sizeFn :=
    ((PolyBounded.self.mul .self).add (.const 1)).mul
      ((((PolyBounded.const 4).mul .self).mul
        (((PolyBounded.const 2).mul .self).add (.const 9))).add (.const 7))
  have hbound : ∀ (I : RatBudgetInstance) (consumed : List ℕ) (T : List (Option (List ℚ))),
      consumed <+: List.range I.numProjects → inv I consumed T →
      (encDPTable T).length ≤ sizeFn I := by
    intro I consumed T hpref ⟨hTl, hTmem⟩
    set L := (encRatBudgetInstance I).length
    have hm_le : I.numProjects ≤ L := by
      simp [L, encRatBudgetInstance_apply, encPair_apply, length_frame, encUnary_apply]; omega
    have hcl_le : consumed.length ≤ L :=
      (hpref.length_le.trans (by simp)).trans hm_le
    have hn_le : I.demands.length ≤ L :=
      (SizedListEncoding.length_le (encA := encList encRat)
        (encL := encList (encList encRat)) I.demands).trans
        (by simp [L, encRatBudgetInstance_apply, encPair_apply])
    have helem_le : ∀ o ∈ T, (frame (encOption (encList encRat) o)).length ≤
        4 * L * (2 * L + 9) + 7 := by
      intro o ho
      cases o with
      | none =>
        simp only [encOption_none, length_frame, List.length_nil]
        omega
      | some xs =>
        obtain ⟨hxl, hxq⟩ := hTmem (some xs) ho xs rfl
        have hxs_le : (encList encRat xs).length ≤ xs.length * (2 * L + 9) := by
          have haux : ∀ l : List ℚ, (∀ q ∈ l, (encRat q).length ≤ L + 4) →
              (encList encRat l).length ≤ l.length * (2 * L + 9) := by
            intro l; induction l with
            | nil => intro _; simp
            | cons q qs ih =>
              intro hq
              have h1 := hq q List.mem_cons_self
              have h2 := ih fun u hu => hq u (List.mem_cons_of_mem _ hu)
              simp only [encList_cons, List.length_append, length_frame, List.length_cons,
                Nat.add_mul, Nat.one_mul]
              omega
          exact haux xs fun q hq => length_encRat_of_input_or_zero (hxq q hq)
        have hxs_L : (encList encRat xs).length ≤ L * (2 * L + 9) :=
          hxs_le.trans (Nat.mul_le_mul_right _ (hxl ▸ hcl_le))
        simp only [length_frame, encOption_some, List.length_cons]
        linarith
    have hlist_le : ∀ l : List (Option (List ℚ)),
        (∀ o ∈ l, (frame (encOption (encList encRat) o)).length ≤ 4 * L * (2 * L + 9) + 7) →
        (encDPTable l).length ≤ l.length * (4 * L * (2 * L + 9) + 7) := by
      intro l; induction l with
      | nil => intro _; simp [encDPTable]
      | cons o os ih =>
        intro ho
        have h1 := ho o List.mem_cons_self
        have h2 := ih fun u hu => ho u (List.mem_cons_of_mem _ hu)
        change (frame (encOption (encList encRat) o) ++ encDPTable os).length ≤ _
        rw [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
        linarith
    refine (hlist_le T helem_le).trans (Nat.mul_le_mul_right _ ?_)
    rw [hTl]
    exact Nat.add_le_add_right (Nat.mul_le_mul hcl_le hn_le) 1
  exact (foldlWith_spec id' (range.comp (encRatBudgetInstance_numProjects_polyTime id'))
    (const ([some ([] : List ℚ)] : List (Option (List ℚ)))) computableInPolyTime_dpStep
    inv hbase hpres hsize hbound).1

/-- **Theorem 12 (polynomial-time certificate)** (Appendix 7.3, `techreport.tex:1773-1799`):
`utilitarianOpt` is computable in polynomial time on a multi-tape Turing machine under the standard
binary encoding `encRatBudgetInstance`. -/
theorem computableInPolyTime_utilitarianOpt :
    ComputableInPolyTime utilitarianOpt encRatBudgetInstance (encList encRat) := by
  have hm := encRatBudgetInstance_numProjects_polyTime id'
  have hzero := replicate (encA := encRat) hm (const (0 : ℚ))
  have hT := computableInPolyTime_utilitarianTable
  have hTlen := (length_list (encOption (encList encRat))).comp hT
  have hrev : ComputableInPolyTime
      (fun I : RatBudgetInstance => (List.range (utilitarianTable I).length).reverse)
      encRatBudgetInstance (encList encUnary) :=
    listReverseWithInput (range.comp hTlen)
  have hfind := findWithInput
    (test := fun (I : RatBudgetInstance) (k : ℕ) =>
      ((utilitarianTable I).getD k none).elim false fun _ => true)
    hrev
    (optionElimWithInput (body := fun _ _ => true)
      (listGetDWithInput (hT.comp (fst encRatBudgetInstance encUnary))
        (snd encRatBudgetInstance encUnary) (none : Option (List ℚ)))
      (const false) (const true))
  have hbestK := optionGetDWithInput hfind (const (0 : ℕ))
  have hcell := listGetDWithInput hT hbestK (none : Option (List ℚ))
  have hpick := optionGetDWithInput hcell hzero
  refine (ite RatBudgetInstance.computableInPolyTime_isValidBool hpick hzero).of_enc_eq fun I => ?_
  unfold utilitarianOpt
  cases I.isValidBool <;> simp only [↓reduceIte, Bool.false_eq_true]

/-- Prefix local satisfaction count of a rational vector `xs` across projects `0, …, r - 1`. -/
private def ratPrefixLocalSat (I : RatBudgetInstance) (r : ℕ) (xs : List ℚ) : ℕ :=
  ((List.range r).map fun j =>
    (I.demands.filter fun row => decide (row.getD j 0 ≤ xs.getD j 0)).length).sum

/-- Prefix local satisfaction count of a real allocation `y` across projects `0, …, r - 1`. -/
private noncomputable def realPrefixLocalSat (I : RatBudgetInstance) (r : ℕ) (y : ℕ → ℝ) : ℕ := by
  classical
  exact ((List.range r).map fun j =>
    (I.demands.filter fun row => decide (((row.getD j 0 : ℚ) : ℝ) ≤ y j)).length).sum

private lemma ratPrefixLocalSat_eq_localSatCount {I : RatBudgetInstance} (h : I.IsValid)
    {xs : List ℚ} :
    ratPrefixLocalSat I I.numProjects xs =
      (I.toRealInstance h).localSatCount
        (RatBudgetInstance.listToRealAlloc I.numProjects xs) := by
  classical
  rw [BudgetDivisionInstance.localSatCount_eq_sum, Finset.sum_comm]
  unfold ratPrefixLocalSat
  have hcol : ∀ j : ℕ,
      (I.demands.filter fun row => decide (row.getD j 0 ≤ xs.getD j 0)).length =
        ∑ i : Fin I.numAgents,
          (if ((I.demandAt i.val j : ℚ) : ℝ) ≤ ((xs.getD j 0 : ℚ) : ℝ) then 1 else 0) := by
    intro j
    have hsum_d : ∀ l : List (List ℚ),
        (l.filter fun row => decide (row.getD j 0 ≤ xs.getD j 0)).length =
          ∑ i : Fin l.length, (if l[i.val].getD j 0 ≤ xs.getD j 0 then 1 else 0) := by
      intro l; induction l with
      | nil => simp
      | cons r rs ih =>
        rw [List.filter_cons]
        dsimp only [List.length_cons]
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
          decide_eq_true_eq]
        by_cases hc : r.getD j 0 ≤ xs.getD j 0 <;>
          simp only [hc, ↓reduceIte, List.length_cons, ih] <;> omega
    rw [hsum_d I.demands]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [RatBudgetInstance.demandAt_eq_row_getD i.isLt, Rat.cast_le]
  have hrange : ∀ r : ℕ,
      ((List.range r).map fun j =>
        (I.demands.filter fun row => decide (row.getD j 0 ≤ xs.getD j 0)).length).sum =
      ∑ j ∈ Finset.range r,
        ∑ i : Fin I.numAgents,
          (if ((I.demandAt i.val j : ℚ) : ℝ) ≤ ((xs.getD j 0 : ℚ) : ℝ) then 1 else 0) := by
    intro r; induction r with
    | zero => simp
    | succ s ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ,
        List.map_singleton, List.sum_singleton, hcol s]
  rw [hrange I.numProjects, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [RatBudgetInstance.toRealInstance_demand]; rfl

private lemma realPrefixLocalSat_eq_localSatCount {I : RatBudgetInstance} (h : I.IsValid)
    (x : Fin I.numProjects → ℝ) :
    realPrefixLocalSat I I.numProjects
      (fun j => if hj : j < I.numProjects then x ⟨j, hj⟩ else 0) =
      (I.toRealInstance h).localSatCount x := by
  classical
  set y : ℕ → ℝ := fun j => if hj : j < I.numProjects then x ⟨j, hj⟩ else 0
  rw [BudgetDivisionInstance.localSatCount_eq_sum, Finset.sum_comm]
  unfold realPrefixLocalSat
  have hcol : ∀ j : ℕ,
      (I.demands.filter fun row => decide (((row.getD j 0 : ℚ) : ℝ) ≤ y j)).length =
        ∑ i : Fin I.numAgents,
          (if ((I.demandAt i.val j : ℚ) : ℝ) ≤ y j then 1 else 0) := by
    intro j
    have hsum_d : ∀ l : List (List ℚ),
        (l.filter fun row => decide (((row.getD j 0 : ℚ) : ℝ) ≤ y j)).length =
          ∑ i : Fin l.length, (if ((l[i.val].getD j 0 : ℚ) : ℝ) ≤ y j then 1 else 0) := by
      intro l; induction l with
      | nil => simp
      | cons r rs ih =>
        rw [List.filter_cons]
        dsimp only [List.length_cons]
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
          decide_eq_true_eq]
        by_cases hc : ((r.getD j 0 : ℚ) : ℝ) ≤ y j <;>
          simp only [hc, ↓reduceIte, List.length_cons, ih] <;> omega
    rw [hsum_d I.demands]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RatBudgetInstance.demandAt_eq_row_getD i.isLt]
  have hrange : ∀ r : ℕ,
      ((List.range r).map fun j =>
        (I.demands.filter fun row => decide (((row.getD j 0 : ℚ) : ℝ) ≤ y j)).length).sum =
      ∑ j ∈ Finset.range r,
        ∑ i : Fin I.numAgents, (if ((I.demandAt i.val j : ℚ) : ℝ) ≤ y j then 1 else 0) := by
    intro r; induction r with
    | zero => simp
    | succ s ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ,
        List.map_singleton, List.sum_singleton, hcol s]
  rw [hrange I.numProjects, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i _ => ?_
  have hjl : j < I.numProjects := j.isLt
  rw [RatBudgetInstance.toRealInstance_demand]
  simp only [y, dite_eq_left hjl]

/-- Prefix soundness and exact optimality invariant of the utilitarian DP table
(`techreport.tex:1785-1794`). -/
private lemma utilitarianTable_invariant {I : RatBudgetInstance} (h : I.IsValid) :
    ∀ r ≤ I.numProjects,
      let T := (List.range r).foldl (dpStep I) [some []]
      T.length = r * I.demands.length + 1 ∧
      (∀ k < T.length, ∀ xs : List ℚ, T.getD k none = some xs →
        xs.length = r ∧ (∀ q ∈ xs, 0 ≤ q) ∧ xs.sum ≤ 1 ∧ k ≤ ratPrefixLocalSat I r xs) ∧
      (∀ (y : ℕ → ℝ), (∀ j < r, 0 ≤ y j) → ((List.range r).map y).sum ≤ 1 →
        ∀ k ≤ realPrefixLocalSat I r y,
          k < T.length ∧ ∃ xs : List ℚ, T.getD k none = some xs ∧
            ((xs.sum : ℚ) : ℝ) ≤ ((List.range r).map y).sum) := by
  classical
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨by simp, fun k hk xs hxs => ?_, fun y _ _ k hk => ?_⟩
    · simp only [List.range_zero, List.foldl_nil, List.length_singleton] at hk hxs
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [List.getD_cons_zero, Option.some.injEq] at hxs
      subst hxs
      exact ⟨rfl, fun _ h => False.elim (List.not_mem_nil h), by norm_num, le_rfl⟩
    · have hk0 : k = 0 := by simpa [realPrefixLocalSat] using hk
      subst hk0
      exact ⟨by simp, [], rfl, by simp⟩
  | succ r ih =>
    intro hr
    obtain ⟨hTl, hTsound, hTopt⟩ := ih (by omega)
    set T := (List.range r).foldl (dpStep I) [some []]
    have hfold : (List.range (r + 1)).foldl (dpStep I) [some []] = dpStep I T r := by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    rw [hfold]
    have hTd : T.length + I.demands.length = (r + 1) * I.demands.length + 1 := by
      rw [hTl]; ring
    have hnew_len : (dpStep I T r).length = (r + 1) * I.demands.length + 1 := by
      simp [dpStep, hTd]
    refine ⟨hnew_len, fun k hk xs hxs => ?_, fun y hynn hys k hk => ?_⟩
    · have hkl : k < T.length + I.demands.length := by rwa [hTd, ← hnew_len]
      have hcell : dpCell I T r k = some xs := by
        simpa [dpStep, List.getD_eq_getElem?_getD, hkl] using hxs
      unfold dpCell at hcell
      obtain ⟨hmem_c, _⟩ := (list_find_min_spec List.sum _).1 xs hcell
      obtain ⟨b, _, hb_mem⟩ := List.mem_flatMap.mp hmem_c
      split_ifs at hb_mem with hbk
      · cases hprev : T.getD (k - b) none with
        | none => rw [hprev] at hb_mem; simp at hb_mem
        | some prev =>
          cases hz : projectMinCost I r b with
          | none => rw [hprev, hz] at hb_mem; simp at hb_mem
          | some e =>
            simp only [hprev, hz, Option.elim_some] at hb_mem
            split_ifs at hb_mem with hsum
            · cases List.mem_singleton.mp hb_mem
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hbk
              obtain ⟨hpl, hpnn, _, hpsat⟩ := hTsound (k - b) hbk.2 prev hprev
              obtain ⟨_, he0, _, hesat⟩ := projectMinCost_sound hz
              refine ⟨by simp [hpl], fun q hq => ?_, of_decide_eq_true hsum, ?_⟩
              · rcases List.mem_append.mp hq with h1 | h2
                · exact hpnn q h1
                · rw [List.mem_singleton.mp h2]; exact he0
              · unfold ratPrefixLocalSat
                rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
                  List.sum_singleton]
                have hpref_eq :
                    ((List.range r).map fun j =>
                      (I.demands.filter fun row =>
                        decide (row.getD j 0 ≤ (prev ++ [e]).getD j 0)).length) =
                    ((List.range r).map fun j =>
                      (I.demands.filter fun row =>
                        decide (row.getD j 0 ≤ prev.getD j 0)).length) := by
                  refine List.map_congr_left fun j hj => ?_
                  have hjl : j < prev.length := by rw [hpl]; exact List.mem_range.mp hj
                  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hjl]
                have hlast_eq : (prev ++ [e]).getD r 0 = e := by
                  simp [List.getD_eq_getElem?_getD, hpl]
                rw [hpref_eq, hlast_eq]
                change k ≤ ratPrefixLocalSat I r prev + _
                omega
            · simp at hb_mem
      · simp at hb_mem
    · have hsplit_sat : realPrefixLocalSat I (r + 1) y =
          realPrefixLocalSat I r y +
            (I.demands.filter fun row => decide (((row.getD r 0 : ℚ) : ℝ) ≤ y r)).length := by
        unfold realPrefixLocalSat
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton]
      set b₀ := (I.demands.filter fun row => decide (((row.getD r 0 : ℚ) : ℝ) ≤ y r)).length
      have hb₀_le : b₀ ≤ I.demands.length := List.length_filter_le _ _
      set b := min k b₀
      set a := k - b
      have ha_le : a ≤ realPrefixLocalSat I r y := by omega
      have hb_le_b₀ : b ≤ b₀ := Nat.min_le_right k b₀
      have hb_le_n : b ≤ I.demands.length := hb_le_b₀.trans hb₀_le
      have hys_split : ((List.range (r + 1)).map y).sum = ((List.range r).map y).sum + y r := by
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton]
      have hyr_nn : 0 ≤ y r := hynn r (by omega)
      obtain ⟨ha_lt, prev, hprev, hprev_sum⟩ :=
        hTopt y (fun j hj => hynn j (by omega)) (by linarith) a ha_le
      obtain ⟨e, he, he_le⟩ := projectMinCost_complete h (by omega) b hyr_nn hb_le_b₀
      have hnext_sum_r : (((prev ++ [e]).sum : ℚ) : ℝ) ≤ ((List.range (r + 1)).map y).sum := by
        rw [List.sum_append, List.sum_singleton, Rat.cast_add, hys_split]
        linarith
      have hnext_sum : (prev ++ [e]).sum ≤ 1 := by
        exact_mod_cast hnext_sum_r.trans hys
      have hkl : k < T.length + I.demands.length := by omega
      have hk_lt : k < (dpStep I T r).length := by rwa [hnew_len, ← hTd]
      refine ⟨hk_lt, ?_⟩
      have hget_cell : (dpStep I T r).getD k none = dpCell I T r k := by
        simp [dpStep, List.getD_eq_getElem?_getD, hkl]
      rw [hget_cell]
      unfold dpCell
      have hmem_cand : prev ++ [e] ∈ (List.range (I.demands.length + 1)).flatMap (fun b' =>
          if decide (b' ≤ k) && decide (k - b' < T.length) then
            (T.getD (k - b') none).elim [] fun prev' =>
              (projectMinCost I r b').elim [] fun e' =>
                if decide ((prev' ++ [e']).sum ≤ 1) then [prev' ++ [e']] else []
          else []) := by
        refine List.mem_flatMap.mpr ⟨b, List.mem_range.mpr (by omega), ?_⟩
        have hcond : (decide (b ≤ k) && decide (k - b < T.length)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨Nat.min_le_left k b₀, ha_lt⟩
        rw [ite_eq_left hcond]
        change prev ++ [e] ∈ (T.getD a none).elim [] _
        rw [hprev, Option.elim_some, he, Option.elim_some,
          ite_eq_left (decide_eq_true hnext_sum)]
        exact List.mem_singleton_self _
      obtain ⟨xs, hxs_eq, hxs_le⟩ := (list_find_min_spec List.sum _).2 (prev ++ [e]) hmem_cand
      exact ⟨xs, hxs_eq, (Rat.cast_le.mpr hxs_le).trans hnext_sum_r⟩

/-- **Theorem 12 (optimality of `utilitarianOpt`)** (Appendix 7.3, `techreport.tex:1773-1799`):
for every valid rational instance `I`, `utilitarianOpt I` returns a length-`m` rational allocation
whose real counterpart is budget-feasible and maximizes `f_{util}`
(`BudgetDivisionInstance.localSatCount`) over *all* real budget-feasible allocations. -/
theorem utilitarianOpt_spec {I : RatBudgetInstance} (h : I.IsValid) :
    let xStar := RatBudgetInstance.listToRealAlloc I.numProjects (utilitarianOpt I)
    (utilitarianOpt I).length = I.numProjects ∧
    IsBudgetFeasible xStar ∧
    ∀ x : Fin I.numProjects → ℝ, IsBudgetFeasible x →
      (I.toRealInstance h).localSatCount x ≤ (I.toRealInstance h).localSatCount xStar := by
  classical
  obtain ⟨hTl, hTsound, hTopt⟩ := utilitarianTable_invariant h I.numProjects le_rfl
  set T := (List.range I.numProjects).foldl (dpStep I) [some []]
  have hvb : I.isValidBool = true := (RatBudgetInstance.isValidBool_eq_true_iff I).mpr h
  have h0_some : ∃ xs₀ : List ℚ, T.getD 0 none = some xs₀ := by
    obtain ⟨_, xs₀, hxs₀, _⟩ := hTopt (fun _ => 0) (fun _ _ => le_rfl) (by simp) 0 (Nat.zero_le _)
    exact ⟨xs₀, hxs₀⟩
  let pred (k : ℕ) : Bool := (T.getD k none).elim false fun _ => true
  have h0_pred : pred 0 = true := by
    obtain ⟨xs₀, hxs₀⟩ := h0_some; dsimp only [pred]; rw [hxs₀]; rfl
  have h0_mem : 0 ∈ (List.range T.length).reverse := by
    simp only [List.mem_reverse, List.mem_range]; omega
  cases hfind : (List.range T.length).reverse.find? pred with
  | none => exact absurd h0_pred (by simp [(List.find?_eq_none.mp hfind) 0 h0_mem])
  | some kStar =>
    have hk_mem : kStar ∈ (List.range T.length).reverse := List.mem_of_find?_eq_some hfind
    have hk_lt : kStar < T.length := by simpa using hk_mem
    have hk_pred : pred kStar = true := List.find?_some hfind
    cases hcell : T.getD kStar none with
    | none => dsimp only [pred] at hk_pred; rw [hcell] at hk_pred; cases hk_pred
    | some xsStar =>
      have hopt_eq : utilitarianOpt I = xsStar := by
        unfold utilitarianOpt
        rw [ite_eq_left hvb]
        change ((T.getD (((List.range T.length).reverse.find? pred).getD 0) none).getD _) = _
        rw [hfind, Option.getD_some, hcell, Option.getD_some]
      obtain ⟨hlen, hnn, hsum, hsat⟩ := hTsound kStar hk_lt xsStar hcell
      dsimp only
      rw [hopt_eq]
      refine ⟨hlen, ⟨fun j => ?_, ?_⟩, fun x ⟨hxa, hxb⟩ => ?_⟩
      · simp only [RatBudgetInstance.listToRealAlloc_getD]
        have hjl : j.val < xsStar.length := by rw [hlen]; exact j.isLt
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl, Option.getD_some]
        exact_mod_cast hnn _ (List.getElem_mem hjl)
      · rw [RatBudgetInstance.totalBudget_listToRealAlloc hlen]
        exact_mod_cast hsum
      · rw [← ratPrefixLocalSat_eq_localSatCount h]
        refine le_trans ?_ hsat
        let y : ℕ → ℝ := fun j => if hj : j < I.numProjects then x ⟨j, hj⟩ else 0
        have hy_sum : ((List.range I.numProjects).map y).sum ≤ 1 := by
          have haux : ∀ r : ℕ, ((List.range r).map y).sum = ∑ t ∈ Finset.range r, y t := by
            intro r; induction r with
            | zero => simp
            | succ s ih =>
              rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
              simp
          have heq2 : ∑ j : Fin I.numProjects, y j.val = ∑ j : Fin I.numProjects, x j :=
            Finset.sum_congr rfl fun j _ => dite_eq_left j.isLt
          rw [haux I.numProjects, ← Fin.sum_univ_eq_sum_range y, heq2, ← totalBudget_eq_sum]
          exact hxb
        set kx := (I.toRealInstance h).localSatCount x
        have hkx_eq : kx = realPrefixLocalSat I I.numProjects y :=
          (realPrefixLocalSat_eq_localSatCount h x).symm
        obtain ⟨hkx_lt, xs', hxs', _⟩ :=
          hTopt y (fun j hj => by simp [y, dite_eq_left hj, hxa ⟨j, hj⟩]) hy_sum kx hkx_eq.le
        have hkx_pred : pred kx = true := by dsimp only [pred]; rw [hxs']; rfl
        by_contra hgt
        push Not at hgt
        have hbefore : ∀ (N a b : ℕ), a < b → b < N →
            ∀ f : ℕ → Bool, (List.range N).reverse.find? f = some a → f b = false := by
          intro N; induction N with
          | zero => intro _ _ _ hb; omega
          | succ M ih =>
            intro a b hab hbM f hf
            rw [List.range_succ, List.reverse_append, List.reverse_singleton,
              List.singleton_append, List.find?_cons] at hf
            by_cases hb_eq : b = M
            · subst hb_eq
              cases hfb : f b
              · rfl
              · simp [hfb] at hf; omega
            · cases hfm : f M
              · simp only [hfm] at hf
                exact ih a b hab (by omega) f hf
              · simp only [hfm, Option.some.injEq] at hf; omega
        have hfalse := hbefore T.length kStar kx hgt hkx_lt pred hfind
        rw [hkx_pred] at hfalse
        cases hfalse

/-- **Theorem 12 (real existence of a demand-valued utilitarian maximizer)** (Appendix 7.3,
`techreport.tex:1773-1799`): every real `BudgetDivisionInstance n m` admits a demand-valued
budget-feasible allocation maximizing `f_{util}` (`localSatCount`) over all budget-feasible
allocations. -/
theorem exists_utilitarian_maximizer {n m : ℕ} (I : BudgetDivisionInstance n m) :
    ∃ xStar : Fin m → ℝ,
      IsBudgetFeasible xStar ∧
      (∀ j : Fin m, xStar j = 0 ∨ ∃ i : Fin n, xStar j = I.demand i j) ∧
      ∀ x : Fin m → ℝ, IsBudgetFeasible x → I.localSatCount x ≤ I.localSatCount xStar := by
  classical
  have hls_le : ∀ x : Fin m → ℝ, I.localSatCount x ≤ n * m := fun x => by
    rw [BudgetDivisionInstance.localSatCount_eq_sum]
    calc ∑ i : Fin n, ∑ j : Fin m, (if I.demand i j ≤ x j then 1 else 0)
        ≤ ∑ _i : Fin n, ∑ _j : Fin m, 1 :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
      _ = n * m := by simp
  let vals : Set ℕ := {k | ∃ x : Fin m → ℝ, IsBudgetFeasible x ∧ I.localSatCount x = k}
  have hne : vals.Nonempty := ⟨I.localSatCount 0, 0, isBudgetFeasible_zero m, rfl⟩
  have hbdd : BddAbove vals := ⟨n * m, fun k ⟨x, _, hxk⟩ => hxk ▸ hls_le x⟩
  have hmem : sSup vals ∈ vals := Nat.sSup_mem hne hbdd
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := hmem
  refine ⟨I.roundToDemands x₀, I.isBudgetFeasible_roundToDemands hx₀,
    I.roundToDemands_isDemandOrZero x₀, fun x hx => ?_⟩
  rw [I.localSatCount_roundToDemands hx₀.1, hx₀_eq]
  exact le_csSup hbdd ⟨x, hx, rfl⟩

/-! ### Unconditional non-degenerate joint-hypothesis non-vacuity witnesses -/

/-- Non-degenerate `3 × 3` tight rational budget-division instance with strictly positive distinct
demands admitting a budget-feasible solution satisfying all agents at `τ = m - 1 = 2` and
`τ = m / 2 = 3 / 2`. -/
@[expose] def tightThreeByThreeYesInstance : RatBudgetInstance where
  numProjects := 3
  demands :=
    [[1 / 2, 1 / 3, 1 / 6],
     [1 / 2, 1 / 6, 1 / 3],
     [1 / 3, 1 / 3, 1 / 3]]

/-- Non-degenerate `4 × 3` rational counterpart of Instance 1 (`libraryInstance`,
`techreport.tex:155-168`), which is tight and admits *no* budget-feasible solution for `τ = 3 / 2`
or `τ = 2` under budget `1`, while achieving `8` local satisfactions under `x =
  (1 / 2, 1 / 2, 0)`. -/
@[expose] def ratLibraryInstance : RatBudgetInstance where
  numProjects := 3
  demands :=
    [[1 / 2, 1 / 2, 0],
     [0, 1 / 2, 1 / 2],
     [3 / 5, 1 / 10, 3 / 10],
     [3 / 10, 1 / 10, 3 / 5]]

/-- Unconditional non-degenerate (`n ≥ 3, m = 3`) YES and NO witnesses for the tight decision
languages (`TightAllAgentsSatAllButOne`, `TightMinBudgetSatHalf`, `TightMinBudgetSatAllButOne`,
`TightMinBudgetSatOne`) and constructive polynomial-time solvers (`solveThreeAgentsHalf`,
`utilitarianOpt`). -/
theorem nonvacuity_tight_languages_and_solvers :
    tightThreeByThreeYesInstance ∈ TightAllAgentsSatAllButOne ∧
    ratLibraryInstance ∉ TightAllAgentsSatAllButOne ∧
    (⟨tightThreeByThreeYesInstance, 5 / 6⟩ : MinBudgetInstance) ∈ TightMinBudgetSatHalf ∧
    (⟨ratLibraryInstance, 1⟩ : MinBudgetInstance) ∉ TightMinBudgetSatHalf ∧
    (⟨tightThreeByThreeYesInstance, 5 / 6⟩ : MinBudgetInstance) ∈ TightMinBudgetSatAllButOne ∧
    (⟨ratLibraryInstance, 1⟩ : MinBudgetInstance) ∉ TightMinBudgetSatAllButOne ∧
    (⟨tightThreeByThreeYesInstance, 1 / 3⟩ : MinBudgetInstance) ∈ TightMinBudgetSatOne ∧
    (⟨tightThreeByThreeYesInstance, 1 / 6⟩ : MinBudgetInstance) ∉ TightMinBudgetSatOne ∧
    IsBudgetFeasible (RatBudgetInstance.listToRealAlloc 3
      (solveThreeAgentsHalf tightThreeByThreeYesInstance)) ∧
    8 ≤ (ratLibraryInstance.toRealInstance (by
      intro row hrow
      simp only [ratLibraryInstance, List.mem_cons, List.not_mem_nil, or_false] at hrow
      rcases hrow with rfl | rfl | rfl | rfl <;>
        refine ⟨rfl, fun q hq => ?_, by norm_num⟩ <;>
        (simp only [List.mem_cons, List.not_mem_nil, or_false] at hq;
         rcases hq with rfl | rfl | rfl <;> norm_num))).localSatCount
      (RatBudgetInstance.listToRealAlloc ratLibraryInstance.numProjects
        (utilitarianOpt ratLibraryInstance)) := by
  have ht_yes : tightThreeByThreeYesInstance.IsTight := by
    refine ⟨fun row hrow => ?_, fun row hrow => ?_⟩ <;>
      (simp only [tightThreeByThreeYesInstance, List.mem_cons, List.not_mem_nil, or_false] at hrow
       rcases hrow with rfl | rfl | rfl)
    · refine ⟨rfl, fun q hq => ?_, by norm_num⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> norm_num
    · refine ⟨rfl, fun q hq => ?_, by norm_num⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> norm_num
    · refine ⟨rfl, fun q hq => ?_, by norm_num⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> norm_num
    · norm_num
    · norm_num
    · norm_num
  have ht_lib : ratLibraryInstance.IsTight := by
    refine ⟨fun row hrow => ?_, fun row hrow => ?_⟩ <;>
      (simp only [ratLibraryInstance, List.mem_cons, List.not_mem_nil, or_false] at hrow
       rcases hrow with rfl | rfl | rfl | rfl)
    · refine ⟨rfl, fun q hq => ?_, by norm_num⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> norm_num
    · refine ⟨rfl, fun q hq => ?_, by norm_num⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> norm_num
    · refine ⟨rfl, fun q hq => ?_, by norm_num⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> norm_num
    · refine ⟨rfl, fun q hq => ?_, by norm_num⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  have hsum3 : ∀ {m : ℕ} (hm : m = 3) (f : Fin m → ℝ),
      totalBudget f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by
    intro m hm f; subst hm; rw [totalBudget_eq_sum, Fin.sum_univ_three]; rfl
  have hcov2_3 : ∀ {m : ℕ} (hm : m = 3) (f d : Fin m → ℝ),
      Covers 2 f d ↔
        (d ⟨0, by omega⟩ ≤ f ⟨0, by omega⟩ ∧ d ⟨1, by omega⟩ ≤ f ⟨1, by omega⟩) ∨
        (d ⟨0, by omega⟩ ≤ f ⟨0, by omega⟩ ∧ d ⟨2, by omega⟩ ≤ f ⟨2, by omega⟩) ∨
        (d ⟨1, by omega⟩ ≤ f ⟨1, by omega⟩ ∧ d ⟨2, by omega⟩ ≤ f ⟨2, by omega⟩) := by
    intro m hm f d; subst hm; exact covers_two_fin3_iff
  have hcov_half3 : ∀ {m : ℕ} (hm : m = 3) (f d : Fin m → ℝ),
      Covers ((m : ℝ) / 2) f d ↔ Covers 2 f d := by
    intro m hm f d; subst hm
    simpa only [Nat.cast_ofNat] using (covers_three_halves_iff (x := f) (y := d))
  have hcov_ab1_3 : ∀ {m : ℕ} (hm : m = 3) (f d : Fin m → ℝ),
      Covers ((m : ℝ) - 1) f d ↔ Covers 2 f d := by
    intro m hm f d; subst hm
    rw [show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num]
  have hcov_ab1_3n : ∀ {m : ℕ} (hm : m = 3) (f d : Fin m → ℝ),
      Covers ((m : ℝ) - ((1 : ℕ) : ℝ)) f d ↔ Covers 2 f d := by
    intro m hm f d; rw [Nat.cast_one]; exact hcov_ab1_3 hm f d
  have hm_yes : tightThreeByThreeYesInstance.numProjects = 3 := rfl
  have hd_yes : tightThreeByThreeYesInstance.demands =
      [[1 / 2, 1 / 3, 1 / 6], [1 / 2, 1 / 6, 1 / 3], [1 / 3, 1 / 3, 1 / 3]] := rfl
  have hm_lib : ratLibraryInstance.numProjects = 3 := rfl
  have hd_lib : ratLibraryInstance.demands =
      [[1 / 2, 1 / 2, 0], [0, 1 / 2, 1 / 2], [3 / 5, 1 / 10, 3 / 10],
       [3 / 10, 1 / 10, 3 / 5]] := rfl
  have hdem_getD : ∀ {I : RatBudgetInstance} (hv : I.IsValid)
      (i : Fin I.numAgents) (j : Fin I.numProjects),
      (I.toRealInstance hv).demand i j = (((I.demands.getD i.val []).getD j.val 0 : ℚ) : ℝ) := by
    intro I hv i j
    have hil : i.val < I.demands.length := i.isLt
    have hr : I.demands.getD i.val [] = I.demands[i.val] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil, Option.getD_some]
    rw [RatBudgetInstance.toRealInstance_demand, RatBudgetInstance.demandAt_eq_row_getD hil, hr]
  have hlib_not2 : ∀ hv : ratLibraryInstance.IsValid,
      ¬ (ratLibraryInstance.toRealInstance hv).AllAgentsSat 2 := by
    intro hv ⟨x, ⟨hx0, hxsum⟩, hsat⟩
    have hn0 := hx0 ⟨0, by decide⟩; have hn1 := hx0 ⟨1, by decide⟩; have hn2 := hx0 ⟨2, by decide⟩
    have hsum : x ⟨0, by decide⟩ + x ⟨1, by decide⟩ + x ⟨2, by decide⟩ ≤ 1 := by
      rwa [hsum3 hm_lib x] at hxsum
    have h0 := (hcov2_3 hm_lib x _).mp (hsat ⟨0, by decide⟩)
    have h1 := (hcov2_3 hm_lib x _).mp (hsat ⟨1, by decide⟩)
    have h2 := (hcov2_3 hm_lib x _).mp (hsat ⟨2, by decide⟩)
    have h3 := (hcov2_3 hm_lib x _).mp (hsat ⟨3, by decide⟩)
    simp only [hdem_getD hv, hd_lib, List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2 h3
    norm_num at h0 h1 h2 h3
    by_cases hy1 : (1 : ℝ) / 2 ≤ x ⟨1, by decide⟩
    · have hy2 : (3 : ℝ) / 10 ≤ x ⟨2, by decide⟩ := by
        rcases h2 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      have hy0 : (3 : ℝ) / 10 ≤ x ⟨0, by decide⟩ := by
        rcases h3 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      linarith
    · have hy0 : (1 : ℝ) / 2 ≤ x ⟨0, by decide⟩ := by
        rcases h0 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      have hy2 : (1 : ℝ) / 2 ≤ x ⟨2, by decide⟩ := by
        rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      rcases h2 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  have hyes_56 : (tightThreeByThreeYesInstance.toRealInstance ht_yes.1).MinBudgetSat 2
      (((5 / 6 : ℚ) : ℝ)) := by
    let x : Fin tightThreeByThreeYesInstance.numProjects → ℝ :=
      fun j => if j.val = 0 then 1 / 2 else if j.val = 1 then 1 / 3 else 0
    refine ⟨x, fun j => by dsimp only [x]; split_ifs <;> norm_num, ?_, fun i => ?_⟩
    · rw [hsum3 hm_yes x]; simp only [x]; norm_num
    · have hi3 : i.val < 3 := i.isLt
      refine (hcov2_3 hm_yes x _).mpr (Or.inl ⟨?_, ?_⟩)
      · rw [hdem_getD ht_yes.1, hd_yes]
        dsimp only [x]; interval_cases i.val <;> norm_num
      · rw [hdem_getD ht_yes.1, hd_yes]
        dsimp only [x]; interval_cases i.val <;> norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, hxa, hxb, hxs⟩ := hyes_56
    exact ⟨ht_yes.1, ht_yes, by decide, x, ⟨hxa, hxb.trans (by norm_num)⟩,
      fun i => (hcov_ab1_3n hm_yes x _).mpr (hxs i)⟩
  · rintro ⟨hv, _, _, x, hxf, hxs⟩
    exact hlib_not2 hv ⟨x, hxf, fun i => (hcov_ab1_3n hm_lib x _).mp (hxs i)⟩
  · obtain ⟨x, hxa, hxb, hxs⟩ := hyes_56
    exact ⟨ht_yes.1, ht_yes, x, hxa, hxb, fun i => (hcov_half3 hm_yes x _).mpr (hxs i)⟩
  · rintro ⟨hv, _, x, hxa, hxb, hxs⟩
    exact hlib_not2 hv ⟨x, ⟨hxa, by simpa using hxb⟩, fun i => (hcov_half3 hm_lib x _).mp (hxs i)⟩
  · obtain ⟨x, hxa, hxb, hxs⟩ := hyes_56
    exact ⟨ht_yes.1, ht_yes, by decide, x, hxa, hxb, fun i => (hcov_ab1_3 hm_yes x _).mpr (hxs i)⟩
  · rintro ⟨hv, _, _, x, hxa, hxb, hxs⟩
    exact hlib_not2 hv ⟨x, ⟨hxa, by simpa using hxb⟩, fun i => (hcov_ab1_3 hm_lib x _).mp (hxs i)⟩
  · let x1 : Fin tightThreeByThreeYesInstance.numProjects → ℝ :=
      fun j => if j.val = 1 then 1 / 3 else 0
    refine ⟨ht_yes.1, ht_yes, by decide, x1,
      fun j => by dsimp only [x1]; split_ifs <;> norm_num, ?_, fun i => ?_⟩
    · rw [hsum3 hm_yes x1]; simp only [x1]; norm_num
    · have hi3 : i.val < 3 := i.isLt
      refine covers_one_iff.mpr ⟨⟨1, by decide⟩, ?_⟩
      rw [hdem_getD ht_yes.1, hd_yes]
      dsimp only [x1]; interval_cases i.val <;> norm_num
  · rintro ⟨hv, _, _, x, hxa, hxb, hxs⟩
    obtain ⟨j, hj⟩ := covers_one_iff.mp (hxs ⟨2, by decide⟩)
    rw [hdem_getD hv, hd_yes] at hj
    have hj3 : j.val < 3 := j.isLt
    have h13 : (1 : ℝ) / 3 ≤ x j := by
      have hq : ((([[1 / 2, 1 / 3, 1 / 6], [1 / 2, 1 / 6, 1 / 3],
          [1 / 3, 1 / 3, 1 / 3]] : List (List ℚ)).getD 2 []).getD j.val 0 : ℝ) = 1 / 3 := by
        interval_cases j.val <;> norm_num
      linarith
    have hle_tot : x j ≤ totalBudget x := by
      rw [totalBudget_eq_sum]
      exact Finset.single_le_sum (fun r _ => hxa r) (Finset.mem_univ j)
    have hxb' : totalBudget x ≤ 1 / 6 := by simpa using hxb
    linarith
  · exact (solveThreeAgentsHalf_spec ht_yes.1 (by decide)).2.1
  · let w : List ℚ := [1 / 2, 1 / 2, 0]
    let xw := RatBudgetInstance.listToRealAlloc ratLibraryInstance.numProjects w
    have hwl : w.length = ratLibraryInstance.numProjects := rfl
    have hwf : IsBudgetFeasible xw := by
      refine ⟨fun j => ?_, ?_⟩
      · have hj3 : j.val < 3 := j.isLt
        dsimp only [xw, RatBudgetInstance.listToRealAlloc_getD, w]
        exact Rat.cast_nonneg.mpr (by interval_cases j.val <;> norm_num)
      · dsimp only [xw]
        rw [RatBudgetInstance.totalBudget_listToRealAlloc hwl]
        norm_num [w]
    have hopt := (utilitarianOpt_spec ht_lib.1).2.2 xw hwf
    have h8 : 8 ≤ (ratLibraryInstance.toRealInstance ht_lib.1).localSatCount xw := by
      rw [← ratPrefixLocalSat_eq_localSatCount ht_lib.1]
      unfold ratPrefixLocalSat
      rw [hm_lib, hd_lib, show List.range 3 = [0, 1, 2] from rfl]
      simp only [w, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.filter_cons,
        List.filter_nil, List.getD_cons_zero, List.getD_cons_succ]
      norm_num
    exact h8.trans hopt

end Papers.arxiv_2502_00484

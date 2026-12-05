module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuefan Cao, Xiaoyu Li, Yingyu Liang,
   Zhizhou Sha, Zhenmei Shi, Zhao Song, Jiahao Zhang, "Dissecting Submission Limit in
   Desk-Rejections: A Mathematical Analysis of Fairness in AI Conference Policies",
   arXiv:2502.00690v1, https://arxiv.org/abs/2502.00690v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00690.Defs
public import Papers.arxiv_2502_00690.Dilemma
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fairness Metric Inequalities, Matrix Equivalences, and LP Relaxation Refutation

This module formalizes Section 5.1, the matrix-equivalence and technical lemmas of Sections 5.2–5.3
and Appendix B (`main.tex:455-602`, `971-1174`), together with formal counterexamples, repairs,
and the refutation of the LP-relaxation equivalence claim (Theorem 5.16 / Theorem B.9) from
`arXiv:2502.00690`.

## Main results

- `prop_fair_metric_ineq`: Proposition B.1 (`lem:fair_metric_ineq_append`, `main.tex:977-992`),
  `ζ_group(S) ≤ ζ_ind(S)` for any paper subset `S`.
- `counterexample_prop_fair_metric_ineq_literal`: counterexample to the reversed inequality
  `ζ_ind(S) ≤ ζ_group(S)` written in Proposition 5.6 (`lem:fair_metric_ineq`, `main.tex:502-507`).
- `fact_author_paper_count`: Fact B.2 (`fact:author_paper_count`, `main.tex:998-1010`),
  `(W r)_i = |{p_j ∈ S : a_i ∈ A_j}|`.
- `prop_equiv_individual`: Proposition 5.10 / B.3 (`prop:equiv_individual` /
  `prop:equiv_individual_append`, `main.tex:543-545`, `1015-1040`), equivalence between the set
  and matrix forms of individual fairness minimization.
- `counterexample_useful_lemma_literal`, `lemma_useful_repaired`,
  `lemma_useful_of_uniform_degree`: counterexample to literal Lemma B.6 (`lem:useful_lemma`,
  `main.tex:1060-1093`) using `min_i |P_i|` and its sharp repair using `max_i |P_i|`.
- `prop_equiv_group`: Proposition 5.14 / B.8 (`lem:group_fair_min_equiv` /
  `lem:group_fair_min_equiv_append`, `main.tex:581-583`, `1135-1162`), equivalence between the set
  and matrix integer-program forms of group fairness minimization.
- `standing_hypotheses_nonvacuity`, `refute_thm_lp_equiv_value_gap`,
  `refute_thm_lp_equiv_no_integral_lp_opt`, `refute_thm_lp_equiv_family`,
  `triangle_alg1_threshold_suboptimal`: refutation of Theorem 5.16 / B.9 (`thm:lp_equiv` /
  `thm:lp_equiv_append`, `main.tex:599-601`, `1164-1173`) under all standing hypotheses, showing a
  strict integrality gap (`3/2 > 1` on `triangleInstance`, and `n(n-2)/(n-1) > n-2` for all
  `n ≥ 3`) and that the unique LP maximizer is non-integral.
-/

public section

namespace Papers.arxiv_2502_00690

open scoped Matrix

/-! ### Section 5.1 / Appendix B.1: Relationship of Fairness Metrics -/

/-- Proposition B.1 (`lem:fair_metric_ineq_append`, `main.tex:977-992`): for `n > 0` and any
paper subset `S`, `ζ_group(S) ≤ ζ_ind(S)`. -/
theorem prop_fair_metric_ineq {n m : ℕ} (hn : 0 < n) (inst : SubmissionLimitInstance n m)
    (S : Finset (Fin m)) :
    inst.groupFairness S ≤ inst.individualFairness S := by
  rw [inst.groupFairness_eq]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  rw [div_le_iff₀ hn_pos]
  calc
    ∑ i : Fin n, inst.authorCost i S
        ≤ ∑ _i : Fin n, inst.individualFairness S :=
          Finset.sum_le_sum fun i _ ↦ inst.authorCost_le_individualFairness S i
    _ = inst.individualFairness S * (n : ℝ) := by simp [mul_comm]

/-- Concrete 2-author, 2-paper instance (`x = 1`, `P_0 = {p_0, p_1}`, `P_1 = {p_1}`) used to
refute the reversed inequality printed in Proposition 5.6 (`main.tex:505`) and the literal `min`
form of Lemma B.6 (`main.tex:1060-1066`). -/
def asymTwoAuthorInstance : SubmissionLimitInstance 2 2 where
  papers i :=
    match i with
    | ⟨0, _⟩ => {0, 1}
    | ⟨1, _⟩ => {1}
  limit := 1
  limit_pos := Nat.one_pos

/-- Every author in `asymTwoAuthorInstance` submits at least one paper. -/
theorem asymTwoAuthorInstance_papers_nonempty (i : Fin 2) :
    (asymTwoAuthorInstance.papers i).Nonempty := by
  fin_cases i <;> decide

/-- Counterexample to the literal inequality `ζ_ind(S) ≤ ζ_group(S)` written in Proposition 5.6
(`lem:fair_metric_ineq`, `main.tex:502-507`), which reverses the true direction proved in
Proposition B.1 (`lem:fair_metric_ineq_append`, `main.tex:977-992`). -/
theorem counterexample_prop_fair_metric_ineq_literal :
    ∃ (n m : ℕ) (_ : 0 < n) (inst : SubmissionLimitInstance n m) (S : Finset (Fin m)),
      (∀ i : Fin n, (inst.papers i).Nonempty) ∧
      inst.IsFeasible S ∧
      inst.groupFairness S < inst.individualFairness S := by
  refine ⟨2, 2, by omega, asymTwoAuthorInstance, {0},
    asymTwoAuthorInstance_papers_nonempty, ?_, ?_⟩
  · rw [asymTwoAuthorInstance.isFeasible_iff]
    intro i
    fin_cases i
    · change (asymTwoAuthorInstance.remainingPapers {0} 0).card ≤ asymTwoAuthorInstance.limit
      rw [SubmissionLimitInstance.remainingPapers_eq_inter]
      decide
    · change (asymTwoAuthorInstance.remainingPapers {0} 1).card ≤ asymTwoAuthorInstance.limit
      rw [SubmissionLimitInstance.remainingPapers_eq_inter]
      decide
  · have hc0 : asymTwoAuthorInstance.authorCost 0 {0} = 1 / 2 := by
      rw [asymTwoAuthorInstance.authorCost_eq]
      have hp : (asymTwoAuthorInstance.papers 0).card = 2 := by decide
      have hr : (asymTwoAuthorInstance.remainingPapers {0} 0).card = 1 := by
        rw [SubmissionLimitInstance.remainingPapers_eq_inter]
        decide
      rw [hp, hr]
      norm_num
    have hc1 : asymTwoAuthorInstance.authorCost 1 {0} = 1 := by
      rw [asymTwoAuthorInstance.authorCost_eq]
      have hp : (asymTwoAuthorInstance.papers 1).card = 1 := by decide
      have hr : (asymTwoAuthorInstance.remainingPapers {0} 1).card = 0 := by
        rw [SubmissionLimitInstance.remainingPapers_eq_inter]
        decide
      rw [hp, hr]
      norm_num
    have hg : asymTwoAuthorInstance.groupFairness {0} = 3 / 4 := by
      rw [asymTwoAuthorInstance.groupFairness_eq, Fin.sum_univ_two, hc0, hc1]
      norm_num
    have hind : (1 : ℝ) ≤ asymTwoAuthorInstance.individualFairness {0} := by
      rw [← hc1]
      exact asymTwoAuthorInstance.authorCost_le_individualFairness _ 1
    linarith

/-! ### Section 5.2 / Appendix B.2: Fact B.2 and Matrix Equivalence for `ζ_ind` -/

/-- Fact B.2 (`fact:author_paper_count`, `main.tex:998-1010`): for every author `a_i` and kept
paper subset `S`, `(W r)_i = |{p_j ∈ S : a_i ∈ A_j}|` where `r` is the 0-1 indicator of `S`. -/
theorem fact_author_paper_count {n m : ℕ} (inst : SubmissionLimitInstance n m)
    (S : Finset (Fin m)) (i : Fin n) :
    (inst.authorPaperMatrix *ᵥ SubmissionLimitInstance.indicatorVec S) i =
      ((inst.remainingPapers S i).card : ℝ) := by
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ j : Fin m,
      inst.authorPaperMatrix i j * SubmissionLimitInstance.indicatorVec S j =
        if j ∈ inst.remainingPapers S i then (1 : ℝ) else 0 := by
    intro j
    simp only [inst.authorPaperMatrix_apply, SubmissionLimitInstance.indicatorVec_apply,
      inst.mem_remainingPapers_iff]
    by_cases h1 : j ∈ inst.papers i <;> by_cases h2 : j ∈ S <;> simp [h1, h2]
  simp_rw [hterm]
  simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Fact B.2 stated directly for any binary vector `r ∈ {0, 1}^m`. -/
theorem mulVec_eq_card_remainingPapers_of_binary {n m : ℕ} (inst : SubmissionLimitInstance n m)
    {r : Fin m → ℝ} (hr : SubmissionLimitInstance.IsBinaryVec r) (i : Fin n) :
    (inst.authorPaperMatrix *ᵥ r) i =
      ((inst.remainingPapers (SubmissionLimitInstance.supportOfVec r) i).card : ℝ) := by
  conv_lhs => rw [← SubmissionLimitInstance.indicatorVec_supportOfVec hr]
  exact fact_author_paper_count inst _ i

/-- Constraint equivalence in Propositions 5.10 / B.3 and 5.14 / B.8: `S` satisfies the submission
limit constraint iff its indicator vector `r` satisfies `(W r) / x ≤ 1_n`. -/
theorem isFeasible_iff_isMatrixFeasible {n m : ℕ} (inst : SubmissionLimitInstance n m)
    (S : Finset (Fin m)) :
    inst.IsFeasible S ↔ inst.IsMatrixFeasible (SubmissionLimitInstance.indicatorVec S) := by
  rw [inst.isFeasible_iff, inst.isMatrixFeasible_iff]
  refine forall_congr' fun i ↦ ?_
  rw [fact_author_paper_count inst S i]
  exact Nat.cast_le.symm

/-- Objective equivalence in Proposition 5.10 / B.3 (`main.tex:1022-1031`): when `n > 0` and every
author submits at least one paper, `‖1_n - D⁻¹ W r‖_∞ = ζ_ind(S)`. -/
theorem indMatrixObj_indicatorVec {n m : ℕ} (hn : 0 < n) (inst : SubmissionLimitInstance n m)
    (hP : ∀ i : Fin n, (inst.papers i).Nonempty) (S : Finset (Fin m)) :
    inst.indMatrixObj (SubmissionLimitInstance.indicatorVec S) = inst.individualFairness S := by
  rw [inst.indMatrixObj_eq]
  set v : Fin n → ℝ :=
    (fun _ : Fin n ↦ (1 : ℝ)) -
      inst.degDiagInvMatrix *ᵥ (inst.authorPaperMatrix *ᵥ SubmissionLimitInstance.indicatorVec S)
  have hv_coord : ∀ i : Fin n, v i = inst.authorCost i S := by
    intro i
    change 1 - (inst.degDiagInvMatrix *ᵥ
      (inst.authorPaperMatrix *ᵥ SubmissionLimitInstance.indicatorVec S)) i = inst.authorCost i S
    rw [inst.degDiagInvMatrix_mulVec_apply, fact_author_paper_count inst S i,
      inst.authorCost_eq_one_sub i S (hP i)]
  have hv_norm : ∀ i : Fin n, ‖v i‖ = inst.authorCost i S := by
    intro i
    rw [hv_coord i, Real.norm_eq_abs, abs_of_nonneg (inst.authorCost_nonneg i S)]
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (inst.individualFairness_nonneg S)]
    intro i
    rw [hv_norm i]
    exact inst.authorCost_le_individualFairness S i
  · rw [inst.individualFairness_le_iff S hn]
    intro i
    rw [← hv_norm i]
    exact norm_le_pi_norm v i

/-- Proposition 5.10 / B.3 (`prop:equiv_individual` / `prop:equiv_individual_append`,
`main.tex:543-545`, `1015-1040`): for `n > 0` and nonempty author paper sets, a subset `S ⊆ P`
is optimal for Definition 5.7 iff its indicator vector `r` is optimal for the matrix integer
program in Definition 5.9. -/
theorem prop_equiv_individual {n m : ℕ} (hn : 0 < n) (inst : SubmissionLimitInstance n m)
    (hP : ∀ i : Fin n, (inst.papers i).Nonempty) (S : Finset (Fin m)) :
    inst.IsIndFairOptimal S ↔
      inst.IsIndFairMatrixOptimal (SubmissionLimitInstance.indicatorVec S) := by
  rw [inst.isIndFairOptimal_iff, inst.isIndFairMatrixOptimal_iff]
  constructor
  · rintro ⟨hfeas, hopt⟩
    refine ⟨SubmissionLimitInstance.indicatorVec_isBinaryVec S,
      (isFeasible_iff_isMatrixFeasible inst S).1 hfeas, fun r' hr' hfeas' ↦ ?_⟩
    have hr'_eq := SubmissionLimitInstance.indicatorVec_supportOfVec hr'
    rw [← hr'_eq, indMatrixObj_indicatorVec hn inst hP, indMatrixObj_indicatorVec hn inst hP]
    rw [← hr'_eq, ← isFeasible_iff_isMatrixFeasible inst] at hfeas'
    exact hopt _ hfeas'
  · rintro ⟨_, hfeas, hopt⟩
    refine ⟨(isFeasible_iff_isMatrixFeasible inst S).2 hfeas, fun T hT ↦ ?_⟩
    have hle := hopt (SubmissionLimitInstance.indicatorVec T)
      (SubmissionLimitInstance.indicatorVec_isBinaryVec T)
      ((isFeasible_iff_isMatrixFeasible inst T).1 hT)
    rwa [indMatrixObj_indicatorVec hn inst hP, indMatrixObj_indicatorVec hn inst hP] at hle

/-! ### Appendix B.2: Lemma B.6 Counterexample and Sharp Repair -/

/-- Counterexample to the literal statement of Lemma B.6 (`lem:useful_lemma`,
`main.tex:1060-1093`), which uses `min_{i ∈ [n]} |P_i|` instead of `max_{i ∈ [n]} |P_i|`.
On `asymTwoAuthorInstance` (`P_0 = {p_0, p_1}`, `P_1 = {p_1}`), taking `r = (0, 1)` (keeping `p_1`)
gives `(W r)_0 = 1 ≥ 1` and `(W r)_1 = 1 ≥ 1`, yet
`‖1_n - D⁻¹ W r‖_∞ = 1/2 > 0 = 1 - 1 / min_i |P_i|`. -/
theorem counterexample_useful_lemma_literal :
    ∃ (n m : ℕ) (hn : 0 < n) (inst : SubmissionLimitInstance n m) (r : Fin m → ℝ),
      (∀ i : Fin n, (inst.papers i).Nonempty) ∧
      SubmissionLimitInstance.IsBinaryVec r ∧
      (∀ i : Fin n, 1 ≤ (inst.authorPaperMatrix *ᵥ r) i) ∧
      1 - 1 / ((Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        fun i : Fin n ↦ (inst.papers i).card : ℕ) : ℝ) < inst.indMatrixObj r := by
  refine ⟨2, 2, by omega, asymTwoAuthorInstance,
    SubmissionLimitInstance.indicatorVec {1},
    asymTwoAuthorInstance_papers_nonempty,
    SubmissionLimitInstance.indicatorVec_isBinaryVec _, ?_, ?_⟩
  · intro i
    rw [fact_author_paper_count]
    fin_cases i
    · change (1 : ℝ) ≤ ((asymTwoAuthorInstance.remainingPapers {1} 0).card : ℝ)
      have hcard : (asymTwoAuthorInstance.remainingPapers {1} 0).card = 1 := by
        rw [SubmissionLimitInstance.remainingPapers_eq_inter]
        decide
      rw [hcard]
      norm_num
    · change (1 : ℝ) ≤ ((asymTwoAuthorInstance.remainingPapers {1} 1).card : ℝ)
      have hcard : (asymTwoAuthorInstance.remainingPapers {1} 1).card = 1 := by
        rw [SubmissionLimitInstance.remainingPapers_eq_inter]
        decide
      rw [hcard]
      norm_num
  · rw [indMatrixObj_indicatorVec (by omega) asymTwoAuthorInstance
      asymTwoAuthorInstance_papers_nonempty]
    have hmin : (Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        fun i : Fin 2 ↦ (asymTwoAuthorInstance.papers i).card) = 1 := by
      decide
    have hc0 : asymTwoAuthorInstance.authorCost 0 {1} = 1 / 2 := by
      rw [asymTwoAuthorInstance.authorCost_eq]
      have hp : (asymTwoAuthorInstance.papers 0).card = 2 := by decide
      have hr : (asymTwoAuthorInstance.remainingPapers {1} 0).card = 1 := by
        rw [SubmissionLimitInstance.remainingPapers_eq_inter]
        decide
      rw [hp, hr]
      norm_num
    have hind : (1 / 2 : ℝ) ≤ asymTwoAuthorInstance.individualFairness {1} := by
      rw [← hc0]
      exact asymTwoAuthorInstance.authorCost_le_individualFairness _ 0
    rw [hmin]
    norm_num
    linarith

/-- Sharp repair of Lemma B.6 (`lem:useful_lemma`, `main.tex:1060-1093`): replacing `min_i |P_i|`
with `max_i |P_i|` (matching line 1086 of the source proof) gives an exact equivalence for every
binary vector `r ∈ {0, 1}^m` whenever `n > 0` and all authors have nonempty paper sets. -/
theorem lemma_useful_repaired {n m : ℕ} (hn : 0 < n) (inst : SubmissionLimitInstance n m)
    (hP : ∀ i : Fin n, (inst.papers i).Nonempty) {r : Fin m → ℝ}
    (hr : SubmissionLimitInstance.IsBinaryVec r) :
    inst.indMatrixObj r ≤
        1 - 1 / ((Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          fun i : Fin n ↦ (inst.papers i).card : ℕ) : ℝ) ↔
      ∀ i : Fin n, 1 ≤ (inst.authorPaperMatrix *ᵥ r) i := by
  set S := SubmissionLimitInstance.supportOfVec r
  have hr_eq : SubmissionLimitInstance.indicatorVec S = r :=
    SubmissionLimitInstance.indicatorVec_supportOfVec hr
  set maxDeg : ℕ :=
    Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i : Fin n ↦ (inst.papers i).card
  have hmax_ge : ∀ i : Fin n, (inst.papers i).card ≤ maxDeg :=
    fun i ↦ Finset.le_sup' (fun k : Fin n ↦ (inst.papers k).card) (Finset.mem_univ i)
  have hmax_pos : (0 : ℝ) < (maxDeg : ℝ) := by
    have h0 : 0 < (inst.papers ⟨0, hn⟩).card := (hP ⟨0, hn⟩).card_pos
    exact Nat.cast_pos.2 (lt_of_lt_of_le h0 (hmax_ge ⟨0, hn⟩))
  rw [← hr_eq, indMatrixObj_indicatorVec hn inst hP S, inst.individualFairness_le_iff S hn]
  constructor
  · intro h i
    rw [fact_author_paper_count inst S i]
    have hci := h i
    rw [inst.authorCost_eq_one_sub i S (hP i)] at hci
    have hpi_pos : (0 : ℝ) < ((inst.papers i).card : ℝ) := Nat.cast_pos.2 (hP i).card_pos
    have hinv_pos : (0 : ℝ) < 1 / (maxDeg : ℝ) := one_div_pos.2 hmax_pos
    have hfrac_pos : (0 : ℝ) < ((inst.remainingPapers S i).card : ℝ) / ((inst.papers i).card : ℝ) :=
      by linarith
    have hcard_pos_real : (0 : ℝ) < ((inst.remainingPapers S i).card : ℝ) :=
      (div_pos_iff_of_pos_right hpi_pos).1 hfrac_pos
    have hcard_pos : 0 < (inst.remainingPapers S i).card := Nat.cast_pos.1 hcard_pos_real
    exact_mod_cast hcard_pos
  · intro h i
    rw [inst.authorCost_eq_one_sub i S (hP i)]
    have hi := h i
    rw [fact_author_paper_count inst S i] at hi
    have hpi_pos : (0 : ℝ) < ((inst.papers i).card : ℝ) := Nat.cast_pos.2 (hP i).card_pos
    have hpi_le : ((inst.papers i).card : ℝ) ≤ (maxDeg : ℝ) := Nat.cast_le.2 (hmax_ge i)
    have h1 : 1 / (maxDeg : ℝ) ≤ 1 / ((inst.papers i).card : ℝ) :=
      one_div_le_one_div_of_le hpi_pos hpi_le
    have h2 : 1 / ((inst.papers i).card : ℝ) ≤
        ((inst.remainingPapers S i).card : ℝ) / ((inst.papers i).card : ℝ) :=
      div_le_div_of_nonneg_right hi hpi_pos.le
    linarith

/-- Uniform-degree corollary: when every author has the same number of submitted papers `d > 0`,
`min_i |P_i| = max_i |P_i| = d`, so the literal threshold in Lemma B.6 holds. -/
theorem lemma_useful_of_uniform_degree {n m d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (inst : SubmissionLimitInstance n m) (hdeg : ∀ i : Fin n, (inst.papers i).card = d)
    {r : Fin m → ℝ} (hr : SubmissionLimitInstance.IsBinaryVec r) :
    inst.indMatrixObj r ≤ 1 - 1 / (d : ℝ) ↔
      ∀ i : Fin n, 1 ≤ (inst.authorPaperMatrix *ᵥ r) i := by
  have hP : ∀ i : Fin n, (inst.papers i).Nonempty := fun i ↦
    Finset.card_pos.1 (by rw [hdeg i]; exact hd)
  have hmax : (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      fun i : Fin n ↦ (inst.papers i).card) = d := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun i _ ↦ (hdeg i).le
    · rw [← hdeg ⟨0, hn⟩]
      exact Finset.le_sup' (fun i : Fin n ↦ (inst.papers i).card) (Finset.mem_univ ⟨0, hn⟩)
  simpa [hmax] using lemma_useful_repaired hn inst hP hr

/-! ### Section 5.3 / Appendix B.3: Matrix Equivalence for `ζ_group` -/

/-- Objective identity in Proposition 5.14 / B.8 (`main.tex:1141-1148`): when `n > 0` and every
author submits at least one paper, `1_nᵀ D⁻¹ W r = n * (1 - ζ_group(S))`. -/
theorem groupMatrixObj_indicatorVec {n m : ℕ} (hn : 0 < n) (inst : SubmissionLimitInstance n m)
    (hP : ∀ i : Fin n, (inst.papers i).Nonempty) (S : Finset (Fin m)) :
    inst.groupMatrixObj (SubmissionLimitInstance.indicatorVec S) =
      (n : ℝ) * (1 - inst.groupFairness S) := by
  rw [inst.groupMatrixObj_eq_sum, inst.groupFairness_eq]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hsum :
      ∑ i : Fin n, (inst.authorPaperMatrix *ᵥ SubmissionLimitInstance.indicatorVec S) i /
          ((inst.papers i).card : ℝ) =
        ∑ i : Fin n, (1 - inst.authorCost i S) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fact_author_paper_count inst S i, inst.authorCost_eq_one_sub i S (hP i)]
    ring
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  field_simp [hn_ne]

/-- Proposition 5.14 / B.8 (`lem:group_fair_min_equiv` / `lem:group_fair_min_equiv_append`,
`main.tex:581-583`, `1135-1162`): for `n > 0` and nonempty author paper sets, a subset `S ⊆ P`
minimizes `ζ_group` over feasible sets iff its indicator vector `r` maximizes `1_nᵀ D⁻¹ W r`
over binary matrix-feasible vectors. -/
theorem prop_equiv_group {n m : ℕ} (hn : 0 < n) (inst : SubmissionLimitInstance n m)
    (hP : ∀ i : Fin n, (inst.papers i).Nonempty) (S : Finset (Fin m)) :
    inst.IsGroupFairOptimal S ↔
      inst.IsGroupFairMatrixOptimal (SubmissionLimitInstance.indicatorVec S) := by
  rw [inst.isGroupFairOptimal_iff, inst.isGroupFairMatrixOptimal_iff]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  constructor
  · rintro ⟨hfeas, hopt⟩
    refine ⟨SubmissionLimitInstance.indicatorVec_isBinaryVec S,
      (isFeasible_iff_isMatrixFeasible inst S).1 hfeas, fun r' hr' hfeas' ↦ ?_⟩
    have hr'_eq := SubmissionLimitInstance.indicatorVec_supportOfVec hr'
    rw [← hr'_eq, groupMatrixObj_indicatorVec hn inst hP, groupMatrixObj_indicatorVec hn inst hP]
    rw [← hr'_eq, ← isFeasible_iff_isMatrixFeasible inst] at hfeas'
    have hle := hopt _ hfeas'
    nlinarith
  · rintro ⟨_, hfeas, hopt⟩
    refine ⟨(isFeasible_iff_isMatrixFeasible inst S).2 hfeas, fun T hT ↦ ?_⟩
    have hle := hopt (SubmissionLimitInstance.indicatorVec T)
      (SubmissionLimitInstance.indicatorVec_isBinaryVec T)
      ((isFeasible_iff_isMatrixFeasible inst T).1 hT)
    rw [groupMatrixObj_indicatorVec hn inst hP, groupMatrixObj_indicatorVec hn inst hP] at hle
    nlinarith

/-! ### Section 5.3 / Appendix B.3: Refutation of Theorem 5.16 / Theorem B.9 (LP Relaxation) -/

/-- Standing-hypothesis non-vacuity witness: `triangleInstance` satisfies every standing and local
hypothesis of `arXiv:2502.00690` (`n = 3 > 0`, `m = 3 > 0`, `x = 1 > 0`, every author submits at
least one paper, every paper has at least one author, and the feasible set is nonempty). -/
theorem standing_hypotheses_nonvacuity :
    0 < (3 : ℕ) ∧ 0 < triangleInstance.limit ∧
      (∀ i : Fin 3, (triangleInstance.papers i).Nonempty) ∧
      (∀ j : Fin 3, (triangleInstance.paperAuthors j).Nonempty) ∧
      ∃ S : Finset (Fin 3), triangleInstance.IsFeasible S :=
  ⟨by omega, triangleInstance.limit_pos, triangleInstance_papers_nonempty,
    triangleInstance_paperAuthors_nonempty, ∅, triangleInstance.isFeasible_empty⟩

private theorem triangle_mulVec_0 (r : Fin 3 → ℝ) :
    (triangleInstance.authorPaperMatrix *ᵥ r) 0 = r 0 + r 1 := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  simp [SubmissionLimitInstance.authorPaperMatrix_apply, triangleInstance_papers_0]

private theorem triangle_mulVec_1 (r : Fin 3 → ℝ) :
    (triangleInstance.authorPaperMatrix *ᵥ r) 1 = r 0 + r 2 := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  simp [SubmissionLimitInstance.authorPaperMatrix_apply, triangleInstance_papers_1]

private theorem triangle_mulVec_2 (r : Fin 3 → ℝ) :
    (triangleInstance.authorPaperMatrix *ᵥ r) 2 = r 1 + r 2 := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  simp [SubmissionLimitInstance.authorPaperMatrix_apply, triangleInstance_papers_2]

/-- On `triangleInstance`, the group-fairness matrix objective simplifies to `r 0 + r 1 + r 2`. -/
theorem triangle_groupMatrixObj_eq_sum (r : Fin 3 → ℝ) :
    triangleInstance.groupMatrixObj r = r 0 + r 1 + r 2 := by
  rw [triangleInstance.groupMatrixObj_eq_sum, Fin.sum_univ_three, triangle_mulVec_0,
    triangle_mulVec_1, triangle_mulVec_2]
  have hp0 : (triangleInstance.papers 0).card = 2 := triangleInstance_card_papers 0
  have hp1 : (triangleInstance.papers 1).card = 2 := triangleInstance_card_papers 1
  have hp2 : (triangleInstance.papers 2).card = 2 := triangleInstance_card_papers 2
  rw [hp0, hp1, hp2]
  norm_num
  ring

private lemma triangle_isMatrixFeasible_coords {r : Fin 3 → ℝ}
    (hfeas : triangleInstance.IsMatrixFeasible r) :
    r 0 + r 1 ≤ 1 ∧ r 0 + r 2 ≤ 1 ∧ r 1 + r 2 ≤ 1 := by
  rw [triangleInstance.isMatrixFeasible_iff] at hfeas
  have h0 := hfeas 0
  have h1 := hfeas 1
  have h2 := hfeas 2
  rw [triangle_mulVec_0, triangleInstance_limit] at h0
  rw [triangle_mulVec_1, triangleInstance_limit] at h1
  rw [triangle_mulVec_2, triangleInstance_limit] at h2
  norm_num at h0 h1 h2
  exact ⟨h0, h1, h2⟩

/-- Every binary feasible vector on `triangleInstance` achieves group-matrix objective at most
`1`. -/
theorem triangle_ip_obj_le_one {r : Fin 3 → ℝ} (hbin : SubmissionLimitInstance.IsBinaryVec r)
    (hfeas : triangleInstance.IsMatrixFeasible r) :
    triangleInstance.groupMatrixObj r ≤ 1 := by
  obtain ⟨h0, h1, h2⟩ := triangle_isMatrixFeasible_coords hfeas
  rw [triangle_groupMatrixObj_eq_sum]
  rw [SubmissionLimitInstance.isBinaryVec_iff] at hbin
  rcases hbin 0 with hr0 | hr0 <;> rcases hbin 1 with hr1 | hr1 <;>
    rcases hbin 2 with hr2 | hr2 <;> linarith

/-- The integer vector `(1, 0, 0)` is optimal for the integer program
(Definition 5.13, `def:group_fair_min_mat_new`) on `triangleInstance`, with objective value `1`. -/
theorem triangle_ip_optimal_unit :
    triangleInstance.IsGroupFairMatrixOptimal
        (SubmissionLimitInstance.indicatorVec ({0} : Finset (Fin 3))) ∧
      triangleInstance.groupMatrixObj
        (SubmissionLimitInstance.indicatorVec ({0} : Finset (Fin 3))) = 1 := by
  set r0 := SubmissionLimitInstance.indicatorVec ({0} : Finset (Fin 3))
  have hval : triangleInstance.groupMatrixObj r0 = 1 := by
    rw [triangle_groupMatrixObj_eq_sum]
    have e0 : r0 0 = 1 := by simp [r0]
    have e1 : r0 1 = 0 := by simp [r0]
    have e2 : r0 2 = 0 := by simp [r0]
    linarith
  refine ⟨?_, hval⟩
  rw [triangleInstance.isGroupFairMatrixOptimal_iff]
  refine ⟨SubmissionLimitInstance.indicatorVec_isBinaryVec _, ?_, fun r' hr' hfeas' ↦ ?_⟩
  · rw [triangleInstance.isMatrixFeasible_iff]
    intro i
    rw [triangleInstance_limit]
    norm_num
    fin_cases i
    · change (triangleInstance.authorPaperMatrix *ᵥ r0) 0 ≤ 1
      rw [triangle_mulVec_0]; simp [r0]
    · change (triangleInstance.authorPaperMatrix *ᵥ r0) 1 ≤ 1
      rw [triangle_mulVec_1]; simp [r0]
    · change (triangleInstance.authorPaperMatrix *ᵥ r0) 2 ≤ 1
      rw [triangle_mulVec_2]; simp [r0]
  · rw [hval]
    exact triangle_ip_obj_le_one hr' hfeas'

/-- Every matrix-feasible vector on `triangleInstance` achieves objective at most `3 / 2`. -/
theorem triangle_lp_obj_le_three_halves {r : Fin 3 → ℝ}
    (hfeas : triangleInstance.IsMatrixFeasible r) :
    triangleInstance.groupMatrixObj r ≤ 3 / 2 := by
  obtain ⟨h0, h1, h2⟩ := triangle_isMatrixFeasible_coords hfeas
  rw [triangle_groupMatrixObj_eq_sum]
  linarith

/-- On `triangleInstance`, the unique optimal solution of the relaxed LP
(Definition 5.15, `def:group_fair_min_mat_relax_new`) is the strictly fractional vector
`r* = (1/2, 1/2, 1/2)`, achieving objective value `3 / 2`. -/
theorem triangle_lp_unique_optimal (r : Fin 3 → ℝ) :
    triangleInstance.IsGroupFairRelaxedOptimal r ↔ r = fun _ ↦ (1 / 2 : ℝ) := by
  have hhalf_opt : triangleInstance.IsGroupFairRelaxedOptimal (fun _ ↦ (1 / 2 : ℝ)) := by
    rw [triangleInstance.isGroupFairRelaxedOptimal_iff]
    refine ⟨?_, ?_, fun r' _ hfeas' ↦ ?_⟩
    · rw [SubmissionLimitInstance.isUnitBoxVec_iff]
      intro j; norm_num
    · rw [triangleInstance.isMatrixFeasible_iff]
      intro i
      rw [triangleInstance_limit]
      norm_num
      fin_cases i
      · change (triangleInstance.authorPaperMatrix *ᵥ fun _ ↦ (1 / 2 : ℝ)) 0 ≤ 1
        rw [triangle_mulVec_0]; norm_num
      · change (triangleInstance.authorPaperMatrix *ᵥ fun _ ↦ (1 / 2 : ℝ)) 1 ≤ 1
        rw [triangle_mulVec_1]; norm_num
      · change (triangleInstance.authorPaperMatrix *ᵥ fun _ ↦ (1 / 2 : ℝ)) 2 ≤ 1
        rw [triangle_mulVec_2]; norm_num
    · have hle := triangle_lp_obj_le_three_halves hfeas'
      have hval : triangleInstance.groupMatrixObj (fun _ ↦ (1 / 2 : ℝ)) = 3 / 2 := by
        rw [triangle_groupMatrixObj_eq_sum]
        norm_num
      linarith
  constructor
  · intro hopt
    rw [triangleInstance.isGroupFairRelaxedOptimal_iff] at hopt hhalf_opt
    have hge : triangleInstance.groupMatrixObj (fun _ ↦ (1 / 2 : ℝ)) ≤
        triangleInstance.groupMatrixObj r :=
      hopt.2.2 _ hhalf_opt.1 hhalf_opt.2.1
    rw [triangle_groupMatrixObj_eq_sum, triangle_groupMatrixObj_eq_sum] at hge
    obtain ⟨h0, h1, h2⟩ := triangle_isMatrixFeasible_coords hopt.2.1
    funext j
    fin_cases j
    · change r 0 = 1 / 2; linarith
    · change r 1 = 1 / 2; linarith
    · change r 2 = 1 / 2; linarith
  · rintro rfl
    exact hhalf_opt

/-- **Refutation of Theorem 5.16 / Theorem B.9 (`thm:lp_equiv` / `thm:lp_equiv_append`,
`main.tex:599-601`, `1164-1173`), value-gap form**: under all standing and local hypotheses, the
relaxed LP optimal value (`3/2`) strictly exceeds the integer-program optimal value (`1`). -/
theorem refute_thm_lp_equiv_value_gap :
    ∃ (n m : ℕ) (inst : SubmissionLimitInstance n m) (r_lp : Fin m → ℝ),
      0 < n ∧
      (∀ i : Fin n, (inst.papers i).Nonempty) ∧
      (∀ j : Fin m, (inst.paperAuthors j).Nonempty) ∧
      inst.IsGroupFairRelaxedOptimal r_lp ∧
      ∀ r_ip : Fin m → ℝ, SubmissionLimitInstance.IsBinaryVec r_ip → inst.IsMatrixFeasible r_ip →
        inst.groupMatrixObj r_ip < inst.groupMatrixObj r_lp := by
  refine ⟨3, 3, triangleInstance, fun _ ↦ (1 / 2 : ℝ), by omega, triangleInstance_papers_nonempty,
    triangleInstance_paperAuthors_nonempty, (triangle_lp_unique_optimal _).2 rfl, ?_⟩
  intro r_ip hr_ip hfeas_ip
  have hle := triangle_ip_obj_le_one hr_ip hfeas_ip
  have hval : triangleInstance.groupMatrixObj (fun _ ↦ (1 / 2 : ℝ)) = 3 / 2 := by
    rw [triangle_groupMatrixObj_eq_sum]
    norm_num
  linarith

/-- **Refutation of Theorem 5.16 / Theorem B.9 (`thm:lp_equiv` / `thm:lp_equiv_append`,
`main.tex:599-601`, `1164-1173`), optimal-solution form**: on `triangleInstance`, no optimal
solution of the relaxed LP is binary (`r ∈ {0, 1}^m`), and no optimal solution of the integer
program is optimal for the relaxed LP. -/
theorem refute_thm_lp_equiv_no_integral_lp_opt :
    (¬∃ r : Fin 3 → ℝ,
        triangleInstance.IsGroupFairRelaxedOptimal r ∧ SubmissionLimitInstance.IsBinaryVec r) ∧
    (¬∃ r : Fin 3 → ℝ,
        triangleInstance.IsGroupFairMatrixOptimal r ∧
        triangleInstance.IsGroupFairRelaxedOptimal r) := by
  constructor
  · rintro ⟨r, hopt, hbin⟩
    have hr := (triangle_lp_unique_optimal r).1 hopt
    have h0 := (SubmissionLimitInstance.isBinaryVec_iff r).1 hbin 0
    rw [hr] at h0
    norm_num at h0
  · rintro ⟨r, hip, hlp⟩
    have hbin : SubmissionLimitInstance.IsBinaryVec r :=
      ((triangleInstance.isGroupFairMatrixOptimal_iff r).1 hip).1
    have hr := (triangle_lp_unique_optimal r).1 hlp
    have h0 := (SubmissionLimitInstance.isBinaryVec_iff r).1 hbin 0
    rw [hr] at h0
    norm_num at h0

/-- Algorithmic consequence on `triangleInstance`: thresholding the unique LP optimum
`r* = (1/2, 1/2, 1/2)` at `r_j = 1` (Algorithm 1, `alg:fair_desk_reject_algo`, `main.tex:628-632`)
produces the empty set `∅` with `ζ_group(∅) = 1`, strictly worse than the integer optimum
`{p_0}` with `ζ_group({p_0}) = 2/3`. -/
theorem triangle_alg1_threshold_suboptimal :
    SubmissionLimitInstance.supportOfVec (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) = ∅ ∧
      triangleInstance.groupFairness ({0} : Finset (Fin 3)) <
        triangleInstance.groupFairness ∅ := by
  constructor
  · ext j
    rw [SubmissionLimitInstance.mem_supportOfVec_iff]
    norm_num
  · have hopt_val : triangleInstance.groupFairness ({0} : Finset (Fin 3)) = 2 / 3 := by
      have hgm := groupMatrixObj_indicatorVec (by omega) triangleInstance
        triangleInstance_papers_nonempty ({0} : Finset (Fin 3))
      have h1 := triangle_ip_optimal_unit.2
      norm_num at hgm
      linarith
    have hempty_val : triangleInstance.groupFairness ∅ = 1 := by
      have hgm := groupMatrixObj_indicatorVec (by omega) triangleInstance
        triangleInstance_papers_nonempty ∅
      have h0 : triangleInstance.groupMatrixObj (SubmissionLimitInstance.indicatorVec ∅) = 0 := by
        rw [triangle_groupMatrixObj_eq_sum]
        simp
      norm_num at hgm
      linarith
    linarith

/-- Generalized refutation of Theorem 5.16 / B.9 for every `n ≥ 3`: on
`completeMinusOneInstance n hn` (`m = n`, `x = n - 2`, all `|P_i| = n - 1 > 0`), every binary
feasible vector has `groupMatrixObj r ≤ n - 2`, whereas the constant fractional vector
`r*_j = (n - 2) / (n - 1)` is feasible for the relaxed LP and achieves strictly larger objective
`n * (n - 2) / (n - 1) > n - 2` (and is non-integral). -/
theorem refute_thm_lp_equiv_family {n : ℕ} (hn : 3 ≤ n) :
    let inst := completeMinusOneInstance n hn
    let rStar : Fin n → ℝ := fun _ ↦ ((n - 2 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)
    inst.IsGroupFairRelaxedOptimal rStar ∧
      ¬SubmissionLimitInstance.IsBinaryVec rStar ∧
      (∀ r_ip : Fin n → ℝ, SubmissionLimitInstance.IsBinaryVec r_ip → inst.IsMatrixFeasible r_ip →
        inst.groupMatrixObj r_ip ≤ ((n - 2 : ℕ) : ℝ)) ∧
      ((n - 2 : ℕ) : ℝ) < inst.groupMatrixObj rStar := by
  set inst := completeMinusOneInstance n hn
  set rStar : Fin n → ℝ := fun _ ↦ ((n - 2 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hn2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    have : (n - 1 : ℕ) + 1 = n := by omega
    have h' : (((n - 1 : ℕ) + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast this
    push_cast at h'
    linarith
  have hmulVec : ∀ (r : Fin n → ℝ) (i : Fin n),
      (inst.authorPaperMatrix *ᵥ r) i = (∑ j : Fin n, r j) - r i := by
    intro r i
    rw [Matrix.mulVec, dotProduct]
    have hterm : ∀ j : Fin n,
        inst.authorPaperMatrix i j * r j = if j ∈ (Finset.univ.erase i) then r j else 0 := by
      intro j
      rw [inst.authorPaperMatrix_apply, completeMinusOneInstance_papers hn i]
      split_ifs <;> simp
    simp_rw [hterm]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  have hobj_eq : ∀ r : Fin n → ℝ, inst.groupMatrixObj r = ∑ j : Fin n, r j := by
    intro r
    rw [inst.groupMatrixObj_eq_sum]
    have hsum :
        ∑ i : Fin n, (inst.authorPaperMatrix *ᵥ r) i / ((inst.papers i).card : ℝ) =
          (∑ i : Fin n, ((∑ j : Fin n, r j) - r i)) / ((n - 1 : ℕ) : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hmulVec r i, completeMinusOneInstance_card_papers hn i]
    rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hnum : (n : ℝ) * (∑ j : Fin n, r j) - ∑ i : Fin n, r i =
        ((n - 1 : ℕ) : ℝ) * ∑ j : Fin n, r j := by
      rw [hcast]
      ring
    rw [hnum, mul_div_cancel_left₀ _ hn1_pos.ne']
  have hstar_val : inst.groupMatrixObj rStar =
      (n : ℝ) * ((n - 2 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) := by
    rw [hobj_eq rStar]
    simp [rStar, mul_div_assoc]
  have hlp_bound : ∀ r : Fin n → ℝ, inst.IsMatrixFeasible r →
      inst.groupMatrixObj r ≤ (n : ℝ) * ((n - 2 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) := by
    intro r hfeas
    rw [inst.isMatrixFeasible_iff] at hfeas
    have hsum_le : ∑ i : Fin n, (inst.authorPaperMatrix *ᵥ r) i ≤
        ∑ _i : Fin n, ((n - 2 : ℕ) : ℝ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simpa [inst, completeMinusOneInstance_limit hn] using hfeas i
    have hsum_lhs : ∑ i : Fin n, (inst.authorPaperMatrix *ᵥ r) i =
        ((n - 1 : ℕ) : ℝ) * ∑ j : Fin n, r j := by
      simp_rw [hmulVec r]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hcast]
      ring
    rw [hsum_lhs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
    rw [hobj_eq r, le_div_iff₀ hn1_pos]
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [inst.isGroupFairRelaxedOptimal_iff]
    refine ⟨?_, ?_, fun r' _ hfeas' ↦ ?_⟩
    · rw [SubmissionLimitInstance.isUnitBoxVec_iff]
      intro j
      refine ⟨div_nonneg hn2_pos.le hn1_pos.le, ?_⟩
      rw [div_le_one hn1_pos]
      exact Nat.cast_le.2 (by omega)
    · rw [inst.isMatrixFeasible_iff]
      intro i
      rw [hmulVec rStar i, completeMinusOneInstance_limit hn]
      simp only [rStar, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have heq : (n : ℝ) * (((n - 2 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) -
          ((n - 2 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) = ((n - 2 : ℕ) : ℝ) := by
        have hne := hn1_pos.ne'
        field_simp [hne]
        rw [hcast]
      rw [heq]
    · rw [hstar_val]
      exact hlp_bound r' hfeas'
  · rw [SubmissionLimitInstance.isBinaryVec_iff]
    intro hbin
    have h0 := hbin ⟨0, by omega⟩
    dsimp [rStar] at h0
    rcases h0 with hzero | hone
    · have hlt : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) := div_pos hn2_pos hn1_pos
      linarith
    · rw [div_eq_one_iff_eq hn1_pos.ne'] at hone
      have hnat : n - 2 = n - 1 := Nat.cast_injective hone
      omega
  · intro r_ip hr_ip hfeas_ip
    set S := SubmissionLimitInstance.supportOfVec r_ip
    have hr_eq : SubmissionLimitInstance.indicatorVec S = r_ip :=
      SubmissionLimitInstance.indicatorVec_supportOfVec hr_ip
    have hobjS : inst.groupMatrixObj r_ip = (S.card : ℝ) := by
      rw [hobj_eq r_ip, ← hr_eq]
      simp [SubmissionLimitInstance.indicatorVec_apply]
    rw [hobjS]
    have hcard_le : S.card ≤ n - 2 := by
      by_contra hgt
      push Not at hgt
      have hS_ge : n - 1 ≤ S.card := by omega
      have hfeasS : inst.IsFeasible S :=
        (isFeasible_iff_isMatrixFeasible inst S).2 (by rwa [hr_eq])
      rw [inst.isFeasible_iff] at hfeasS
      have hle_sum : ∑ i : Fin n, (inst.remainingPapers S i).card ≤ n * (n - 2) := by
        calc
          ∑ i : Fin n, (inst.remainingPapers S i).card
              ≤ ∑ _i : Fin n, (n - 2) := Finset.sum_le_sum fun i _ ↦ by
                simpa [inst, completeMinusOneInstance_limit hn] using hfeasS i
          _ = n * (n - 2) := by simp
      have hsum_eq : ∑ i : Fin n, (inst.remainingPapers S i).card = (n - 1) * S.card := by
        rw [inst.sum_card_remainingPapers]
        calc
          ∑ j ∈ S, (inst.paperAuthors j).card
              = ∑ _j ∈ S, (n - 1) :=
                Finset.sum_congr rfl fun j _ ↦ completeMinusOneInstance_card_paperAuthors hn j
          _ = (n - 1) * S.card := by simp [mul_comm]
      have h1 : (n - 1) * (n - 1) ≤ (n - 1) * S.card := Nat.mul_le_mul_left (n - 1) hS_ge
      have h2 : n * (n - 2) < (n - 1) * (n - 1) := by
        set k := n - 2
        have hnk : n = k + 2 := by omega
        have hn1k : n - 1 = k + 1 := by omega
        rw [hn1k, hnk]
        nlinarith
      omega
    exact Nat.cast_le.2 hcard_le
  · rw [hstar_val, lt_div_iff₀ hn1_pos]
    have hlt_n : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.2 (by omega)
    nlinarith

end Papers.arxiv_2502_00690

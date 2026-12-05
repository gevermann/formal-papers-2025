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
public import Papers.arxiv_2502_00690.FairnessMetrics
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Case Studies and Examples (Example 5.3, Section 6, and Appendix C)

This module formalizes all four concrete examples from `arXiv:2502.00690`, together with the
behavior of the conventional desk-rejection algorithm (Algorithm 2,
`alg:conventional_desk_reject_algo`, `main.tex:648-679`), the roulette baseline, and the
alignment/divergence between individual and group fairness.

## Main definitions

- `example52Instance`: Example 5.3 (`main.tex:477-479`, `n = 2, m = 11, x = 10`).
- `example61Instance`: Example 6.1 (`main.tex:688-698`, `n = 2, m = 26, x = 25`).
- `exampleC1Instance`: Example C.1 (`main.tex:1179-1183`, `n = 3, m = 6, x = 2`).
- `exampleC2Instance`: Example C.2 (`main.tex:1187-1195`, `n = 5, m = 4, x = 2`).

## Main results

- `example52_comparison`: exact author costs and simultaneous optimality on Example 5.3.
- `example61_conventional`, `example61_ideal_and_lp_optimal`, `example61_roulette_expectations`:
  exact evaluation of Algorithm 2, the ideal/LP-optimal solution, and the roulette baseline on
  Example 6.1.
- `exampleC1_alignment`: simultaneous ideal, individual-fairness, and group-fairness optimality
  on Example C.1.
- `exampleC2_no_ideal`, `exampleC2_divergence`: impossibility of ideal desk-rejection and strict
  divergence between group-optimal (`ζ_group = 3/10`, `ζ_ind = 1`) and individual-optimal
  (`ζ_ind = 1/2`, `ζ_group = 1/2`) solutions on Example C.2.
-/

public section

namespace Papers.arxiv_2502_00690

open scoped Matrix

/-! ### Helper for two-author single-shared-paper instances (Examples 5.2 and 6.1) -/

/-- A two-author instance with `m = x + 1` papers, submission limit `x`, where author `0` submits
all `x + 1` papers and author `1` submits only the last paper `x`. -/
def juniorSeniorInstance (x : ℕ) (hx : 0 < x) : SubmissionLimitInstance 2 (x + 1) where
  papers i :=
    match i with
    | ⟨0, _⟩ => Finset.univ
    | ⟨1, _⟩ => {⟨x, Nat.lt_succ_self x⟩}
  limit := x
  limit_pos := hx

private theorem juniorSenior_papers_0 {x : ℕ} (hx : 0 < x) :
    (juniorSeniorInstance x hx).papers 0 = Finset.univ := by rfl

private theorem juniorSenior_papers_1 {x : ℕ} (hx : 0 < x) :
    (juniorSeniorInstance x hx).papers 1 = {⟨x, Nat.lt_succ_self x⟩} := by rfl

private theorem juniorSenior_limit {x : ℕ} (hx : 0 < x) :
    (juniorSeniorInstance x hx).limit = x := by rfl

private theorem juniorSenior_papers_nonempty {x : ℕ} (hx : 0 < x) (i : Fin 2) :
    ((juniorSeniorInstance x hx).papers i).Nonempty := by
  fin_cases i
  · change ((juniorSeniorInstance x hx).papers 0).Nonempty
    rw [juniorSenior_papers_0]
    exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  · change ((juniorSeniorInstance x hx).papers 1).Nonempty
    rw [juniorSenior_papers_1]
    exact Finset.singleton_nonempty _

private theorem juniorSenior_cost_0_erase {x : ℕ} (hx : 0 < x) (j : Fin (x + 1)) :
    (juniorSeniorInstance x hx).authorCost 0 (Finset.univ.erase j) = 1 / ((x + 1 : ℕ) : ℝ) := by
  rw [(juniorSeniorInstance x hx).authorCost_eq,
    SubmissionLimitInstance.remainingPapers_eq_inter, juniorSenior_papers_0, Finset.inter_univ]
  have hcard1 : (Finset.univ : Finset (Fin (x + 1))).card = x + 1 := by simp
  have hcard2 : (Finset.univ.erase j : Finset (Fin (x + 1))).card = x := by simp
  rw [hcard1, hcard2]
  push_cast
  ring

private theorem juniorSenior_cost_1_erase_last {x : ℕ} (hx : 0 < x) :
    (juniorSeniorInstance x hx).authorCost 1 (Finset.univ.erase ⟨x, Nat.lt_succ_self x⟩) = 1 := by
  rw [(juniorSeniorInstance x hx).authorCost_eq,
    SubmissionLimitInstance.remainingPapers_eq_inter, juniorSenior_papers_1]
  have hinter :
      Finset.univ.erase (⟨x, Nat.lt_succ_self x⟩ : Fin (x + 1)) ∩ {⟨x, Nat.lt_succ_self x⟩} = ∅ :=
    by
    ext k
    simp
  rw [hinter, Finset.card_empty, Finset.card_singleton]
  norm_num

private theorem juniorSenior_cost_1_erase_ne {x : ℕ} (hx : 0 < x) {j : Fin (x + 1)}
    (hj : j ≠ ⟨x, Nat.lt_succ_self x⟩) :
    (juniorSeniorInstance x hx).authorCost 1 (Finset.univ.erase j) = 0 := by
  rw [(juniorSeniorInstance x hx).authorCost_eq,
    SubmissionLimitInstance.remainingPapers_eq_inter, juniorSenior_papers_1]
  have hinter :
      Finset.univ.erase j ∩ {⟨x, Nat.lt_succ_self x⟩} = {⟨x, Nat.lt_succ_self x⟩} := by
    ext k
    simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
    constructor
    · exact fun h ↦ h.2
    · rintro rfl; exact ⟨hj.symm, rfl⟩
  rw [hinter, Finset.card_singleton]
  norm_num

private theorem juniorSenior_cost_0_ge_of_feasible {x : ℕ} (hx : 0 < x) {S : Finset (Fin (x + 1))}
    (hS : (juniorSeniorInstance x hx).IsFeasible S) :
    1 / ((x + 1 : ℕ) : ℝ) ≤ (juniorSeniorInstance x hx).authorCost 0 S := by
  have hf := ((juniorSeniorInstance x hx).isFeasible_iff S).1 hS 0
  rw [juniorSenior_limit] at hf
  rw [(juniorSeniorInstance x hx).authorCost_eq, juniorSenior_papers_0]
  have hcard1 : (Finset.univ : Finset (Fin (x + 1))).card = x + 1 := by simp
  rw [hcard1]
  have hpos : (0 : ℝ) < ((x + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  rw [div_le_div_iff_of_pos_right hpos]
  have hf_real : (((juniorSeniorInstance x hx).remainingPapers S 0).card : ℝ) ≤ (x : ℝ) :=
    Nat.cast_le.2 hf
  push_cast
  linarith

private theorem juniorSenior_erase_zero_ideal {x : ℕ} (hx : 0 < x) :
    (juniorSeniorInstance x hx).IsIdealDeskRejection (Finset.univ.erase ⟨0, by omega⟩) := by
  rw [(juniorSeniorInstance x hx).isIdealDeskRejection_iff]
  intro i
  fin_cases i
  · change ((juniorSeniorInstance x hx).remainingPapers (Finset.univ.erase ⟨0, by omega⟩) 0).card =
      min (juniorSeniorInstance x hx).limit ((juniorSeniorInstance x hx).papers 0).card
    rw [SubmissionLimitInstance.remainingPapers_eq_inter, juniorSenior_papers_0,
      juniorSenior_limit, Finset.inter_univ]
    simp
  · change ((juniorSeniorInstance x hx).remainingPapers (Finset.univ.erase ⟨0, by omega⟩) 1).card =
      min (juniorSeniorInstance x hx).limit ((juniorSeniorInstance x hx).papers 1).card
    rw [SubmissionLimitInstance.remainingPapers_eq_inter, juniorSenior_papers_1,
      juniorSenior_limit]
    have hne : (⟨0, by omega⟩ : Fin (x + 1)) ≠ ⟨x, Nat.lt_succ_self x⟩ := by
      intro h
      have := congrArg Fin.val h
      dsimp at this
      omega
    have hinter :
        Finset.univ.erase (⟨0, by omega⟩ : Fin (x + 1)) ∩ {⟨x, Nat.lt_succ_self x⟩} =
          {⟨x, Nat.lt_succ_self x⟩} := by
      ext k
      simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun hk ↦ ⟨hk ▸ hne.symm, hk⟩⟩
    rw [hinter, Finset.card_singleton]
    omega

private theorem juniorSenior_erase_zero_optimal {x : ℕ} (hx : 0 < x) :
    let inst := juniorSeniorInstance x hx
    let S := Finset.univ.erase (⟨0, by omega⟩ : Fin (x + 1))
    inst.IsIndFairOptimal S ∧ inst.IsGroupFairOptimal S ∧
      inst.individualFairness S = 1 / ((x + 1 : ℕ) : ℝ) ∧
      inst.groupFairness S = 1 / (2 * ((x + 1 : ℕ) : ℝ)) := by
  set inst := juniorSeniorInstance x hx
  set S := Finset.univ.erase (⟨0, by omega⟩ : Fin (x + 1))
  have hne : (⟨0, by omega⟩ : Fin (x + 1)) ≠ ⟨x, Nat.lt_succ_self x⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hc0 : inst.authorCost 0 S = 1 / ((x + 1 : ℕ) : ℝ) := juniorSenior_cost_0_erase hx _
  have hc1 : inst.authorCost 1 S = 0 := juniorSenior_cost_1_erase_ne hx hne
  have hind : inst.individualFairness S = 1 / ((x + 1 : ℕ) : ℝ) := by
    apply le_antisymm
    · rw [inst.individualFairness_le_iff S (by omega)]
      intro i
      fin_cases i
      · change inst.authorCost 0 S ≤ _; rw [hc0]
      · change inst.authorCost 1 S ≤ _; rw [hc1]; positivity
    · rw [← hc0]
      exact inst.authorCost_le_individualFairness S 0
  have hgrp : inst.groupFairness S = 1 / (2 * ((x + 1 : ℕ) : ℝ)) := by
    rw [inst.groupFairness_eq, Fin.sum_univ_two, hc0, hc1]
    ring
  have hfeas : inst.IsFeasible S := (juniorSenior_erase_zero_ideal hx).isFeasible
  refine ⟨?_, ?_, hind, hgrp⟩
  · rw [inst.isIndFairOptimal_iff]
    refine ⟨hfeas, fun T hT ↦ ?_⟩
    rw [hind]
    exact (juniorSenior_cost_0_ge_of_feasible hx hT).trans
      (inst.authorCost_le_individualFairness T 0)
  · rw [inst.isGroupFairOptimal_iff]
    refine ⟨hfeas, fun T hT ↦ ?_⟩
    rw [hgrp, inst.groupFairness_eq, Fin.sum_univ_two]
    have h0 : 1 / ((x + 1 : ℕ) : ℝ) ≤ inst.authorCost 0 T :=
      juniorSenior_cost_0_ge_of_feasible hx hT
    have h1 := inst.authorCost_nonneg 1 T
    have hdiv : 1 / (2 * ((x + 1 : ℕ) : ℝ)) = (1 / ((x + 1 : ℕ) : ℝ)) / 2 := by ring
    have htwo : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [hdiv, htwo]
    linarith

/-! ### Example 5.3 (`main.tex:477-479`) -/

/-- Example 5.3 (`main.tex:477-479`): `n = 2`, `m = 11`, `x = 10`, where `a_0` submits all 11
papers and `a_1` submits only `p_{10}`. -/
def example52Instance : SubmissionLimitInstance 2 11 :=
  juniorSeniorInstance 10 (by omega)

/-- Exact verification of Example 5.3 (`main.tex:477-479`): rejecting `p_{10}` yields costs
`(1/11, 1)`, whereas rejecting `p_0` yields costs `(1/11, 0)` and simultaneously minimizes both
individual fairness (`1/11`) and group fairness (`1/22`). -/
theorem example52_comparison :
    let Sbad := Finset.univ.erase (⟨10, by omega⟩ : Fin 11)
    let Sgood := Finset.univ.erase (⟨0, by omega⟩ : Fin 11)
    example52Instance.authorCost 0 Sbad = 1 / 11 ∧
      example52Instance.authorCost 1 Sbad = 1 ∧
      example52Instance.authorCost 0 Sgood = 1 / 11 ∧
      example52Instance.authorCost 1 Sgood = 0 ∧
      example52Instance.IsIndFairOptimal Sgood ∧
      example52Instance.IsGroupFairOptimal Sgood := by
  have hne : (⟨0, by omega⟩ : Fin 11) ≠ ⟨10, by omega⟩ := by decide
  have hc0_bad := juniorSenior_cost_0_erase (x := 10) (by omega) ⟨10, by omega⟩
  have hc1_bad := juniorSenior_cost_1_erase_last (x := 10) (by omega)
  have hc0_good := juniorSenior_cost_0_erase (x := 10) (by omega) ⟨0, by omega⟩
  have hc1_good := juniorSenior_cost_1_erase_ne (x := 10) (by omega) hne
  have hopt := juniorSenior_erase_zero_optimal (x := 10) (by omega)
  norm_num at hc0_bad hc0_good
  exact ⟨hc0_bad, hc1_bad, hc0_good, hc1_good, hopt.1, hopt.2.1⟩

/-! ### Example 6.1 (`main.tex:688-698`) and Algorithm 2 -/

/-- Example 6.1 (`main.tex:688-698`): `n = 2`, `m = 26`, `x = 25`, modeling the CVPR 2025
submission limit where senior author `a_0` submits `p_0, ..., p_{25}` and junior author `a_1`
submits only `p_{25}`. -/
def example61Instance : SubmissionLimitInstance 2 26 :=
  juniorSeniorInstance 25 (by omega)

/-- On `juniorSeniorInstance x hx`, the conventional order-based Algorithm 2
(`alg:conventional_desk_reject_algo`, `main.tex:648-679`) accepts papers `0, ..., x - 1` and
rejects the final paper `x`. -/
theorem juniorSenior_conventionalDeskReject {x : ℕ} (hx : 0 < x) :
    (juniorSeniorInstance x hx).conventionalDeskReject =
      Finset.univ.erase ⟨x, Nat.lt_succ_self x⟩ := by
  set inst := juniorSeniorInstance x hx
  have hprefix : ∀ (k : ℕ) (hk : k ≤ x),
      ((List.finRange (x + 1)).take k).foldl inst.conventionalStep ∅ =
        Finset.univ.filter fun j : Fin (x + 1) ↦ j.1 < k := by
    intro k
    induction k with
    | zero =>
      intro _
      ext j
      simp
    | succ k ih =>
      intro hk
      have hlen : k < (List.finRange (x + 1)).length := by simp; omega
      rw [List.take_succ_eq_append_getElem hlen, List.foldl_append, ih (by omega)]
      simp only [List.foldl_cons, List.foldl_nil, List.getElem_finRange]
      set S := Finset.univ.filter fun j : Fin (x + 1) ↦ j.1 < k
      set j0 : Fin (x + 1) := ⟨k, by omega⟩
      have hcond : ∀ i ∈ inst.paperAuthors j0, (inst.remainingPapers S i).card < inst.limit := by
        intro i hi
        fin_cases i
        · change (inst.remainingPapers S 0).card < inst.limit
          rw [SubmissionLimitInstance.remainingPapers_eq_inter, juniorSenior_papers_0,
            Finset.inter_univ, juniorSenior_limit]
          have hcardS : S.card = k := by
            have heq : S = (Finset.range k).attach.image
                fun t ↦ (⟨t.1, by have := Finset.mem_range.1 t.2; omega⟩ : Fin (x + 1)) := by
              ext a
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, Subtype.exists, Finset.mem_range]
              exact ⟨fun ha ↦ ⟨a.1, ha, Fin.ext rfl⟩, by rintro ⟨t, ht, rfl⟩; exact ht⟩
            rw [heq, Finset.card_image_of_injective]
            · simp
            · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
          omega
        · exfalso
          change (1 : Fin 2) ∈ inst.paperAuthors j0 at hi
          rw [inst.mem_paperAuthors_iff, juniorSenior_papers_1, Finset.mem_singleton] at hi
          have hval := congrArg Fin.val hi
          dsimp [j0] at hval
          omega
      have hcast_eq : Fin.cast (List.length_finRange (n := x + 1)) ⟨k, hlen⟩ = j0 := by
        ext; rfl
      rw [hcast_eq, inst.conventionalStep_eq]
      split_ifs
      ext a
      simp only [S, j0, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.ext_iff]
      omega
  rw [inst.conventionalDeskReject_eq]
  have hsplit : List.finRange (x + 1) =
      (List.finRange (x + 1)).take x ++ [⟨x, Nat.lt_succ_self x⟩] := by
    have h1 := List.take_succ_eq_append_getElem (l := List.finRange (x + 1)) (i := x) (by simp)
    rw [List.take_of_length_le (by simp)] at h1
    simpa [List.getElem_finRange] using h1
  rw [hsplit, List.foldl_append, hprefix x le_rfl]
  simp only [List.foldl_cons, List.foldl_nil]
  set Sx := Finset.univ.filter fun j : Fin (x + 1) ↦ j.1 < x
  have hSx_eq : Sx = Finset.univ.erase ⟨x, Nat.lt_succ_self x⟩ := by
    ext a
    have ha : a.1 < x + 1 := a.isLt
    simp only [Sx, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true, ne_eq,
      Fin.ext_iff]
    omega
  have hnot : ¬∀ i ∈ inst.paperAuthors ⟨x, Nat.lt_succ_self x⟩,
      (inst.remainingPapers Sx i).card < inst.limit := by
    intro hall
    have h0mem : (0 : Fin 2) ∈ inst.paperAuthors ⟨x, Nat.lt_succ_self x⟩ := by
      rw [inst.mem_paperAuthors_iff, juniorSenior_papers_0]
      exact Finset.mem_univ _
    have h0 := hall 0 h0mem
    rw [SubmissionLimitInstance.remainingPapers_eq_inter, juniorSenior_papers_0,
      Finset.inter_univ, hSx_eq, juniorSenior_limit] at h0
    simp at h0
  rw [inst.conventionalStep_eq]
  split_ifs
  exact hSx_eq

/-- Example 6.1 (`main.tex:694-695`): Algorithm 2 (`alg:conventional_desk_reject_algo`) rejects
paper `p_{25}`, yielding `ζ_ind = 1` and `ζ_group = 27 / 52`. -/
theorem example61_conventional :
    example61Instance.conventionalDeskReject = Finset.univ.erase ⟨25, by omega⟩ ∧
      example61Instance.individualFairness example61Instance.conventionalDeskReject = 1 ∧
      example61Instance.groupFairness example61Instance.conventionalDeskReject = 27 / 52 := by
  have hconv := juniorSenior_conventionalDeskReject (x := 25) (by omega)
  change example61Instance.conventionalDeskReject = Finset.univ.erase ⟨25, by omega⟩ at hconv
  refine ⟨hconv, ?_, ?_⟩
  · rw [hconv]
    have hc1 := juniorSenior_cost_1_erase_last (x := 25) (by omega)
    apply le_antisymm (example61Instance.individualFairness_le_one _)
    rw [← hc1]
    exact example61Instance.authorCost_le_individualFairness _ 1
  · rw [hconv, example61Instance.groupFairness_eq, Fin.sum_univ_two]
    have hc0 := juniorSenior_cost_0_erase (x := 25) (by omega) ⟨25, by omega⟩
    have hc1 := juniorSenior_cost_1_erase_last (x := 25) (by omega)
    change example61Instance.authorCost 0 (Finset.univ.erase ⟨25, by omega⟩) = _ at hc0
    change example61Instance.authorCost 1 (Finset.univ.erase ⟨25, by omega⟩) = _ at hc1
    rw [hc0, hc1]
    norm_num

/-- Example 6.1 (`main.tex:692,695`): retaining `Finset.univ.erase 0` is ideal, attains
`ζ_ind = 1 / 26` and `ζ_group = 1 / 52`, and is optimal for individual fairness, group fairness,
and the relaxed LP (Definition 5.15). -/
theorem example61_ideal_and_lp_optimal :
    let Sideal := Finset.univ.erase (⟨0, by omega⟩ : Fin 26)
    example61Instance.IsIdealDeskRejection Sideal ∧
      example61Instance.individualFairness Sideal = 1 / 26 ∧
      example61Instance.groupFairness Sideal = 1 / 52 ∧
      example61Instance.IsIndFairOptimal Sideal ∧
      example61Instance.IsGroupFairOptimal Sideal ∧
      example61Instance.IsGroupFairRelaxedOptimal
        (SubmissionLimitInstance.indicatorVec Sideal) := by
  set Sideal := Finset.univ.erase (⟨0, by omega⟩ : Fin 26)
  have hideal := juniorSenior_erase_zero_ideal (x := 25) (by omega)
  have hopt := juniorSenior_erase_zero_optimal (x := 25) (by omega)
  have hind : example61Instance.individualFairness Sideal = 1 / 26 := by
    simpa [example61Instance, Sideal] using hopt.2.2.1
  have hgrp : example61Instance.groupFairness Sideal = 1 / 52 := by
    have h := hopt.2.2.2
    norm_num at h
    simpa [example61Instance, Sideal] using h
  refine ⟨hideal, hind, hgrp, hopt.1, hopt.2.1, ?_⟩
  rw [example61Instance.isGroupFairRelaxedOptimal_iff]
  refine ⟨(SubmissionLimitInstance.indicatorVec_isBinaryVec Sideal).isUnitBoxVec,
    (isFeasible_iff_isMatrixFeasible example61Instance Sideal).1 hideal.isFeasible,
    fun r' hr' hfeas' ↦ ?_⟩
  have hobj_ideal : example61Instance.groupMatrixObj
      (SubmissionLimitInstance.indicatorVec Sideal) = 51 / 26 := by
    rw [groupMatrixObj_indicatorVec (by omega) example61Instance
      (juniorSenior_papers_nonempty (by omega)) Sideal, hgrp]
    norm_num
  rw [hobj_ideal, example61Instance.groupMatrixObj_eq_sum, Fin.sum_univ_two]
  rw [example61Instance.isMatrixFeasible_iff] at hfeas'
  have h0_le : (example61Instance.authorPaperMatrix *ᵥ r') 0 ≤ 25 := by
    simpa [example61Instance, juniorSenior_limit] using hfeas' 0
  have h1_le : (example61Instance.authorPaperMatrix *ᵥ r') 1 ≤ 1 := by
    rw [Matrix.mulVec, dotProduct]
    have hterm : ∀ j : Fin 26,
        example61Instance.authorPaperMatrix 1 j * r' j =
          if j = ⟨25, by omega⟩ then r' j else 0 := by
      intro j
      rw [example61Instance.authorPaperMatrix_apply]
      change (if j ∈ (juniorSeniorInstance 25 (by omega)).papers 1 then (1 : ℝ) else 0) * r' j = _
      simp only [juniorSenior_papers_1, Finset.mem_singleton]
      split_ifs <;> simp
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact ((SubmissionLimitInstance.isUnitBoxVec_iff r').1 hr' ⟨25, by omega⟩).2
  have hp0 : (example61Instance.papers 0).card = 26 := by
    change ((juniorSeniorInstance 25 (by omega)).papers 0).card = 26
    rw [juniorSenior_papers_0]
    simp
  have hp1 : (example61Instance.papers 1).card = 1 := by
    change ((juniorSeniorInstance 25 (by omega)).papers 1).card = 1
    rw [juniorSenior_papers_1]
    simp
  rw [hp0, hp1]
  norm_num
  linarith

/-- Example 6.1 roulette baseline (`main.tex:697`): uniformly rejecting one paper among the 26
submissions yields exact expectations `E[ζ_ind] = 51 / 676 > 1 / 26` and
`E[ζ_group] = 1 / 26 ∈ (1 / 52, 27 / 52)`. -/
theorem example61_roulette_expectations :
    (∑ j : Fin 26, example61Instance.individualFairness (Finset.univ.erase j)) / 26 = 51 / 676 ∧
      (∑ j : Fin 26, example61Instance.groupFairness (Finset.univ.erase j)) / 26 = 1 / 26 := by
  have hind_j : ∀ j : Fin 26,
      example61Instance.individualFairness (Finset.univ.erase j) =
        if j = ⟨25, by omega⟩ then (1 : ℝ) else 1 / 26 := by
    intro j
    split_ifs with hj
    · subst hj
      have hc1 := juniorSenior_cost_1_erase_last (x := 25) (by omega)
      apply le_antisymm (example61Instance.individualFairness_le_one _)
      rw [← hc1]
      exact example61Instance.authorCost_le_individualFairness _ 1
    · have hc0 : example61Instance.authorCost 0 (Finset.univ.erase j) = 1 / 26 := by
        simpa [example61Instance] using juniorSenior_cost_0_erase (x := 25) (by omega) j
      have hc1 : example61Instance.authorCost 1 (Finset.univ.erase j) = 0 :=
        juniorSenior_cost_1_erase_ne (x := 25) (by omega) hj
      apply le_antisymm
      · rw [example61Instance.individualFairness_le_iff _ (by omega)]
        intro i
        fin_cases i
        · change example61Instance.authorCost 0 _ ≤ 1 / 26; rw [hc0]
        · change example61Instance.authorCost 1 _ ≤ 1 / 26; rw [hc1]; norm_num
      · rw [← hc0]
        exact example61Instance.authorCost_le_individualFairness _ 0
  have hgrp_j : ∀ j : Fin 26,
      example61Instance.groupFairness (Finset.univ.erase j) =
        if j = ⟨25, by omega⟩ then (27 / 52 : ℝ) else 1 / 52 := by
    intro j
    rw [example61Instance.groupFairness_eq, Fin.sum_univ_two]
    have hc0 : example61Instance.authorCost 0 (Finset.univ.erase j) = 1 / 26 := by
      simpa [example61Instance] using juniorSenior_cost_0_erase (x := 25) (by omega) j
    split_ifs with hj
    · subst hj
      have hc1 : example61Instance.authorCost 1 (Finset.univ.erase ⟨25, by omega⟩) = 1 :=
        juniorSenior_cost_1_erase_last (x := 25) (by omega)
      rw [hc0, hc1]
      norm_num
    · have hc1 : example61Instance.authorCost 1 (Finset.univ.erase j) = 0 :=
        juniorSenior_cost_1_erase_ne (x := 25) (by omega) hj
      rw [hc0, hc1]
      norm_num
  constructor
  · simp_rw [hind_j]
    rw [Finset.sum_ite, Finset.filter_eq', Finset.filter_ne']
    simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_erase_of_mem, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  · simp_rw [hgrp_j]
    rw [Finset.sum_ite, Finset.filter_eq', Finset.filter_ne']
    simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_erase_of_mem, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num

/-! ### Example C.1 (`main.tex:1179-1183`) -/

/-- Example C.1 (`main.tex:1179-1183`): `x = 2`, `n = 3` authors, `m = 6` papers with
`P_0 = {p_0, p_1, p_2, p_3}`, `P_1 = {p_2, p_4}`, `P_2 = {p_3, p_5}`. -/
def exampleC1Instance : SubmissionLimitInstance 3 6 where
  papers i :=
    match i with
    | ⟨0, _⟩ => {0, 1, 2, 3}
    | ⟨1, _⟩ => {2, 4}
    | ⟨2, _⟩ => {3, 5}
  limit := 2
  limit_pos := by omega

/-- Example C.1 (`main.tex:1179-1183`): retaining `S = {p_2, p_3, p_4, p_5}` is an ideal
desk-rejection with `ζ_ind(S) = 1 / 2` and `ζ_group(S) = 1 / 6`, simultaneously minimizing both
individual fairness and group fairness. -/
theorem exampleC1_alignment :
    let S : Finset (Fin 6) := {2, 3, 4, 5}
    exampleC1Instance.IsIdealDeskRejection S ∧
      exampleC1Instance.individualFairness S = 1 / 2 ∧
      exampleC1Instance.groupFairness S = 1 / 6 ∧
      exampleC1Instance.IsIndFairOptimal S ∧
      exampleC1Instance.IsGroupFairOptimal S := by
  set S : Finset (Fin 6) := {2, 3, 4, 5}
  have hideal : exampleC1Instance.IsIdealDeskRejection S := by
    rw [exampleC1Instance.isIdealDeskRejection_iff]
    intro i
    fin_cases i
    · change (exampleC1Instance.remainingPapers S 0).card =
        min exampleC1Instance.limit (exampleC1Instance.papers 0).card
      rw [SubmissionLimitInstance.remainingPapers_eq_inter]; decide
    · change (exampleC1Instance.remainingPapers S 1).card =
        min exampleC1Instance.limit (exampleC1Instance.papers 1).card
      rw [SubmissionLimitInstance.remainingPapers_eq_inter]; decide
    · change (exampleC1Instance.remainingPapers S 2).card =
        min exampleC1Instance.limit (exampleC1Instance.papers 2).card
      rw [SubmissionLimitInstance.remainingPapers_eq_inter]; decide
  have hc0 : exampleC1Instance.authorCost 0 S = 1 / 2 := by
    rw [exampleC1Instance.authorCost_eq, SubmissionLimitInstance.remainingPapers_eq_inter]
    have hp : (exampleC1Instance.papers 0).card = 4 := by decide
    have hr : (S ∩ exampleC1Instance.papers 0).card = 2 := by decide
    rw [hp, hr]; norm_num
  have hc1 : exampleC1Instance.authorCost 1 S = 0 := by
    rw [exampleC1Instance.authorCost_eq, SubmissionLimitInstance.remainingPapers_eq_inter]
    have hp : (exampleC1Instance.papers 1).card = 2 := by decide
    have hr : (S ∩ exampleC1Instance.papers 1).card = 2 := by decide
    rw [hp, hr]; norm_num
  have hc2 : exampleC1Instance.authorCost 2 S = 0 := by
    rw [exampleC1Instance.authorCost_eq, SubmissionLimitInstance.remainingPapers_eq_inter]
    have hp : (exampleC1Instance.papers 2).card = 2 := by decide
    have hr : (S ∩ exampleC1Instance.papers 2).card = 2 := by decide
    rw [hp, hr]; norm_num
  have hind : exampleC1Instance.individualFairness S = 1 / 2 := by
    apply le_antisymm
    · rw [exampleC1Instance.individualFairness_le_iff S (by omega)]
      intro i
      fin_cases i
      · change exampleC1Instance.authorCost 0 S ≤ 1 / 2; rw [hc0]
      · change exampleC1Instance.authorCost 1 S ≤ 1 / 2; rw [hc1]; norm_num
      · change exampleC1Instance.authorCost 2 S ≤ 1 / 2; rw [hc2]; norm_num
    · rw [← hc0]; exact exampleC1Instance.authorCost_le_individualFairness S 0
  have hgrp : exampleC1Instance.groupFairness S = 1 / 6 := by
    rw [exampleC1Instance.groupFairness_eq, Fin.sum_univ_three, hc0, hc1, hc2]
    norm_num
  have hc0_lb : ∀ T : Finset (Fin 6), exampleC1Instance.IsFeasible T →
      (1 / 2 : ℝ) ≤ exampleC1Instance.authorCost 0 T := by
    intro T hT
    have hf := (exampleC1Instance.isFeasible_iff T).1 hT 0
    have hlim : exampleC1Instance.limit = 2 := by rfl
    rw [hlim] at hf
    rw [exampleC1Instance.authorCost_eq]
    have hp : (exampleC1Instance.papers 0).card = 4 := by decide
    rw [hp]
    have hf_real : ((exampleC1Instance.remainingPapers T 0).card : ℝ) ≤ 2 := Nat.cast_le.2 hf
    linarith
  refine ⟨hideal, hind, hgrp, ?_, ?_⟩
  · rw [exampleC1Instance.isIndFairOptimal_iff]
    refine ⟨hideal.isFeasible, fun T hT ↦ ?_⟩
    rw [hind]
    exact (hc0_lb T hT).trans (exampleC1Instance.authorCost_le_individualFairness T 0)
  · rw [exampleC1Instance.isGroupFairOptimal_iff]
    refine ⟨hideal.isFeasible, fun T hT ↦ ?_⟩
    rw [hgrp, exampleC1Instance.groupFairness_eq, Fin.sum_univ_three]
    have h0 := hc0_lb T hT
    have h1 := exampleC1Instance.authorCost_nonneg 1 T
    have h2 := exampleC1Instance.authorCost_nonneg 2 T
    linarith

/-! ### Example C.2 (`main.tex:1187-1195`) -/

/-- Example C.2 (`main.tex:1187-1195`): `x = 2`, `n = 5` authors, `m = 4` papers with
`P_0 = {p_0, p_1, p_2, p_3}`, `P_1 = {p_0, p_1}`, and `P_2 = P_3 = P_4 = {p_2, p_3}`. -/
def exampleC2Instance : SubmissionLimitInstance 5 4 where
  papers i :=
    match i with
    | ⟨0, _⟩ => {0, 1, 2, 3}
    | ⟨1, _⟩ => {0, 1}
    | ⟨2, _⟩ => {2, 3}
    | ⟨3, _⟩ => {2, 3}
    | ⟨4, _⟩ => {2, 3}
  limit := 2
  limit_pos := by omega

/-- Example C.2 (`main.tex:1191`): no ideal desk-rejection exists for `exampleC2Instance`. -/
theorem exampleC2_no_ideal : ¬exampleC2Instance.HasIdealDeskRejection := by
  rw [exampleC2Instance.hasIdealDeskRejection_iff]
  rintro ⟨S, hS⟩
  rw [exampleC2Instance.isIdealDeskRejection_iff] at hS
  have h0 := hS 0
  have h1 := hS 1
  have h2 := hS 2
  have hp0 : exampleC2Instance.papers 0 = Finset.univ := by decide
  have hrem0 : exampleC2Instance.remainingPapers S 0 = S := by
    rw [SubmissionLimitInstance.remainingPapers_eq_inter, hp0, Finset.inter_univ]
  have hcardS : S.card = 2 := by
    rw [hrem0] at h0
    have hm : min exampleC2Instance.limit (exampleC2Instance.papers 0).card = 2 := by decide
    omega
  have hsub1 : ({0, 1} : Finset (Fin 4)) ⊆ S := by
    have h1' : (S ∩ {0, 1}).card = 2 := by
      rw [SubmissionLimitInstance.remainingPapers_eq_inter] at h1
      have hm : min exampleC2Instance.limit (exampleC2Instance.papers 1).card = 2 := by decide
      have hp1 : exampleC2Instance.papers 1 = {0, 1} := by decide
      rw [hm, hp1] at h1
      exact h1
    have heq : S ∩ ({0, 1} : Finset (Fin 4)) = {0, 1} :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [h1']; decide)
    rw [← heq]
    exact Finset.inter_subset_left
  have hsub2 : ({2, 3} : Finset (Fin 4)) ⊆ S := by
    have h2' : (S ∩ {2, 3}).card = 2 := by
      rw [SubmissionLimitInstance.remainingPapers_eq_inter] at h2
      have hm : min exampleC2Instance.limit (exampleC2Instance.papers 2).card = 2 := by decide
      have hp2 : exampleC2Instance.papers 2 = {2, 3} := by decide
      rw [hm, hp2] at h2
      exact h2
    have heq : S ∩ ({2, 3} : Finset (Fin 4)) = {2, 3} :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [h2']; decide)
    rw [← heq]
    exact Finset.inter_subset_left
  have hunion : ({0, 1} : Finset (Fin 4)) ∪ {2, 3} ⊆ S := Finset.union_subset hsub1 hsub2
  have hge4 : 4 ≤ S.card := by
    calc
      4 = (({0, 1} : Finset (Fin 4)) ∪ {2, 3}).card := by decide
      _ ≤ S.card := Finset.card_le_card hunion
  omega

/-- Example C.2 (`main.tex:1187-1195`): strict divergence between group-fairness optimization and
individual-fairness optimization. Retaining `S_group = {p_2, p_3}` minimizes group fairness
(`ζ_group = 3 / 10`, `ζ_ind = 1`), whereas retaining `S_ind = {p_0, p_2}` minimizes individual
fairness (`ζ_ind = 1 / 2`, `ζ_group = 1 / 2`). Moreover, no feasible set optimizes both metrics
simultaneously. -/
theorem exampleC2_divergence :
    let Sgrp : Finset (Fin 4) := {2, 3}
    let Sind : Finset (Fin 4) := {0, 2}
    exampleC2Instance.IsGroupFairOptimal Sgrp ∧
      exampleC2Instance.groupFairness Sgrp = 3 / 10 ∧
      exampleC2Instance.individualFairness Sgrp = 1 ∧
      exampleC2Instance.IsIndFairOptimal Sind ∧
      exampleC2Instance.individualFairness Sind = 1 / 2 ∧
      exampleC2Instance.groupFairness Sind = 1 / 2 ∧
      ¬∃ S : Finset (Fin 4),
        exampleC2Instance.IsGroupFairOptimal S ∧ exampleC2Instance.IsIndFairOptimal S := by
  set Sgrp : Finset (Fin 4) := {2, 3}
  set Sind : Finset (Fin 4) := {0, 2}
  have hcard_le_two : ∀ T : Finset (Fin 4), exampleC2Instance.IsFeasible T → T.card ≤ 2 := by
    intro T hT
    have h0 := (exampleC2Instance.isFeasible_iff T).1 hT 0
    have hp0 : exampleC2Instance.papers 0 = Finset.univ := by decide
    have hlim : exampleC2Instance.limit = 2 := by rfl
    rw [SubmissionLimitInstance.remainingPapers_eq_inter, hp0, Finset.inter_univ, hlim] at h0
    exact h0
  have hgrp_formula : ∀ T : Finset (Fin 4),
      exampleC2Instance.groupFairness T =
        1 - (((T.card : ℝ) / 4 + ((T ∩ {0, 1}).card : ℝ) / 2 +
          3 * ((T ∩ {2, 3}).card : ℝ) / 2) / 5) := by
    intro T
    rw [exampleC2Instance.groupFairness_eq, Fin.sum_univ_five]
    have hp0 : exampleC2Instance.papers 0 = Finset.univ := by decide
    have hp1 : exampleC2Instance.papers 1 = {0, 1} := by decide
    have hp2 : exampleC2Instance.papers 2 = {2, 3} := by decide
    have hp3 : exampleC2Instance.papers 3 = {2, 3} := by decide
    have hp4 : exampleC2Instance.papers 4 = {2, 3} := by decide
    have hc0 : exampleC2Instance.authorCost 0 T = 1 - (T.card : ℝ) / 4 := by
      rw [exampleC2Instance.authorCost_eq, SubmissionLimitInstance.remainingPapers_eq_inter, hp0,
        Finset.inter_univ]
      have hc : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
      rw [hc]; ring
    have hc1 : exampleC2Instance.authorCost 1 T = 1 - ((T ∩ {0, 1}).card : ℝ) / 2 := by
      rw [exampleC2Instance.authorCost_eq, SubmissionLimitInstance.remainingPapers_eq_inter, hp1]
      have hc : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
      rw [hc]; ring
    have hc2 : exampleC2Instance.authorCost 2 T = 1 - ((T ∩ {2, 3}).card : ℝ) / 2 := by
      rw [exampleC2Instance.authorCost_eq, SubmissionLimitInstance.remainingPapers_eq_inter, hp2]
      have hc : ({2, 3} : Finset (Fin 4)).card = 2 := by decide
      rw [hc]; ring
    have hc3 : exampleC2Instance.authorCost 3 T = 1 - ((T ∩ {2, 3}).card : ℝ) / 2 := by
      rw [exampleC2Instance.authorCost_eq, SubmissionLimitInstance.remainingPapers_eq_inter, hp3]
      have hc : ({2, 3} : Finset (Fin 4)).card = 2 := by decide
      rw [hc]; ring
    have hc4 : exampleC2Instance.authorCost 4 T = 1 - ((T ∩ {2, 3}).card : ℝ) / 2 := by
      rw [exampleC2Instance.authorCost_eq, SubmissionLimitInstance.remainingPapers_eq_inter, hp4]
      have hc : ({2, 3} : Finset (Fin 4)).card = 2 := by decide
      rw [hc]; ring
    rw [hc0, hc1, hc2, hc3, hc4]
    ring
  have hpart_card : ∀ T : Finset (Fin 4),
      (T ∩ {0, 1}).card + (T ∩ {2, 3}).card = T.card := by
    intro T
    have hdisj : Disjoint (T ∩ {0, 1}) (T ∩ {2, 3}) := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      have h1 := (Finset.mem_inter.1 ha1).2
      have h2 := (Finset.mem_inter.1 ha2).2
      fin_cases a <;> simp_all
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext a
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨hT, _⟩ | ⟨hT, _⟩) <;> exact hT
    · intro hT
      fin_cases a
      · exact Or.inl ⟨hT, by decide⟩
      · exact Or.inl ⟨hT, by decide⟩
      · exact Or.inr ⟨hT, by decide⟩
      · exact Or.inr ⟨hT, by decide⟩
  have hSgrp_feas : exampleC2Instance.IsFeasible Sgrp := by
    rw [exampleC2Instance.isFeasible_iff]
    intro i
    fin_cases i <;> rw [SubmissionLimitInstance.remainingPapers_eq_inter] <;> decide
  have hSind_feas : exampleC2Instance.IsFeasible Sind := by
    rw [exampleC2Instance.isFeasible_iff]
    intro i
    fin_cases i <;> rw [SubmissionLimitInstance.remainingPapers_eq_inter] <;> decide
  have hSgrp_grp : exampleC2Instance.groupFairness Sgrp = 3 / 10 := by
    rw [hgrp_formula Sgrp]
    have c1 : Sgrp.card = 2 := by decide
    have c2 : (Sgrp ∩ {0, 1}).card = 0 := by decide
    have c3 : (Sgrp ∩ {2, 3}).card = 2 := by decide
    rw [c1, c2, c3]; norm_num
  have hSgrp_ind : exampleC2Instance.individualFairness Sgrp = 1 := by
    apply le_antisymm (exampleC2Instance.individualFairness_le_one _)
    have hc1 : exampleC2Instance.authorCost 1 Sgrp = 1 := by
      rw [exampleC2Instance.authorCost_eq, SubmissionLimitInstance.remainingPapers_eq_inter]
      have hp : (exampleC2Instance.papers 1).card = 2 := by decide
      have hr : (Sgrp ∩ exampleC2Instance.papers 1).card = 0 := by decide
      rw [hp, hr]; norm_num
    rw [← hc1]
    exact exampleC2Instance.authorCost_le_individualFairness Sgrp 1
  have hSind_grp : exampleC2Instance.groupFairness Sind = 1 / 2 := by
    rw [hgrp_formula Sind]
    have c1 : Sind.card = 2 := by decide
    have c2 : (Sind ∩ {0, 1}).card = 1 := by decide
    have c3 : (Sind ∩ {2, 3}).card = 1 := by decide
    rw [c1, c2, c3]; norm_num
  have hSind_ind : exampleC2Instance.individualFairness Sind = 1 / 2 := by
    apply le_antisymm
    · rw [exampleC2Instance.individualFairness_le_iff Sind (by omega)]
      intro i
      rw [exampleC2Instance.authorCost_eq, SubmissionLimitInstance.remainingPapers_eq_inter]
      fin_cases i
      · have hp : (exampleC2Instance.papers 0).card = 4 := by decide
        have hr : (Sind ∩ exampleC2Instance.papers 0).card = 2 := by decide
        change ((exampleC2Instance.papers 0).card -
          (Sind ∩ exampleC2Instance.papers 0).card : ℝ) / (exampleC2Instance.papers 0).card ≤ 1 / 2
        rw [hp, hr]; norm_num
      · have hp : (exampleC2Instance.papers 1).card = 2 := by decide
        have hr : (Sind ∩ exampleC2Instance.papers 1).card = 1 := by decide
        change ((exampleC2Instance.papers 1).card -
          (Sind ∩ exampleC2Instance.papers 1).card : ℝ) / (exampleC2Instance.papers 1).card ≤ 1 / 2
        rw [hp, hr]; norm_num
      · have hp : (exampleC2Instance.papers 2).card = 2 := by decide
        have hr : (Sind ∩ exampleC2Instance.papers 2).card = 1 := by decide
        change ((exampleC2Instance.papers 2).card -
          (Sind ∩ exampleC2Instance.papers 2).card : ℝ) / (exampleC2Instance.papers 2).card ≤ 1 / 2
        rw [hp, hr]; norm_num
      · have hp : (exampleC2Instance.papers 3).card = 2 := by decide
        have hr : (Sind ∩ exampleC2Instance.papers 3).card = 1 := by decide
        change ((exampleC2Instance.papers 3).card -
          (Sind ∩ exampleC2Instance.papers 3).card : ℝ) / (exampleC2Instance.papers 3).card ≤ 1 / 2
        rw [hp, hr]; norm_num
      · have hp : (exampleC2Instance.papers 4).card = 2 := by decide
        have hr : (Sind ∩ exampleC2Instance.papers 4).card = 1 := by decide
        change ((exampleC2Instance.papers 4).card -
          (Sind ∩ exampleC2Instance.papers 4).card : ℝ) / (exampleC2Instance.papers 4).card ≤ 1 / 2
        rw [hp, hr]; norm_num
    · have hc0 : exampleC2Instance.authorCost 0 Sind = 1 / 2 := by
        rw [exampleC2Instance.authorCost_eq, SubmissionLimitInstance.remainingPapers_eq_inter]
        have hp : (exampleC2Instance.papers 0).card = 4 := by decide
        have hr : (Sind ∩ exampleC2Instance.papers 0).card = 2 := by decide
        rw [hp, hr]; norm_num
      rw [← hc0]
      exact exampleC2Instance.authorCost_le_individualFairness Sind 0
  have hSgrp_opt : exampleC2Instance.IsGroupFairOptimal Sgrp := by
    rw [exampleC2Instance.isGroupFairOptimal_iff]
    refine ⟨hSgrp_feas, fun T hT ↦ ?_⟩
    rw [hSgrp_grp, hgrp_formula T]
    have hle2 : (T.card : ℝ) ≤ 2 := Nat.cast_le.2 (hcard_le_two T hT)
    have hsum_cast : ((T ∩ {0, 1}).card : ℝ) + ((T ∩ {2, 3}).card : ℝ) = (T.card : ℝ) := by
      exact_mod_cast hpart_card T
    have hle_b : ((T ∩ {2, 3}).card : ℝ) ≤ (T.card : ℝ) := by
      have : (0 : ℝ) ≤ ((T ∩ {0, 1}).card : ℝ) := Nat.cast_nonneg _
      linarith
    linarith
  have hSind_opt : exampleC2Instance.IsIndFairOptimal Sind := by
    rw [exampleC2Instance.isIndFairOptimal_iff]
    refine ⟨hSind_feas, fun T hT ↦ ?_⟩
    rw [hSind_ind]
    have hle2 : (T.card : ℝ) ≤ 2 := Nat.cast_le.2 (hcard_le_two T hT)
    have hc0_ge : (1 / 2 : ℝ) ≤ exampleC2Instance.authorCost 0 T := by
      rw [exampleC2Instance.authorCost_eq, SubmissionLimitInstance.remainingPapers_eq_inter]
      have hp0 : exampleC2Instance.papers 0 = Finset.univ := by decide
      rw [hp0, Finset.inter_univ]
      have hc : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
      rw [hc]
      linarith
    exact hc0_ge.trans (exampleC2Instance.authorCost_le_individualFairness T 0)
  refine ⟨hSgrp_opt, hSgrp_grp, hSgrp_ind, hSind_opt, hSind_ind, hSind_grp, ?_⟩
  rintro ⟨T, hTgrp, hTind⟩
  have hTfeas : exampleC2Instance.IsFeasible T :=
    ((exampleC2Instance.isGroupFairOptimal_iff T).1 hTgrp).1
  have hT_grp_le : exampleC2Instance.groupFairness T ≤ 3 / 10 := by
    rw [← hSgrp_grp]
    exact ((exampleC2Instance.isGroupFairOptimal_iff T).1 hTgrp).2 Sgrp hSgrp_feas
  have hT_ind_le : exampleC2Instance.individualFairness T ≤ 1 / 2 := by
    rw [← hSind_ind]
    exact ((exampleC2Instance.isIndFairOptimal_iff T).1 hTind).2 Sind hSind_feas
  have hc1_le : exampleC2Instance.authorCost 1 T ≤ 1 / 2 :=
    (exampleC2Instance.authorCost_le_individualFairness T 1).trans hT_ind_le
  have hT1_ge : 1 ≤ (T ∩ {0, 1}).card := by
    rw [exampleC2Instance.authorCost_eq, SubmissionLimitInstance.remainingPapers_eq_inter] at hc1_le
    have hp1 : exampleC2Instance.papers 1 = {0, 1} := by decide
    rw [hp1] at hc1_le
    have hc : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
    rw [hc] at hc1_le
    have hreal : (1 : ℝ) ≤ ((T ∩ {0, 1}).card : ℝ) := by linarith
    exact_mod_cast hreal
  have hle2 : T.card ≤ 2 := hcard_le_two T hTfeas
  have hpart := hpart_card T
  have hT2_le : (T ∩ {2, 3}).card ≤ 1 := by omega
  rw [hgrp_formula T] at hT_grp_le
  have hsum_cast : ((T ∩ {0, 1}).card : ℝ) + ((T ∩ {2, 3}).card : ℝ) = (T.card : ℝ) := by
    exact_mod_cast hpart
  have hT_real : (T.card : ℝ) ≤ 2 := by exact_mod_cast hle2
  have hT2_real : ((T ∩ {2, 3}).card : ℝ) ≤ 1 := by exact_mod_cast hT2_le
  linarith

end Papers.arxiv_2502_00690

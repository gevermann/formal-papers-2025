module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elodie Maignant, Tim Conrad, Christoph von
   Tycowicz, "Tree inference with varifold distances", arXiv:2507.11313 (v1),
   https://arxiv.org/abs/2507.11313. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11313.ExampleCurves
public import Papers.arxiv_2507_11313.VarifoldInjectivity
public import Papers.arxiv_2507_11313.VarifoldDeformation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic

/-!
# Verification of Assumptions 1–3 and Non-Vacuity Instantiations

This module verifies that the concrete 2D curved 4-vertex branching tree `exampleEmbeddedTree`
constructed in `ExampleCurves.lean` jointly satisfies Assumptions 1, 2, and 3 of Maignant, Conrad,
and von Tycowicz (*Tree inference with varifold distances*, arXiv:2507.11313v1, Section 2), and
provides concrete non-vacuity instantiations of the main theorems from Sections 3 and 4:

* Varifold injectivity (`varifoldDist_upperArc_lowerArc_pos`) and diffeomorphic deformation
  continuity (`tendsto_varifoldDist_upperArc_scaling`, Equation 7).
* **Lemma 1** (`exampleEmbeddedTree_lemma1_zero_one_two`), **Lemma 2**
  (`exampleEmbeddedTree_lemma2_zero_one_three`), and distinct-edge orthogonality
  (`exampleEmbeddedTree_distinct_edges_isLittleO`).
* Positive edge weights (`isPosEdgeWeight_exampleEmbeddedTree_nodeSimilarity`) and strict
  positivity of `maxEdgeDelta` (`maxEdgeDelta_exampleEmbeddedTree_pos`).
* **Proposition 1** (`exampleEmbeddedTree_proposition1`,
  `exampleEmbeddedTree_tendsto_nodeSimilarity_div`, Equation 9), **Equation (12)**
  (`exampleEmbeddedTree_triangle_violation_isLittleO`), and **Equation (13)**
  (`exampleEmbeddedTree_four_point_violation_isLittleO`).

## Source correspondence

* Section 2 (`GSI25-136.tex`, lines 73–137): Assumptions 1–3.
* Section 3 (`GSI25-136.tex`, lines 138–164): varifold injectivity
  and Equation (7).
* Section 4 (`GSI25-136.tex`, lines 165–289): Lemmas 1–2 (Equations 10–11),
  Proposition 1 (Equation 9), and Equations (12)–(13).
-/

open Set Filter MeasureTheory intervalIntegral SimpleGraph Asymptotics
open scoped Topology Matrix.Norms.Frobenius

public section

namespace Papers.arxiv_2507_11313

/-! ### 1. Unit-Speed Curve Helpers and Triple Characterizations -/

private theorem speed_eq_one_of_toFun_eq_upperArcFun {γ : SmoothRegularCurve 2}
    (h : γ.toFun = upperArcFun) (s : ℝ) : γ.speed s = 1 := by
  rw [SmoothRegularCurve.speed_def, h, norm_deriv_upperArcFun]

private theorem speed_eq_one_of_toFun_eq_lowerArcFun {γ : SmoothRegularCurve 2}
    (h : γ.toFun = lowerArcFun) (s : ℝ) : γ.speed s = 1 := by
  rw [SmoothRegularCurve.speed_def, h, norm_deriv_lowerArcFun]

private theorem unitTangentAtParam_eq_deriv_of_speed_eq_one {γ : SmoothRegularCurve 2}
    (hsp : ∀ s, γ.speed s = 1) (s : ℝ) : γ.unitTangentAtParam s = deriv γ.toFun s := by
  rw [SmoothRegularCurve.unitTangentAtParam_def, hsp s, inv_one, one_smul]

private theorem arcLengthFromStart_eq_sub_of_speed_eq_one {γ : SmoothRegularCurve 2}
    (hsp : ∀ s, γ.speed s = 1) (s : ℝ) : γ.arcLengthFromStart s = s - γ.a := by
  rw [SmoothRegularCurve.arcLengthFromStart_def]; simp [hsp]

private theorem subArcLength_toFun_of_speed_eq_one {γ : SmoothRegularCurve 2}
    (hsp : ∀ s, γ.speed s = 1) {s₁ s₂ : ℝ}
    (hs₁ : s₁ ∈ Set.Icc γ.a γ.b) (hs₂ : s₂ ∈ Set.Icc γ.a γ.b) :
    γ.subArcLength (γ.toFun s₁) (γ.toFun s₂) = |s₂ - s₁| := by
  rw [SmoothRegularCurve.subArcLength_def, γ.paramOfPt_toFun hs₁, γ.paramOfPt_toFun hs₂,
    arcLengthFromStart_eq_sub_of_speed_eq_one hsp, arcLengthFromStart_eq_sub_of_speed_eq_one hsp,
    sub_sub_sub_cancel_right]

private theorem subArcLength_eq_of_toFun_eq {γ : SmoothRegularCurve 2}
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} (hf : γ.toFun = f)
    (hsp : ∀ s, γ.speed s = 1) {s₁ s₂ : ℝ}
    (hs₁ : s₁ ∈ Set.Icc γ.a γ.b) (hs₂ : s₂ ∈ Set.Icc γ.a γ.b) :
    γ.subArcLength (f s₁) (f s₂) = |s₂ - s₁| := by
  have h := subArcLength_toFun_of_speed_eq_one hsp hs₁ hs₂; rwa [hf] at h

private theorem unitTangent_eq_of_toFun_eq {γ : SmoothRegularCurve 2}
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} (hf : γ.toFun = f)
    (hsp : ∀ s, γ.speed s = 1) {s : ℝ} (hs : s ∈ Set.Icc γ.a γ.b) :
    γ.unitTangent (f s) = deriv f s := by
  have h : γ.unitTangent (γ.toFun s) = deriv γ.toFun s := by
    rw [SmoothRegularCurve.unitTangent_toFun _ hs,
      unitTangentAtParam_eq_deriv_of_speed_eq_one hsp]
  rwa [hf] at h

theorem isSequentialTriple_exampleEmbeddedTree_iff (i j k : Fin 4) :
    IsSequentialTriple exampleEmbeddedTree.isTree exampleEmbeddedTree.r i j k ↔
      i = 0 ∧ j = 1 ∧ k = 2 := by
  have hp : ∀ a b : Fin 4,
      exampleEmbeddedTree.isTree.IsChild exampleEmbeddedTree.r a b ↔
        (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 0 ∧ b = 3) :=
    isParent_exampleEmbeddedTree_iff
  simp only [isSequentialTriple_iff, hp]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

theorem isBranchingTriple_exampleEmbeddedTree_iff (i j k : Fin 4) :
    IsBranchingTriple exampleEmbeddedTree.isTree exampleEmbeddedTree.r i j k ↔
      (i = 0 ∧ j = 1 ∧ k = 3) ∨ (i = 0 ∧ j = 3 ∧ k = 1) := by
  have hp : ∀ a b : Fin 4,
      exampleEmbeddedTree.isTree.IsChild exampleEmbeddedTree.r a b ↔
        (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 0 ∧ b = 3) :=
    isParent_exampleEmbeddedTree_iff
  simp only [isBranchingTriple_iff, hp]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

/-! ### 2. Verification of Assumptions 1, 2, and 3 on `exampleEmbeddedTree` -/

private theorem exampleEmbeddedTree_nodePos_zero : exampleEmbeddedTree.nodePos 0 = 0 := by
  rw [exampleEmbeddedTree_nodePos, exampleNodePos_zero]

private theorem exampleEmbeddedTree_twoEdgeCurve_zero_one_two_toFun :
    (exampleEmbeddedTree.twoEdgeCurve 0 1 2).toFun = upperArcFun := by
  rw [exampleEmbeddedTree.twoEdgeCurve_toFun, exampleEmbeddedTree_rootCurve,
    exampleRootCurve_two_toFun]

private theorem exampleEmbeddedTree_edgeCurve_zero_one_toFun :
    (exampleEmbeddedTree.edgeCurve 0 1).toFun = upperArcFun := by
  rw [exampleEmbeddedTree.edgeCurve_toFun, exampleEmbeddedTree_rootCurve,
    exampleRootCurve_one_toFun]

private theorem exampleEmbeddedTree_edgeCurve_zero_three_toFun :
    (exampleEmbeddedTree.edgeCurve 0 3).toFun = lowerArcFun := by
  rw [exampleEmbeddedTree.edgeCurve_toFun, exampleEmbeddedTree_rootCurve,
    exampleRootCurve_three_toFun]

private theorem exampleEmbeddedTree_twoEdgeCurve_zero_one_two_speed (s : ℝ) :
    (exampleEmbeddedTree.twoEdgeCurve 0 1 2).speed s = 1 :=
  speed_eq_one_of_toFun_eq_upperArcFun exampleEmbeddedTree_twoEdgeCurve_zero_one_two_toFun s

private theorem exampleEmbeddedTree_edgeCurve_zero_one_speed (s : ℝ) :
    (exampleEmbeddedTree.edgeCurve 0 1).speed s = 1 :=
  speed_eq_one_of_toFun_eq_upperArcFun exampleEmbeddedTree_edgeCurve_zero_one_toFun s

private theorem exampleEmbeddedTree_edgeCurve_zero_three_speed (s : ℝ) :
    (exampleEmbeddedTree.edgeCurve 0 3).speed s = 1 :=
  speed_eq_one_of_toFun_eq_lowerArcFun exampleEmbeddedTree_edgeCurve_zero_three_toFun s

private theorem exampleEmbeddedTree_twoEdgeCurve_zero_one_two_Icc :
    Set.Icc (exampleEmbeddedTree.twoEdgeCurve 0 1 2).a
      (exampleEmbeddedTree.twoEdgeCurve 0 1 2).b = Set.Icc (0 : ℝ) 1 := by
  rw [exampleEmbeddedTree.twoEdgeCurve_a isSequentialTriple_exampleEmbeddedTree_zero_one_two,
    exampleEmbeddedTree.twoEdgeCurve_b, exampleEmbeddedTree_rootCurve,
    exampleRootCurve_zero_b, exampleRootCurve_two_b]

private theorem exampleEmbeddedTree_edgeCurve_zero_one_imageSet :
    (exampleEmbeddedTree.edgeCurve 0 1).imageSet = upperArcFun '' Set.Icc (0 : ℝ) (1 / 2) := by
  rw [exampleEmbeddedTree.edgeCurve_imageSet isParent_exampleEmbeddedTree_zero_one,
    exampleEmbeddedTree_rootCurve, exampleRootCurve_zero_b, exampleRootCurve_one_b,
    exampleRootCurve_one_toFun]

private theorem exampleEmbeddedTree_edgeCurve_one_two_imageSet :
    (exampleEmbeddedTree.edgeCurve 1 2).imageSet = upperArcFun '' Set.Icc (1 / 2 : ℝ) 1 := by
  rw [exampleEmbeddedTree.edgeCurve_imageSet isParent_exampleEmbeddedTree_one_two,
    exampleEmbeddedTree_rootCurve, exampleRootCurve_one_b, exampleRootCurve_two_b,
    exampleRootCurve_two_toFun]

private theorem exampleEmbeddedTree_edgeCurve_zero_three_imageSet :
    (exampleEmbeddedTree.edgeCurve 0 3).imageSet = lowerArcFun '' Set.Icc (0 : ℝ) (1 / 2) := by
  rw [exampleEmbeddedTree.edgeCurve_imageSet isParent_exampleEmbeddedTree_zero_three,
    exampleEmbeddedTree_rootCurve, exampleRootCurve_zero_b, exampleRootCurve_three_b,
    exampleRootCurve_three_toFun]

private theorem exampleEmbeddedTree_edgeCurve_zero_one_Icc :
    Set.Icc (exampleEmbeddedTree.edgeCurve 0 1).a (exampleEmbeddedTree.edgeCurve 0 1).b =
      Set.Icc (0 : ℝ) (1 / 2) := by
  rw [exampleEmbeddedTree.edgeCurve_a isParent_exampleEmbeddedTree_zero_one,
    exampleEmbeddedTree.edgeCurve_b, exampleEmbeddedTree_rootCurve,
    exampleRootCurve_zero_b, exampleRootCurve_one_b]

private theorem exampleEmbeddedTree_edgeCurve_zero_three_Icc :
    Set.Icc (exampleEmbeddedTree.edgeCurve 0 3).a (exampleEmbeddedTree.edgeCurve 0 3).b =
      Set.Icc (0 : ℝ) (1 / 2) := by
  rw [exampleEmbeddedTree.edgeCurve_a isParent_exampleEmbeddedTree_zero_three,
    exampleEmbeddedTree.edgeCurve_b, exampleEmbeddedTree_rootCurve,
    exampleRootCurve_zero_b, exampleRootCurve_three_b]

private theorem exampleEmbeddedTree_edgeCurve_zero_one_subArcLength_from_zero
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    (exampleEmbeddedTree.edgeCurve 0 1).subArcLength
      (exampleEmbeddedTree.nodePos 0) (upperArcFun s) = s := by
  have h0 : (0 : ℝ) ∈ Set.Icc (exampleEmbeddedTree.edgeCurve 0 1).a
      (exampleEmbeddedTree.edgeCurve 0 1).b := by
    rw [exampleEmbeddedTree_edgeCurve_zero_one_Icc]; exact ⟨le_rfl, by norm_num⟩
  have hs' : s ∈ Set.Icc (exampleEmbeddedTree.edgeCurve 0 1).a
      (exampleEmbeddedTree.edgeCurve 0 1).b := by
    rwa [exampleEmbeddedTree_edgeCurve_zero_one_Icc]
  rw [exampleEmbeddedTree_nodePos_zero, ← upperArcFun_zero,
    subArcLength_eq_of_toFun_eq exampleEmbeddedTree_edgeCurve_zero_one_toFun
      exampleEmbeddedTree_edgeCurve_zero_one_speed h0 hs', sub_zero, abs_of_nonneg hs.1]

private theorem exampleEmbeddedTree_edgeCurve_zero_three_subArcLength_from_zero
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    (exampleEmbeddedTree.edgeCurve 0 3).subArcLength
      (exampleEmbeddedTree.nodePos 0) (lowerArcFun s) = s := by
  have h0 : (0 : ℝ) ∈ Set.Icc (exampleEmbeddedTree.edgeCurve 0 3).a
      (exampleEmbeddedTree.edgeCurve 0 3).b := by
    rw [exampleEmbeddedTree_edgeCurve_zero_three_Icc]; exact ⟨le_rfl, by norm_num⟩
  have hs' : s ∈ Set.Icc (exampleEmbeddedTree.edgeCurve 0 3).a
      (exampleEmbeddedTree.edgeCurve 0 3).b := by
    rwa [exampleEmbeddedTree_edgeCurve_zero_three_Icc]
  rw [exampleEmbeddedTree_nodePos_zero, ← lowerArcFun_zero,
    subArcLength_eq_of_toFun_eq exampleEmbeddedTree_edgeCurve_zero_three_toFun
      exampleEmbeddedTree_edgeCurve_zero_three_speed h0 hs', sub_zero, abs_of_nonneg hs.1]

private theorem exampleEmbeddedTree_edgeCurve_zero_one_unitTangent
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    (exampleEmbeddedTree.edgeCurve 0 1).unitTangent (upperArcFun s) = deriv upperArcFun s := by
  have hs' : s ∈ Set.Icc (exampleEmbeddedTree.edgeCurve 0 1).a
      (exampleEmbeddedTree.edgeCurve 0 1).b := by
    rwa [exampleEmbeddedTree_edgeCurve_zero_one_Icc]
  exact unitTangent_eq_of_toFun_eq exampleEmbeddedTree_edgeCurve_zero_one_toFun
    exampleEmbeddedTree_edgeCurve_zero_one_speed hs'

private theorem exampleEmbeddedTree_edgeCurve_zero_three_unitTangent
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    (exampleEmbeddedTree.edgeCurve 0 3).unitTangent (lowerArcFun s) = deriv lowerArcFun s := by
  have hs' : s ∈ Set.Icc (exampleEmbeddedTree.edgeCurve 0 3).a
      (exampleEmbeddedTree.edgeCurve 0 3).b := by
    rwa [exampleEmbeddedTree_edgeCurve_zero_three_Icc]
  exact unitTangent_eq_of_toFun_eq exampleEmbeddedTree_edgeCurve_zero_three_toFun
    exampleEmbeddedTree_edgeCurve_zero_three_speed hs'

/-- The curved 2D embedded tree `exampleEmbeddedTree` satisfies **Assumption 1**. -/
theorem exampleEmbeddedTree_satisfiesAssumption1 :
    exampleEmbeddedTree.SatisfiesAssumption1 := by
  rw [EmbeddedRootedTree.satisfiesAssumption1_iff]
  intro i j k hseq x x' hx hx' y y' hy hy' hlen
  rcases (isSequentialTriple_exampleEmbeddedTree_iff i j k).mp hseq with ⟨rfl, rfl, rfl⟩
  rw [exampleEmbeddedTree_edgeCurve_zero_one_imageSet] at hx hx'
  rw [exampleEmbeddedTree_edgeCurve_one_two_imageSet] at hy hy'
  rcases hx with ⟨s, hs, rfl⟩; rcases hx' with ⟨s', hs', rfl⟩
  rcases hy with ⟨u, hu, rfl⟩; rcases hy' with ⟨u', hu', rfl⟩
  have hs_01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, by linarith [hs.2]⟩
  have hs'_01 : s' ∈ Set.Icc (0 : ℝ) 1 := ⟨hs'.1, by linarith [hs'.2]⟩
  have hu_01 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hu.1], hu.2⟩
  have hu'_01 : u' ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hu'.1], hu'.2⟩
  have hs_mem : s ∈ Set.Icc (exampleEmbeddedTree.twoEdgeCurve 0 1 2).a
      (exampleEmbeddedTree.twoEdgeCurve 0 1 2).b := by
    rwa [exampleEmbeddedTree_twoEdgeCurve_zero_one_two_Icc]
  have hs'_mem : s' ∈ Set.Icc (exampleEmbeddedTree.twoEdgeCurve 0 1 2).a
      (exampleEmbeddedTree.twoEdgeCurve 0 1 2).b := by
    rwa [exampleEmbeddedTree_twoEdgeCurve_zero_one_two_Icc]
  have hu_mem : u ∈ Set.Icc (exampleEmbeddedTree.twoEdgeCurve 0 1 2).a
      (exampleEmbeddedTree.twoEdgeCurve 0 1 2).b := by
    rwa [exampleEmbeddedTree_twoEdgeCurve_zero_one_two_Icc]
  have hu'_mem : u' ∈ Set.Icc (exampleEmbeddedTree.twoEdgeCurve 0 1 2).a
      (exampleEmbeddedTree.twoEdgeCurve 0 1 2).b := by
    rwa [exampleEmbeddedTree_twoEdgeCurve_zero_one_two_Icc]
  have hsub1 : (exampleEmbeddedTree.twoEdgeCurve 0 1 2).subArcLength
      (upperArcFun s) (upperArcFun u) = |s - u| := by
    rw [abs_sub_comm]
    exact subArcLength_eq_of_toFun_eq exampleEmbeddedTree_twoEdgeCurve_zero_one_two_toFun
      exampleEmbeddedTree_twoEdgeCurve_zero_one_two_speed hs_mem hu_mem
  have hsub2 : (exampleEmbeddedTree.twoEdgeCurve 0 1 2).subArcLength
      (upperArcFun s') (upperArcFun u') = |s' - u'| := by
    rw [abs_sub_comm]
    exact subArcLength_eq_of_toFun_eq exampleEmbeddedTree_twoEdgeCurve_zero_one_two_toFun
      exampleEmbeddedTree_twoEdgeCurve_zero_one_two_speed hs'_mem hu'_mem
  rw [hsub1, hsub2] at hlen
  rw [norm_upperArcFun_sub hs_01 hu_01, norm_upperArcFun_sub hs'_01 hu'_01]
  exact two_mul_sin_half_mono
    (abs_sub_mem_Icc_zero_one hs_01 hu_01) (abs_sub_mem_Icc_zero_one hs'_01 hu'_01) hlen

private theorem exampleEmbeddedTree_assumption2_zero_one_three
    {x x' y y' : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (exampleEmbeddedTree.edgeCurve 0 1).imageSet)
    (hx' : x' ∈ (exampleEmbeddedTree.edgeCurve 0 1).imageSet)
    (hy : y ∈ (exampleEmbeddedTree.edgeCurve 0 3).imageSet)
    (hy' : y' ∈ (exampleEmbeddedTree.edgeCurve 0 3).imageSet)
    (hlen : (exampleEmbeddedTree.edgeCurve 0 1).subArcLength (exampleEmbeddedTree.nodePos 0) x +
        (exampleEmbeddedTree.edgeCurve 0 3).subArcLength (exampleEmbeddedTree.nodePos 0) y ≤
      (exampleEmbeddedTree.edgeCurve 0 1).subArcLength (exampleEmbeddedTree.nodePos 0) x' +
        (exampleEmbeddedTree.edgeCurve 0 3).subArcLength (exampleEmbeddedTree.nodePos 0) y') :
    ‖(exampleEmbeddedTree.edgeCurve 0 1).unitTangent x -
        (exampleEmbeddedTree.edgeCurve 0 3).unitTangent y‖ ≤
      ‖(exampleEmbeddedTree.edgeCurve 0 1).unitTangent x' -
        (exampleEmbeddedTree.edgeCurve 0 3).unitTangent y'‖ := by
  rw [exampleEmbeddedTree_edgeCurve_zero_one_imageSet] at hx hx'
  rw [exampleEmbeddedTree_edgeCurve_zero_three_imageSet] at hy hy'
  rcases hx with ⟨s, hs, rfl⟩; rcases hx' with ⟨s', hs', rfl⟩
  rcases hy with ⟨u, hu, rfl⟩; rcases hy' with ⟨u', hu', rfl⟩
  rw [exampleEmbeddedTree_edgeCurve_zero_one_subArcLength_from_zero hs,
    exampleEmbeddedTree_edgeCurve_zero_three_subArcLength_from_zero hu,
    exampleEmbeddedTree_edgeCurve_zero_one_subArcLength_from_zero hs',
    exampleEmbeddedTree_edgeCurve_zero_three_subArcLength_from_zero hu'] at hlen
  rw [exampleEmbeddedTree_edgeCurve_zero_one_unitTangent hs,
    exampleEmbeddedTree_edgeCurve_zero_three_unitTangent hu,
    exampleEmbeddedTree_edgeCurve_zero_one_unitTangent hs',
    exampleEmbeddedTree_edgeCurve_zero_three_unitTangent hu',
    norm_deriv_upperArcFun_sub_deriv_lowerArcFun hs hu,
    norm_deriv_upperArcFun_sub_deriv_lowerArcFun hs' hu']
  exact two_mul_sin_half_mono
    ⟨by linarith [hs.1, hu.1], by linarith [hs.2, hu.2]⟩
    ⟨by linarith [hs'.1, hu'.1], by linarith [hs'.2, hu'.2]⟩ hlen

/-- The curved 2D embedded tree `exampleEmbeddedTree` satisfies **Assumption 2**. -/
theorem exampleEmbeddedTree_satisfiesAssumption2 :
    exampleEmbeddedTree.SatisfiesAssumption2 := by
  rw [EmbeddedRootedTree.satisfiesAssumption2_iff]
  intro i j k hbr x x' hx hx' y y' hy hy' hlen
  rcases (isBranchingTriple_exampleEmbeddedTree_iff i j k).mp hbr with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact exampleEmbeddedTree_assumption2_zero_one_three hx hx' hy hy' hlen
  · rw [norm_sub_rev ((exampleEmbeddedTree.edgeCurve 0 3).unitTangent x),
      norm_sub_rev ((exampleEmbeddedTree.edgeCurve 0 3).unitTangent x')]
    exact exampleEmbeddedTree_assumption2_zero_one_three hy hy' hx hx' (by linarith)

private theorem exampleEmbeddedTree_assumption3_edge_zero_one
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (exampleEmbeddedTree.edgeCurve 0 1).imageSet) :
    ((exampleEmbeddedTree.edgeCurve 0 1).subArcLength
        (exampleEmbeddedTree.nodePos 0) x) ^ ((3 : ℝ) / 2) ≤
      ‖(exampleEmbeddedTree.edgeCurve 0 1).unitTangent x -
        (exampleEmbeddedTree.edgeCurve 0 1).unitTangent (exampleEmbeddedTree.nodePos 0)‖ := by
  rw [exampleEmbeddedTree_edgeCurve_zero_one_imageSet] at hx
  rcases hx with ⟨s, hs, rfl⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
  have h_ut_0 : (exampleEmbeddedTree.edgeCurve 0 1).unitTangent
      (exampleEmbeddedTree.nodePos 0) = deriv upperArcFun 0 := by
    rw [exampleEmbeddedTree_nodePos_zero, ← upperArcFun_zero]
    exact exampleEmbeddedTree_edgeCurve_zero_one_unitTangent h0
  rw [exampleEmbeddedTree_edgeCurve_zero_one_subArcLength_from_zero hs,
    exampleEmbeddedTree_edgeCurve_zero_one_unitTangent hs, h_ut_0,
    norm_deriv_upperArcFun_sub_deriv_upperArcFun ⟨hs.1, by linarith [hs.2]⟩ ⟨le_rfl, zero_le_one⟩,
    sub_zero, abs_of_nonneg hs.1]
  exact rpow_three_div_two_le_two_mul_sin_half hs

private theorem exampleEmbeddedTree_assumption3_edge_zero_three
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (exampleEmbeddedTree.edgeCurve 0 3).imageSet) :
    ((exampleEmbeddedTree.edgeCurve 0 3).subArcLength
        (exampleEmbeddedTree.nodePos 0) x) ^ ((3 : ℝ) / 2) ≤
      ‖(exampleEmbeddedTree.edgeCurve 0 3).unitTangent x -
        (exampleEmbeddedTree.edgeCurve 0 3).unitTangent (exampleEmbeddedTree.nodePos 0)‖ := by
  rw [exampleEmbeddedTree_edgeCurve_zero_three_imageSet] at hx
  rcases hx with ⟨s, hs, rfl⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
  have h_ut_0 : (exampleEmbeddedTree.edgeCurve 0 3).unitTangent
      (exampleEmbeddedTree.nodePos 0) = deriv lowerArcFun 0 := by
    rw [exampleEmbeddedTree_nodePos_zero, ← lowerArcFun_zero]
    exact exampleEmbeddedTree_edgeCurve_zero_three_unitTangent h0
  rw [exampleEmbeddedTree_edgeCurve_zero_three_subArcLength_from_zero hs,
    exampleEmbeddedTree_edgeCurve_zero_three_unitTangent hs, h_ut_0,
    norm_deriv_lowerArcFun_sub_deriv_lowerArcFun ⟨hs.1, by linarith [hs.2]⟩ ⟨le_rfl, zero_le_one⟩,
    sub_zero, abs_of_nonneg hs.1]
  exact rpow_three_div_two_le_two_mul_sin_half hs

/-- The curved 2D embedded tree `exampleEmbeddedTree` satisfies **Assumption 3**
with exponent $a = 3/2 \in (0, 2)$. -/
theorem exampleEmbeddedTree_satisfiesAssumption3 :
    exampleEmbeddedTree.SatisfiesAssumption3 := by
  rw [EmbeddedRootedTree.satisfiesAssumption3_iff]
  intro i j k hbr
  rcases (isBranchingTriple_exampleEmbeddedTree_iff i j k).mp hbr with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine ⟨Metric.ball (exampleEmbeddedTree.nodePos 0) 1,
      Metric.ball_mem_nhds _ zero_lt_one, (3 : ℝ) / 2, by norm_num, by norm_num,
      fun _ hx ↦ exampleEmbeddedTree_assumption3_edge_zero_one hx.2,
      fun _ hx ↦ exampleEmbeddedTree_assumption3_edge_zero_three hx.2⟩
  · refine ⟨Metric.ball (exampleEmbeddedTree.nodePos 0) 1,
      Metric.ball_mem_nhds _ zero_lt_one, (3 : ℝ) / 2, by norm_num, by norm_num,
      fun _ hx ↦ exampleEmbeddedTree_assumption3_edge_zero_three hx.2,
      fun _ hx ↦ exampleEmbeddedTree_assumption3_edge_zero_one hx.2⟩

/-! ### 3. Concrete Non-Vacuity Instantiations (Sections 3 and 4) -/

/-- Non-vacuity of varifold injectivity (`imageSet_and_unitTangent_eq_of_varifoldDist_eq_zero`):
for any positive kernel scales `σx, σt > 0`, the upper and lower circular arcs on `[0, 1/2]` have
strictly positive varifold distance. -/
theorem varifoldDist_upperArc_lowerArc_pos {σx σt : ℝ} (hσx : 0 < σx) (hσt : 0 < σt) :
    0 < varifoldDist σx σt
      (upperArcCurve 0 (1 / 2) le_rfl (by norm_num) (by norm_num))
      (lowerArcCurve 0 (1 / 2) le_rfl (by norm_num) (by norm_num)) := by
  refine lt_of_le_of_ne (varifoldDist_nonneg σx σt _ _) fun h0 ↦ ?_
  have ⟨himg, _⟩ := imageSet_and_unitTangent_eq_of_varifoldDist_eq_zero hσx hσt
    (by simp : (upperArcCurve 0 (1 / 2) le_rfl (by norm_num) (by norm_num)).a <
      (upperArcCurve 0 (1 / 2) le_rfl (by norm_num) (by norm_num)).b)
    (by simp : (lowerArcCurve 0 (1 / 2) le_rfl (by norm_num) (by norm_num)).a <
      (lowerArcCurve 0 (1 / 2) le_rfl (by norm_num) (by norm_num)).b)
    h0.symm
  have hmem : upperArcFun (1 / 2) ∈
      (lowerArcCurve 0 (1 / 2) le_rfl (by norm_num) (by norm_num)).imageSet := by
    rw [← himg, SmoothRegularCurve.imageSet_def]
    exact ⟨1 / 2, by simp, by simp⟩
  rw [SmoothRegularCurve.imageSet_def] at hmem
  rcases hmem with ⟨u, hu, heq⟩
  simp only [lowerArcCurve_a, lowerArcCurve_b, lowerArcCurve_toFun] at hu heq
  have hzero := (upperArcFun_eq_lowerArcFun_iff ⟨by norm_num, by norm_num⟩
    ⟨hu.1, by linarith [hu.2]⟩).mp heq.symm
  norm_num at hzero

/-- Scaling map $x \mapsto c x$ on $\mathbb{R}^2$. -/
def scalingMap (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := c • x

theorem contDiff_scalingMap (c : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (scalingMap c) :=
  (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).contDiff

theorem scalingMap_inv_left {c : ℝ} (hc : c ≠ 0) (x : EuclideanSpace ℝ (Fin 2)) :
    scalingMap c⁻¹ (scalingMap c x) = x := by
  simp [scalingMap, smul_smul, inv_mul_cancel₀ hc]

/-- Non-vacuity of Equation (7) (`tendsto_varifoldDist_compDiffeo`): under ambient scaling
diffeomorphisms $\phi_m(x) = (1 + (m+1)^{-1}) x \to \mathrm{id}$ in $C^1$, the varifold distance
between `upperArcCurve 0 (1/2)` and $\phi_m \cdot (\mathrm{upperArcCurve}\; 0\; 1)$ converges. -/
theorem tendsto_varifoldDist_upperArc_scaling (σx σt : ℝ) :
    let γ₁ := upperArcCurve 0 (1 / 2) le_rfl (by norm_num) (by norm_num)
    let γ₂ := upperArcCurve 0 1 le_rfl zero_le_one le_rfl
    let c : ℕ → ℝ := fun m ↦ 1 + ((m : ℝ) + 1)⁻¹
    Tendsto
      (fun m ↦ varifoldDist σx σt γ₁
        (γ₂.compDiffeo (scalingMap (c m)) (scalingMap (c m)⁻¹)
          (contDiff_scalingMap (c m)) (contDiff_scalingMap (c m)⁻¹)
          (scalingMap_inv_left (by positivity))))
      atTop (𝓝 (varifoldDist σx σt γ₁ γ₂)) := by
  intro γ₁ γ₂ c
  have hinv_zero : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hφ_pos : TendstoUniformlyOn (fun m ↦ scalingMap (c m)) id atTop γ₂.imageSet := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hbound : ∀ x ∈ γ₂.imageSet, ‖x‖ ≤ 2 := by
      intro x hx
      rw [SmoothRegularCurve.imageSet_def] at hx
      rcases hx with ⟨s, hs, rfl⟩
      simp only [γ₂, upperArcCurve_a, upperArcCurve_b, upperArcCurve_toFun] at hs ⊢
      have hsub := norm_upperArcFun_sub hs ⟨le_rfl, zero_le_one⟩
      rw [upperArcFun_zero, sub_zero] at hsub
      rw [hsub]
      linarith [Real.sin_le_one (|s - 0| / 2)]
    have h2 : Tendsto (fun m : ℕ ↦ 2 * ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa using hinv_zero.const_mul 2
    filter_upwards [h2.eventually (gt_mem_nhds hε)] with m hm x hx
    rw [dist_eq_norm, id_eq]
    have hsub : x - scalingMap (c m) x = -(((m : ℝ) + 1)⁻¹ • x) := by
      simp [scalingMap, c, add_smul]
    rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc
      ((m : ℝ) + 1)⁻¹ * ‖x‖ ≤ ((m : ℝ) + 1)⁻¹ * 2 :=
        mul_le_mul_of_nonneg_left (hbound x hx) (by positivity)
      _ = 2 * ((m : ℝ) + 1)⁻¹ := mul_comm _ _
      _ < ε := hm
  have hφ_jac : TendstoUniformlyOn (fun m x ↦ ‖jacobianMatrix (scalingMap (c m)) x - 1‖)
      (fun _ ↦ (0 : ℝ)) atTop γ₂.imageSet := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hmat : ∀ m x, jacobianMatrix (scalingMap (c m)) x - 1 =
        ((m : ℝ) + 1)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      intro m x
      have hfderiv : fderiv ℝ (scalingMap (c m)) x = c m • ContinuousLinearMap.id ℝ _ :=
        ((hasFDerivAt_id x).const_smul (c m)).fderiv
      rw [jacobianMatrix_def, hfderiv, ContinuousLinearMap.toLinearMap_smul, map_smul,
        ContinuousLinearMap.coe_id, LinearMap.toMatrix_id, add_smul, one_smul,
        add_sub_cancel_left]
    let C : ℝ := ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖
    have hC : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ * C) atTop (𝓝 0) := by
      simpa using hinv_zero.mul_const C
    filter_upwards [hC.eventually (gt_mem_nhds hε)] with m hm x _
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (norm_nonneg _), hmat m x, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    exact hm
  exact tendsto_varifoldDist_compDiffeo σx σt γ₁ γ₂
    (fun m ↦ scalingMap (c m)) (fun m ↦ scalingMap (c m)⁻¹)
    (fun m ↦ contDiff_scalingMap (c m)) (fun m ↦ contDiff_scalingMap (c m)⁻¹)
    (fun m ↦ scalingMap_inv_left (by positivity)) hφ_pos hφ_jac

/-- `exampleEmbeddedTree.nodeSimilarity σx σt` is a symmetric strictly positive edge weight. -/
theorem isPosEdgeWeight_exampleEmbeddedTree_nodeSimilarity (σx σt : ℝ) :
    exampleEmbeddedTree.T.IsPosEdgeWeight (exampleEmbeddedTree.nodeSimilarity σx σt) :=
  exampleEmbeddedTree.isPosEdgeWeight_nodeSimilarity σx σt

/-- On `exampleEmbeddedTree`, the maximum edge similarity `maxEdgeDelta` is strictly positive. -/
theorem maxEdgeDelta_exampleEmbeddedTree_pos (σx σt : ℝ) :
    0 < exampleEmbeddedTree.maxEdgeDelta σx σt :=
  exampleEmbeddedTree.maxEdgeDelta_pos_of_exists_adj σx σt
    ⟨0, 1, isParent_exampleEmbeddedTree_zero_one.adj⟩

/-- **Lemma 1** instantiated on the sequential circular-arc path $0 < 1 < 2$ of
`exampleEmbeddedTree`. -/
theorem exampleEmbeddedTree_lemma1_zero_one_two {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) :
    (fun p : ℝ × ℝ ↦
        varifoldInner p.1 p.2
          (exampleEmbeddedTree.edgeCurve 0 1)
          (exampleEmbeddedTree.edgeCurve 1 2)) =o[varifoldScaleFilter k₁ k₂]
      (fun p : ℝ × ℝ ↦
        varifoldNormSq p.1 p.2 (exampleEmbeddedTree.edgeCurve 0 1) +
          varifoldNormSq p.1 p.2 (exampleEmbeddedTree.edgeCurve 1 2)) :=
  exampleEmbeddedTree.varifoldInner_adjacent_path_isLittleO
    exampleEmbeddedTree_satisfiesAssumption1
    isSequentialTriple_exampleEmbeddedTree_zero_one_two hk₁

/-- **Lemma 2** instantiated on the tangentially branching circular-arc fork $0 < 1$, $0 < 3$ of
`exampleEmbeddedTree`. -/
theorem exampleEmbeddedTree_lemma2_zero_one_three {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₁₂ : k₁ ≤ k₂) :
    (fun p : ℝ × ℝ ↦
        varifoldInner p.1 p.2
          (exampleEmbeddedTree.edgeCurve 0 1)
          (exampleEmbeddedTree.edgeCurve 0 3)) =o[varifoldScaleFilter k₁ k₂]
      (fun p : ℝ × ℝ ↦
        varifoldNormSq p.1 p.2 (exampleEmbeddedTree.edgeCurve 0 1) +
          varifoldNormSq p.1 p.2 (exampleEmbeddedTree.edgeCurve 0 3)) :=
  exampleEmbeddedTree.varifoldInner_branching_edges_isLittleO
    exampleEmbeddedTree_satisfiesAssumption2
    exampleEmbeddedTree_satisfiesAssumption3
    isBranchingTriple_exampleEmbeddedTree_zero_one_three hk₁ hk₁₂

/-- Unified asymptotic varifold orthogonality for any two distinct parent-child edges of
`exampleEmbeddedTree`. -/
theorem exampleEmbeddedTree_distinct_edges_isLittleO
    {a₁ b₁ a₂ b₂ : Fin 4}
    (h₁ : IsParent exampleEmbeddedTree.isTree exampleEmbeddedTree.r a₁ b₁)
    (h₂ : IsParent exampleEmbeddedTree.isTree exampleEmbeddedTree.r a₂ b₂)
    (hne : (a₁, b₁) ≠ (a₂, b₂)) {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₁₂ : k₁ ≤ k₂) :
    (fun p : ℝ × ℝ ↦
        varifoldInner p.1 p.2
          (exampleEmbeddedTree.edgeCurve a₁ b₁)
          (exampleEmbeddedTree.edgeCurve a₂ b₂)) =o[varifoldScaleFilter k₁ k₂]
      (fun p : ℝ × ℝ ↦
        varifoldNormSq p.1 p.2 (exampleEmbeddedTree.edgeCurve a₁ b₁) +
          varifoldNormSq p.1 p.2 (exampleEmbeddedTree.edgeCurve a₂ b₂)) :=
  exampleEmbeddedTree.varifoldInner_distinct_edges_isLittleO
    exampleEmbeddedTree_satisfiesAssumption1
    exampleEmbeddedTree_satisfiesAssumption2
    exampleEmbeddedTree_satisfiesAssumption3
    h₁ h₂ hne hk₁ hk₁₂

/-- **Proposition 1** instantiated on `exampleEmbeddedTree`. -/
theorem exampleEmbeddedTree_proposition1 (i j : Fin 4) {k₁ k₂ : ℝ}
    (hk₁ : 0 < k₁) (hk₁₂ : k₁ ≤ k₂) :
    (fun p : ℝ × ℝ ↦ exampleEmbeddedTree.nodeSimilarity p.1 p.2 i j)
      ~[varifoldScaleFilter k₁ k₂]
    (fun p : ℝ × ℝ ↦ exampleEmbeddedTree.shortestPathDeltaSum p.1 p.2 i j) :=
  exampleEmbeddedTree.nodeSimilarity_isEquivalent_shortestPathDeltaSum
    exampleEmbeddedTree_satisfiesAssumption1
    exampleEmbeddedTree_satisfiesAssumption2
    exampleEmbeddedTree_satisfiesAssumption3
    i j hk₁ hk₁₂

/-- Quotient limit form of **Proposition 1** instantiated on `exampleEmbeddedTree`. -/
theorem exampleEmbeddedTree_tendsto_nodeSimilarity_div {i j : Fin 4} (hne : i ≠ j)
    {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₁₂ : k₁ ≤ k₂) :
    Tendsto
      (fun p : ℝ × ℝ ↦
        exampleEmbeddedTree.nodeSimilarity p.1 p.2 i j /
          exampleEmbeddedTree.shortestPathDeltaSum p.1 p.2 i j)
      (varifoldScaleFilter k₁ k₂) (𝓝 1) :=
  exampleEmbeddedTree.tendsto_nodeSimilarity_div_shortestPathDeltaSum
    exampleEmbeddedTree_satisfiesAssumption1
    exampleEmbeddedTree_satisfiesAssumption2
    exampleEmbeddedTree_satisfiesAssumption3
    hne hk₁ hk₁₂

/-- **Asymptotic Triangle Inequality** (Equation 12) instantiated on `exampleEmbeddedTree`. -/
theorem exampleEmbeddedTree_triangle_violation_isLittleO (i j k : Fin 4)
    {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₁₂ : k₁ ≤ k₂) :
    (fun p : ℝ × ℝ ↦
        max 0 (exampleEmbeddedTree.nodeSimilarity p.1 p.2 i k -
          (exampleEmbeddedTree.nodeSimilarity p.1 p.2 i j +
            exampleEmbeddedTree.nodeSimilarity p.1 p.2 j k)))
      =o[varifoldScaleFilter k₁ k₂]
    (fun p : ℝ × ℝ ↦ exampleEmbeddedTree.maxEdgeDelta p.1 p.2) :=
  exampleEmbeddedTree.nodeSimilarity_triangle_violation_isLittleO
    exampleEmbeddedTree_satisfiesAssumption1
    exampleEmbeddedTree_satisfiesAssumption2
    exampleEmbeddedTree_satisfiesAssumption3
    i j k hk₁ hk₁₂

/-- **Asymptotic Four-Point Condition** (Equation 13) instantiated on `exampleEmbeddedTree`. -/
theorem exampleEmbeddedTree_four_point_violation_isLittleO (i j k l : Fin 4)
    {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₁₂ : k₁ ≤ k₂) :
    (fun p : ℝ × ℝ ↦
        max 0 (exampleEmbeddedTree.nodeSimilarity p.1 p.2 i k +
          exampleEmbeddedTree.nodeSimilarity p.1 p.2 j l -
          max (exampleEmbeddedTree.nodeSimilarity p.1 p.2 i j +
              exampleEmbeddedTree.nodeSimilarity p.1 p.2 k l)
            (exampleEmbeddedTree.nodeSimilarity p.1 p.2 j k +
              exampleEmbeddedTree.nodeSimilarity p.1 p.2 l i)))
      =o[varifoldScaleFilter k₁ k₂]
    (fun p : ℝ × ℝ ↦ exampleEmbeddedTree.maxEdgeDelta p.1 p.2) :=
  exampleEmbeddedTree.nodeSimilarity_four_point_violation_isLittleO
    exampleEmbeddedTree_satisfiesAssumption1
    exampleEmbeddedTree_satisfiesAssumption2
    exampleEmbeddedTree_satisfiesAssumption3
    i j k l hk₁ hk₁₂

end Papers.arxiv_2507_11313

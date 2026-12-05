module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuliang Bai, Rui Li, Shuang Liu, Xin Lai,
   "Ricci Flow on Weighted Digraphs with Balancing Factor", arXiv:2509.19989v1,
   https://arxiv.org/abs/2509.19989v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_19989.CycleExamples
public import Papers.arxiv_2509_19989.TriangleExamples

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Counterexamples for Audited Source Discrepancies

This module proves formal Lean counterexamples on genuine intended-domain finite strongly connected
loopless digraphs (`nonsymmetricTriangleDigraph`, `cycleThreeDigraph`, and `cycleTwoDigraph`)
for all audited source discrepancies documented in `README.md#formalization-notes`
(`arXiv:2509.19989v1`).

## Main declarations

- `Papers.arxiv_2509_19989.erratum_def31_balancingKernel_support_boundary`
- `Papers.arxiv_2509_19989.erratum_ex62_mu3_general_weight`
- `Papers.arxiv_2509_19989.erratum_case2_degRatio`
- `Papers.arxiv_2509_19989.erratum_case2_avgCurvature`
- `Papers.arxiv_2509_19989.erratum_case3_wasserstein`
- `Papers.arxiv_2509_19989.erratum_case4_wasserstein`
- `Papers.arxiv_2509_19989.erratum_def51_starCoupling`
- `Papers.arxiv_2509_19989.erratum_thm311_negLaplace_swap`
- `Papers.arxiv_2509_19989.erratum_case1_exp_formula`
- `Papers.arxiv_2509_19989.erratum_thm42_exp_bound_missing_t`

## Source correspondence

- `main.tex` (`\label{sec:directed_curvature}`,
  `arXiv:2509.19989v1`).

## Formalization Notes

Formal counterexamples corresponding to the statement and calculation discrepancies documented in
`README.md#formalization-notes`.
-/

public section

open Digraph Filter Finset Function Relation Set TauCeti
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2509_19989

/-! ### 1. Formal Lean Counterexamples for Audited Source Discrepancies -/

section SourceErrataCounterexamples

/-- Counterexample on `cycleThreeDigraph` with unit weights showing that under all standing
assumptions (finite strongly connected loopless digraph, positive edge weights, and balancing
factors in `[0, 1]`), at the boundary values `β ≡ 0` and `β ≡ 1` the support of
`balancingProbKernel` at vertex `0` equals `inNeighbors` and `outNeighbors` respectively, and
therefore differs from the full neighborhood `neighbors`. -/
theorem erratum_def31_balancingKernel_support_boundary :
    let w : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 1
    let β₀ : Fin 3 → ℝ := fun _ ↦ 0
    let β₁ : Fin 3 → ℝ := fun _ ↦ 1
    cycleThreeDigraph.IsStronglyConnected ∧
    cycleThreeDigraph.IsLoopless ∧
    (∀ u v, cycleThreeDigraph.Adj u v → 0 < w u v) ∧
    (∀ z, β₀ z ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ z, β₁ z ∈ Set.Icc (0 : ℝ) 1) ∧
    Function.support (balancingProbKernel cycleThreeDigraph w β₀ 0) =
      (inNeighbors cycleThreeDigraph 0 : Set (Fin 3)) ∧
    Function.support (balancingProbKernel cycleThreeDigraph w β₀ 0) ≠
      (neighbors cycleThreeDigraph 0 : Set (Fin 3)) ∧
    Function.support (balancingProbKernel cycleThreeDigraph w β₁ 0) =
      (outNeighbors cycleThreeDigraph 0 : Set (Fin 3)) ∧
    Function.support (balancingProbKernel cycleThreeDigraph w β₁ 0) ≠
      (neighbors cycleThreeDigraph 0 : Set (Fin 3)) := by
  intro w β₀ β₁
  have hconn := cycleThreeDigraph_isStronglyConnected
  have hloop := cycleThreeDigraph_isLoopless
  have hw : ∀ u v, cycleThreeDigraph.Adj u v → 0 < w u v := fun _ _ _ ↦ zero_lt_one
  have hin_ne := inNeighbors_nonempty_of_isStronglyConnected cycleThreeDigraph hconn 0
  have hout_ne := outNeighbors_nonempty_of_isStronglyConnected cycleThreeDigraph hconn 0
  have hsupp0 := support_balancingProbKernel_zero cycleThreeDigraph hw (β := β₀) (x := 0) rfl hin_ne
  have hsupp1 :=
    support_balancingProbKernel_one cycleThreeDigraph hw (β := β₁) (x := 0) rfl hout_ne
  have hne0 : (inNeighbors cycleThreeDigraph 0 : Set (Fin 3)) ≠
      (neighbors cycleThreeDigraph 0 : Set (Fin 3)) := by
    intro heq
    have hmem : (1 : Fin 3) ∈ (neighbors cycleThreeDigraph 0 : Set (Fin 3)) := by
      rw [Finset.mem_coe, mem_neighbors_iff]
      exact Or.inr (by decide : cycleThreeDigraph.Adj 0 1)
    rw [← heq, Finset.mem_coe, mem_inNeighbors_iff] at hmem
    exact (by decide : ¬ cycleThreeDigraph.Adj 1 0) hmem
  have hne1 : (outNeighbors cycleThreeDigraph 0 : Set (Fin 3)) ≠
      (neighbors cycleThreeDigraph 0 : Set (Fin 3)) := by
    intro heq
    have hmem : (2 : Fin 3) ∈ (neighbors cycleThreeDigraph 0 : Set (Fin 3)) := by
      rw [Finset.mem_coe, mem_neighbors_iff]
      exact Or.inl (by decide : cycleThreeDigraph.Adj 2 0)
    rw [← heq, Finset.mem_coe, mem_outNeighbors_iff] at hmem
    exact (by decide : ¬ cycleThreeDigraph.Adj 0 2) hmem
  exact ⟨hconn, hloop, hw, fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ ↦ ⟨zero_le_one, le_rfl⟩,
    hsupp0, hsupp0 ▸ hne0, hsupp1, hsupp1 ▸ hne1⟩

/-- Counterexample on `nonsymmetricTriangleDigraph` with positive weights `w(e₂) = 2` and
`w(e₁) = w(e₃) = w(e₄) = 1` (`β ≡ 1/2`, `α = 1/2`) showing that `μ₂^α(0)` depends on
`w(e₂) / (w(e₂) + w(e₄))` (`1/3`) rather than `w(e₁) / (w(e₁) + w(e₄))` (`3/8`). -/
theorem erratum_ex62_mu3_general_weight :
    let w : DigraphEdge nonsymmetricTriangleDigraph → ℝ :=
      fun e ↦ if e = ntEdge2 then 2 else 1
    let W := edgeWeightMatrix nonsymmetricTriangleDigraph w
    (∀ e, 0 < w e) ∧
    lazyProbDist nonsymmetricTriangleDigraph W case1Beta 2 (1 / 2) 0 = 1 / 3 ∧
    lazyProbDist nonsymmetricTriangleDigraph W case1Beta 2 (1 / 2) 0 ≠
      (1 - (1 / 2 : ℝ)) * (1 - (1 - case1Beta 2) * w ntEdge1 / (w ntEdge1 + w ntEdge4)) := by
  intro w W
  have hw : ∀ e, 0 < w e := fun e ↦ by dsimp [w]; split_ifs <;> norm_num
  have hmu := (nonsymmetricTriangle_lazyProbDist_general hw case1Beta (1 / 2)).2.2.2.2.2.2.1
  have h12 : ntEdge1 ≠ ntEdge2 := by decide
  have h42 : ntEdge4 ≠ ntEdge2 := by decide
  have heval : lazyProbDist nonsymmetricTriangleDigraph W case1Beta 2 (1 / 2) 0 = 1 / 3 := by
    rw [hmu]; simp [w, h42, case1Beta_apply]; norm_num
  refine ⟨hw, heval, ?_⟩
  rw [heval]; simp [w, h12, h42, case1Beta_apply]; norm_num

/-- Discrepancy between `degRatioBalance` (`outDegree / |inNeighbors ∪ outNeighbors|`) and total
incident-edge degree ratio `(2/3, 1/2, 1/3)` at vertices of `nonsymmetricTriangleDigraph`
incident to the bidirectional pair `(0, 2)` and `(2, 0)`. -/
theorem erratum_case2_degRatio :
    degRatioBalance nonsymmetricTriangleDigraph 0 = 1 ∧
    degRatioBalance nonsymmetricTriangleDigraph 0 ≠ 2 / 3 ∧
    degRatioBalance nonsymmetricTriangleDigraph 2 = 1 / 2 ∧
    degRatioBalance nonsymmetricTriangleDigraph 2 ≠ 1 / 3 := by
  rcases nonsymmetricTriangle_degRatioBalance with ⟨hd0, _, hd2⟩
  exact ⟨hd0, by rw [hd0]; norm_num, hd2, by rw [hd2]; norm_num⟩

/-- Counterexample showing that for `β = (2/3, 1/2, 1/3)` and `σ = 4` on
`nonsymmetricTriangleDigraph`, `sigmaAvgCurvature` is `17/12 ≠ 17/3` (and substituting `17/3`
yields a positive drift on `e₃` whereas `sigmaRicciFlowField` is strictly negative). -/
theorem erratum_case2_avgCurvature :
    sigmaAvgCurvature nonsymmetricTriangleDigraph case2Beta ntUnitDist 4 ntInitWeights ≠ 17 / 3 ∧
    sigmaAvgCurvature nonsymmetricTriangleDigraph case2Beta ntUnitDist 4 ntInitWeights = 17 / 12 ∧
    0 < ntInitWeights ntEdge3 *
      (-edgeCurvature nonsymmetricTriangleDigraph case2Beta ntUnitDist ntInitWeights ntEdge3 +
        17 / 3) ∧
    sigmaRicciFlowField nonsymmetricTriangleDigraph case2Beta ntUnitDist 4
      ntInitWeights ntEdge3 < 0 := by
  rcases case2_sigmaAvgCurvature_and_signs with ⟨havg, _, _, hneg3, _⟩
  have hk3 := case2_curvatures.2.2.2.2.2.2.2.1
  refine ⟨by rw [havg]; norm_num, havg, ?_, hneg3⟩
  rw [hk3, ntInitWeights_apply]; norm_num

/-- Counterexample disproving `W₁(μ₁^α, μ₂^α) = α + (1/5)(1 - α)` for `β ≡ 1/5` and
`α ∈ [1/2, 1)` on `nonsymmetricTriangleDigraph` (the exact distance is `α - (1/5)(1 - α)`). -/
theorem erratum_case3_wasserstein {α : ℝ} (hα : α ∈ Set.Ico (1 / 2 : ℝ) 1) :
    let W₀ := edgeWeightMatrix nonsymmetricTriangleDigraph ntInitWeights
    let μ := lazyProbDist nonsymmetricTriangleDigraph W₀ case3Beta
    probWassersteinDist ntUnitDist (μ 1 α) (μ 2 α) ≠ α + 1 / 5 * (1 - α) := by
  intro W₀ μ
  rw [(case3_wasserstein ⟨hα.1, hα.2.le⟩).2.1]
  linarith [hα.2]

/-- Counterexample disproving `W₁(μ₁^α, μ₂^α) = α - (3/5)(1 - α)` for `β ≡ 4/5` and
`α ∈ [1/2, 1)` on `nonsymmetricTriangleDigraph` (the exact distance is `α + (3/5)(1 - α)`). -/
theorem erratum_case4_wasserstein {α : ℝ} (hα : α ∈ Set.Ico (1 / 2 : ℝ) 1) :
    let W₀ := edgeWeightMatrix nonsymmetricTriangleDigraph ntInitWeights
    let μ := lazyProbDist nonsymmetricTriangleDigraph W₀ case4Beta
    probWassersteinDist ntUnitDist (μ 1 α) (μ 2 α) ≠ α - 3 / 5 * (1 - α) := by
  intro W₀ μ
  rw [(case4_wasserstein ⟨hα.1, hα.2.le⟩).2.1]
  linarith [hα.2]

private lemma sInf_image_gradOneLip_const {V : Type*} (d : V → V → ℝ) [IsDirectedMetric d]
    {x y : V} (hxy : x ≠ y) (g : (V → ℝ) → ℝ) (c : ℝ)
    (hg : ∀ f ∈ gradOneLip d x y, g f = c) :
    sInf (g '' gradOneLip d x y) = c := by
  have himg : g '' gradOneLip d x y = {c} := by
    ext r; simp only [Set.mem_image, Set.mem_singleton_iff]; constructor
    · rintro ⟨f, hf, rfl⟩; exact hg f hf
    · rintro rfl
      obtain ⟨f₀, hf₀⟩ := nonempty_gradOneLipBase d hxy
      exact ⟨f₀, ((mem_gradOneLipBase_iff d x y f₀).1 hf₀).1,
        hg f₀ ((mem_gradOneLipBase_iff d x y f₀).1 hf₀).1⟩
  rw [himg, csInf_singleton]

/-- Counterexample disproving the literal column-sum index in the $*$-coupling definition on
`cycleTwoDigraph` with unit weights and `β ≡ 1/2` (`0 ≠ 2`). -/
theorem erratum_def51_starCoupling :
    let w : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let β : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let d := directedDistance cycleTwoDigraph (fun _ _ ↦ (1 : ℝ))
    literalStarCurvature cycleTwoDigraph w β d 0 1 = 0 ∧
    llyCurvature cycleTwoDigraph w β d 0 1 = 2 ∧
    literalStarCurvature cycleTwoDigraph w β d 0 1 ≠
      llyCurvature cycleTwoDigraph w β d 0 1 := by
  intro w β d
  have hlit := literalStarCurvature_eq_zero cycleTwoDigraph cycleTwoDigraph_isStronglyConnected
    cycleTwoDigraph_isLoopless (fun _ _ _ ↦ zero_lt_one) β d (by decide : (0 : Fin 2) ≠ 1)
  have hlly : llyCurvature cycleTwoDigraph w β d 0 1 = 2 :=
    cycleTwo_llyCurvature (fun _ _ _ ↦ rfl) zero_lt_one
      ⟨by norm_num, by norm_num⟩ (by decide : (0 : Fin 2) ≠ 1)
  exact ⟨hlit, hlly, by rw [hlit, hlly]; norm_num⟩

/-- Counterexample on `cycleThreeDigraph` with unit weights and `β ≡ 1/2` disproving the swapped
gradient orientation `inf_{f ∈ ℱ_{01}} ∇_{10} Δ f` (`3/4 ≠ 3/2 = κ(0, 1)`). -/
theorem erratum_thm311_negLaplace_swap :
    let w : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 1
    let β : Fin 3 → ℝ := fun _ ↦ 1 / 2
    let d := directedDistance cycleThreeDigraph (fun _ _ ↦ (1 : ℝ))
    sInf ((fun f : Fin 3 → ℝ ↦
      directedGradient d (negLaplaceOp cycleThreeDigraph w β f) 1 0) '' gradOneLip d 0 1) =
        3 / 4 ∧
    llyCurvature cycleThreeDigraph w β d 0 1 = 3 / 2 ∧
    sInf ((fun f : Fin 3 → ℝ ↦
      directedGradient d (negLaplaceOp cycleThreeDigraph w β f) 1 0) '' gradOneLip d 0 1) ≠
      llyCurvature cycleThreeDigraph w β d 0 1 := by
  intro w β d
  have hd_met : IsDirectedMetric d :=
    isDirectedMetric_directedDistance cycleThreeDigraph cycleThreeDigraph_isStronglyConnected
      (fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ zero_lt_one)
  have hd01 : d 0 1 = 1 := by dsimp [d]; rw [cycleThree_directedDistance]; norm_num
  have hd10 : d 1 0 = 2 := by dsimp [d]; rw [cycleThree_directedDistance]; norm_num
  have hlly : llyCurvature cycleThreeDigraph w β d 0 1 = 3 / 2 :=
    (cycleThree_llyCurvature_cases (w := w) (fun _ _ _ ↦ rfl) zero_lt_one).2.1.1
  have hker := cycleDigraph_balancingProbKernel_const (n := 3) (w := w)
    (fun _ _ _ ↦ rfl) one_ne_zero (1 / 2)
  have hsInf :
      sInf ((fun f : Fin 3 → ℝ ↦
        directedGradient d (negLaplaceOp cycleThreeDigraph w β f) 1 0) '' gradOneLip d 0 1) =
        3 / 4 := by
    refine sInf_image_gradOneLip_const d (by decide : (0 : Fin 3) ≠ 1) _ (3 / 4) fun f hf ↦ ?_
    have hgrad := ((mem_gradOneLip_iff d 0 1 f).1 hf).2
    rw [directedGradient_eq, hd01, div_one] at hgrad
    have hL0 : laplaceOp cycleThreeDigraph w β f 0 = f 0 - (1 / 2 * f 1 + 1 / 2 * f 2) := by
      rw [laplaceOp_def, Fin.sum_univ_three]
      dsimp [β]
      rw [hker 0 0, hker 0 1, hker 0 2]
      simp only [show ((0 : Fin 3) + 1) = 1 from by decide,
        show ((0 : Fin 3) - 1) = 2 from by decide, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      ring
    have hL1 : laplaceOp cycleThreeDigraph w β f 1 = f 1 - (1 / 2 * f 0 + 1 / 2 * f 2) := by
      rw [laplaceOp_def, Fin.sum_univ_three]
      dsimp [β]
      rw [hker 1 0, hker 1 1, hker 1 2]
      simp only [show ((1 : Fin 3) + 1) = 2 from by decide,
        show ((1 : Fin 3) - 1) = 0 from by decide, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      ring
    rw [directedGradient_eq, negLaplaceOp_eq_neg_laplaceOp,
      negLaplaceOp_eq_neg_laplaceOp, hd10, hL0, hL1]
    linarith
  exact ⟨hsInf, hlly, by rw [hsInf, hlly]; norm_num⟩

end SourceErrataCounterexamples

/-! ### 2. Dynamic Ricci Flow Curvature Bounds and Exponential Counterexamples -/

section DynamicFlowCounterexamples

private lemma csInf_image_le {α : Type*} {s : Set α} {g : α → ℝ} {b : ℝ}
    (hb : ∀ f ∈ s, b ≤ g f) {f₀ : α} (hf₀ : f₀ ∈ s) : sInf (g '' s) ≤ g f₀ :=
  csInf_le ⟨b, by rintro _ ⟨f, hf, rfl⟩; exact hb f hf⟩ ⟨f₀, hf₀, rfl⟩

private lemma nt_grad_laplace_case1 (u : DigraphEdge nonsymmetricTriangleDigraph → ℝ)
    (hu : ∀ e, 0 < u e) (f : Fin 3 → ℝ) :
    let W := edgeWeightMatrix nonsymmetricTriangleDigraph u
    let a := u ntEdge1 / (u ntEdge1 + u ntEdge4)
    let b := u ntEdge2 / (u ntEdge2 + u ntEdge4)
    directedGradient ntUnitDist (laplaceOp nonsymmetricTriangleDigraph W case1Beta f) 0 1 =
      (1 + a / 2) * f 1 - (3 / 2) * f 0 + ((1 - a) / 2) * f 2 ∧
    directedGradient ntUnitDist (laplaceOp nonsymmetricTriangleDigraph W case1Beta f) 1 2 =
      (3 / 2) * f 2 - (1 + b / 2) * f 1 + ((b - 1) / 2) * f 0 ∧
    directedGradient ntUnitDist (laplaceOp nonsymmetricTriangleDigraph W case1Beta f) 2 0 =
      (2 - b / 2) * f 0 - (2 - a / 2) * f 2 + ((b - a) / 2) * f 1 ∧
    directedGradient ntUnitDist (laplaceOp nonsymmetricTriangleDigraph W case1Beta f) 0 2 =
      (2 - a / 2) * f 2 - (2 - b / 2) * f 0 + ((a - b) / 2) * f 1 := by
  intro W a b
  rcases nonsymmetricTriangle_balancingProbKernel_general hu case1Beta with
    ⟨hk00, hk01, hk02, hk10, hk11, hk12, hk20, hk21, hk22⟩
  simp only [case1Beta_apply] at hk00 hk01 hk02 hk10 hk11 hk12 hk20 hk21 hk22
  have hL0 : laplaceOp nonsymmetricTriangleDigraph W case1Beta f 0 =
      f 0 - ((a / 2) * f 1 + (1 - a / 2) * f 2) := by
    rw [laplaceOp_def, Fin.sum_univ_three, hk00, hk01, hk02]; dsimp [a]; ring
  have hL1 : laplaceOp nonsymmetricTriangleDigraph W case1Beta f 1 =
      f 1 - ((1 / 2) * f 0 + (1 / 2) * f 2) := by
    rw [laplaceOp_def, Fin.sum_univ_three, hk10, hk11, hk12]; ring
  have hL2 : laplaceOp nonsymmetricTriangleDigraph W case1Beta f 2 =
      f 2 - ((1 - b / 2) * f 0 + (b / 2) * f 1) := by
    rw [laplaceOp_def, Fin.sum_univ_three, hk20, hk21, hk22]; dsimp [b]; ring
  rcases nonsymmetricTriangle_directedDistance with ⟨_, hd01, hd02, _, _, hd12, hd20, _, _⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [directedGradient_eq]
  · rw [hd01, div_one, hL1, hL0]; ring
  · rw [hd12, div_one, hL2, hL1]; ring
  · rw [hd20, div_one, hL0, hL2]; ring
  · rw [hd02, div_one, hL2, hL0]; ring

private lemma nt_gradOneLipBase_bounds {x y : Fin 3} (hd : ntUnitDist x y = 1)
    {f : Fin 3 → ℝ} (hf : f ∈ gradOneLipBase ntUnitDist x y) :
    f x = 0 ∧ f y = 1 ∧ ∀ u v, f v - f u ≤ ntUnitDist u v := by
  have hgrad := hf.1.2
  rw [directedGradient_eq, hd, div_one, hf.2, sub_zero] at hgrad
  exact ⟨hf.2, hgrad, fun u v ↦ by simpa using (mem_lipOne_iff ntUnitDist f).1 hf.1.1 u v⟩

private lemma nt_edgeCurvature_eq_sInf (u : DigraphEdge nonsymmetricTriangleDigraph → ℝ)
    (hu : ∀ e, 0 < u e) (e : DigraphEdge nonsymmetricTriangleDigraph) :
    edgeCurvature nonsymmetricTriangleDigraph case1Beta ntUnitDist u e =
      sInf ((fun f : Fin 3 → ℝ ↦ directedGradient ntUnitDist
        (laplaceOp nonsymmetricTriangleDigraph
          (edgeWeightMatrix nonsymmetricTriangleDigraph u) case1Beta f)
        e.1.1 e.1.2) '' gradOneLipBase ntUnitDist e.1.1 e.1.2) := by
  have hconn := nonsymmetricTriangleDigraph_isStronglyConnected
  have hwpos : ∀ x y, nonsymmetricTriangleDigraph.Adj x y →
      0 < edgeWeightMatrix nonsymmetricTriangleDigraph u x y := fun x y hxy ↦ by
    rw [edgeWeightMatrix_adj _ _ hxy]; exact hu ⟨(x, y), hxy⟩
  have hP_nonneg : ∀ z x, 0 ≤ balancingProbKernel nonsymmetricTriangleDigraph
      (edgeWeightMatrix nonsymmetricTriangleDigraph u) case1Beta z x := fun z x ↦
    balancingProbKernel_nonneg _ (fun x' y' hxy ↦ (hwpos x' y' hxy).le) (case1Beta_mem_Icc z) x
  have hP_sum : ∀ z, ∑ x : Fin 3, balancingProbKernel nonsymmetricTriangleDigraph
      (edgeWeightMatrix nonsymmetricTriangleDigraph u) case1Beta z x = 1 :=
    fun z ↦ sum_balancingProbKernel_eq_one _ hconn hwpos case1Beta z
  rw [edgeCurvature_def, llyCurvature_eq_sInf_base nonsymmetricTriangleDigraph _ case1Beta
    ntUnitDist (DigraphEdge.ne_of_isLoopless nonsymmetricTriangleDigraph_isLoopless e)
    hP_nonneg hP_sum]

private lemma nt_case1_curvature_bounds (u : DigraphEdge nonsymmetricTriangleDigraph → ℝ)
    (hu : ∀ e, 0 < u e) :
    let a := u ntEdge1 / (u ntEdge1 + u ntEdge4)
    let b := u ntEdge2 / (u ntEdge2 + u ntEdge4)
    edgeCurvature nonsymmetricTriangleDigraph case1Beta ntUnitDist u ntEdge1 = 1 / 2 + a ∧
    edgeCurvature nonsymmetricTriangleDigraph case1Beta ntUnitDist u ntEdge2 = 1 / 2 + b ∧
    2 - a - b ≤ edgeCurvature nonsymmetricTriangleDigraph case1Beta ntUnitDist u ntEdge3 ∧
    edgeCurvature nonsymmetricTriangleDigraph case1Beta ntUnitDist u ntEdge3 ≤ 2 ∧
    2 - a / 2 - b / 2 ≤ edgeCurvature nonsymmetricTriangleDigraph case1Beta ntUnitDist u ntEdge4 ∧
    edgeCurvature nonsymmetricTriangleDigraph case1Beta ntUnitDist u ntEdge4 ≤ 2 := by
  intro a b
  have ha_pos : 0 < a := div_pos (hu ntEdge1) (add_pos (hu ntEdge1) (hu ntEdge4))
  have ha_lt : a < 1 := (div_lt_one (add_pos (hu ntEdge1) (hu ntEdge4))).2
    (lt_add_of_pos_right _ (hu ntEdge4))
  have hb_pos : 0 < b := div_pos (hu ntEdge2) (add_pos (hu ntEdge2) (hu ntEdge4))
  have hb_lt : b < 1 := (div_lt_one (add_pos (hu ntEdge2) (hu ntEdge4))).2
    (lt_add_of_pos_right _ (hu ntEdge4))
  have hmin : ∀ {c lo hi z : ℝ}, lo ≤ z → z ≤ hi →
      (if 0 ≤ c then c * lo else c * hi) ≤ c * z := fun {c lo hi z} hlo hhi ↦ by
    split_ifs with hc
    · exact mul_le_mul_of_nonneg_left hlo hc
    · exact mul_le_mul_of_nonpos_left hhi (le_of_not_ge hc)
  have mkBase : ∀ {x y : Fin 3} (f₀ : Fin 3 → ℝ), ntUnitDist x y = 1 →
      (f₀ 1 - f₀ 0 ≤ 1 ∧ f₀ 2 - f₀ 1 ≤ 1 ∧ f₀ 0 - f₀ 2 ≤ 1 ∧
        f₀ 2 - f₀ 0 ≤ 1 ∧ f₀ 0 - f₀ 1 ≤ 2 ∧ f₀ 1 - f₀ 2 ≤ 2) →
      f₀ y - f₀ x = 1 → f₀ x = 0 → f₀ ∈ gradOneLipBase ntUnitDist x y :=
    fun f₀ hd hlip hdiff hbase ↦ ⟨⟨(mem_lipOne_iff ntUnitDist f₀).2
      (nt_directedLipschitz_of_bounds f₀ hlip),
      by rw [directedGradient_eq, hd, div_one]; exact hdiff⟩, hbase⟩
  rcases nonsymmetricTriangle_directedDistance with ⟨_, hd01, hd02, _, _, hd12, hd20, _, _⟩
  have h1_ge : ∀ f ∈ gradOneLipBase ntUnitDist 0 1, 1 / 2 + a ≤
      directedGradient ntUnitDist (laplaceOp nonsymmetricTriangleDigraph
        (edgeWeightMatrix nonsymmetricTriangleDigraph u) case1Beta f) 0 1 := fun f hf ↦ by
    rcases nt_gradOneLipBase_bounds hd01 hf with ⟨hf0, hf1, hlip⟩
    have hf2 : -1 ≤ f 2 := by have := hlip 2 0; rw [hd20] at this; linarith
    have hdg : directedGradient ntUnitDist (laplaceOp nonsymmetricTriangleDigraph
        (edgeWeightMatrix nonsymmetricTriangleDigraph u) case1Beta f) 0 1 =
        (1 + a / 2) * f 1 - (3 / 2) * f 0 + ((1 - a) / 2) * f 2 :=
      (nt_grad_laplace_case1 u hu f).1
    have hterm : ((1 - a) / 2) * (-1) ≤ ((1 - a) / 2) * f 2 :=
      mul_le_mul_of_nonneg_left hf2 (by linarith)
    rw [hf0, hf1] at hdg; linarith
  have hk1 :
      edgeCurvature nonsymmetricTriangleDigraph case1Beta ntUnitDist u ntEdge1 = 1 / 2 + a := by
    rw [nt_edgeCurvature_eq_sInf u hu ntEdge1, ntEdge1_fst, ntEdge1_snd]
    refine le_antisymm ?_ (le_csInf (Set.Nonempty.image _
      (nonempty_gradOneLipBase ntUnitDist (by decide))) fun r ⟨f, hf, hr⟩ ↦ hr ▸ h1_ge f hf)
    have hf₁ := mkBase (ntPotential 0 1 (-1)) hd01 (by norm_num) (by norm_num) (by norm_num)
    have hle := csInf_image_le h1_ge hf₁
    have hdg : directedGradient ntUnitDist (laplaceOp nonsymmetricTriangleDigraph
        (edgeWeightMatrix nonsymmetricTriangleDigraph u) case1Beta (ntPotential 0 1 (-1))) 0 1 =
        (1 + a / 2) * ntPotential 0 1 (-1) 1 - (3 / 2) * ntPotential 0 1 (-1) 0 +
        ((1 - a) / 2) * ntPotential 0 1 (-1) 2 := (nt_grad_laplace_case1 u hu _).1
    simp only [ntPotential_zero, ntPotential_one, ntPotential_two] at hdg
    linarith
  have h2_ge : ∀ f ∈ gradOneLipBase ntUnitDist 1 2, 1 / 2 + b ≤
      directedGradient ntUnitDist (laplaceOp nonsymmetricTriangleDigraph
        (edgeWeightMatrix nonsymmetricTriangleDigraph u) case1Beta f) 1 2 := fun f hf ↦ by
    rcases nt_gradOneLipBase_bounds hd12 hf with ⟨hf1, hf2, hlip⟩
    have hf0 : f 0 ≤ 2 := by have := hlip 2 0; rw [hd20] at this; linarith
    have hdg : directedGradient ntUnitDist (laplaceOp nonsymmetricTriangleDigraph
        (edgeWeightMatrix nonsymmetricTriangleDigraph u) case1Beta f) 1 2 =
        (3 / 2) * f 2 - (1 + b / 2) * f 1 + ((b - 1) / 2) * f 0 :=
      (nt_grad_laplace_case1 u hu f).2.1
    have hterm : ((b - 1) / 2) * 2 ≤ ((b - 1) / 2) * f 0 :=
      mul_le_mul_of_nonpos_left hf0 (by linarith)
    rw [hf1, hf2] at hdg; linarith
  have hk2 :
      edgeCurvature nonsymmetricTriangleDigraph case1Beta ntUnitDist u ntEdge2 = 1 / 2 + b := by
    rw [nt_edgeCurvature_eq_sInf u hu ntEdge2, ntEdge2_fst, ntEdge2_snd]
    refine le_antisymm ?_ (le_csInf (Set.Nonempty.image _
      (nonempty_gradOneLipBase ntUnitDist (by decide))) fun r ⟨f, hf, hr⟩ ↦ hr ▸ h2_ge f hf)
    have hf₂ := mkBase (ntPotential 2 0 1) hd12 (by norm_num) (by norm_num) (by norm_num)
    have hle := csInf_image_le h2_ge hf₂
    have hdg : directedGradient ntUnitDist (laplaceOp nonsymmetricTriangleDigraph
        (edgeWeightMatrix nonsymmetricTriangleDigraph u) case1Beta (ntPotential 2 0 1)) 1 2 =
        (3 / 2) * ntPotential 2 0 1 2 - (1 + b / 2) * ntPotential 2 0 1 1 +
        ((b - 1) / 2) * ntPotential 2 0 1 0 := (nt_grad_laplace_case1 u hu _).2.1
    simp only [ntPotential_zero, ntPotential_one, ntPotential_two] at hdg
    linarith
  have h3_ge : ∀ f ∈ gradOneLipBase ntUnitDist 2 0, 2 - a - b ≤
      directedGradient ntUnitDist (laplaceOp nonsymmetricTriangleDigraph
        (edgeWeightMatrix nonsymmetricTriangleDigraph u) case1Beta f) 2 0 := fun f hf ↦ by
    rcases nt_gradOneLipBase_bounds hd20 hf with ⟨hf2, hf0, hlip⟩
    have hf1_hi : f 1 ≤ 2 := by have := hlip 0 1; rw [hd01] at this; linarith
    have hf1_lo : -1 ≤ f 1 := by have := hlip 1 2; rw [hd12] at this; linarith
    have hdg : directedGradient ntUnitDist (laplaceOp nonsymmetricTriangleDigraph
        (edgeWeightMatrix nonsymmetricTriangleDigraph u) case1Beta f) 2 0 =
        (2 - b / 2) * f 0 - (2 - a / 2) * f 2 + ((b - a) / 2) * f 1 :=
      (nt_grad_laplace_case1 u hu f).2.2.1
    have hterm := hmin (c := (b - a) / 2) hf1_lo hf1_hi
    rw [hf0, hf2] at hdg; split_ifs at hterm <;> linarith
  have hk3_le : edgeCurvature nonsymmetricTriangleDigraph case1Beta ntUnitDist u ntEdge3 ≤ 2 := by
    rw [nt_edgeCurvature_eq_sInf u hu ntEdge3, ntEdge3_fst, ntEdge3_snd]
    have hf₃ := mkBase (ntPotential 1 0 0) hd20 (by norm_num) (by norm_num) (by norm_num)
    have hle := csInf_image_le h3_ge hf₃
    have hdg : directedGradient ntUnitDist (laplaceOp nonsymmetricTriangleDigraph
        (edgeWeightMatrix nonsymmetricTriangleDigraph u) case1Beta (ntPotential 1 0 0)) 2 0 =
        (2 - b / 2) * ntPotential 1 0 0 0 - (2 - a / 2) * ntPotential 1 0 0 2 +
        ((b - a) / 2) * ntPotential 1 0 0 1 := (nt_grad_laplace_case1 u hu _).2.2.1
    simp only [ntPotential_zero, ntPotential_one, ntPotential_two] at hdg
    linarith
  have h4_ge : ∀ f ∈ gradOneLipBase ntUnitDist 0 2, 2 - a / 2 - b / 2 ≤
      directedGradient ntUnitDist (laplaceOp nonsymmetricTriangleDigraph
        (edgeWeightMatrix nonsymmetricTriangleDigraph u) case1Beta f) 0 2 := fun f hf ↦ by
    rcases nt_gradOneLipBase_bounds hd02 hf with ⟨hf0, hf2, hlip⟩
    have hf1_hi : f 1 ≤ 1 := by have := hlip 0 1; rw [hd01] at this; linarith
    have hf1_lo : 0 ≤ f 1 := by have := hlip 1 2; rw [hd12] at this; linarith
    have hdg : directedGradient ntUnitDist (laplaceOp nonsymmetricTriangleDigraph
        (edgeWeightMatrix nonsymmetricTriangleDigraph u) case1Beta f) 0 2 =
        (2 - a / 2) * f 2 - (2 - b / 2) * f 0 + ((a - b) / 2) * f 1 :=
      (nt_grad_laplace_case1 u hu f).2.2.2
    have hterm := hmin (c := (a - b) / 2) hf1_lo hf1_hi
    rw [hf0, hf2] at hdg; split_ifs at hterm <;> linarith
  have hk4_le : edgeCurvature nonsymmetricTriangleDigraph case1Beta ntUnitDist u ntEdge4 ≤ 2 := by
    rw [nt_edgeCurvature_eq_sInf u hu ntEdge4, ntEdge4_fst, ntEdge4_snd]
    have hf₄ := mkBase (ntPotential 0 0 1) hd02 (by norm_num) (by norm_num) (by norm_num)
    have hle := csInf_image_le h4_ge hf₄
    have hdg : directedGradient ntUnitDist (laplaceOp nonsymmetricTriangleDigraph
        (edgeWeightMatrix nonsymmetricTriangleDigraph u) case1Beta (ntPotential 0 0 1)) 0 2 =
        (2 - a / 2) * ntPotential 0 0 1 2 - (2 - b / 2) * ntPotential 0 0 1 0 +
        ((a - b) / 2) * ntPotential 0 0 1 1 := (nt_grad_laplace_case1 u hu _).2.2.2
    simp only [ntPotential_zero, ntPotential_one, ntPotential_two] at hdg
    linarith
  exact ⟨hk1, hk2,
    by rw [nt_edgeCurvature_eq_sInf u hu ntEdge3, ntEdge3_fst, ntEdge3_snd]
       exact le_csInf (Set.Nonempty.image _ (nonempty_gradOneLipBase ntUnitDist (by decide)))
         fun r ⟨f, hf, hr⟩ ↦ hr ▸ h3_ge f hf,
    hk3_le,
    by rw [nt_edgeCurvature_eq_sInf u hu ntEdge4, ntEdge4_fst, ntEdge4_snd]
       exact le_csInf (Set.Nonempty.image _ (nonempty_gradOneLipBase ntUnitDist (by decide)))
         fun r ⟨f, hf, hr⟩ ↦ hr ▸ h4_ge f hf,
    hk4_le⟩

private lemma nt_case1_crude_bounds (u : DigraphEdge nonsymmetricTriangleDigraph → ℝ)
    (hu : ∀ e, 0 < u e) (hvol : graphVolume nonsymmetricTriangleDigraph u = 1) :
    (∀ e, 0 ≤ edgeCurvature nonsymmetricTriangleDigraph case1Beta ntUnitDist u e ∧
      edgeCurvature nonsymmetricTriangleDigraph case1Beta ntUnitDist u e ≤ 2) ∧
    (0 ≤ avgCurvature nonsymmetricTriangleDigraph case1Beta ntUnitDist u ∧
      avgCurvature nonsymmetricTriangleDigraph case1Beta ntUnitDist u ≤ 2) := by
  rcases nt_case1_curvature_bounds u hu with ⟨hk1, hk2, hk3_ge, hk3_le, hk4_ge, hk4_le⟩
  have ha0 : 0 < u ntEdge1 / (u ntEdge1 + u ntEdge4) :=
    div_pos (hu ntEdge1) (add_pos (hu ntEdge1) (hu ntEdge4))
  have ha1 : u ntEdge1 / (u ntEdge1 + u ntEdge4) < 1 :=
    (div_lt_one (add_pos (hu ntEdge1) (hu ntEdge4))).2 (lt_add_of_pos_right _ (hu ntEdge4))
  have hb0 : 0 < u ntEdge2 / (u ntEdge2 + u ntEdge4) :=
    div_pos (hu ntEdge2) (add_pos (hu ntEdge2) (hu ntEdge4))
  have hb1 : u ntEdge2 / (u ntEdge2 + u ntEdge4) < 1 :=
    (div_lt_one (add_pos (hu ntEdge2) (hu ntEdge4))).2 (lt_add_of_pos_right _ (hu ntEdge4))
  have hcurv : ∀ e, 0 ≤ edgeCurvature nonsymmetricTriangleDigraph case1Beta ntUnitDist u e ∧
      edgeCurvature nonsymmetricTriangleDigraph case1Beta ntUnitDist u e ≤ 2 := fun e ↦ by
    rcases eq_ntEdge e with rfl | rfl | rfl | rfl
    · rw [hk1]; exact ⟨by linarith, by linarith⟩
    · rw [hk2]; exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, hk3_le⟩
    · exact ⟨by linarith, hk4_le⟩
  rw [avgCurvature_def]
  refine ⟨hcurv, Finset.sum_nonneg fun e _ ↦ mul_nonneg (hcurv e).1 (hu e).le, ?_⟩
  calc ∑ e : DigraphEdge nonsymmetricTriangleDigraph,
        edgeCurvature nonsymmetricTriangleDigraph case1Beta ntUnitDist u e * u e
      ≤ ∑ e : DigraphEdge nonsymmetricTriangleDigraph, 2 * u e :=
        Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_right (hcurv e).2 (hu e).le
    _ = 2 := by rw [← Finset.mul_sum, ← graphVolume_def, hvol, mul_one]

/-- Counterexample showing that freezing curvatures at `t = 0` in `w_e(0) exp(-t (κ_e - κ̄_σ))`
on `nonsymmetricTriangleDigraph` (`β ≡ 1/2`, `σ = 4`, `w₀ ≡ 1`) violates total volume conservation,
makes `edgeCurvature` strictly exceed `1` on `e₁` for `t > 0`, and fails to solve the
`σ`-normalized Ricci flow ODE. -/
theorem erratum_case1_exp_formula :
    let wFrozen : ℝ → DigraphEdge nonsymmetricTriangleDigraph → ℝ := fun t e ↦
      ntInitWeights e * Real.exp (-t *
        (edgeCurvature nonsymmetricTriangleDigraph case1Beta ntUnitDist ntInitWeights e -
          sigmaAvgCurvature nonsymmetricTriangleDigraph case1Beta ntUnitDist 4 ntInitWeights))
    (¬ IsSigmaRicciFlowSolution nonsymmetricTriangleDigraph case1Beta ntUnitDist 4
      ntInitWeights wFrozen) ∧
    (∀ t : ℝ, 0 < t →
      1 < edgeCurvature nonsymmetricTriangleDigraph case1Beta ntUnitDist (wFrozen t) ntEdge1) := by
  intro wFrozen
  rcases case1_curvatures with ⟨_, _, _, _, _, hk1, hk2, hk3, hk4⟩
  have havg := case1_sigmaAvgCurvature_and_signs.1
  refine ⟨fun hsol ↦ ?_, fun t ht ↦ ?_⟩
  · have hvol := graphVolume_eq_sigma_of_isSigmaRicciFlowSolution nonsymmetricTriangleDigraph
      case1Beta ntUnitDist nonsymmetricTriangleDigraph_isStronglyConnected
      nonsymmetricTriangleDigraph_isLoopless case1Beta_mem_Icc (by norm_num : (4 : ℝ) ≠ 0)
      graphVolume_ntInitWeights hsol (8 / 3) (by norm_num)
    have hvol_eval : graphVolume nonsymmetricTriangleDigraph (wFrozen (8 / 3)) =
        2 * (Real.exp 1 + Real.exp (-1)) := by
      rw [graphVolume_def, sum_digraphEdge_nonsymmetricTriangle]
      simp only [wFrozen, ntInitWeights_apply, hk1, hk2, hk3, hk4, havg]; norm_num; ring
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexpm1 : 0 < Real.exp (-1 : ℝ) := Real.exp_pos (-1)
    linarith
  · have hwpos : ∀ e, 0 < wFrozen t e := fun e ↦ by
      dsimp [wFrozen]; rw [ntInitWeights_apply]; positivity
    have hcurv := (nt_case1_curvature_bounds (wFrozen t) hwpos).1
    have hw1_eval : wFrozen t ntEdge1 = Real.exp (3 / 8 * t) := by
      dsimp [wFrozen]; rw [ntInitWeights_apply, hk1, havg]; norm_num; ring
    have hw4_eval : wFrozen t ntEdge4 = Real.exp (-3 / 8 * t) := by
      dsimp [wFrozen]; rw [ntInitWeights_apply, hk4, havg]; norm_num; ring
    have hlt_w : wFrozen t ntEdge4 < wFrozen t ntEdge1 := by
      rw [hw1_eval, hw4_eval, Real.exp_lt_exp]; linarith
    have hhalf : 1 / 2 < wFrozen t ntEdge1 / (wFrozen t ntEdge1 + wFrozen t ntEdge4) := by
      rw [div_lt_div_iff₀ zero_lt_two (add_pos (hwpos ntEdge1) (hwpos ntEdge4))]; linarith
    linarith

private lemma mul_exp_le_on_Icc {g g' : ℝ → ℝ} (T c : ℝ) (hT : 0 ≤ T)
    (hg : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g (g' t) (Set.Ici 0) t)
    (hge : ∀ t ∈ Set.Icc (0 : ℝ) T, c * g t ≤ g' t) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, g 0 * Real.exp (c * t) ≤ g t := by
  let h : ℝ → ℝ := fun t ↦ g t * Real.exp (-c * t)
  have hh_cont : ContinuousOn h (Set.Icc 0 T) :=
    (HasDerivWithinAt.continuousOn hg).mono Icc_subset_Ici_self |>.mul
      ((continuous_const.mul continuous_id).rexp.continuousOn)
  have hh_deriv : ∀ t ∈ interior (Set.Icc (0 : ℝ) T),
      HasDerivWithinAt h ((g' t - c * g t) * Real.exp (-c * t)) (interior (Set.Icc 0 T)) t := by
    intro t ht; rw [interior_Icc] at ht
    have hg_t : HasDerivWithinAt g (g' t) (interior (Set.Icc 0 T)) t :=
      (hg t ht.1.le).mono (interior_subset.trans Icc_subset_Ici_self)
    have hexp_t : HasDerivWithinAt (fun τ ↦ Real.exp (-c * τ))
        (-c * Real.exp (-c * t)) (interior (Set.Icc 0 T)) t := by
      have hd : HasDerivAt (fun τ ↦ Real.exp (-c * τ)) (Real.exp (-c * t) * (-c)) t := by
        simpa using ((hasDerivAt_id t).const_mul (-c)).exp
      simpa [mul_comm] using hd.hasDerivWithinAt
    convert hg_t.mul hexp_t using 1; ring
  have hmono : MonotoneOn h (Set.Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hh_cont hh_deriv fun t ht ↦
      mul_nonneg (sub_nonneg.2 (hge t (interior_subset ht))) (Real.exp_pos _).le
  intro t ht
  have hle0 : h 0 ≤ h t := hmono (left_mem_Icc.2 hT) ht ht.1
  dsimp [h] at hle0; rw [mul_zero, Real.exp_zero, mul_one] at hle0
  calc g 0 * Real.exp (c * t) ≤ g t * Real.exp (-c * t) * Real.exp (c * t) :=
        mul_le_mul_of_nonneg_right hle0 (Real.exp_pos _).le
    _ = g t := by
        rw [mul_assoc, ← Real.exp_add, show -c * t + c * t = 0 by ring, Real.exp_zero, mul_one]

private lemma le_mul_exp_on_Icc {g g' : ℝ → ℝ} (T c : ℝ) (hT : 0 ≤ T)
    (hg : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g (g' t) (Set.Ici 0) t)
    (hle : ∀ t ∈ Set.Icc (0 : ℝ) T, g' t ≤ c * g t) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, g t ≤ g 0 * Real.exp (c * t) := by
  have hbound := mul_exp_le_on_Icc T c hT (fun t ht ↦ (hg t ht).neg)
    fun t ht ↦ by calc c * (-g t) = -(c * g t) := by ring
      _ ≤ -g' t := neg_le_neg (hle t ht)
  intro t ht
  have h0 : (-g 0) * Real.exp (c * t) ≤ -g t := hbound t ht
  linarith

/-- Counterexample on `nonsymmetricTriangleDigraph` (`β ≡ 1/2`, `4 d_max / d_min = 8`) showing
that for small initial weights on `e₁, e₂`, the unique global solution of the unit-normalized
continuous Ricci flow satisfies `w 20 e₁ > w₀ e₁ * exp 8`. -/
theorem erratum_thm42_exp_bound_missing_t :
    let w₀ : DigraphEdge nonsymmetricTriangleDigraph → ℝ := fun e ↦
      if e = ntEdge1 ∨ e = ntEdge2 then (1 / 2) * Real.exp (-400)
      else 1 / 2 - (1 / 2) * Real.exp (-400)
    (∀ e, 0 < w₀ e) ∧ (∑ e, w₀ e = 1) ∧
      ∀ w : ℝ → DigraphEdge nonsymmetricTriangleDigraph → ℝ,
        IsNormRicciFlowSolution nonsymmetricTriangleDigraph case1Beta ntUnitDist w₀ w →
          w₀ ntEdge1 * Real.exp 8 < w 20 ntEdge1 := by
  intro w₀
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexpm1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ zero_lt_two hexp1
  have hexp_bound_k : ∀ {n k : ℕ} {q : ℝ}, k ≤ n → (1 / 2 : ℝ) ^ k < q →
      Real.exp (-(n : ℝ)) < q := fun {n k q} hkn hkq ↦ by
    have hpow : Real.exp (-(n : ℝ)) ≤ (1 / 2 : ℝ) ^ n := by
      rw [show -(n : ℝ) = (n : ℝ) * (-1 : ℝ) by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos (-1)).le hexpm1 n
    exact lt_of_le_of_lt (hpow.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hkn)) hkq
  have hexp400_lt : Real.exp (-400 : ℝ) < 1 / 2 := by
    simpa using hexp_bound_k (n := 400) (k := 2) (by omega) (by norm_num)
  have hw₀_pos : ∀ e, 0 < w₀ e := fun e ↦ by
    dsimp [w₀]; split_ifs
    · exact mul_pos (by norm_num) (Real.exp_pos _)
    · linarith
  have hw₀_sum : ∑ e, w₀ e = 1 := by
    rw [sum_digraphEdge_nonsymmetricTriangle]
    dsimp [w₀]
    simp only [show ¬ (ntEdge3 = ntEdge1 ∨ ntEdge3 = ntEdge2) from by decide,
      show ¬ (ntEdge4 = ntEdge1 ∨ ntEdge4 = ntEdge2) from by decide, ↓reduceIte]
    ring
  refine ⟨hw₀_pos, hw₀_sum, fun w hw_sol ↦ ?_⟩
  have hconn := nonsymmetricTriangleDigraph_isStronglyConnected
  have hloop := nonsymmetricTriangleDigraph_isLoopless
  have hw_vol : ∀ t ∈ Set.Ici (0 : ℝ), graphVolume nonsymmetricTriangleDigraph (w t) = 1 :=
    graphVolume_eq_one_of_isNormRicciFlowSolution nonsymmetricTriangleDigraph case1Beta ntUnitDist
      hconn hloop case1Beta_mem_Icc (by rwa [graphVolume_def]) hw_sol
  have hderiv_e : ∀ (e : DigraphEdge nonsymmetricTriangleDigraph) (t : ℝ), t ∈ Set.Ici (0 : ℝ) →
      HasDerivWithinAt (fun τ ↦ w τ e)
        (ricciFlowField nonsymmetricTriangleDigraph case1Beta ntUnitDist (w t) e)
        (Set.Ici 0) t :=
    fun e t ht ↦ (hasDerivWithinAt_pi.1 (hw_sol.deriv t ht)) e
  have hcrude : ∀ t ∈ Set.Ici (0 : ℝ),
      (∀ e, 0 ≤ edgeCurvature nonsymmetricTriangleDigraph case1Beta ntUnitDist (w t) e ∧
        edgeCurvature nonsymmetricTriangleDigraph case1Beta ntUnitDist (w t) e ≤ 2) ∧
      (0 ≤ avgCurvature nonsymmetricTriangleDigraph case1Beta ntUnitDist (w t) ∧
        avgCurvature nonsymmetricTriangleDigraph case1Beta ntUnitDist (w t) ≤ 2) :=
    fun t ht ↦ nt_case1_crude_bounds (w t) (hw_sol.pos t ht) (hw_vol t ht)
  have hw_crude_upper : ∀ e, ∀ t ∈ Set.Icc (0 : ℝ) 20, w t e ≤ w₀ e * Real.exp (2 * t) := fun e ↦ by
    simpa [hw_sol.init] using le_mul_exp_on_Icc 20 2 (by norm_num) (hderiv_e e) fun t ht ↦ by
      rw [← sigmaRicciFlowField_one, sigmaRicciFlowField_eq_mul_sigmaAvgCurvature,
        sigmaAvgCurvature_one]
      have hcoeff :
          -edgeCurvature nonsymmetricTriangleDigraph case1Beta ntUnitDist (w t) e +
            avgCurvature nonsymmetricTriangleDigraph case1Beta ntUnitDist (w t) ≤ 2 := by
        linarith [((hcrude t ht.1).1 e).1, (hcrude t ht.1).2.2]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hcoeff (hw_sol.pos t ht.1 e).le
  have hw4_crude : ∀ t ∈ Set.Icc (0 : ℝ) 20, w₀ ntEdge4 * Real.exp (-2 * t) ≤ w t ntEdge4 := by
    simpa [hw_sol.init] using
      mul_exp_le_on_Icc 20 (-2) (by norm_num) (hderiv_e ntEdge4) fun t ht ↦ by
        rw [← sigmaRicciFlowField_one, sigmaRicciFlowField_eq_mul_sigmaAvgCurvature,
          sigmaAvgCurvature_one]
        have hcoeff :
            (-2 : ℝ) ≤ -edgeCurvature nonsymmetricTriangleDigraph case1Beta ntUnitDist
              (w t) ntEdge4 +
              avgCurvature nonsymmetricTriangleDigraph case1Beta ntUnitDist (w t) := by
          linarith [((hcrude t ht.1).1 ntEdge4).2, (hcrude t ht.1).2.1]
        rw [mul_comm (w t ntEdge4)]
        exact mul_le_mul_of_nonneg_right hcoeff (hw_sol.pos t ht.1 ntEdge4).le
  have hw4_init_ge : (1 / 4 : ℝ) ≤ w₀ ntEdge4 := by
    have h4 : w₀ ntEdge4 = 1 / 2 - (1 / 2) * Real.exp (-400) := by
      simp [w₀, show ntEdge4 ≠ ntEdge1 from by decide, show ntEdge4 ≠ ntEdge2 from by decide]
    linarith
  have hexp320_lt : Real.exp (-320 : ℝ) < 1 / 20 := by
    simpa using hexp_bound_k (n := 320) (k := 5) (by omega) (by norm_num)
  have hexp360_lt : Real.exp (-360 : ℝ) < 1 / 10 := by
    simpa using hexp_bound_k (n := 360) (k := 4) (by omega) (by norm_num)
  have htight_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 20,
      1 * w t ntEdge1 ≤
        ricciFlowField nonsymmetricTriangleDigraph case1Beta ntUnitDist (w t) ntEdge1 := by
    intro t ht
    have hpos := hw_sol.pos t ht.1
    have h2t : 2 * t ≤ 40 := by linarith [ht.2]
    have hn2t : -40 ≤ -2 * t := by linarith [ht.2]
    have hw12_le : ∀ e, e = ntEdge1 ∨ e = ntEdge2 → w t e ≤ (1 / 2) * Real.exp (-360) := by
      intro e he
      have hw0_e : w₀ e = (1 / 2) * Real.exp (-400) := by simp [w₀, he]
      calc w t e ≤ w₀ e * Real.exp (2 * t) := hw_crude_upper e t ht
        _ ≤ ((1 / 2) * Real.exp (-400)) * Real.exp 40 := by
            rw [hw0_e]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2t) (by positivity)
        _ = (1 / 2) * Real.exp (-360) := by rw [mul_assoc, ← Real.exp_add]; norm_num
    have hw4_ge : (1 / 4) * Real.exp (-40) ≤ w t ntEdge4 := by
      calc (1 / 4) * Real.exp (-40) ≤ w₀ ntEdge4 * Real.exp (-2 * t) :=
            mul_le_mul hw4_init_ge (Real.exp_le_exp.2 hn2t) (Real.exp_pos _).le
              (hw₀_pos ntEdge4).le
        _ ≤ w t ntEdge4 := hw4_crude t ht
    have hdiv_simp : ((1 / 2 : ℝ) * Real.exp (-360)) / ((1 / 4) * Real.exp (-40)) =
        2 * Real.exp (-320) := by
      calc ((1 / 2 : ℝ) * Real.exp (-360)) / ((1 / 4) * Real.exp (-40))
          = 2 * (Real.exp (-360) * (Real.exp (-40))⁻¹) := by ring
        _ = 2 * Real.exp (-320) := by
          rw [← Real.exp_neg, ← Real.exp_add]; norm_num
    have ha_lt_of : ∀ e, e = ntEdge1 ∨ e = ntEdge2 →
        w t e / (w t e + w t ntEdge4) < 1 / 10 := fun e he ↦ by
      have hdiv : w t e / (w t e + w t ntEdge4) ≤
          ((1 / 2) * Real.exp (-360)) / ((1 / 4) * Real.exp (-40)) :=
        div_le_div₀ (by positivity) (hw12_le e he) (by positivity)
          (le_add_of_nonneg_of_le (hpos e).le hw4_ge)
      linarith
    rcases nt_case1_curvature_bounds (w t) hpos with ⟨hk1, _, hk3_ge, _, hk4_ge, _⟩
    have ha1 := ha_lt_of ntEdge1 (Or.inl rfl)
    have ha2 := ha_lt_of ntEdge2 (Or.inr rfl)
    have hk1_lt :
        edgeCurvature nonsymmetricTriangleDigraph case1Beta ntUnitDist (w t) ntEdge1 < 3 / 5 := by
      linarith
    have hk3_gt :
        9 / 5 < edgeCurvature nonsymmetricTriangleDigraph case1Beta ntUnitDist (w t) ntEdge3 := by
      linarith
    have hk4_gt :
        9 / 5 < edgeCurvature nonsymmetricTriangleDigraph case1Beta ntUnitDist (w t) ntEdge4 := by
      linarith
    have hvol_sum : w t ntEdge1 + w t ntEdge2 + w t ntEdge3 + w t ntEdge4 = 1 := by
      have hv := hw_vol t ht.1
      rwa [graphVolume_def, sum_digraphEdge_nonsymmetricTriangle] at hv
    have hw1_b := hw12_le ntEdge1 (Or.inl rfl)
    have hw2_b := hw12_le ntEdge2 (Or.inr rfl)
    have havg_ge :
        81 / 50 ≤ avgCurvature nonsymmetricTriangleDigraph case1Beta ntUnitDist (w t) := by
      rw [avgCurvature_def, sum_digraphEdge_nonsymmetricTriangle]
      have ht1 := mul_nonneg ((hcrude t ht.1).1 ntEdge1).1 (hpos ntEdge1).le
      have ht2 := mul_nonneg ((hcrude t ht.1).1 ntEdge2).1 (hpos ntEdge2).le
      have ht3 := mul_le_mul_of_nonneg_right hk3_gt.le (hpos ntEdge3).le
      have ht4 := mul_le_mul_of_nonneg_right hk4_gt.le (hpos ntEdge4).le
      linarith
    have hcoeff :
        (1 : ℝ) ≤ -edgeCurvature nonsymmetricTriangleDigraph case1Beta ntUnitDist (w t) ntEdge1 +
          avgCurvature nonsymmetricTriangleDigraph case1Beta ntUnitDist (w t) := by
      linarith
    rw [← sigmaRicciFlowField_one, sigmaRicciFlowField_eq_mul_sigmaAvgCurvature,
      sigmaAvgCurvature_one, mul_comm (w t ntEdge1)]
    exact mul_le_mul_of_nonneg_right hcoeff (hpos ntEdge1).le
  have hw20 : w₀ ntEdge1 * Real.exp (1 * 20) ≤ w 20 ntEdge1 := by
    simpa [hw_sol.init] using
      mul_exp_le_on_Icc 20 1 (by norm_num) (hderiv_e ntEdge1) htight_deriv 20 (by norm_num)
  exact lt_of_lt_of_le
    (mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by norm_num : (8 : ℝ) < 1 * 20))
      (hw₀_pos ntEdge1))
    hw20

end DynamicFlowCounterexamples

end Papers.arxiv_2509_19989

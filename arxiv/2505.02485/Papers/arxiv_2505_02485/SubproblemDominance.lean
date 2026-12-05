module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Kletzander, Tommaso Mannelli Mazzoli,
   Nysret Musliu, Pascal Van Hentenryck, "Integrating Column Generation and Large Neighborhood
   Search for Bus Driver Scheduling with Complex Break Constraints", arXiv:2505.02485v1,
   https://arxiv.org/abs/2505.02485v1, DOI: https://doi.org/10.1613/jair.1.19027. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02485.Subproblem

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pricing Subproblem Dominance, Partitioned Strengthening, Optimality, and Counterexamples

This module formalizes the single-graph dominance relation (`DominatesSingleGraph`) and the
partitioned unpaid-rest dominance relation (`DominatesPartitioned`) of `arXiv:2505.02485v1`, their
repaired extensions (`DominatesSingleGraphRepaired`, `DominatesPartitionedRepaired`), step-by-step
preservation of `DominatesPartitionedRepaired` along all base and 3-hour-extended RCSPP arcs,
strict domination-power separation on reachable labels, cross-cap terminal reconciliation for
single-graph dominance, Pareto-frontier pricing optimality, and genuine-instance shift-level
counterexamples for both dominance discrepancies under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_02485.DominatesSingleGraph`, `DominatesSingleGraphRepaired`,
  `not_dominatesSingleGraph_self_of_u_pos`, `singleGraph_terminal_cap_reconciliation`: Verbatim
  10-condition single-graph dominance, irreflexivity when `0 < x.u`, and terminal unpaid-cap
  reconciliation across `0 ≤ C_y ≤ C_x ≤ 90`.
* `Papers.arxiv_2505_02485.DominatesPartitioned`, `DominatesPartitionedRepaired`,
  `dominatesSingleGraph_imp_dominatesPartitioned`, `dominatesPartitionedRepaired_strict_witness`,
  `extendLabel_preserves_dominatesPartitionedRepaired`,
  `propagateWalk_preserves_dominatesPartitionedRepaired`, `labelSetting_pricing_optimal`:
  Verbatim partitioned dominance, preorder structure, strict domination-power witness, invariance
  along RCSPP walks, and Pareto-frontier pricing optimality.
* `Papers.arxiv_2505_02485.dominatesSingleGraph_b15_counterexample`,
  `dominatesSingleGraph_span_counterexample`: Genuine-instance shift-level counterexamples to
  single-graph dominance without `x.b15 = y.b15 ∧ x.b20 = y.b20` and `x.s = y.s ∨ 180 ≤ x.s`.

## Source correspondence

* Section 4.2.4 (`Dominance`, `main_arxiv.tex` lines 690–696): `DominatesSingleGraph`,
  `DominatesSingleGraphRepaired`, `not_dominatesSingleGraph_self_of_u_pos`,
  `singleGraph_terminal_cap_reconciliation`.
* Section 4.5.1 (`Subproblem Partitioning` dominance, `main_arxiv.tex` line 716):
  `DominatesPartitioned`, `DominatesPartitionedRepaired`,
  `dominatesPartitionedRepaired_strict_witness`,
  `extendLabel_preserves_dominatesPartitionedRepaired`, `labelSetting_pricing_optimal`.

## Formalization Notes

* Section 4.2.4 (`Dominance`, `main_arxiv.tex` line 694): Literal `b15_x ≥ b15_y, b20_x ≥ b20_y`
  allows premature driving-block reset (`dominatesSingleGraph_b15_counterexample`), and `s_x ≤ s_y`
  when `s_x < 180` trims initial 2h/3h rest windows (`dominatesSingleGraph_span_counterexample`);
  repaired dominance adds `(x.s = y.s ∨ 180 ≤ x.s) ∧ x.b15 = y.b15 ∧ x.b20 = y.b20`.
-/

@[expose] public section

namespace Papers.arxiv_2505_02485

/-! ### 1. Verbatim Single-Graph and Partitioned Dominance Relations -/

/-- Verbatim 10-condition single-graph dominance relation on `RCSPPLabel`s. -/
def DominatesSingleGraph (x y : RCSPPLabel) : Prop :=
  x.d ≤ y.d ∧ x.s ≤ y.s ∧ x.dc ≤ y.dc ∧ y.b20 ≤ x.b20 ∧ y.b15 ≤ x.b15 ∧
    x.w + x.u ≤ y.w ∧ y.r ≤ x.r ∧ (y.b30 = true → x.b30 = true) ∧
    (y.bc30 = true → x.bc30 = true) ∧ x.cost + 2 * x.u ≤ y.cost

theorem dominatesSingleGraph_def (x y : RCSPPLabel) :
    DominatesSingleGraph x y ↔
      x.d ≤ y.d ∧ x.s ≤ y.s ∧ x.dc ≤ y.dc ∧ y.b20 ≤ x.b20 ∧ y.b15 ≤ x.b15 ∧
        x.w + x.u ≤ y.w ∧ y.r ≤ x.r ∧ (y.b30 = true → x.b30 = true) ∧
        (y.bc30 = true → x.bc30 = true) ∧ x.cost + 2 * x.u ≤ y.cost := Iff.rfl

/-- Repaired single-graph dominance strengthening `DominatesSingleGraph` with
`(x.s = y.s ∨ 180 ≤ x.s)` and `x.b15 = y.b15 ∧ x.b20 = y.b20`. -/
def DominatesSingleGraphRepaired (x y : RCSPPLabel) : Prop :=
  DominatesSingleGraph x y ∧ (x.s = y.s ∨ 180 ≤ x.s) ∧ x.b15 = y.b15 ∧ x.b20 = y.b20

theorem dominatesSingleGraphRepaired_def (x y : RCSPPLabel) :
    DominatesSingleGraphRepaired x y ↔
      DominatesSingleGraph x y ∧ (x.s = y.s ∨ 180 ≤ x.s) ∧ x.b15 = y.b15 ∧ x.b20 = y.b20 := Iff.rfl

/-- Because uncertain unpaid rest adds `+ x.u` on the left of `x.w + x.u ≤ y.w`, single-graph
dominance is irreflexive on any label with `0 < x.u`. -/
theorem not_dominatesSingleGraph_self_of_u_pos {x : RCSPPLabel} (hu : 0 < x.u) :
    ¬ DominatesSingleGraph x x := fun h => by
  linarith [h.2.2.2.2.2.1]

/-- Verbatim 12-condition partitioned dominance relation on `RCSPPLabel`s, replacing
`x.w + x.u ≤ y.w` with `x.w ≤ y.w ∧ x.w + x.u ≤ y.w + y.u` and `x.cost + 2 * x.u ≤ y.cost` with
`x.cost ≤ y.cost ∧ x.cost + 2 * x.u ≤ y.cost + 2 * y.u`. -/
def DominatesPartitioned (x y : RCSPPLabel) : Prop :=
  x.d ≤ y.d ∧ x.s ≤ y.s ∧ x.dc ≤ y.dc ∧ y.b20 ≤ x.b20 ∧ y.b15 ≤ x.b15 ∧
    x.w ≤ y.w ∧ x.w + x.u ≤ y.w + y.u ∧ y.r ≤ x.r ∧
    (y.b30 = true → x.b30 = true) ∧ (y.bc30 = true → x.bc30 = true) ∧
    x.cost ≤ y.cost ∧ x.cost + 2 * x.u ≤ y.cost + 2 * y.u

theorem dominatesPartitioned_def (x y : RCSPPLabel) :
    DominatesPartitioned x y ↔
      x.d ≤ y.d ∧ x.s ≤ y.s ∧ x.dc ≤ y.dc ∧ y.b20 ≤ x.b20 ∧ y.b15 ≤ x.b15 ∧
        x.w ≤ y.w ∧ x.w + x.u ≤ y.w + y.u ∧ y.r ≤ x.r ∧
        (y.b30 = true → x.b30 = true) ∧ (y.bc30 = true → x.bc30 = true) ∧
        x.cost ≤ y.cost ∧ x.cost + 2 * x.u ≤ y.cost + 2 * y.u := Iff.rfl

/-- Repaired partitioned dominance strengthening `DominatesPartitioned` with
`(x.s = y.s ∨ 180 ≤ x.s)` and `x.b15 = y.b15 ∧ x.b20 = y.b20`. -/
def DominatesPartitionedRepaired (x y : RCSPPLabel) : Prop :=
  DominatesPartitioned x y ∧ (x.s = y.s ∨ 180 ≤ x.s) ∧ x.b15 = y.b15 ∧ x.b20 = y.b20

theorem dominatesPartitionedRepaired_def (x y : RCSPPLabel) :
    DominatesPartitionedRepaired x y ↔
      DominatesPartitioned x y ∧ (x.s = y.s ∨ 180 ≤ x.s) ∧ x.b15 = y.b15 ∧ x.b20 = y.b20 := Iff.rfl

theorem dominatesPartitionedRepaired_refl (x : RCSPPLabel) : DominatesPartitionedRepaired x x :=
  ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, id, id, le_rfl, le_rfl⟩,
    Or.inl rfl, rfl, rfl⟩

theorem dominatesPartitionedRepaired_trans {x y z : RCSPPLabel}
    (hxy : DominatesPartitionedRepaired x y) (hyz : DominatesPartitionedRepaired y z) :
    DominatesPartitionedRepaired x z := by
  rcases hxy with ⟨⟨hd1, hs1, hdc1, hb20_1, hb15_1, hw1, hwu1, hr1, hb30_1, hbc30_1, hc1, hcu1⟩,
    hsc1, he15_1, he20_1⟩
  rcases hyz with ⟨⟨hd2, hs2, hdc2, hb20_2, hb15_2, hw2, hwu2, hr2, hb30_2, hbc30_2, hc2, hcu2⟩,
    hsc2, he15_2, he20_2⟩
  refine ⟨⟨hd1.trans hd2, hs1.trans hs2, hdc1.trans hdc2, hb20_2.trans hb20_1, hb15_2.trans hb15_1,
    hw1.trans hw2, hwu1.trans hwu2, hr2.trans hr1, fun h => hb30_1 (hb30_2 h),
    fun h => hbc30_1 (hbc30_2 h), hc1.trans hc2, hcu1.trans hcu2⟩, ?_,
    he15_1.trans he15_2, he20_1.trans he20_2⟩
  rcases hsc1 with hxy_s | hx180
  · rcases hsc2 with hyz_s | hy180
    · exact Or.inl (hxy_s.trans hyz_s)
    · exact Or.inr (hxy_s.symm ▸ hy180)
  · exact Or.inr hx180

/-- Whenever `0 ≤ x.u` and `0 ≤ y.u`, single-graph dominance implies partitioned dominance. -/
theorem dominatesSingleGraph_imp_dominatesPartitioned {x y : RCSPPLabel}
    (hux : 0 ≤ x.u) (huy : 0 ≤ y.u) (h : DominatesSingleGraph x y) :
    DominatesPartitioned x y := by
  rcases h with ⟨hd, hs, hdc, hb20, hb15, hwu, hr, hb30, hbc30, hcu⟩
  exact ⟨hd, hs, hdc, hb20, hb15, by linarith, by linarith, hr, hb30, hbc30,
    by linarith, by linarith⟩

theorem dominatesSingleGraphRepaired_imp_dominatesPartitionedRepaired {x y : RCSPPLabel}
    (hux : 0 ≤ x.u) (huy : 0 ≤ y.u) (h : DominatesSingleGraphRepaired x y) :
    DominatesPartitionedRepaired x y :=
  ⟨dominatesSingleGraph_imp_dominatesPartitioned hux huy h.1, h.2⟩

theorem dominatesPartitioned_imp_nodeValid {x y : RCSPPLabel}
    (hdom : DominatesPartitioned x y) (hy : IsNodeValidLabel y) : IsNodeValidLabel x := by
  rw [isNodeValidLabel_def] at hy ⊢
  rcases hdom with ⟨hd, hs, hdc, _, _, hw, _, hr, _, _, _, _⟩
  exact ⟨hd.trans hy.1, hs.trans hy.2.1, hdc.trans hy.2.2.1, hw.trans hy.2.2.2.1,
    fun hwx => (hy.2.2.2.2 (hwx.trans hw)).trans hr⟩

theorem dominatesPartitioned_imp_targetValid {x y : RCSPPLabel}
    (hdom : DominatesPartitioned x y) (hy : IsTargetValidLabel y) : IsTargetValidLabel x := by
  rw [isTargetValidLabel_def] at hy ⊢
  exact ⟨dominatesPartitioned_imp_nodeValid hdom hy.1,
    fun hwx => (hy.2.1 (lt_of_lt_of_le hwx hdom.2.2.2.2.2.1)).trans hdom.2.2.2.2.2.2.2.1,
    fun hwx => hdom.2.2.2.2.2.2.2.2.1 (hy.2.2 (hwx.trans hdom.2.2.2.2.2.1))⟩

/-- Cross-cap terminal reconciliation for single-graph dominance: if two well-formed `cap = 90`
labels `x, y` satisfy `DominatesSingleGraph x y`, and along a shared suffix with work increment `A`
(`0 ≤ ΔU ≤ A`) and non-work cost delta `Δβ` their completed shifts have true caps
`0 ≤ C_y ≤ C_x ≤ 90`, then `x`'s true terminal working time and true terminal reduced cost are at
most those of `y`. -/
theorem singleGraph_terminal_cap_reconciliation {x y : RCSPPLabel} {U_x U_y ΔU A Δβ C_x C_y : ℝ}
    (hx : IsWellFormedLabel 90 x) (hy : IsWellFormedLabel 90 y)
    (hux : x.u = min U_x 90) (huy : y.u = min U_y 90) (hUx_nn : 0 ≤ U_x) (hUy_nn : 0 ≤ U_y)
    (hΔU_nn : 0 ≤ ΔU) (hΔU_le : ΔU ≤ A)
    (hCy_nn : 0 ≤ C_y) (hCy_Cx : C_y ≤ C_x) (hCx_90 : C_x ≤ 90)
    (hdom : DominatesSingleGraph x y) :
    let W_x := (x.w + x.u) + A - min (U_x + ΔU) C_x
    let W_y := (y.w + y.u) + A - min (U_y + ΔU) C_y
    let rc_x := (labelBeta x + Δβ) + 2 * max W_x minPaidWork
    let rc_y := (labelBeta y + Δβ) + 2 * max W_y minPaidWork
    W_x ≤ W_y ∧ rc_x ≤ rc_y := by
  intro W_x W_y rc_x rc_y
  have hwu : x.w + x.u ≤ y.w := hdom.2.2.2.2.2.1
  have hcu : x.cost + 2 * x.u ≤ y.cost := hdom.2.2.2.2.2.2.2.2.2
  have hcx := cost_eq_labelBeta_add_two_max ((isWellFormedLabel_def 90 x).mp hx).1
  have hcy := cost_eq_labelBeta_add_two_max ((isWellFormedLabel_def 90 y).mp hy).1
  have hux_nn : 0 ≤ x.u := ((isWellFormedLabel_def 90 x).mp hx).2.1
  have hmin_x : min ΔU C_y ≤ min (U_x + ΔU) C_x :=
    le_min ((min_le_left _ _).trans (by linarith)) ((min_le_right _ _).trans hCy_Cx)
  have hmin_y : min (U_y + ΔU) C_y ≤ y.u + min ΔU C_y := by
    rw [huy]
    rcases le_total U_y 90 with hUy | hUy
    · rw [min_eq_left hUy]
      rcases le_total ΔU C_y with h1 | h1
      · rw [min_eq_left h1]; exact min_le_left _ _
      · rw [min_eq_right h1]; linarith [min_le_right (U_y + ΔU) C_y]
    · rw [min_eq_right hUy]
      linarith [min_le_right (U_y + ΔU) C_y, le_min hΔU_nn hCy_nn]
  have hW_diff : y.w - (x.w + x.u) ≤ W_y - W_x := by
    dsimp only [W_x, W_y]; linarith [hmin_x, hmin_y]
  have hW_le : W_x ≤ W_y := by linarith [hwu, hW_diff]
  have hwx_le_Wx : x.w ≤ W_x := by
    dsimp only [W_x]; rw [hux]
    rcases le_total (U_x + ΔU) C_x with h1 | h1 <;> rcases le_total U_x 90 with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2]; linarith
    · rw [min_eq_left h1, min_eq_right h2]; linarith
    · rw [min_eq_right h1, min_eq_left h2]; linarith
    · rw [min_eq_right h1, min_eq_right h2]; linarith
  have hwy_le_Wy : y.w ≤ W_y := by
    dsimp only [W_y]; rw [huy]
    rcases le_total (U_y + ΔU) C_y with h1 | h1 <;> rcases le_total U_y 90 with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2]; linarith
    · rw [min_eq_left h1, min_eq_right h2]; linarith
    · rw [min_eq_right h1, min_eq_left h2]; linarith
    · rw [min_eq_right h1, min_eq_right h2]; linarith
  refine ⟨hW_le, ?_⟩
  dsimp only [rc_x, rc_y]
  rcases le_total W_x minPaidWork with hWx | hWx
  · rw [max_eq_right hWx]
    have hwx_max : max x.w minPaidWork = minPaidWork := max_eq_right (hwx_le_Wx.trans hWx)
    have hwy_max : max y.w minPaidWork ≤ max W_y minPaidWork := max_le_max_right _ hwy_le_Wy
    linarith [hcu, hcx, hcy, hwx_max, hwy_max, hux_nn]
  · rw [max_eq_left hWx, max_eq_left (hWx.trans hW_le)]
    have h1 : max (x.w + x.u) minPaidWork ≤ max x.w minPaidWork + x.u :=
      max_le (by linarith [le_max_left x.w minPaidWork])
        (by linarith [le_max_right x.w minPaidWork, hux_nn])
    have h2 : max y.w minPaidWork - max (x.w + x.u) minPaidWork ≤ y.w - (x.w + x.u) := by
      have hm : max y.w minPaidWork ≤ max (x.w + x.u) minPaidWork + (y.w - (x.w + x.u)) :=
        max_le (by linarith [le_max_left (x.w + x.u) minPaidWork])
          (by linarith [le_max_right (x.w + x.u) minPaidWork, hwu])
      linarith
    linarith [hcu, hcx, hcy, h1, h2, hW_diff]

/-! ### 2. Arc-by-Arc Preservation of `DominatesPartitionedRepaired` and Pricing Optimality -/

private theorem partitioned_work_cost_step {wx wy ux uy bx by_ cap δ A Δβ : ℝ}
    (hw : wx ≤ wy) (hwu : wx + ux ≤ wy + uy)
    (hc : bx + 2 * max wx minPaidWork ≤ by_ + 2 * max wy minPaidWork)
    (hcu : bx + 2 * max wx minPaidWork + 2 * ux ≤ by_ + 2 * max wy minPaidWork + 2 * uy)
    (hδA : δ ≤ A) :
    let ux' := min (ux + δ) cap
    let uy' := min (uy + δ) cap
    let wx' := wx + ux - ux' + A
    let wy' := wy + uy - uy' + A
    let cx' := (bx + Δβ) + 2 * max wx' minPaidWork
    let cy' := (by_ + Δβ) + 2 * max wy' minPaidWork
    wx' ≤ wy' ∧ wx' + ux' ≤ wy' + uy' ∧ cx' ≤ cy' ∧ cx' + 2 * ux' ≤ cy' + 2 * uy' := by
  intro ux' uy' wx' wy' cx' cy'
  have hwx_inc : wx ≤ wx' := by dsimp only [wx', ux']; linarith [min_le_left (ux + δ) cap]
  have hwy_inc : wy ≤ wy' := by dsimp only [wy', uy']; linarith [min_le_left (uy + δ) cap]
  have hwu' : wx' + ux' ≤ wy' + uy' := by dsimp only [wx', wy']; linarith
  have hw' : wx' ≤ wy' := by
    dsimp only [wx', wy', ux', uy']
    rcases le_total (ux + δ) cap with h1 | h1 <;> rcases le_total (uy + δ) cap with h2 | h2 <;>
      simp only [min_eq_left, min_eq_right, *] <;> linarith
  have hmax_lip : max wy minPaidWork - max wx minPaidWork ≤ wy - wx := by
    rcases le_total wx minPaidWork with h1 | h1 <;> rcases le_total wy minPaidWork with h2 | h2 <;>
      simp only [max_eq_right, max_eq_left, *] <;> linarith
  have hmax_mono_y : max wy minPaidWork ≤ max wy' minPaidWork := max_le_max_right _ hwy_inc
  refine ⟨hw', hwu', ?_, ?_⟩
  · dsimp only [cx', cy']
    rcases le_total wx' minPaidWork with hwx_le | hwx_ge
    · rw [max_eq_right hwx_le]
      have hwx0 : max wx minPaidWork = minPaidWork := max_eq_right (hwx_inc.trans hwx_le)
      linarith [hc, hwx0, hmax_mono_y]
    · rw [max_eq_left hwx_ge, max_eq_left (hwx_ge.trans hw')]
      dsimp only [wx', wy', ux', uy']
      rcases le_total (ux + δ) cap with h1 | h1
      · rw [min_eq_left h1]; linarith [hc, hmax_lip, min_le_left (uy + δ) cap]
      · rw [min_eq_right h1]; linarith [hcu, hmax_lip, min_le_right (uy + δ) cap]
  · dsimp only [cx', cy']
    rcases le_total wx' minPaidWork with hwx_le | hwx_ge
    · rw [max_eq_right hwx_le]
      have hwx0 : max wx minPaidWork = minPaidWork := max_eq_right (hwx_inc.trans hwx_le)
      dsimp only [ux', uy']
      rcases le_total (uy + δ) cap with h2 | h2
      · rw [min_eq_left h2]; linarith [hcu, hwx0, hmax_mono_y, min_le_left (ux + δ) cap]
      · rw [min_eq_right h2]; linarith [hc, hwx0, hmax_mono_y, min_le_right (ux + δ) cap]
    · rw [max_eq_left hwx_ge, max_eq_left (hwx_ge.trans hw')]
      have hsum_x : wx' + ux' = wx + ux + A := by dsimp only [wx']; ring
      have hsum_y : wy' + uy' = wy + uy + A := by dsimp only [wy']; ring
      linarith [hcu, hmax_lip, hsum_x, hsum_y]

private theorem optWindowTrimmedRest_eq_of_s_compat {w end_i r : ℝ} (ref : Option ℝ)
    {sx sy : ℝ} (hle : sx ≤ sy) (hcompat : sx = sy ∨ 180 ≤ sx) (hw : w ≤ 180) :
    optWindowTrimmedRest w sx end_i r ref = optWindowTrimmedRest w sy end_i r ref := by
  rcases hcompat with rfl | h180
  · rfl
  · have hx : max (w - sx) 0 = 0 := max_eq_right (by linarith)
    have hy : max (w - sy) 0 = 0 := max_eq_right (by linarith)
    cases ref with
    | none => rw [optWindowTrimmedRest_none, optWindowTrimmedRest_none, hx, hy]
    | some _ =>
        rw [optWindowTrimmedRest_some, optWindowTrimmedRest_some, windowTrimmedRest_def,
          windowTrimmedRest_def, hx, hy]

/-- Along every directed arc of the pricing RCSPP network, `extendLabel` preserves
`DominatesPartitionedRepaired` on well-formed labels (`0 ≤ cap`). -/
theorem extendLabel_preserves_dominatesPartitionedRepaired {I : BDSPInstance} {cap : ℝ}
    (hcap : 0 ≤ cap) {dual : I.legs → ℝ} {ref : Option ℝ} {uNode vNode : RCSPPNode I}
    {x y : RCSPPLabel} (hx : IsWellFormedLabel cap x) (hy : IsWellFormedLabel cap y)
    (harc : hasRCSPPArc I uNode vNode) (hdom : DominatesPartitionedRepaired x y) :
    DominatesPartitionedRepaired
      (extendLabel I cap dual ref uNode vNode x)
      (extendLabel I cap dual ref uNode vNode y) := by
  classical
  rcases hdom with ⟨⟨hd, hs, hdc, _, _, hw, hwu, hr, hb30, hbc30, hc, hcu⟩, hsc, hb15, hb20⟩
  have hwf_x := (isWellFormedLabel_def cap x).mp hx
  have hwf_y := (isWellFormedLabel_def cap y).mp hy
  have hcx := cost_eq_labelBeta_add_two_max hwf_x.1
  have hcy := cost_eq_labelBeta_add_two_max hwf_y.1
  have hc_beta : labelBeta x + 2 * max x.w minPaidWork ≤
      labelBeta y + 2 * max y.w minPaidWork := by linarith
  have hcu_beta : labelBeta x + 2 * max x.w minPaidWork + 2 * x.u ≤
      labelBeta y + 2 * max y.w minPaidWork + 2 * y.u := by linarith
  have hwf_x' := (isWellFormedLabel_def cap _).mp
    (extendLabel_preserves_wellFormed hcap dual ref uNode vNode hx)
  have hwf_y' := (isWellFormedLabel_def cap _).mp
    (extendLabel_preserves_wellFormed hcap dual ref uNode vNode hy)
  have hcx' := cost_eq_labelBeta_add_two_max hwf_x'.1
  have hcy' := cost_eq_labelBeta_add_two_max hwf_y'.1
  have hbx' := labelBeta_extendLabel I cap dual ref uNode vNode x
  have hby' := labelBeta_extendLabel I cap dual ref uNode vNode y
  let Δβ := arcCost I uNode vNode + nodeCost I vNode - nodeDual dual vNode -
    2 * (arcRemain I uNode vNode + arcRide I uNode vNode + nodeLength I vNode)
  rcases uNode with _ | l₁ | _ <;> rcases vNode with _ | l₂ | _ <;> try exact False.elim harc
  · have hA_nn : 0 ≤ I.startWork l₂.1.startPos + l₂.1.duration := by
      linarith [I.startWork_nonneg _ (I.startPos_mem l₂.1 l₂.2), I.duration_pos l₂.2]
    obtain ⟨hw', hwu', hc', hcu'⟩ := partitioned_work_cost_step (cap := cap) (δ := 0)
      (A := I.startWork l₂.1.startPos + l₂.1.duration) (Δβ := Δβ)
      hw hwu hc_beta hcu_beta hA_nn
    simp only [add_zero] at hw' hwu' hc' hcu'
    have hux_step : (extendLabel I cap dual ref .source (.leg l₂) x).u = min x.u cap := by
      rw [extendLabel_source_leg]
    have huy_step : (extendLabel I cap dual ref .source (.leg l₂) y).u = min y.u cap := by
      rw [extendLabel_source_leg]
    have hwx_step : (extendLabel I cap dual ref .source (.leg l₂) x).w =
        x.w + x.u - min x.u cap + (I.startWork l₂.1.startPos + l₂.1.duration) := by
      rw [extendLabel_source_leg]; dsimp only; ring
    have hwy_step : (extendLabel I cap dual ref .source (.leg l₂) y).w =
        y.w + y.u - min y.u cap + (I.startWork l₂.1.startPos + l₂.1.duration) := by
      rw [extendLabel_source_leg]; dsimp only; ring
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [extendLabel_source_leg, extendLabel_source_leg]; dsimp only; linarith
    · rw [extendLabel_source_leg, extendLabel_source_leg]; dsimp only; linarith
    · rw [extendLabel_source_leg, extendLabel_source_leg]; dsimp only; linarith
    · rw [extendLabel_source_leg, extendLabel_source_leg]; dsimp only; omega
    · rw [extendLabel_source_leg, extendLabel_source_leg]; dsimp only; omega
    · rw [hwx_step, hwy_step]; exact hw'
    · rw [hwx_step, hwy_step, hux_step, huy_step]; exact hwu'
    · rw [extendLabel_source_leg, extendLabel_source_leg]; exact min_le_min_right 45 hr
    · rw [extendLabel_source_leg, extendLabel_source_leg]; exact hb30
    · rw [extendLabel_source_leg, extendLabel_source_leg]; exact hbc30
    · rw [hcx', hcy', hbx', hby', hwx_step, hwy_step]; linarith [hc']
    · rw [hcx', hcy', hbx', hby', hwx_step, hwy_step, hux_step, huy_step]; linarith [hcu']
    · rw [extendLabel_source_leg, extendLabel_source_leg]; dsimp only
      exact hsc.imp (fun h => by linarith) (fun h => by linarith)
    · rw [extendLabel_source_leg, extendLabel_source_leg]; exact hb15
    · rw [extendLabel_source_leg, extendLabel_source_leg]; exact hb20
  · rw [hasRCSPPArc_leg_leg] at harc
    have hrp := optWindowTrimmedRest_eq_of_s_compat ref hs hsc (w := 120) (end_i := l₁.1.endTime)
      (r := legRest I l₁.1 l₂.1) (by norm_num)
    have hrpp := optWindowTrimmedRest_eq_of_s_compat ref hs hsc (w := 180) (end_i := l₁.1.endTime)
      (r := legRest I l₁.1 l₂.1) le_rfl
    let δ := unpaidStep (optWindowTrimmedRest 120 y.s l₁.1.endTime (legRest I l₁.1 l₂.1) ref)
    have hδA : δ ≤ legRemain I l₁.1 l₂.1 + legPassiveRide I l₁.1 l₂.1 + l₂.1.duration := by
      have hst := (unpaidStep_optWindowTrimmedRest_le_legRest 120 y.s l₁.1.endTime ref).trans
        (legRest_le_legRemain_of_chain harc)
      linarith [legPassiveRide_nonneg I l₁.2 l₂.2, I.duration_pos l₂.2]
    obtain ⟨hw', hwu', hc', hcu'⟩ := partitioned_work_cost_step (cap := cap) (δ := δ)
      (A := legRemain I l₁.1 l₂.1 + legPassiveRide I l₁.1 l₂.1 + l₂.1.duration)
      (Δβ := Δβ) hw hwu hc_beta hcu_beta hδA
    have hux_step : (extendLabel I cap dual ref (.leg l₁) (.leg l₂) x).u = min (x.u + δ) cap := by
      rw [extendLabel_leg_leg]; dsimp only [δ]; rw [hrp]
    have huy_step : (extendLabel I cap dual ref (.leg l₁) (.leg l₂) y).u = min (y.u + δ) cap := by
      rw [extendLabel_leg_leg]
    have hwx_step : (extendLabel I cap dual ref (.leg l₁) (.leg l₂) x).w =
        x.w + x.u - min (x.u + δ) cap +
          (legRemain I l₁.1 l₂.1 + legPassiveRide I l₁.1 l₂.1 + l₂.1.duration) := by
      rw [extendLabel_leg_leg]; dsimp only [δ]; rw [hrp]; ring
    have hwy_step : (extendLabel I cap dual ref (.leg l₁) (.leg l₂) y).w =
        y.w + y.u - min (y.u + δ) cap +
          (legRemain I l₁.1 l₂.1 + legPassiveRide I l₁.1 l₂.1 + l₂.1.duration) := by
      rw [extendLabel_leg_leg]; dsimp only [δ]; ring
    have hlen_nn : 0 ≤ legGap l₁.1 l₂.1 + l₂.1.duration := by
      linarith [legGap_def l₁.1 l₂.1, ((canChainLegs_def I l₁.1 l₂.1).mp harc).1,
        I.duration_pos l₂.2]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [extendLabel_leg_leg, extendLabel_leg_leg]; dsimp only; linarith
    · rw [extendLabel_leg_leg, extendLabel_leg_leg]; dsimp only; linarith
    · rw [extendLabel_leg_leg, extendLabel_leg_leg]; dsimp only; rw [hb15, hb20]
      split_ifs <;> linarith
    · rw [extendLabel_leg_leg, extendLabel_leg_leg]; dsimp only; rw [hb15, hb20]
    · rw [extendLabel_leg_leg, extendLabel_leg_leg]; dsimp only; rw [hb15, hb20]
    · rw [hwx_step, hwy_step]; exact hw'
    · rw [hwx_step, hwy_step, hux_step, huy_step]; exact hwu'
    · rw [extendLabel_leg_leg, extendLabel_leg_leg]; exact min_le_min_right 45 (by linarith)
    · rw [extendLabel_leg_leg, extendLabel_leg_leg]; dsimp only
      simp only [Bool.or_eq_true]; exact Or.imp_left hb30
    · rw [extendLabel_leg_leg, extendLabel_leg_leg]; dsimp only; rw [hrpp]
      simp only [Bool.or_eq_true]; exact Or.imp_left hbc30
    · rw [hcx', hcy', hbx', hby', hwx_step, hwy_step]; linarith [hc']
    · rw [hcx', hcy', hbx', hby', hwx_step, hwy_step, hux_step, huy_step]; linarith [hcu']
    · rw [extendLabel_leg_leg, extendLabel_leg_leg]; dsimp only
      exact hsc.imp (fun h => by linarith) (fun h => by linarith)
    · rw [extendLabel_leg_leg, extendLabel_leg_leg]; dsimp only; rw [hb15, hb20]
    · rw [extendLabel_leg_leg, extendLabel_leg_leg]; dsimp only; rw [hb15, hb20]
  · have hA_nn : 0 ≤ I.endWork l₁.1.endPos := I.endWork_nonneg _ (I.endPos_mem l₁.1 l₁.2)
    obtain ⟨hw', hwu', hc', hcu'⟩ := partitioned_work_cost_step (cap := cap) (δ := 0)
      (A := I.endWork l₁.1.endPos) (Δβ := Δβ) hw hwu hc_beta hcu_beta hA_nn
    simp only [add_zero] at hw' hwu' hc' hcu'
    have hux_step : (extendLabel I cap dual ref (.leg l₁) .target x).u = min x.u cap := by
      rw [extendLabel_leg_target]
    have huy_step : (extendLabel I cap dual ref (.leg l₁) .target y).u = min y.u cap := by
      rw [extendLabel_leg_target]
    have hwx_step : (extendLabel I cap dual ref (.leg l₁) .target x).w =
        x.w + x.u - min x.u cap + I.endWork l₁.1.endPos := by
      rw [extendLabel_leg_target]
    have hwy_step : (extendLabel I cap dual ref (.leg l₁) .target y).w =
        y.w + y.u - min y.u cap + I.endWork l₁.1.endPos := by
      rw [extendLabel_leg_target]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [extendLabel_leg_target, extendLabel_leg_target]; exact hd
    · rw [extendLabel_leg_target, extendLabel_leg_target]; dsimp only; linarith
    · rw [extendLabel_leg_target, extendLabel_leg_target]; exact hdc
    · rw [extendLabel_leg_target, extendLabel_leg_target]; omega
    · rw [extendLabel_leg_target, extendLabel_leg_target]; omega
    · rw [hwx_step, hwy_step]; exact hw'
    · rw [hwx_step, hwy_step, hux_step, huy_step]; exact hwu'
    · rw [extendLabel_leg_target, extendLabel_leg_target]; exact min_le_min_right 45 hr
    · rw [extendLabel_leg_target, extendLabel_leg_target]; exact hb30
    · rw [extendLabel_leg_target, extendLabel_leg_target]; exact hbc30
    · rw [hcx', hcy', hbx', hby', hwx_step, hwy_step]; linarith [hc']
    · rw [hcx', hcy', hbx', hby', hwx_step, hwy_step, hux_step, huy_step]; linarith [hcu']
    · rw [extendLabel_leg_target, extendLabel_leg_target]; dsimp only
      exact hsc.imp (fun h => by linarith) (fun h => by linarith)
    · rw [extendLabel_leg_target, extendLabel_leg_target]; exact hb15
    · rw [extendLabel_leg_target, extendLabel_leg_target]; exact hb20

/-- Repaired partitioned dominance is preserved along every directed arc of the extended RCSPP
network for well-formed labels (`0 ≤ cap`). -/
theorem extendExtLabel_preserves_dominatesPartitionedRepaired {I : BDSPInstance} {cap : ℝ}
    (hcap : 0 ≤ cap) {dual : I.legs → ℝ} {uExt vExt : ExtRCSPPNode I} {x y : RCSPPLabel}
    (hx : IsWellFormedLabel cap x) (hy : IsWellFormedLabel cap y)
    (harc : hasExtRCSPPArc I uExt vExt) (hdom : DominatesPartitionedRepaired x y) :
    DominatesPartitionedRepaired
      (extendExtLabel I cap dual uExt vExt x)
      (extendExtLabel I cap dual uExt vExt y) := by
  rw [extendExtLabel_def, extendExtLabel_def]
  exact extendLabel_preserves_dominatesPartitionedRepaired hcap hx hy
    (hasRCSPPArc_of_hasExtRCSPPArc harc) hdom

/-- `DominatesPartitionedRepaired x y` is preserved along any extended suffix walk `vs` for
well-formed labels (`0 ≤ cap`). -/
theorem propagateWalk_preserves_dominatesPartitionedRepaired {I : BDSPInstance} {cap : ℝ}
    (hcap : 0 ≤ cap) {dual : I.legs → ℝ} :
    ∀ {uExt : ExtRCSPPNode I} {vs : List (ExtRCSPPNode I)} {x y : RCSPPLabel},
      IsWellFormedLabel cap x → IsWellFormedLabel cap y →
      (uExt :: vs).IsChain (hasExtRCSPPArc I) → DominatesPartitionedRepaired x y →
      let step := extendExtLabel I cap dual
      let zx := propagateWalk step uExt vs x
      let zy := propagateWalk step uExt vs y
      DominatesPartitionedRepaired zx zy ∧
        (AllLabelsNodeValid step uExt vs y → AllLabelsNodeValid step uExt vs x) ∧
        (IsTargetValidLabel zy → IsTargetValidLabel zx) ∧ zx.cost ≤ zy.cost
  | _, [], _, _, _, _, _, hdom =>
      ⟨hdom, dominatesPartitioned_imp_nodeValid hdom.1,
        dominatesPartitioned_imp_targetValid hdom.1, hdom.1.2.2.2.2.2.2.2.2.2.2.1⟩
  | uExt, vExt :: tl, x, y, hx, hy, hc, hdom => by
      obtain ⟨harc, hrest⟩ := List.isChain_cons_cons.mp hc
      have hx' : IsWellFormedLabel cap (extendExtLabel I cap dual uExt vExt x) := by
        rw [extendExtLabel_def]
        exact extendLabel_preserves_wellFormed hcap dual (extNodeRefEnd vExt)
          (extNodeProj uExt) (extNodeProj vExt) hx
      have hy' : IsWellFormedLabel cap (extendExtLabel I cap dual uExt vExt y) := by
        rw [extendExtLabel_def]
        exact extendLabel_preserves_wellFormed hcap dual (extNodeRefEnd vExt)
          (extNodeProj uExt) (extNodeProj vExt) hy
      obtain ⟨hd_tl, hnv_tl, htv_tl, hc_tl⟩ :=
        propagateWalk_preserves_dominatesPartitionedRepaired hcap hx' hy' hrest
          (extendExtLabel_preserves_dominatesPartitionedRepaired hcap hx hy harc hdom)
      simp only [propagateWalk_cons, allLabelsNodeValid_cons]
      exact ⟨hd_tl,
        fun ⟨hy_nv, htl⟩ => ⟨dominatesPartitioned_imp_nodeValid hdom.1 hy_nv, hnv_tl htl⟩,
        htv_tl, hc_tl⟩

/-- Minimizing `shiftReducedCost I dual` over any `DominatesPartitioned` Pareto frontier `frontier`
of feasible shifts attains the global minimum over all feasible shifts. -/
theorem labelSetting_pricing_optimal (I : BDSPInstance) (dual : I.legs → ℝ)
    (frontier : Finset (Finset I.legs)) (hfront_feas : ∀ t ∈ frontier, IsFeasibleShift I t)
    (hfront_dom : ∀ s : Finset I.legs, IsFeasibleShift I s → s ∈ frontier ∨
      ∃ t ∈ frontier, DominatesPartitioned
        (pathTargetLabel
          (extendLabel I (unpaidCap I t) dual (some (shiftLastLegEnd I t))) (shiftLegList I t))
        (pathTargetLabel
          (extendLabel I (unpaidCap I s) dual (some (shiftLastLegEnd I s))) (shiftLegList I s))) :
    (∀ s : Finset I.legs, IsFeasibleShift I s →
      ∃ t ∈ frontier, shiftReducedCost I dual t ≤ shiftReducedCost I dual s) ∧
      ((∃ s : Finset I.legs, IsFeasibleShift I s ∧ shiftReducedCost I dual s < 0) ↔
        ∃ t ∈ frontier, shiftReducedCost I dual t < 0) := by
  have hcover : ∀ s : Finset I.legs, IsFeasibleShift I s →
      ∃ t ∈ frontier, shiftReducedCost I dual t ≤ shiftReducedCost I dual s := fun s hs_feas => by
    rcases hfront_dom s hs_feas with hmem | ⟨t, ht_mem, hdom⟩
    · exact ⟨s, hmem, le_rfl⟩
    · obtain ⟨hs, hcs, _⟩ := (isFeasibleShift_def I s).mp hs_feas
      obtain ⟨ht, hct, _⟩ := (isFeasibleShift_def I t).mp (hfront_feas t ht_mem)
      have hs_c := (pathTargetLabel_eq_shift_and_accepts_iff hs hcs dual).2.2.2.2.1
      have ht_c := (pathTargetLabel_eq_shift_and_accepts_iff ht hct dual).2.2.2.2.1
      exact ⟨t, ht_mem, by
        rw [shiftReducedCost_def, shiftReducedCost_def, ← ht_c, ← hs_c]
        exact hdom.2.2.2.2.2.2.2.2.2.2.1⟩
  refine ⟨hcover, ⟨fun ⟨s, hs, hlt⟩ => ?_, fun ⟨t, ht, hlt⟩ => ⟨t, hfront_feas t ht, hlt⟩⟩⟩
  obtain ⟨t, ht, hle⟩ := hcover s hs; exact ⟨t, ht, lt_of_le_of_lt hle hlt⟩

/-! ### 3. Strict Domination-Power Separation and Shift-Level Dominance Counterexamples -/

private noncomputable def mkDepotInst (endWk : ℝ) (hew : 0 ≤ endWk) (L : List BusLeg)
    (hdur : ∀ l ∈ L, l.startTime < l.endTime) (hpos : ∀ l ∈ L, l.startPos = 0 ∧ l.endPos = 0)
    (hpw : L.Pairwise (fun a b => a.tour = b.tour → a.endTime ≤ b.startTime)) : BDSPInstance where
  positions := {0}
  dist _ _ := 0
  startWork _ := 0
  endWork _ := endWk
  legs := by classical exact L.toFinset
  startPos_mem l hl := by classical simp [(hpos l (List.mem_toFinset.mp hl)).1]
  endPos_mem l hl := by classical simp [(hpos l (List.mem_toFinset.mp hl)).2]
  startTime_lt_endTime l hl := by classical exact hdur l (List.mem_toFinset.mp hl)
  same_tour_disjoint l₁ h₁ l₂ h₂ hne ht := by
    classical
    let P : BusLeg → BusLeg → Prop := fun a b =>
      a.tour = b.tour → Disjoint (Set.Ioo a.startTime a.endTime) (Set.Ioo b.startTime b.endTime)
    have hP : L.Pairwise P := hpw.imp fun {a b} h hab => Set.disjoint_left.mpr fun t ha hb => by
      rw [Set.mem_Ioo] at ha hb; linarith [ha.2, hb.1, h hab]
    exact @List.Pairwise.forall _ P L ⟨fun _ _ h hab => (h hab.symm).symm⟩ hP
      _ (List.mem_toFinset.mp h₁) _ (List.mem_toFinset.mp h₂) hne ht
  startWork_nonneg _ _ := le_rfl
  endWork_nonneg _ _ := hew
  dist_nonneg _ _ _ _ := le_rfl

private theorem rdb_iff (g : ℝ) (b15 b20 : ℕ) :
    resetsDriveBlock g b15 b20 ↔ 30 ≤ g ∨ (20 ≤ g ∧ 1 ≤ b20) ∨ (15 ≤ g ∧ 2 ≤ b15) := Iff.rfl
private theorem b15_eq (g : ℝ) (n : ℕ) :
    stepB15 g n = by classical exact if 15 ≤ g then n + 1 else n := rfl
private theorem b20_eq (g : ℝ) (n : ℕ) :
    stepB20 g n = by classical exact if 20 ≤ g then n + 1 else n := rfl
private theorem us_eq (r : ℝ) : unpaidStep r = by classical exact if 15 ≤ r then r else 0 := rfl

private theorem depot_source {endWk hew L hdur hpos hpw} {cap : ℝ} (hcap : 0 ≤ cap)
    (ref : Option ℝ) (l : (mkDepotInst endWk hew L hdur hpos hpw).legs) :
    extendLabel (mkDepotInst endWk hew L hdur hpos hpw) cap 0 ref .source (.leg l) initLabel =
      ⟨l.1.duration, l.1.duration, l.1.duration, 0, 0, l.1.duration, 0, false, 0, false,
        3 * l.1.duration, 3 * l.1.duration + 2 * max (390 - l.1.duration) 0⟩ := by
  rw [extendLabel_source_leg]
  simp only [initLabel_d, initLabel_s, initLabel_dc, initLabel_b15, initLabel_b20, initLabel_w,
    initLabel_r, initLabel_b30, initLabel_u, initLabel_bc30, initLabel_cost', min_eq_left hcap]
  ext <;> simp [mkDepotInst]

private theorem depot_leg {endWk hew L hdur hpos hpw} (cap : ℝ) (ref : Option ℝ)
    (i k : (mkDepotInst endWk hew L hdur hpos hpw).legs) (hg : legGap i.1 k.1 < 180)
    (x : RCSPPLabel) :
    extendLabel (mkDepotInst endWk hew L hdur hpos hpw) cap 0 ref (.leg i) (.leg k) x =
      by classical exact
        let g := legGap i.1 k.1
        let r_ik := if 15 ≤ g then g else 0
        let u' := min (x.u + unpaidStep (optWindowTrimmedRest 120 x.s i.1.endTime r_ik ref)) cap
        let dc' := if resetsDriveBlock g x.b15 x.b20 then k.1.duration else x.dc + k.1.duration
        let b15' := if resetsDriveBlock g x.b15 x.b20 then 0 else stepB15 g x.b15
        let b20' := if resetsDriveBlock g x.b15 x.b20 then 0 else stepB20 g x.b20
        let bc' := x.bc30 || decide (30 ≤ optWindowTrimmedRest 180 x.s i.1.endTime r_ik ref)
        let w' := x.w + x.u - u' + g + k.1.duration
        let c' := x.cost' + 2 * (x.u - u') + 3 * g + 30 * legTourChange i.1 k.1 + 3 * k.1.duration
        ⟨x.d + k.1.duration, x.s + g + k.1.duration, dc', b15', b20', w', min (x.r + r_ik) 45,
          x.b30 || decide (30 ≤ r_ik), u', bc', c', c' + 2 * max (390 - w') 0⟩ := by
  classical
  let I := mkDepotInst endWk hew L hdur hpos hpw
  have hp : i.1.endPos = k.1.startPos := by
    have h1 := I.endPos_mem i.1 i.2; have h2 := I.startPos_mem k.1 k.2
    simp [I, mkDepotInst] at h1 h2; omega
  have hpr : legPassiveRide I i.1 k.1 = 0 := legPassiveRide_same_pos I hp
  have hnsp : ¬ IsLegSplit I i.1 k.1 := fun h => by linarith [(isLegSplit_def I i.1 k.1).mp h, hpr]
  have hrem : legRemain I i.1 k.1 = legGap i.1 k.1 := by
    rw [legRemain_def, ite_eq_right hnsp, hpr, sub_zero]
  have hr : legRest I i.1 k.1 = if 15 ≤ legGap i.1 k.1 then legGap i.1 k.1 else 0 := by
    rw [legRest_def, hrem]
  have harc_c : arcCost I (.leg i) (.leg k) = 3 * legGap i.1 k.1 + 30 * legTourChange i.1 k.1 := by
    rw [arcCost_leg_leg, hrem, hpr, legSplitInd_def, ite_eq_right hnsp]; ring
  dsimp only [I] at hpr hrem hr harc_c
  rw [extendLabel_leg_leg]
  simp only [hr, hrem, hpr, harc_c, Pi.zero_apply]
  ext <;> simp <;> ring_nf

private theorem depot_target {endWk hew L hdur hpos hpw} {cap : ℝ}
    (ref : Option ℝ) (l : (mkDepotInst endWk hew L hdur hpos hpw).legs) (x : RCSPPLabel)
    (hu : x.u ≤ cap) :
    extendLabel (mkDepotInst endWk hew L hdur hpos hpw) cap 0 ref (.leg l) .target x =
      ⟨x.d, x.s + endWk, x.dc, x.b15, x.b20, x.w + endWk, min x.r 45, x.b30, x.u, x.bc30,
        x.cost' + 3 * endWk, (x.cost' + 3 * endWk) + 2 * max (390 - (x.w + endWk)) 0⟩ := by
  rw [extendLabel_leg_target, min_eq_left hu]
  ext <;> simp [mkDepotInst]

private theorem isNodeValidLabel_of_bounds {x : RCSPPLabel} (hd : x.d ≤ 540) (hs : x.s ≤ 840)
    (hdc : x.dc ≤ 240) (hw : x.w ≤ 600) (hr : 360 ≤ x.w → 15 ≤ x.r) : IsNodeValidLabel x := by
  rw [isNodeValidLabel_def]; exact ⟨hd, hs, hdc, hw, hr⟩

private theorem isTargetValidLabel_of_bounds {x : RCSPPLabel} (hnv : IsNodeValidLabel x)
    (hr45 : 540 < x.w → 45 ≤ x.r) (hb30 : 360 ≤ x.w → x.b30 = true) : IsTargetValidLabel x := by
  rw [isTargetValidLabel_def]; exact ⟨hnv, hr45, hb30⟩

private theorem twoLeg_allLabelsNodeValid {I : BDSPInstance}
    (step : RCSPPNode I → RCSPPNode I → RCSPPLabel → RCSPPLabel) (a m : I.legs) {l₀ l₁ : RCSPPLabel}
    (h₀ : step .source (.leg a) initLabel = l₀)
    (h₁ : propagateWalk step .source [.leg a, .leg m] initLabel = l₁)
    (hv₀ : IsNodeValidLabel l₀) (hv₁ : IsNodeValidLabel l₁) :
    AllLabelsNodeValid step .source [.leg a, .leg m] initLabel := by
  simp only [allLabelsNodeValid_cons, allLabelsNodeValid_nil]
  change IsNodeValidLabel initLabel ∧ IsNodeValidLabel (step .source (.leg a) initLabel) ∧
    IsNodeValidLabel (propagateWalk step .source [.leg a, .leg m] initLabel)
  rw [h₀, h₁]; exact ⟨isNodeValidLabel_initLabel, hv₀, hv₁⟩

/-- Strict domination-power separation on distinct reachable labels of a genuine `BDSPInstance`:
two valid 2-leg prefix paths `[a₁, m]` and `[b₁, m]` ending at `.leg m` (differing only by a
tour-change penalty on `[b₁, m]` and sharing 30 minutes of 2-hour unpaid rest) produce node-valid
labels satisfying `DominatesPartitionedRepaired x y`, whereas `¬ DominatesSingleGraph x y` because
`x.w + x.u > y.w`. -/
theorem dominatesPartitionedRepaired_strict_witness :
    ∃ (I : BDSPInstance) (a₁ b₁ m : I.legs), a₁ ≠ b₁ ∧
      let step := extendLabel I 60 0 none
      let x := propagateWalk step .source [.leg a₁, .leg m] initLabel
      let y := propagateWalk step .source [.leg b₁, .leg m] initLabel
      IsRCSPPShiftPath I [a₁, m] ∧ IsRCSPPShiftPath I [b₁, m] ∧
        AllLabelsNodeValid step .source [.leg a₁, .leg m] initLabel ∧
        AllLabelsNodeValid step .source [.leg b₁, .leg m] initLabel ∧
        x ≠ y ∧ DominatesPartitionedRepaired x y ∧ ¬ DominatesSingleGraph x y := by
  let la1 : BusLeg := ⟨0, 0, 0, 0, 120⟩
  let lb1 : BusLeg := ⟨1, 0, 0, 0, 120⟩
  let lm : BusLeg := ⟨0, 0, 0, 150, 210⟩
  let I := mkDepotInst 0 le_rfl [la1, lb1, lm]
    (by simp [la1, lb1, lm]; norm_num) (by simp [la1, lb1, lm])
    (by simp [la1, lb1, lm]; norm_num)
  let a₁ : I.legs := ⟨la1, by classical simp [I, mkDepotInst]⟩
  let b₁ : I.legs := ⟨lb1, by classical simp [I, mkDepotInst]⟩
  let m : I.legs := ⟨lm, by classical simp [I, mkDepotInst]⟩
  have hab_ne : a₁ ≠ b₁ := fun h => by
    have ht : (0 : ℕ) = 1 := congrArg (fun z : I.legs => z.1.tour) h; omega
  have hp_a : IsRCSPPShiftPath I [a₁, m] := by
    rw [isRCSPPShiftPath_def]; refine ⟨List.cons_ne_nil _ _, ?_⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, canChainLegs_def]
    norm_num [I, mkDepotInst, a₁, m, la1, lm]
  have hp_b : IsRCSPPShiftPath I [b₁, m] := by
    rw [isRCSPPShiftPath_def]; refine ⟨List.cons_ne_nil _ _, ?_⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, canChainLegs_def]
    norm_num [I, mkDepotInst, b₁, m, lb1, lm]
  refine ⟨I, a₁, b₁, m, hab_ne, ?_⟩
  let step := extendLabel I 60 0 none
  let x₀ := step .source (.leg a₁) initLabel
  let x := propagateWalk step .source [.leg a₁, .leg m] initLabel
  let y₀ := step .source (.leg b₁) initLabel
  let y := propagateWalk step .source [.leg b₁, .leg m] initLabel
  have hx₀ : x₀ = ⟨120, 120, 120, 0, 0, 120, 0, false, 0, false, 360, 900⟩ := by
    dsimp only [x₀, step]; rw [depot_source (by norm_num)]
    ext <;> norm_num [a₁, la1, BusLeg.duration_def]
  have hx : x = ⟨180, 210, 60, 0, 0, 180, 30, true, 30, false, 570, 990⟩ := by
    dsimp only [x, step]; rw [propagateWalk_cons, propagateWalk_cons, propagateWalk_nil,
      depot_source (by norm_num),
      depot_leg 60 none a₁ m (by rw [legGap_def]; norm_num [a₁, m, la1, lm])]
    ext <;> simp only [rdb_iff, b15_eq, b20_eq, us_eq, optWindowTrimmedRest_none,
      a₁, m, la1, lm, legGap_def, legTourChange_def, BusLeg.duration_def] <;> norm_num
  have hy₀ : y₀ = ⟨120, 120, 120, 0, 0, 120, 0, false, 0, false, 360, 900⟩ := by
    dsimp only [y₀, step]; rw [depot_source (by norm_num)]
    ext <;> norm_num [b₁, lb1, BusLeg.duration_def]
  have hy : y = ⟨180, 210, 60, 0, 0, 180, 30, true, 30, false, 600, 1020⟩ := by
    dsimp only [y, step]; rw [propagateWalk_cons, propagateWalk_cons, propagateWalk_nil,
      depot_source (by norm_num),
      depot_leg 60 none b₁ m (by rw [legGap_def]; norm_num [b₁, m, lb1, lm])]
    ext <;> simp only [rdb_iff, b15_eq, b20_eq, us_eq, optWindowTrimmedRest_none,
      b₁, m, lb1, lm, legGap_def, legTourChange_def, BusLeg.duration_def] <;> norm_num
  have hnv_x : AllLabelsNodeValid step .source [.leg a₁, .leg m] initLabel :=
    twoLeg_allLabelsNodeValid step a₁ m hx₀ hx
      (by apply isNodeValidLabel_of_bounds <;> norm_num)
      (by apply isNodeValidLabel_of_bounds <;> norm_num)
  have hnv_y : AllLabelsNodeValid step .source [.leg b₁, .leg m] initLabel :=
    twoLeg_allLabelsNodeValid step b₁ m hy₀ hy
      (by apply isNodeValidLabel_of_bounds <;> norm_num)
      (by apply isNodeValidLabel_of_bounds <;> norm_num)
  refine ⟨hp_a, hp_b, hnv_x, hnv_y, fun hxy => (by
      have hc : (990 : ℝ) = 1020 := congrArg RCSPPLabel.cost (hx.symm.trans (hxy.trans hy))
      norm_num at hc), ?_, ?_⟩
  · change DominatesPartitionedRepaired x y
    rw [hx, hy, dominatesPartitionedRepaired_def, dominatesPartitioned_def]; norm_num
  · change ¬ DominatesSingleGraph x y
    rw [hx, hy, dominatesSingleGraph_def]; norm_num

/-- Shift-level counterexample on a genuine `BDSPInstance` to `b15_x ≥ b15_y` and `b20_x ≥ b20_y`
in single-graph dominance (even when `x.s = y.s` holds!): along valid RCSPP paths `[a₁, m, n₁, n₂]`
and `[b₁, m, n₁, n₂]`, node-valid prefix labels at `.leg m` satisfy both `DominatesSingleGraph x y`
and `DominatesPartitioned x y`, yet `[b₁, m, n₁, n₂]` is globally feasible (`IsFeasibleShift`)
whereas `[a₁, m, n₁, n₂]` resets early and violates `maxDriveBlock = 240` (`¬ IsFeasibleShift`). -/
theorem dominatesSingleGraph_b15_counterexample :
    ∃ (I : BDSPInstance) (a₁ b₁ m n₁ n₂ : I.legs),
      let step := extendLabel I 0 0 (some n₂.1.endTime)
      let x := propagateWalk step .source [.leg a₁, .leg m] initLabel
      let y := propagateWalk step .source [.leg b₁, .leg m] initLabel
      IsRCSPPShiftPath I [a₁, m, n₁, n₂] ∧ IsRCSPPShiftPath I [b₁, m, n₁, n₂] ∧
        AllLabelsNodeValid step .source [.leg a₁, .leg m] initLabel ∧
        AllLabelsNodeValid step .source [.leg b₁, .leg m] initLabel ∧
        x.s = y.s ∧ DominatesSingleGraph x y ∧ DominatesPartitioned x y ∧
        IsFeasibleShift I ([b₁, m, n₁, n₂].toFinset) ∧
        ¬ IsFeasibleShift I ([a₁, m, n₁, n₂].toFinset) := by
  let la1 : BusLeg := ⟨0, 0, 0, 20, 30⟩
  let lm : BusLeg := ⟨0, 0, 0, 50, 60⟩
  let ln1 : BusLeg := ⟨0, 0, 0, 80, 210⟩
  let ln2 : BusLeg := ⟨0, 0, 0, 230, 350⟩
  let lb1 : BusLeg := ⟨1, 0, 0, 20, 50⟩
  let I := mkDepotInst 0 le_rfl [la1, lm, ln1, ln2, lb1]
    (by simp [la1, lm, ln1, ln2, lb1]; norm_num)
    (by simp [la1, lm, ln1, ln2, lb1]) (by simp [la1, lm, ln1, ln2, lb1]; norm_num)
  let a₁ : I.legs := ⟨la1, by classical simp [I, mkDepotInst]⟩
  let b₁ : I.legs := ⟨lb1, by classical simp [I, mkDepotInst]⟩
  let m : I.legs := ⟨lm, by classical simp [I, mkDepotInst]⟩
  let n₁ : I.legs := ⟨ln1, by classical simp [I, mkDepotInst]⟩
  let n₂ : I.legs := ⟨ln2, by classical simp [I, mkDepotInst]⟩
  refine ⟨I, a₁, b₁, m, n₁, n₂, ?_⟩
  let ref : Option ℝ := some n₂.1.endTime
  let step := extendLabel I 0 0 ref
  let x₀ := step .source (.leg a₁) initLabel
  let x := propagateWalk step .source [.leg a₁, .leg m] initLabel
  let y₀ := step .source (.leg b₁) initLabel
  let y := step (.leg b₁) (.leg m) y₀
  let y₁ := step (.leg m) (.leg n₁) y
  let y₂ := step (.leg n₁) (.leg n₂) y₁
  have hx₀ : x₀ = ⟨10, 10, 10, 0, 0, 10, 0, false, 0, false, 30, 790⟩ := by
    dsimp only [x₀, step]; rw [depot_source le_rfl]
    ext <;> norm_num [a₁, la1, BusLeg.duration_def]
  have hx : x = ⟨20, 40, 20, 1, 1, 40, 20, false, 0, false, 120, 820⟩ := by
    dsimp only [x, step]; rw [propagateWalk_cons, propagateWalk_cons, propagateWalk_nil,
      depot_source le_rfl, depot_leg 0 ref a₁ m (by rw [legGap_def]; norm_num [a₁, m, la1, lm])]
    ext <;> simp only [rdb_iff, b15_eq, b20_eq, us_eq, optWindowTrimmedRest_some,
      windowTrimmedRest_def, ref, a₁, m, n₂, la1, lm, ln2, legGap_def, legTourChange_def,
      BusLeg.duration_def] <;> norm_num
  have hy₀ : y₀ = ⟨30, 30, 30, 0, 0, 30, 0, false, 0, false, 90, 810⟩ := by
    dsimp only [y₀, step]; rw [depot_source le_rfl]
    ext <;> norm_num [b₁, lb1, BusLeg.duration_def]
  have hy : y = ⟨40, 40, 40, 0, 0, 40, 0, false, 0, false, 150, 850⟩ := by
    dsimp only [y]; rw [hy₀]; dsimp only [step]
    rw [depot_leg 0 ref b₁ m (by rw [legGap_def]; norm_num [b₁, m, lb1, lm])]
    ext <;> simp only [rdb_iff, b15_eq, b20_eq, us_eq, optWindowTrimmedRest_some,
      windowTrimmedRest_def, ref, b₁, m, n₂, lb1, lm, ln2, legGap_def, legTourChange_def,
      BusLeg.duration_def] <;> norm_num
  have hnv_x : AllLabelsNodeValid step .source [.leg a₁, .leg m] initLabel :=
    twoLeg_allLabelsNodeValid step a₁ m hx₀ hx
      (by apply isNodeValidLabel_of_bounds <;> norm_num)
      (by apply isNodeValidLabel_of_bounds <;> norm_num)
  have hnv_y : AllLabelsNodeValid step .source [.leg b₁, .leg m] initLabel :=
    twoLeg_allLabelsNodeValid step b₁ m hy₀ hy
      (by apply isNodeValidLabel_of_bounds <;> norm_num)
      (by apply isNodeValidLabel_of_bounds <;> norm_num)
  have hy₁ : y₁ = ⟨170, 190, 170, 1, 1, 190, 20, false, 0, false, 600, 1000⟩ := by
    dsimp only [y₁]; rw [hy]; dsimp only [step]
    rw [depot_leg 0 ref m n₁ (by rw [legGap_def]; norm_num [m, n₁, lm, ln1])]
    ext <;> simp only [rdb_iff, b15_eq, b20_eq, us_eq, optWindowTrimmedRest_some,
      windowTrimmedRest_def, ref, m, n₁, n₂, lm, ln1, ln2, legGap_def, legTourChange_def,
      BusLeg.duration_def] <;> norm_num
  have hy₂ : y₂ = ⟨290, 330, 120, 0, 0, 330, 40, false, 0, false, 1020, 1140⟩ := by
    dsimp only [y₂]; rw [hy₁]; dsimp only [step]
    rw [depot_leg 0 ref n₁ n₂ (by rw [legGap_def]; norm_num [n₁, n₂, ln1, ln2])]
    ext <;> simp only [rdb_iff, b15_eq, b20_eq, us_eq, optWindowTrimmedRest_some,
      windowTrimmedRest_def, ref, n₁, n₂, ln1, ln2, legGap_def, legTourChange_def,
      BusLeg.duration_def] <;> norm_num
  have hy₃ : step (.leg n₂) .target y₂ =
      ⟨290, 330, 120, 0, 0, 330, 40, false, 0, false, 1020, 1140⟩ := by
    dsimp only [step]; rw [hy₂, depot_target ref n₂ _ (by norm_num)]; ext <;> norm_num
  have hdom_sg : DominatesSingleGraph x y := by
    rw [hx, hy, dominatesSingleGraph_def]; norm_num
  have hdom_part : DominatesPartitioned x y :=
    dominatesSingleGraph_imp_dominatesPartitioned (by rw [hx]) (by rw [hy]) hdom_sg
  have hp_b : IsRCSPPShiftPath I [b₁, m, n₁, n₂] := by
    rw [isRCSPPShiftPath_def]; refine ⟨List.cons_ne_nil _ _, ?_⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, canChainLegs_def]
    norm_num [I, mkDepotInst, b₁, m, n₁, n₂, lb1, lm, ln1, ln2]
  have hp_a : IsRCSPPShiftPath I [a₁, m, n₁, n₂] := by
    rw [isRCSPPShiftPath_def]; refine ⟨List.cons_ne_nil _ _, ?_⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, canChainLegs_def]
    norm_num [I, mkDepotInst, a₁, m, n₁, n₂, la1, lm, ln1, ln2]
  have hlist_b := shiftLegList_toFinset_of_isRCSPPShiftPath hp_b
  have hlist_a := shiftLegList_toFinset_of_isRCSPPShiftPath hp_a
  obtain ⟨hs_b, hc_b⟩ := (isRCSPPShiftPath_shiftLegList_iff I [b₁, m, n₁, n₂].toFinset).mp
    (by rwa [hlist_b])
  obtain ⟨hs_a, hc_a⟩ := (isRCSPPShiftPath_shiftLegList_iff I [a₁, m, n₁, n₂].toFinset).mp
    (by rwa [hlist_a])
  have hend_b : shiftLastLegEnd I [b₁, m, n₁, n₂].toFinset = n₂.1.endTime := by
    rw [show shiftLastLegEnd I [b₁, m, n₁, n₂].toFinset =
        (shiftLastLeg I [b₁, m, n₁, n₂].toFinset hs_b).1.endTime from dite_eq_left hs_b,
      ← shiftLegList_getLast_eq hs_b (List.cons_ne_nil _ _) hlist_b]
    rfl
  have hend_a : shiftLastLegEnd I [a₁, m, n₁, n₂].toFinset = n₂.1.endTime := by
    rw [show shiftLastLegEnd I [a₁, m, n₁, n₂].toFinset =
        (shiftLastLeg I [a₁, m, n₁, n₂].toFinset hs_a).1.endTime from dite_eq_left hs_a,
      ← shiftLegList_getLast_eq hs_a (List.cons_ne_nil _ _) hlist_a]
    rfl
  have hflags_b := pathTargetLabel_restFlags_iff hs_b hc_b 0 0
  rw [hlist_b, hend_b] at hflags_b
  have hzb_eq : pathTargetLabel step [b₁, m, n₁, n₂] = step (.leg n₂) .target y₂ := rfl
  have hcap_b : unpaidCap I [b₁, m, n₁, n₂].toFinset = 0 :=
    unpaidCap_eq_zero_of_not_hasRest30 fun h30 => by
      have ht := hflags_b.1.mpr h30; rw [hzb_eq, hy₃] at ht; cases ht
  have hacc_b : AcceptsShiftPath step [b₁, m, n₁, n₂] := by
    rw [acceptsShiftPath_def, hzb_eq]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      allLabelsNodeValid_cons, allLabelsNodeValid_nil]
    change (IsNodeValidLabel initLabel ∧ IsNodeValidLabel y₀ ∧ IsNodeValidLabel y ∧
        IsNodeValidLabel y₁ ∧ IsNodeValidLabel y₂ ∧ IsNodeValidLabel (step (.leg n₂) .target y₂)) ∧
      IsTargetValidLabel (step (.leg n₂) .target y₂)
    rw [hy₃, hy₂, hy₁, hy, hy₀]
    refine ⟨⟨isNodeValidLabel_initLabel, ?_, ?_, ?_, ?_, ?_⟩,
      isTargetValidLabel_of_bounds ?_ (fun h => by norm_num at h) (fun h => by norm_num at h)⟩ <;>
      apply isNodeValidLabel_of_bounds <;> norm_num
  have hfeas_b : IsFeasibleShift I [b₁, m, n₁, n₂].toFinset := by
    refine (pathTargetLabel_eq_shift_and_accepts_iff hs_b hc_b 0).2.2.2.2.2.mp ?_
    rwa [hlist_b, hcap_b, hend_b]
  have hnfeas_a : ¬ IsFeasibleShift I [a₁, m, n₁, n₂].toFinset := fun hfeas_a => by
    let x₁ := step (.leg m) (.leg n₁) x
    have hx₁ : x₁ = ⟨150, 190, 130, 0, 0, 190, 40, false, 0, false, 570, 970⟩ := by
      dsimp only [x₁, step]; rw [hx]
      rw [depot_leg 0 ref m n₁ (by rw [legGap_def]; norm_num [m, n₁, lm, ln1])]
      ext <;> simp only [rdb_iff, b15_eq, b20_eq, us_eq, optWindowTrimmedRest_some,
        windowTrimmedRest_def, ref, m, n₁, n₂, lm, ln1, ln2, legGap_def, legTourChange_def,
        BusLeg.duration_def] <;> norm_num
    let x₂ := step (.leg n₁) (.leg n₂) x₁
    have hx₂ : x₂ = ⟨270, 330, 250, 1, 1, 330, 45, false, 0, false, 990, 1110⟩ := by
      dsimp only [x₂, step]; rw [hx₁]
      rw [depot_leg 0 ref n₁ n₂ (by rw [legGap_def]; norm_num [n₁, n₂, ln1, ln2])]
      ext <;> simp only [rdb_iff, b15_eq, b20_eq, us_eq, optWindowTrimmedRest_some,
        windowTrimmedRest_def, ref, n₁, n₂, ln1, ln2, legGap_def, legTourChange_def,
        BusLeg.duration_def] <;> norm_num
    have hx₃ : step (.leg n₂) .target x₂ =
        ⟨270, 330, 250, 1, 1, 330, 45, false, 0, false, 990, 1110⟩ := by
      dsimp only [step]; rw [hx₂, depot_target ref n₂ _ (by norm_num)]; ext <;> norm_num
    have hflags_a := pathTargetLabel_restFlags_iff hs_a hc_a 0 0
    rw [hlist_a, hend_a] at hflags_a
    have hza_eq : pathTargetLabel step [a₁, m, n₁, n₂] = step (.leg n₂) .target x₂ := rfl
    have hcap_a : unpaidCap I [a₁, m, n₁, n₂].toFinset = 0 :=
      unpaidCap_eq_zero_of_not_hasRest30 fun h30 => by
        have ht := hflags_a.1.mpr h30; rw [hza_eq, hx₃] at ht; cases ht
    have hacc_a := (pathTargetLabel_eq_shift_and_accepts_iff hs_a hc_a 0).2.2.2.2.2.mpr hfeas_a
    rw [hlist_a, hcap_a, hend_a, acceptsShiftPath_def] at hacc_a
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      allLabelsNodeValid_cons] at hacc_a
    have hdc_le : x₂.dc ≤ 240 := by
      have hnv : IsNodeValidLabel x₂ := hacc_a.1.2.2.2.2.1
      rw [isNodeValidLabel_def] at hnv; exact hnv.2.2.1
    rw [hx₂] at hdc_le; norm_num at hdc_le
  exact ⟨hp_a, hp_b, hnv_x, hnv_y, by change x.s = y.s; rw [hx, hy], hdom_sg, hdom_part,
    hfeas_b, hnfeas_a⟩

/-- Shift-level counterexample on a genuine `BDSPInstance` to omitting `x.s = y.s ∨ 180 ≤ x.s` in
single-graph dominance (even when `x.b15 = y.b15 ∧ x.b20 = y.b20` holds!): along valid RCSPP paths
`[p₁, m, n₁, n₂]` and `[p₂, m, n₁, n₂]`, node-valid prefix labels at `.leg m` (`s_x = 140`,
`s_y = 155`) satisfy both `DominatesSingleGraph x y` and `DominatesPartitioned x y`, yet
`[p₂, m, n₁, n₂]` attains a centered 30-minute break (`hasCenteredRest30`, `unpaidCap = 90`,
net work `600 ≤ 600`, `IsFeasibleShift`), whereas `[p₁, m, n₁, n₂]` loses centeredness
(`unpaidCap = 60`, net work `615 > 600`, `¬ IsFeasibleShift`). -/
theorem dominatesSingleGraph_span_counterexample :
    ∃ (I : BDSPInstance) (p₁ p₂ m n₁ n₂ : I.legs),
      let step := extendLabel I 90 0 (some n₂.1.endTime)
      let x := propagateWalk step .source [.leg p₁, .leg m] initLabel
      let y := propagateWalk step .source [.leg p₂, .leg m] initLabel
      IsRCSPPShiftPath I [p₁, m, n₁, n₂] ∧ IsRCSPPShiftPath I [p₂, m, n₁, n₂] ∧
        AllLabelsNodeValid step .source [.leg p₁, .leg m] initLabel ∧
        AllLabelsNodeValid step .source [.leg p₂, .leg m] initLabel ∧
        hasCenteredRest30 I ([p₂, m, n₁, n₂].toFinset) ∧
        x.b15 = y.b15 ∧ x.b20 = y.b20 ∧ DominatesSingleGraph x y ∧ DominatesPartitioned x y ∧
        IsFeasibleShift I ([p₂, m, n₁, n₂].toFinset) ∧
        ¬ IsFeasibleShift I ([p₁, m, n₁, n₂].toFinset) := by
  let lp1 : BusLeg := ⟨0, 0, 0, 15, 140⟩
  let lm : BusLeg := ⟨0, 0, 0, 140, 155⟩
  let ln1 : BusLeg := ⟨0, 0, 0, 210, 440⟩
  let ln2 : BusLeg := ⟨0, 0, 0, 610, 620⟩
  let lp2 : BusLeg := ⟨1, 0, 0, 0, 140⟩
  let I := mkDepotInst 70 (by norm_num) [lp1, lm, ln1, ln2, lp2]
    (by simp [lp1, lm, ln1, ln2, lp2]; norm_num)
    (by simp [lp1, lm, ln1, ln2, lp2]) (by simp [lp1, lm, ln1, ln2, lp2]; norm_num)
  let p₁ : I.legs := ⟨lp1, by classical simp [I, mkDepotInst]⟩
  let p₂ : I.legs := ⟨lp2, by classical simp [I, mkDepotInst]⟩
  let m : I.legs := ⟨lm, by classical simp [I, mkDepotInst]⟩
  let n₁ : I.legs := ⟨ln1, by classical simp [I, mkDepotInst]⟩
  let n₂ : I.legs := ⟨ln2, by classical simp [I, mkDepotInst]⟩
  refine ⟨I, p₁, p₂, m, n₁, n₂, ?_⟩
  let ref : Option ℝ := some n₂.1.endTime
  let step90 := extendLabel I 90 0 ref
  let x₀ := step90 .source (.leg p₁) initLabel
  let x := propagateWalk step90 .source [.leg p₁, .leg m] initLabel
  let y₀ := step90 .source (.leg p₂) initLabel
  let y := step90 (.leg p₂) (.leg m) y₀
  let y₁ := step90 (.leg m) (.leg n₁) y
  let y₂ := step90 (.leg n₁) (.leg n₂) y₁
  have hx₀ : x₀ = ⟨125, 125, 125, 0, 0, 125, 0, false, 0, false, 375, 905⟩ := by
    dsimp only [x₀, step90]; rw [depot_source (by norm_num)]
    ext <;> norm_num [p₁, lp1, BusLeg.duration_def]
  have hx : x = ⟨140, 140, 140, 0, 0, 140, 0, false, 0, false, 420, 920⟩ := by
    dsimp only [x, step90]; rw [propagateWalk_cons, propagateWalk_cons, propagateWalk_nil,
      depot_source (by norm_num),
      depot_leg 90 ref p₁ m (by rw [legGap_def]; norm_num [p₁, m, lp1, lm])]
    ext <;> simp only [rdb_iff, b15_eq, b20_eq, us_eq, optWindowTrimmedRest_some,
      windowTrimmedRest_def, ref, p₁, m, n₂, lp1, lm, ln2, legGap_def, legTourChange_def,
      BusLeg.duration_def] <;> norm_num
  have hy₀ : y₀ = ⟨140, 140, 140, 0, 0, 140, 0, false, 0, false, 420, 920⟩ := by
    dsimp only [y₀, step90]; rw [depot_source (by norm_num)]
    ext <;> norm_num [p₂, lp2, BusLeg.duration_def]
  have hy : y = ⟨155, 155, 155, 0, 0, 155, 0, false, 0, false, 495, 965⟩ := by
    dsimp only [y]; rw [hy₀]; dsimp only [step90]
    rw [depot_leg 90 ref p₂ m (by rw [legGap_def]; norm_num [p₂, m, lp2, lm])]
    ext <;> simp only [rdb_iff, b15_eq, b20_eq, us_eq, optWindowTrimmedRest_some,
      windowTrimmedRest_def, ref, p₂, m, n₂, lp2, lm, ln2, legGap_def, legTourChange_def,
      BusLeg.duration_def] <;> norm_num
  have hnv_x : AllLabelsNodeValid step90 .source [.leg p₁, .leg m] initLabel :=
    twoLeg_allLabelsNodeValid step90 p₁ m hx₀ hx
      (by apply isNodeValidLabel_of_bounds <;> norm_num)
      (by apply isNodeValidLabel_of_bounds <;> norm_num)
  have hnv_y : AllLabelsNodeValid step90 .source [.leg p₂, .leg m] initLabel :=
    twoLeg_allLabelsNodeValid step90 p₂ m hy₀ hy
      (by apply isNodeValidLabel_of_bounds <;> norm_num)
      (by apply isNodeValidLabel_of_bounds <;> norm_num)
  have hy₁ : y₁ = ⟨385, 440, 230, 0, 0, 385, 45, true, 55, true, 1240, 1250⟩ := by
    dsimp only [y₁]; rw [hy]; dsimp only [step90]
    rw [depot_leg 90 ref m n₁ (by rw [legGap_def]; norm_num [m, n₁, lm, ln1])]
    ext <;> simp only [rdb_iff, b15_eq, b20_eq, us_eq, optWindowTrimmedRest_some,
      windowTrimmedRest_def, ref, m, n₁, n₂, lm, ln1, ln2, legGap_def, legTourChange_def,
      BusLeg.duration_def] <;> norm_num
  have hy₂ : y₂ = ⟨395, 620, 10, 0, 0, 530, 45, true, 90, true, 1710, 1710⟩ := by
    dsimp only [y₂]; rw [hy₁]; dsimp only [step90]
    rw [depot_leg 90 ref n₁ n₂ (by rw [legGap_def]; norm_num [n₁, n₂, ln1, ln2])]
    ext <;> simp only [rdb_iff, b15_eq, b20_eq, us_eq, optWindowTrimmedRest_some,
      windowTrimmedRest_def, ref, n₁, n₂, ln1, ln2, legGap_def, legTourChange_def,
      BusLeg.duration_def] <;> norm_num
  have hy₃ : step90 (.leg n₂) .target y₂ =
      ⟨395, 690, 10, 0, 0, 600, 45, true, 90, true, 1920, 1920⟩ := by
    dsimp only [step90]; rw [hy₂, depot_target ref n₂ _ (by norm_num)]; ext <;> norm_num
  have hdom_sg : DominatesSingleGraph x y := by
    rw [hx, hy, dominatesSingleGraph_def]; norm_num
  have hdom_part : DominatesPartitioned x y :=
    dominatesSingleGraph_imp_dominatesPartitioned (by rw [hx]) (by rw [hy]) hdom_sg
  have hp_y : IsRCSPPShiftPath I [p₂, m, n₁, n₂] := by
    rw [isRCSPPShiftPath_def]; refine ⟨List.cons_ne_nil _ _, ?_⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, canChainLegs_def]
    norm_num [I, mkDepotInst, p₂, m, n₁, n₂, lp2, lm, ln1, ln2]
  have hp_x : IsRCSPPShiftPath I [p₁, m, n₁, n₂] := by
    rw [isRCSPPShiftPath_def]; refine ⟨List.cons_ne_nil _ _, ?_⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, canChainLegs_def]
    norm_num [I, mkDepotInst, p₁, m, n₁, n₂, lp1, lm, ln1, ln2]
  have hlist_y := shiftLegList_toFinset_of_isRCSPPShiftPath hp_y
  have hlist_x := shiftLegList_toFinset_of_isRCSPPShiftPath hp_x
  obtain ⟨hs_y, hc_y⟩ := (isRCSPPShiftPath_shiftLegList_iff I [p₂, m, n₁, n₂].toFinset).mp
    (by rwa [hlist_y])
  obtain ⟨hs_x, hc_x⟩ := (isRCSPPShiftPath_shiftLegList_iff I [p₁, m, n₁, n₂].toFinset).mp
    (by rwa [hlist_x])
  have hend_y : shiftLastLegEnd I [p₂, m, n₁, n₂].toFinset = n₂.1.endTime := by
    rw [show shiftLastLegEnd I [p₂, m, n₁, n₂].toFinset =
        (shiftLastLeg I [p₂, m, n₁, n₂].toFinset hs_y).1.endTime from dite_eq_left hs_y,
      ← shiftLegList_getLast_eq hs_y (List.cons_ne_nil _ _) hlist_y]
    rfl
  have hend_x : shiftLastLegEnd I [p₁, m, n₁, n₂].toFinset = n₂.1.endTime := by
    rw [show shiftLastLegEnd I [p₁, m, n₁, n₂].toFinset =
        (shiftLastLeg I [p₁, m, n₁, n₂].toFinset hs_x).1.endTime from dite_eq_left hs_x,
      ← shiftLegList_getLast_eq hs_x (List.cons_ne_nil _ _) hlist_x]
    rfl
  have hflags_y := pathTargetLabel_restFlags_iff hs_y hc_y 90 0
  rw [hlist_y, hend_y] at hflags_y
  have hzy_eq : pathTargetLabel step90 [p₂, m, n₁, n₂] = step90 (.leg n₂) .target y₂ := rfl
  have hb30_y : hasRest30 I [p₂, m, n₁, n₂].toFinset := hflags_y.1.mp (by rw [hzy_eq, hy₃])
  have hbc30_y : hasCenteredRest30 I [p₂, m, n₁, n₂].toFinset :=
    hflags_y.2.mp (by rw [hzy_eq, hy₃])
  have hcap_y : unpaidCap I [p₂, m, n₁, n₂].toFinset = 90 :=
    unpaidCap_eq_ninety_of_centered hb30_y hbc30_y
  have hacc_y : AcceptsShiftPath step90 [p₂, m, n₁, n₂] := by
    rw [acceptsShiftPath_def, hzy_eq]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      allLabelsNodeValid_cons, allLabelsNodeValid_nil]
    change (IsNodeValidLabel initLabel ∧ IsNodeValidLabel y₀ ∧ IsNodeValidLabel y ∧
        IsNodeValidLabel y₁ ∧ IsNodeValidLabel y₂ ∧
        IsNodeValidLabel (step90 (.leg n₂) .target y₂)) ∧
      IsTargetValidLabel (step90 (.leg n₂) .target y₂)
    rw [hy₃, hy₂, hy₁, hy, hy₀]
    refine ⟨⟨isNodeValidLabel_initLabel, ?_, ?_, ?_, ?_, ?_⟩,
      isTargetValidLabel_of_bounds ?_ (fun _ => le_rfl) (fun _ => rfl)⟩ <;>
      apply isNodeValidLabel_of_bounds <;> norm_num
  have hfeas_y : IsFeasibleShift I [p₂, m, n₁, n₂].toFinset := by
    refine (pathTargetLabel_eq_shift_and_accepts_iff hs_y hc_y 0).2.2.2.2.2.mp ?_
    rwa [hlist_y, hcap_y, hend_y]
  have hnfeas_x : ¬ IsFeasibleShift I [p₁, m, n₁, n₂].toFinset := fun hfeas_x => by
    let step60 := extendLabel I 60 0 ref
    have hx60_0 : propagateWalk step60 .source [.leg p₁, .leg m] initLabel =
        ⟨140, 140, 140, 0, 0, 140, 0, false, 0, false, 420, 920⟩ := by
      dsimp only [step60]; rw [propagateWalk_cons, propagateWalk_cons, propagateWalk_nil,
        depot_source (by norm_num),
        depot_leg 60 ref p₁ m (by rw [legGap_def]; norm_num [p₁, m, lp1, lm])]
      ext <;> simp only [rdb_iff, b15_eq, b20_eq, us_eq, optWindowTrimmedRest_some,
        windowTrimmedRest_def, ref, p₁, m, n₂, lp1, lm, ln2, legGap_def, legTourChange_def,
        BusLeg.duration_def] <;> norm_num
    let x60_1 := step60 (.leg m) (.leg n₁)
      (propagateWalk step60 .source [.leg p₁, .leg m] initLabel)
    have hx60_1 : x60_1 = ⟨370, 425, 230, 0, 0, 370, 45, true, 55, false, 1165, 1205⟩ := by
      dsimp only [x60_1]; rw [hx60_0]; dsimp only [step60]
      rw [depot_leg 60 ref m n₁ (by rw [legGap_def]; norm_num [m, n₁, lm, ln1])]
      ext <;> simp only [rdb_iff, b15_eq, b20_eq, us_eq, optWindowTrimmedRest_some,
        windowTrimmedRest_def, ref, m, n₁, n₂, lm, ln1, ln2, legGap_def, legTourChange_def,
        BusLeg.duration_def] <;> norm_num
    let x60_2 := step60 (.leg n₁) (.leg n₂) x60_1
    have hx60_2 : x60_2 = ⟨380, 605, 10, 0, 0, 545, 45, true, 60, false, 1695, 1695⟩ := by
      dsimp only [x60_2]; rw [hx60_1]; dsimp only [step60]
      rw [depot_leg 60 ref n₁ n₂ (by rw [legGap_def]; norm_num [n₁, n₂, ln1, ln2])]
      ext <;> simp only [rdb_iff, b15_eq, b20_eq, us_eq, optWindowTrimmedRest_some,
        windowTrimmedRest_def, ref, n₁, n₂, ln1, ln2, legGap_def, legTourChange_def,
        BusLeg.duration_def] <;> norm_num
    have hx60_3 : step60 (.leg n₂) .target x60_2 =
        ⟨380, 675, 10, 0, 0, 615, 45, true, 60, false, 1905, 1905⟩ := by
      dsimp only [step60]; rw [hx60_2, depot_target ref n₂ _ (by norm_num)]; ext <;> norm_num
    have hflags_x := pathTargetLabel_restFlags_iff hs_x hc_x 60 0
    rw [hlist_x, hend_x] at hflags_x
    have hzx_eq : pathTargetLabel step60 [p₁, m, n₁, n₂] = step60 (.leg n₂) .target x60_2 := rfl
    have hb30_x : hasRest30 I [p₁, m, n₁, n₂].toFinset := hflags_x.1.mp (by rw [hzx_eq, hx60_3])
    have hnbc30_x : ¬ hasCenteredRest30 I [p₁, m, n₁, n₂].toFinset := fun hbc => by
      have htrue := hflags_x.2.mpr hbc; rw [hzx_eq, hx60_3] at htrue; cases htrue
    have hcap_x : unpaidCap I [p₁, m, n₁, n₂].toFinset = 60 :=
      unpaidCap_eq_sixty_of_uncentered hb30_x hnbc30_x
    have hzw := (pathTargetLabel_eq_shift_and_accepts_iff hs_x hc_x 0).2.2.2.1
    rw [hlist_x, hcap_x, hend_x, hzx_eq, hx60_3] at hzw
    have hw_le : shiftWorkTime I [p₁, m, n₁, n₂].toFinset ≤ 600 :=
      (isFeasibleShift_def I _).mp hfeas_x |>.2.2.2.2.1
    linarith
  exact ⟨hp_x, hp_y, hnv_x, hnv_y, hbc30_y, by change x.b15 = y.b15; rw [hx, hy],
    by change x.b20 = y.b20; rw [hx, hy], hdom_sg, hdom_part, hfeas_y, hnfeas_x⟩

end Papers.arxiv_2505_02485

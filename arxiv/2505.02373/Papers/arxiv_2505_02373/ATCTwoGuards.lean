module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Byeonguk Kang, Hwi Kim, Hee-Kap Ahn,
   "Guarding Terrains with Guards on a Line", arXiv:2505.02373,
   https://arxiv.org/abs/2505.02373. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2505_02373.ATCTwoAlgebra

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Optimal Two-Guard Altitude Terrain Cover (Theorem 1)

This file formalizes **Theorem 1** (`thm:ATC_two`, `main.tex:697-715`): given a terrain $T$ with
$n$ vertices, the Altitude Terrain Cover problem for $k = 2$ can be solved in $O(n \log n)$ time.

## Main definitions

- `Papers.arxiv_2505_02373.Terrain.solveATCTwoM`: $O(n \log n)$ algorithm solving 2-guard ATC.

## Main results

- `Papers.arxiv_2505_02373.Terrain.solveATCTwoM_spec`, `solveATCTwoM_time`: exact optimality
  (`T.IsOptimalATC 2 h* G`) and $O(n \log n)$ tick bound (**Theorem 1**).
-/

public section

namespace Papers.arxiv_2505_02373

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM

namespace Terrain

variable (T : Terrain)

/-- **Theorem 1** (`thm:ATC_two`, `main.tex:697-715`): computes an optimal altitude `h*` and
exact 2-guard cover `G` on $L(h^*)$ for the Altitude Terrain Cover problem in $O(n \log n)$ time.
-/
noncomputable def solveATCTwoM : TimeM ℕ (ℝ × Finset (ℝ × ℝ)) := do
  let yT ← T.computeMaxYM
  let feas0 ← T.checkATCFeasibleM 2 yT
  if feas0 then
    let gs ← T.minGuardsAtAltitudeM yT
    ✓
    pure (yT, (gs.map (fun x => (x, yT))).toFinset)
  else
    let I0 ← T.computeFirstIntervalM 2
    let I1 ← T.computeSecondIntervalM 2 I0
    let hs := midRight I1.lo I1.hi
    let parL ← T.computeSptLeftM
    let parR ← T.computeSptRightM
    let peaksL ← T.scanLeftPeaksAuxM (I1.lineF.eval hs) hs 0 none #[]
    let peaksR ← T.scanRightPeaksAuxM (I1.lineG.eval hs) hs T.n le_rfl none #[]
    let ths ← T.scanTwoEdgeThresholdsM I1 hs parL parR peaksL peaksR 0 []
    let hStarWT ← listMaxWithTopM (I1.lo : WithTop ℝ) ths
    let hStar := hStarWT.untopD I1.lo
    let gs ← T.minGuardsAtAltitudeM hStar
    ✓
    pure (hStar, (gs.map (fun x => (x, hStar))).toFinset)

/-- Running time of `solveATCTwoM` (**Theorem 1**, `thm:ATC_two`, `main.tex:697-699`):
$O(n \log n)$ ticks (specifically at most `350 * T.n * (Nat.clog 2 (2 * T.n) + 1)`). -/
theorem solveATCTwoM_time :
    (T.solveATCTwoM).time ≤ 350 * T.n * (Nat.clog 2 (2 * T.n) + 1) := by
  unfold solveATCTwoM
  simp only [time_bind]
  have h1 := T.computeMaxYM_time
  have h2 := T.checkATCFeasibleM_time 2 ⟪T.computeMaxYM⟫
  have hn2 : 2 ≤ T.n := T.hn
  have hclog_pos : 1 ≤ Nat.clog 2 (2 * T.n) := Nat.clog_pos one_lt_two (by omega)
  have h200 : 200 * T.n ≤ 100 * T.n * (Nat.clog 2 (2 * T.n) + 1) := by
    calc 200 * T.n = 100 * T.n * 2 := by ring
      _ ≤ 100 * T.n * (Nat.clog 2 (2 * T.n) + 1) := Nat.mul_le_mul_left _ (by omega)
  by_cases hfeas : ⟪T.checkATCFeasibleM 2 ⟪T.computeMaxYM⟫⟫ = true
  · simp only [hfeas, ↓reduceIte, time_bind, time_tick, time_pure]
    have h3 := T.minGuardsAtAltitudeM_time ⟪T.computeMaxYM⟫
    have h350 : 100 * T.n * (Nat.clog 2 (2 * T.n) + 1) ≤
        350 * T.n * (Nat.clog 2 (2 * T.n) + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    omega
  · simp only [hfeas, Bool.false_eq_true, ↓reduceIte, time_bind, time_tick, time_pure]
    set I0 := ⟪T.computeFirstIntervalM 2⟫
    set I1 := ⟪T.computeSecondIntervalM 2 I0⟫
    set hs := midRight I1.lo I1.hi
    have h3 := T.computeFirstIntervalM_time 2
    have h4 := T.computeSecondIntervalM_time 2 I0
    have h5 := T.computeSptLeftM_time
    have h6 := T.computeSptRightM_time
    have h7 := T.scanLeftPeaksAuxM_time (I1.lineF.eval hs) hs 0 none #[]
    have h8 := T.scanRightPeaksAuxM_time (I1.lineG.eval hs) hs T.n le_rfl none #[]
    have ⟨h9t, h9l⟩ := T.scanTwoEdgeThresholdsM_time_len I1 hs ⟪T.computeSptLeftM⟫
      ⟪T.computeSptRightM⟫ ⟪T.scanLeftPeaksAuxM (I1.lineF.eval hs) hs 0 none #[]⟫
      ⟪T.scanRightPeaksAuxM (I1.lineG.eval hs) hs T.n le_rfl none #[]⟫ 0 []
    have h10 := listMaxWithTopM_time (I1.lo : WithTop ℝ)
      ⟪T.scanTwoEdgeThresholdsM I1 hs ⟪T.computeSptLeftM⟫ ⟪T.computeSptRightM⟫
        ⟪T.scanLeftPeaksAuxM (I1.lineF.eval hs) hs 0 none #[]⟫
        ⟪T.scanRightPeaksAuxM (I1.lineG.eval hs) hs T.n le_rfl none #[]⟫ 0 []⟫
    have h11 := T.minGuardsAtAltitudeM_time
      (⟪listMaxWithTopM (I1.lo : WithTop ℝ)
        ⟪T.scanTwoEdgeThresholdsM I1 hs ⟪T.computeSptLeftM⟫ ⟪T.computeSptRightM⟫
          ⟪T.scanLeftPeaksAuxM (I1.lineF.eval hs) hs 0 none #[]⟫
          ⟪T.scanRightPeaksAuxM (I1.lineG.eval hs) hs T.n le_rfl none #[]⟫ 0 []⟫⟫.untopD I1.lo)
    have hnum : T.numEdges ≤ T.n := by change T.n - 1 ≤ T.n; omega
    simp only [List.length_nil, zero_add, Nat.sub_zero] at h7 h9t h9l
    rw [h9l] at h10
    have hsum : 100 * T.n * (Nat.clog 2 (2 * T.n) + 1) + 120 * T.n * (Nat.clog 2 (2 * T.n) + 1) +
        120 * T.n * (Nat.clog 2 (2 * T.n) + 1) ≤ 350 * T.n * (Nat.clog 2 (2 * T.n) + 1) := by
      calc 100 * T.n * (Nat.clog 2 (2 * T.n) + 1) + 120 * T.n * (Nat.clog 2 (2 * T.n) + 1) +
            120 * T.n * (Nat.clog 2 (2 * T.n) + 1)
          = (100 + 120 + 120) * (T.n * (Nat.clog 2 (2 * T.n) + 1)) := by ring
        _ ≤ 350 * (T.n * (Nat.clog 2 (2 * T.n) + 1)) := Nat.mul_le_mul_right _ (by omega)
        _ = 350 * T.n * (Nat.clog 2 (2 * T.n) + 1) := by ring
    omega

/-- Helper: characterizing edge coverage by `{(lineF.eval h, h), (lineG.eval h, h)}` for a single
edge `e` on `(I1.lo, I1.hi)` via the per-edge threshold `th` computed in `scanTwoEdgeThresholdsM`.
-/
private lemma two_edge_threshold_spec {I1 : FirstInterval}
    (hlo_max : T.maxY ≤ I1.lo) (hlo_hi : (I1.lo : WithTop ℝ) < I1.hi)
    (hFG : ∀ h : ℝ, I1.lo ≤ h → (h : WithTop ℝ) ≤ I1.hi →
      T.fFunc h = (I1.lineF.eval h : WithTop ℝ) ∧ T.gFunc h = (I1.lineG.eval h : WithBot ℝ))
    (hno_eq : ∀ h : ℝ, I1.lo < h → (h : WithTop ℝ) < I1.hi →
      ∀ m : Fin T.n, T.gPoint (T.verts m) h ≠ (I1.lineF.eval h : WithBot ℝ) ∧
        T.fPoint (T.verts m) h ≠ (I1.lineG.eval h : WithTop ℝ))
    (hconst : ∀ h₁ h₂ : ℝ, I1.lo < h₁ → (h₁ : WithTop ℝ) < I1.hi →
      I1.lo < h₂ → (h₂ : WithTop ℝ) < I1.hi →
      T.fullVisEdges (I1.lineF.eval h₁, h₁) = T.fullVisEdges (I1.lineF.eval h₂, h₂) ∧
      T.fullVisEdges (I1.lineG.eval h₁, h₁) = T.fullVisEdges (I1.lineG.eval h₂, h₂) ∧
      T.partialVisEdges (I1.lineF.eval h₁, h₁) = T.partialVisEdges (I1.lineF.eval h₂, h₂) ∧
      T.partialVisEdges (I1.lineG.eval h₁, h₁) = T.partialVisEdges (I1.lineG.eval h₂, h₂))
    (hs : ℝ) (hhs1 : I1.lo < hs) (hhs2 : (hs : WithTop ℝ) < I1.hi)
    (parL parR : Fin T.n → Fin T.n)
    (hparL : ∀ j (hj : 0 < j.val), parL j = T.sptLeftParent j hj)
    (hparR : ∀ j (hj : j.val + 1 < T.n), parR j = T.sptRightParent j hj)
    (peaksL peaksR : Array (Option (Fin T.n)))
    (hpkL : ∀ (i : ℕ), i < T.n →
      match peaksL.getD i none with
      | none => ∀ w : Fin T.n, w.val ≤ i → (T.verts w).1 ≤ I1.lineF.eval hs
      | some mb => mb.val ≤ i ∧ I1.lineF.eval hs < (T.verts mb).1 ∧
          ∀ w : Fin T.n, w.val ≤ i → I1.lineF.eval hs < (T.verts w).1 →
            segSlope (I1.lineF.eval hs, hs) (T.verts w) ≤
              segSlope (I1.lineF.eval hs, hs) (T.verts mb))
    (hpkR : ∀ (i : ℕ), i < T.n →
      match peaksR.getD i none with
      | none => ∀ w : Fin T.n, T.n - 1 - i ≤ w.val → I1.lineG.eval hs ≤ (T.verts w).1
      | some mb => T.n - 1 - i ≤ mb.val ∧ (T.verts mb).1 < I1.lineG.eval hs ∧
          ∀ w : Fin T.n, T.n - 1 - i ≤ w.val → (T.verts w).1 < I1.lineG.eval hs →
            revSlope (I1.lineG.eval hs, hs) (T.verts w) ≤
              revSlope (I1.lineG.eval hs, hs) (T.verts mb)) :
    let ths := ⟪T.scanTwoEdgeThresholdsM I1 hs parL parR peaksL peaksR 0 []⟫
    (∀ th ∈ ths, (I1.lo : WithTop ℝ) ≤ th ∧ th ≤ I1.hi) ∧
    (∀ h : ℝ, I1.lo < h → (h : WithTop ℝ) < I1.hi →
      (T.Covers {(I1.lineF.eval h, h), (I1.lineG.eval h, h)} ↔
        ∀ th ∈ ths, th ≤ (h : WithTop ℝ))) := by
  have hhs_gt : T.maxY < hs := hlo_max.trans_lt hhs1
  let visL : Fin T.n → Bool := fun idx =>
    if idx.val = 0 then true
    else
      let p := parL idx
      if (T.verts idx).2 < (T.verts p).2 then
        decide (rayHitX (T.verts idx) (T.verts p) hs ≤ I1.lineF.eval hs)
      else true
  let visR : Fin T.n → Bool := fun idx =>
    if idx.val + 1 = T.n then true
    else
      let p := parR idx
      if (T.verts idx).2 < (T.verts p).2 then
        decide (I1.lineG.eval hs ≤ rayHitX (T.verts idx) (T.verts p) hs)
      else true
  have hvisL_iff : ∀ idx : Fin T.n,
      visL idx = true ↔ T.Visible (I1.lineF.eval hs, hs) (T.verts idx) := by
    intro idx
    rw [T.visible_iff_mem_gPoint_fPoint hhs_gt.le (T.vert_mem_graph idx)]
    have hf_le : (I1.lineF.eval hs : WithTop ℝ) ≤ T.fPoint (T.verts idx) hs :=
      (hFG hs hhs1.le hhs2.le).1 ▸ T.fFunc_le_fPoint_vert idx hs
    simp only [hf_le, and_true, visL]
    by_cases h0 : idx.val = 0
    · simp only [h0, ↓reduceIte, true_iff]
      have hfst : T.verts idx = T.firstVert := by
        rw [T.firstVert_eq]; congr 1; exact Fin.ext (by simp [h0])
      rw [hfst, T.gPoint_firstVert_eq_bot]; exact bot_le
    · have hpos_i : 0 < idx.val := by omega
      simp only [h0, ↓reduceIte, hparL idx hpos_i]
      by_cases hy : (T.verts idx).2 < (T.verts (T.sptLeftParent idx hpos_i)).2
      · simp only [hy, ↓reduceIte, decide_eq_true_eq,
          T.gPoint_vert_eq_rayHitX_sptLeft hpos_i hhs_gt.le hy, WithBot.coe_le_coe]
      · simp only [hy, ↓reduceIte, true_iff,
          T.gPoint_vert_eq_bot_of_sptLeft_le hpos_i (not_lt.mp hy)]
        exact bot_le
  have hvisR_iff : ∀ idx : Fin T.n,
      visR idx = true ↔ T.Visible (I1.lineG.eval hs, hs) (T.verts idx) := by
    intro idx
    rw [T.visible_iff_mem_gPoint_fPoint hhs_gt.le (T.vert_mem_graph idx)]
    have hg_le : T.gPoint (T.verts idx) hs ≤ (I1.lineG.eval hs : WithBot ℝ) :=
      (hFG hs hhs1.le hhs2.le).2 ▸ T.gPoint_vert_le_gFunc idx hs
    simp only [hg_le, true_and, visR]
    by_cases hN : idx.val + 1 = T.n
    · simp only [hN, ↓reduceIte, true_iff]
      have hlst : T.verts idx = T.lastVert := by
        rw [T.lastVert_eq]; congr 1; exact Fin.ext (by simp; omega)
      rw [hlst, T.fPoint_lastVert_eq_top]; exact le_top
    · have hlt_i : idx.val + 1 < T.n := by have := idx.isLt; omega
      simp only [hN, ↓reduceIte, hparR idx hlt_i]
      by_cases hy : (T.verts idx).2 < (T.verts (T.sptRightParent idx hlt_i)).2
      · simp only [hy, ↓reduceIte, decide_eq_true_eq,
          T.fPoint_vert_eq_rayHitX_sptRight hlt_i hhs_gt.le hy, WithTop.coe_le_coe]
      · simp only [hy, ↓reduceIte, true_iff,
          T.fPoint_vert_eq_top_of_sptRight_le hlt_i (not_lt.mp hy)]
        exact le_top
  let edgeTh : Fin T.numEdges → WithTop ℝ := fun e =>
    let eL := T.leftIdx e
    let eR := T.rightIdx e
    if (visL eL && visL eR) || (visR eL && visR eR) then (I1.lo : WithTop ℝ)
    else if !visL eR || !visR eL then I1.hi
    else
      match peaksL.getD eL.val none, peaksR.getD (T.n - 1 - eR.val) none with
      | some vL, some vR =>
        T.edgeCoverThreshold e I1.lineF I1.lineG (T.verts vL) (T.verts vR) I1.lo I1.hi
      | _, _ => I1.hi
  have hedge_spec : ∀ e : Fin T.numEdges,
      (I1.lo : WithTop ℝ) ≤ edgeTh e ∧ edgeTh e ≤ I1.hi ∧
      ∀ h : ℝ, I1.lo < h → (h : WithTop ℝ) < I1.hi →
        (T.CoversSet {(I1.lineF.eval h, h), (I1.lineG.eval h, h)} (T.edgeSeg e) ↔
          edgeTh e ≤ (h : WithTop ℝ)) := by
    intro e
    set eL := T.leftIdx e
    set eR := T.rightIdx e
    have hfvL_iff : (visL eL && visL eR) = true ↔
        T.FullyVisible (T.edgeSeg e) (I1.lineF.eval hs, hs) := by
      rw [Bool.and_eq_true, hvisL_iff, hvisL_iff, ← T.leftVert_eq, ← T.rightVert_eq,
        T.fullyVisible_edge_iff_endpoints hhs_gt.le]
    have hfvR_iff : (visR eL && visR eR) = true ↔
        T.FullyVisible (T.edgeSeg e) (I1.lineG.eval hs, hs) := by
      rw [Bool.and_eq_true, hvisR_iff, hvisR_iff, ← T.leftVert_eq, ← T.rightVert_eq,
        T.fullyVisible_edge_iff_endpoints hhs_gt.le]
    dsimp only [edgeTh]
    by_cases hfull : ((visL eL && visL eR) || (visR eL && visR eR)) = true
    · have hfull' : (visL (T.leftIdx e) && visL (T.rightIdx e) ||
          visR (T.leftIdx e) && visR (T.rightIdx e)) = true := hfull
      simp only [hfull', ↓reduceIte]
      refine ⟨le_rfl, hlo_hi.le, fun h h1 h2 => ?_⟩
      simp only [WithTop.coe_le_coe, h1.le, iff_true]
      obtain ⟨hFL, hFR, _, _⟩ := hconst hs h hhs1 hhs2 h1 h2
      rw [T.coversSet_iff]
      rcases Bool.or_eq_true _ _ |>.mp hfull with hL | hR
      · have hv := (T.mem_fullVisEdges_iff _ _).mp
          ((Set.ext_iff.mp hFL e).mp ((T.mem_fullVisEdges_iff _ _).mpr (hfvL_iff.mp hL)))
        exact fun p hp =>
          ⟨(I1.lineF.eval h, h), Finset.mem_insert_self _ _, (T.fullyVisible_iff _ _).mp hv p hp⟩
      · have hv := (T.mem_fullVisEdges_iff _ _).mp
          ((Set.ext_iff.mp hFR e).mp ((T.mem_fullVisEdges_iff _ _).mpr (hfvR_iff.mp hR)))
        exact fun p hp =>
          ⟨(I1.lineG.eval h, h), Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
            (T.fullyVisible_iff _ _).mp hv p hp⟩
    · have hfull' : ¬ (visL (T.leftIdx e) && visL (T.rightIdx e) ||
          visR (T.leftIdx e) && visR (T.rightIdx e)) = true := hfull
      simp only [hfull', Bool.false_eq_true, ↓reduceIte]
      have hnotL_s : ¬ T.FullyVisible (T.edgeSeg e) (I1.lineF.eval hs, hs) := fun hv =>
        hfull (Bool.or_eq_true _ _ |>.mpr (Or.inl (hfvL_iff.mpr hv)))
      have hnotR_s : ¬ T.FullyVisible (T.edgeSeg e) (I1.lineG.eval hs, hs) := fun hv =>
        hfull (Bool.or_eq_true _ _ |>.mpr (Or.inr (hfvR_iff.mpr hv)))
      obtain ⟨hfx_lt_Ls, hpkL_s, hempL_s⟩ :=
        T.peak_left_eq_argmax hhs_gt (by rw [(hFG hs hhs1.le hhs2.le).1]) hnotL_s
      obtain ⟨hRs_lt_gx, hpkR_s, hempR_s⟩ :=
        T.peak_right_eq_argmax hhs_gt (by rw [(hFG hs hhs1.le hhs2.le).2]) hnotR_s
      by_cases hdead : (!visL eR || !visR eL) = true
      · have hdead' : (!visL (T.rightIdx e) || !visR (T.leftIdx e)) = true := hdead
        simp only [hdead', ↓reduceIte]
        refine ⟨hlo_hi.le, le_rfl, fun h h1 h2 => ?_⟩
        simp only [h2.not_ge, iff_false]
        intro hcov_e
        obtain ⟨hFL, hFR, hPL, hPR⟩ := hconst hs h hhs1 hhs2 h1 h2
        have hh_gt : T.maxY < h := hlo_max.trans_lt h1
        have hnotL_h : ¬ T.FullyVisible (T.edgeSeg e) (I1.lineF.eval h, h) := fun hv =>
          hnotL_s ((T.mem_fullVisEdges_iff _ _).mp
            ((Set.ext_iff.mp hFL e).mpr ((T.mem_fullVisEdges_iff _ _).mpr hv)))
        have hnotR_h : ¬ T.FullyVisible (T.edgeSeg e) (I1.lineG.eval h, h) := fun hv =>
          hnotR_s ((T.mem_fullVisEdges_iff _ _).mp
            ((Set.ext_iff.mp hFR e).mpr ((T.mem_fullVisEdges_iff _ _).mpr hv)))
        have hopen_vis_R : (!visL eR = true) →
            ∀ p ∈ T.edgeSeg e, (T.leftVert e).1 < p.1 → ¬ T.Visible (I1.lineF.eval h, h) p := by
          intro hnvL p hp hLp hvp
          have hgeR_s : (I1.lineF.eval hs : WithBot ℝ) ≤ T.gPoint (T.rightVert e) hs := by
            by_contra hlt
            have hv : T.Visible (I1.lineF.eval hs, hs) (T.verts eR) := by
              rw [T.visible_iff_mem_gPoint_fPoint hhs_gt.le (T.vert_mem_graph eR), ← T.rightVert_eq]
              refine ⟨(not_le.mp hlt).le, ?_⟩
              rw [T.rightVert_eq]
              exact (hFG hs hhs1.le hhs2.le).1 ▸ T.fFunc_le_fPoint_vert eR hs
            have := (hvisL_iff eR).mpr hv
            simp [this] at hnvL
          have hemp_s : T.peak e (I1.lineF.eval hs, hs) = ∅ := hempL_s hgeR_s
          obtain ⟨hfx_L_h, hpkL_h, _⟩ :=
            T.peak_left_eq_argmax hh_gt (by rw [(hFG h h1.le h2.le).1]) hnotL_h
          have hgeR_h : (I1.lineF.eval h : WithBot ℝ) ≤ T.gPoint (T.rightVert e) h := by
            by_contra hlt
            have hlt' : T.gPoint (T.rightVert e) h < (I1.lineF.eval h : WithBot ℝ) := not_le.mp hlt
            set S : Finset (Fin T.n) := Finset.univ.filter
              (fun w => I1.lineF.eval h < (T.verts w).1 ∧ w ≤ eL)
            have hSne : S.Nonempty := ⟨eL, by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨by rwa [← T.leftVert_eq], le_rfl⟩⟩
            obtain ⟨v0, hv0S, hv0max⟩ :=
              S.exists_max_image (fun w => segSlope (I1.lineF.eval h, h) (T.verts w)) hSne
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv0S
            have hv0_pk : v0 ∈ T.peak e (I1.lineF.eval h, h) :=
              (hpkL_h hlt' v0).mpr ⟨hv0S.1, hv0S.2, fun w hw1 hw2 =>
                hv0max w (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
                             exact ⟨hw1, hw2⟩)⟩
            have hmemP : (e, T.peak e (I1.lineF.eval h, h)) ∈
                T.partialVisEdges (I1.lineF.eval h, h) :=
              (T.mem_partialVisEdges_iff _ _).mpr ⟨hnotL_h, rfl, ⟨v0, hv0_pk⟩⟩
            have hmemPs := (T.mem_partialVisEdges_iff _ _).mp ((Set.ext_iff.mp hPL _).mpr hmemP)
            rw [hemp_s] at hmemPs
            rcases hmemPs.2.2 with ⟨x, hx⟩
            rw [hmemPs.2.1] at hx; cases hx
          have hgtR_h : (I1.lineF.eval h : WithBot ℝ) < T.gPoint (T.rightVert e) h :=
            lt_of_le_of_ne hgeR_h (T.rightVert_eq e ▸ (hno_eq h h1 h2 eR).1.symm)
          have hR_not : ¬ T.Visible (I1.lineF.eval h, h) (T.rightVert e) := by
            intro hv
            have hle := (T.visible_left_iff_gPoint_le hh_gt.le (T.rightVert_mem_graph e)
              (hfx_L_h.trans (T.leftVert_x_lt_rightVert_x e)).le).mp hv
            exact hgtR_h.not_ge hle
          set S : Finset (Fin T.n) := Finset.univ.filter
            (fun w => I1.lineF.eval h < (T.verts w).1 ∧ w ≤ eL)
          have hSne : S.Nonempty := ⟨eL, by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨by rwa [← T.leftVert_eq], le_rfl⟩⟩
          set M := S.sup' hSne (fun w => segSlope (I1.lineF.eval h, h) (T.verts w))
          have hR_lt_M : (T.rightVert e).2 < h + M * ((T.rightVert e).1 - I1.lineF.eval h) := by
            by_contra hge
            apply hR_not
            rw [T.visible_right_of_guard_iff_slope hh_gt.le (T.rightVert_mem_graph e)
              (hfx_L_h.trans (T.leftVert_x_lt_rightVert_x e))]
            intro j hfj hjR
            have hjL : j ≤ eL := by
              change j.val ≤ eL.val
              have hj_lt : j < eR := T.strictMono_x.lt_iff_lt.mp (by rwa [← T.rightVert_eq])
              change j.val < eR.val at hj_lt; dsimp only [eL, eR] at hj_lt ⊢
              rw [T.rightIdx_val] at hj_lt; rw [T.leftIdx_val]; omega
            have hleM : segSlope (I1.lineF.eval h, h) (T.verts j) ≤ M :=
              Finset.le_sup' (fun w => segSlope (I1.lineF.eval h, h) (T.verts w))
                (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hfj, hjL⟩)
            refine hleM.trans ?_
            rw [segSlope_eq,
              le_div_iff₀ (sub_pos.mpr (hfx_L_h.trans (T.leftVert_x_lt_rightVert_x e)))]
            linarith [not_lt.mp hge]
          have hL_le_M : (T.leftVert e).2 ≤ h + M * ((T.leftVert e).1 - I1.lineF.eval h) := by
            have hleM : segSlope (I1.lineF.eval h, h) (T.leftVert e) ≤ M := by
              rw [T.leftVert_eq]
              exact Finset.le_sup' (fun w => segSlope (I1.lineF.eval h, h) (T.verts w))
                (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
                    exact ⟨by rwa [← T.leftVert_eq], le_rfl⟩)
            rw [segSlope_eq, div_le_iff₀ (sub_pos.mpr hfx_L_h)] at hleM; linarith
          have hp_ge_M : h + M * (p.1 - I1.lineF.eval h) ≤ p.2 := by
            have hle_all := (T.visible_right_of_guard_iff_slope hh_gt.le
              (T.edgeSeg_subset_graph e hp) (hfx_L_h.trans hLp)).mp hvp
            have hM_le : M ≤ segSlope (I1.lineF.eval h, h) p := by
              rw [Finset.sup'_le_iff]
              intro w hw
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
              have hw_p : (T.verts w).1 < p.1 :=
                (by rw [T.leftVert_eq]; exact T.strictMono_x.monotone hw.2 :
                  (T.verts w).1 ≤ (T.leftVert e).1).trans_lt hLp
              exact hle_all w hw.1 hw_p
            rw [segSlope_eq, le_div_iff₀ (sub_pos.mpr (hfx_L_h.trans hLp))] at hM_le; linarith
          have hp' := (T.mem_edgeSeg_iff e p).mp hp
          have hdx_e : 0 < (T.rightVert e).1 - (T.leftVert e).1 := T.edgeDx_pos e
          have hp2 : p.2 = (T.leftVert e).2 + ((T.rightVert e).2 - (T.leftVert e).2) *
              (p.1 - (T.leftVert e).1) / ((T.rightVert e).1 - (T.leftVert e).1) := by
            rw [hp'.2.2, T.edgeLine_eq, T.edgeSlope_eq]; field_simp [hdx_e.ne']
          have hmul : ((T.rightVert e).1 - (T.leftVert e).1) *
                (p.2 - (h + M * (p.1 - I1.lineF.eval h))) =
              ((T.rightVert e).1 - p.1) *
                ((T.leftVert e).2 - (h + M * ((T.leftVert e).1 - I1.lineF.eval h))) +
              (p.1 - (T.leftVert e).1) *
                ((T.rightVert e).2 - (h + M * ((T.rightVert e).1 - I1.lineF.eval h))) := by
            rw [hp2]; field_simp [hdx_e.ne']; ring
          nlinarith [hp'.2.1]
        have hopen_vis_L : (!visR eL = true) →
            ∀ p ∈ T.edgeSeg e, p.1 < (T.rightVert e).1 → ¬ T.Visible (I1.lineG.eval h, h) p := by
          intro hnvR p hp hpR hvp
          have hleL_s : T.fPoint (T.leftVert e) hs ≤ (I1.lineG.eval hs : WithTop ℝ) := by
            by_contra hgt
            have hv : T.Visible (I1.lineG.eval hs, hs) (T.verts eL) := by
              rw [T.visible_iff_mem_gPoint_fPoint hhs_gt.le (T.vert_mem_graph eL), ← T.leftVert_eq]
              refine ⟨?_, (not_le.mp hgt).le⟩
              rw [T.leftVert_eq]
              exact (hFG hs hhs1.le hhs2.le).2 ▸ T.gPoint_vert_le_gFunc eL hs
            have := (hvisR_iff eL).mpr hv
            simp [this] at hnvR
          have hemp_s : T.peak e (I1.lineG.eval hs, hs) = ∅ := hempR_s hleL_s
          obtain ⟨hR_gx_h, hpkR_h, _⟩ :=
            T.peak_right_eq_argmax hh_gt (by rw [(hFG h h1.le h2.le).2]) hnotR_h
          have hleL_h : T.fPoint (T.leftVert e) h ≤ (I1.lineG.eval h : WithTop ℝ) := by
            by_contra hgt
            have hlt' : (I1.lineG.eval h : WithTop ℝ) < T.fPoint (T.leftVert e) h := not_le.mp hgt
            set S : Finset (Fin T.n) := Finset.univ.filter
              (fun w => (T.verts w).1 < I1.lineG.eval h ∧ eR ≤ w)
            have hSne : S.Nonempty := ⟨eR, by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨by rwa [← T.rightVert_eq], le_rfl⟩⟩
            obtain ⟨v0, hv0S, hv0max⟩ :=
              S.exists_max_image (fun w => revSlope (I1.lineG.eval h, h) (T.verts w)) hSne
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv0S
            have hv0_pk : v0 ∈ T.peak e (I1.lineG.eval h, h) :=
              (hpkR_h hlt' v0).mpr ⟨hv0S.1, hv0S.2, fun w hw1 hw2 =>
                hv0max w (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
                             exact ⟨hw1, hw2⟩)⟩
            have hmemP : (e, T.peak e (I1.lineG.eval h, h)) ∈
                T.partialVisEdges (I1.lineG.eval h, h) :=
              (T.mem_partialVisEdges_iff _ _).mpr ⟨hnotR_h, rfl, ⟨v0, hv0_pk⟩⟩
            have hmemPs := (T.mem_partialVisEdges_iff _ _).mp ((Set.ext_iff.mp hPR _).mpr hmemP)
            rw [hemp_s] at hmemPs
            rcases hmemPs.2.2 with ⟨x, hx⟩
            rw [hmemPs.2.1] at hx; cases hx
          have hltL_h : T.fPoint (T.leftVert e) h < (I1.lineG.eval h : WithTop ℝ) :=
            lt_of_le_of_ne hleL_h (T.leftVert_eq e ▸ (hno_eq h h1 h2 eL).2)
          have hL_not : ¬ T.Visible (I1.lineG.eval h, h) (T.leftVert e) := by
            intro hv
            have hge := (T.visible_right_iff_le_fPoint hh_gt.le (T.leftVert_mem_graph e)
              ((T.leftVert_x_lt_rightVert_x e).trans hR_gx_h).le).mp hv
            exact hltL_h.not_ge hge
          set S : Finset (Fin T.n) := Finset.univ.filter
            (fun w => (T.verts w).1 < I1.lineG.eval h ∧ eR ≤ w)
          have hSne : S.Nonempty := ⟨eR, by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨by rwa [← T.rightVert_eq], le_rfl⟩⟩
          set M := S.sup' hSne (fun w => revSlope (I1.lineG.eval h, h) (T.verts w))
          have hL_lt_M : (T.leftVert e).2 < h + M * (I1.lineG.eval h - (T.leftVert e).1) := by
            by_contra hge
            apply hL_not
            rw [T.visible_left_of_guard_iff_revSlope hh_gt.le (T.leftVert_mem_graph e)
              ((T.leftVert_x_lt_rightVert_x e).trans hR_gx_h)]
            intro j hLj hjg
            have hRj : eR ≤ j := by
              change eR.val ≤ j.val
              have hL_lt : eL < j := T.strictMono_x.lt_iff_lt.mp (by rwa [← T.leftVert_eq])
              change eL.val < j.val at hL_lt; dsimp only [eL, eR] at hL_lt ⊢
              rw [T.leftIdx_val] at hL_lt; rw [T.rightIdx_val]; omega
            have hleM : revSlope (I1.lineG.eval h, h) (T.verts j) ≤ M :=
              Finset.le_sup' (fun w => revSlope (I1.lineG.eval h, h) (T.verts w))
                (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hjg, hRj⟩)
            refine hleM.trans ?_
            rw [revSlope_eq,
              le_div_iff₀ (sub_pos.mpr ((T.leftVert_x_lt_rightVert_x e).trans hR_gx_h))]
            linarith [not_lt.mp hge]
          have hR_le_M : (T.rightVert e).2 ≤ h + M * (I1.lineG.eval h - (T.rightVert e).1) := by
            have hleM : revSlope (I1.lineG.eval h, h) (T.rightVert e) ≤ M := by
              rw [T.rightVert_eq]
              exact Finset.le_sup' (fun w => revSlope (I1.lineG.eval h, h) (T.verts w))
                (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
                    exact ⟨by rwa [← T.rightVert_eq], le_rfl⟩)
            rw [revSlope_eq, div_le_iff₀ (sub_pos.mpr hR_gx_h)] at hleM; linarith
          have hp_ge_M : h + M * (I1.lineG.eval h - p.1) ≤ p.2 := by
            have hle_all := (T.visible_left_of_guard_iff_revSlope hh_gt.le
              (T.edgeSeg_subset_graph e hp) (hpR.trans hR_gx_h)).mp hvp
            have hM_le : M ≤ revSlope (I1.lineG.eval h, h) p := by
              rw [Finset.sup'_le_iff]
              intro w hw
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
              have hp_w : p.1 < (T.verts w).1 :=
                hpR.trans_le (by rw [T.rightVert_eq]; exact T.strictMono_x.monotone hw.2)
              exact hle_all w hp_w hw.1
            rw [revSlope_eq, le_div_iff₀ (sub_pos.mpr (hpR.trans hR_gx_h))] at hM_le; linarith
          have hp' := (T.mem_edgeSeg_iff e p).mp hp
          have hdx_e : 0 < (T.rightVert e).1 - (T.leftVert e).1 := T.edgeDx_pos e
          have hp2 : p.2 = (T.leftVert e).2 + ((T.rightVert e).2 - (T.leftVert e).2) *
              (p.1 - (T.leftVert e).1) / ((T.rightVert e).1 - (T.leftVert e).1) := by
            rw [hp'.2.2, T.edgeLine_eq, T.edgeSlope_eq]; field_simp [hdx_e.ne']
          have hmul : ((T.rightVert e).1 - (T.leftVert e).1) *
                (p.2 - (h + M * (I1.lineG.eval h - p.1))) =
              ((T.rightVert e).1 - p.1) *
                ((T.leftVert e).2 - (h + M * (I1.lineG.eval h - (T.leftVert e).1))) +
              (p.1 - (T.leftVert e).1) *
                ((T.rightVert e).2 - (h + M * (I1.lineG.eval h - (T.rightVert e).1))) := by
            rw [hp2]; field_simp [hdx_e.ne']; ring
          nlinarith [hp'.1]
        rcases Bool.or_eq_true _ _ |>.mp hdead with hnvL | hnvR
        · have hallR : ∀ p ∈ T.edgeSeg e,
              (T.leftVert e).1 < p.1 → T.Visible (I1.lineG.eval h, h) p := by
            intro p hp hLp
            obtain ⟨u, hu, huv⟩ := (T.coversSet_iff _ _).mp hcov_e p hp
            rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact (hopen_vis_R hnvL p hp hLp huv).elim
            · rcases Finset.mem_singleton.mp hu' with rfl; exact huv
          have hR_vis : T.Visible (I1.lineG.eval h, h) (T.rightVert e) :=
            hallR _ (T.rightVert_mem_edgeSeg e) (T.leftVert_x_lt_rightVert_x e)
          have hL_vis : T.Visible (I1.lineG.eval h, h) (T.leftVert e) := by
            have hR_gx := (T.peak_right_eq_argmax hh_gt (by rw [(hFG h h1.le h2.le).2]) hnotR_h).1
            rw [T.visible_left_of_guard_iff_revSlope hh_gt.le (T.leftVert_mem_graph e)
              ((T.leftVert_x_lt_rightVert_x e).trans hR_gx)]
            intro j hLj hjg
            have hRj : eR ≤ j := by
              change eR.val ≤ j.val
              have hlt : eL < j := T.strictMono_x.lt_iff_lt.mp (by rwa [← T.leftVert_eq])
              change eL.val < j.val at hlt; dsimp only [eL, eR] at hlt ⊢
              rw [T.leftIdx_val] at hlt; rw [T.rightIdx_val]; omega
            have hR_le_j : (T.rightVert e).1 ≤ (T.verts j).1 := by
              rw [T.rightVert_eq]; exact T.strictMono_x.monotone hRj
            have hseq : ∀ n : ℕ, revSlope (I1.lineG.eval h, h) (T.verts j) ≤
                revSlope (I1.lineG.eval h, h)
                  ((T.leftVert e).1 + ((T.rightVert e).1 - (T.leftVert e).1) / ((n : ℝ) + 2),
                   T.edgeLine e ((T.leftVert e).1 +
                     ((T.rightVert e).1 - (T.leftVert e).1) / ((n : ℝ) + 2))) := by
              intro n
              set t := ((T.rightVert e).1 - (T.leftVert e).1) / ((n : ℝ) + 2)
              have ht0 : 0 < t := div_pos (T.edgeDx_pos e) (by positivity)
              have ht1 : t < (T.rightVert e).1 - (T.leftVert e).1 := by
                dsimp only [t]; rw [div_lt_iff₀ (by positivity)]; nlinarith [T.edgeDx_pos e]
              set pn : ℝ × ℝ := ((T.leftVert e).1 + t, T.edgeLine e ((T.leftVert e).1 + t))
              have hpn_mem : pn ∈ T.edgeSeg e :=
                (T.mem_edgeSeg_iff e pn).mpr ⟨by dsimp [pn]; linarith, by dsimp [pn]; linarith, rfl⟩
              have hpn_vis := hallR pn hpn_mem (by dsimp [pn]; linarith)
              exact (T.visible_left_of_guard_iff_revSlope hh_gt.le
                (T.edgeSeg_subset_graph e hpn_mem) (by dsimp [pn]; linarith)).mp hpn_vis
                j (by dsimp [pn]; linarith) hjg
            have hlim : Filter.Tendsto (fun n : ℕ => revSlope (I1.lineG.eval h, h)
                ((T.leftVert e).1 + ((T.rightVert e).1 - (T.leftVert e).1) / ((n : ℝ) + 2),
                 T.edgeLine e ((T.leftVert e).1 +
                   ((T.rightVert e).1 - (T.leftVert e).1) / ((n : ℝ) + 2))))
                Filter.atTop (nhds (revSlope (I1.lineG.eval h, h) (T.leftVert e))) := by
              have h0 : Filter.Tendsto
                  (fun n : ℕ => ((T.rightVert e).1 - (T.leftVert e).1) / ((n : ℝ) + 2))
                  Filter.atTop (nhds 0) := by
                have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1))
                    Filter.atTop (nhds 0) :=
                  tendsto_one_div_add_atTop_nhds_zero_nat
                have h2 := h1.comp (Filter.tendsto_add_atTop_nat 1)
                have h3 : (fun n : ℕ => ((T.rightVert e).1 - (T.leftVert e).1) / ((n : ℝ) + 2)) =
                    fun n : ℕ => ((T.rightVert e).1 - (T.leftVert e).1) *
                      ((1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) := by
                  ext n; push_cast; ring
                rw [h3]; simpa using h2.const_mul ((T.rightVert e).1 - (T.leftVert e).1)
              have hcont : ContinuousAt (fun t : ℝ => revSlope (I1.lineG.eval h, h)
                  ((T.leftVert e).1 + t, T.edgeLine e ((T.leftVert e).1 + t))) 0 := by
                have : (fun t : ℝ => revSlope (I1.lineG.eval h, h)
                    ((T.leftVert e).1 + t, T.edgeLine e ((T.leftVert e).1 + t))) =
                    fun t => ((T.leftVert e).2 + T.edgeSlope e * t - h) /
                      (I1.lineG.eval h - ((T.leftVert e).1 + t)) := by
                  ext t; rw [revSlope_eq, T.edgeLine_eq]; ring
                rw [this]
                refine ContinuousAt.div
                  ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).sub
                    continuousAt_const)
                  (continuousAt_const.sub (continuousAt_const.add continuousAt_id)) ?_
                have hpos : 0 < I1.lineG.eval h - (T.leftVert e).1 :=
                  sub_pos.mpr ((T.leftVert_x_lt_rightVert_x e).trans hR_gx)
                linarith
              have hres := hcont.tendsto.comp h0
              simpa [Function.comp_def, T.edgeLine_left] using hres
            exact ge_of_tendsto hlim (Filter.Eventually.of_forall hseq)
          exact hnotR_h ((T.fullyVisible_edge_iff_endpoints hh_gt.le).mpr ⟨hL_vis, hR_vis⟩)
        · have hallL : ∀ p ∈ T.edgeSeg e,
              p.1 < (T.rightVert e).1 → T.Visible (I1.lineF.eval h, h) p := by
            intro p hp hpR
            obtain ⟨u, hu, huv⟩ := (T.coversSet_iff _ _).mp hcov_e p hp
            rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact huv
            · rcases Finset.mem_singleton.mp hu' with rfl
              exact (hopen_vis_L hnvR p hp hpR huv).elim
          have hL_vis : T.Visible (I1.lineF.eval h, h) (T.leftVert e) :=
            hallL _ (T.leftVert_mem_edgeSeg e) (T.leftVert_x_lt_rightVert_x e)
          have hR_vis : T.Visible (I1.lineF.eval h, h) (T.rightVert e) := by
            have hfx_L := (T.peak_left_eq_argmax hh_gt (by rw [(hFG h h1.le h2.le).1]) hnotL_h).1
            rw [T.visible_right_of_guard_iff_slope hh_gt.le (T.rightVert_mem_graph e)
              (hfx_L.trans (T.leftVert_x_lt_rightVert_x e))]
            intro j hfj hjR
            have hjL : j ≤ eL := by
              change j.val ≤ eL.val
              have hlt : j < eR := T.strictMono_x.lt_iff_lt.mp (by rwa [← T.rightVert_eq])
              change j.val < eR.val at hlt; dsimp only [eL, eR] at hlt ⊢
              rw [T.rightIdx_val] at hlt; rw [T.leftIdx_val]; omega
            have hj_le_L : (T.verts j).1 ≤ (T.leftVert e).1 := by
              rw [T.leftVert_eq]; exact T.strictMono_x.monotone hjL
            have hseq : ∀ n : ℕ, segSlope (I1.lineF.eval h, h) (T.verts j) ≤
                segSlope (I1.lineF.eval h, h)
                  ((T.rightVert e).1 - ((T.rightVert e).1 - (T.leftVert e).1) / ((n : ℝ) + 2),
                   T.edgeLine e ((T.rightVert e).1 -
                     ((T.rightVert e).1 - (T.leftVert e).1) / ((n : ℝ) + 2))) := by
              intro n
              set t := ((T.rightVert e).1 - (T.leftVert e).1) / ((n : ℝ) + 2)
              have ht0 : 0 < t := div_pos (T.edgeDx_pos e) (by positivity)
              have ht1 : t < (T.rightVert e).1 - (T.leftVert e).1 := by
                dsimp only [t]; rw [div_lt_iff₀ (by positivity)]; nlinarith [T.edgeDx_pos e]
              set pn : ℝ × ℝ := ((T.rightVert e).1 - t, T.edgeLine e ((T.rightVert e).1 - t))
              have hpn_mem : pn ∈ T.edgeSeg e :=
                (T.mem_edgeSeg_iff e pn).mpr ⟨by dsimp [pn]; linarith, by dsimp [pn]; linarith, rfl⟩
              have hpn_vis := hallL pn hpn_mem (by dsimp [pn]; linarith)
              exact (T.visible_right_of_guard_iff_slope hh_gt.le (T.edgeSeg_subset_graph e hpn_mem)
                (by dsimp [pn]; linarith)).mp hpn_vis j hfj (by dsimp [pn]; linarith)
            have hlim : Filter.Tendsto (fun n : ℕ => segSlope (I1.lineF.eval h, h)
                ((T.rightVert e).1 - ((T.rightVert e).1 - (T.leftVert e).1) / ((n : ℝ) + 2),
                 T.edgeLine e ((T.rightVert e).1 -
                   ((T.rightVert e).1 - (T.leftVert e).1) / ((n : ℝ) + 2))))
                Filter.atTop (nhds (segSlope (I1.lineF.eval h, h) (T.rightVert e))) := by
              have h0 : Filter.Tendsto
                  (fun n : ℕ => ((T.rightVert e).1 - (T.leftVert e).1) / ((n : ℝ) + 2))
                  Filter.atTop (nhds 0) := by
                have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1))
                    Filter.atTop (nhds 0) :=
                  tendsto_one_div_add_atTop_nhds_zero_nat
                have h2 := h1.comp (Filter.tendsto_add_atTop_nat 1)
                have h3 : (fun n : ℕ => ((T.rightVert e).1 - (T.leftVert e).1) / ((n : ℝ) + 2)) =
                    fun n : ℕ => ((T.rightVert e).1 - (T.leftVert e).1) *
                      ((1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) := by
                  ext n; push_cast; ring
                rw [h3]; simpa using h2.const_mul ((T.rightVert e).1 - (T.leftVert e).1)
              have hcont : ContinuousAt (fun t : ℝ => segSlope (I1.lineF.eval h, h)
                  ((T.rightVert e).1 - t, T.edgeLine e ((T.rightVert e).1 - t))) 0 := by
                have : (fun t : ℝ => segSlope (I1.lineF.eval h, h)
                    ((T.rightVert e).1 - t, T.edgeLine e ((T.rightVert e).1 - t))) =
                    fun t => ((T.leftVert e).2 + T.edgeSlope e *
                        ((T.rightVert e).1 - t - (T.leftVert e).1) - h) /
                      ((T.rightVert e).1 - t - I1.lineF.eval h) := by
                  ext t; rw [segSlope_eq, T.edgeLine_eq]
                rw [this]
                refine ContinuousAt.div
                  ((continuousAt_const.add (continuousAt_const.mul
                    ((continuousAt_const.sub continuousAt_id).sub continuousAt_const))).sub
                    continuousAt_const)
                  ((continuousAt_const.sub continuousAt_id).sub continuousAt_const) ?_
                have hpos : 0 < (T.rightVert e).1 - I1.lineF.eval h :=
                  sub_pos.mpr (hfx_L.trans (T.leftVert_x_lt_rightVert_x e))
                linarith
              have hres := hcont.tendsto.comp h0
              simpa [Function.comp_def, T.edgeLine_right] using hres
            exact ge_of_tendsto hlim (Filter.Eventually.of_forall hseq)
          exact hnotL_h ((T.fullyVisible_edge_iff_endpoints hh_gt.le).mpr ⟨hL_vis, hR_vis⟩)
      · have hdead' : ¬ (!visL (T.rightIdx e) || !visR (T.leftIdx e)) = true := hdead
        simp only [hdead', Bool.false_eq_true, ↓reduceIte]
        have hvisL_R : visL eR = true := by
          cases h : visL eR <;> simp [h] at hdead ⊢
        have hvisR_L : visR eL = true := by
          cases h : visR eL <;> simp [h] at hdead ⊢
        have hpkL_i := hpkL eL.val eL.isLt
        have hpkR_i := hpkR (T.n - 1 - eR.val) (by have := eR.isLt; omega)
        cases hgetL : peaksL.getD eL.val none with
        | none =>
          rw [hgetL] at hpkL_i
          have := hpkL_i eL le_rfl
          rw [← T.leftVert_eq] at this
          exact (this.not_gt hfx_lt_Ls).elim
        | some vL =>
          cases hgetR : peaksR.getD (T.n - 1 - eR.val) none with
          | none =>
            rw [hgetR] at hpkR_i
            have := hpkR_i eR (by have := eR.isLt; omega)
            rw [← T.rightVert_eq] at this
            exact (this.not_gt hRs_lt_gx).elim
          | some vR =>
            rw [hgetL] at hpkL_i
            rw [hgetR] at hpkR_i
            dsimp only
            have hvL_pk_s : vL ∈ T.peak e (I1.lineF.eval hs, hs) := by
              have hltRs : T.gPoint (T.rightVert e) hs < (I1.lineF.eval hs : WithBot ℝ) := by
                have hle := ((T.visible_iff_mem_gPoint_fPoint hhs_gt.le (T.vert_mem_graph eR)).mp
                  ((hvisL_iff eR).mp hvisL_R)).1
                rw [← T.rightVert_eq] at hle
                exact lt_of_le_of_ne hle (T.rightVert_eq e ▸ (hno_eq hs hhs1 hhs2 eR).1)
              exact (hpkL_s hltRs vL).mpr ⟨hpkL_i.2.1, hpkL_i.1, fun w h1 h2 => hpkL_i.2.2 w h2 h1⟩
            have hvR_pk_s : vR ∈ T.peak e (I1.lineG.eval hs, hs) := by
              have hltLs : (I1.lineG.eval hs : WithTop ℝ) < T.fPoint (T.leftVert e) hs := by
                have hle := ((T.visible_iff_mem_gPoint_fPoint hhs_gt.le (T.vert_mem_graph eL)).mp
                  ((hvisR_iff eL).mp hvisR_L)).2
                rw [← T.leftVert_eq] at hle
                exact lt_of_le_of_ne hle (T.leftVert_eq e ▸ (hno_eq hs hhs1 hhs2 eL).2.symm)
              have hidx_eR : T.n - 1 - (T.n - 1 - eR.val) = eR.val := by have := eR.isLt; omega
              rw [hidx_eR] at hpkR_i
              exact (hpkR_s hltLs vR).mpr ⟨hpkR_i.2.1, hpkR_i.1, fun w h1 h2 => hpkR_i.2.2 w h2 h1⟩
            set DL := T.shadowDenomLine e I1.lineF (T.verts vL)
            set NL := T.shadowNumerLine e I1.lineF (T.verts vL)
            set DR := T.shadowDenomLine e I1.lineG (T.verts vR)
            set NR := T.shadowNumerLine e I1.lineG (T.verts vR)
            set A := NR.a * DL.a - NL.a * DR.a
            set B := (NR.a * DL.b + NR.b * DL.a) - (NL.a * DR.b + NL.b * DR.a)
            set C := NR.b * DL.b - NL.b * DR.b
            have hQ_eq : ∀ h : ℝ, quadEval A B C h =
                NR.eval h * DL.eval h - NL.eval h * DR.eval h := fun h => by
              rw [quadEval_eq, AffineLine.eval_eq, AffineLine.eval_eq, AffineLine.eval_eq,
                AffineLine.eval_eq]
              dsimp only [A, B, C]; ring
            have hcov_iff_Q : ∀ h : ℝ, I1.lo < h → (h : WithTop ℝ) < I1.hi →
                (T.CoversSet {(I1.lineF.eval h, h), (I1.lineG.eval h, h)} (T.edgeSeg e) ↔
                  0 ≤ quadEval A B C h) := by
              intro h h1 h2
              have hh_gt : T.maxY < h := hlo_max.trans_lt h1
              obtain ⟨hFL, hFR, hPL, hPR⟩ := hconst hs h hhs1 hhs2 h1 h2
              have hnotL_h : ¬ T.FullyVisible (T.edgeSeg e) (I1.lineF.eval h, h) := fun hv =>
                hnotL_s ((T.mem_fullVisEdges_iff _ _).mp
                  ((Set.ext_iff.mp hFL e).mpr ((T.mem_fullVisEdges_iff _ _).mpr hv)))
              have hnotR_h : ¬ T.FullyVisible (T.edgeSeg e) (I1.lineG.eval h, h) := fun hv =>
                hnotR_s ((T.mem_fullVisEdges_iff _ _).mp
                  ((Set.ext_iff.mp hFR e).mpr ((T.mem_fullVisEdges_iff _ _).mpr hv)))
              have hpkL_eq : T.peak e (I1.lineF.eval h, h) = T.peak e (I1.lineF.eval hs, hs) := by
                have hmem := (T.mem_partialVisEdges_iff _ _).mp
                  ((Set.ext_iff.mp hPL (e, T.peak e (I1.lineF.eval hs, hs))).mp
                    ((T.mem_partialVisEdges_iff _ _).mpr ⟨hnotL_s, rfl, ⟨vL, hvL_pk_s⟩⟩))
                exact hmem.2.1.symm
              have hpkR_eq : T.peak e (I1.lineG.eval h, h) = T.peak e (I1.lineG.eval hs, hs) := by
                have hmem := (T.mem_partialVisEdges_iff _ _).mp
                  ((Set.ext_iff.mp hPR (e, T.peak e (I1.lineG.eval hs, hs))).mp
                    ((T.mem_partialVisEdges_iff _ _).mpr ⟨hnotR_s, rfl, ⟨vR, hvR_pk_s⟩⟩))
                exact hmem.2.1.symm
              have hvL_pk_h : vL ∈ T.peak e (I1.lineF.eval h, h) := hpkL_eq.symm ▸ hvL_pk_s
              have hvR_pk_h : vR ∈ T.peak e (I1.lineG.eval h, h) := hpkR_eq.symm ▸ hvR_pk_s
              obtain ⟨hfx_L_h, hpkL_h, hempL_h⟩ :=
                T.peak_left_eq_argmax hh_gt (by rw [(hFG h h1.le h2.le).1]) hnotL_h
              obtain ⟨hR_gx_h, hpkR_h, hempR_h⟩ :=
                T.peak_right_eq_argmax hh_gt (by rw [(hFG h h1.le h2.le).2]) hnotR_h
              have hltRh : T.gPoint (T.rightVert e) h < (I1.lineF.eval h : WithBot ℝ) := by
                by_contra hge
                have := hempL_h (not_lt.mp hge)
                rw [this] at hvL_pk_h; cases hvL_pk_h
              have hltLh : (I1.lineG.eval h : WithTop ℝ) < T.fPoint (T.leftVert e) h := by
                by_contra hge
                have := hempR_h (not_lt.mp hge)
                rw [this] at hvR_pk_h; cases hvR_pk_h
              obtain ⟨hvL_fx, hvL_le, hvL_max⟩ := (hpkL_h hltRh vL).mp hvL_pk_h
              obtain ⟨hvR_gx, hvR_ge, hvR_max⟩ := (hpkR_h hltLh vR).mp hvR_pk_h
              have hvisL_p : ∀ p ∈ T.edgeSeg e,
                  T.Visible (I1.lineF.eval h, h) p ↔ NL.eval h ≤ DL.eval h * p.1 := by
                intro p hp
                rw [← T.left_shadow_iff_denom_numer hvL_fx hp]
                have hp' := (T.mem_edgeSeg_iff e p).mp hp
                have hfp : I1.lineF.eval h < p.1 := hfx_L_h.trans_le hp'.1
                rw [T.visible_right_of_guard_iff_slope hh_gt.le (T.edgeSeg_subset_graph e hp) hfp]
                constructor
                · intro hall
                  have hvL_le_p : (T.verts vL).1 ≤ p.1 :=
                    (by rw [T.leftVert_eq]; exact T.strictMono_x.monotone hvL_le :
                      (T.verts vL).1 ≤ (T.leftVert e).1).trans hp'.1
                  rcases hvL_le_p.eq_or_lt with heq | hlt
                  · have hvLp : T.verts vL = p :=
                      T.eq_of_mem_graph_of_fst_eq (T.vert_mem_graph vL)
                        (T.edgeSeg_subset_graph e hp) heq
                    rw [hvLp, segSlope_eq]; field_simp [(sub_pos.mpr hfp).ne']; linarith
                  · have hs' := hall vL hvL_fx hlt
                    rw [segSlope_eq (I1.lineF.eval h, h) p, le_div_iff₀ (sub_pos.mpr hfp)] at hs'
                    linarith
                · intro hge j hfj hjp
                  have hj_le : j ≤ eL := by
                    by_contra hgt
                    have hR_le : eR ≤ j := by
                      change eR.val ≤ j.val; have : eL.val < j.val := not_le.mp hgt
                      dsimp only [eL, eR] at this ⊢
                      rw [T.leftIdx_val] at this; rw [T.rightIdx_val]; omega
                    have : (T.rightVert e).1 ≤ (T.verts j).1 := by
                      rw [T.rightVert_eq]; exact T.strictMono_x.monotone hR_le
                    linarith [hp'.2.1]
                  have h1' := hvL_max j hfj hj_le
                  rw [segSlope_eq (I1.lineF.eval h, h) p, le_div_iff₀ (sub_pos.mpr hfp)]
                  have h2' : segSlope (I1.lineF.eval h, h) (T.verts vL) * (p.1 - I1.lineF.eval h) ≤
                      p.2 - h := by linarith
                  exact (mul_le_mul_of_nonneg_right h1' (sub_pos.mpr hfp).le).trans h2'
              have hvisR_p : ∀ p ∈ T.edgeSeg e,
                  T.Visible (I1.lineG.eval h, h) p ↔ DR.eval h * p.1 ≤ NR.eval h := by
                intro p hp
                rw [← T.right_shadow_iff_denom_numer hvR_gx hp]
                have hp' := (T.mem_edgeSeg_iff e p).mp hp
                have hpg : p.1 < I1.lineG.eval h := hp'.2.1.trans_lt hR_gx_h
                rw [T.visible_left_of_guard_iff_revSlope hh_gt.le (T.edgeSeg_subset_graph e hp) hpg]
                constructor
                · intro hall
                  have hp_le_vR : p.1 ≤ (T.verts vR).1 :=
                    hp'.2.1.trans (by rw [T.rightVert_eq]; exact T.strictMono_x.monotone hvR_ge)
                  rcases hp_le_vR.eq_or_lt with heq | hlt
                  · have hvRp : T.verts vR = p :=
                      T.eq_of_mem_graph_of_fst_eq (T.vert_mem_graph vR)
                        (T.edgeSeg_subset_graph e hp) heq.symm
                    rw [hvRp, revSlope_eq]; field_simp [(sub_pos.mpr hpg).ne']; linarith
                  · have hs' := hall vR hlt hvR_gx
                    rw [revSlope_eq (I1.lineG.eval h, h) p, le_div_iff₀ (sub_pos.mpr hpg)] at hs'
                    linarith
                · intro hge j hpj hjg
                  have hR_le : eR ≤ j := by
                    by_contra hlt
                    have hj_le : j ≤ eL := by
                      change j.val ≤ eL.val; have : j.val < eR.val := not_le.mp hlt
                      dsimp only [eL, eR] at this ⊢
                      rw [T.rightIdx_val] at this; rw [T.leftIdx_val]; omega
                    have : (T.verts j).1 ≤ (T.leftVert e).1 := by
                      rw [T.leftVert_eq]; exact T.strictMono_x.monotone hj_le
                    linarith [hp'.1]
                  have h1' := hvR_max j hjg hR_le
                  rw [revSlope_eq (I1.lineG.eval h, h) p, le_div_iff₀ (sub_pos.mpr hpg)]
                  have h2' : revSlope (I1.lineG.eval h, h) (T.verts vR) * (I1.lineG.eval h - p.1) ≤
                      p.2 - h := by linarith
                  exact (mul_le_mul_of_nonneg_right h1' (sub_pos.mpr hpg).le).trans h2'
              have hL_not_L : DL.eval h * (T.leftVert e).1 < NL.eval h := by
                have hR_vis_L : T.Visible (I1.lineF.eval h, h) (T.rightVert e) :=
                  (T.visible_left_iff_gPoint_le hh_gt.le (T.rightVert_mem_graph e)
                    (hfx_L_h.trans (T.leftVert_x_lt_rightVert_x e)).le).mpr hltRh.le
                have hL_not : ¬ T.Visible (I1.lineF.eval h, h) (T.leftVert e) := fun hLv =>
                  hnotL_h ((T.fullyVisible_edge_iff_endpoints hh_gt.le).mpr ⟨hLv, hR_vis_L⟩)
                exact lt_of_not_ge fun hle =>
                  hL_not ((hvisL_p _ (T.leftVert_mem_edgeSeg e)).mpr hle)
              have hR_vis_L : NL.eval h ≤ DL.eval h * (T.rightVert e).1 :=
                (hvisL_p _ (T.rightVert_mem_edgeSeg e)).mp
                  ((T.visible_left_iff_gPoint_le hh_gt.le (T.rightVert_mem_graph e)
                    (hfx_L_h.trans (T.leftVert_x_lt_rightVert_x e)).le).mpr hltRh.le)
              have hDL_pos : 0 < DL.eval h := by nlinarith [T.edgeDx_pos e]
              have hL_vis_R : DR.eval h * (T.leftVert e).1 ≤ NR.eval h :=
                (hvisR_p _ (T.leftVert_mem_edgeSeg e)).mp
                  ((T.visible_right_iff_le_fPoint hh_gt.le (T.leftVert_mem_graph e)
                    ((T.leftVert_x_lt_rightVert_x e).trans hR_gx_h).le).mpr hltLh.le)
              have hR_not_R : NR.eval h < DR.eval h * (T.rightVert e).1 := by
                have hL_vis_R' : T.Visible (I1.lineG.eval h, h) (T.leftVert e) :=
                  (T.visible_right_iff_le_fPoint hh_gt.le (T.leftVert_mem_graph e)
                    ((T.leftVert_x_lt_rightVert_x e).trans hR_gx_h).le).mpr hltLh.le
                have hR_not : ¬ T.Visible (I1.lineG.eval h, h) (T.rightVert e) := fun hRv =>
                  hnotR_h ((T.fullyVisible_edge_iff_endpoints hh_gt.le).mpr ⟨hL_vis_R', hRv⟩)
                exact lt_of_not_ge fun hle =>
                  hR_not ((hvisR_p _ (T.rightVert_mem_edgeSeg e)).mpr hle)
              have hDR_pos : 0 < DR.eval h := by nlinarith [T.edgeDx_pos e]
              rw [T.coversSet_iff, hQ_eq h]
              constructor
              · intro hcov_e
                by_contra hlt_Q
                have hlt' : NR.eval h / DR.eval h < NL.eval h / DL.eval h := by
                  rw [div_lt_div_iff₀ hDR_pos hDL_pos]; linarith
                set xm := (NR.eval h / DR.eval h + NL.eval h / DL.eval h) / 2
                have hxm_gt : NR.eval h / DR.eval h < xm := by dsimp [xm]; linarith
                have hxm_lt : xm < NL.eval h / DL.eval h := by dsimp [xm]; linarith
                have hL_le_R : (T.leftVert e).1 ≤ NR.eval h / DR.eval h :=
                  (le_div_iff₀ hDR_pos).mpr (by linarith)
                have hL_le_xm : (T.leftVert e).1 ≤ xm := hL_le_R.trans hxm_gt.le
                have hxm_le_R : xm ≤ (T.rightVert e).1 :=
                  hxm_lt.le.trans ((div_le_iff₀ hDL_pos).mpr (by linarith))
                set pm : ℝ × ℝ := (xm, T.edgeLine e xm)
                have hpm_mem : pm ∈ T.edgeSeg e :=
                  (T.mem_edgeSeg_iff e pm).mpr ⟨hL_le_xm, hxm_le_R, rfl⟩
                obtain ⟨u, hu, huv⟩ := hcov_e pm hpm_mem
                rcases Finset.mem_insert.mp hu with rfl | hu'
                · have h1' := (hvisL_p pm hpm_mem).mp huv
                  have h2' : NL.eval h / DL.eval h ≤ xm :=
                    (div_le_iff₀ hDL_pos).mpr (by dsimp [pm] at h1'; linarith)
                  linarith
                · rcases Finset.mem_singleton.mp hu' with rfl
                  have h1' := (hvisR_p pm hpm_mem).mp huv
                  have h2' : xm ≤ NR.eval h / DR.eval h :=
                    (le_div_iff₀ hDR_pos).mpr (by dsimp [pm] at h1'; linarith)
                  linarith
              · intro hQ_ge p hp
                by_cases hL : NL.eval h ≤ DL.eval h * p.1
                · exact ⟨(I1.lineF.eval h, h), Finset.mem_insert_self _ _, (hvisL_p p hp).mpr hL⟩
                · refine ⟨(I1.lineG.eval h, h),
                    Finset.mem_insert_of_mem (Finset.mem_singleton_self _), (hvisR_p p hp).mpr ?_⟩
                  have hltL : DL.eval h * p.1 < NL.eval h := not_le.mp hL
                  nlinarith
            have hQ_mono : ∀ h₁ h₂ : ℝ, I1.lo < h₁ → h₁ ≤ h₂ → (h₂ : WithTop ℝ) < I1.hi →
                0 ≤ quadEval A B C h₁ → 0 ≤ quadEval A B C h₂ := by
              intro h₁ h₂ ha hle hb hq1
              have hcov1 := (hcov_iff_Q h₁ ha ((WithTop.coe_le_coe.mpr hle).trans_lt hb)).mpr hq1
              refine (hcov_iff_Q h₂ (ha.trans_le hle) hb).mp ?_
              rw [T.coversSet_iff] at hcov1 ⊢
              intro p hp
              have hh1 : T.maxY ≤ h₁ := hlo_max.trans ha.le
              have hh2 : T.maxY ≤ h₂ := hh1.trans hle
              obtain ⟨u, hu, huv⟩ := hcov1 p hp
              rcases Finset.mem_insert.mp hu with rfl | hu'
              · have huv' := T.visible_of_add_y_nonneg (sub_nonneg.mpr hle) huv
                have heq : (I1.lineF.eval h₁, h₁ + (h₂ - h₁)) = (I1.lineF.eval h₁, h₂) := by
                  ext <;> [rfl; ring]
                rw [heq] at huv'
                have hf_le : I1.lineF.eval h₁ ≤ I1.lineF.eval h₂ := by
                  have h12 := T.fFunc_mono hh1 hle
                  rw [(hFG h₁ ha.le ((WithTop.coe_le_coe.mpr hle).trans_lt hb).le).1,
                    (hFG h₂ (ha.trans_le hle).le hb.le).1, WithTop.coe_le_coe] at h12
                  exact h12
                have hsub := T.visSet_subset_visSet_fFunc hh2
                  (by rw [(hFG h₂ (ha.trans_le hle).le hb.le).1]) hf_le
                exact ⟨(I1.lineF.eval h₂, h₂), Finset.mem_insert_self _ _,
                  (T.mem_visSet_iff _ _).mp (hsub ((T.mem_visSet_iff _ _).mpr huv'))⟩
              · rcases Finset.mem_singleton.mp hu' with rfl
                have huv' := T.visible_of_add_y_nonneg (sub_nonneg.mpr hle) huv
                have heq : (I1.lineG.eval h₁, h₁ + (h₂ - h₁)) = (I1.lineG.eval h₁, h₂) := by
                  ext <;> [rfl; ring]
                rw [heq] at huv'
                have hg_le : I1.lineG.eval h₂ ≤ I1.lineG.eval h₁ := by
                  have h12 := T.gFunc_anti hh1 hle
                  rw [(hFG h₁ ha.le ((WithTop.coe_le_coe.mpr hle).trans_lt hb).le).2,
                    (hFG h₂ (ha.trans_le hle).le hb.le).2, WithBot.coe_le_coe] at h12
                  exact h12
                have hsub := T.visSet_subset_visSet_gFunc hh2
                  (by rw [(hFG h₂ (ha.trans_le hle).le hb.le).2]) hg_le
                exact ⟨(I1.lineG.eval h₂, h₂),
                  Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
                  (T.mem_visSet_iff _ _).mp (hsub ((T.mem_visSet_iff _ _).mpr huv'))⟩
            obtain ⟨hqt1, hqt2, hqt3⟩ := quadThreshold_spec hlo_hi hQ_mono
            have hect := T.edgeCoverThreshold_eq e I1.lineF I1.lineG (T.verts vL) (T.verts vR)
              I1.lo I1.hi
            dsimp only at hect
            rw [hect]
            refine ⟨hqt1, hqt2, fun h h1 h2 => (hcov_iff_Q h h1 h2).trans (hqt3 h h1 h2)⟩
  have hmem_iff : ∀ x, x ∈ ⟪T.scanTwoEdgeThresholdsM I1 hs parL parR peaksL peaksR 0 []⟫ ↔
      ∃ e : Fin T.numEdges, edgeTh e = x := fun x => by
    have hm := T.scanTwoEdgeThresholdsM_mem I1 hs parL parR peaksL peaksR 0 [] x
    dsimp only at hm
    rw [hm]
    simp only [List.not_mem_nil, false_or, Nat.zero_le, true_and]
    rfl
  refine ⟨fun th hth => ?_, fun h h1 h2 => ?_⟩
  · obtain ⟨e, rfl⟩ := (hmem_iff th).mp hth
    exact ⟨(hedge_spec e).1, (hedge_spec e).2.1⟩
  · constructor
    · intro hcov th hth
      obtain ⟨e, rfl⟩ := (hmem_iff th).mp hth
      refine ((hedge_spec e).2.2 h h1 h2).mp ?_
      rw [T.coversSet_iff]
      exact fun p hp => (T.covers_iff _).mp hcov p (T.edgeSeg_subset_graph e hp)
    · intro hall
      rw [T.covers_iff]
      intro p hp
      have hpU : p ∈ ⋃ e : Fin T.numEdges, T.edgeSeg e := T.graph_eq_iUnion_edgeSeg ▸ hp
      obtain ⟨e, hpe⟩ := Set.mem_iUnion.mp hpU
      have hcov_e := ((hedge_spec e).2.2 h h1 h2).mpr (hall (edgeTh e) ((hmem_iff _).mpr ⟨e, rfl⟩))
      exact (T.coversSet_iff _ _).mp hcov_e p hpe

/-- **Theorem 1** (`thm:ATC_two`, `main.tex:697-715`): `solveATCTwoM` computes an exact optimal
altitude $h^*$ and a valid 2-guard cover $G$ on $L(h^*)$ satisfying `T.IsOptimalATC 2 h* G`. -/
theorem solveATCTwoM_spec :
    let res := ⟪T.solveATCTwoM⟫
    T.IsOptimalATC 2 res.1 res.2 := by
  unfold solveATCTwoM
  simp only [ret_bind, T.computeMaxYM_ret]
  by_cases hfeas0 : ⟪T.checkATCFeasibleM 2 T.maxY⟫ = true
  · simp only [hfeas0, ↓reduceIte, ret_bind, ret_pure]
    have hfeas : T.ATCFeasible 2 T.maxY := (T.checkATCFeasibleM_spec le_rfl).mp hfeas0
    have heq : T.maxY = T.optAltitude 2 :=
      le_antisymm (T.maxY_le_optAltitude (by omega)) (T.optAltitude_le_of_feasible hfeas)
    exact T.isOptimalATC_of_eq_optAltitude (by omega) heq
  · simp only [hfeas0, Bool.false_eq_true, ↓reduceIte, ret_bind, ret_pure]
    have hnot0 : ¬ T.ATCFeasible 2 T.maxY := fun hf =>
      hfeas0 ((T.checkATCFeasibleM_spec le_rfl).mpr hf)
    obtain ⟨h0_max, h0_lt, h0_star, hstar_0, haF, haG, hFG0⟩ :=
      T.computeFirstIntervalM_spec (k := 2) (by omega) hnot0
    set I0 := ⟪T.computeFirstIntervalM 2⟫
    obtain ⟨h1_max, _, h1_lt, _, h1_star, hstar_1, _, _, hFG1, hno_eq, hconst⟩ :=
      T.computeSecondIntervalM_spec (k := 2) (by omega) h0_max h0_star hstar_0 haF haG hFG0
    set I1 := ⟪T.computeSecondIntervalM 2 I0⟫
    set hs := midRight I1.lo I1.hi
    have ⟨hhs1, hhs2⟩ := midRight_spec h1_lt
    have ⟨_, hpkL⟩ := T.scanLeftPeaksAuxM_spec (I1.lineF.eval hs) hs 0 (Nat.zero_le _) none #[]
      rfl (fun _ hw => by omega) (fun _ hi => by omega)
    have ⟨_, hpkR⟩ := T.scanRightPeaksAuxM_spec (I1.lineG.eval hs) hs T.n le_rfl none #[]
      (by simp) (fun w hw => by have := w.isLt; omega) (fun _ hi => by omega)
    set parL := ⟪T.computeSptLeftM⟫
    set parR := ⟪T.computeSptRightM⟫
    set peaksL := ⟪T.scanLeftPeaksAuxM (I1.lineF.eval hs) hs 0 none #[]⟫
    set peaksR := ⟪T.scanRightPeaksAuxM (I1.lineG.eval hs) hs T.n le_rfl none #[]⟫
    set ths := ⟪T.scanTwoEdgeThresholdsM I1 hs parL parR peaksL peaksR 0 []⟫
    obtain ⟨hths_bounds, hths_cov⟩ := T.two_edge_threshold_spec h1_max h1_lt hFG1 hno_eq hconst
      hs hhs1 hhs2 parL parR T.computeSptLeftM_correct T.computeSptRightM_correct
      peaksL peaksR hpkL hpkR
    obtain ⟨hmax_lo, hmax_ge, hmax_mem⟩ := listMaxWithTopM_spec (I1.lo : WithTop ℝ) ths
    set hStarWT := ⟪listMaxWithTopM (I1.lo : WithTop ℝ) ths⟫
    have hmax_le_hi : hStarWT ≤ I1.hi := by
      rcases hmax_mem with heq | hmem
      · exact heq ▸ h1_lt.le
      · exact (hths_bounds hStarWT hmem).2
    have hWT_eq : hStarWT = (T.optAltitude 2 : WithTop ℝ) := by
      apply le_antisymm
      · by_contra hgt
        have hlt : (T.optAltitude 2 : WithTop ℝ) < hStarWT := not_le.mp hgt
        have ⟨hm1, hm2⟩ := midRight_spec hlt
        set hm := midRight (T.optAltitude 2) hStarWT
        have hm_gt_lo : I1.lo < hm := h1_star.trans hm1
        have hm_lt_hi : (hm : WithTop ℝ) < I1.hi := hm2.trans_le hmax_le_hi
        have hm_feas : T.ATCFeasible 2 hm :=
          (T.atcFeasible_iff_optAltitude_le (by omega) hm).mpr hm1.le
        have hm_cov := (T.atcFeasible_two_iff_covers_fg (h1_max.trans hm_gt_lo.le)
          (hFG1 hm hm_gt_lo.le hm_lt_hi.le).1 (hFG1 hm hm_gt_lo.le hm_lt_hi.le).2).mp hm_feas
        have hall := (hths_cov hm hm_gt_lo hm_lt_hi).mp hm_cov
        have hle_hm : hStarWT ≤ (hm : WithTop ℝ) := by
          rcases hmax_mem with heq | hmem
          · exact heq ▸ WithTop.coe_le_coe.mpr hm_gt_lo.le
          · exact hall hStarWT hmem
        exact hm2.not_ge hle_hm
      · by_contra hlt
        have hgt : hStarWT < (T.optAltitude 2 : WithTop ℝ) := not_le.mp hlt
        cases hW : hStarWT with
        | top => rw [hW] at hgt; exact not_top_lt hgt
        | coe w =>
          have hw_lt : w < T.optAltitude 2 := WithTop.coe_lt_coe.mp (hW ▸ hgt)
          have hw_ge : I1.lo ≤ w := WithTop.coe_le_coe.mp (hW ▸ hmax_lo)
          set hm := (w + T.optAltitude 2) / 2
          have hm_gt_w : w < hm := by dsimp [hm]; linarith
          have hm_lt_opt : hm < T.optAltitude 2 := by dsimp [hm]; linarith
          have hm_gt_lo : I1.lo < hm := hw_ge.trans_lt hm_gt_w
          have hm_lt_hi : (hm : WithTop ℝ) < I1.hi :=
            (WithTop.coe_lt_coe.mpr hm_lt_opt).trans_le hstar_1
          have hall : ∀ th ∈ ths, th ≤ (hm : WithTop ℝ) := fun th hth =>
            (hmax_ge th hth).trans (by rw [hW]; exact WithTop.coe_le_coe.mpr hm_gt_w.le)
          have hm_cov := (hths_cov hm hm_gt_lo hm_lt_hi).mpr hall
          have hm_feas := (T.atcFeasible_two_iff_covers_fg (h1_max.trans hm_gt_lo.le)
            (hFG1 hm hm_gt_lo.le hm_lt_hi.le).1 (hFG1 hm hm_gt_lo.le hm_lt_hi.le).2).mpr hm_cov
          have hle_opt := T.optAltitude_le_of_feasible hm_feas
          linarith
    have huntop : hStarWT.untopD I1.lo = T.optAltitude 2 := by rw [hWT_eq]; rfl
    rw [huntop]
    exact T.isOptimalATC_of_eq_optAltitude (by omega) rfl

end Terrain

end Papers.arxiv_2505_02373

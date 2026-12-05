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

public import Papers.arxiv_2505_02373.ATCMultiPhase1Helpers

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Phase 1 Shadow-Cutpoint Bridges and Constant-Blocker Lemmas

This module proves the left/right shadow-cutpoint bridges and blocker-constancy lemmas on
`(loA, hiA)` used in `ATCMultiPhase1.lean` (**Lemma 16** Phase 1 & **Theorem 3**).

## Main results

- `Papers.arxiv_2505_02373.Terrain.phase1_left_shadow`, `phase1_right_shadow`: shadow-cutpoint
  bridges on `(loA, hiA)`.
- `Papers.arxiv_2505_02373.Terrain.phase1_blocker_left`, `phase1_blocker_right`: constancy of
  right/left blocker vertices on `(loA, hiA)`.
-/

public section

namespace Papers.arxiv_2505_02373

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM Polynomial Filter Topology

namespace Terrain

variable (T : Terrain)

/-! ### Shadow-cutpoint bridges, constant blockers, and uncovered-edge characterization -/

/-- Left shadow-cutpoint bridge on `(loA, hiA)` for Phase 1. -/
lemma phase1_left_shadow {i : ℕ} (hi : 2 ≤ i)
    {Iprev : MultiInterval (i - 1)} (hmax_p : T.maxY ≤ Iprev.lo)
    (hposF_p : Iprev.fnF.PosOn Iprev.lo Iprev.hi)
    (hFG_p : ∀ h : ℝ, Iprev.lo < h → (h : WithTop ℝ) < Iprev.hi →
      T.fFuncI (i - 1) h = (Iprev.fnF.eval h : WithTop ℝ) ∧
      T.gFuncI (i - 1) h = (Iprev.fnG.eval h : WithBot ℝ) ∧
      Iprev.fnF.eval h < Iprev.fnG.eval h)
    (hno_cross_p : ∀ h : ℝ, Iprev.lo < h → (h : WithTop ℝ) < Iprev.hi → ∀ v : Fin T.n,
      T.gPoint (T.verts v) h ≠ (Iprev.fnF.eval h : WithBot ℝ) ∧
      T.fPoint (T.verts v) h ≠ (Iprev.fnG.eval h : WithTop ℝ))
    (hconst_p : ∀ h₁ h₂ : ℝ, Iprev.lo < h₁ → (h₁ : WithTop ℝ) < Iprev.hi →
      Iprev.lo < h₂ → (h₂ : WithTop ℝ) < Iprev.hi →
      (∀ v : Fin T.n,
        (Iprev.fnF.eval h₁ < (T.verts v).1 ↔ Iprev.fnF.eval h₂ < (T.verts v).1) ∧
        ((T.verts v).1 < Iprev.fnG.eval h₁ ↔ (T.verts v).1 < Iprev.fnG.eval h₂)) ∧
      (∀ v : Fin T.n,
        (T.gPoint (T.verts v) h₁ ≤ (Iprev.fnF.eval h₁ : WithBot ℝ) ↔
          T.gPoint (T.verts v) h₂ ≤ (Iprev.fnF.eval h₂ : WithBot ℝ)) ∧
        ((Iprev.fnG.eval h₁ : WithTop ℝ) ≤ T.fPoint (T.verts v) h₁ ↔
          (Iprev.fnG.eval h₂ : WithTop ℝ) ≤ T.fPoint (T.verts v) h₂)) ∧
      T.fullVisSet (i - 1) h₁ = T.fullVisSet (i - 1) h₂ ∧
      T.partialLeftSet (i - 1) h₁ = T.partialLeftSet (i - 1) h₂ ∧
      T.partialRightSet (i - 1) h₁ = T.partialRightSet (i - 1) h₂)
    {hs0 : ℝ} (hhs0_a : Iprev.lo < hs0) (hhs0_b : (hs0 : WithTop ℝ) < Iprev.hi)
    {peaksL : Array (Option (Fin T.n))}
    (hpkL : ∀ j < T.n, match peaksL.getD j none with
      | none => ∀ w : Fin T.n, w.val ≤ j → (T.verts w).1 ≤ Iprev.fnF.eval hs0
      | some mb => mb.val ≤ j ∧ Iprev.fnF.eval hs0 < (T.verts mb).1 ∧
          ∀ w : Fin T.n, w.val ≤ j → Iprev.fnF.eval hs0 < (T.verts w).1 →
            segSlope (Iprev.fnF.eval hs0, hs0) (T.verts w) ≤
              segSlope (Iprev.fnF.eval hs0, hs0) (T.verts mb))
    {loA loB : ℝ} {hiA hiB : WithTop ℝ}
    (hloA_ge : Iprev.lo ≤ loA) (hhiA_le : hiA ≤ Iprev.hi)
    (hlo_loB : Iprev.lo ≤ loB) (hhiB_hi : hiB ≤ Iprev.hi)
    {hsB : ℝ} (hhsB_a : loB < hsB) (hhsB_b : (hsB : WithTop ℝ) < hiB) :
    ∀ (e : Fin T.numEdges),
      e ∉ T.fullVisSet (i - 1) hsB →
      T.Visible (Iprev.fnF.eval hsB, hsB) (T.rightVert e) →
      ∃ v₁ : Fin T.n,
        peaksL.getD (T.leftIdx e).val none = some v₁ ∧
        (∀ h : ℝ, loA < h → (h : WithTop ℝ) < hiA →
          let p := T.leftVisCut e (Iprev.fnF.eval h) h
          (T.leftVert e).1 < p.1 ∧ p.1 < (T.rightVert e).1 ∧
          (T.shadowHitAlpha e Iprev.fnF v₁).eval h < 0 ∧
          p = T.shadowHitPointEval e Iprev.fnF v₁ h ∧
          (p.2 - h) * ((T.verts v₁).1 - Iprev.fnF.eval h) =
            ((T.verts v₁).2 - h) * (p.1 - Iprev.fnF.eval h) ∧
          (T.shadowHitAlpha e Iprev.fnF v₁).eval h * p.1 =
            (T.shadowHitBeta e Iprev.fnF v₁).eval h) := by
  have hi1 : 1 ≤ i - 1 := by omega
  have hposF_p' := (RatFuncDeg.posOn_iff Iprev.fnF Iprev.lo Iprev.hi).mp hposF_p
  intro e hnotU hvisR_B
  have hhsB_1 : Iprev.lo < hsB := hlo_loB.trans_lt hhsB_a
  have hhsB_2 : (hsB : WithTop ℝ) < Iprev.hi := hhsB_b.trans_le hhiB_hi
  have hhB : T.maxY < hsB := (hmax_p.trans hlo_loB).trans_lt hhsB_a
  have ⟨hfB, hgB, hltB⟩ := hFG_p hsB hhsB_1 hhsB_2
  have huncB : T.uncoveredSubSeg e (Iprev.fnF.eval hsB) (Iprev.fnG.eval hsB) hsB ≠ none :=
    mt (T.mem_fullVisSet_iff_uncoveredSubSeg_none hi1 hhB.le hfB hgB hltB e).mpr hnotU
  have hfxB : Iprev.fnF.eval hsB < (T.leftVert e).1 := by
    by_contra hle; apply huncB; rw [T.uncoveredSubSeg_eq]; simp [not_lt.mp hle]
  have hfx0 : Iprev.fnF.eval hs0 < (T.leftVert e).1 := by
    rw [T.leftVert_eq]
    exact (hconst_p hsB hs0 hhsB_1 hhsB_2 hhs0_a hhs0_b).1 (T.leftIdx e) |>.1.mp
      (by rw [← T.leftVert_eq]; exact hfxB)
  have hpkL_i := hpkL (T.leftIdx e).val (T.leftIdx e).isLt
  cases hgetL : peaksL.getD (T.leftIdx e).val none with
  | none =>
    rw [hgetL] at hpkL_i
    have := hpkL_i (T.leftIdx e) le_rfl
    rw [← T.leftVert_eq] at this; exact (this.not_gt hfx0).elim
  | some v₁ =>
    refine ⟨v₁, rfl, fun h ha hb => ?_⟩
    rw [hgetL] at hpkL_i
    have h1 : Iprev.lo < h := hloA_ge.trans_lt ha
    have h2 : (h : WithTop ℝ) < Iprev.hi := hb.trans_le hhiA_le
    have hh : T.maxY < h := (hmax_p.trans hloA_ge).trans_lt ha
    have ⟨hfh, hgh, hlth⟩ := hFG_p h h1 h2
    have hnotUh : e ∉ T.fullVisSet (i - 1) h := by
      rw [← (hconst_p hsB h hhsB_1 hhsB_2 h1 h2).2.2.1]; exact hnotU
    have hunc_h : T.uncoveredSubSeg e (Iprev.fnF.eval h) (Iprev.fnG.eval h) h ≠ none :=
      mt (T.mem_fullVisSet_iff_uncoveredSubSeg_none hi1 hh.le hfh hgh hlth e).mpr hnotUh
    have hfx_h : Iprev.fnF.eval h < (T.leftVert e).1 := by
      by_contra hle; apply hunc_h; rw [T.uncoveredSubSeg_eq]; simp [not_lt.mp hle]
    have hgx_h : (T.rightVert e).1 < Iprev.fnG.eval h := by
      by_contra hle; apply hunc_h; rw [T.uncoveredSubSeg_eq]; simp [not_lt.mp hle]
    have hnf_h : ¬ T.FullyVisible (T.edgeSeg e) (Iprev.fnF.eval h, h) := fun hv => by
      apply hunc_h; rw [T.uncoveredSubSeg_eq]
      have hL := T.leftVisCut_of_fullyVisible hv
      have hR := ((T.mem_edgeSeg_iff e _).mp (T.rightVisCut_spec hh.le hgx_h).1).1
      simp [hfx_h.not_ge, hgx_h.not_ge, hL, hR.not_gt]
    have hgR_le_B : T.gPoint (T.rightVert e) hsB ≤ (Iprev.fnF.eval hsB : WithBot ℝ) :=
      (T.visible_left_iff_gPoint_le hhB.le (T.rightVert_mem_graph e)
        (hfxB.trans (T.leftVert_x_lt_rightVert_x e)).le).mp hvisR_B
    have hgR_le_h : T.gPoint (T.rightVert e) h ≤ (Iprev.fnF.eval h : WithBot ℝ) := by
      rw [T.rightVert_eq]
      exact ((hconst_p hsB h hhsB_1 hhsB_2 h1 h2).2.1 (T.rightIdx e)).1.mp
        (by rw [← T.rightVert_eq]; exact hgR_le_B)
    have hgR_lt_h : T.gPoint (T.rightVert e) h < (Iprev.fnF.eval h : WithBot ℝ) :=
      lt_of_le_of_ne hgR_le_h (by rw [T.rightVert_eq]; exact (hno_cross_p h h1 h2 (T.rightIdx e)).1)
    have hvisR_h : T.Visible (Iprev.fnF.eval h, h) (T.rightVert e) :=
      (T.visible_left_iff_gPoint_le hh.le (T.rightVert_mem_graph e)
        (hfx_h.trans (T.leftVert_x_lt_rightVert_x e)).le).mpr hgR_le_h
    have hnf0 : ¬ T.FullyVisible (T.edgeSeg e) (Iprev.fnF.eval hs0, hs0) := by
      have hnotU0 : e ∉ T.fullVisSet (i - 1) hs0 := by
        rw [← (hconst_p hsB hs0 hhsB_1 hhsB_2 hhs0_a hhs0_b).2.2.1]; exact hnotU
      have ⟨hf0, hg0, hlt0⟩ := hFG_p hs0 hhs0_a hhs0_b
      have hh0 : T.maxY ≤ hs0 := hmax_p.trans hhs0_a.le
      have hunc0 : T.uncoveredSubSeg e (Iprev.fnF.eval hs0) (Iprev.fnG.eval hs0) hs0 ≠ none :=
        mt (T.mem_fullVisSet_iff_uncoveredSubSeg_none hi1 hh0 hf0 hg0 hlt0 e).mpr hnotU0
      intro hv; apply hunc0; rw [T.uncoveredSubSeg_eq]
      have hgx0 : (T.rightVert e).1 < Iprev.fnG.eval hs0 := by
        by_contra hle; apply hunc0; rw [T.uncoveredSubSeg_eq]; simp [not_lt.mp hle]
      have hL := T.leftVisCut_of_fullyVisible hv
      have hR := ((T.mem_edgeSeg_iff e _).mp (T.rightVisCut_spec hh0 hgx0).1).1
      simp [hfx0.not_ge, hgx0.not_ge, hL, hR.not_gt]
    have hgR_lt_0 : T.gPoint (T.rightVert e) hs0 < (Iprev.fnF.eval hs0 : WithBot ℝ) := by
      have hle0 : T.gPoint (T.rightVert e) hs0 ≤ (Iprev.fnF.eval hs0 : WithBot ℝ) := by
        rw [T.rightVert_eq]
        exact ((hconst_p hsB hs0 hhsB_1 hhsB_2 hhs0_a hhs0_b).2.1 (T.rightIdx e)).1.mp
          (by rw [← T.rightVert_eq]; exact hgR_le_B)
      exact lt_of_le_of_ne hle0
        (by rw [T.rightVert_eq]; exact (hno_cross_p hs0 hhs0_a hhs0_b (T.rightIdx e)).1)
    have hv1_pk0 : v₁ ∈ T.peak e (Iprev.fnF.eval hs0, hs0) :=
      ((T.peak_left_eq_argmax_of_lt (hmax_p.trans_lt hhs0_a) hfx0 hnf0).1 hgR_lt_0 v₁).mpr
        ⟨hpkL_i.2.1, hpkL_i.1, fun w hw1 hw2 => hpkL_i.2.2 w hw2 hw1⟩
    have hpk_eq : T.peak e (Iprev.fnF.eval hs0, hs0) = T.peak e (Iprev.fnF.eval h, h) := by
      have hV := (hconst_p hs0 h hhs0_a hhs0_b h1 h2).2.2.2.1
      have hmem0 : (e, T.peak e (Iprev.fnF.eval hs0, hs0)) ∈ T.partialLeftSet (i - 1) hs0 :=
        (T.mem_partialLeftSet_iff _ _ _).mpr
          ⟨by rw [(hconst_p hs0 hsB hhs0_a hhs0_b hhsB_1 hhsB_2).2.2.1]; exact hnotU,
            Iprev.fnF.eval hs0, (hFG_p hs0 hhs0_a hhs0_b).1, rfl⟩
      rw [hV, T.mem_partialLeftSet_iff] at hmem0
      obtain ⟨_, fx', hfx', heq'⟩ := hmem0
      have : fx' = Iprev.fnF.eval h := WithTop.coe_injective (hfx'.symm.trans hfh)
      rwa [this] at heq'
    have hv1_h :=
      ((T.peak_left_eq_argmax_of_lt hh hfx_h hnf_h).1 hgR_lt_h v₁).mp (hpk_eq ▸ hv1_pk0)
    obtain ⟨hslopeL, hL_ray, hL_lt_R⟩ :=
      T.leftVisCut_shadow_ray hh.le hfx_h hnf_h hvisR_h hv1_h.1 hv1_h.2.1 hv1_h.2.2
    have hα_neg := T.shadowHitAlpha_neg_of_left_shadow e Iprev.fnF v₁ (hposF_p' h h1 h2)
      hv1_h.1 hslopeL
    set p := T.leftVisCut e (Iprev.fnF.eval h) h
    have hp_seg := (T.leftVisCut_spec hh.le hfx_h).1
    have hp' := (T.mem_edgeSeg_iff e p).mp hp_seg
    have hp_gt_L : (T.leftVert e).1 < p.1 := by
      by_contra hle
      have heq : p.1 = (T.leftVert e).1 := le_antisymm (not_lt.mp hle) hp'.1
      exact hnf_h ((T.fullyVisible_iff _ _).mpr fun q hq =>
        (T.leftVisCut_spec hh.le hfx_h).2.2.1 hvisR_h q hq
          (heq ▸ ((T.mem_edgeSeg_iff e q).mp hq).1))
    have hp_lt_R : p.1 < (T.rightVert e).1 := hL_lt_R hh hgR_lt_h
    have hcol : (p.2 - h) * ((T.verts v₁).1 - Iprev.fnF.eval h) =
        ((T.verts v₁).2 - h) * (p.1 - Iprev.fnF.eval h) := by
      rw [hL_ray, segSlope_eq]
      have hdx : (T.verts v₁).1 - Iprev.fnF.eval h ≠ 0 := (sub_pos.mpr hv1_h.1).ne'
      field_simp [hdx]; ring
    have hαβ : (T.shadowHitAlpha e Iprev.fnF v₁).eval h * p.1 =
        (T.shadowHitBeta e Iprev.fnF v₁).eval h := by
      rw [T.shadowHitAlpha_eq, T.shadowHitBeta_eq]; dsimp only
      simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X]
      have hu : Iprev.fnF.num.eval h = Iprev.fnF.eval h * Iprev.fnF.den.eval h := by
        rw [RatFuncDeg.eval_eq]; field_simp [(hposF_p' h h1 h2).ne']
      rw [hu]
      have hp2 : p.2 =
        T.edgeSlope e * p.1 + ((T.leftVert e).2 - T.edgeSlope e * (T.leftVert e).1) := by
        rw [hp'.2.2, T.edgeLine_eq]; ring
      rw [hp2] at hcol
      linear_combination -Iprev.fnF.den.eval h * hcol
    have hαγ : (T.shadowHitAlpha e Iprev.fnF v₁).eval h * p.2 =
        (T.shadowHitGamma e Iprev.fnF v₁).eval h := by
      have hp2 : p.2 =
        T.edgeSlope e * p.1 + ((T.leftVert e).2 - T.edgeSlope e * (T.leftVert e).1) := by
        rw [hp'.2.2, T.edgeLine_eq]; ring
      calc (T.shadowHitAlpha e Iprev.fnF v₁).eval h * p.2
          = T.edgeSlope e * ((T.shadowHitAlpha e Iprev.fnF v₁).eval h * p.1) +
            ((T.leftVert e).2 - T.edgeSlope e * (T.leftVert e).1) *
            (T.shadowHitAlpha e Iprev.fnF v₁).eval h := by rw [hp2]; ring
        _ = T.edgeSlope e * (T.shadowHitBeta e Iprev.fnF v₁).eval h +
            ((T.leftVert e).2 - T.edgeSlope e * (T.leftVert e).1) *
            (T.shadowHitAlpha e Iprev.fnF v₁).eval h := by rw [hαβ]
        _ = (T.shadowHitGamma e Iprev.fnF v₁).eval h := by
            rw [T.shadowHitAlpha_eq, T.shadowHitBeta_eq, T.shadowHitGamma_eq]; dsimp only
            simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X]; ring
    have hp_eval : p = T.shadowHitPointEval e Iprev.fnF v₁ h := by
      rw [T.shadowHitPointEval_eq]
      ext
      · exact (eq_div_iff hα_neg.ne).mpr (by linarith)
      · exact (eq_div_iff hα_neg.ne).mpr (by linarith)
    exact ⟨hp_gt_L, hp_lt_R, hα_neg, hp_eval, hcol, hαβ⟩

/-- Symmetric right shadow-cutpoint bridge on `(loA, hiA)` for Phase 1. -/
lemma phase1_right_shadow {i : ℕ} (hi : 2 ≤ i)
    {Iprev : MultiInterval (i - 1)} (hmax_p : T.maxY ≤ Iprev.lo)
    (hposG_p : Iprev.fnG.PosOn Iprev.lo Iprev.hi)
    (hFG_p : ∀ h : ℝ, Iprev.lo < h → (h : WithTop ℝ) < Iprev.hi →
      T.fFuncI (i - 1) h = (Iprev.fnF.eval h : WithTop ℝ) ∧
      T.gFuncI (i - 1) h = (Iprev.fnG.eval h : WithBot ℝ) ∧
      Iprev.fnF.eval h < Iprev.fnG.eval h)
    (hno_cross_p : ∀ h : ℝ, Iprev.lo < h → (h : WithTop ℝ) < Iprev.hi → ∀ v : Fin T.n,
      T.gPoint (T.verts v) h ≠ (Iprev.fnF.eval h : WithBot ℝ) ∧
      T.fPoint (T.verts v) h ≠ (Iprev.fnG.eval h : WithTop ℝ))
    (hconst_p : ∀ h₁ h₂ : ℝ, Iprev.lo < h₁ → (h₁ : WithTop ℝ) < Iprev.hi →
      Iprev.lo < h₂ → (h₂ : WithTop ℝ) < Iprev.hi →
      (∀ v : Fin T.n,
        (Iprev.fnF.eval h₁ < (T.verts v).1 ↔ Iprev.fnF.eval h₂ < (T.verts v).1) ∧
        ((T.verts v).1 < Iprev.fnG.eval h₁ ↔ (T.verts v).1 < Iprev.fnG.eval h₂)) ∧
      (∀ v : Fin T.n,
        (T.gPoint (T.verts v) h₁ ≤ (Iprev.fnF.eval h₁ : WithBot ℝ) ↔
          T.gPoint (T.verts v) h₂ ≤ (Iprev.fnF.eval h₂ : WithBot ℝ)) ∧
        ((Iprev.fnG.eval h₁ : WithTop ℝ) ≤ T.fPoint (T.verts v) h₁ ↔
          (Iprev.fnG.eval h₂ : WithTop ℝ) ≤ T.fPoint (T.verts v) h₂)) ∧
      T.fullVisSet (i - 1) h₁ = T.fullVisSet (i - 1) h₂ ∧
      T.partialLeftSet (i - 1) h₁ = T.partialLeftSet (i - 1) h₂ ∧
      T.partialRightSet (i - 1) h₁ = T.partialRightSet (i - 1) h₂)
    {hs0 : ℝ} (hhs0_a : Iprev.lo < hs0) (hhs0_b : (hs0 : WithTop ℝ) < Iprev.hi)
    {peaksR : Array (Option (Fin T.n))}
    (hpkR : ∀ j < T.n, match peaksR.getD j none with
      | none => ∀ w : Fin T.n, T.n - 1 - j ≤ w.val → Iprev.fnG.eval hs0 ≤ (T.verts w).1
      | some mb => T.n - 1 - j ≤ mb.val ∧ (T.verts mb).1 < Iprev.fnG.eval hs0 ∧
          ∀ w : Fin T.n, T.n - 1 - j ≤ w.val → (T.verts w).1 < Iprev.fnG.eval hs0 →
            revSlope (Iprev.fnG.eval hs0, hs0) (T.verts w) ≤
              revSlope (Iprev.fnG.eval hs0, hs0) (T.verts mb))
    {loA loB : ℝ} {hiA hiB : WithTop ℝ}
    (hloA_ge : Iprev.lo ≤ loA) (hhiA_le : hiA ≤ Iprev.hi)
    (hlo_loB : Iprev.lo ≤ loB) (hhiB_hi : hiB ≤ Iprev.hi)
    {hsB : ℝ} (hhsB_a : loB < hsB) (hhsB_b : (hsB : WithTop ℝ) < hiB) :
    ∀ (e : Fin T.numEdges),
      e ∉ T.fullVisSet (i - 1) hsB →
      T.Visible (Iprev.fnG.eval hsB, hsB) (T.leftVert e) →
      ∃ v₁ : Fin T.n,
        peaksR.getD (T.n - 1 - (T.rightIdx e).val) none = some v₁ ∧
        (∀ h : ℝ, loA < h → (h : WithTop ℝ) < hiA →
          let p := T.rightVisCut e (Iprev.fnG.eval h) h
          (T.leftVert e).1 < p.1 ∧ p.1 < (T.rightVert e).1 ∧
          (T.shadowHitAlpha e Iprev.fnG v₁).eval h < 0 ∧
          p = T.shadowHitPointEval e Iprev.fnG v₁ h ∧
          (p.2 - h) * ((T.verts v₁).1 - Iprev.fnG.eval h) =
            ((T.verts v₁).2 - h) * (p.1 - Iprev.fnG.eval h) ∧
          (T.shadowHitAlpha e Iprev.fnG v₁).eval h * p.1 =
            (T.shadowHitBeta e Iprev.fnG v₁).eval h) := by
  have hi1 : 1 ≤ i - 1 := by omega
  have hposG_p' := (RatFuncDeg.posOn_iff Iprev.fnG Iprev.lo Iprev.hi).mp hposG_p
  intro e hnotU hvisL_B
  have hhsB_1 : Iprev.lo < hsB := hlo_loB.trans_lt hhsB_a
  have hhsB_2 : (hsB : WithTop ℝ) < Iprev.hi := hhsB_b.trans_le hhiB_hi
  have hhB : T.maxY < hsB := (hmax_p.trans hlo_loB).trans_lt hhsB_a
  have ⟨hfB, hgB, hltB⟩ := hFG_p hsB hhsB_1 hhsB_2
  have huncB : T.uncoveredSubSeg e (Iprev.fnF.eval hsB) (Iprev.fnG.eval hsB) hsB ≠ none :=
    mt (T.mem_fullVisSet_iff_uncoveredSubSeg_none hi1 hhB.le hfB hgB hltB e).mpr hnotU
  have hgxB : (T.rightVert e).1 < Iprev.fnG.eval hsB := by
    by_contra hle; apply huncB; rw [T.uncoveredSubSeg_eq]; simp [not_lt.mp hle]
  have hgx0 : (T.rightVert e).1 < Iprev.fnG.eval hs0 := by
    rw [T.rightVert_eq]
    exact (hconst_p hsB hs0 hhsB_1 hhsB_2 hhs0_a hhs0_b).1 (T.rightIdx e) |>.2.mp
      (by rw [← T.rightVert_eq]; exact hgxB)
  have hpkR_i := hpkR (T.n - 1 - (T.rightIdx e).val) (by have := (T.rightIdx e).isLt; omega)
  cases hgetR : peaksR.getD (T.n - 1 - (T.rightIdx e).val) none with
  | none =>
    rw [hgetR] at hpkR_i
    have := hpkR_i (T.rightIdx e) (by have := (T.rightIdx e).isLt; omega)
    rw [← T.rightVert_eq] at this; exact (this.not_gt hgx0).elim
  | some v₁ =>
    refine ⟨v₁, rfl, fun h ha hb => ?_⟩
    rw [hgetR] at hpkR_i
    have h1 : Iprev.lo < h := hloA_ge.trans_lt ha
    have h2 : (h : WithTop ℝ) < Iprev.hi := hb.trans_le hhiA_le
    have hh : T.maxY < h := (hmax_p.trans hloA_ge).trans_lt ha
    have ⟨hfh, hgh, hlth⟩ := hFG_p h h1 h2
    have hnotUh : e ∉ T.fullVisSet (i - 1) h := by
      rw [← (hconst_p hsB h hhsB_1 hhsB_2 h1 h2).2.2.1]; exact hnotU
    have hunc_h : T.uncoveredSubSeg e (Iprev.fnF.eval h) (Iprev.fnG.eval h) h ≠ none :=
      mt (T.mem_fullVisSet_iff_uncoveredSubSeg_none hi1 hh.le hfh hgh hlth e).mpr hnotUh
    have hfx_h : Iprev.fnF.eval h < (T.leftVert e).1 := by
      by_contra hle; apply hunc_h; rw [T.uncoveredSubSeg_eq]; simp [not_lt.mp hle]
    have hgx_h : (T.rightVert e).1 < Iprev.fnG.eval h := by
      by_contra hle; apply hunc_h; rw [T.uncoveredSubSeg_eq]; simp [not_lt.mp hle]
    have hnf_h : ¬ T.FullyVisible (T.edgeSeg e) (Iprev.fnG.eval h, h) := fun hv => by
      apply hunc_h; rw [T.uncoveredSubSeg_eq]
      have hR := T.rightVisCut_of_fullyVisible hv
      have hL := ((T.mem_edgeSeg_iff e _).mp (T.leftVisCut_spec hh.le hfx_h).1).2.1
      simp [hfx_h.not_ge, hgx_h.not_ge, hR, hL.not_gt]
    have hfL_ge_B : (Iprev.fnG.eval hsB : WithTop ℝ) ≤ T.fPoint (T.leftVert e) hsB :=
      (T.visible_right_iff_le_fPoint hhB.le (T.leftVert_mem_graph e)
        ((T.leftVert_x_lt_rightVert_x e).trans hgxB).le).mp hvisL_B
    have hfL_ge_h : (Iprev.fnG.eval h : WithTop ℝ) ≤ T.fPoint (T.leftVert e) h := by
      rw [T.leftVert_eq]
      exact ((hconst_p hsB h hhsB_1 hhsB_2 h1 h2).2.1 (T.leftIdx e)).2.mp
        (by rw [← T.leftVert_eq]; exact hfL_ge_B)
    have hfL_gt_h : (Iprev.fnG.eval h : WithTop ℝ) < T.fPoint (T.leftVert e) h :=
      lt_of_le_of_ne hfL_ge_h
        (by rw [T.leftVert_eq]; exact (hno_cross_p h h1 h2 (T.leftIdx e)).2.symm)
    have hvisL_h : T.Visible (Iprev.fnG.eval h, h) (T.leftVert e) :=
      (T.visible_right_iff_le_fPoint hh.le (T.leftVert_mem_graph e)
        ((T.leftVert_x_lt_rightVert_x e).trans hgx_h).le).mpr hfL_ge_h
    have hnf0 : ¬ T.FullyVisible (T.edgeSeg e) (Iprev.fnG.eval hs0, hs0) := by
      have hnotU0 : e ∉ T.fullVisSet (i - 1) hs0 := by
        rw [← (hconst_p hsB hs0 hhsB_1 hhsB_2 hhs0_a hhs0_b).2.2.1]; exact hnotU
      have ⟨hf0, hg0, hlt0⟩ := hFG_p hs0 hhs0_a hhs0_b
      have hh0 : T.maxY ≤ hs0 := hmax_p.trans hhs0_a.le
      have hunc0 : T.uncoveredSubSeg e (Iprev.fnF.eval hs0) (Iprev.fnG.eval hs0) hs0 ≠ none :=
        mt (T.mem_fullVisSet_iff_uncoveredSubSeg_none hi1 hh0 hf0 hg0 hlt0 e).mpr hnotU0
      intro hv; apply hunc0; rw [T.uncoveredSubSeg_eq]
      have hfx0 : Iprev.fnF.eval hs0 < (T.leftVert e).1 := by
        by_contra hle; apply hunc0; rw [T.uncoveredSubSeg_eq]; simp [not_lt.mp hle]
      have hR := T.rightVisCut_of_fullyVisible hv
      have hL := ((T.mem_edgeSeg_iff e _).mp (T.leftVisCut_spec hh0 hfx0).1).2.1
      simp [hfx0.not_ge, hgx0.not_ge, hR, hL.not_gt]
    have hfL_gt_0 : (Iprev.fnG.eval hs0 : WithTop ℝ) < T.fPoint (T.leftVert e) hs0 := by
      have hle0 : (Iprev.fnG.eval hs0 : WithTop ℝ) ≤ T.fPoint (T.leftVert e) hs0 := by
        rw [T.leftVert_eq]
        exact ((hconst_p hsB hs0 hhsB_1 hhsB_2 hhs0_a hhs0_b).2.1 (T.leftIdx e)).2.mp
          (by rw [← T.leftVert_eq]; exact hfL_ge_B)
      exact lt_of_le_of_ne hle0
        (by rw [T.leftVert_eq]; exact (hno_cross_p hs0 hhs0_a hhs0_b (T.leftIdx e)).2.symm)
    have hv1_pk0 : v₁ ∈ T.peak e (Iprev.fnG.eval hs0, hs0) :=
      ((T.peak_right_eq_argmax_of_gt (hmax_p.trans_lt hhs0_a) hgx0 hnf0).1 hfL_gt_0 v₁).mpr
        ⟨hpkR_i.2.1, by change (T.rightIdx e).val ≤ v₁.val; have := (T.rightIdx e).isLt; omega,
          fun w hw1 hw2 => hpkR_i.2.2 w
            (by have := (T.rightIdx e).isLt; change (T.rightIdx e).val ≤ w.val at hw2; omega) hw1⟩
    have hpk_eq : T.peak e (Iprev.fnG.eval hs0, hs0) = T.peak e (Iprev.fnG.eval h, h) := by
      have hV := (hconst_p hs0 h hhs0_a hhs0_b h1 h2).2.2.2.2
      have hmem0 : (e, T.peak e (Iprev.fnG.eval hs0, hs0)) ∈ T.partialRightSet (i - 1) hs0 :=
        (T.mem_partialRightSet_iff _ _ _).mpr
          ⟨by rw [(hconst_p hs0 hsB hhs0_a hhs0_b hhsB_1 hhsB_2).2.2.1]; exact hnotU,
            Iprev.fnG.eval hs0, (hFG_p hs0 hhs0_a hhs0_b).2.1, rfl⟩
      rw [hV, T.mem_partialRightSet_iff] at hmem0
      obtain ⟨_, gx', hgx', heq'⟩ := hmem0
      have : gx' = Iprev.fnG.eval h := WithBot.coe_injective (hgx'.symm.trans hgh)
      rwa [this] at heq'
    have hv1_h :=
      ((T.peak_right_eq_argmax_of_gt hh hgx_h hnf_h).1 hfL_gt_h v₁).mp (hpk_eq ▸ hv1_pk0)
    obtain ⟨hslopeR, hR_ray, hR_gt_L⟩ :=
      T.rightVisCut_shadow_ray hh.le hgx_h hnf_h hvisL_h hv1_h.1 hv1_h.2.1 hv1_h.2.2
    have hα_neg := T.shadowHitAlpha_neg_of_right_shadow e Iprev.fnG v₁ (hposG_p' h h1 h2)
      hv1_h.1 hslopeR
    set p := T.rightVisCut e (Iprev.fnG.eval h) h
    have hp_seg := (T.rightVisCut_spec hh.le hgx_h).1
    have hp' := (T.mem_edgeSeg_iff e p).mp hp_seg
    have hp_lt_R : p.1 < (T.rightVert e).1 := by
      by_contra hge
      have heq : p.1 = (T.rightVert e).1 := le_antisymm hp'.2.1 (not_lt.mp hge)
      exact hnf_h ((T.fullyVisible_iff _ _).mpr fun q hq =>
        (T.rightVisCut_spec hh.le hgx_h).2.2.1 hvisL_h q hq
          (heq ▸ ((T.mem_edgeSeg_iff e q).mp hq).2.1))
    have hp_gt_L : (T.leftVert e).1 < p.1 := hR_gt_L hh hfL_gt_h
    have hcol : (p.2 - h) * ((T.verts v₁).1 - Iprev.fnG.eval h) =
        ((T.verts v₁).2 - h) * (p.1 - Iprev.fnG.eval h) := by
      rw [hR_ray, revSlope_eq]
      have hdx : Iprev.fnG.eval h - (T.verts v₁).1 ≠ 0 := (sub_pos.mpr hv1_h.1).ne'
      field_simp [hdx]; ring
    have hαβ : (T.shadowHitAlpha e Iprev.fnG v₁).eval h * p.1 =
        (T.shadowHitBeta e Iprev.fnG v₁).eval h := by
      rw [T.shadowHitAlpha_eq, T.shadowHitBeta_eq]; dsimp only
      simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X]
      have hu : Iprev.fnG.num.eval h = Iprev.fnG.eval h * Iprev.fnG.den.eval h := by
        rw [RatFuncDeg.eval_eq]; field_simp [(hposG_p' h h1 h2).ne']
      rw [hu]
      have hp2 : p.2 =
        T.edgeSlope e * p.1 + ((T.leftVert e).2 - T.edgeSlope e * (T.leftVert e).1) := by
        rw [hp'.2.2, T.edgeLine_eq]; ring
      rw [hp2] at hcol
      linear_combination -Iprev.fnG.den.eval h * hcol
    have hαγ : (T.shadowHitAlpha e Iprev.fnG v₁).eval h * p.2 =
        (T.shadowHitGamma e Iprev.fnG v₁).eval h := by
      have hp2 : p.2 =
        T.edgeSlope e * p.1 + ((T.leftVert e).2 - T.edgeSlope e * (T.leftVert e).1) := by
        rw [hp'.2.2, T.edgeLine_eq]; ring
      calc (T.shadowHitAlpha e Iprev.fnG v₁).eval h * p.2
          = T.edgeSlope e * ((T.shadowHitAlpha e Iprev.fnG v₁).eval h * p.1) +
            ((T.leftVert e).2 - T.edgeSlope e * (T.leftVert e).1) *
            (T.shadowHitAlpha e Iprev.fnG v₁).eval h := by rw [hp2]; ring
        _ = T.edgeSlope e * (T.shadowHitBeta e Iprev.fnG v₁).eval h +
            ((T.leftVert e).2 - T.edgeSlope e * (T.leftVert e).1) *
            (T.shadowHitAlpha e Iprev.fnG v₁).eval h := by rw [hαβ]
        _ = (T.shadowHitGamma e Iprev.fnG v₁).eval h := by
            rw [T.shadowHitAlpha_eq, T.shadowHitBeta_eq, T.shadowHitGamma_eq]; dsimp only
            simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X]; ring
    have hp_eval : p = T.shadowHitPointEval e Iprev.fnG v₁ h := by
      rw [T.shadowHitPointEval_eq]
      ext
      · exact (eq_div_iff hα_neg.ne).mpr (by linarith)
      · exact (eq_div_iff hα_neg.ne).mpr (by linarith)
    exact ⟨hp_gt_L, hp_lt_R, hα_neg, hp_eval, hcol, hαβ⟩

/-- Constancy of the right blocker vertex `v2L` across `(loA, hiA)` for left shadow-cast edges. -/
lemma phase1_blocker_left {i : ℕ} (hi1 : 1 ≤ i - 1)
    {Iprev : MultiInterval (i - 1)} (hmax_p : T.maxY ≤ Iprev.lo)
    (hFG_p : ∀ h : ℝ, Iprev.lo < h → (h : WithTop ℝ) < Iprev.hi →
      T.fFuncI (i - 1) h = (Iprev.fnF.eval h : WithTop ℝ) ∧
      T.gFuncI (i - 1) h = (Iprev.fnG.eval h : WithBot ℝ) ∧
      Iprev.fnF.eval h < Iprev.fnG.eval h)
    (hconst_p : ∀ h₁ h₂ : ℝ, Iprev.lo < h₁ → (h₁ : WithTop ℝ) < Iprev.hi →
      Iprev.lo < h₂ → (h₂ : WithTop ℝ) < Iprev.hi →
      (∀ v : Fin T.n,
        (Iprev.fnF.eval h₁ < (T.verts v).1 ↔ Iprev.fnF.eval h₂ < (T.verts v).1) ∧
        ((T.verts v).1 < Iprev.fnG.eval h₁ ↔ (T.verts v).1 < Iprev.fnG.eval h₂)) ∧
      (∀ v : Fin T.n,
        (T.gPoint (T.verts v) h₁ ≤ (Iprev.fnF.eval h₁ : WithBot ℝ) ↔
          T.gPoint (T.verts v) h₂ ≤ (Iprev.fnF.eval h₂ : WithBot ℝ)) ∧
        ((Iprev.fnG.eval h₁ : WithTop ℝ) ≤ T.fPoint (T.verts v) h₁ ↔
          (Iprev.fnG.eval h₂ : WithTop ℝ) ≤ T.fPoint (T.verts v) h₂)) ∧
      T.fullVisSet (i - 1) h₁ = T.fullVisSet (i - 1) h₂ ∧
      T.partialLeftSet (i - 1) h₁ = T.partialLeftSet (i - 1) h₂ ∧
      T.partialRightSet (i - 1) h₁ = T.partialRightSet (i - 1) h₂)
    {peaksL : Array (Option (Fin T.n))}
    {polysRayR polysRay : List ℝ[X]} {evA : List ℝ}
    {loA loB : ℝ} {hiA hiB : WithTop ℝ}
    (hloA_ge : Iprev.lo ≤ loA) (hhiA_le : hiA ≤ Iprev.hi)
    (hlo_loB : Iprev.lo ≤ loB) (hhiB_hi : hiB ≤ Iprev.hi)
    {hsA hsB : ℝ} (hhsA_a : loA < hsA) (hhsA_b : (hsA : WithTop ℝ) < hiA)
    (hhsB_a : loB < hsB) (hhsB_b : (hsB : WithTop ℝ) < hiB)
    (hrayR_m : ∀ e qx v₁, (e, qx) ∈ ⟪T.computeRightRayHitsM⟫ →
      peaksL.getD (T.leftIdx e).val none = some v₁ →
      T.rayCrossPoly e Iprev.fnF v₁ qx ∈ polysRayR)
    (hray_sub : ∀ P ∈ polysRayR, P ∈ polysRay)
    (hEvA_mem : ∀ P ∈ polysRay, P ≠ 0 → ∀ r : ℝ, P.eval r = 0 →
      Iprev.lo < r → (r : WithTop ℝ) < Iprev.hi → r ∈ evA)
    (hno_evA : ∀ e ∈ evA, e ≤ loA ∨ hiA ≤ (e : WithTop ℝ))
    (qL : Fin T.numEdges → ℝ × ℝ)
    (hqL_def : ∀ e, qL e =
      let xm := ((T.leftVert e).1 + (T.rightVert e).1) / 2
      match peaksL.getD (T.leftIdx e).val none with
      | some v₁ =>
          let p := T.shadowHitPointEval e Iprev.fnF v₁ hsA
          if (T.leftVert e).1 < p.1 ∧ p.1 < (T.rightVert e).1 then p else (xm, T.edgeLine e xm)
      | none => (xm, T.edgeLine e xm))
    {v2L : Array (Fin T.n)}
    (hv2L_spec : ∀ e : Fin T.numEdges,
      T.rightIdx e ≤ v2L.getD e.val T.lastIdx ∧
      ∀ w : Fin T.n, T.rightIdx e ≤ w →
        segSlope (qL e) (T.verts w) ≤ segSlope (qL e) (T.verts (v2L.getD e.val T.lastIdx)))
    (hleft_shadow : ∀ (e : Fin T.numEdges),
      e ∉ T.fullVisSet (i - 1) hsB →
      T.Visible (Iprev.fnF.eval hsB, hsB) (T.rightVert e) →
      ∃ v₁ : Fin T.n,
        peaksL.getD (T.leftIdx e).val none = some v₁ ∧
        (∀ h : ℝ, loA < h → (h : WithTop ℝ) < hiA →
          let p := T.leftVisCut e (Iprev.fnF.eval h) h
          (T.leftVert e).1 < p.1 ∧ p.1 < (T.rightVert e).1 ∧
          (T.shadowHitAlpha e Iprev.fnF v₁).eval h < 0 ∧
          p = T.shadowHitPointEval e Iprev.fnF v₁ h ∧
          (p.2 - h) * ((T.verts v₁).1 - Iprev.fnF.eval h) =
            ((T.verts v₁).2 - h) * (p.1 - Iprev.fnF.eval h) ∧
          (T.shadowHitAlpha e Iprev.fnF v₁).eval h * p.1 =
            (T.shadowHitBeta e Iprev.fnF v₁).eval h)) :
    ∀ (e : Fin T.numEdges),
      e ∉ T.fullVisSet (i - 1) hsB →
      T.Visible (Iprev.fnF.eval hsB, hsB) (T.rightVert e) →
      ∀ h : ℝ, loA < h → (h : WithTop ℝ) < hiA →
        let v₂ := v2L.getD e.val T.lastIdx
        T.rightIdx e ≤ v₂ ∧
        ∀ w : Fin T.n, T.rightIdx e ≤ w →
          segSlope (T.leftVisCut e (Iprev.fnF.eval h) h) (T.verts w) ≤
            segSlope (T.leftVisCut e (Iprev.fnF.eval h) h) (T.verts v₂) := by
  set hitsR := ⟪T.computeRightRayHitsM⟫
  intro e hnotU hvisR_B
  obtain ⟨v₁, hgetL, hsh⟩ := hleft_shadow e hnotU hvisR_B
  set v₂ := v2L.getD e.val T.lastIdx
  have ⟨hv2_ge, hv2_max_q⟩ := hv2L_spec e
  have hqL_eq : qL e = T.leftVisCut e (Iprev.fnF.eval hsA) hsA := by
    have ⟨hL1, hL2, _, hev, _, _⟩ := hsh hsA hhsA_a hhsA_b
    rw [hqL_def e, hgetL]; dsimp only; rw [← hev]; simp only [hL1, hL2, and_self, ↓reduceIte]
  rw [hqL_eq] at hv2_max_q
  by_cases habove : ∃ w₀ : Fin T.n, T.rightIdx e < w₀ ∧
      T.edgeSlope e < segSlope (T.rightVert e) (T.verts w₀)
  · by_cases hconst_cut : ∀ h : ℝ, loA < h → (h : WithTop ℝ) < hiA →
        (T.leftVisCut e (Iprev.fnF.eval h) h).1 = (T.leftVisCut e (Iprev.fnF.eval hsA) hsA).1
    · intro h ha hb
      have hseg_h : T.leftVisCut e (Iprev.fnF.eval h) h ∈ T.edgeSeg e := by
        have hfx : Iprev.fnF.eval h < (T.leftVert e).1 := by
          have ⟨hfh, hgh, hlth⟩ := hFG_p h (hloA_ge.trans_lt ha) (hb.trans_le hhiA_le)
          have hnotUh : e ∉ T.fullVisSet (i - 1) h := by
            rw [← (hconst_p hsB h (hlo_loB.trans_lt hhsB_a) (hhsB_b.trans_le hhiB_hi)
              (hloA_ge.trans_lt ha) (hb.trans_le hhiA_le)).2.2.1]; exact hnotU
          have hunc := mt (T.mem_fullVisSet_iff_uncoveredSubSeg_none hi1
            ((hmax_p.trans hloA_ge).trans ha.le) hfh hgh hlth e).mpr hnotUh
          by_contra hle; apply hunc; rw [T.uncoveredSubSeg_eq]; simp [not_lt.mp hle]
        exact (T.leftVisCut_spec ((hmax_p.trans hloA_ge).trans ha.le) hfx).1
      have hseg_A : T.leftVisCut e (Iprev.fnF.eval hsA) hsA ∈ T.edgeSeg e := by
        have hfx : Iprev.fnF.eval hsA < (T.leftVert e).1 := by
          have ⟨hfA, hgA, hltA⟩ := hFG_p hsA (hloA_ge.trans_lt hhsA_a) (hhsA_b.trans_le hhiA_le)
          have hnotUA : e ∉ T.fullVisSet (i - 1) hsA := by
            rw [← (hconst_p hsB hsA (hlo_loB.trans_lt hhsB_a) (hhsB_b.trans_le hhiB_hi)
              (hloA_ge.trans_lt hhsA_a) (hhsA_b.trans_le hhiA_le)).2.2.1]; exact hnotU
          have hunc := mt (T.mem_fullVisSet_iff_uncoveredSubSeg_none hi1
            ((hmax_p.trans hloA_ge).trans hhsA_a.le) hfA hgA hltA e).mpr hnotUA
          by_contra hle; apply hunc; rw [T.uncoveredSubSeg_eq]; simp [not_lt.mp hle]
        exact (T.leftVisCut_spec ((hmax_p.trans hloA_ge).trans hhsA_a.le) hfx).1
      have hpeq : T.leftVisCut e (Iprev.fnF.eval h) h =
          T.leftVisCut e (Iprev.fnF.eval hsA) hsA := by
        ext
        · exact hconst_cut h ha hb
        · rw [((T.mem_edgeSeg_iff e _).mp hseg_h).2.2, ((T.mem_edgeSeg_iff e _).mp hseg_A).2.2,
            hconst_cut h ha hb]
      rw [hpeq]; exact ⟨hv2_ge, hv2_max_q⟩
    · -- `pL(h).1` is non-constant and some `w₀ > rightIdx e` lies strictly above line `e`!
      have hpoly_ne : ∀ qx : ℝ, T.rayCrossPoly e Iprev.fnF v₁ qx ≠ 0 := by
        intro qx h0
        apply hconst_cut; intro h ha hb
        have ⟨_, _, hα1, _, _, hαβ1⟩ := hsh h ha hb
        have ⟨_, _, hα2, _, _, hαβ2⟩ := hsh hsA hhsA_a hhsA_b
        have hz1 : (T.rayCrossPoly e Iprev.fnF v₁ qx).eval h = 0 := by rw [h0]; simp
        have hz2 : (T.rayCrossPoly e Iprev.fnF v₁ qx).eval hsA = 0 := by rw [h0]; simp
        rw [T.rayCrossPoly_eq] at hz1 hz2
        simp only [eval_sub, eval_mul, eval_C] at hz1 hz2
        have hx1 : (T.leftVisCut e (Iprev.fnF.eval h) h).1 = qx := by
          have : (T.shadowHitAlpha e Iprev.fnF v₁).eval h *
              ((T.leftVisCut e (Iprev.fnF.eval h) h).1 - qx) = 0 := by linarith
          linarith [(mul_eq_zero.mp this).resolve_left hα1.ne]
        have hx2 : (T.leftVisCut e (Iprev.fnF.eval hsA) hsA).1 = qx := by
          have : (T.shadowHitAlpha e Iprev.fnF v₁).eval hsA *
              ((T.leftVisCut e (Iprev.fnF.eval hsA) hsA).1 - qx) = 0 := by linarith
          linarith [(mul_eq_zero.mp this).resolve_left hα2.ne]
        rw [hx1, hx2]
      have hp_cont : ∀ h0, loA < h0 → (h0 : WithTop ℝ) < hiA →
          ContinuousAt (fun h => (T.shadowHitPointEval e Iprev.fnF v₁ h).1) h0 ∧
          ContinuousAt (fun h => (T.shadowHitPointEval e Iprev.fnF v₁ h).2) h0 := by
        intro h0 a b
        have hα0 := (hsh h0 a b).2.2.1
        have h1eq : (fun h => (T.shadowHitPointEval e Iprev.fnF v₁ h).1) =
            fun h => (T.shadowHitBeta e Iprev.fnF v₁).eval h /
              (T.shadowHitAlpha e Iprev.fnF v₁).eval h := by
          ext h; rw [T.shadowHitPointEval_eq]
        have h2eq : (fun h => (T.shadowHitPointEval e Iprev.fnF v₁ h).2) =
            fun h => (T.shadowHitGamma e Iprev.fnF v₁).eval h /
              (T.shadowHitAlpha e Iprev.fnF v₁).eval h := by
          ext h; rw [T.shadowHitPointEval_eq]
        rw [h1eq, h2eq]
        exact ⟨(T.shadowHitBeta e Iprev.fnF v₁).continuous.continuousAt.div
            (T.shadowHitAlpha e Iprev.fnF v₁).continuous.continuousAt hα0.ne,
          (T.shadowHitGamma e Iprev.fnF v₁).continuous.continuousAt.div
            (T.shadowHitAlpha e Iprev.fnF v₁).continuous.continuousAt hα0.ne⟩
      set S : Set (Fin T.n) := {w | T.rightIdx e ≤ w}
      set val : Fin T.n → ℝ → ℝ := fun w h =>
        segSlope (T.shadowHitPointEval e Iprev.fnF v₁ h) (T.verts w)
      have huniq := T.unique_max_const_on_Ioo (y1 := loA) (y1' := hiA) (S := S)
        (dom := fun _ _ => True) (val := val)
        (fun _ _ _ _ _ _ => Filter.Eventually.of_forall fun _ => trivial)
        (fun m hm h0 a b _ => by
          have ⟨hc1, hc2⟩ := hp_cont h0 a b
          have ⟨_, hpR, _, hev, _, _⟩ := hsh h0 a b
          have hlt : (T.shadowHitPointEval e Iprev.fnF v₁ h0).1 < (T.verts m).1 :=
            (hev ▸ hpR).trans_le (by rw [T.rightVert_eq]; exact T.strictMono_x.monotone hm)
          have : val m = fun h => ((T.verts m).2 - (T.shadowHitPointEval e Iprev.fnF v₁ h).2) /
              ((T.verts m).1 - (T.shadowHitPointEval e Iprev.fnF v₁ h).1) := by
            ext h; simp [val, segSlope_eq]
          rw [this]
          exact (continuousAt_const.sub hc2).div (continuousAt_const.sub hc1) (sub_pos.mpr hlt).ne')
        (fun _ _ _ _ _ _ => trivial)
        (fun h _ _ => by
          set F : Finset (Fin T.n) := Finset.univ.filter (fun w => T.rightIdx e ≤ w)
          have hFne : F.Nonempty := ⟨T.rightIdx e, by simp [F]⟩
          obtain ⟨m, hmF, hm_max⟩ := Finset.exists_max_image F (fun w => val w h) hFne
          exact ⟨m, (Finset.mem_filter.mp hmF).2, trivial, fun w hw _ =>
            hm_max w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)⟩)
        (fun h a b m₁ hm₁ m₂ hm₂ _ _ hmax1 hmax2 => by
          by_contra hne
          have ⟨hpL, hpR, hα, hev, _, hαβ⟩ := hsh h a b
          set p := T.leftVisCut e (Iprev.fnF.eval h) h
          have hp_seg : p ∈ T.edgeSeg e := by
            have hfx : Iprev.fnF.eval h < (T.leftVert e).1 := by
              have hh := (hmax_p.trans hloA_ge).trans a.le
              have ⟨hfh, hgh, hlth⟩ := hFG_p h (hloA_ge.trans_lt a) (b.trans_le hhiA_le)
              have hnotUh : e ∉ T.fullVisSet (i - 1) h := by
                rw [← (hconst_p hsB h (hlo_loB.trans_lt hhsB_a) (hhsB_b.trans_le hhiB_hi)
                  (hloA_ge.trans_lt a) (b.trans_le hhiA_le)).2.2.1]; exact hnotU
              have hunc :=
                mt (T.mem_fullVisSet_iff_uncoveredSubSeg_none hi1 hh hfh hgh hlth e).mpr hnotUh
              by_contra hle; apply hunc; rw [T.uncoveredSubSeg_eq]; simp [not_lt.mp hle]
            exact (T.leftVisCut_spec ((hmax_p.trans hloA_ge).trans a.le) hfx).1
          obtain ⟨w₀, hw₀_gt, hw₀_sl⟩ := habove
          have hw₀_p : T.edgeSlope e < segSlope p (T.verts w₀) := by
            have hp' := (T.mem_edgeSeg_iff e p).mp hp_seg
            have d1 : 0 < (T.rightVert e).1 - p.1 := sub_pos.mpr hpR
            have d2 : 0 < (T.verts w₀).1 - (T.rightVert e).1 := by
              rw [T.rightVert_eq]; exact sub_pos.mpr (T.strictMono_x hw₀_gt)
            have d3 : 0 < (T.verts w₀).1 - p.1 := by linarith
            have he_p : (T.rightVert e).2 - p.2 = T.edgeSlope e * ((T.rightVert e).1 - p.1) := by
              rw [hp'.2.2, ← T.edgeLine_right e, T.edgeLine_eq, T.edgeLine_eq]; ring
            rw [segSlope_eq, lt_div_iff₀ d2] at hw₀_sl
            rw [segSlope_eq, lt_div_iff₀ d3]; nlinarith
          have hM_gt : T.edgeSlope e < segSlope p (T.verts m₁) :=
            hw₀_p.trans_le (by simpa only [val, ← hev] using hmax1 w₀ hw₀_gt.le trivial)
          have heq_m : segSlope p (T.verts m₁) = segSlope p (T.verts m₂) := by
            have h1 := le_antisymm (hmax2 m₁ hm₁ trivial) (hmax1 m₂ hm₂ trivial)
            simpa only [val, ← hev] using h1
          have hhit : (e, p.1) ∈ hitsR := by
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact T.computeRightRayHitsM_complete hp_seg hpL hpR hm₁ hlt heq_m
                (fun w hw => by simpa only [val, ← hev] using hmax1 w hw trivial) hM_gt
            · exact T.computeRightRayHitsM_complete hp_seg hpL hpR hm₂ hgt heq_m.symm
                (fun w hw => by simpa only [val, ← hev] using hmax2 w hw trivial)
                (heq_m ▸ hM_gt)
          have hP_in : T.rayCrossPoly e Iprev.fnF v₁ p.1 ∈ polysRay :=
            hray_sub _ (hrayR_m e p.1 v₁ hhit hgetL)
          have hP_zero : (T.rayCrossPoly e Iprev.fnF v₁ p.1).eval h = 0 := by
            rw [T.rayCrossPoly_eq]; simp only [eval_sub, eval_mul, eval_C]; linarith
          have hev_m := hEvA_mem _ hP_in (hpoly_ne p.1) h hP_zero (hloA_ge.trans_lt a)
            (b.trans_le hhiA_le)
          rcases hno_evA h hev_m with hle | hge
          · exact a.not_ge hle
          · exact b.not_ge hge)
      intro h ha hb
      have hev_A := (hsh hsA hhsA_a hhsA_b).2.2.2.1
      have hev_h := (hsh h ha hb).2.2.2.1
      have h_at_A : True ∧ ∀ w ∈ S, True → val w hsA ≤ val v₂ hsA :=
        ⟨trivial, fun w hw _ => by simpa only [val, ← hev_A] using hv2_max_q w hw⟩
      have h_at_h := (huniq hsA h hhsA_a hhsA_b ha hb v₂ hv2_ge).mp h_at_A
      exact ⟨hv2_ge, fun w hw => by simpa only [val, ← hev_h] using h_at_h.2 w hw trivial⟩
  · -- No vertex right of `e` lies strictly above line `e`: max slope is `T.edgeSlope e`!
    push Not at habove
    have hall_le : ∀ (q : ℝ × ℝ), q ∈ T.edgeSeg e → q.1 < (T.rightVert e).1 →
        ∀ w : Fin T.n, T.rightIdx e ≤ w → segSlope q (T.verts w) ≤ T.edgeSlope e := by
      intro q hq hqR w hw
      have hq' := (T.mem_edgeSeg_iff e q).mp hq
      have he_q : (T.rightVert e).2 - q.2 = T.edgeSlope e * ((T.rightVert e).1 - q.1) := by
        rw [hq'.2.2, ← T.edgeLine_right e, T.edgeLine_eq, T.edgeLine_eq]; ring
      rcases hw.eq_or_lt with rfl | hgt
      · rw [← T.rightVert_eq, segSlope_eq, he_q, mul_div_cancel_right₀ _ (sub_pos.mpr hqR).ne']
      · have hsl := habove w hgt
        have d1 : 0 < (T.rightVert e).1 - q.1 := sub_pos.mpr hqR
        have d2 : 0 < (T.verts w).1 - (T.rightVert e).1 := by
          rw [T.rightVert_eq]; exact sub_pos.mpr (T.strictMono_x hgt)
        have d3 : 0 < (T.verts w).1 - q.1 := by linarith
        rw [segSlope_eq, div_le_iff₀ d2] at hsl
        rw [segSlope_eq, div_le_iff₀ d3]; nlinarith
    have hseg_A : T.leftVisCut e (Iprev.fnF.eval hsA) hsA ∈ T.edgeSeg e := by
      have hfx : Iprev.fnF.eval hsA < (T.leftVert e).1 := by
        have ⟨hfA, hgA, hltA⟩ := hFG_p hsA (hloA_ge.trans_lt hhsA_a) (hhsA_b.trans_le hhiA_le)
        have hnotUA : e ∉ T.fullVisSet (i - 1) hsA := by
          rw [← (hconst_p hsB hsA (hlo_loB.trans_lt hhsB_a) (hhsB_b.trans_le hhiB_hi)
            (hloA_ge.trans_lt hhsA_a) (hhsA_b.trans_le hhiA_le)).2.2.1]; exact hnotU
        have hunc := mt (T.mem_fullVisSet_iff_uncoveredSubSeg_none hi1
          ((hmax_p.trans hloA_ge).trans hhsA_a.le) hfA hgA hltA e).mpr hnotUA
        by_contra hle; apply hunc; rw [T.uncoveredSubSeg_eq]; simp [not_lt.mp hle]
      exact (T.leftVisCut_spec ((hmax_p.trans hloA_ge).trans hhsA_a.le) hfx).1
    have hv2_on_line : (T.verts v₂).2 - (T.rightVert e).2 =
        T.edgeSlope e * ((T.verts v₂).1 - (T.rightVert e).1) := by
      have hR_le := hv2_max_q (T.rightIdx e) le_rfl
      have hpR_A := (hsh hsA hhsA_a hhsA_b).2.1
      have hR_eq : segSlope (T.leftVisCut e (Iprev.fnF.eval hsA) hsA) (T.rightVert e) =
          T.edgeSlope e := by
        have hp' := (T.mem_edgeSeg_iff e _).mp hseg_A
        rw [segSlope_eq, hp'.2.2, ← T.edgeLine_right e, T.edgeLine_eq, T.edgeLine_eq]
        have hdx : (T.rightVert e).1 - (T.leftVisCut e (Iprev.fnF.eval hsA) hsA).1 ≠ 0 :=
          (sub_pos.mpr hpR_A).ne'
        field_simp [hdx]; ring
      rw [← T.rightVert_eq, hR_eq] at hR_le
      have hv2_eq : segSlope (T.leftVisCut e (Iprev.fnF.eval hsA) hsA) (T.verts v₂) =
          T.edgeSlope e := le_antisymm (hall_le _ hseg_A hpR_A v₂ hv2_ge) hR_le
      have hp' := (T.mem_edgeSeg_iff e _).mp hseg_A
      have he_A : (T.rightVert e).2 - (T.leftVisCut e (Iprev.fnF.eval hsA) hsA).2 =
          T.edgeSlope e * ((T.rightVert e).1 - (T.leftVisCut e (Iprev.fnF.eval hsA) hsA).1) := by
        rw [hp'.2.2, ← T.edgeLine_right e, T.edgeLine_eq, T.edgeLine_eq]; ring
      have hdx : 0 < (T.verts v₂).1 - (T.leftVisCut e (Iprev.fnF.eval hsA) hsA).1 :=
        sub_pos.mpr (hpR_A.trans_le (by rw [T.rightVert_eq]; exact T.strictMono_x.monotone hv2_ge))
      rw [segSlope_eq, div_eq_iff hdx.ne'] at hv2_eq; linarith
    intro h ha hb
    have hseg_h : T.leftVisCut e (Iprev.fnF.eval h) h ∈ T.edgeSeg e := by
      have hfx : Iprev.fnF.eval h < (T.leftVert e).1 := by
        have ⟨hfh, hgh, hlth⟩ := hFG_p h (hloA_ge.trans_lt ha) (hb.trans_le hhiA_le)
        have hnotUh : e ∉ T.fullVisSet (i - 1) h := by
          rw [← (hconst_p hsB h (hlo_loB.trans_lt hhsB_a) (hhsB_b.trans_le hhiB_hi)
            (hloA_ge.trans_lt ha) (hb.trans_le hhiA_le)).2.2.1]; exact hnotU
        have hunc := mt (T.mem_fullVisSet_iff_uncoveredSubSeg_none hi1
          ((hmax_p.trans hloA_ge).trans ha.le) hfh hgh hlth e).mpr hnotUh
        by_contra hle; apply hunc; rw [T.uncoveredSubSeg_eq]; simp [not_lt.mp hle]
      exact (T.leftVisCut_spec ((hmax_p.trans hloA_ge).trans ha.le) hfx).1
    have hpR_h := (hsh h ha hb).2.1
    have hv2_sl_h : segSlope (T.leftVisCut e (Iprev.fnF.eval h) h) (T.verts v₂) =
        T.edgeSlope e := by
      have hp' := (T.mem_edgeSeg_iff e _).mp hseg_h
      have he_h : (T.rightVert e).2 - (T.leftVisCut e (Iprev.fnF.eval h) h).2 =
          T.edgeSlope e * ((T.rightVert e).1 - (T.leftVisCut e (Iprev.fnF.eval h) h).1) := by
        rw [hp'.2.2, ← T.edgeLine_right e, T.edgeLine_eq, T.edgeLine_eq]; ring
      have hdx : 0 < (T.verts v₂).1 - (T.leftVisCut e (Iprev.fnF.eval h) h).1 :=
        sub_pos.mpr (hpR_h.trans_le (by rw [T.rightVert_eq]; exact T.strictMono_x.monotone hv2_ge))
      rw [segSlope_eq, div_eq_iff hdx.ne']; linarith
    exact ⟨hv2_ge, fun w hw => hv2_sl_h.symm ▸ hall_le _ hseg_h hpR_h w hw⟩

/-- Constancy of the left blocker vertex `v2R` across `(loA, hiA)` for right shadow-cast edges. -/
lemma phase1_blocker_right {i : ℕ} (hi1 : 1 ≤ i - 1)
    {Iprev : MultiInterval (i - 1)} (hmax_p : T.maxY ≤ Iprev.lo)
    (hFG_p : ∀ h : ℝ, Iprev.lo < h → (h : WithTop ℝ) < Iprev.hi →
      T.fFuncI (i - 1) h = (Iprev.fnF.eval h : WithTop ℝ) ∧
      T.gFuncI (i - 1) h = (Iprev.fnG.eval h : WithBot ℝ) ∧
      Iprev.fnF.eval h < Iprev.fnG.eval h)
    (hconst_p : ∀ h₁ h₂ : ℝ, Iprev.lo < h₁ → (h₁ : WithTop ℝ) < Iprev.hi →
      Iprev.lo < h₂ → (h₂ : WithTop ℝ) < Iprev.hi →
      (∀ v : Fin T.n,
        (Iprev.fnF.eval h₁ < (T.verts v).1 ↔ Iprev.fnF.eval h₂ < (T.verts v).1) ∧
        ((T.verts v).1 < Iprev.fnG.eval h₁ ↔ (T.verts v).1 < Iprev.fnG.eval h₂)) ∧
      (∀ v : Fin T.n,
        (T.gPoint (T.verts v) h₁ ≤ (Iprev.fnF.eval h₁ : WithBot ℝ) ↔
          T.gPoint (T.verts v) h₂ ≤ (Iprev.fnF.eval h₂ : WithBot ℝ)) ∧
        ((Iprev.fnG.eval h₁ : WithTop ℝ) ≤ T.fPoint (T.verts v) h₁ ↔
          (Iprev.fnG.eval h₂ : WithTop ℝ) ≤ T.fPoint (T.verts v) h₂)) ∧
      T.fullVisSet (i - 1) h₁ = T.fullVisSet (i - 1) h₂ ∧
      T.partialLeftSet (i - 1) h₁ = T.partialLeftSet (i - 1) h₂ ∧
      T.partialRightSet (i - 1) h₁ = T.partialRightSet (i - 1) h₂)
    {peaksR : Array (Option (Fin T.n))}
    {polysRay : List ℝ[X]} {evA : List ℝ}
    {loA loB : ℝ} {hiA hiB : WithTop ℝ}
    (hloA_ge : Iprev.lo ≤ loA) (hhiA_le : hiA ≤ Iprev.hi)
    (hlo_loB : Iprev.lo ≤ loB) (hhiB_hi : hiB ≤ Iprev.hi)
    {hsA hsB : ℝ} (hhsA_a : loA < hsA) (hhsA_b : (hsA : WithTop ℝ) < hiA)
    (hhsB_a : loB < hsB) (hhsB_b : (hsB : WithTop ℝ) < hiB)
    (hray_m : ∀ e qx v₁, (e, qx) ∈ ⟪T.computeLeftRayHitsM⟫ →
      peaksR.getD (T.n - 1 - (T.rightIdx e).val) none = some v₁ →
      T.rayCrossPoly e Iprev.fnG v₁ qx ∈ polysRay)
    (hEvA_mem : ∀ P ∈ polysRay, P ≠ 0 → ∀ r : ℝ, P.eval r = 0 →
      Iprev.lo < r → (r : WithTop ℝ) < Iprev.hi → r ∈ evA)
    (hno_evA : ∀ e ∈ evA, e ≤ loA ∨ hiA ≤ (e : WithTop ℝ))
    (qR : Fin T.numEdges → ℝ × ℝ)
    (hqR_def : ∀ e, qR e =
      let xm := ((T.leftVert e).1 + (T.rightVert e).1) / 2
      match peaksR.getD (T.n - 1 - (T.rightIdx e).val) none with
      | some v₁ =>
          let p := T.shadowHitPointEval e Iprev.fnG v₁ hsA
          if (T.leftVert e).1 < p.1 ∧ p.1 < (T.rightVert e).1 then p else (xm, T.edgeLine e xm)
      | none => (xm, T.edgeLine e xm))
    {v2R : Array (Fin T.n)}
    (hv2R_spec : ∀ e : Fin T.numEdges,
      v2R.getD e.val ⟨0, by have := T.hn; omega⟩ ≤ T.leftIdx e ∧
      ∀ w : Fin T.n, w ≤ T.leftIdx e →
        revSlope (qR e) (T.verts w) ≤
          revSlope (qR e) (T.verts (v2R.getD e.val ⟨0, by have := T.hn; omega⟩)))
    (hright_shadow : ∀ (e : Fin T.numEdges),
      e ∉ T.fullVisSet (i - 1) hsB →
      T.Visible (Iprev.fnG.eval hsB, hsB) (T.leftVert e) →
      ∃ v₁ : Fin T.n,
        peaksR.getD (T.n - 1 - (T.rightIdx e).val) none = some v₁ ∧
        (∀ h : ℝ, loA < h → (h : WithTop ℝ) < hiA →
          let p := T.rightVisCut e (Iprev.fnG.eval h) h
          (T.leftVert e).1 < p.1 ∧ p.1 < (T.rightVert e).1 ∧
          (T.shadowHitAlpha e Iprev.fnG v₁).eval h < 0 ∧
          p = T.shadowHitPointEval e Iprev.fnG v₁ h ∧
          (p.2 - h) * ((T.verts v₁).1 - Iprev.fnG.eval h) =
            ((T.verts v₁).2 - h) * (p.1 - Iprev.fnG.eval h) ∧
          (T.shadowHitAlpha e Iprev.fnG v₁).eval h * p.1 =
            (T.shadowHitBeta e Iprev.fnG v₁).eval h)) :
    ∀ (e : Fin T.numEdges),
      e ∉ T.fullVisSet (i - 1) hsB →
      T.Visible (Iprev.fnG.eval hsB, hsB) (T.leftVert e) →
      ∀ h : ℝ, loA < h → (h : WithTop ℝ) < hiA →
        let v₂ := v2R.getD e.val ⟨0, by have := T.hn; omega⟩
        v₂ ≤ T.leftIdx e ∧
        ∀ w : Fin T.n, w ≤ T.leftIdx e →
          revSlope (T.rightVisCut e (Iprev.fnG.eval h) h) (T.verts w) ≤
            revSlope (T.rightVisCut e (Iprev.fnG.eval h) h) (T.verts v₂) := by
  set d0 : Fin T.n := ⟨0, by have := T.hn; omega⟩
  set hitsL := ⟪T.computeLeftRayHitsM⟫
  intro e hnotU hvisL_B
  obtain ⟨v₁, hgetR, hsh⟩ := hright_shadow e hnotU hvisL_B
  set v₂ := v2R.getD e.val d0
  have ⟨hv2_le, hv2_max_q⟩ := hv2R_spec e
  have hqR_eq : qR e = T.rightVisCut e (Iprev.fnG.eval hsA) hsA := by
    have ⟨hR1, hR2, _, hev, _, _⟩ := hsh hsA hhsA_a hhsA_b
    rw [hqR_def e, hgetR]; dsimp only; rw [← hev]; simp only [hR1, hR2, and_self, ↓reduceIte]
  rw [hqR_eq] at hv2_max_q
  by_cases habove : ∃ w₀ : Fin T.n, w₀ < T.leftIdx e ∧
      -T.edgeSlope e < revSlope (T.leftVert e) (T.verts w₀)
  · by_cases hconst_cut : ∀ h : ℝ, loA < h → (h : WithTop ℝ) < hiA →
        (T.rightVisCut e (Iprev.fnG.eval h) h).1 = (T.rightVisCut e (Iprev.fnG.eval hsA) hsA).1
    · intro h ha hb
      have hseg_h : T.rightVisCut e (Iprev.fnG.eval h) h ∈ T.edgeSeg e := by
        have hgx : (T.rightVert e).1 < Iprev.fnG.eval h := by
          have ⟨hfh, hgh, hlth⟩ := hFG_p h (hloA_ge.trans_lt ha) (hb.trans_le hhiA_le)
          have hnotUh : e ∉ T.fullVisSet (i - 1) h := by
            rw [← (hconst_p hsB h (hlo_loB.trans_lt hhsB_a) (hhsB_b.trans_le hhiB_hi)
              (hloA_ge.trans_lt ha) (hb.trans_le hhiA_le)).2.2.1]; exact hnotU
          have hunc := mt (T.mem_fullVisSet_iff_uncoveredSubSeg_none hi1
            ((hmax_p.trans hloA_ge).trans ha.le) hfh hgh hlth e).mpr hnotUh
          by_contra hle; apply hunc; rw [T.uncoveredSubSeg_eq]; simp [not_lt.mp hle]
        exact (T.rightVisCut_spec ((hmax_p.trans hloA_ge).trans ha.le) hgx).1
      have hseg_A : T.rightVisCut e (Iprev.fnG.eval hsA) hsA ∈ T.edgeSeg e := by
        have hgx : (T.rightVert e).1 < Iprev.fnG.eval hsA := by
          have ⟨hfA, hgA, hltA⟩ := hFG_p hsA (hloA_ge.trans_lt hhsA_a) (hhsA_b.trans_le hhiA_le)
          have hnotUA : e ∉ T.fullVisSet (i - 1) hsA := by
            rw [← (hconst_p hsB hsA (hlo_loB.trans_lt hhsB_a) (hhsB_b.trans_le hhiB_hi)
              (hloA_ge.trans_lt hhsA_a) (hhsA_b.trans_le hhiA_le)).2.2.1]; exact hnotU
          have hunc := mt (T.mem_fullVisSet_iff_uncoveredSubSeg_none hi1
            ((hmax_p.trans hloA_ge).trans hhsA_a.le) hfA hgA hltA e).mpr hnotUA
          by_contra hle; apply hunc; rw [T.uncoveredSubSeg_eq]; simp [not_lt.mp hle]
        exact (T.rightVisCut_spec ((hmax_p.trans hloA_ge).trans hhsA_a.le) hgx).1
      have hpeq : T.rightVisCut e (Iprev.fnG.eval h) h =
          T.rightVisCut e (Iprev.fnG.eval hsA) hsA := by
        ext
        · exact hconst_cut h ha hb
        · rw [((T.mem_edgeSeg_iff e _).mp hseg_h).2.2, ((T.mem_edgeSeg_iff e _).mp hseg_A).2.2,
            hconst_cut h ha hb]
      rw [hpeq]; exact ⟨hv2_le, hv2_max_q⟩
    · have hpoly_ne : ∀ qx : ℝ, T.rayCrossPoly e Iprev.fnG v₁ qx ≠ 0 := by
        intro qx h0
        apply hconst_cut; intro h ha hb
        have ⟨_, _, hα1, _, _, hαβ1⟩ := hsh h ha hb
        have ⟨_, _, hα2, _, _, hαβ2⟩ := hsh hsA hhsA_a hhsA_b
        have hz1 : (T.rayCrossPoly e Iprev.fnG v₁ qx).eval h = 0 := by rw [h0]; simp
        have hz2 : (T.rayCrossPoly e Iprev.fnG v₁ qx).eval hsA = 0 := by rw [h0]; simp
        rw [T.rayCrossPoly_eq] at hz1 hz2
        simp only [eval_sub, eval_mul, eval_C] at hz1 hz2
        have hx1 : (T.rightVisCut e (Iprev.fnG.eval h) h).1 = qx := by
          have : (T.shadowHitAlpha e Iprev.fnG v₁).eval h *
              ((T.rightVisCut e (Iprev.fnG.eval h) h).1 - qx) = 0 := by linarith
          linarith [(mul_eq_zero.mp this).resolve_left hα1.ne]
        have hx2 : (T.rightVisCut e (Iprev.fnG.eval hsA) hsA).1 = qx := by
          have : (T.shadowHitAlpha e Iprev.fnG v₁).eval hsA *
              ((T.rightVisCut e (Iprev.fnG.eval hsA) hsA).1 - qx) = 0 := by linarith
          linarith [(mul_eq_zero.mp this).resolve_left hα2.ne]
        rw [hx1, hx2]
      have hp_cont : ∀ h0, loA < h0 → (h0 : WithTop ℝ) < hiA →
          ContinuousAt (fun h => (T.shadowHitPointEval e Iprev.fnG v₁ h).1) h0 ∧
          ContinuousAt (fun h => (T.shadowHitPointEval e Iprev.fnG v₁ h).2) h0 := by
        intro h0 a b
        have hα0 := (hsh h0 a b).2.2.1
        have h1eq : (fun h => (T.shadowHitPointEval e Iprev.fnG v₁ h).1) =
            fun h => (T.shadowHitBeta e Iprev.fnG v₁).eval h /
              (T.shadowHitAlpha e Iprev.fnG v₁).eval h := by
          ext h; rw [T.shadowHitPointEval_eq]
        have h2eq : (fun h => (T.shadowHitPointEval e Iprev.fnG v₁ h).2) =
            fun h => (T.shadowHitGamma e Iprev.fnG v₁).eval h /
              (T.shadowHitAlpha e Iprev.fnG v₁).eval h := by
          ext h; rw [T.shadowHitPointEval_eq]
        rw [h1eq, h2eq]
        exact ⟨(T.shadowHitBeta e Iprev.fnG v₁).continuous.continuousAt.div
            (T.shadowHitAlpha e Iprev.fnG v₁).continuous.continuousAt hα0.ne,
          (T.shadowHitGamma e Iprev.fnG v₁).continuous.continuousAt.div
            (T.shadowHitAlpha e Iprev.fnG v₁).continuous.continuousAt hα0.ne⟩
      set S : Set (Fin T.n) := {w | w ≤ T.leftIdx e}
      set val : Fin T.n → ℝ → ℝ := fun w h =>
        revSlope (T.shadowHitPointEval e Iprev.fnG v₁ h) (T.verts w)
      have huniq := T.unique_max_const_on_Ioo (y1 := loA) (y1' := hiA) (S := S)
        (dom := fun _ _ => True) (val := val)
        (fun _ _ _ _ _ _ => Filter.Eventually.of_forall fun _ => trivial)
        (fun m hm h0 a b _ => by
          have ⟨hc1, hc2⟩ := hp_cont h0 a b
          have ⟨hpL, _, _, hev, _, _⟩ := hsh h0 a b
          have hlt : (T.verts m).1 < (T.shadowHitPointEval e Iprev.fnG v₁ h0).1 :=
            (by rw [T.leftVert_eq]; exact T.strictMono_x.monotone hm :
              (T.verts m).1 ≤ (T.leftVert e).1).trans_lt (hev ▸ hpL)
          have : val m = fun h => ((T.verts m).2 - (T.shadowHitPointEval e Iprev.fnG v₁ h).2) /
              ((T.shadowHitPointEval e Iprev.fnG v₁ h).1 - (T.verts m).1) := by
            ext h; simp [val, revSlope_eq]
          rw [this]
          exact (continuousAt_const.sub hc2).div (hc1.sub continuousAt_const) (sub_pos.mpr hlt).ne')
        (fun _ _ _ _ _ _ => trivial)
        (fun h _ _ => by
          set F : Finset (Fin T.n) := Finset.univ.filter (fun w => w ≤ T.leftIdx e)
          have hFne : F.Nonempty := ⟨T.leftIdx e, by simp [F]⟩
          obtain ⟨m, hmF, hm_max⟩ := Finset.exists_max_image F (fun w => val w h) hFne
          exact ⟨m, (Finset.mem_filter.mp hmF).2, trivial, fun w hw _ =>
            hm_max w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)⟩)
        (fun h a b m₁ hm₁ m₂ hm₂ _ _ hmax1 hmax2 => by
          by_contra hne
          have ⟨hpL, hpR, hα, hev, _, hαβ⟩ := hsh h a b
          set p := T.rightVisCut e (Iprev.fnG.eval h) h
          have hp_seg : p ∈ T.edgeSeg e := by
            have hgx : (T.rightVert e).1 < Iprev.fnG.eval h := by
              have ⟨hfh, hgh, hlth⟩ := hFG_p h (hloA_ge.trans_lt a) (b.trans_le hhiA_le)
              have hnotUh : e ∉ T.fullVisSet (i - 1) h := by
                rw [← (hconst_p hsB h (hlo_loB.trans_lt hhsB_a) (hhsB_b.trans_le hhiB_hi)
                  (hloA_ge.trans_lt a) (b.trans_le hhiA_le)).2.2.1]; exact hnotU
              have hunc := mt (T.mem_fullVisSet_iff_uncoveredSubSeg_none hi1
                ((hmax_p.trans hloA_ge).trans a.le) hfh hgh hlth e).mpr hnotUh
              by_contra hle; apply hunc; rw [T.uncoveredSubSeg_eq]; simp [not_lt.mp hle]
            exact (T.rightVisCut_spec ((hmax_p.trans hloA_ge).trans a.le) hgx).1
          obtain ⟨w₀, hw₀_lt, hw₀_sl⟩ := habove
          have hw₀_p : -T.edgeSlope e < revSlope p (T.verts w₀) := by
            have hp' := (T.mem_edgeSeg_iff e p).mp hp_seg
            have d1 : 0 < p.1 - (T.leftVert e).1 := sub_pos.mpr hpL
            have d2 : 0 < (T.leftVert e).1 - (T.verts w₀).1 := by
              rw [T.leftVert_eq]; exact sub_pos.mpr (T.strictMono_x hw₀_lt)
            have d3 : 0 < p.1 - (T.verts w₀).1 := by linarith
            have he_p : p.2 - (T.leftVert e).2 = T.edgeSlope e * (p.1 - (T.leftVert e).1) := by
              rw [hp'.2.2, T.edgeLine_eq]; ring
            rw [revSlope_eq, lt_div_iff₀ d2] at hw₀_sl
            rw [revSlope_eq, lt_div_iff₀ d3]; nlinarith
          have hM_gt : -T.edgeSlope e < revSlope p (T.verts m₁) :=
            hw₀_p.trans_le (by simpa only [val, ← hev] using hmax1 w₀ hw₀_lt.le trivial)
          have heq_m : revSlope p (T.verts m₁) = revSlope p (T.verts m₂) := by
            have h1 := le_antisymm (hmax2 m₁ hm₁ trivial) (hmax1 m₂ hm₂ trivial)
            simpa only [val, ← hev] using h1
          have hhit : (e, p.1) ∈ hitsL := by
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact T.computeLeftRayHitsM_complete hp_seg hpL hpR hlt hm₂ heq_m.symm
                (fun w hw => by simpa only [val, ← hev] using hmax2 w hw trivial)
                (heq_m ▸ hM_gt)
            · exact T.computeLeftRayHitsM_complete hp_seg hpL hpR hgt hm₁ heq_m
                (fun w hw => by simpa only [val, ← hev] using hmax1 w hw trivial) hM_gt
          have hP_in : T.rayCrossPoly e Iprev.fnG v₁ p.1 ∈ polysRay :=
            hray_m e p.1 v₁ hhit hgetR
          have hP_zero : (T.rayCrossPoly e Iprev.fnG v₁ p.1).eval h = 0 := by
            rw [T.rayCrossPoly_eq]; simp only [eval_sub, eval_mul, eval_C]; linarith
          have hev_m := hEvA_mem _ hP_in (hpoly_ne p.1) h hP_zero (hloA_ge.trans_lt a)
            (b.trans_le hhiA_le)
          rcases hno_evA h hev_m with hle | hge
          · exact a.not_ge hle
          · exact b.not_ge hge)
      intro h ha hb
      have hev_A := (hsh hsA hhsA_a hhsA_b).2.2.2.1
      have hev_h := (hsh h ha hb).2.2.2.1
      have h_at_A : True ∧ ∀ w ∈ S, True → val w hsA ≤ val v₂ hsA :=
        ⟨trivial, fun w hw _ => by simpa only [val, ← hev_A] using hv2_max_q w hw⟩
      have h_at_h := (huniq hsA h hhsA_a hhsA_b ha hb v₂ hv2_le).mp h_at_A
      exact ⟨hv2_le, fun w hw => by simpa only [val, ← hev_h] using h_at_h.2 w hw trivial⟩
  · push Not at habove
    have hall_le : ∀ (q : ℝ × ℝ), q ∈ T.edgeSeg e → (T.leftVert e).1 < q.1 →
        ∀ w : Fin T.n, w ≤ T.leftIdx e → revSlope q (T.verts w) ≤ -T.edgeSlope e := by
      intro q hq hqL w hw
      have hq' := (T.mem_edgeSeg_iff e q).mp hq
      have he_q : q.2 - (T.leftVert e).2 = T.edgeSlope e * (q.1 - (T.leftVert e).1) := by
        rw [hq'.2.2, T.edgeLine_eq]; ring
      rcases hw.eq_or_lt with rfl | hlt
      · rw [← T.leftVert_eq, revSlope_eq, div_le_iff₀ (sub_pos.mpr hqL)]; linarith
      · have hsl := habove w hlt
        have d1 : 0 < q.1 - (T.leftVert e).1 := sub_pos.mpr hqL
        have d2 : 0 < (T.leftVert e).1 - (T.verts w).1 := by
          rw [T.leftVert_eq]; exact sub_pos.mpr (T.strictMono_x hlt)
        have d3 : 0 < q.1 - (T.verts w).1 := by linarith
        rw [revSlope_eq, div_le_iff₀ d2] at hsl
        rw [revSlope_eq, div_le_iff₀ d3]; nlinarith
    have hseg_A : T.rightVisCut e (Iprev.fnG.eval hsA) hsA ∈ T.edgeSeg e := by
      have hgx : (T.rightVert e).1 < Iprev.fnG.eval hsA := by
        have ⟨hfA, hgA, hltA⟩ := hFG_p hsA (hloA_ge.trans_lt hhsA_a) (hhsA_b.trans_le hhiA_le)
        have hnotUA : e ∉ T.fullVisSet (i - 1) hsA := by
          rw [← (hconst_p hsB hsA (hlo_loB.trans_lt hhsB_a) (hhsB_b.trans_le hhiB_hi)
            (hloA_ge.trans_lt hhsA_a) (hhsA_b.trans_le hhiA_le)).2.2.1]; exact hnotU
        have hunc := mt (T.mem_fullVisSet_iff_uncoveredSubSeg_none hi1
          ((hmax_p.trans hloA_ge).trans hhsA_a.le) hfA hgA hltA e).mpr hnotUA
        by_contra hle; apply hunc; rw [T.uncoveredSubSeg_eq]; simp [not_lt.mp hle]
      exact (T.rightVisCut_spec ((hmax_p.trans hloA_ge).trans hhsA_a.le) hgx).1
    have hv2_on_line : (T.leftVert e).2 - (T.verts v₂).2 =
        T.edgeSlope e * ((T.leftVert e).1 - (T.verts v₂).1) := by
      have hL_le := hv2_max_q (T.leftIdx e) le_rfl
      have hpL_A := (hsh hsA hhsA_a hhsA_b).1
      have hL_eq : revSlope (T.rightVisCut e (Iprev.fnG.eval hsA) hsA) (T.leftVert e) =
          -T.edgeSlope e := by
        have hp' := (T.mem_edgeSeg_iff e _).mp hseg_A
        rw [revSlope_eq, hp'.2.2, T.edgeLine_eq]
        have hdx : (T.rightVisCut e (Iprev.fnG.eval hsA) hsA).1 - (T.leftVert e).1 ≠ 0 :=
          (sub_pos.mpr hpL_A).ne'
        field_simp [hdx]; ring
      rw [← T.leftVert_eq, hL_eq] at hL_le
      have hv2_eq : revSlope (T.rightVisCut e (Iprev.fnG.eval hsA) hsA) (T.verts v₂) =
          -T.edgeSlope e := le_antisymm (hall_le _ hseg_A hpL_A v₂ hv2_le) hL_le
      have hp' := (T.mem_edgeSeg_iff e _).mp hseg_A
      have he_A : (T.rightVisCut e (Iprev.fnG.eval hsA) hsA).2 - (T.leftVert e).2 =
          T.edgeSlope e * ((T.rightVisCut e (Iprev.fnG.eval hsA) hsA).1 - (T.leftVert e).1) := by
        rw [hp'.2.2, T.edgeLine_eq]; ring
      have hdx : 0 < (T.rightVisCut e (Iprev.fnG.eval hsA) hsA).1 - (T.verts v₂).1 :=
        sub_pos.mpr ((by rw [T.leftVert_eq]; exact T.strictMono_x.monotone hv2_le :
          (T.verts v₂).1 ≤ (T.leftVert e).1).trans_lt hpL_A)
      rw [revSlope_eq, div_eq_iff hdx.ne'] at hv2_eq; linarith
    intro h ha hb
    have hseg_h : T.rightVisCut e (Iprev.fnG.eval h) h ∈ T.edgeSeg e := by
      have hgx : (T.rightVert e).1 < Iprev.fnG.eval h := by
        have ⟨hfh, hgh, hlth⟩ := hFG_p h (hloA_ge.trans_lt ha) (hb.trans_le hhiA_le)
        have hnotUh : e ∉ T.fullVisSet (i - 1) h := by
          rw [← (hconst_p hsB h (hlo_loB.trans_lt hhsB_a) (hhsB_b.trans_le hhiB_hi)
            (hloA_ge.trans_lt ha) (hb.trans_le hhiA_le)).2.2.1]; exact hnotU
        have hunc := mt (T.mem_fullVisSet_iff_uncoveredSubSeg_none hi1
          ((hmax_p.trans hloA_ge).trans ha.le) hfh hgh hlth e).mpr hnotUh
        by_contra hle; apply hunc; rw [T.uncoveredSubSeg_eq]; simp [not_lt.mp hle]
      exact (T.rightVisCut_spec ((hmax_p.trans hloA_ge).trans ha.le) hgx).1
    have hpL_h := (hsh h ha hb).1
    have hv2_sl_h : revSlope (T.rightVisCut e (Iprev.fnG.eval h) h) (T.verts v₂) =
        -T.edgeSlope e := by
      have hp' := (T.mem_edgeSeg_iff e _).mp hseg_h
      have he_h : (T.rightVisCut e (Iprev.fnG.eval h) h).2 - (T.leftVert e).2 =
          T.edgeSlope e * ((T.rightVisCut e (Iprev.fnG.eval h) h).1 - (T.leftVert e).1) := by
        rw [hp'.2.2, T.edgeLine_eq]; ring
      have hdx : 0 < (T.rightVisCut e (Iprev.fnG.eval h) h).1 - (T.verts v₂).1 :=
        sub_pos.mpr ((by rw [T.leftVert_eq]; exact T.strictMono_x.monotone hv2_le :
          (T.verts v₂).1 ≤ (T.leftVert e).1).trans_lt hpL_h)
      rw [revSlope_eq, div_eq_iff hdx.ne']; linarith
    exact ⟨hv2_le, fun w hw => hv2_sl_h.symm ▸ hall_le _ hseg_h hpL_h w hw⟩


end Terrain

end Papers.arxiv_2505_02373

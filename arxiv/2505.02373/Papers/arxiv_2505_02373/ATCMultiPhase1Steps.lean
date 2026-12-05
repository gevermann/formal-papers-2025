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

public import Papers.arxiv_2505_02373.ATCMultiPhase1Bridges

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Per-Edge Step Lemmas for Phase 1 Stage Family Construction

This file provides the per-edge verification steps (`phase1_step_F`, `phase1_step_G`) for
`buildStageFamiliesAuxM` in `ATCMultiPhase1.lean`.

## Main results

- `Papers.arxiv_2505_02373.Terrain.uncoveredSubSeg_some_spec`: unpacks `uncoveredSubSeg = some`.
- `Papers.arxiv_2505_02373.Terrain.phase1_step_F`, `phase1_step_G`: exactness of one left-side
  or right-side rational-function update in Phase 1.
-/

public section

namespace Papers.arxiv_2505_02373

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM Polynomial Filter Topology

namespace Terrain

variable (T : Terrain)

/-- Unpack `T.uncoveredSubSeg e fx gx h = some (pR, pL)`. -/
lemma uncoveredSubSeg_some_spec {e : Fin T.numEdges} {fx gx h : ℝ} {pR pL : ℝ × ℝ}
    (hunc : T.uncoveredSubSeg e fx gx h = some (pR, pL)) :
    fx < (T.leftVert e).1 ∧ (T.rightVert e).1 < gx ∧
    pR = T.rightVisCut e gx h ∧ pL = T.leftVisCut e fx h ∧ pR.1 < pL.1 := by
  rw [T.uncoveredSubSeg_eq] at hunc
  have hfx : fx < (T.leftVert e).1 := by
    by_contra hle; simp [not_lt.mp hle] at hunc
  have hgx : (T.rightVert e).1 < gx := by
    by_contra hle; simp [not_lt.mp hle] at hunc
  have hno : ¬ ((T.leftVert e).1 ≤ fx ∨ gx ≤ (T.rightVert e).1) := by push Not; exact ⟨hfx, hgx⟩
  simp only [hno, ↓reduceIte] at hunc
  split_ifs at hunc with hc
  injection hunc with hp
  rcases Prod.mk.inj hp with ⟨h1, h2⟩
  exact ⟨hfx, hgx, h1.symm, h2.symm, h1 ▸ h2 ▸ hc⟩

/-- Single-edge left-family (`accF`) verification helper for `buildStageFamiliesAuxM`. -/
lemma phase1_step_F {i : ℕ} (hi : 2 ≤ i)
    {Iprev : MultiInterval (i - 1)} (hmax_p : T.maxY ≤ Iprev.lo)
    (hposF_p : Iprev.fnF.PosOn Iprev.lo Iprev.hi)
    (hFG_p : ∀ h : ℝ, Iprev.lo < h → (h : WithTop ℝ) < Iprev.hi →
      T.fFuncI (i - 1) h = (Iprev.fnF.eval h : WithTop ℝ) ∧
      T.gFuncI (i - 1) h = (Iprev.fnG.eval h : WithBot ℝ) ∧
      Iprev.fnF.eval h < Iprev.fnG.eval h)
    (hconst_p : ∀ h₁ h₂ : ℝ, Iprev.lo < h₁ → (h₁ : WithTop ℝ) < Iprev.hi →
      Iprev.lo < h₂ → (h₂ : WithTop ℝ) < Iprev.hi →
      (∀ m : Fin T.n, (Iprev.fnF.eval h₁ < (T.verts m).1 ↔ Iprev.fnF.eval h₂ < (T.verts m).1) ∧
        ((T.verts m).1 < Iprev.fnG.eval h₁ ↔ (T.verts m).1 < Iprev.fnG.eval h₂)) ∧
      (∀ m : Fin T.n,
        (T.gPoint (T.verts m) h₁ ≤ (Iprev.fnF.eval h₁ : WithBot ℝ) ↔
          T.gPoint (T.verts m) h₂ ≤ (Iprev.fnF.eval h₂ : WithBot ℝ)) ∧
        ((Iprev.fnG.eval h₁ : WithTop ℝ) ≤ T.fPoint (T.verts m) h₁ ↔
          (Iprev.fnG.eval h₂ : WithTop ℝ) ≤ T.fPoint (T.verts m) h₂)) ∧
      T.fullVisSet (i - 1) h₁ = T.fullVisSet (i - 1) h₂ ∧
      T.partialLeftSet (i - 1) h₁ = T.partialLeftSet (i - 1) h₂ ∧
      T.partialRightSet (i - 1) h₁ = T.partialRightSet (i - 1) h₂)
    {parL parR : Fin T.n → Fin T.n}
    (hparL_ok : ∀ v : Fin T.n, (hv : 0 < v.val) → parL v = T.sptLeftParent v hv)
    (hparR_ok : ∀ v : Fin T.n, (hv : v.val + 1 < T.n) → parR v = T.sptRightParent v hv)
    {peaksL : Array (Option (Fin T.n))} {v2L : Array (Fin T.n)}
    {loA loB : ℝ} {hiA hiB : WithTop ℝ}
    (hloA_ge : Iprev.lo ≤ loA) (hhiA_le : hiA ≤ Iprev.hi)
    (hloB_ge : loA ≤ loB) (hhiB_le : hiB ≤ hiA)
    {hsB : ℝ} (hhsB_a : loB < hsB) (hhsB_b : (hsB : WithTop ℝ) < hiB)
    {polysDen : List ℝ[X]}
    (hdenL_m : ∀ (e : Fin T.numEdges) (v₁ : Fin T.n),
      peaksL.getD (T.leftIdx e).val none = some v₁ →
      (T.nextGuardRatFunc hi e Iprev.fnF v₁ (v2L.getD e.val T.lastIdx)).den ∈ polysDen)
    (hno_den : ∀ P ∈ polysDen, P ≠ 0 → ∀ x, P.eval x = 0 →
      loA < x → (x : WithTop ℝ) < hiA → x ≤ loB ∨ hiB ≤ (x : WithTop ℝ))
    (hleft_shadow : ∀ e : Fin T.numEdges, e ∉ T.fullVisSet (i - 1) hsB →
      T.Visible (Iprev.fnF.eval hsB, hsB) (T.rightVert e) →
      ∃ v₁, peaksL.getD (T.leftIdx e).val none = some v₁ ∧
        ∀ h : ℝ, loA < h → (h : WithTop ℝ) < hiA →
          let p := T.leftVisCut e (Iprev.fnF.eval h) h
          (T.leftVert e).1 < p.1 ∧ p.1 < (T.rightVert e).1 ∧
          (T.shadowHitAlpha e Iprev.fnF v₁).eval h < 0 ∧
          p = T.shadowHitPointEval e Iprev.fnF v₁ h ∧
          (p.2 - h) * ((T.verts v₁).1 - Iprev.fnF.eval h) =
            ((T.verts v₁).2 - h) * (p.1 - Iprev.fnF.eval h) ∧
          (T.shadowHitAlpha e Iprev.fnF v₁).eval h * p.1 =
            (T.shadowHitBeta e Iprev.fnF v₁).eval h)
    (hv2L_const : ∀ e : Fin T.numEdges, e ∉ T.fullVisSet (i - 1) hsB →
      T.Visible (Iprev.fnF.eval hsB, hsB) (T.rightVert e) →
      ∀ h : ℝ, loA < h → (h : WithTop ℝ) < hiA →
        let v₂ := v2L.getD e.val T.lastIdx
        T.rightIdx e ≤ v₂ ∧ ∀ w : Fin T.n, T.rightIdx e ≤ w →
          segSlope (T.leftVisCut e (Iprev.fnF.eval h) h) (T.verts w) ≤
            segSlope (T.leftVisCut e (Iprev.fnF.eval h) h) (T.verts v₂))
    {e : Fin T.numEdges} {accF : List (ℕ × RatFuncDeg i (i - 1))}
    (hnotU : e ∉ T.fullVisSet (i - 1) hsB)
    (hfx_B : Iprev.fnF.eval hsB < (T.leftVert e).1)
    (hFok : ∀ q ∈ accF, q.2.PosOn loB hiB ∧
      ∀ h : ℝ, loB < h → (h : WithTop ℝ) < hiB → T.fFuncI i h ≤ (q.2.eval h : WithTop ℝ)) :
    let visFR := T.gPointVertEval parL (T.rightIdx e) hsB ≤ (Iprev.fnF.eval hsB : WithBot ℝ)
    let accF' : List (ℕ × RatFuncDeg i (i - 1)) :=
      if visFR then
        match peaksL.getD (T.leftIdx e).val none with
        | some v₁ =>
            let r := T.nextGuardRatFunc hi e Iprev.fnF v₁ (v2L.getD e.val T.lastIdx)
            if 0 < r.den.eval hsB then (e.val, r) :: accF else accF
        | none => accF
      else
        match T.fEdgeLine parR e with
        | some l => (e.val, liftAffineRat (by omega) l) :: accF
        | none => accF
    (∀ q ∈ accF', q.2.PosOn loB hiB ∧
      ∀ h : ℝ, loB < h → (h : WithTop ℝ) < hiB → T.fFuncI i h ≤ (q.2.eval h : WithTop ℝ)) ∧
    (∀ h : ℝ, loB < h → (h : WithTop ℝ) < hiB →
      ∀ pR pL, T.uncoveredSubSeg e (Iprev.fnF.eval h) (Iprev.fnG.eval h) h = some (pR, pL) →
        T.fSubEdge pR pL h = ⊤ ∨ ∃ q ∈ accF', T.fSubEdge pR pL h = (q.2.eval h : WithTop ℝ)) := by
  have hi1 : 1 ≤ i - 1 := by omega
  have hlo_loB : Iprev.lo ≤ loB := hloA_ge.trans hloB_ge
  have hhiB_hi : hiB ≤ Iprev.hi := hhiB_le.trans hhiA_le
  have hhB : T.maxY ≤ hsB := (hmax_p.trans hlo_loB).trans hhsB_a.le
  have hposF_p' := (RatFuncDeg.posOn_iff Iprev.fnF Iprev.lo Iprev.hi).mp hposF_p
  dsimp only
  set visFR := T.gPointVertEval parL (T.rightIdx e) hsB ≤ (Iprev.fnF.eval hsB : WithBot ℝ)
  set accF' : List (ℕ × RatFuncDeg i (i - 1)) :=
    if visFR then
      match peaksL.getD (T.leftIdx e).val none with
      | some v₁ =>
          let r := T.nextGuardRatFunc hi e Iprev.fnF v₁ (v2L.getD e.val T.lastIdx)
          if 0 < r.den.eval hsB then (e.val, r) :: accF else accF
      | none => accF
    else
      match T.fEdgeLine parR e with
      | some l => (e.val, liftAffineRat (by omega) l) :: accF
      | none => accF
  by_cases hvr : visFR
  · have hvisR_B : T.Visible (Iprev.fnF.eval hsB, hsB) (T.rightVert e) :=
      (T.visible_left_iff_gPoint_le hhB (T.rightVert_mem_graph e)
        (hfx_B.trans (T.leftVert_x_lt_rightVert_x e)).le).mpr
        (by rw [T.rightVert_eq, ← T.gPointVertEval_eq hparL_ok (T.rightIdx e) hhB]; exact hvr)
    obtain ⟨v₁, hgetL, hsh⟩ := hleft_shadow e hnotU hvisR_B
    set v₂ := v2L.getD e.val T.lastIdx
    set r := T.nextGuardRatFunc hi e Iprev.fnF v₁ v₂
    have hno_r := hno_den r.den (hdenL_m e v₁ hgetL)
    have hden_ident : ∀ h : ℝ, loB < h → (h : WithTop ℝ) < hiB →
        r.den.eval h = (-(T.shadowHitAlpha e Iprev.fnF v₁).eval h) *
          ((T.verts v₂).2 - (T.leftVisCut e (Iprev.fnF.eval h) h).2) := by
      intro h h1 h2
      have ⟨_, _, hα, hev, _, _⟩ := hsh h (hloB_ge.trans_lt h1) (h2.trans_le hhiB_le)
      have hpy : (T.shadowHitAlpha e Iprev.fnF v₁).eval h *
          (T.leftVisCut e (Iprev.fnF.eval h) h).2 = (T.shadowHitGamma e Iprev.fnF v₁).eval h := by
        have := congrArg Prod.snd hev; rw [T.shadowHitPointEval_eq] at this
        exact (eq_div_iff hα.ne).mp this |>.symm ▸ by ring
      rw [T.nextGuardRatFunc_den_eq]; simp only [eval_sub, eval_mul, eval_C]; rw [← hpy]; ring
    by_cases hpos_r : 0 < r.den.eval hsB
    · have haccF_eq : accF' = (e.val, r) :: accF := by
        dsimp only [accF']; simp only [hvr, ↓reduceIte]; rw [hgetL]; dsimp only
        split_ifs with h'
        · rfl
        · exact (h' hpos_r).elim
      have hr_pos : r.PosOn loB hiB := (RatFuncDeg.posOn_iff r loB hiB).mpr fun h h1 h2 =>
        (poly_sign_const_of_no_roots r.den hloB_ge hhiB_le hno_r hhsB_a hhsB_b h1 h2).1.mp hpos_r
      have hr_eq : ∀ h : ℝ, loB < h → (h : WithTop ℝ) < hiB →
          ∀ pR pL, T.uncoveredSubSeg e (Iprev.fnF.eval h) (Iprev.fnG.eval h) h = some (pR, pL) →
            T.fSubEdge pR pL h = (r.eval h : WithTop ℝ) := by
        intro h h1 h2 pR pL hunc_eq
        have hh := (hmax_p.trans hlo_loB).trans h1.le
        obtain ⟨hfx_h, hgx_h, hpR_eq, hpL_eq, hlt_x⟩ := T.uncoveredSubSeg_some_spec hunc_eq
        have ⟨hpL, hpR, hα, _, hcol, _⟩ := hsh h (hloB_ge.trans_lt h1) (h2.trans_le hhiB_le)
        have ⟨hv2_ge, hv2_max⟩ := hv2L_const e hnotU hvisR_B h (hloB_ge.trans_lt h1)
          (h2.trans_le hhiB_le)
        have hpy : (T.leftVisCut e (Iprev.fnF.eval h) h).2 < (T.verts v₂).2 := by
          have hrp := (RatFuncDeg.posOn_iff r loB hiB).mp hr_pos h h1 h2
          rw [hden_ident h h1 h2] at hrp
          have := pos_of_mul_pos_right hrp (by linarith); linarith
        have hpR_seg := (T.rightVisCut_spec hh hgx_h).1
        have hpL_seg := (T.leftVisCut_spec hh hfx_h).1
        rw [hpR_eq, hpL_eq,
          T.fSubEdge_eq_fPoint_of_lt hh hpR_seg hpL_seg (hpR_eq ▸ hpL_eq ▸ hlt_x.le) hpR,
          (T.fPoint_eq_of_blocker hh hpL_seg hpL hpR hv2_ge hv2_max).1 hpy,
          (T.nextGuardRatFunc_eval_eq_rayHitX hi e Iprev.fnF v₁ v₂
            (hposF_p' h (hlo_loB.trans_lt h1) (h2.trans_le hhiB_hi))
            hpL_seg hcol hα hpy).2]
      refine ⟨fun q hq => ?_, fun h h1 h2 pR pL hunc_eq =>
        Or.inr ⟨(e.val, r), by rw [haccF_eq]; exact List.mem_cons_self,
          hr_eq h h1 h2 pR pL hunc_eq⟩⟩
      rw [haccF_eq] at hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · refine ⟨hr_pos, fun h h1 h2 => ?_⟩
        have ⟨hfh, hgh, hlth⟩ := hFG_p h (hlo_loB.trans_lt h1) (h2.trans_le hhiB_hi)
        have hnotUh : e ∉ T.fullVisSet (i - 1) h := by
          rw [← (hconst_p hsB h (hlo_loB.trans_lt hhsB_a) (hhsB_b.trans_le hhiB_hi)
            (hlo_loB.trans_lt h1) (h2.trans_le hhiB_hi)).2.2.1]; exact hnotU
        have hunc_ne := mt (T.mem_fullVisSet_iff_uncoveredSubSeg_none hi1
          ((hmax_p.trans hlo_loB).trans h1.le) hfh hgh hlth e).mpr hnotUh
        cases huc : T.uncoveredSubSeg e (Iprev.fnF.eval h) (Iprev.fnG.eval h) h with
        | none => exact (hunc_ne huc).elim
        | some pr =>
          rcases pr with ⟨pR, pL⟩
          have hrec := (T.greedyStage_succ_eq hi1 hfh hgh hlth).1
          rw [show i - 1 + 1 = i by omega] at hrec; rw [hrec]
          have hinf := Finset.inf_le (f := fun e' : Fin T.numEdges =>
            match T.uncoveredSubSeg e' (Iprev.fnF.eval h) (Iprev.fnG.eval h) h with
            | none => ⊤ | some (pR, pL) => T.fSubEdge pR pL h) (Finset.mem_univ e)
          rw [huc] at hinf
          exact hinf.trans (hr_eq h h1 h2 pR pL huc).le
      · exact hFok q hq'
    · have haccF_eq : accF' = accF := by
        dsimp only [accF']; simp only [hvr, ↓reduceIte]; rw [hgetL]; dsimp only
        split_ifs with h'
        · exact (hpos_r h').elim
        · rfl
      refine ⟨by rw [haccF_eq]; exact hFok, fun h h1 h2 pR pL hunc_eq => Or.inl ?_⟩
      have hh := (hmax_p.trans hlo_loB).trans h1.le
      obtain ⟨hfx_h, hgx_h, hpR_eq, hpL_eq, hlt_x⟩ := T.uncoveredSubSeg_some_spec hunc_eq
      have ⟨hpL, hpR, hα, _, _, _⟩ := hsh h (hloB_ge.trans_lt h1) (h2.trans_le hhiB_le)
      have ⟨hv2_ge, hv2_max⟩ := hv2L_const e hnotU hvisR_B h (hloB_ge.trans_lt h1)
        (h2.trans_le hhiB_le)
      have hnp_r : ¬ 0 < r.den.eval h := fun hp =>
        hpos_r ((poly_sign_const_of_no_roots r.den hloB_ge hhiB_le hno_r
          hhsB_a hhsB_b h1 h2).1.mpr hp)
      have hpy_le : (T.verts v₂).2 ≤ (T.leftVisCut e (Iprev.fnF.eval h) h).2 := by
        rw [hden_ident h h1 h2] at hnp_r
        by_contra hlt'; exact hnp_r (mul_pos (by linarith) (sub_pos.mpr (not_le.mp hlt')))
      rw [hpR_eq, hpL_eq,
        T.fSubEdge_eq_fPoint_of_lt hh (T.rightVisCut_spec hh hgx_h).1
          (T.leftVisCut_spec hh hfx_h).1 (hpR_eq ▸ hpL_eq ▸ hlt_x.le) hpR,
        (T.fPoint_eq_of_blocker hh (T.leftVisCut_spec hh hfx_h).1 hpL hpR hv2_ge hv2_max).2 hpy_le]
  · have hfe_const : ∀ h : ℝ, loB < h → (h : WithTop ℝ) < hiB →
        ∀ pR pL, T.uncoveredSubSeg e (Iprev.fnF.eval h) (Iprev.fnG.eval h) h = some (pR, pL) →
          T.fSubEdge pR pL h = T.fEdge e h := by
      intro h h1 h2 pR pL hunc_eq
      have hh := (hmax_p.trans hlo_loB).trans h1.le
      obtain ⟨hfx_h, hgx_h, hpR_eq, hpL_eq, hlt_x⟩ := T.uncoveredSubSeg_some_spec hunc_eq
      have hnvR_h : ¬ T.Visible (Iprev.fnF.eval h, h) (T.rightVert e) := by
        intro hv
        have hle_h := (T.visible_left_iff_gPoint_le hh (T.rightVert_mem_graph e)
          (hfx_h.trans (T.leftVert_x_lt_rightVert_x e)).le).mp hv
        have hle_B : T.gPoint (T.rightVert e) hsB ≤ (Iprev.fnF.eval hsB : WithBot ℝ) := by
          rw [T.rightVert_eq]
          exact ((hconst_p hsB h (hlo_loB.trans_lt hhsB_a) (hhsB_b.trans_le hhiB_hi)
            (hlo_loB.trans_lt h1) (h2.trans_le hhiB_hi)).2.1 (T.rightIdx e)).1.mpr
            (by rw [← T.rightVert_eq]; exact hle_h)
        exact hvr (by dsimp only [visFR]
                      rw [T.gPointVertEval_eq hparL_ok (T.rightIdx e) hhB, ← T.rightVert_eq]
                      exact hle_B)
      have hpL_R : pL = T.rightVert e := hpL_eq.trans (T.leftVisCut_of_not_visible_right hnvR_h)
      rw [hpL_R]
      exact T.fSubEdge_eq_fEdge_of_rightVert hh (hpR_eq ▸ (T.rightVisCut_spec hh hgx_h).1)
        (hpL_R ▸ hlt_x)
    cases hfl : T.fEdgeLine parR e with
    | none =>
      have haccF_eq : accF' = accF := by dsimp only [accF']; simp only [hvr, ↓reduceIte, hfl]
      refine ⟨by rw [haccF_eq]; exact hFok, fun h h1 h2 pR pL hunc_eq => Or.inl ?_⟩
      have hspec := T.fEdgeLine_spec hparR_ok e ((hmax_p.trans hlo_loB).trans h1.le)
      rw [hfl] at hspec; exact (hfe_const h h1 h2 pR pL hunc_eq).trans hspec
    | some l =>
      have haccF_eq : accF' = (e.val, liftAffineRat (by omega) l) :: accF := by
        dsimp only [accF']; simp only [hvr, ↓reduceIte, hfl]
      have ⟨hpos_l, hev_l⟩ := liftAffineRat_spec (show 1 ≤ i by omega) l loB hiB
      refine ⟨fun q hq => ?_, fun h h1 h2 pR pL hunc_eq =>
        Or.inr ⟨(e.val, liftAffineRat (by omega) l), by rw [haccF_eq]; exact List.mem_cons_self,
          by have hspec := T.fEdgeLine_spec hparR_ok e ((hmax_p.trans hlo_loB).trans h1.le)
             rw [hfl] at hspec; rw [hfe_const h h1 h2 pR pL hunc_eq, hspec, hev_l]⟩⟩
      rw [haccF_eq] at hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · refine ⟨hpos_l, fun h h1 h2 => ?_⟩
        have ⟨hfh, hgh, hlth⟩ := hFG_p h (hlo_loB.trans_lt h1) (h2.trans_le hhiB_hi)
        have hnotUh : e ∉ T.fullVisSet (i - 1) h := by
          rw [← (hconst_p hsB h (hlo_loB.trans_lt hhsB_a) (hhsB_b.trans_le hhiB_hi)
            (hlo_loB.trans_lt h1) (h2.trans_le hhiB_hi)).2.2.1]; exact hnotU
        have hunc_ne := mt (T.mem_fullVisSet_iff_uncoveredSubSeg_none hi1
          ((hmax_p.trans hlo_loB).trans h1.le) hfh hgh hlth e).mpr hnotUh
        cases huc : T.uncoveredSubSeg e (Iprev.fnF.eval h) (Iprev.fnG.eval h) h with
        | none => exact (hunc_ne huc).elim
        | some pr =>
          rcases pr with ⟨pR, pL⟩
          have hrec := (T.greedyStage_succ_eq hi1 hfh hgh hlth).1
          rw [show i - 1 + 1 = i by omega] at hrec; rw [hrec]
          have hinf := Finset.inf_le (f := fun e' : Fin T.numEdges =>
            match T.uncoveredSubSeg e' (Iprev.fnF.eval h) (Iprev.fnG.eval h) h with
            | none => ⊤ | some (pR, pL) => T.fSubEdge pR pL h) (Finset.mem_univ e)
          rw [huc] at hinf; dsimp only at hinf
          have hspec := T.fEdgeLine_spec hparR_ok e ((hmax_p.trans hlo_loB).trans h1.le)
          rw [hfl] at hspec
          rw [hfe_const h h1 h2 pR pL huc, hspec, ← hev_l h] at hinf; exact hinf
      · exact hFok q hq'

/-- Single-edge right-family (`accG`) verification helper for `buildStageFamiliesAuxM`. -/
lemma phase1_step_G {i : ℕ} (hi : 2 ≤ i)
    {Iprev : MultiInterval (i - 1)} (hmax_p : T.maxY ≤ Iprev.lo)
    (hposG_p : Iprev.fnG.PosOn Iprev.lo Iprev.hi)
    (hFG_p : ∀ h : ℝ, Iprev.lo < h → (h : WithTop ℝ) < Iprev.hi →
      T.fFuncI (i - 1) h = (Iprev.fnF.eval h : WithTop ℝ) ∧
      T.gFuncI (i - 1) h = (Iprev.fnG.eval h : WithBot ℝ) ∧
      Iprev.fnF.eval h < Iprev.fnG.eval h)
    (hconst_p : ∀ h₁ h₂ : ℝ, Iprev.lo < h₁ → (h₁ : WithTop ℝ) < Iprev.hi →
      Iprev.lo < h₂ → (h₂ : WithTop ℝ) < Iprev.hi →
      (∀ m : Fin T.n, (Iprev.fnF.eval h₁ < (T.verts m).1 ↔ Iprev.fnF.eval h₂ < (T.verts m).1) ∧
        ((T.verts m).1 < Iprev.fnG.eval h₁ ↔ (T.verts m).1 < Iprev.fnG.eval h₂)) ∧
      (∀ m : Fin T.n,
        (T.gPoint (T.verts m) h₁ ≤ (Iprev.fnF.eval h₁ : WithBot ℝ) ↔
          T.gPoint (T.verts m) h₂ ≤ (Iprev.fnF.eval h₂ : WithBot ℝ)) ∧
        ((Iprev.fnG.eval h₁ : WithTop ℝ) ≤ T.fPoint (T.verts m) h₁ ↔
          (Iprev.fnG.eval h₂ : WithTop ℝ) ≤ T.fPoint (T.verts m) h₂)) ∧
      T.fullVisSet (i - 1) h₁ = T.fullVisSet (i - 1) h₂ ∧
      T.partialLeftSet (i - 1) h₁ = T.partialLeftSet (i - 1) h₂ ∧
      T.partialRightSet (i - 1) h₁ = T.partialRightSet (i - 1) h₂)
    {parL parR : Fin T.n → Fin T.n}
    (hparL_ok : ∀ v : Fin T.n, (hv : 0 < v.val) → parL v = T.sptLeftParent v hv)
    (hparR_ok : ∀ v : Fin T.n, (hv : v.val + 1 < T.n) → parR v = T.sptRightParent v hv)
    {peaksR : Array (Option (Fin T.n))} {v2R : Array (Fin T.n)}
    {loA loB : ℝ} {hiA hiB : WithTop ℝ}
    (hloA_ge : Iprev.lo ≤ loA) (hhiA_le : hiA ≤ Iprev.hi)
    (hloB_ge : loA ≤ loB) (hhiB_le : hiB ≤ hiA)
    {hsB : ℝ} (hhsB_a : loB < hsB) (hhsB_b : (hsB : WithTop ℝ) < hiB)
    {polysDen : List ℝ[X]}
    (hdenR_m : ∀ (e : Fin T.numEdges) (v₁ : Fin T.n),
      peaksR.getD (T.n - 1 - (T.rightIdx e).val) none = some v₁ →
      (T.nextGuardRatFunc hi e Iprev.fnG v₁ (v2R.getD e.val ⟨0, by have := T.hn; omega⟩)).den ∈
        polysDen)
    (hno_den : ∀ P ∈ polysDen, P ≠ 0 → ∀ x, P.eval x = 0 →
      loA < x → (x : WithTop ℝ) < hiA → x ≤ loB ∨ hiB ≤ (x : WithTop ℝ))
    (hright_shadow : ∀ e : Fin T.numEdges, e ∉ T.fullVisSet (i - 1) hsB →
      T.Visible (Iprev.fnG.eval hsB, hsB) (T.leftVert e) →
      ∃ v₁, peaksR.getD (T.n - 1 - (T.rightIdx e).val) none = some v₁ ∧
        ∀ h : ℝ, loA < h → (h : WithTop ℝ) < hiA →
          let p := T.rightVisCut e (Iprev.fnG.eval h) h
          (T.leftVert e).1 < p.1 ∧ p.1 < (T.rightVert e).1 ∧
          (T.shadowHitAlpha e Iprev.fnG v₁).eval h < 0 ∧
          p = T.shadowHitPointEval e Iprev.fnG v₁ h ∧
          (p.2 - h) * ((T.verts v₁).1 - Iprev.fnG.eval h) =
            ((T.verts v₁).2 - h) * (p.1 - Iprev.fnG.eval h) ∧
          (T.shadowHitAlpha e Iprev.fnG v₁).eval h * p.1 =
            (T.shadowHitBeta e Iprev.fnG v₁).eval h)
    (hv2R_const : ∀ e : Fin T.numEdges, e ∉ T.fullVisSet (i - 1) hsB →
      T.Visible (Iprev.fnG.eval hsB, hsB) (T.leftVert e) →
      ∀ h : ℝ, loA < h → (h : WithTop ℝ) < hiA →
        let v₂ := v2R.getD e.val ⟨0, by have := T.hn; omega⟩
        v₂ ≤ T.leftIdx e ∧ ∀ w : Fin T.n, w ≤ T.leftIdx e →
          revSlope (T.rightVisCut e (Iprev.fnG.eval h) h) (T.verts w) ≤
            revSlope (T.rightVisCut e (Iprev.fnG.eval h) h) (T.verts v₂))
    {e : Fin T.numEdges} {accG : List (ℕ × RatFuncDeg i (i - 1))}
    (hnotU : e ∉ T.fullVisSet (i - 1) hsB)
    (hgx_B : (T.rightVert e).1 < Iprev.fnG.eval hsB)
    (hGok : ∀ q ∈ accG, q.2.PosOn loB hiB ∧
      ∀ h : ℝ, loB < h → (h : WithTop ℝ) < hiB → (q.2.eval h : WithBot ℝ) ≤ T.gFuncI i h) :
    let d0 : Fin T.n := ⟨0, by have := T.hn; omega⟩
    let visGL := (Iprev.fnG.eval hsB : WithTop ℝ) ≤ T.fPointVertEval parR (T.leftIdx e) hsB
    let accG' : List (ℕ × RatFuncDeg i (i - 1)) :=
      if visGL then
        match peaksR.getD (T.n - 1 - (T.rightIdx e).val) none with
        | some v₁ =>
            let r := T.nextGuardRatFunc hi e Iprev.fnG v₁ (v2R.getD e.val d0)
            if 0 < r.den.eval hsB then (e.val, r) :: accG else accG
        | none => accG
      else
        match T.gEdgeLine parL e with
        | some l => (e.val, liftAffineRat (by omega) l) :: accG
        | none => accG
    (∀ q ∈ accG', q.2.PosOn loB hiB ∧
      ∀ h : ℝ, loB < h → (h : WithTop ℝ) < hiB → (q.2.eval h : WithBot ℝ) ≤ T.gFuncI i h) ∧
    (∀ h : ℝ, loB < h → (h : WithTop ℝ) < hiB →
      ∀ pR pL, T.uncoveredSubSeg e (Iprev.fnF.eval h) (Iprev.fnG.eval h) h = some (pR, pL) →
        T.gSubEdge pR pL h = ⊥ ∨ ∃ q ∈ accG', T.gSubEdge pR pL h = (q.2.eval h : WithBot ℝ)) := by
  have hi1 : 1 ≤ i - 1 := by omega
  have hlo_loB : Iprev.lo ≤ loB := hloA_ge.trans hloB_ge
  have hhiB_hi : hiB ≤ Iprev.hi := hhiB_le.trans hhiA_le
  have hhB : T.maxY ≤ hsB := (hmax_p.trans hlo_loB).trans hhsB_a.le
  have hposG_p' := (RatFuncDeg.posOn_iff Iprev.fnG Iprev.lo Iprev.hi).mp hposG_p
  dsimp only
  set d0 : Fin T.n := ⟨0, by have := T.hn; omega⟩
  set visGL := (Iprev.fnG.eval hsB : WithTop ℝ) ≤ T.fPointVertEval parR (T.leftIdx e) hsB
  set accG' : List (ℕ × RatFuncDeg i (i - 1)) :=
    if visGL then
      match peaksR.getD (T.n - 1 - (T.rightIdx e).val) none with
      | some v₁ =>
          let r := T.nextGuardRatFunc hi e Iprev.fnG v₁ (v2R.getD e.val d0)
          if 0 < r.den.eval hsB then (e.val, r) :: accG else accG
      | none => accG
    else
      match T.gEdgeLine parL e with
      | some l => (e.val, liftAffineRat (by omega) l) :: accG
      | none => accG
  by_cases hvl : visGL
  · have hvisL_B : T.Visible (Iprev.fnG.eval hsB, hsB) (T.leftVert e) :=
      (T.visible_right_iff_le_fPoint hhB (T.leftVert_mem_graph e)
        ((T.leftVert_x_lt_rightVert_x e).trans hgx_B).le).mpr
        (by rw [T.leftVert_eq, ← T.fPointVertEval_eq hparR_ok (T.leftIdx e) hhB]; exact hvl)
    obtain ⟨v₁, hgetR, hsh⟩ := hright_shadow e hnotU hvisL_B
    set v₂ := v2R.getD e.val d0
    set r := T.nextGuardRatFunc hi e Iprev.fnG v₁ v₂
    have hno_r := hno_den r.den (hdenR_m e v₁ hgetR)
    have hden_ident : ∀ h : ℝ, loB < h → (h : WithTop ℝ) < hiB →
        r.den.eval h = (-(T.shadowHitAlpha e Iprev.fnG v₁).eval h) *
          ((T.verts v₂).2 - (T.rightVisCut e (Iprev.fnG.eval h) h).2) := by
      intro h h1 h2
      have ⟨_, _, hα, hev, _, _⟩ := hsh h (hloB_ge.trans_lt h1) (h2.trans_le hhiB_le)
      have hpy : (T.shadowHitAlpha e Iprev.fnG v₁).eval h *
          (T.rightVisCut e (Iprev.fnG.eval h) h).2 = (T.shadowHitGamma e Iprev.fnG v₁).eval h := by
        have := congrArg Prod.snd hev; rw [T.shadowHitPointEval_eq] at this
        exact (eq_div_iff hα.ne).mp this |>.symm ▸ by ring
      rw [T.nextGuardRatFunc_den_eq]; simp only [eval_sub, eval_mul, eval_C]; rw [← hpy]; ring
    by_cases hpos_r : 0 < r.den.eval hsB
    · have haccG_eq : accG' = (e.val, r) :: accG := by
        dsimp only [accG']; simp only [hvl, ↓reduceIte]; rw [hgetR]; dsimp only
        split_ifs with h'
        · rfl
        · exact (h' hpos_r).elim
      have hr_pos : r.PosOn loB hiB := (RatFuncDeg.posOn_iff r loB hiB).mpr fun h h1 h2 =>
        (poly_sign_const_of_no_roots r.den hloB_ge hhiB_le hno_r hhsB_a hhsB_b h1 h2).1.mp hpos_r
      have hr_eq : ∀ h : ℝ, loB < h → (h : WithTop ℝ) < hiB →
          ∀ pR pL, T.uncoveredSubSeg e (Iprev.fnF.eval h) (Iprev.fnG.eval h) h = some (pR, pL) →
            T.gSubEdge pR pL h = (r.eval h : WithBot ℝ) := by
        intro h h1 h2 pR pL hunc_eq
        have hh := (hmax_p.trans hlo_loB).trans h1.le
        obtain ⟨hfx_h, hgx_h, hpR_eq, hpL_eq, hlt_x⟩ := T.uncoveredSubSeg_some_spec hunc_eq
        have ⟨hpL, hpR, hα, _, hcol, _⟩ := hsh h (hloB_ge.trans_lt h1) (h2.trans_le hhiB_le)
        have ⟨hv2_le, hv2_max⟩ := hv2R_const e hnotU hvisL_B h (hloB_ge.trans_lt h1)
          (h2.trans_le hhiB_le)
        have hpy : (T.rightVisCut e (Iprev.fnG.eval h) h).2 < (T.verts v₂).2 := by
          have hrp := (RatFuncDeg.posOn_iff r loB hiB).mp hr_pos h h1 h2
          rw [hden_ident h h1 h2] at hrp
          have := pos_of_mul_pos_right hrp (by linarith); linarith
        have hpR_seg := (T.rightVisCut_spec hh hgx_h).1
        have hpL_seg := (T.leftVisCut_spec hh hfx_h).1
        rw [hpR_eq, hpL_eq,
          T.gSubEdge_eq_gPoint_of_gt hh hpR_seg hpL_seg hpL (hpR_eq ▸ hpL_eq ▸ hlt_x.le),
          (T.gPoint_eq_of_blocker hh hpR_seg hpL hpR hv2_le hv2_max).1 hpy,
          (T.nextGuardRatFunc_eval_eq_rayHitX hi e Iprev.fnG v₁ v₂
            (hposG_p' h (hlo_loB.trans_lt h1) (h2.trans_le hhiB_hi))
            hpR_seg hcol hα hpy).2]
      refine ⟨fun q hq => ?_, fun h h1 h2 pR pL hunc_eq =>
        Or.inr ⟨(e.val, r), by rw [haccG_eq]; exact List.mem_cons_self,
          hr_eq h h1 h2 pR pL hunc_eq⟩⟩
      rw [haccG_eq] at hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · refine ⟨hr_pos, fun h h1 h2 => ?_⟩
        have ⟨hfh, hgh, hlth⟩ := hFG_p h (hlo_loB.trans_lt h1) (h2.trans_le hhiB_hi)
        have hnotUh : e ∉ T.fullVisSet (i - 1) h := by
          rw [← (hconst_p hsB h (hlo_loB.trans_lt hhsB_a) (hhsB_b.trans_le hhiB_hi)
            (hlo_loB.trans_lt h1) (h2.trans_le hhiB_hi)).2.2.1]; exact hnotU
        have hunc_ne := mt (T.mem_fullVisSet_iff_uncoveredSubSeg_none hi1
          ((hmax_p.trans hlo_loB).trans h1.le) hfh hgh hlth e).mpr hnotUh
        cases huc : T.uncoveredSubSeg e (Iprev.fnF.eval h) (Iprev.fnG.eval h) h with
        | none => exact (hunc_ne huc).elim
        | some pr =>
          rcases pr with ⟨pR, pL⟩
          have hrec := (T.greedyStage_succ_eq hi1 hfh hgh hlth).2.1
          rw [show i - 1 + 1 = i by omega] at hrec; rw [hrec]
          have hsup := Finset.le_sup (f := fun e' : Fin T.numEdges =>
            match T.uncoveredSubSeg e' (Iprev.fnF.eval h) (Iprev.fnG.eval h) h with
            | none => ⊥ | some (pR, pL) => T.gSubEdge pR pL h) (Finset.mem_univ e)
          rw [huc] at hsup
          exact (hr_eq h h1 h2 pR pL huc).symm.le.trans hsup
      · exact hGok q hq'
    · have haccG_eq : accG' = accG := by
        dsimp only [accG']; simp only [hvl, ↓reduceIte]; rw [hgetR]; dsimp only
        split_ifs with h'
        · exact (hpos_r h').elim
        · rfl
      refine ⟨by rw [haccG_eq]; exact hGok, fun h h1 h2 pR pL hunc_eq => Or.inl ?_⟩
      have hh := (hmax_p.trans hlo_loB).trans h1.le
      obtain ⟨hfx_h, hgx_h, hpR_eq, hpL_eq, hlt_x⟩ := T.uncoveredSubSeg_some_spec hunc_eq
      have ⟨hpL, hpR, hα, _, _, _⟩ := hsh h (hloB_ge.trans_lt h1) (h2.trans_le hhiB_le)
      have ⟨hv2_le, hv2_max⟩ := hv2R_const e hnotU hvisL_B h (hloB_ge.trans_lt h1)
        (h2.trans_le hhiB_le)
      have hnp_r : ¬ 0 < r.den.eval h := fun hp =>
        hpos_r ((poly_sign_const_of_no_roots r.den hloB_ge hhiB_le hno_r
          hhsB_a hhsB_b h1 h2).1.mpr hp)
      have hpy_le : (T.verts v₂).2 ≤ (T.rightVisCut e (Iprev.fnG.eval h) h).2 := by
        rw [hden_ident h h1 h2] at hnp_r
        by_contra hlt'; exact hnp_r (mul_pos (by linarith) (sub_pos.mpr (not_le.mp hlt')))
      rw [hpR_eq, hpL_eq,
        T.gSubEdge_eq_gPoint_of_gt hh (T.rightVisCut_spec hh hgx_h).1
          (T.leftVisCut_spec hh hfx_h).1 hpL (hpR_eq ▸ hpL_eq ▸ hlt_x.le),
        (T.gPoint_eq_of_blocker hh (T.rightVisCut_spec hh hgx_h).1 hpL hpR hv2_le hv2_max).2 hpy_le]
  · have hge_const : ∀ h : ℝ, loB < h → (h : WithTop ℝ) < hiB →
        ∀ pR pL, T.uncoveredSubSeg e (Iprev.fnF.eval h) (Iprev.fnG.eval h) h = some (pR, pL) →
          T.gSubEdge pR pL h = T.gEdge e h := by
      intro h h1 h2 pR pL hunc_eq
      have hh := (hmax_p.trans hlo_loB).trans h1.le
      obtain ⟨hfx_h, hgx_h, hpR_eq, hpL_eq, hlt_x⟩ := T.uncoveredSubSeg_some_spec hunc_eq
      have hnvL_h : ¬ T.Visible (Iprev.fnG.eval h, h) (T.leftVert e) := by
        intro hv
        have hle_h := (T.visible_right_iff_le_fPoint hh (T.leftVert_mem_graph e)
          ((T.leftVert_x_lt_rightVert_x e).trans hgx_h).le).mp hv
        have hle_B : (Iprev.fnG.eval hsB : WithTop ℝ) ≤ T.fPoint (T.leftVert e) hsB := by
          rw [T.leftVert_eq]
          exact ((hconst_p hsB h (hlo_loB.trans_lt hhsB_a) (hhsB_b.trans_le hhiB_hi)
            (hlo_loB.trans_lt h1) (h2.trans_le hhiB_hi)).2.1 (T.leftIdx e)).2.mpr
            (by rw [← T.leftVert_eq]; exact hle_h)
        exact hvl (by dsimp only [visGL]
                      rw [T.fPointVertEval_eq hparR_ok (T.leftIdx e) hhB, ← T.leftVert_eq]
                      exact hle_B)
      have hpR_L : pR = T.leftVert e := hpR_eq.trans (T.rightVisCut_of_not_visible_left hnvL_h)
      rw [hpR_L]
      exact T.gSubEdge_eq_gEdge_of_leftVert hh (hpL_eq ▸ (T.leftVisCut_spec hh hfx_h).1)
        (hpR_L ▸ hlt_x)
    cases hgl : T.gEdgeLine parL e with
    | none =>
      have haccG_eq : accG' = accG := by dsimp only [accG']; simp only [hvl, ↓reduceIte, hgl]
      refine ⟨by rw [haccG_eq]; exact hGok, fun h h1 h2 pR pL hunc_eq => Or.inl ?_⟩
      have hspec := T.gEdgeLine_spec hparL_ok e ((hmax_p.trans hlo_loB).trans h1.le)
      rw [hgl] at hspec; exact (hge_const h h1 h2 pR pL hunc_eq).trans hspec
    | some l =>
      have haccG_eq : accG' = (e.val, liftAffineRat (by omega) l) :: accG := by
        dsimp only [accG']; simp only [hvl, ↓reduceIte, hgl]
      have ⟨hpos_l, hev_l⟩ := liftAffineRat_spec (show 1 ≤ i by omega) l loB hiB
      refine ⟨fun q hq => ?_, fun h h1 h2 pR pL hunc_eq =>
        Or.inr ⟨(e.val, liftAffineRat (by omega) l), by rw [haccG_eq]; exact List.mem_cons_self,
          by have hspec := T.gEdgeLine_spec hparL_ok e ((hmax_p.trans hlo_loB).trans h1.le)
             rw [hgl] at hspec; rw [hge_const h h1 h2 pR pL hunc_eq, hspec, hev_l]⟩⟩
      rw [haccG_eq] at hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · refine ⟨hpos_l, fun h h1 h2 => ?_⟩
        have ⟨hfh, hgh, hlth⟩ := hFG_p h (hlo_loB.trans_lt h1) (h2.trans_le hhiB_hi)
        have hnotUh : e ∉ T.fullVisSet (i - 1) h := by
          rw [← (hconst_p hsB h (hlo_loB.trans_lt hhsB_a) (hhsB_b.trans_le hhiB_hi)
            (hlo_loB.trans_lt h1) (h2.trans_le hhiB_hi)).2.2.1]; exact hnotU
        have hunc_ne := mt (T.mem_fullVisSet_iff_uncoveredSubSeg_none hi1
          ((hmax_p.trans hlo_loB).trans h1.le) hfh hgh hlth e).mpr hnotUh
        cases huc : T.uncoveredSubSeg e (Iprev.fnF.eval h) (Iprev.fnG.eval h) h with
        | none => exact (hunc_ne huc).elim
        | some pr =>
          rcases pr with ⟨pR, pL⟩
          have hrec := (T.greedyStage_succ_eq hi1 hfh hgh hlth).2.1
          rw [show i - 1 + 1 = i by omega] at hrec; rw [hrec]
          have hsup := Finset.le_sup (f := fun e' : Fin T.numEdges =>
            match T.uncoveredSubSeg e' (Iprev.fnF.eval h) (Iprev.fnG.eval h) h with
            | none => ⊥ | some (pR, pL) => T.gSubEdge pR pL h) (Finset.mem_univ e)
          rw [huc] at hsup; dsimp only at hsup
          have hspec := T.gEdgeLine_spec hparL_ok e ((hmax_p.trans hlo_loB).trans h1.le)
          rw [hgl] at hspec
          rw [hge_const h h1 h2 pR pL huc, hspec, ← hev_l h] at hsup; exact hsup
      · exact hGok q hq'

end Terrain

end Papers.arxiv_2505_02373

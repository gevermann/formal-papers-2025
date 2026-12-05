module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Chambers, Brittany Terese Fasy, Erfan
   Hosseini Sereshgi, Maarten Löffler, "Drawing Reeb Graphs", arXiv:2504.21329,
   https://arxiv.org/abs/2504.21329. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21329.CyclesDrawingDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spatial Zone Classification for Cycle Drawing Edge Curves (Section 5.2 Helper)

This module proves `cycleEdgeCurve_zone`, classifying the exact `x`-coordinate zone and bend
formula of every directed edge curve `cycleEdgeCurve` in the `k - 1`-crossing cycle drawing for
Theorem `thm:cycle-drawing` (`main.tex:863-866`).
-/

open Set

namespace Papers.arxiv_2504_21329

public section

/-- Left-cap branch (`s = 2 * k - 1`) of `cycleEdgeCurve_zone`. -/
private theorem cycleEdgeCurve_zone_leftCap {V : Type*} {R : ReebGraph V} {m k : ℕ}
    {e : Fin m ≃ V} {b t : ℝ} {c : Fin (2 * k) → Fin m} (hctx : CycleDrawHyp R e b t c)
    (i : Fin m) {y : ℝ}
    (hlo : R.lo (e i) (e (cycleNextI hctx.hm i)) < y)
    (hhi : y < R.hi (e i) (e (cycleNextI hctx.hm i))) :
    let s := cycleSeg c i
    let cVal := cycleCVal c
    let wcVal := cycleWcVal R e t c
    let ε := cycleEps R e b t
    let xFun := cycleXFun R e t c
    let nextI := cycleNextI hctx.hm
    let ex := cycleEdgeCurve R hctx.hm e b t c i y
    (s = 2 * k - 1 → ex < 0 ∧
      (wcVal = m →
        (i.val + 1 < m → xFun (nextI i) < ex ∧ ex < xFun i ∧ y < t - ε) ∧
        (i.val + 1 = m → y < t - ε → -(45 / 100 : ℝ) < ex ∧ ex < xFun i)) ∧
      (wcVal < m →
        (i.val = cVal (2 * k - 1) →
          (y < b + ε → -(11 / 10 : ℝ) < ex ∧ ex < 0) ∧
          (y = b + ε → ex = -(11 / 10 : ℝ)) ∧
          (b + ε < y →
            (i.val + 1 = wcVal → -(11 / 10 : ℝ) < ex ∧ ex < -1) ∧
            (i.val + 1 < wcVal → xFun (nextI i) < ex ∧ ex < -(11 / 10 : ℝ)))) ∧
        (cVal (2 * k - 1) < i.val → i.val + 1 < wcVal →
          xFun (nextI i) < ex ∧ ex < xFun i ∧ y < t - ε) ∧
        (cVal (2 * k - 1) < i.val → i.val + 1 = wcVal →
          (y < t - ε → -(195 / 100 : ℝ) < ex ∧ ex < xFun i) ∧
          (y = t - ε → ex = -(195 / 100 : ℝ)) ∧
          (t - ε < y → -(195 / 100 : ℝ) < ex ∧ ex < -1)) ∧
        (wcVal ≤ i.val →
          b + ε < y ∧
          (i.val + 1 < m → xFun i < ex ∧ ex < xFun (nextI i)) ∧
          (i.val + 1 = m → xFun i < ex ∧ ex < 0)))) := by
  have hm := hctx.hm; have hk_pos := hctx.hk_pos; have hbt := hctx.hbt
  have hwc_gt := cycleWcVal_gt hctx
  have hwc_le : cycleWcVal R e t c ≤ m := cycleWcVal_le
  have hwc_before_lt_t := cycleWcVal_before_lt_t hctx
  have hwc_after_gt_b := cycleWcVal_after_gt_b hctx
  obtain ⟨hε_pos, hε_gt_b, hε_lt_t, hε_mid⟩ := cycleEps_props hctx
  have hcVal_0 := cycleCVal_zero hctx
  have hcVal_strict : ∀ s < 2 * k, cycleCVal c s < cycleCVal c (s + 1) :=
    fun _ hs ↦ cycleCVal_strict hctx hs
  have hc_height := cycleC_height hctx
  have hseg_spec := cycleSeg_spec hctx
  have hseg_uniq := cycleSeg_uniq hctx
  have hxFun_range := fun j ↦ by have h := cycleXFun_range hctx j; dsimp only at h; exact h
  have hnext_adj := cycleNext_adj hctx
  have hbent_conds := cycleEdge_bent_conds hctx
  dsimp only
  obtain ⟨hs_lt, hs_lo, hs_hi⟩ := hseg_spec i
  set s := cycleSeg c i
  have hs_def : cycleSeg c i = s := rfl
  set ex := cycleEdgeCurve R hm e b t c i y
  have hbc := hbent_conds i
  dsimp only at hbc
  have hne_i := R.height_ne_of_adj (hnext_adj i)
  intro hs2
  have hnotk' : ¬ (2 * k - 1) < k := by omega
  have hnot2' : ¬ (2 * k - 1) < 2 * k - 1 := by omega
  have hcs1_m : (cycleCVal c) (s + 1) = m := by simp [cycleCVal_eq, show ¬ s + 1 < 2 * k by omega]
  -- Helper: for any `a` in `[(cycleCVal c) (2k-1), (cycleWcVal R e t c))`, `h(e a) < t -
  -- (cycleEps R e b t)`!
  have hW1_lt : ∀ a : Fin m, (cycleCVal c) (2 * k - 1) ≤ a.val → a.val < (cycleWcVal R e t c) →
    R.height (e a) < t - (cycleEps R e b t) := by
    intro a ha1 ha2
    refine hε_lt_t a ?_
    rcases eq_or_lt_of_le ha1 with heq | hgt
    · have hlt_m : (cycleCVal c) (2 * k - 1) < m := by
        simp only [cycleCVal_eq, show 2 * k - 1 < 2 * k by omega, ↓reduceDIte]
        exact (c ⟨2 * k - 1, by omega⟩).isLt
      have : a = ⟨(cycleCVal c) (2 * k - 1), hlt_m⟩ := Fin.ext heq.symm
      rw [this]; have h := hc_height (2 * k - 1) (by omega)
      simp only [show (2 * k - 1) % 2 ≠ 0 by omega, ↓reduceIte] at h
      rw [h]; exact hbt
    · exact hwc_before_lt_t a hgt ha2
  -- First prove `ex < 0`, then the subcase invariants.
  have hleft_all : ex < 0 ∧
      ((cycleWcVal R e t c) = m →
        (i.val + 1 < m →
          (cycleXFun R e t c) ((cycleNextI hm) i) < ex ∧ ex < (cycleXFun R e t c) i ∧
            y < t - (cycleEps R e b t)) ∧
        (i.val + 1 = m → y < t - (cycleEps R e b t) →
          -(45 / 100 : ℝ) < ex ∧ ex < (cycleXFun R e t c) i)) ∧
      ((cycleWcVal R e t c) < m →
        (i.val = (cycleCVal c) (2 * k - 1) →
          (y < b + (cycleEps R e b t) → -(11 / 10 : ℝ) < ex ∧ ex < 0) ∧
          (y = b + (cycleEps R e b t) → ex = -(11 / 10 : ℝ)) ∧
          (b + (cycleEps R e b t) < y →
            (i.val + 1 = (cycleWcVal R e t c) → -(11 / 10 : ℝ) < ex ∧ ex < -1) ∧
            (i.val + 1 < (cycleWcVal R e t c) →
              (cycleXFun R e t c) ((cycleNextI hm) i) < ex ∧ ex < -(11 / 10 : ℝ)))) ∧
        ((cycleCVal c) (2 * k - 1) < i.val → i.val + 1 < (cycleWcVal R e t c) →
          (cycleXFun R e t c) ((cycleNextI hm) i) < ex ∧ ex < (cycleXFun R e t c) i ∧
            y < t - (cycleEps R e b t)) ∧
        ((cycleCVal c) (2 * k - 1) < i.val → i.val + 1 = (cycleWcVal R e t c) →
          (y < t - (cycleEps R e b t) → -(195 / 100 : ℝ) < ex ∧ ex < (cycleXFun R e t c) i) ∧
          (y = t - (cycleEps R e b t) → ex = -(195 / 100 : ℝ)) ∧
          (t - (cycleEps R e b t) < y → -(195 / 100 : ℝ) < ex ∧ ex < -1)) ∧
        ((cycleWcVal R e t c) ≤ i.val →
          b + (cycleEps R e b t) < y ∧
          (i.val + 1 < m →
            (cycleXFun R e t c) i < ex ∧ ex < (cycleXFun R e t c) ((cycleNextI hm) i)) ∧
          (i.val + 1 = m → (cycleXFun R e t c) i < ex ∧ ex < 0))) := by
    rcases eq_or_lt_of_le hwc_le with hwm | hwm
    · -- Subcase L1: `(cycleWcVal R e t c) = m`
      by_cases hlast : i.val + 1 = m
      · obtain ⟨hj_t, hj_x, hi_lt⟩ := hbc.2.1 ⟨hs2, hwm, hlast⟩
        have hlo' : R.height (e i) < y := by
          rw [ReebGraph.lo_eq_min, hj_t, min_eq_left (by linarith)] at hlo; exact hlo
        have hhi' : y < t := by
          rw [ReebGraph.hi_eq_max, hj_t, max_eq_right (by linarith)] at hhi; exact hhi
        have hex_eq : ex =
          oneBendCurve ((cycleXFun R e t c) i) (R.height (e i)) (-(45 / 100 : ℝ)) (t -
            (cycleEps R e b t)) 0 t y := by
          dsimp only [ex]; rw [cycleEdgeCurve_eq]
          simp only [hs_def, hs2, hnotk', hnot2', hwm, hlast, and_false, and_self, ↓reduceIte]
        have hxi_gt : -(45 / 100 : ℝ) < (cycleXFun R e t c) i ∧ (cycleXFun R e t c) i ≤ 0 := by
          rcases eq_or_lt_of_le hs_lo with h0 | hgt0
          · rw [(hxFun_range i).1 h0.symm, hs_def, hs2]
            simp [cycleCol_eq, show ¬ 2 * k - 1 < k by omega]
          · have := ((hxFun_range i).2.2.2.2 hgt0 hs2).1 hwm
            exact ⟨by linarith, this.2.le⟩
        have hneg : ex < 0 := by
          rcases lt_trichotomy y (t - (cycleEps R e b t)) with hy | rfl | hy
          · rw [hex_eq]
            have hb := (oneBendCurve_mem_lower (x₂ := 0) (y₂ := t) hi_lt hlo' hy).2 hxi_gt.1
            linarith
          · rw [hex_eq, oneBendCurve_mid hi_lt]; norm_num
          · rw [hex_eq]
            exact ((oneBendCurve_mem_upper (x₁ := (cycleXFun R e t c) i) (y₁ := R.height (e i))
              (by linarith) hy hhi').1 (by norm_num)).2
        refine ⟨hneg, fun _ ↦ ⟨fun h ↦ by omega, fun _ hy ↦ ?_⟩, fun h ↦ by omega⟩
        rw [hex_eq]; exact (oneBendCurve_mem_lower hi_lt hlo' hy).2 hxi_gt.1
      · have hltm : i.val + 1 < m := by have := i.isLt; omega
        have hnext_val : ((cycleNextI hm) i).val = i.val + 1 := Nat.mod_eq_of_lt hltm
        have hnext_seg : (cycleSeg c) ((cycleNextI hm) i) = 2 * k - 1 :=
          hseg_uniq _ (2 * k - 1) (by omega)
          (by rw [hnext_val, ← hs2]; omega) (by rw [hnext_val, ← hs2, hcs1_m]; exact hltm)
        have hex_eq : ex = linearInterp ((cycleXFun R e t c) i) (R.height (e i))
            ((cycleXFun R e t c) ((cycleNextI hm) i)) (R.height (e ((cycleNextI hm) i))) y := by
          dsimp only [ex]; rw [cycleEdgeCurve_eq]
          simp only [hs_def, hs2, hnotk', hnot2', hwm, hlast, and_false, lt_irrefl, false_and,
            ↓reduceIte]
        have hden : (0 : ℝ) < ((m - (cycleCVal c) (2 * k - 1) : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (by rw [← hs2]; omega)
        have hnx : (cycleXFun R e t c) ((cycleNextI hm) i) = -((4 / 10 : ℝ) *
            (((i.val + 1 - (cycleCVal c) (2 * k - 1) : ℕ) : ℝ) / ((m - (cycleCVal c) (2 * k -
              1) : ℕ) : ℝ))) := by
          have hne : ((cycleNextI hm) i).val ≠ (cycleCVal c) (2 * k - 1) := by
            rw [hnext_val, ← hs2]; omega
          simp only [cycleXFun_eq, hnext_seg, hne, show ¬ 2 * k - 1 < k by omega,
            show ¬ 2 * k - 1 < 2 * k - 1 by omega, hwm, ↓reduceIte]
          rw [hnext_val]
        have hxi_gt : (cycleXFun R e t c) ((cycleNextI hm) i) < (cycleXFun R e t c) i ∧
          (cycleXFun R e t c) i ≤ 0 := by
          rcases eq_or_lt_of_le hs_lo with h0 | hgt0
          · have hxi0 : (cycleXFun R e t c) i = 0 := by
              rw [(hxFun_range i).1 h0.symm, hs_def, hs2]
              simp [cycleCol_eq, show ¬ 2 * k - 1 < k by omega]
            have hpos : 0 < ((i.val + 1 - (cycleCVal c) (2 * k - 1) : ℕ) : ℝ) /
                ((m - (cycleCVal c) (2 * k - 1) : ℕ) : ℝ) :=
              div_pos (Nat.cast_pos.mpr (by rw [← hs2]; omega)) hden
            rw [hxi0, hnx]; exact ⟨by linarith, le_rfl⟩
          · have hxi : (cycleXFun R e t c) i = -((4 / 10 : ℝ) *
                (((i.val - (cycleCVal c) (2 * k - 1) : ℕ) : ℝ) / ((m - (cycleCVal c) (2 * k -
                  1) : ℕ) : ℝ))) := by
              have hne_i' : i.val ≠ (cycleCVal c) (2 * k - 1) := by rw [← hs2]; exact hgt0.ne'
              simp only [cycleXFun_eq, hs_def, hs2, hne_i', show ¬ 2 * k - 1 < k by omega,
                show ¬ 2 * k - 1 < 2 * k - 1 by omega, hwm, ↓reduceIte]
            have hpos : 0 < ((i.val - (cycleCVal c) (2 * k - 1) : ℕ) : ℝ) /
                ((m - (cycleCVal c) (2 * k - 1) : ℕ) : ℝ) :=
              div_pos (Nat.cast_pos.mpr (by rw [← hs2]; omega)) hden
            have hlt_q : ((i.val - (cycleCVal c) (2 * k - 1) : ℕ) : ℝ) / ((m -
              (cycleCVal c) (2 * k - 1) : ℕ) : ℝ) <
                ((i.val + 1 - (cycleCVal c) (2 * k - 1) : ℕ) : ℝ) / ((m - (cycleCVal c) (2 * k -
                  1) : ℕ) : ℝ) :=
              div_lt_div_of_pos_right (Nat.cast_lt.mpr (by rw [← hs2]; omega)) hden
            rw [hxi, hnx]; exact ⟨by linarith, by linarith⟩
        have hb := (linearInterp_between_unsorted hne_i hlo hhi).2 hxi_gt.1
        rw [← hex_eq] at hb
        have hy_lt : y < t - (cycleEps R e b t) := by
          have h1 := hW1_lt i (by rw [← hs2]; exact hs_lo) (by omega)
          have h2 := hW1_lt ((cycleNextI hm) i) (by rw [hnext_val, ← hs2]; omega)
            (by rw [hnext_val]; omega)
          simp only [ReebGraph.hi_eq_max] at hhi; exact lt_trans hhi (max_lt h1 h2)
        exact ⟨by linarith, fun _ ↦ ⟨fun _ ↦ ⟨hb.1, hb.2, hy_lt⟩, fun h ↦ by omega⟩,
          fun h ↦ by omega⟩
    · -- Subcase L2: `(cycleWcVal R e t c) < m`
      by_cases hfirst : i.val = (cycleCVal c) (2 * k - 1)
      · obtain ⟨hi_b, hi_x, hj_gt⟩ := hbc.2.2.1 ⟨hs2, hwm, hfirst⟩
        have hlo' : b < y := by
          rw [ReebGraph.lo_eq_min, hi_b, min_eq_left (by linarith)] at hlo; exact hlo
        have hhi' : y < R.height (e ((cycleNextI hm) i)) := by
          rw [ReebGraph.hi_eq_max, hi_b, max_eq_right (by linarith)] at hhi; exact hhi
        have hex_eq : ex = oneBendCurve 0 b (-(11 / 10 : ℝ)) (b + (cycleEps R e b t))
            ((cycleXFun R e t c) ((cycleNextI hm) i)) (R.height (e ((cycleNextI hm) i))) y := by
          dsimp only [ex]; rw [cycleEdgeCurve_eq]
          simp only [hs_def, hs2, hnotk', hnot2', hwm, hwm.ne, hfirst, and_false, and_self,
            false_and, ↓reduceIte]
        have hnext_val : ((cycleNextI hm) i).val = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hnext_seg : (cycleSeg c) ((cycleNextI hm) i) = 2 * k - 1 :=
          hseg_uniq _ (2 * k - 1) (by omega)
          (by rw [hnext_val]; omega) (by rw [hnext_val, ← hs2, hcs1_m]; omega)
        have hnx_bounds : (i.val + 1 = (cycleWcVal R e t c) →
          (cycleXFun R e t c) ((cycleNextI hm) i) = -1) ∧
            (i.val + 1 < (cycleWcVal R e t c) →
              -(19 / 10 : ℝ) < (cycleXFun R e t c) ((cycleNextI hm) i) ∧
              (cycleXFun R e t c) ((cycleNextI hm) i) < -(11 / 10 : ℝ)) := by
          have hr := ((hxFun_range ((cycleNextI hm) i)).2.2.2.2
            (by rw [hnext_seg, hnext_val]; omega) hnext_seg).2 hwm
          exact ⟨fun h ↦ hr.2.1 (by rw [hnext_val]; exact h),
            fun h ↦ hr.1 (by rw [hnext_val]; exact h)⟩
        have hneg : ex < 0 := by
          rcases lt_trichotomy y (b + (cycleEps R e b t)) with hy | rfl | hy
          · rw [hex_eq]; exact ((oneBendCurve_mem_lower (by linarith) hlo' hy).2 (by norm_num)).2
          · rw [hex_eq, oneBendCurve_mid (by linarith)]; norm_num
          · rw [hex_eq]
            rcases eq_or_lt_of_le (show i.val + 1 ≤
              (cycleWcVal R e t c) by omega) with heqw | hltw
            · have hx := hnx_bounds.1 heqw
              have hb := (oneBendCurve_mem_upper (x₁ := 0) (y₁ := b) (xm := -(11 / 10 : ℝ))
                (x₂ := (cycleXFun R e t c) ((cycleNextI hm) i)) hj_gt hy hhi').1 (by linarith)
              linarith
            · have hx := (hnx_bounds.2 hltw).2
              have hb := (oneBendCurve_mem_upper (x₁ := 0) (y₁ := b) (xm := -(11 / 10 : ℝ))
                (x₂ := (cycleXFun R e t c) ((cycleNextI hm) i)) hj_gt hy hhi').2 hx
              linarith
        refine ⟨hneg, fun h ↦ by omega, fun _ ↦ ⟨fun _ ↦ ⟨?_, ?_, ?_⟩, fun h _ ↦ by omega,
          fun h _ ↦ by omega, fun h ↦ by omega⟩⟩
        · intro hy; rw [hex_eq]
          exact (oneBendCurve_mem_lower (by linarith) hlo' hy).2 (by norm_num)
        · intro hy; subst hy; rw [hex_eq, oneBendCurve_mid (by linarith)]
        · intro hy
          refine ⟨fun heqw ↦ ?_, fun hltw ↦ ?_⟩
          · rw [hex_eq, hnx_bounds.1 heqw]
            exact (oneBendCurve_mem_upper hj_gt hy hhi').1 (by norm_num)
          · rw [hex_eq]; exact (oneBendCurve_mem_upper hj_gt hy hhi').2 (hnx_bounds.2 hltw).2
      · by_cases hmidW1 : i.val + 1 < (cycleWcVal R e t c)
        · have hgt : (cycleCVal c) (2 * k - 1) < i.val := by rw [hs2] at hs_lo; omega
          have hnext_val : ((cycleNextI hm) i).val = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hnext_seg : (cycleSeg c) ((cycleNextI hm) i) = 2 * k - 1 :=
            hseg_uniq _ (2 * k - 1) (by omega)
            (by rw [hnext_val]; omega) (by rw [hnext_val, ← hs2, hcs1_m]; omega)
          have hex_eq : ex = linearInterp ((cycleXFun R e t c) i) (R.height (e i))
              ((cycleXFun R e t c) ((cycleNextI hm) i)) (R.height (e ((cycleNextI hm) i))) y := by
            dsimp only [ex]; rw [cycleEdgeCurve_eq]
            simp only [hs_def, hs2, hnotk', hnot2', hwm, hwm.ne, hfirst, show i.val + 1 ≠
              (cycleWcVal R e t c) by omega,
              and_false, false_and, ↓reduceIte]
          have hden : (0 : ℝ) < (((cycleWcVal R e t c) - (cycleCVal c) (2 * k - 1) : ℕ) : ℝ) :=
            Nat.cast_pos.mpr (by omega)
          have hxi : (cycleXFun R e t c) i = -(11 / 10 : ℝ) - (8 / 10 : ℝ) *
              (((i.val - (cycleCVal c) (2 * k - 1) : ℕ) : ℝ) / (((cycleWcVal R e t c) -
                (cycleCVal c) (2 * k - 1) : ℕ) : ℝ)) := by
            simp only [cycleXFun_eq, hs_def, hs2, hgt.ne', hnotk', hnot2', hwm.ne,
              show i.val < (cycleWcVal R e t c) by omega,
              ↓reduceIte]
          have hnx : (cycleXFun R e t c) ((cycleNextI hm) i) = -(11 / 10 : ℝ) - (8 / 10 : ℝ) *
              (((i.val + 1 - (cycleCVal c) (2 * k - 1) : ℕ) : ℝ) / (((cycleWcVal R e t c) -
                (cycleCVal c) (2 * k - 1) : ℕ) : ℝ)) := by
            simp only [cycleXFun_eq, hnext_seg, show ((cycleNextI hm) i).val ≠
              (cycleCVal c) (2 * k - 1) by rw [hnext_val]; omega,
              hnotk', hnot2', hwm.ne, show ((cycleNextI hm) i).val < (cycleWcVal R e t c) by
                rw [hnext_val]; exact hmidW1, ↓reduceIte]
            rw [hnext_val]
          have hx_lt : (cycleXFun R e t c) ((cycleNextI hm) i) < (cycleXFun R e t c) i := by
            rw [hxi, hnx]
            have hlt_q : ((i.val - (cycleCVal c) (2 * k - 1) : ℕ) : ℝ) / (((cycleWcVal R e t c) -
              (cycleCVal c) (2 * k - 1) : ℕ) : ℝ) <
                ((i.val + 1 - (cycleCVal c) (2 * k - 1) : ℕ) : ℝ) / (((cycleWcVal R e t c) -
                  (cycleCVal c) (2 * k - 1) : ℕ) : ℝ) :=
              div_lt_div_of_pos_right (Nat.cast_lt.mpr (by omega)) hden
            linarith
          have hxi_neg : (cycleXFun R e t c) i < -(11 / 10 : ℝ) :=
            (((hxFun_range i).2.2.2.2 (by rw [hs_def, hs2]; exact hgt) hs2).2 hwm).1
              (by omega) |>.2
          have hb := (linearInterp_between_unsorted hne_i hlo hhi).2 hx_lt
          rw [← hex_eq] at hb
          have hy_lt : y < t - (cycleEps R e b t) := by
            have h1 := hW1_lt i hgt.le (by omega)
            have h2 := hW1_lt ((cycleNextI hm) i) (by rw [hnext_val]; omega)
              (by rw [hnext_val]; exact hmidW1)
            simp only [ReebGraph.hi_eq_max] at hhi; exact lt_trans hhi (max_lt h1 h2)
          have hex_neg : ex < 0 := lt_trans hb.2 (lt_trans hxi_neg (by norm_num))
          exact ⟨hex_neg, fun h ↦ by omega, fun _ ↦ ⟨fun h ↦ by omega,
            fun _ _ ↦ ⟨hb.1, hb.2, hy_lt⟩, fun _ h ↦ by omega, fun h ↦ by omega⟩⟩
        · by_cases hlastW1 : i.val + 1 = (cycleWcVal R e t c)
          · have hgt : (cycleCVal c) (2 * k - 1) < i.val := by rw [hs2] at hs_lo; omega
            obtain ⟨hj_t, hj_x, hi_lt⟩ := hbc.2.2.2 ⟨hs2, hwm, hgt, hlastW1⟩
            have hlo' : R.height (e i) < y := by
              rw [ReebGraph.lo_eq_min, hj_t, min_eq_left (by linarith)] at hlo; exact hlo
            have hhi' : y < t := by
              rw [ReebGraph.hi_eq_max, hj_t, max_eq_right (by linarith)] at hhi; exact hhi
            have hex_eq : ex =
              oneBendCurve ((cycleXFun R e t c) i) (R.height (e i)) (-(195 / 100 : ℝ))
                (t - (cycleEps R e b t)) (-1) t y := by
              dsimp only [ex]; rw [cycleEdgeCurve_eq]
              simp only [hs_def, hs2, hnotk', hnot2', hwm, hwm.ne, hfirst, hgt, hlastW1,
                and_false, and_self, ↓reduceIte]
            have hxi_b := (((hxFun_range i).2.2.2.2 (by rw [hs_def, hs2]; exact hgt) hs2).2 hwm).1
              (by omega)
            have hneg : ex < 0 := by
              rcases lt_trichotomy y (t - (cycleEps R e b t)) with hy | rfl | hy
              · rw [hex_eq]
                have hb := (oneBendCurve_mem_lower (x₁ := (cycleXFun R e t c) i)
                  (xm := -(195 / 100 : ℝ)) (x₂ := -1) (y₂ := t) hi_lt hlo' hy).2
                  (lt_trans (by norm_num) hxi_b.1)
                exact lt_trans hb.2 (lt_trans hxi_b.2 (by norm_num))
              · rw [hex_eq, oneBendCurve_mid hi_lt]; norm_num
              · rw [hex_eq]
                have hb := (oneBendCurve_mem_upper (x₁ := (cycleXFun R e t c) i)
                  (y₁ := R.height (e i)) (xm := -(195 / 100 : ℝ)) (x₂ := -1)
                  (by linarith) hy hhi').1 (by norm_num)
                exact lt_trans hb.2 (by norm_num)
            refine ⟨hneg, fun h ↦ by omega, fun _ ↦ ⟨fun h ↦ by omega, fun _ h ↦ by omega,
              fun _ _ ↦ ⟨?_, ?_, ?_⟩, fun h ↦ by omega⟩⟩
            · intro hy; rw [hex_eq]
              exact (oneBendCurve_mem_lower hi_lt hlo' hy).2 (lt_trans (by norm_num) hxi_b.1)
            · intro hy; subst hy; rw [hex_eq, oneBendCurve_mid hi_lt]
            · intro hy; rw [hex_eq]
              exact (oneBendCurve_mem_upper (by linarith) hy hhi').1 (by norm_num)
          · -- `W₂` edge: `(cycleWcVal R e t c) ≤ i.val < m`!
            have hge : (cycleWcVal R e t c) ≤ i.val := by omega
            have hgt : (cycleCVal c) (2 * k - 1) < i.val := lt_of_lt_of_le hwc_gt hge
            have hex_eq : ex = linearInterp ((cycleXFun R e t c) i) (R.height (e i))
                ((cycleXFun R e t c) ((cycleNextI hm) i))
                  (R.height (e ((cycleNextI hm) i))) y := by
              dsimp only [ex]; rw [cycleEdgeCurve_eq]
              simp only [hs_def, hs2, hnotk', hnot2', hwm, hwm.ne, hfirst, hlastW1,
                and_false, false_and, ↓reduceIte]
            have hy_gt : b + (cycleEps R e b t) < y := by
              have h1 : b + (cycleEps R e b t) < R.height (e i) :=
                hε_gt_b i (hwc_after_gt_b i hge)
              have h2 : b + (cycleEps R e b t) < R.height (e ((cycleNextI hm) i)) := by
                by_cases hlm : i.val + 1 = m
                · have hj0 : (cycleNextI hm) i = ⟨0, by omega⟩ :=
                    Fin.ext (by rw [cycleNextI_val]; rw [hlm, Nat.mod_self])
                  rw [hj0]; refine hε_gt_b _ ?_
                  have h0 := hc_height 0 (by omega)
                  simp only [hcVal_0, Nat.zero_mod, ↓reduceIte] at h0; rw [h0]; exact hbt
                · have hi_lt := i.isLt
                  have hnv : ((cycleNextI hm) i).val = i.val + 1 := Nat.mod_eq_of_lt (by omega)
                  exact hε_gt_b _ (hwc_after_gt_b _ (by rw [hnv]; omega))
              simp only [ReebGraph.lo_eq_min] at hlo; exact lt_trans (lt_min h1 h2) hlo
            by_cases hlm : i.val + 1 = m
            · have hj0 : (cycleNextI hm) i = ⟨0, by omega⟩ :=
                Fin.ext (by rw [cycleNextI_val]; rw [hlm, Nat.mod_self])
              have hxj0 : (cycleXFun R e t c) ((cycleNextI hm) i) = 0 := by
                rw [hj0]
                have hs0 : (cycleSeg c) ⟨0, by omega⟩ = 0 :=
                  hseg_uniq _ 0 (by omega) (by rw [hcVal_0])
                  (by dsimp only; simpa [hcVal_0] using hcVal_strict 0 (by omega))
                simp [cycleXFun_eq, hs0, hcVal_0, cycleCol_eq, show 0 < k by omega]
              have hxi_neg : (cycleXFun R e t c) i < 0 := by
                have hr := ((hxFun_range i).2.2.2.2 (by rw [hs_def, hs2]; exact hgt) hs2).2 hwm
                rcases eq_or_lt_of_le hge with heq | hgt'
                · linarith [hr.2.1 heq.symm]
                · exact (hr.2.2 hgt').2
              have hb := linearInterp_strict_between (hxj0.symm ▸ hxi_neg) hne_i hlo hhi
              rw [← hex_eq, hxj0] at hb
              exact ⟨hb.2, fun h ↦ by omega, fun _ ↦ ⟨fun h ↦ by omega, fun _ h ↦ by omega,
                fun _ h ↦ by omega, fun _ ↦ ⟨hy_gt, fun h ↦ by omega, fun _ ↦ hb⟩⟩⟩
            · have hltm : i.val + 1 < m := by have := i.isLt; omega
              have hnv : ((cycleNextI hm) i).val = i.val + 1 := Nat.mod_eq_of_lt hltm
              have hnext_seg : (cycleSeg c) ((cycleNextI hm) i) = 2 * k - 1 :=
                hseg_uniq _ (2 * k - 1) (by omega)
                (by rw [hnv]; omega) (by rw [hnv, ← hs2, hcs1_m]; exact hltm)
              have hden : (0 : ℝ) < ((m - (cycleWcVal R e t c) : ℕ) : ℝ) :=
                Nat.cast_pos.mpr (by omega)
              have hnx : (cycleXFun R e t c) ((cycleNextI hm) i) = -1 +
                  (((i.val + 1 - (cycleWcVal R e t c) : ℕ) : ℝ) / ((m -
                    (cycleWcVal R e t c) : ℕ) : ℝ)) := by
                simp only [cycleXFun_eq, hnext_seg, show ((cycleNextI hm) i).val ≠
                  (cycleCVal c) (2 * k - 1) by rw [hnv]; omega,
                  hnotk', hnot2', hwm.ne,
                  show ¬ ((cycleNextI hm) i).val < (cycleWcVal R e t c) by rw [hnv]; omega,
                  show ((cycleNextI hm) i).val ≠ (cycleWcVal R e t c) by rw [hnv]; omega,
                  ↓reduceIte]
                rw [hnv]
              have hnx_neg : (cycleXFun R e t c) ((cycleNextI hm) i) < 0 :=
                (((hxFun_range ((cycleNextI hm) i)).2.2.2.2
                  (by rw [hnext_seg, hnv]; omega) hnext_seg).2 hwm
                  |>.2.2 (by rw [hnv]; omega)).2
              have hx_lt : (cycleXFun R e t c) i < (cycleXFun R e t c) ((cycleNextI hm) i) := by
                rcases eq_or_lt_of_le hge with heq | hgt'
                · have hxi : (cycleXFun R e t c) i = -1 :=
                    (((hxFun_range i).2.2.2.2
                      (by rw [hs_def, hs2]; exact hgt) hs2).2 hwm).2.1 heq.symm
                  rw [hxi, hnx]
                  have hpos : 0 < ((i.val + 1 - (cycleWcVal R e t c) : ℕ) : ℝ) /
                      ((m - (cycleWcVal R e t c) : ℕ) : ℝ) :=
                    div_pos (Nat.cast_pos.mpr (by omega)) hden
                  linarith
                · have hxi : (cycleXFun R e t c) i =
                    -1 + (((i.val - (cycleWcVal R e t c) : ℕ) : ℝ) / ((m -
                      (cycleWcVal R e t c) : ℕ) : ℝ)) := by
                    simp only [cycleXFun_eq, hs_def, hs2, hgt.ne', hnotk', hnot2', hwm.ne,
                      show ¬ i.val < (cycleWcVal R e t c) by omega, show i.val ≠
                        (cycleWcVal R e t c) by omega, ↓reduceIte]
                  rw [hxi, hnx]
                  have hlt_q : ((i.val - (cycleWcVal R e t c) : ℕ) : ℝ) / ((m -
                    (cycleWcVal R e t c) : ℕ) : ℝ) <
                      ((i.val + 1 - (cycleWcVal R e t c) : ℕ) : ℝ) / ((m -
                        (cycleWcVal R e t c) : ℕ) : ℝ) :=
                    div_lt_div_of_pos_right (Nat.cast_lt.mpr (by omega)) hden
                  linarith
              have hb := linearInterp_strict_between hx_lt hne_i hlo hhi
              rw [← hex_eq] at hb
              exact ⟨lt_trans hb.2 hnx_neg, fun h ↦ by omega, fun _ ↦ ⟨fun h ↦ by omega,
                fun _ h ↦ by omega, fun _ h ↦ by omega,
                fun _ ↦ ⟨hy_gt, fun _ ↦ hb, fun h ↦ by omega⟩⟩⟩
  exact hleft_all


/-- Exact spatial classification of every directed edge `i ↦ cycleNextI hm i` on `y ∈ (lo, hi)`
across the `k - 1` interior slabs, the right cap (`s = k - 1`), and the left cap
(`s = 2 * k - 1`). -/
theorem cycleEdgeCurve_zone {V : Type*} {R : ReebGraph V} {m k : ℕ} {e : Fin m ≃ V}
    {b t : ℝ} {c : Fin (2 * k) → Fin m} (hctx : CycleDrawHyp R e b t c)
    (i : Fin m) {y : ℝ}
    (hlo : R.lo (e i) (e (cycleNextI hctx.hm i)) < y)
    (hhi : y < R.hi (e i) (e (cycleNextI hctx.hm i))) :
    let s := cycleSeg c i
    let cVal := cycleCVal c
    let wcVal := cycleWcVal R e t c
    let ε := cycleEps R e b t
    let xFun := cycleXFun R e t c
    let nextI := cycleNextI hctx.hm
    let ex := cycleEdgeCurve R hctx.hm e b t c i y
    (s < k - 1 → (s : ℝ) < ex ∧ ex < (s : ℝ) + 1 ∧
      (i.val + 1 < cVal (s + 1) →
        xFun i < ex ∧ ex < xFun (nextI i) ∧
        (s % 2 = 0 → b + ε < y) ∧ (s % 2 ≠ 0 → y < t - ε)) ∧
      (i.val + 1 = cVal (s + 1) →
        (s % 2 = 0 →
          (b + ε < y → xFun i < ex ∧ ex < (s : ℝ) + 45 / 100) ∧
          (y = b + ε → ex = (s : ℝ) + 45 / 100) ∧
          (y < b + ε → ex = ((s : ℝ) + 1) - (55 / 100 : ℝ) * ((y - b) / ε))) ∧
        (s % 2 ≠ 0 →
          (y < t - ε → xFun i < ex ∧ ex < (s : ℝ) + 45 / 100) ∧
          (y = t - ε → ex = (s : ℝ) + 45 / 100) ∧
          (t - ε < y → ex = ((s : ℝ) + 1) - (55 / 100 : ℝ) * ((t - y) / ε))))) ∧
    (s = k - 1 → ((k - 1 : ℕ) : ℝ) < ex ∧ ex ≤ ((k - 1 : ℕ) : ℝ) + 45 / 100 ∧
      (i.val + 1 < cVal (s + 1) →
        xFun i < ex ∧ ex < xFun (nextI i) ∧
        (s % 2 = 0 → b + ε < y) ∧ (s % 2 ≠ 0 → y < t - ε)) ∧
      (i.val + 1 = cVal (s + 1) →
        (s % 2 = 0 → b + ε < y → xFun i < ex ∧ ex < ((k - 1 : ℕ) : ℝ) + 45 / 100) ∧
        (s % 2 ≠ 0 → y < t - ε → xFun i < ex ∧ ex < ((k - 1 : ℕ) : ℝ) + 45 / 100))) ∧
    (k ≤ s → s < 2 * k - 1 →
      let c_s : ℕ := 2 * k - 2 - s
      (c_s : ℝ) < ex ∧ ex < (c_s : ℝ) + 1 ∧
      (i.val + 1 < cVal (s + 1) →
        xFun (nextI i) < ex ∧ ex < xFun i ∧
        (s % 2 = 0 → b + ε < y) ∧ (s % 2 ≠ 0 → y < t - ε)) ∧
      (i.val + 1 = cVal (s + 1) →
        (s % 2 = 0 →
          (b + ε < y → (c_s : ℝ) + 55 / 100 < ex ∧ ex < xFun i) ∧
          (y = b + ε → ex = (c_s : ℝ) + 55 / 100) ∧
          (y < b + ε → ex = (c_s : ℝ) + (55 / 100 : ℝ) * ((y - b) / ε))) ∧
        (s % 2 ≠ 0 →
          (y < t - ε → (c_s : ℝ) + 55 / 100 < ex ∧ ex < xFun i) ∧
          (y = t - ε → ex = (c_s : ℝ) + 55 / 100) ∧
          (t - ε < y → ex = (c_s : ℝ) + (55 / 100 : ℝ) * ((t - y) / ε))))) ∧
    (s = 2 * k - 1 → ex < 0 ∧
      (wcVal = m →
        (i.val + 1 < m → xFun (nextI i) < ex ∧ ex < xFun i ∧ y < t - ε) ∧
        (i.val + 1 = m → y < t - ε → -(45 / 100 : ℝ) < ex ∧ ex < xFun i)) ∧
      (wcVal < m →
        (i.val = cVal (2 * k - 1) →
          (y < b + ε → -(11 / 10 : ℝ) < ex ∧ ex < 0) ∧
          (y = b + ε → ex = -(11 / 10 : ℝ)) ∧
          (b + ε < y →
            (i.val + 1 = wcVal → -(11 / 10 : ℝ) < ex ∧ ex < -1) ∧
            (i.val + 1 < wcVal → xFun (nextI i) < ex ∧ ex < -(11 / 10 : ℝ)))) ∧
        (cVal (2 * k - 1) < i.val → i.val + 1 < wcVal →
          xFun (nextI i) < ex ∧ ex < xFun i ∧ y < t - ε) ∧
        (cVal (2 * k - 1) < i.val → i.val + 1 = wcVal →
          (y < t - ε → -(195 / 100 : ℝ) < ex ∧ ex < xFun i) ∧
          (y = t - ε → ex = -(195 / 100 : ℝ)) ∧
          (t - ε < y → -(195 / 100 : ℝ) < ex ∧ ex < -1)) ∧
        (wcVal ≤ i.val →
          b + ε < y ∧
          (i.val + 1 < m → xFun i < ex ∧ ex < xFun (nextI i)) ∧
          (i.val + 1 = m → xFun i < ex ∧ ex < 0)))) := by
  have hm := hctx.hm; have hk_pos := hctx.hk_pos; have hbt := hctx.hbt
  have hbt_bounds := hctx.hbt_bounds; have hc_ht := hctx.hc_ht
  have hdown_int := hctx.hdown_int; have hup_int := hctx.hup_int
  have hwc_gt := cycleWcVal_gt hctx
  have hwc_le : cycleWcVal R e t c ≤ m := cycleWcVal_le
  have hwc_ht := fun hlt ↦ cycleWcVal_ht (R := R) (e := e) (t := t) (c := c) hlt
  have hwc_before_lt_t := cycleWcVal_before_lt_t hctx
  have hwc_after_gt_b := cycleWcVal_after_gt_b hctx
  obtain ⟨hε_pos, hε_gt_b, hε_lt_t, hε_mid⟩ := cycleEps_props hctx
  have hcVal_0 := cycleCVal_zero hctx
  have hcVal_strict : ∀ s < 2 * k, cycleCVal c s < cycleCVal c (s + 1) :=
    fun _ hs ↦ cycleCVal_strict hctx hs
  have hc_height := cycleC_height hctx
  have hseg_spec := cycleSeg_spec hctx
  have hseg_uniq := cycleSeg_uniq hctx
  have hxFun_range := fun j ↦ by have h := cycleXFun_range hctx j; dsimp only at h; exact h
  have hnext_adj := cycleNext_adj hctx
  have hbent_conds := cycleEdge_bent_conds hctx
  dsimp only
  obtain ⟨hs_lt, hs_lo, hs_hi⟩ := hseg_spec i
  set s := cycleSeg c i
  have hs_def : cycleSeg c i = s := rfl
  set ex := cycleEdgeCurve R hm e b t c i y
  have hbc := hbent_conds i
  dsimp only at hbc
  have hne_i := R.height_ne_of_adj (hnext_adj i)
  -- Helper: height bounds on internal vertices of arc `s` (`s < 2*k - 1`).
  have hint_ht : ∀ (j' : Fin m), s < 2 * k - 1 → (cycleCVal c) s ≤ j'.val →
    j'.val < (cycleCVal c) (s + 1) →
      (s % 2 = 0 → b + (cycleEps R e b t) < R.height (e j')) ∧ (s % 2 ≠ 0 →
        R.height (e j') < t - (cycleEps R e b t)) := by
    intro j' hs2 hlo' hhi'
    have hsr : s / 2 < k := by omega
    constructor
    · intro hev
      refine hε_gt_b j' ?_
      rcases eq_or_lt_of_le hlo' with heq | hgt'
      · have hj_eq : j' =
        ⟨(cycleCVal c) s, by simp only [cycleCVal_eq, hs_lt, ↓reduceDIte]; exact (c ⟨s,
          hs_lt⟩).isLt⟩ :=
          Fin.ext heq.symm
        rw [hj_eq, hc_height s hs_lt]; simp [hev, hbt]
      · have h1 := hdown_int ⟨s / 2, hsr⟩ j'
          (by convert hgt' using 1; simp only [cycleCVal_eq, hs_lt,
            ↓reduceDIte]; congr 2; exact Fin.ext (by dsimp; omega))
          (by convert hhi' using 1; simp only [cycleCVal_eq, show s +
            1 < 2 * k by omega, ↓reduceDIte]; congr 2
              exact Fin.ext (by dsimp; omega))
        exact h1
    · intro hodd
      refine hε_lt_t j' ?_
      rcases eq_or_lt_of_le hlo' with heq | hgt'
      · have hj_eq : j' =
        ⟨(cycleCVal c) s, by simp only [cycleCVal_eq, hs_lt, ↓reduceDIte]; exact (c ⟨s,
          hs_lt⟩).isLt⟩ :=
          Fin.ext heq.symm
        rw [hj_eq, hc_height s hs_lt]; simp [hodd, hbt]
      · have h1 := hup_int ⟨s / 2, hsr⟩ (by change s / 2 + 1 < k; omega) j'
          (by convert hgt' using 1; simp only [cycleCVal_eq, hs_lt,
            ↓reduceDIte]; congr 2; exact Fin.ext (by dsimp; omega))
          (by convert hhi' using 1; simp only [cycleCVal_eq, show s +
            1 < 2 * k by omega, ↓reduceDIte]; congr 2
              exact Fin.ext (by dsimp; omega))
        exact h1
  -- Helper: `(cycleXFun R e t c) i < (cycleXFun R e t c) ((cycleNextI hm) i)` on forward interior
  -- edges (`s < k`, `i + 1 < (cycleCVal c) (s+1)`).
  have hfwd_step : s < k → i.val + 1 < (cycleCVal c) (s + 1) →
      (cycleXFun R e t c) i < (cycleXFun R e t c) ((cycleNextI hm) i) ∧
        ((cycleCol k) s : ℝ) ≤ (cycleXFun R e t c) i ∧
          (cycleXFun R e t c) ((cycleNextI hm) i) < ((cycleCol k) s : ℝ) + 4 / 10 := by
    intro hsk hlt1
    have hnext_val : ((cycleNextI hm) i).val = i.val + 1 := Nat.mod_eq_of_lt (by
      have hle_m : (cycleCVal c) (s + 1) ≤ m := by
        by_cases h : s + 1 < 2 * k
        · simp only [cycleCVal_eq, h, ↓reduceDIte]; exact (c ⟨s + 1, h⟩).isLt.le
        · simp [cycleCVal_eq, h]
      omega)
    have hnext_seg : (cycleSeg c) ((cycleNextI hm) i) = s :=
      hseg_uniq _ s hs_lt (by rw [hnext_val]; omega)
      (by rw [hnext_val]; exact hlt1)
    have hnext_gt : (cycleCVal c) s < ((cycleNextI hm) i).val := by rw [hnext_val]; omega
    have hden : (0 : ℝ) < (((cycleCVal c) (s + 1) - (cycleCVal c) s : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (by omega)
    have hnx : (cycleXFun R e t c) ((cycleNextI hm) i) = ((cycleCol k) s : ℝ) +
        (4 / 10 : ℝ) * (((i.val + 1 - (cycleCVal c) s : ℕ) : ℝ) / (((cycleCVal c) (s +
          1) - (cycleCVal c) s : ℕ) : ℝ)) := by
      simp only [cycleXFun_eq, hnext_seg, hnext_gt.ne', hsk, ↓reduceIte]
      rw [hnext_val]
    have h1 : ((i.val + 1 - (cycleCVal c) s : ℕ) : ℝ) / (((cycleCVal c) (s +
      1) - (cycleCVal c) s : ℕ) : ℝ) < 1 :=
      (div_lt_one hden).mpr (Nat.cast_lt.mpr (by omega))
    rcases eq_or_lt_of_le hs_lo with h0 | hgt0
    · have hxi : (cycleXFun R e t c) i = ((cycleCol k) s : ℝ) := (hxFun_range i).1 h0.symm
      have hpos : 0 < ((i.val + 1 - (cycleCVal c) s : ℕ) : ℝ) / (((cycleCVal c) (s +
        1) - (cycleCVal c) s : ℕ) : ℝ) :=
        div_pos (Nat.cast_pos.mpr (by omega)) hden
      rw [hxi, hnx]; exact ⟨by linarith, le_rfl, by linarith⟩
    · have hxi : (cycleXFun R e t c) i = ((cycleCol k) s : ℝ) +
          (4 / 10 : ℝ) * (((i.val - (cycleCVal c) s : ℕ) : ℝ) / (((cycleCVal c) (s +
            1) - (cycleCVal c) s : ℕ) : ℝ)) := by
        simp only [cycleXFun_eq, s, hgt0.ne', hsk, ↓reduceIte]
      have hpos : 0 < ((i.val - (cycleCVal c) s : ℕ) : ℝ) / (((cycleCVal c) (s +
        1) - (cycleCVal c) s : ℕ) : ℝ) :=
        div_pos (Nat.cast_pos.mpr (by omega)) hden
      have hlt_q : ((i.val - (cycleCVal c) s : ℕ) : ℝ) / (((cycleCVal c) (s +
        1) - (cycleCVal c) s : ℕ) : ℝ) <
          ((i.val + 1 - (cycleCVal c) s : ℕ) : ℝ) / (((cycleCVal c) (s +
            1) - (cycleCVal c) s : ℕ) : ℝ) :=
        div_lt_div_of_pos_right (Nat.cast_lt.mpr (by omega)) hden
      rw [hxi, hnx]; exact ⟨by linarith, by linarith, by linarith⟩
  -- Helper: `(cycleXFun R e t c) ((cycleNextI hm) i) < (cycleXFun R e t c) i` on backward interior
  -- edges (`k ≤ s < 2*k - 1`, `i + 1 < (cycleCVal c)
  -- (s+1)`).
  have hbwd_step : k ≤ s → s < 2 * k - 1 → i.val + 1 < (cycleCVal c) (s + 1) →
      (cycleXFun R e t c) ((cycleNextI hm) i) < (cycleXFun R e t c) i ∧
        ((2 * k - 2 - s : ℕ) : ℝ) + 6 / 10 < (cycleXFun R e t c) ((cycleNextI hm) i) ∧
      (cycleXFun R e t c) i ≤ ((2 * k - 2 - s : ℕ) : ℝ) + 1 := by
    intro hks hs2 hlt1
    have hnext_val : ((cycleNextI hm) i).val = i.val + 1 := Nat.mod_eq_of_lt (by
      have : s + 1 < 2 * k := by omega
      have hlt_m : (cycleCVal c) (s + 1) < m := by
        simp only [cycleCVal_eq, this, ↓reduceDIte]; exact (c ⟨s + 1, this⟩).isLt
      omega)
    have hnext_seg : (cycleSeg c) ((cycleNextI hm) i) = s :=
      hseg_uniq _ s hs_lt (by rw [hnext_val]; omega)
      (by rw [hnext_val]; exact hlt1)
    have hnext_gt : (cycleCVal c) s < ((cycleNextI hm) i).val := by rw [hnext_val]; omega
    have hcol_eq : ((cycleCol k) s : ℝ) = ((2 * k - 2 - s : ℕ) : ℝ) + 1 := by
      simp only [cycleCol_eq, show ¬ s < k by omega, ↓reduceIte]
      have : 2 * k - 1 - s = (2 * k - 2 - s) + 1 := by omega
      rw [this]; push_cast; ring
    have hden : (0 : ℝ) < (((cycleCVal c) (s + 1) - (cycleCVal c) s : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (by omega)
    have hnx : (cycleXFun R e t c) ((cycleNextI hm) i) = ((2 * k - 2 - s : ℕ) : ℝ) + 1 -
        (4 / 10 : ℝ) * (((i.val + 1 - (cycleCVal c) s : ℕ) : ℝ) / (((cycleCVal c) (s +
          1) - (cycleCVal c) s : ℕ) : ℝ)) := by
      simp only [cycleXFun_eq, hnext_seg, hnext_gt.ne', show ¬ s < k by omega, hs2, ↓reduceIte,
        hcol_eq]
      rw [hnext_val]
    have h1 : ((i.val + 1 - (cycleCVal c) s : ℕ) : ℝ) / (((cycleCVal c) (s +
      1) - (cycleCVal c) s : ℕ) : ℝ) < 1 :=
      (div_lt_one hden).mpr (Nat.cast_lt.mpr (by omega))
    rcases eq_or_lt_of_le hs_lo with h0 | hgt0
    · have hxi : (cycleXFun R e t c) i = ((2 * k - 2 - s : ℕ) : ℝ) + 1 := by
        rw [(hxFun_range i).1 h0.symm, hcol_eq]
      have hpos : 0 < ((i.val + 1 - (cycleCVal c) s : ℕ) : ℝ) / (((cycleCVal c) (s +
        1) - (cycleCVal c) s : ℕ) : ℝ) :=
        div_pos (Nat.cast_pos.mpr (by omega)) hden
      rw [hxi, hnx]; exact ⟨by linarith, by linarith, le_rfl⟩
    · have hxi : (cycleXFun R e t c) i = ((2 * k - 2 - s : ℕ) : ℝ) + 1 -
          (4 / 10 : ℝ) * (((i.val - (cycleCVal c) s : ℕ) : ℝ) / (((cycleCVal c) (s +
            1) - (cycleCVal c) s : ℕ) : ℝ)) := by
        simp only [cycleXFun_eq, s, hgt0.ne', show ¬ s < k by omega, hs2, ↓reduceIte, hcol_eq]
      have hpos : 0 < ((i.val - (cycleCVal c) s : ℕ) : ℝ) / (((cycleCVal c) (s +
        1) - (cycleCVal c) s : ℕ) : ℝ) :=
        div_pos (Nat.cast_pos.mpr (by omega)) hden
      have hlt_q : ((i.val - (cycleCVal c) s : ℕ) : ℝ) / (((cycleCVal c) (s +
        1) - (cycleCVal c) s : ℕ) : ℝ) <
          ((i.val + 1 - (cycleCVal c) s : ℕ) : ℝ) / (((cycleCVal c) (s +
            1) - (cycleCVal c) s : ℕ) : ℝ) :=
        div_lt_div_of_pos_right (Nat.cast_lt.mpr (by omega)) hden
      rw [hxi, hnx]; exact ⟨by linarith, by linarith, by linarith⟩
  -- Helper: `(cycleXFun R e t c) i < ((cycleCol k) s : ℝ) + 45/100` for `s < k`, and `(2k-2-s) +
  -- 55/100 < (cycleXFun R e t c) i` for `k ≤
  -- s < 2k-1`.
  have hxi_fwd_lt : s < k →
    ((cycleCol k) s : ℝ) ≤ (cycleXFun R e t c) i ∧
      (cycleXFun R e t c) i < ((cycleCol k) s : ℝ) + 45 / 100 := fun hsk ↦ by
    rcases eq_or_lt_of_le hs_lo with h0 | hgt0
    · rw [(hxFun_range i).1 h0.symm]; exact ⟨le_rfl, by linarith⟩
    · by_cases hsk1 : s < k - 1
      · obtain ⟨hl, hr⟩ := (hxFun_range i).2.1 hgt0 hsk1
        simp only [cycleCol_eq, hsk, ↓reduceIte]; exact ⟨hl.le, by linarith⟩
      · have hsk_eq : s = k - 1 := by omega
        obtain ⟨hl, hr⟩ := (hxFun_range i).2.2.1 hgt0 hsk_eq
        simp only [cycleCol_eq, hsk, ↓reduceIte]; rw [hsk_eq]; exact ⟨hl.le, by linarith⟩
  have hxi_bwd_gt : k ≤ s → s < 2 * k - 1 →
      ((2 * k - 2 - s : ℕ) : ℝ) + 55 / 100 < (cycleXFun R e t c) i ∧
        (cycleXFun R e t c) i ≤ ((2 * k - 2 - s : ℕ) : ℝ) + 1 :=
    fun hks hs2 ↦ by
      rcases eq_or_lt_of_le hs_lo with h0 | hgt0
      · rw [(hxFun_range i).1 h0.symm, hs_def]
        simp only [cycleCol_eq, show ¬ s < k by omega, ↓reduceIte]
        have : 2 * k - 1 - s = (2 * k - 2 - s) + 1 := by omega
        rw [this]; push_cast; exact ⟨by linarith, le_rfl⟩
      · obtain ⟨hl, hr⟩ := (hxFun_range i).2.2.2.1 hgt0 hks hs2
        exact ⟨by linarith, hr.le⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Forward interior slab `s < k - 1`
    intro hsk1
    have hsk : s < k := by omega
    have hcol_s : ((cycleCol k) s : ℝ) = (s : ℝ) := by simp [cycleCol_eq, hsk]
    by_cases hlast : i.val + 1 = (cycleCVal c) (s + 1)
    · have hj_val : ((cycleNextI hm) i).val = (cycleCVal c) (s + 1) := by
        have hlt_m : (cycleCVal c) (s + 1) < m := by
          simp only [cycleCVal_eq, show s + 1 < 2 * k by omega, ↓reduceDIte]; exact (c ⟨s +
            1, by omega⟩).isLt
        rw [cycleNextI_val]; rw [hlast, Nat.mod_eq_of_lt hlt_m]
      have hj_seg : (cycleSeg c) ((cycleNextI hm) i) = s + 1 := hseg_uniq _ (s + 1) (by omega)
        (by rw [hj_val]) (by rw [hj_val]; exact hcVal_strict (s + 1) (by omega))
      have hxj : (cycleXFun R e t c) ((cycleNextI hm) i) = (s : ℝ) + 1 := by
        rw [(hxFun_range ((cycleNextI hm) i)).1 (by rw [hj_seg, hj_val]), hj_seg]
        simp only [cycleCol_eq, show s + 1 < k by omega, ↓reduceIte]; push_cast; ring
      have hxi_b := hxi_fwd_lt hsk; rw [hcol_s] at hxi_b
      have hex_eq : ex = if s % 2 = 0 then
          oneBendCurve ((s : ℝ) + 1) b ((s : ℝ) + 45 / 100) (b +
            (cycleEps R e b t)) ((cycleXFun R e t c) i) (R.height (e i)) y
        else
          oneBendCurve ((cycleXFun R e t c) i) (R.height (e i)) ((s : ℝ) +
            45 / 100) (t - (cycleEps R e b t)) ((s : ℝ) +
            1) t y := by
        dsimp only [ex]; rw [cycleEdgeCurve_eq]
        simp only [hs_def, hlast, hsk, and_self, ↓reduceIte, hcol_s, hxj]
      by_cases hev : s % 2 = 0
      · obtain ⟨hj_b, hi_gt⟩ := (hbc.1 ⟨hlast, by omega⟩).1 hev
        have hlo' : b < y := by
          rw [ReebGraph.lo_eq_min, hj_b, min_eq_right (by linarith)] at hlo; exact hlo
        have hhi' : y < R.height (e i) := by
          rw [ReebGraph.hi_eq_max, hj_b, max_eq_left (by linarith)] at hhi; exact hhi
        simp only [hev, ↓reduceIte] at hex_eq
        have hbounds : (s : ℝ) < ex ∧ ex < (s : ℝ) + 1 := by
          rcases lt_trichotomy y (b + (cycleEps R e b t)) with hy | rfl | hy
          · rw [hex_eq]
            have hb := (oneBendCurve_mem_lower (x₁ := (s : ℝ) + 1) (xm := (s : ℝ) + 45 / 100)
              (x₂ := cycleXFun R e t c i) (y₂ := R.height (e i))
              (by linarith) hlo' hy).2 (by linarith)
            exact ⟨by linarith, hb.2⟩
          · rw [hex_eq, oneBendCurve_mid (by linarith)]; exact ⟨by linarith, by linarith⟩
          · rw [hex_eq]
            have hb := (oneBendCurve_mem_upper (x₁ := (s : ℝ) + 1) (y₁ := b) hi_gt hy hhi').2
              hxi_b.2
            exact ⟨by linarith, by linarith⟩
        refine ⟨hbounds.1, hbounds.2, fun h ↦ by omega, fun _ ↦ ⟨fun _ ↦ ⟨?_, ?_, ?_⟩,
          fun h ↦ absurd hev h⟩⟩
        · intro hy; rw [hex_eq]; exact (oneBendCurve_mem_upper hi_gt hy hhi').2 hxi_b.2
        · intro hy; subst hy; rw [hex_eq, oneBendCurve_mid (by linarith)]
        · intro hy; rw [hex_eq]; rw [oneBendCurve_of_le hy.le, linearInterp_eq]
          have hsub : b + (cycleEps R e b t) - b = (cycleEps R e b t) := by ring
          rw [hsub]; ring
      · obtain ⟨hj_t, hi_lt⟩ := (hbc.1 ⟨hlast, by omega⟩).2 hev
        have hlo' : R.height (e i) < y := by
          rw [ReebGraph.lo_eq_min, hj_t, min_eq_left (by linarith)] at hlo; exact hlo
        have hhi' : y < t := by
          rw [ReebGraph.hi_eq_max, hj_t, max_eq_right (by linarith)] at hhi; exact hhi
        simp only [hev, ↓reduceIte] at hex_eq
        have hbounds : (s : ℝ) < ex ∧ ex < (s : ℝ) + 1 := by
          rcases lt_trichotomy y (t - (cycleEps R e b t)) with hy | rfl | hy
          · rw [hex_eq]
            have hb := (oneBendCurve_mem_lower (x₂ := (s : ℝ) + 1) (y₂ := t) hi_lt hlo' hy).1
              hxi_b.2
            exact ⟨by linarith, by linarith⟩
          · rw [hex_eq, oneBendCurve_mid hi_lt]; exact ⟨by linarith, by linarith⟩
          · rw [hex_eq]
            have hb := (oneBendCurve_mem_upper (x₁ := cycleXFun R e t c i) (y₁ := R.height (e i))
              (xm := (s : ℝ) + 45 / 100) (x₂ := (s : ℝ) + 1)
              (by linarith) hy hhi').1 (by linarith)
            exact ⟨by linarith, hb.2⟩
        refine ⟨hbounds.1, hbounds.2, fun h ↦ by omega, fun _ ↦ ⟨fun h ↦ absurd h hev, fun _ ↦ ⟨?_,
          ?_, ?_⟩⟩⟩
        · intro hy; rw [hex_eq]; exact (oneBendCurve_mem_lower hi_lt hlo' hy).1 hxi_b.2
        · intro hy; subst hy; rw [hex_eq, oneBendCurve_mid hi_lt]
        · intro hy; rw [hex_eq]; rw [oneBendCurve_of_gt hy, linearInterp_eq]
          have hsub : t - (t - (cycleEps R e b t)) = (cycleEps R e b t) := by ring
          rw [hsub]; have : y - (t - (cycleEps R e b t)) = (cycleEps R e b t) - (t - y) := by ring
          rw [this]; field_simp [hε_pos.ne']; ring
    · have hlt1 : i.val + 1 < (cycleCVal c) (s + 1) := by omega
      obtain ⟨hx_lt, hxi_lo, hxj_hi⟩ := hfwd_step hsk hlt1
      rw [hcol_s] at hxi_lo hxj_hi
      have hex_eq : ex = linearInterp ((cycleXFun R e t c) i) (R.height (e i))
          ((cycleXFun R e t c) ((cycleNextI hm) i)) (R.height (e ((cycleNextI hm) i))) y := by
        dsimp only [ex]; rw [cycleEdgeCurve_eq]
        simp only [hs_def, hlast, false_and, show s ≠ 2 * k - 1 by omega, ↓reduceIte]
      have hb := linearInterp_strict_between hx_lt hne_i hlo hhi
      rw [← hex_eq] at hb
      have hnext_val : ((cycleNextI hm) i).val = i.val + 1 := Nat.mod_eq_of_lt (by
        have : s + 1 < 2 * k := by omega
        have hlt_m : (cycleCVal c) (s + 1) < m := by
          simp only [cycleCVal_eq, this, ↓reduceDIte]; exact (c ⟨s + 1, this⟩).isLt
        omega)
      refine ⟨by linarith, by linarith, fun _ ↦ ⟨hb.1, hb.2, fun hev ↦ ?_, fun hodd ↦ ?_⟩,
        fun h ↦ absurd h hlast⟩
      · have h1 := (hint_ht i (by omega) hs_lo hs_hi).1 hev
        have h2 := (hint_ht ((cycleNextI hm) i) (by omega) (by rw [hnext_val]; omega)
          (by rw [hnext_val]; exact hlt1)).1 hev
        simp only [ReebGraph.lo_eq_min] at hlo; exact lt_trans (lt_min h1 h2) hlo
      · have h1 := (hint_ht i (by omega) hs_lo hs_hi).2 hodd
        have h2 := (hint_ht ((cycleNextI hm) i) (by omega) (by rw [hnext_val]; omega)
          (by rw [hnext_val]; exact hlt1)).2 hodd
        simp only [ReebGraph.hi_eq_max] at hhi; exact lt_trans hhi (max_lt h1 h2)
  · -- (2) Right cap `s = k - 1`
    intro hsk_eq
    have hsk : s < k := by omega
    have hcol_s : ((cycleCol k) s : ℝ) = ((k - 1 : ℕ) : ℝ) := by
      simp only [cycleCol_eq, hsk, ↓reduceIte]; rw [hsk_eq]
    by_cases hlast : i.val + 1 = (cycleCVal c) (s + 1)
    · have hj_val : ((cycleNextI hm) i).val = (cycleCVal c) (s + 1) := by
        have hlt_m : (cycleCVal c) (s + 1) < m := by
          simp only [cycleCVal_eq, show s + 1 < 2 * k by omega, ↓reduceDIte]; exact (c ⟨s +
            1, by omega⟩).isLt
        rw [cycleNextI_val]; rw [hlast, Nat.mod_eq_of_lt hlt_m]
      have hj_seg : (cycleSeg c) ((cycleNextI hm) i) = s + 1 := hseg_uniq _ (s + 1) (by omega)
        (by rw [hj_val]) (by rw [hj_val]; exact hcVal_strict (s + 1) (by omega))
      have hxj : (cycleXFun R e t c) ((cycleNextI hm) i) = ((k - 1 : ℕ) : ℝ) := by
        rw [(hxFun_range ((cycleNextI hm) i)).1 (by rw [hj_seg, hj_val]), hj_seg]
        simp only [cycleCol_eq, show ¬ s + 1 < k by omega, ↓reduceIte]
        congr 1; omega
      have hxi_b := hxi_fwd_lt hsk; rw [hcol_s] at hxi_b
      have hex_eq : ex = if s % 2 = 0 then
          oneBendCurve ((k - 1 : ℕ) : ℝ) b (((k - 1 : ℕ) : ℝ) + 45 / 100) (b + (cycleEps R e b t))
            ((cycleXFun R e t c) i) (R.height (e i)) y
        else
          oneBendCurve ((cycleXFun R e t c) i) (R.height (e i)) (((k - 1 : ℕ) : ℝ) +
            45 / 100) (t - (cycleEps R e b t))
            ((k - 1 : ℕ) : ℝ) t y := by
        dsimp only [ex]; rw [cycleEdgeCurve_eq]
        simp only [hs_def, hlast, hsk, and_self, ↓reduceIte, hcol_s, hxj]
      by_cases hev : s % 2 = 0
      · obtain ⟨hj_b, hi_gt⟩ := (hbc.1 ⟨hlast, by omega⟩).1 hev
        have hlo' : b < y := by
          rw [ReebGraph.lo_eq_min, hj_b, min_eq_right (by linarith)] at hlo; exact hlo
        have hhi' : y < R.height (e i) := by
          rw [ReebGraph.hi_eq_max, hj_b, max_eq_left (by linarith)] at hhi; exact hhi
        simp only [hev, ↓reduceIte] at hex_eq
        have hbounds : ((k - 1 : ℕ) : ℝ) < ex ∧ ex ≤ ((k - 1 : ℕ) : ℝ) + 45 / 100 := by
          rcases lt_trichotomy y (b + (cycleEps R e b t)) with hy | rfl | hy
          · rw [hex_eq]
            have hb := (oneBendCurve_mem_lower (x₁ := ((k - 1 : ℕ) : ℝ))
              (xm := ((k - 1 : ℕ) : ℝ) + 45 / 100) (x₂ := cycleXFun R e t c i)
              (y₂ := R.height (e i)) (by linarith) hlo' hy).1 (by linarith)
            exact ⟨hb.1, hb.2.le⟩
          · rw [hex_eq, oneBendCurve_mid (by linarith)]; exact ⟨by linarith, le_rfl⟩
          · rw [hex_eq]
            have hb := (oneBendCurve_mem_upper (x₁ := ((k - 1 : ℕ) : ℝ)) (y₁ := b) hi_gt hy hhi').2
              hxi_b.2
            exact ⟨by linarith, hb.2.le⟩
        refine ⟨hbounds.1, hbounds.2, fun h ↦ by omega, fun _ ↦
          ⟨fun _ hy ↦ by rw [hex_eq]; exact (oneBendCurve_mem_upper hi_gt hy hhi').2 hxi_b.2,
           fun h _ ↦ absurd hev h⟩⟩
      · obtain ⟨hj_t, hi_lt⟩ := (hbc.1 ⟨hlast, by omega⟩).2 hev
        have hlo' : R.height (e i) < y := by
          rw [ReebGraph.lo_eq_min, hj_t, min_eq_left (by linarith)] at hlo; exact hlo
        have hhi' : y < t := by
          rw [ReebGraph.hi_eq_max, hj_t, max_eq_right (by linarith)] at hhi; exact hhi
        simp only [hev, ↓reduceIte] at hex_eq
        have hbounds : ((k - 1 : ℕ) : ℝ) < ex ∧ ex ≤ ((k - 1 : ℕ) : ℝ) + 45 / 100 := by
          rcases lt_trichotomy y (t - (cycleEps R e b t)) with hy | rfl | hy
          · rw [hex_eq]
            have hb := (oneBendCurve_mem_lower (x₂ := ((k - 1 : ℕ) : ℝ)) (y₂ := t) hi_lt hlo' hy).1
              hxi_b.2
            exact ⟨by linarith, hb.2.le⟩
          · rw [hex_eq, oneBendCurve_mid hi_lt]; exact ⟨by linarith, le_rfl⟩
          · rw [hex_eq]
            have hb := (oneBendCurve_mem_upper (x₁ := cycleXFun R e t c i) (y₁ := R.height (e i))
              (xm := ((k - 1 : ℕ) : ℝ) + 45 / 100) (x₂ := ((k - 1 : ℕ) : ℝ))
              (by linarith) hy hhi').2 (by linarith)
            exact ⟨hb.1, hb.2.le⟩
        refine ⟨hbounds.1, hbounds.2, fun h ↦ by omega, fun _ ↦
          ⟨fun h _ ↦ absurd h hev,
           fun _ hy ↦ by rw [hex_eq]; exact (oneBendCurve_mem_lower hi_lt hlo' hy).1 hxi_b.2⟩⟩
    · have hlt1 : i.val + 1 < (cycleCVal c) (s + 1) := by omega
      obtain ⟨hx_lt, hxi_lo, hxj_hi⟩ := hfwd_step hsk hlt1
      rw [hcol_s] at hxi_lo hxj_hi
      have hex_eq : ex = linearInterp ((cycleXFun R e t c) i) (R.height (e i))
          ((cycleXFun R e t c) ((cycleNextI hm) i)) (R.height (e ((cycleNextI hm) i))) y := by
        dsimp only [ex]; rw [cycleEdgeCurve_eq]
        simp only [hs_def, hlast, false_and, show s ≠ 2 * k - 1 by omega, ↓reduceIte]
      have hb := linearInterp_strict_between hx_lt hne_i hlo hhi
      rw [← hex_eq] at hb
      have hnext_val : ((cycleNextI hm) i).val = i.val + 1 := Nat.mod_eq_of_lt (by
        have : s + 1 < 2 * k := by omega
        have hlt_m : (cycleCVal c) (s + 1) < m := by
          simp only [cycleCVal_eq, this, ↓reduceDIte]; exact (c ⟨s + 1, this⟩).isLt
        omega)
      refine ⟨by linarith, by linarith, fun _ ↦ ⟨hb.1, hb.2, fun hev ↦ ?_, fun hodd ↦ ?_⟩,
        fun h ↦ absurd h hlast⟩
      · have h1 := (hint_ht i (by omega) hs_lo hs_hi).1 hev
        have h2 := (hint_ht ((cycleNextI hm) i) (by omega) (by rw [hnext_val]; omega)
          (by rw [hnext_val]; exact hlt1)).1 hev
        simp only [ReebGraph.lo_eq_min] at hlo; exact lt_trans (lt_min h1 h2) hlo
      · have h1 := (hint_ht i (by omega) hs_lo hs_hi).2 hodd
        have h2 := (hint_ht ((cycleNextI hm) i) (by omega) (by rw [hnext_val]; omega)
          (by rw [hnext_val]; exact hlt1)).2 hodd
        simp only [ReebGraph.hi_eq_max] at hhi; exact lt_trans hhi (max_lt h1 h2)
  · -- (3) Backward interior slab `k ≤ s < 2*k - 1`
    intro hks hs2
    set c_s : ℕ := 2 * k - 2 - s
    have hnotk : ¬ s < k := by omega
    by_cases hlast : i.val + 1 = (cycleCVal c) (s + 1)
    · have hj_val : ((cycleNextI hm) i).val = (cycleCVal c) (s + 1) := by
        have hlt_m : (cycleCVal c) (s + 1) < m := by
          simp only [cycleCVal_eq, show s + 1 < 2 * k by omega, ↓reduceDIte]; exact (c ⟨s +
            1, by omega⟩).isLt
        rw [cycleNextI_val]; rw [hlast, Nat.mod_eq_of_lt hlt_m]
      have hj_seg : (cycleSeg c) ((cycleNextI hm) i) = s + 1 := hseg_uniq _ (s + 1) (by omega)
        (by rw [hj_val]) (by rw [hj_val]; exact hcVal_strict (s + 1) (by omega))
      have hxj : (cycleXFun R e t c) ((cycleNextI hm) i) = (c_s : ℝ) := by
        rw [(hxFun_range ((cycleNextI hm) i)).1 (by rw [hj_seg, hj_val]), hj_seg]
        simp only [cycleCol_eq, show ¬ s + 1 < k by omega, ↓reduceIte]
        congr 1; dsimp [c_s]; omega
      have hxi_b := hxi_bwd_gt hks hs2
      have hex_eq : ex = if s % 2 = 0 then
          oneBendCurve (c_s : ℝ) b ((c_s : ℝ) + 55 / 100) (b +
            (cycleEps R e b t)) ((cycleXFun R e t c) i) (R.height (e i)) y
        else
          oneBendCurve ((cycleXFun R e t c) i) (R.height (e i)) ((c_s : ℝ) +
            55 / 100) (t - (cycleEps R e b t)) (c_s : ℝ) t y := by
        dsimp only [ex]; rw [cycleEdgeCurve_eq]
        simp only [hs_def, hlast, hnotk, hs2, and_false, and_self, ↓reduceIte, hxj, c_s]
      by_cases hev : s % 2 = 0
      · obtain ⟨hj_b, hi_gt⟩ := (hbc.1 ⟨hlast, hs2⟩).1 hev
        have hlo' : b < y := by
          rw [ReebGraph.lo_eq_min, hj_b, min_eq_right (by linarith)] at hlo; exact hlo
        have hhi' : y < R.height (e i) := by
          rw [ReebGraph.hi_eq_max, hj_b, max_eq_left (by linarith)] at hhi; exact hhi
        simp only [hev, ↓reduceIte] at hex_eq
        have hbounds : (c_s : ℝ) < ex ∧ ex < (c_s : ℝ) + 1 := by
          rcases lt_trichotomy y (b + (cycleEps R e b t)) with hy | rfl | hy
          · rw [hex_eq]
            have hb := (oneBendCurve_mem_lower (x₁ := (c_s : ℝ)) (xm := (c_s : ℝ) + 55 / 100)
              (x₂ := cycleXFun R e t c i) (y₂ := R.height (e i))
              (by linarith) hlo' hy).1 (by linarith)
            exact ⟨hb.1, by linarith⟩
          · rw [hex_eq, oneBendCurve_mid (by linarith)]; exact ⟨by linarith, by linarith⟩
          · rw [hex_eq]
            have hb := (oneBendCurve_mem_upper (x₁ := (c_s : ℝ)) (y₁ := b) hi_gt hy hhi').1 hxi_b.1
            exact ⟨by linarith, by linarith⟩
        refine ⟨hbounds.1, hbounds.2, fun h ↦ by omega, fun _ ↦ ⟨fun _ ↦ ⟨?_, ?_, ?_⟩,
          fun h ↦ absurd hev h⟩⟩
        · intro hy; rw [hex_eq]; exact (oneBendCurve_mem_upper hi_gt hy hhi').1 hxi_b.1
        · intro hy; subst hy; rw [hex_eq, oneBendCurve_mid (by linarith)]
        · intro hy; rw [hex_eq]; rw [oneBendCurve_of_le hy.le, linearInterp_eq]
          have hsub : b + (cycleEps R e b t) - b = (cycleEps R e b t) := by ring
          rw [hsub]; ring
      · obtain ⟨hj_t, hi_lt⟩ := (hbc.1 ⟨hlast, hs2⟩).2 hev
        have hlo' : R.height (e i) < y := by
          rw [ReebGraph.lo_eq_min, hj_t, min_eq_left (by linarith)] at hlo; exact hlo
        have hhi' : y < t := by
          rw [ReebGraph.hi_eq_max, hj_t, max_eq_right (by linarith)] at hhi; exact hhi
        simp only [hev, ↓reduceIte] at hex_eq
        have hbounds : (c_s : ℝ) < ex ∧ ex < (c_s : ℝ) + 1 := by
          rcases lt_trichotomy y (t - (cycleEps R e b t)) with hy | rfl | hy
          · rw [hex_eq]
            have hb := (oneBendCurve_mem_lower (x₂ := (c_s : ℝ)) (y₂ := t) hi_lt hlo' hy).2 hxi_b.1
            exact ⟨by linarith, by linarith⟩
          · rw [hex_eq, oneBendCurve_mid hi_lt]; exact ⟨by linarith, by linarith⟩
          · rw [hex_eq]
            have hb := (oneBendCurve_mem_upper (x₁ := cycleXFun R e t c i) (y₁ := R.height (e i))
              (xm := (c_s : ℝ) + 55 / 100) (x₂ := (c_s : ℝ))
              (by linarith) hy hhi').2 (by linarith)
            exact ⟨hb.1, by linarith⟩
        refine ⟨hbounds.1, hbounds.2, fun h ↦ by omega, fun _ ↦ ⟨fun h ↦ absurd h hev, fun _ ↦ ⟨?_,
          ?_, ?_⟩⟩⟩
        · intro hy; rw [hex_eq]; exact (oneBendCurve_mem_lower hi_lt hlo' hy).2 hxi_b.1
        · intro hy; subst hy; rw [hex_eq, oneBendCurve_mid hi_lt]
        · intro hy; rw [hex_eq]; rw [oneBendCurve_of_gt hy, linearInterp_eq]
          have hsub : t - (t - (cycleEps R e b t)) = (cycleEps R e b t) := by ring
          rw [hsub]; have : y - (t - (cycleEps R e b t)) = (cycleEps R e b t) - (t - y) := by ring
          rw [this]; field_simp [hε_pos.ne']; ring
    · have hlt1 : i.val + 1 < (cycleCVal c) (s + 1) := by omega
      obtain ⟨hx_lt, hxj_lo, hxi_hi⟩ := hbwd_step hks hs2 hlt1
      have hex_eq : ex = linearInterp ((cycleXFun R e t c) i) (R.height (e i))
          ((cycleXFun R e t c) ((cycleNextI hm) i)) (R.height (e ((cycleNextI hm) i))) y := by
        dsimp only [ex]; rw [cycleEdgeCurve_eq]
        simp only [hs_def, hlast, false_and, show s ≠ 2 * k - 1 by omega, ↓reduceIte]
      have hb := (linearInterp_between_unsorted hne_i hlo hhi).2 hx_lt
      rw [← hex_eq] at hb
      have hnext_val : ((cycleNextI hm) i).val = i.val + 1 := Nat.mod_eq_of_lt (by
        have : s + 1 < 2 * k := by omega
        have hlt_m : (cycleCVal c) (s + 1) < m := by
          simp only [cycleCVal_eq, this, ↓reduceDIte]; exact (c ⟨s + 1, this⟩).isLt
        omega)
      refine ⟨by linarith, by linarith, fun _ ↦ ⟨hb.1, hb.2, fun hev ↦ ?_, fun hodd ↦ ?_⟩,
        fun h ↦ absurd h hlast⟩
      · have h1 := (hint_ht i hs2 hs_lo hs_hi).1 hev
        have h2 := (hint_ht ((cycleNextI hm) i) hs2 (by rw [hnext_val]; omega)
          (by rw [hnext_val]; exact hlt1)).1 hev
        simp only [ReebGraph.lo_eq_min] at hlo; exact lt_trans (lt_min h1 h2) hlo
      · have h1 := (hint_ht i hs2 hs_lo hs_hi).2 hodd
        have h2 := (hint_ht ((cycleNextI hm) i) hs2 (by rw [hnext_val]; omega)
          (by rw [hnext_val]; exact hlt1)).2 hodd
        simp only [ReebGraph.hi_eq_max] at hhi; exact lt_trans hhi (max_lt h1 h2)
  · -- (4) Left cap `s = 2 * k - 1`
    exact cycleEdgeCurve_zone_leftCap hctx i hlo hhi

end

end Papers.arxiv_2504_21329

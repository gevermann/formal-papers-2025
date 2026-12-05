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

public import Papers.arxiv_2504_21329.CyclesDrawingZone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# General Cycle Reeb Graphs: Theorem `thm:cycle-drawing` (Section 5.2)

This module completes the formalization of Section 5.2 of *Drawing Reeb Graphs*
(`main.tex:842-866, 1018-1070`), proving Theorem `thm:cycle-drawing`: every cycle Reeb graph `R`
with top-down iteration number `k = topDownIterationNumber R hC` admits a Reeb drawing with exact
crossing count `k - 1`.

## Main results

* `exists_cycle_drawing`: Theorem `thm:cycle-drawing` (`main.tex:863-866`).
* `exists_nondegenerate_cycle_k2`: concrete non-vacuity witness (`C_4` bowtie with `k = 2` and a
  1-crossing drawing).
-/

open Set

namespace Papers.arxiv_2504_21329

public section

/-- Integer floor uniqueness for open unit intervals `(n, n + 1)`. -/
private theorem nat_floor_eq_of_mem_Ioo {n₁ n₂ : ℕ} {x : ℝ}
    (h1l : (n₁ : ℝ) < x) (h1r : x < (n₁ : ℝ) + 1)
    (h2l : (n₂ : ℝ) < x) (h2r : x < (n₂ : ℝ) + 1) : n₁ = n₂ := by
  have h1 : n₁ < n₂ + 1 := by
    exact_mod_cast (by push_cast; linarith : (n₁ : ℝ) < ((n₂ + 1 : ℕ) : ℝ))
  have h2 : n₂ < n₁ + 1 := by
    exact_mod_cast (by push_cast; linarith : (n₂ : ℝ) < ((n₁ + 1 : ℕ) : ℝ))
  omega

/-- Strict `x`-monotonicity along internal vertices of a forward arc (`seg < k`). -/
private theorem cycleXFun_fwd_mono {V : Type*} {R : ReebGraph V} {m k : ℕ} {e : Fin m ≃ V}
    {b t : ℝ} {c : Fin (2 * k) → Fin m} (hctx : CycleDrawHyp R e b t c)
    (a₁ a₂ : Fin m) (hseg : cycleSeg c a₁ = cycleSeg c a₂) (hsk : cycleSeg c a₁ < k)
    (hlt : a₁.val < a₂.val) :
    cycleXFun R e t c a₁ < cycleXFun R e t c a₂ := by
  have hxFun_range := fun j ↦ by have h := cycleXFun_range hctx j; dsimp only at h; exact h
  obtain ⟨_, hs_lo1, _⟩ := cycleSeg_spec hctx a₁
  obtain ⟨_, _, hs_hi2⟩ := cycleSeg_spec hctx a₂
  rw [← hseg] at hs_hi2
  set s := cycleSeg c a₁ with hs_def
  have hden : (0 : ℝ) < ((cycleCVal c (s + 1) - cycleCVal c s : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (by omega)
  have hgt2 : cycleCVal c s < a₂.val := by omega
  have hx2 : cycleXFun R e t c a₂ = (cycleCol k s : ℝ) +
      (4 / 10 : ℝ) * (((a₂.val - cycleCVal c s : ℕ) : ℝ) /
        ((cycleCVal c (s + 1) - cycleCVal c s : ℕ) : ℝ)) := by
    simp only [cycleXFun_eq, ← hseg, hgt2.ne', hsk, ↓reduceIte]
  rcases eq_or_lt_of_le hs_lo1 with h0 | hgt1
  · rw [(hxFun_range a₁).1 h0.symm, hx2]
    have hpos : 0 < ((a₂.val - cycleCVal c s : ℕ) : ℝ) /
        ((cycleCVal c (s + 1) - cycleCVal c s : ℕ) : ℝ) :=
      div_pos (Nat.cast_pos.mpr (by omega)) hden
    linarith
  · have hx1 : cycleXFun R e t c a₁ = (cycleCol k s : ℝ) +
        (4 / 10 : ℝ) * (((a₁.val - cycleCVal c s : ℕ) : ℝ) /
          ((cycleCVal c (s + 1) - cycleCVal c s : ℕ) : ℝ)) := by
      simp only [cycleXFun_eq, ← hs_def, hgt1.ne', hsk, ↓reduceIte]
    rw [hx1, hx2]
    have hlt_q : ((a₁.val - cycleCVal c s : ℕ) : ℝ) /
        ((cycleCVal c (s + 1) - cycleCVal c s : ℕ) : ℝ) <
        ((a₂.val - cycleCVal c s : ℕ) : ℝ) /
        ((cycleCVal c (s + 1) - cycleCVal c s : ℕ) : ℝ) :=
      div_lt_div_of_pos_right (Nat.cast_lt.mpr (by omega)) hden
    linarith

/-- Strict `x`-antitonicity along internal vertices of a backward arc (`k ≤ seg < 2k - 1`). -/
private theorem cycleXFun_bwd_anti {V : Type*} {R : ReebGraph V} {m k : ℕ} {e : Fin m ≃ V}
    {b t : ℝ} {c : Fin (2 * k) → Fin m} (hctx : CycleDrawHyp R e b t c)
    (a₁ a₂ : Fin m) (hseg : cycleSeg c a₁ = cycleSeg c a₂)
    (hks : k ≤ cycleSeg c a₁) (hs2 : cycleSeg c a₁ < 2 * k - 1) (hlt : a₁.val < a₂.val) :
    cycleXFun R e t c a₂ < cycleXFun R e t c a₁ := by
  have hxFun_range := fun j ↦ by have h := cycleXFun_range hctx j; dsimp only at h; exact h
  obtain ⟨_, hs_lo1, _⟩ := cycleSeg_spec hctx a₁
  obtain ⟨_, _, hs_hi2⟩ := cycleSeg_spec hctx a₂
  rw [← hseg] at hs_hi2
  set s := cycleSeg c a₁ with hs_def
  have hden : (0 : ℝ) < ((cycleCVal c (s + 1) - cycleCVal c s : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (by omega)
  have hgt2 : cycleCVal c s < a₂.val := by omega
  have hx2 : cycleXFun R e t c a₂ = (cycleCol k s : ℝ) -
      (4 / 10 : ℝ) * (((a₂.val - cycleCVal c s : ℕ) : ℝ) /
        ((cycleCVal c (s + 1) - cycleCVal c s : ℕ) : ℝ)) := by
    simp only [cycleXFun_eq, ← hseg, hgt2.ne', show ¬ s < k by omega, hs2, ↓reduceIte]
  rcases eq_or_lt_of_le hs_lo1 with h0 | hgt1
  · rw [(hxFun_range a₁).1 h0.symm, hx2]
    have hpos : 0 < ((a₂.val - cycleCVal c s : ℕ) : ℝ) /
        ((cycleCVal c (s + 1) - cycleCVal c s : ℕ) : ℝ) :=
      div_pos (Nat.cast_pos.mpr (by omega)) hden
    linarith
  · have hx1 : cycleXFun R e t c a₁ = (cycleCol k s : ℝ) -
        (4 / 10 : ℝ) * (((a₁.val - cycleCVal c s : ℕ) : ℝ) /
          ((cycleCVal c (s + 1) - cycleCVal c s : ℕ) : ℝ)) := by
      simp only [cycleXFun_eq, ← hs_def, hgt1.ne', show ¬ s < k by omega, hs2, ↓reduceIte]
    rw [hx1, hx2]
    have hlt_q : ((a₁.val - cycleCVal c s : ℕ) : ℝ) /
        ((cycleCVal c (s + 1) - cycleCVal c s : ℕ) : ℝ) <
        ((a₂.val - cycleCVal c s : ℕ) : ℝ) /
        ((cycleCVal c (s + 1) - cycleCVal c s : ℕ) : ℝ) :=
      div_lt_div_of_pos_right (Nat.cast_lt.mpr (by omega)) hden
    linarith

/-- Strict antitonicity of `cycleXFun` along the left cap when `cycleWcVal = m`. -/
private theorem cycleXFun_left_anti_eq {V : Type*} {R : ReebGraph V} {m k : ℕ} {e : Fin m ≃ V}
    {b t : ℝ} {c : Fin (2 * k) → Fin m} (hctx : CycleDrawHyp R e b t c)
    (hwm : cycleWcVal R e t c = m) (a₁ a₂ : Fin m)
    (ha1 : cycleSeg c a₁ = 2 * k - 1) (ha2 : cycleSeg c a₂ = 2 * k - 1) (hlt : a₁.val < a₂.val) :
    cycleXFun R e t c a₂ < cycleXFun R e t c a₁ := by
  have hk_pos := hctx.hk_pos
  have hwc_gt := cycleWcVal_gt hctx
  have hseg_spec := cycleSeg_spec hctx
  have hxFun_range := fun j' ↦ by have h := cycleXFun_range hctx j'; dsimp only at h; exact h
  have hden : (0 : ℝ) < ((m - cycleCVal c (2 * k - 1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (by omega)
  have ha1_lo : cycleCVal c (2 * k - 1) ≤ a₁.val := ha1 ▸ (hseg_spec a₁).2.1
  have ha2_gt : cycleCVal c (2 * k - 1) < a₂.val := by omega
  have hx2 : cycleXFun R e t c a₂ = -((4 / 10 : ℝ) *
      (((a₂.val - cycleCVal c (2 * k - 1) : ℕ) : ℝ) /
        ((m - cycleCVal c (2 * k - 1) : ℕ) : ℝ))) := by
    simp only [cycleXFun_eq, ha2, ha2_gt.ne', show ¬ 2 * k - 1 < k by omega,
      show ¬ 2 * k - 1 < 2 * k - 1 by omega, hwm, ↓reduceIte]
  rcases eq_or_lt_of_le ha1_lo with h0 | hgt1
  · have hx1 : cycleXFun R e t c a₁ = 0 := by
      rw [(hxFun_range a₁).1 (ha1.symm ▸ h0.symm), ha1]
      simp [cycleCol_eq, show ¬ 2 * k - 1 < k by omega]
    rw [hx1, hx2]
    have hpos : 0 < ((a₂.val - cycleCVal c (2 * k - 1) : ℕ) : ℝ) /
        ((m - cycleCVal c (2 * k - 1) : ℕ) : ℝ) :=
      div_pos (Nat.cast_pos.mpr (by omega)) hden
    linarith
  · have hx1 : cycleXFun R e t c a₁ = -((4 / 10 : ℝ) *
        (((a₁.val - cycleCVal c (2 * k - 1) : ℕ) : ℝ) /
          ((m - cycleCVal c (2 * k - 1) : ℕ) : ℝ))) := by
      simp only [cycleXFun_eq, ha1, hgt1.ne', show ¬ 2 * k - 1 < k by omega,
        show ¬ 2 * k - 1 < 2 * k - 1 by omega, hwm, ↓reduceIte]
    rw [hx1, hx2]
    have hlt_q : ((a₁.val - cycleCVal c (2 * k - 1) : ℕ) : ℝ) /
        ((m - cycleCVal c (2 * k - 1) : ℕ) : ℝ) <
        ((a₂.val - cycleCVal c (2 * k - 1) : ℕ) : ℝ) /
        ((m - cycleCVal c (2 * k - 1) : ℕ) : ℝ) :=
      div_lt_div_of_pos_right (Nat.cast_lt.mpr (by omega)) hden
    linarith

/-- Strict antitonicity of `cycleXFun` along `W₁` of the left cap when `cycleWcVal < m`. -/
private theorem cycleXFun_left_W1_anti {V : Type*} {R : ReebGraph V} {m k : ℕ} {e : Fin m ≃ V}
    {b t : ℝ} {c : Fin (2 * k) → Fin m} (hctx : CycleDrawHyp R e b t c)
    (hwm : cycleWcVal R e t c < m) (a₁ a₂ : Fin m)
    (ha1 : cycleSeg c a₁ = 2 * k - 1) (ha2 : cycleSeg c a₂ = 2 * k - 1)
    (hgt1 : cycleCVal c (2 * k - 1) < a₁.val) (hlt12 : a₁.val < a₂.val)
    (hlt2 : a₂.val < cycleWcVal R e t c) :
    cycleXFun R e t c a₂ < cycleXFun R e t c a₁ := by
  have hk_pos := hctx.hk_pos
  have hden : (0 : ℝ) < ((cycleWcVal R e t c - cycleCVal c (2 * k - 1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (by omega)
  have hx1 : cycleXFun R e t c a₁ = -(11 / 10 : ℝ) - (8 / 10 : ℝ) *
      (((a₁.val - cycleCVal c (2 * k - 1) : ℕ) : ℝ) /
        ((cycleWcVal R e t c - cycleCVal c (2 * k - 1) : ℕ) : ℝ)) := by
    simp only [cycleXFun_eq, ha1, hgt1.ne', show ¬ 2 * k - 1 < k by omega,
      show ¬ 2 * k - 1 < 2 * k - 1 by omega, hwm.ne,
      show a₁.val < cycleWcVal R e t c by omega, ↓reduceIte]
  have hx2 : cycleXFun R e t c a₂ = -(11 / 10 : ℝ) - (8 / 10 : ℝ) *
      (((a₂.val - cycleCVal c (2 * k - 1) : ℕ) : ℝ) /
        ((cycleWcVal R e t c - cycleCVal c (2 * k - 1) : ℕ) : ℝ)) := by
    simp only [cycleXFun_eq, ha2, show a₂.val ≠ cycleCVal c (2 * k - 1) by omega,
      show ¬ 2 * k - 1 < k by omega, show ¬ 2 * k - 1 < 2 * k - 1 by omega,
      hwm.ne, hlt2, ↓reduceIte]
  rw [hx1, hx2]
  have hlt_q : ((a₁.val - cycleCVal c (2 * k - 1) : ℕ) : ℝ) /
      ((cycleWcVal R e t c - cycleCVal c (2 * k - 1) : ℕ) : ℝ) <
      ((a₂.val - cycleCVal c (2 * k - 1) : ℕ) : ℝ) /
      ((cycleWcVal R e t c - cycleCVal c (2 * k - 1) : ℕ) : ℝ) :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr (by omega)) hden
  linarith

/-- Strict monotonicity of `cycleXFun` along `W₂` of the left cap when `cycleWcVal < m`. -/
private theorem cycleXFun_left_W2_mono {V : Type*} {R : ReebGraph V} {m k : ℕ} {e : Fin m ≃ V}
    {b t : ℝ} {c : Fin (2 * k) → Fin m} (hctx : CycleDrawHyp R e b t c)
    (hwm : cycleWcVal R e t c < m) (a₁ a₂ : Fin m)
    (ha1 : cycleSeg c a₁ = 2 * k - 1) (ha2 : cycleSeg c a₂ = 2 * k - 1)
    (hge1 : cycleWcVal R e t c ≤ a₁.val) (hlt12 : a₁.val < a₂.val) :
    cycleXFun R e t c a₁ < cycleXFun R e t c a₂ := by
  have hk_pos := hctx.hk_pos
  have hwc_gt := cycleWcVal_gt hctx
  have hxFun_range := fun j' ↦ by have h := cycleXFun_range hctx j'; dsimp only at h; exact h
  have hden : (0 : ℝ) < ((m - cycleWcVal R e t c : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (by omega)
  have hx2 : cycleXFun R e t c a₂ = -1 +
      (((a₂.val - cycleWcVal R e t c : ℕ) : ℝ) / ((m - cycleWcVal R e t c : ℕ) : ℝ)) := by
    simp only [cycleXFun_eq, ha2, show a₂.val ≠ cycleCVal c (2 * k - 1) by omega,
      show ¬ 2 * k - 1 < k by omega, show ¬ 2 * k - 1 < 2 * k - 1 by omega,
      hwm.ne, show ¬ a₂.val < cycleWcVal R e t c by omega,
      show a₂.val ≠ cycleWcVal R e t c by omega, ↓reduceIte]
  rcases eq_or_lt_of_le hge1 with heq | hgt1
  · have hx1 : cycleXFun R e t c a₁ = -1 :=
      (((hxFun_range a₁).2.2.2.2 (by rw [ha1]; omega) ha1).2 hwm).2.1 heq.symm
    rw [hx1, hx2]
    have hpos : 0 < ((a₂.val - cycleWcVal R e t c : ℕ) : ℝ) /
        ((m - cycleWcVal R e t c : ℕ) : ℝ) :=
      div_pos (Nat.cast_pos.mpr (by omega)) hden
    linarith
  · have hx1 : cycleXFun R e t c a₁ = -1 +
        (((a₁.val - cycleWcVal R e t c : ℕ) : ℝ) / ((m - cycleWcVal R e t c : ℕ) : ℝ)) := by
      simp only [cycleXFun_eq, ha1, show a₁.val ≠ cycleCVal c (2 * k - 1) by omega,
        show ¬ 2 * k - 1 < k by omega, show ¬ 2 * k - 1 < 2 * k - 1 by omega,
        hwm.ne, show ¬ a₁.val < cycleWcVal R e t c by omega,
        show a₁.val ≠ cycleWcVal R e t c by omega, ↓reduceIte]
    rw [hx1, hx2]
    have hlt_q : ((a₁.val - cycleWcVal R e t c : ℕ) : ℝ) / ((m - cycleWcVal R e t c : ℕ) : ℝ) <
        ((a₂.val - cycleWcVal R e t c : ℕ) : ℝ) / ((m - cycleWcVal R e t c : ℕ) : ℝ) :=
      div_lt_div_of_pos_right (Nat.cast_lt.mpr (by omega)) hden
    linarith

/-- Vertex-avoidance on the left cap (`seg i = 2k - 1`, `seg j = 2k - 1`). -/
private theorem cycleEdgeCurve_avoid_left {V : Type*} {R : ReebGraph V} {m k : ℕ} {e : Fin m ≃ V}
    {b t : ℝ} {c : Fin (2 * k) → Fin m} (hctx : CycleDrawHyp R e b t c)
    (i j : Fin m)
    (hlo : R.lo (e i) (e (cycleNextI hctx.hm i)) < R.height (e j))
    (hhi : R.height (e j) < R.hi (e i) (e (cycleNextI hctx.hm i)))
    (hi4 : cycleSeg c i = 2 * k - 1) (hj4 : cycleSeg c j = 2 * k - 1)
    (hj_gt : b + cycleEps R e b t < R.height (e j))
    (hj_lt : R.height (e j) < t - cycleEps R e b t)
    (hj_not_crit : cycleCVal c (cycleSeg c j) < j.val)
    (hj_ne_wc : j.val ≠ cycleWcVal R e t c)
    (hEq : cycleEdgeCurve R hctx.hm e b t c i (R.height (e j)) = cycleXFun R e t c j) :
    False := by
  have hm := hctx.hm; have hk_pos := hctx.hk_pos
  have hwc_gt := cycleWcVal_gt hctx
  have hwc_le : cycleWcVal R e t c ≤ m := cycleWcVal_le
  have hseg_spec := cycleSeg_spec hctx
  have hseg_uniq := cycleSeg_uniq hctx
  have hxFun_range := fun j' ↦ by have h := cycleXFun_range hctx j'; dsimp only at h; exact h
  have hsi_lo : cycleCVal c (2 * k - 1) ≤ i.val := hi4 ▸ (hseg_spec i).2.1
  have hnext_left : i.val + 1 < m →
      ((cycleNextI hm) i).val = i.val + 1 ∧ cycleSeg c ((cycleNextI hm) i) = 2 * k - 1 := by
    intro hlt_m
    have hnv : ((cycleNextI hm) i).val = i.val + 1 := Nat.mod_eq_of_lt hlt_m
    refine ⟨hnv, hseg_uniq _ (2 * k - 1) (by omega) (by rw [hnv]; omega) ?_⟩
    rw [hnv]; simp only [cycleCVal_eq, show ¬ (2 * k - 1) + 1 < 2 * k by omega, ↓reduceDIte]
    exact hlt_m
  obtain ⟨_, hL1, hL2⟩ := (cycleEdgeCurve_zone hctx i hlo hhi).2.2.2 hi4
  rcases eq_or_lt_of_le hwc_le with hwm | hwm
  · have hx_anti := cycleXFun_left_anti_eq hctx hwm
    by_cases hlm : i.val + 1 = m
    · have hb := (hL1 hwm).2 hlm hj_lt
      clear hL1 hL2
      rw [hEq] at hb
      have hj_le : j.val ≤ i.val := Nat.le_of_lt_succ (lt_of_lt_of_eq j.isLt hlm.symm)
      rcases eq_or_lt_of_le hj_le with heq | hlt
      · have : j = i := Fin.ext heq; rw [this] at hb; exact lt_irrefl _ hb.2
      · exact lt_asymm hb.2 (hx_anti j i hj4 hi4 hlt)
    · have hlt_m := lt_of_le_of_ne i.isLt hlm
      obtain ⟨h1, h2, _⟩ := (hL1 hwm).1 hlt_m
      clear hL1 hL2
      rw [hEq] at h1 h2
      obtain ⟨hnv, hns⟩ := hnext_left hlt_m
      rcases lt_trichotomy j.val i.val with hlt | heq | hgt
      · exact lt_asymm h2 (hx_anti j i hj4 hi4 hlt)
      · have : j = i := Fin.ext heq; rw [this] at h2; exact lt_irrefl _ h2
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq2 | hlt2
        · have : j = (cycleNextI hm) i := Fin.ext (by rw [hnv]; exact heq2.symm)
          rw [this] at h1; exact lt_irrefl _ h1
        · exact lt_asymm h1 (hx_anti ((cycleNextI hm) i) j hns hj4 (by rw [hnv]; exact hlt2))
  · clear hL1
    have hrj2 := ((hxFun_range j).2.2.2.2 hj_not_crit hj4).2 hwm
    have hW1_anti := cycleXFun_left_W1_anti hctx hwm
    have hW2_mono := cycleXFun_left_W2_mono hctx hwm
    have hj_gt_c : cycleCVal c (2 * k - 1) < j.val := hj4 ▸ hj_not_crit
    obtain ⟨hL2a, hL2b, hL2c, hL2d⟩ := hL2 hwm
    clear hL2
    by_cases hfirst : i.val = cycleCVal c (2 * k - 1)
    · have hb := (hL2a hfirst).2.2 hj_gt
      clear hL2a hL2b hL2c hL2d
      rcases lt_or_gt_of_ne hj_ne_wc with hjw | hjw
      · have hjx := hrj2.1 hjw
        rcases eq_or_lt_of_le (show i.val + 1 ≤ cycleWcVal R e t c by omega) with heq | hlt
        · rw [hEq] at hb; linarith only [(hb.1 heq).1, hjx.2]
        · obtain ⟨h1, h2⟩ := hb.2 hlt; rw [hEq] at h1 h2
          obtain ⟨hnv, hns⟩ := hnext_left (lt_trans hlt hwm)
          rcases eq_or_lt_of_le (show i.val + 1 ≤ j.val by omega) with heq2 | hlt2
          · have : j = (cycleNextI hm) i := Fin.ext (by rw [hnv]; exact heq2.symm)
            rw [this] at h1; exact lt_irrefl _ h1
          · exact lt_asymm h1 (hW1_anti ((cycleNextI hm) i) j hns hj4
              (by rw [hnv, hfirst]; exact Nat.lt_succ_self _) (by rw [hnv]; exact hlt2) hjw)
      · have hjx := hrj2.2.2 hjw
        rcases eq_or_lt_of_le (show i.val + 1 ≤ cycleWcVal R e t c by omega) with heq | hlt
        · rw [hEq] at hb; linarith only [(hb.1 heq).2, hjx.1]
        · rw [hEq] at hb; linarith only [(hb.2 hlt).2, hjx.1]
    · have hi_gt_c : cycleCVal c (2 * k - 1) < i.val := lt_of_le_of_ne hsi_lo (Ne.symm hfirst)
      by_cases hmidW1 : i.val + 1 < cycleWcVal R e t c
      · obtain ⟨h1, h2, _⟩ := hL2b hi_gt_c hmidW1
        clear hL2a hL2b hL2c hL2d
        rw [hEq] at h1 h2
        obtain ⟨hnv, hns⟩ := hnext_left (lt_trans hmidW1 hwm)
        rcases lt_or_gt_of_ne hj_ne_wc with hjw | hjw
        · rcases lt_trichotomy j.val i.val with hlt | heq | hgt
          · exact lt_asymm h2 (hW1_anti j i hj4 hi4 hj_gt_c hlt
              (lt_trans (Nat.lt_succ_self _) hmidW1))
          · have : j = i := Fin.ext heq; rw [this] at h2; exact lt_irrefl _ h2
          · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq2 | hlt2
            · have : j = (cycleNextI hm) i := Fin.ext (by rw [hnv]; exact heq2.symm)
              rw [this] at h1; exact lt_irrefl _ h1
            · exact lt_asymm h1 (hW1_anti ((cycleNextI hm) i) j hns hj4
                (by rw [hnv]; exact lt_trans hi_gt_c (Nat.lt_succ_self _))
                (by rw [hnv]; exact hlt2) hjw)
        · have hxi_hi := (((hxFun_range i).2.2.2.2 (hi4.symm ▸ hi_gt_c) hi4).2 hwm).1
            (lt_trans (Nat.lt_succ_self _) hmidW1)
          linarith only [h2, hxi_hi.2, (hrj2.2.2 hjw).1]
      · by_cases hlastW1 : i.val + 1 = cycleWcVal R e t c
        · obtain ⟨h1, h2⟩ := (hL2c hi_gt_c hlastW1).1 hj_lt
          clear hL2a hL2b hL2c hL2d
          rw [hEq] at h1 h2
          rcases lt_or_gt_of_ne hj_ne_wc with hjw | hjw
          · have hj_le : j.val ≤ i.val :=
              Nat.le_of_lt_succ (by rw [← hlastW1] at hjw; exact hjw)
            rcases eq_or_lt_of_le hj_le with heq | hlt
            · have : j = i := Fin.ext heq; rw [this] at h2; exact lt_irrefl _ h2
            · exact lt_asymm h2 (hW1_anti j i hj4 hi4 hj_gt_c hlt (hlastW1 ▸ Nat.lt_succ_self _))
          · have hxi_hi := (((hxFun_range i).2.2.2.2 (hi4.symm ▸ hi_gt_c) hi4).2 hwm).1
              (hlastW1 ▸ Nat.lt_succ_self _)
            linarith only [h2, hxi_hi.2, (hrj2.2.2 hjw).1]
        · have hi_ge_wc : cycleWcVal R e t c ≤ i.val := by
            clear hL2a hL2b hL2c hL2d hrj2; omega
          obtain ⟨_, hW2a, hW2b⟩ := hL2d hi_ge_wc
          clear hL2a hL2b hL2c hL2d
          rcases lt_or_gt_of_ne hj_ne_wc with hjw | hjw
          · have hjx := (hrj2.1 hjw).2
            have hxi_ge : -1 ≤ cycleXFun R e t c i := by
              have hri := ((hxFun_range i).2.2.2.2 (hi4.symm ▸ hi_gt_c) hi4).2 hwm
              rcases eq_or_lt_of_le hi_ge_wc with heq | hgt'
              · linarith only [hri.2.1 heq.symm]
              · linarith only [(hri.2.2 hgt').1]
            by_cases hlm : i.val + 1 = m
            · have h1 := (hW2b hlm).1; rw [hEq] at h1; linarith only [h1, hxi_ge, hjx]
            · have h1 := (hW2a (lt_of_le_of_ne i.isLt hlm)).1; rw [hEq] at h1
              linarith only [h1, hxi_ge, hjx]
          · by_cases hlm : i.val + 1 = m
            · obtain ⟨h1, _⟩ := hW2b hlm; rw [hEq] at h1
              have hj_le : j.val ≤ i.val := Nat.le_of_lt_succ (lt_of_lt_of_eq j.isLt hlm.symm)
              rcases eq_or_lt_of_le hj_le with heq | hlt
              · have : j = i := Fin.ext heq; rw [this] at h1; exact lt_irrefl _ h1
              · exact lt_asymm h1 (hW2_mono j i hj4 hi4 hjw.le hlt)
            · have hlt_m := lt_of_le_of_ne i.isLt hlm
              obtain ⟨h1, h2⟩ := hW2a hlt_m; rw [hEq] at h1 h2
              obtain ⟨hnv, hns⟩ := hnext_left hlt_m
              rcases lt_trichotomy j.val i.val with hlt | heq | hgt
              · exact lt_asymm h1 (hW2_mono j i hj4 hi4 hjw.le hlt)
              · have : j = i := Fin.ext heq; rw [this] at h1; exact lt_irrefl _ h1
              · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq2 | hlt2
                · have : j = (cycleNextI hm) i := Fin.ext (by rw [hnv]; exact heq2.symm)
                  rw [this] at h2; exact lt_irrefl _ h2
                · exact lt_asymm h2 (hW2_mono ((cycleNextI hm) i) j hns hj4
                    (by rw [hnv]; exact le_trans hi_ge_wc (Nat.le_succ _))
                    (by rw [hnv]; exact hlt2))

/-- Vertex-avoidance property for `cycleEdgeCurve`: no edge curve passes through a non-endpoint
vertex at its height. -/
private theorem cycleEdgeCurve_avoid {V : Type*} {R : ReebGraph V} {m k : ℕ} {e : Fin m ≃ V}
    {b t : ℝ} {c : Fin (2 * k) → Fin m} (hctx : CycleDrawHyp R e b t c)
    (i j : Fin m)
    (hlo : R.lo (e i) (e (cycleNextI hctx.hm i)) < R.height (e j))
    (hhi : R.height (e j) < R.hi (e i) (e (cycleNextI hctx.hm i))) :
    cycleEdgeCurve R hctx.hm e b t c i (R.height (e j)) ≠ cycleXFun R e t c j := by
  have hm := hctx.hm; have hk_pos := hctx.hk_pos; have hbt := hctx.hbt
  have hbt_bounds := hctx.hbt_bounds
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
  have hxFun_range := fun j' ↦ by have h := cycleXFun_range hctx j'; dsimp only at h; exact h
  have hnext_adj := cycleNext_adj hctx
  have hxFun_fwd_mono := cycleXFun_fwd_mono hctx
  have hxFun_bwd_anti := cycleXFun_bwd_anti hctx
  have hfloor_eq := fun n₁ n₂ x h1l h1r h2l h2r ↦
    nat_floor_eq_of_mem_Ioo (n₁ := n₁) (n₂ := n₂) (x := x) h1l h1r h2l h2r
  intro hEq
  -- Since `lo < h(e j) < hi`, we have `b < h(e j) < t`, hence `b + ε < h(e j) < t - ε`!!
  have hj_gt : b + (cycleEps R e b t) < R.height (e j) := hε_gt_b j (by
    have h1 := (hbt_bounds (e i)).1; have h2 := (hbt_bounds (e ((cycleNextI hm) i))).1
    simp only [ReebGraph.lo_eq_min] at hlo; linarith [le_min h1 h2])
  have hj_lt : R.height (e j) < t - (cycleEps R e b t) := hε_lt_t j (by
    have h1 := (hbt_bounds (e i)).2; have h2 := (hbt_bounds (e ((cycleNextI hm) i))).2
    simp only [ReebGraph.hi_eq_max] at hhi; linarith [max_le h1 h2])
  -- Also `j` CANNOT be critical (`j.val ≠ cVal (seg j)`) AND CANNOT be `wcVal` (since all of
  -- those have height `b` or `t`)!
  have hj_not_crit : (cycleCVal c) ((cycleSeg c) j) < j.val := by
    obtain ⟨hsj_lt, hsj_lo, _⟩ := hseg_spec j
    refine lt_of_le_of_ne hsj_lo fun heq ↦ ?_
    have hj_eq : j = ⟨(cycleCVal c) ((cycleSeg c) j), by simp [cycleCVal_eq, hsj_lt]⟩ :=
      Fin.ext heq.symm
    rw [hj_eq, hc_height ((cycleSeg c) j) hsj_lt] at hj_gt hj_lt
    split_ifs at hj_gt hj_lt <;> linarith
  have hj_ne_wc : j.val ≠ (cycleWcVal R e t c) := by
    intro heq
    have hwm : (cycleWcVal R e t c) < m := heq ▸ j.isLt
    have : j = ⟨(cycleWcVal R e t c), hwm⟩ := Fin.ext heq
    rw [this, hwc_ht hwm] at hj_lt; linarith
  -- Now compare the open `x`-range of `edgeCurveK i (R.height (e j))` (at `b + ε < y < t - ε`)
  -- against `xFun j`!
  have hloc := (cycleEdgeCurve_zone hctx) i hlo hhi
  have hrj := hxFun_range j
  obtain ⟨hsi_lt, hsi_lo, hsi_hi⟩ := hseg_spec i
  obtain ⟨hsj_lt, hsj_lo, hsj_hi⟩ := hseg_spec j
  -- Classify `xFun j` (non-critical, `≠ wcVal`):
  have hj_zone :
      ((cycleSeg c) j < k - 1 ∧ ((cycleSeg c) j : ℝ) < (cycleXFun R e t c) j ∧
        (cycleXFun R e t c) j < ((cycleSeg c) j : ℝ) + 4 / 10) ∨
      ((cycleSeg c) j = k - 1 ∧ ((k - 1 : ℕ) : ℝ) < (cycleXFun R e t c) j ∧
        (cycleXFun R e t c) j < ((k - 1 : ℕ) : ℝ) + 4 / 10) ∨
      (k ≤ (cycleSeg c) j ∧ (cycleSeg c) j < 2 * k - 1 ∧
        ((2 * k - 2 - (cycleSeg c) j : ℕ) : ℝ) + 6 / 10 < (cycleXFun R e t c) j ∧
        (cycleXFun R e t c) j < ((2 * k - 2 - (cycleSeg c) j : ℕ) : ℝ) + 1) ∨
      ((cycleSeg c) j = 2 * k - 1 ∧ (cycleXFun R e t c) j < 0) := by
    by_cases h1 : (cycleSeg c) j < k - 1
    · exact Or.inl ⟨h1, hrj.2.1 hj_not_crit h1⟩
    · by_cases h2 : (cycleSeg c) j = k - 1
      · exact Or.inr (Or.inl ⟨h2, hrj.2.2.1 hj_not_crit h2⟩)
      · by_cases h3 : (cycleSeg c) j < 2 * k - 1
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, h3, hrj.2.2.2.1 hj_not_crit (by omega) h3⟩))
        · have h4 : (cycleSeg c) j = 2 * k - 1 := by omega
          refine Or.inr (Or.inr (Or.inr ⟨h4, ?_⟩))
          rcases eq_or_lt_of_le hwc_le with hwm | hwm
          · exact ((hrj.2.2.2.2 hj_not_crit h4).1 hwm).2
          · have h := (hrj.2.2.2.2 hj_not_crit h4).2 hwm
            rcases lt_or_gt_of_ne hj_ne_wc with hlt' | hgt'
            · linarith [(h.1 hlt').2]
            · exact (h.2.2 hgt').2
  -- Helper: at `b + ε < y < t - ε`, classify `edgeCurveK i y`!
  by_cases hi1 : (cycleSeg c) i < k - 1
  · obtain ⟨_, _, hmid, hlast⟩ := hloc.1 hi1
    have hi_upper : ((cycleSeg c) i : ℝ) < (cycleXFun R e t c) j ∧
      (cycleXFun R e t c) j < ((cycleSeg c) i : ℝ) + 45 / 100 ∧
        (i.val + 1 < (cycleCVal c) ((cycleSeg c) i + 1) →
          (cycleXFun R e t c) i < (cycleXFun R e t c) j ∧
            (cycleXFun R e t c) j < (cycleXFun R e t c) ((cycleNextI hm) i)) ∧
        (i.val + 1 = (cycleCVal c) ((cycleSeg c) i + 1) →
          (cycleXFun R e t c) i < (cycleXFun R e t c) j) := by
      rw [← hEq]
      by_cases hl : i.val + 1 = (cycleCVal c) ((cycleSeg c) i + 1)
      · have hb : (cycleXFun R e t c) i < (cycleEdgeCurve R hm e b t c) i (R.height (e j)) ∧
            (cycleEdgeCurve R hm e b t c) i (R.height (e j)) < ((cycleSeg c) i : ℝ) + 45 / 100 := by
          by_cases hev : (cycleSeg c) i % 2 = 0
          · exact ((hlast hl).1 hev).1 hj_gt
          · exact ((hlast hl).2 hev).1 hj_lt
        have hxi_lo : ((cycleSeg c) i : ℝ) ≤ (cycleXFun R e t c) i := by
          rcases eq_or_lt_of_le hsi_lo with h0 | hgt0
          · rw [(hxFun_range i).1 h0.symm]; simp [cycleCol_eq, show (cycleSeg c) i < k by omega]
          · exact ((hxFun_range i).2.1 hgt0 hi1).1.le
        exact ⟨by linarith, hb.2, fun h ↦ by omega, fun _ ↦ hb.1⟩
      · obtain ⟨hl', hr', _, _⟩ := hmid (by omega)
        have hxi_lo : ((cycleSeg c) i : ℝ) ≤ (cycleXFun R e t c) i := by
          rcases eq_or_lt_of_le hsi_lo with h0 | hgt0
          · rw [(hxFun_range i).1 h0.symm]; simp [cycleCol_eq, show (cycleSeg c) i < k by omega]
          · exact ((hxFun_range i).2.1 hgt0 hi1).1.le
        have hnext_val : ((cycleNextI hm) i).val = i.val + 1 := Nat.mod_eq_of_lt (by
          have : (cycleSeg c) i + 1 < 2 * k := by omega
          have hlt_m : (cycleCVal c) ((cycleSeg c) i + 1) < m := by
            simp [cycleCVal_eq, this]
          omega)
        have hnext_seg : (cycleSeg c) ((cycleNextI hm) i) = (cycleSeg c) i :=
          hseg_uniq _ ((cycleSeg c) i) hsi_lt
          (by rw [hnext_val]; omega) (by rw [hnext_val]; omega)
        have hnx_hi : (cycleXFun R e t c) ((cycleNextI hm) i) < ((cycleSeg c) i : ℝ) + 4 / 10 := by
          have h := ((hxFun_range ((cycleNextI hm) i)).2.1 (by rw [hnext_seg, hnext_val]; omega)
            (by rw [hnext_seg]; exact hi1)).2
          rw [hnext_seg] at h; exact h
        exact ⟨by linarith, by linarith, fun _ ↦ ⟨hl', hr'⟩, fun h ↦ absurd h hl⟩
    rcases hj_zone with ⟨hj1, hjl, hjr⟩ | ⟨hj1, hjl, hjr⟩ | ⟨hj1, hj2, hjl, hjr⟩ | ⟨hj1, hjr⟩
    · have hs_eq : (cycleSeg c) i = (cycleSeg c) j :=
      hfloor_eq ((cycleSeg c) i) ((cycleSeg c) j) ((cycleXFun R e t c) j) hi_upper.1 (by linarith)
        hjl (by linarith)
      by_cases hl : i.val + 1 = (cycleCVal c) ((cycleSeg c) i + 1)
      · have hj_le : j.val ≤ i.val := by rw [← hs_eq] at hsj_hi; omega
        rcases eq_or_lt_of_le hj_le with heq | hlt
        · have : j = i := Fin.ext heq; rw [this] at hi_upper; linarith [hi_upper.2.2.2 hl]
        · linarith [hi_upper.2.2.2 hl, hxFun_fwd_mono j i hs_eq.symm (by omega) hlt]
      · obtain ⟨h1, h2⟩ := hi_upper.2.2.1 (by omega)
        have hnext_val : ((cycleNextI hm) i).val = i.val + 1 := Nat.mod_eq_of_lt (by
          have : (cycleSeg c) i + 1 < 2 * k := by omega
          have hlt_m : (cycleCVal c) ((cycleSeg c) i + 1) < m := by
            simp [cycleCVal_eq, this]
          omega)
        have hnext_seg : (cycleSeg c) ((cycleNextI hm) i) = (cycleSeg c) i :=
          hseg_uniq _ ((cycleSeg c) i) hsi_lt
          (by rw [hnext_val]; omega) (by rw [hnext_val]; omega)
        rcases lt_trichotomy j.val i.val with hlt | heq | hgt
        · linarith [hxFun_fwd_mono j i hs_eq.symm (by omega) hlt]
        · have : j = i := Fin.ext heq; rw [this] at h1; linarith
        · rcases eq_or_lt_of_le (show i.val + 1 ≤ j.val by omega) with heq2 | hlt2
          · have : j = (cycleNextI hm) i := Fin.ext (by rw [hnext_val]; exact heq2.symm)
            rw [this] at h2; linarith
          · linarith [hxFun_fwd_mono ((cycleNextI hm) i) j (hnext_seg.trans hs_eq)
              (by rw [hnext_seg]; omega) (by rw [hnext_val]; exact hlt2)]
    · have := hfloor_eq ((cycleSeg c) i) (k -
      1) ((cycleXFun R e t c) j) hi_upper.1 (by linarith) hjl (by linarith); omega
    · have := hfloor_eq ((cycleSeg c) i) (2 * k - 2 -
      (cycleSeg c) j) ((cycleXFun R e t c) j) hi_upper.1 (by linarith)
        (by linarith) (by linarith)
      rw [this] at hi_upper; linarith
    · linarith [Nat.cast_nonneg (α := ℝ) ((cycleSeg c) i)]
  · by_cases hi2 : (cycleSeg c) i = k - 1
    · obtain ⟨hl_cap, hr_cap, hmid, hlast⟩ := hloc.2.1 hi2
      rcases hj_zone with ⟨hj1, hjl, hjr⟩ | ⟨hj1, hjl, hjr⟩ | ⟨hj1, hj2, hjl, hjr⟩ | ⟨hj1, hjr⟩
      · have := hfloor_eq (k -
        1) ((cycleSeg c) j) ((cycleXFun R e t c) j) (hEq ▸ hl_cap) (by rw [← hEq]; linarith) hjl
          (by linarith); omega
      · have hs_eq : (cycleSeg c) i = (cycleSeg c) j := hi2.trans hj1.symm
        by_cases hl : i.val + 1 = (cycleCVal c) ((cycleSeg c) i + 1)
        · have hxi_lt : (cycleXFun R e t c) i < (cycleXFun R e t c) j := by
            rw [← hEq]
            by_cases hev : (cycleSeg c) i % 2 = 0
            · exact ((hlast hl).1 hev hj_gt).1
            · exact ((hlast hl).2 hev hj_lt).1
          have hj_le : j.val ≤ i.val := by rw [← hs_eq] at hsj_hi; omega
          rcases eq_or_lt_of_le hj_le with heq | hlt
          · have : j = i := Fin.ext heq; rw [this] at hxi_lt; linarith
          · linarith [hxFun_fwd_mono j i hs_eq.symm (by omega) hlt]
        · obtain ⟨h1, h2, _, _⟩ := hmid (by omega)
          rw [hEq] at h1 h2
          have hnext_val : ((cycleNextI hm) i).val = i.val + 1 := Nat.mod_eq_of_lt (by
            have : (cycleSeg c) i + 1 < 2 * k := by omega
            have hlt_m : (cycleCVal c) ((cycleSeg c) i + 1) < m := by
              simp [cycleCVal_eq, this]
            omega)
          have hnext_seg : (cycleSeg c) ((cycleNextI hm) i) = (cycleSeg c) i :=
            hseg_uniq _ ((cycleSeg c) i) hsi_lt
            (by rw [hnext_val]; omega) (by rw [hnext_val]; omega)
          rcases lt_trichotomy j.val i.val with hlt | heq | hgt
          · linarith [hxFun_fwd_mono j i hs_eq.symm (by omega) hlt]
          · have : j = i := Fin.ext heq; rw [this] at h1; linarith
          · rcases eq_or_lt_of_le (show i.val + 1 ≤ j.val by omega) with heq2 | hlt2
            · have : j = (cycleNextI hm) i := Fin.ext (by rw [hnext_val]; exact heq2.symm)
              rw [this] at h2; linarith
            · linarith [hxFun_fwd_mono ((cycleNextI hm) i) j (hnext_seg.trans hs_eq)
                (by rw [hnext_seg]; omega) (by rw [hnext_val]; exact hlt2)]
      · have := hfloor_eq (k - 1) (2 * k - 2 -
        (cycleSeg c) j) ((cycleXFun R e t c) j) (hEq ▸ hl_cap)
          (by rw [← hEq]; linarith) (by linarith) (by linarith); omega
      · linarith [hEq ▸ hl_cap, Nat.cast_nonneg (α := ℝ) (k - 1)]
    · by_cases hi3 : (cycleSeg c) i < 2 * k - 1
      · obtain ⟨hl_s, hr_s, hmid, hlast⟩ := hloc.2.2.1 (by omega) hi3
        set c_i : ℕ := 2 * k - 2 - (cycleSeg c) i
        have hi_lower : (c_i : ℝ) + 55 / 100 < (cycleXFun R e t c) j ∧
          (cycleXFun R e t c) j < (c_i : ℝ) + 1 ∧
            (i.val + 1 < (cycleCVal c) ((cycleSeg c) i + 1) →
              (cycleXFun R e t c) ((cycleNextI hm) i) < (cycleXFun R e t c) j ∧
                (cycleXFun R e t c) j < (cycleXFun R e t c) i) ∧
            (i.val + 1 = (cycleCVal c) ((cycleSeg c) i + 1) →
              (cycleXFun R e t c) j < (cycleXFun R e t c) i) := by
          rw [← hEq]
          by_cases hl : i.val + 1 = (cycleCVal c) ((cycleSeg c) i + 1)
          · have hb : (c_i : ℝ) + 55 / 100 < (cycleEdgeCurve R hm e b t c) i (R.height (e j)) ∧
                (cycleEdgeCurve R hm e b t c) i (R.height (e j)) < (cycleXFun R e t c) i := by
              by_cases hev : (cycleSeg c) i % 2 = 0
              · exact ((hlast hl).1 hev).1 hj_gt
              · exact ((hlast hl).2 hev).1 hj_lt
            exact ⟨hb.1, hr_s, fun h ↦ by omega, fun _ ↦ hb.2⟩
          · obtain ⟨hl', hr', _, _⟩ := hmid (by omega)
            have hnext_val : ((cycleNextI hm) i).val = i.val + 1 := Nat.mod_eq_of_lt (by
              have : (cycleSeg c) i + 1 < 2 * k := by omega
              have hlt_m : (cycleCVal c) ((cycleSeg c) i + 1) < m := by
                simp [cycleCVal_eq, this]
              omega)
            have hnext_seg : (cycleSeg c) ((cycleNextI hm) i) = (cycleSeg c) i :=
              hseg_uniq _ ((cycleSeg c) i) hsi_lt
              (by rw [hnext_val]; omega) (by rw [hnext_val]; omega)
            have hnx_lo : (c_i : ℝ) + 6 / 10 < (cycleXFun R e t c) ((cycleNextI hm) i) := by
              have h := ((hxFun_range ((cycleNextI hm) i)).2.2.2.1
                (by rw [hnext_seg, hnext_val]; omega)
                (by rw [hnext_seg]; omega) (by rw [hnext_seg]; exact hi3)).1
              rw [hnext_seg] at h; exact h
            exact ⟨by linarith, hr_s, fun _ ↦ ⟨hl', hr'⟩, fun h ↦ absurd h hl⟩
        clear hloc hmid hlast
        rcases hj_zone with ⟨hj1, hjl, hjr⟩ | ⟨hj1, hjl, hjr⟩ | ⟨hj1, hj2, hjl, hjr⟩ | ⟨hj1, hjr⟩
        · have := hfloor_eq c_i ((cycleSeg c) j) ((cycleXFun R e t c) j)
            (by linarith) hi_lower.2.1 hjl (by linarith)
          rw [this] at hi_lower; linarith
        · have := hfloor_eq c_i (k - 1) ((cycleXFun R e t c) j)
            (by linarith) hi_lower.2.1 hjl (by linarith)
          omega
        · have hc_eq := hfloor_eq c_i (2 * k - 2 - (cycleSeg c) j) ((cycleXFun R e t c) j)
            (by linarith) hi_lower.2.1 (by linarith) (by linarith)
          have hs_eq : (cycleSeg c) i = (cycleSeg c) j := by dsimp [c_i] at hc_eq; omega
          by_cases hl : i.val + 1 = (cycleCVal c) ((cycleSeg c) i + 1)
          · have hj_le : j.val ≤ i.val := by rw [← hs_eq] at hsj_hi; omega
            rcases eq_or_lt_of_le hj_le with heq | hlt
            · have : j = i := Fin.ext heq; rw [this] at hi_lower; linarith [hi_lower.2.2.2 hl]
            · linarith [hi_lower.2.2.2 hl, hxFun_bwd_anti j i hs_eq.symm (by omega) (by omega) hlt]
          · obtain ⟨h1, h2⟩ := hi_lower.2.2.1 (by omega)
            have hnext_val : ((cycleNextI hm) i).val = i.val + 1 := Nat.mod_eq_of_lt (by
              have : (cycleSeg c) i + 1 < 2 * k := by omega
              have hlt_m : (cycleCVal c) ((cycleSeg c) i + 1) < m := by
                simp [cycleCVal_eq, this]
              omega)
            have hnext_seg : (cycleSeg c) ((cycleNextI hm) i) = (cycleSeg c) i :=
              hseg_uniq _ ((cycleSeg c) i) hsi_lt
              (by rw [hnext_val]; omega) (by rw [hnext_val]; omega)
            rcases lt_trichotomy j.val i.val with hlt | heq | hgt
            · linarith [hxFun_bwd_anti j i hs_eq.symm (by omega) (by omega) hlt]
            · have : j = i := Fin.ext heq; rw [this] at h2; linarith
            · rcases eq_or_lt_of_le (show i.val + 1 ≤ j.val by omega) with heq2 | hlt2
              · have : j = (cycleNextI hm) i := Fin.ext (by rw [hnext_val]; exact heq2.symm)
                rw [this] at h1; linarith
              · linarith [hxFun_bwd_anti ((cycleNextI hm) i) j (hnext_seg.trans hs_eq)
                  (by rw [hnext_seg]; omega) (by rw [hnext_seg]; exact hi3)
                  (by rw [hnext_val]; exact hlt2)]
        · linarith [Nat.cast_nonneg (α := ℝ) c_i]
      · -- Left cap `seg i = 2 * k - 1`
        have hi4 : (cycleSeg c) i = 2 * k - 1 := by omega
        have hneg := (hloc.2.2.2 hi4).1
        clear hloc
        rcases hj_zone with ⟨hj1, hjl, _⟩ | ⟨hj1, hjl, _⟩ | ⟨hj1, hj2, hjl, _⟩ | ⟨hj4, _⟩
        · linarith [hEq ▸ hneg, Nat.cast_nonneg (α := ℝ) ((cycleSeg c) j)]
        · linarith [hEq ▸ hneg, Nat.cast_nonneg (α := ℝ) (k - 1)]
        · linarith [hEq ▸ hneg, Nat.cast_nonneg (α := ℝ) (2 * k - 2 - (cycleSeg c) j)]
        · exact cycleEdgeCurve_avoid_left hctx i j hlo hhi hi4 hj4 hj_gt hj_lt
            hj_not_crit hj_ne_wc hEq

/-- Two distinct edges of the left cap (`seg = 2k - 1`) never cross. -/
private theorem cycleEdgeCurve_no_same_left {V : Type*} {R : ReebGraph V} {m k : ℕ}
    {e : Fin m ≃ V} {b t : ℝ} {c : Fin (2 * k) → Fin m} (hctx : CycleDrawHyp R e b t c)
    (y : ℝ) (b₁ b₂ : Fin m) (hlt : b₁.val < b₂.val)
    (hs1 : cycleSeg c b₁ = 2 * k - 1) (hs2 : cycleSeg c b₂ = 2 * k - 1)
    (hlb1 : R.lo (e b₁) (e (cycleNextI hctx.hm b₁)) < y)
    (hrb1 : y < R.hi (e b₁) (e (cycleNextI hctx.hm b₁)))
    (hlb2 : R.lo (e b₂) (e (cycleNextI hctx.hm b₂)) < y)
    (hrb2 : y < R.hi (e b₂) (e (cycleNextI hctx.hm b₂))) :
    cycleEdgeCurve R hctx.hm e b t c b₁ y ≠ cycleEdgeCurve R hctx.hm e b t c b₂ y := by
  have hm := hctx.hm; have hk_pos := hctx.hk_pos; have hbt := hctx.hbt
  have hwc_gt := cycleWcVal_gt hctx
  have hwc_le : cycleWcVal R e t c ≤ m := cycleWcVal_le
  have hwc_before_lt_t := cycleWcVal_before_lt_t hctx
  obtain ⟨_, _, hε_lt_t, _⟩ := cycleEps_props hctx
  have hc_height := cycleC_height hctx
  have hseg_spec := cycleSeg_spec hctx
  have hseg_uniq := cycleSeg_uniq hctx
  have hxFun_range := fun j' ↦ by have h := cycleXFun_range hctx j'; dsimp only at h; exact h
  intro heqb
  rcases eq_or_lt_of_le hwc_le with hwm | hwm
  · have hx_anti := cycleXFun_left_anti_eq hctx hwm
    have hnv1 : ((cycleNextI hm) b₁).val = b₁.val + 1 :=
      Nat.mod_eq_of_lt (by have := b₂.isLt; omega)
    have hns1 : (cycleSeg c) ((cycleNextI hm) b₁) = 2 * k - 1 := hseg_uniq _ (2 * k - 1) (by omega)
      (by rw [hnv1]; have := (hseg_spec b₁).2.1; rw [hs1] at this; omega)
      (by
        rw [hnv1]
        simp [cycleCVal_eq, show ¬ (2 * k - 1) + 1 < 2 * k by omega]
        have := b₂.isLt; omega)
    have hb1_lt_m : b₁.val + 1 < m := by have := b₂.isLt; omega
    have hb1_le_b2 : b₁.val + 1 ≤ b₂.val := by omega
    have hz1 := ((cycleEdgeCurve_zone hctx) b₁ hlb1 hrb1).2.2.2 hs1
    have hz2 := ((cycleEdgeCurve_zone hctx) b₂ hlb2 hrb2).2.2.2 hs2
    obtain ⟨hb1_lo, _, hy1_lt⟩ := (hz1.2.1 hwm).1 hb1_lt_m
    have hb2_hi : (cycleEdgeCurve R hm e b t c) b₂ y < (cycleXFun R e t c) b₂ := by
      by_cases hlm : b₂.val + 1 = m
      · exact ((hz2.2.1 hwm).2 hlm hy1_lt).2
      · exact ((hz2.2.1 hwm).1 (lt_of_le_of_ne b₂.isLt hlm)).2.1
    rcases eq_or_lt_of_le hb1_le_b2 with heq | hlt2
    · have : (cycleNextI hm) b₁ = b₂ := Fin.ext (by rw [hnv1]; exact heq)
      rw [this] at hb1_lo; linarith
    · linarith [hx_anti ((cycleNextI hm) b₁) b₂ hns1 hs2 (by rw [hnv1]; exact hlt2)]
  · have hb1_lo_c : (cycleCVal c) (2 * k - 1) ≤ b₁.val := hs1 ▸ (hseg_spec b₁).2.1
    have hb2_gt_c : (cycleCVal c) (2 * k - 1) < b₂.val := by omega
    have hW1_anti := cycleXFun_left_W1_anti hctx hwm
    have hW2_mono := cycleXFun_left_W2_mono hctx hwm
    have hltm1 : b₁.val + 1 < m := by have := b₂.isLt; omega
    have hb1_le_b2 : b₁.val + 1 ≤ b₂.val := by omega
    have hnv1 : ((cycleNextI hm) b₁).val = b₁.val + 1 := Nat.mod_eq_of_lt hltm1
    have hns1 : (cycleSeg c) ((cycleNextI hm) b₁) = 2 * k - 1 :=
      hseg_uniq _ (2 * k - 1) (by omega)
        (by rw [hnv1]; have := (hseg_spec b₁).2.1; rw [hs1] at this; omega)
        (by
          rw [hnv1]
          simp only [cycleCVal_eq, show ¬ (2 * k - 1) + 1 < 2 * k by omega, ↓reduceDIte]
          exact hltm1)
    have hlt_2k_m : (cycleCVal c) (2 * k - 1) < m := by
      simp [cycleCVal_eq, show 2 * k - 1 < 2 * k by omega]
    have hc_last_b : R.height (e ⟨(cycleCVal c) (2 * k - 1), hlt_2k_m⟩) = b := by
      have h := hc_height (2 * k - 1) (by omega)
      simp only [show (2 * k - 1) % 2 ≠ 0 by omega, ↓reduceIte] at h; exact h
    obtain ⟨h1a, h1b, h1c, h1d⟩ := (((cycleEdgeCurve_zone hctx) b₁ hlb1 hrb1).2.2.2 hs1).2.2 hwm
    obtain ⟨h2a, h2b, h2c, h2d⟩ := (((cycleEdgeCurve_zone hctx) b₂ hlb2 hrb2).2.2.2 hs2).2.2 hwm
    have hb2_W2_bounds : (cycleWcVal R e t c) ≤ b₂.val →
      b + (cycleEps R e b t) < y ∧ -1 < (cycleEdgeCurve R hm e b t c) b₂ y := by
      intro hge
      obtain ⟨hy_gt, hA, hB⟩ := h2d hge
      have hxi_ge : -1 ≤ (cycleXFun R e t c) b₂ := by
        have hr := ((hxFun_range b₂).2.2.2.2 (by rw [hs2]; exact hb2_gt_c) hs2).2 hwm
        rcases eq_or_lt_of_le hge with heq | hgt'
        · linarith only [hr.2.1 heq.symm]
        · linarith only [(hr.2.2 hgt').1]
      by_cases hlm : b₂.val + 1 = m
      · exact ⟨hy_gt, by linarith only [hxi_ge, (hB hlm).1]⟩
      · exact ⟨hy_gt, by linarith only [hxi_ge, (hA (lt_of_le_of_ne b₂.isLt hlm)).1]⟩
    by_cases hf1 : b₁.val = (cycleCVal c) (2 * k - 1)
    · by_cases hb2_W2 : (cycleWcVal R e t c) ≤ b₂.val
      · obtain ⟨hy_gt, hx2_gt⟩ := hb2_W2_bounds hb2_W2
        have h1u := (h1a hf1).2.2 hy_gt
        have hle_wc : b₁.val + 1 ≤ cycleWcVal R e t c := by
          clear h1a h1b h1c h1d h2a h2b h2c h2d hb2_W2_bounds h1u; omega
        rcases eq_or_lt_of_le hle_wc with heq | hltw
        · linarith only [heqb, hx2_gt, (h1u.1 heq).2]
        · linarith only [heqb, hx2_gt, (h1u.2 hltw).2]
      · have hb2_lt_wc : b₂.val < (cycleWcVal R e t c) := lt_of_not_ge hb2_W2
        have hb1_lt_wc : b₁.val + 1 < (cycleWcVal R e t c) := lt_of_le_of_lt hb1_le_b2 hb2_lt_wc
        have hb2_hi_x : (cycleEdgeCurve R hm e b t c) b₂ y < (cycleXFun R e t c) b₂ ∧
          (cycleXFun R e t c) b₂ < -(11 / 10 : ℝ) := by
          have hxb2 : (cycleXFun R e t c) b₂ < -(11 / 10 : ℝ) :=
            ((((hxFun_range b₂).2.2.2.2 (by rw [hs2]; exact hb2_gt_c) hs2).2 hwm).1
              hb2_lt_wc).2
          by_cases hmid2 : b₂.val + 1 < (cycleWcVal R e t c)
          · exact ⟨(h2b hb2_gt_c hmid2).2.1, hxb2⟩
          · have hl2 : b₂.val + 1 = (cycleWcVal R e t c) := by
              clear h1a h1b h1c h1d h2a h2b h2c h2d hb2_W2_bounds; omega
            have hy_lt : y < t - (cycleEps R e b t) := by
              have hb1_eq : b₁ = ⟨(cycleCVal c) (2 * k - 1), hlt_2k_m⟩ := Fin.ext hf1
              have hp1 := hε_lt_t b₁ (by rw [hb1_eq, hc_last_b]; exact hbt)
              have hnv_gt : cycleCVal c (2 * k - 1) < ((cycleNextI hm) b₁).val := by
                rw [hnv1, hf1]; exact Nat.lt_succ_self _
              have hp2 := hε_lt_t ((cycleNextI hm) b₁)
                (hwc_before_lt_t _ hnv_gt (by rw [hnv1]; exact hb1_lt_wc))
              simp only [ReebGraph.hi_eq_max] at hrb1; exact lt_trans hrb1 (max_lt hp1 hp2)
            exact ⟨((h2c hb2_gt_c hl2).1 hy_lt).2, hxb2⟩
        rcases lt_trichotomy y (b + (cycleEps R e b t)) with hy | rfl | hy
        · linarith only [heqb, hb2_hi_x.1, hb2_hi_x.2, ((h1a hf1).1 hy).1]
        · linarith only [heqb, hb2_hi_x.1, hb2_hi_x.2, (h1a hf1).2.1 rfl]
        · obtain ⟨h1_lo, _⟩ := ((h1a hf1).2.2 hy).2 hb1_lt_wc
          rcases eq_or_lt_of_le hb1_le_b2 with heq | hlt2
          · have : (cycleNextI hm) b₁ = b₂ := Fin.ext (by rw [hnv1]; exact heq)
            rw [this] at h1_lo; linarith only [heqb, hb2_hi_x.1, h1_lo]
          · have hnv_gt : cycleCVal c (2 * k - 1) < ((cycleNextI hm) b₁).val := by
              rw [hnv1, hf1]; exact Nat.lt_succ_self _
            linarith only [heqb, hb2_hi_x.1, h1_lo,
              hW1_anti ((cycleNextI hm) b₁) b₂ hns1 hs2 hnv_gt (by rw [hnv1]; exact hlt2) hb2_lt_wc]
    · have hb1_gt_c : cycleCVal c (2 * k - 1) < b₁.val := by
        clear h1a h1b h1c h1d h2a h2b h2c h2d hb2_W2_bounds; omega
      by_cases hm1 : b₁.val + 1 < (cycleWcVal R e t c)
      · obtain ⟨hb1_lo, hb1_hi, hy1_lt⟩ := h1b hb1_gt_c hm1
        by_cases hb2_W2 : (cycleWcVal R e t c) ≤ b₂.val
        · obtain ⟨_, hx2_gt⟩ := hb2_W2_bounds hb2_W2
          have hxb1 : (cycleXFun R e t c) b₁ < -(11 / 10 : ℝ) :=
            (((hxFun_range b₁).2.2.2.2 (by rw [hs1]; exact hb1_gt_c) hs1).2 hwm).1
              (lt_trans (Nat.lt_succ_self _) hm1) |>.2
          linarith only [heqb, hb1_hi, hx2_gt, hxb1]
        · have hb2_lt_wc : b₂.val < (cycleWcVal R e t c) := lt_of_not_ge hb2_W2
          have hb2_hi : (cycleEdgeCurve R hm e b t c) b₂ y < (cycleXFun R e t c) b₂ := by
            by_cases hmid2 : b₂.val + 1 < (cycleWcVal R e t c)
            · exact (h2b hb2_gt_c hmid2).2.1
            · exact ((h2c hb2_gt_c (by
                clear h1a h1b h1c h1d h2a h2b h2c h2d hb2_W2_bounds; omega)).1 hy1_lt).2
          rcases eq_or_lt_of_le hb1_le_b2 with heq | hlt2
          · have : (cycleNextI hm) b₁ = b₂ := Fin.ext (by rw [hnv1]; exact heq)
            rw [this] at hb1_lo; linarith only [heqb, hb1_lo, hb2_hi]
          · have hnv_gt : cycleCVal c (2 * k - 1) < ((cycleNextI hm) b₁).val := by
              rw [hnv1]; exact lt_trans hb1_gt_c (Nat.lt_succ_self _)
            linarith only [heqb, hb1_lo, hb2_hi,
              hW1_anti ((cycleNextI hm) b₁) b₂ hns1 hs2 hnv_gt (by rw [hnv1]; exact hlt2) hb2_lt_wc]
      · by_cases hl1 : b₁.val + 1 = (cycleWcVal R e t c)
        · have hb2_W2 : (cycleWcVal R e t c) ≤ b₂.val := hl1 ▸ hb1_le_b2
          obtain ⟨_, hx2_gt⟩ := hb2_W2_bounds hb2_W2
          have h1_lt : (cycleEdgeCurve R hm e b t c) b₁ y < -1 := by
            have hb1_lt_wc : b₁.val < cycleWcVal R e t c := hl1 ▸ Nat.lt_succ_self _
            have hxb1 : (cycleXFun R e t c) b₁ < -(11 / 10 : ℝ) :=
              (((hxFun_range b₁).2.2.2.2 (by rw [hs1]; exact hb1_gt_c) hs1).2 hwm).1 hb1_lt_wc |>.2
            rcases lt_trichotomy y (t - (cycleEps R e b t)) with hy | rfl | hy
            · linarith only [hxb1, ((h1c hb1_gt_c hl1).1 hy).2]
            · linarith only [hxb1, (h1c hb1_gt_c hl1).2.1 rfl]
            · exact ((h1c hb1_gt_c hl1).2.2 hy).2
          linarith only [heqb, hx2_gt, h1_lt]
        · have hge1 : (cycleWcVal R e t c) ≤ b₁.val := by
            clear h1a h1b h1c h1d h2a h2b h2c h2d hb2_W2_bounds; omega
          have hge2 : (cycleWcVal R e t c) ≤ b₂.val := le_trans hge1 hlt.le
          obtain ⟨_, hb1_hi⟩ := (h1d hge1).2.1 hltm1
          have hb2_lo : (cycleXFun R e t c) b₂ < (cycleEdgeCurve R hm e b t c) b₂ y := by
            by_cases hlm2 : b₂.val + 1 = m
            · exact ((h2d hge2).2.2 hlm2).1
            · exact ((h2d hge2).2.1 (lt_of_le_of_ne b₂.isLt hlm2)).1
          rcases eq_or_lt_of_le hb1_le_b2 with heq | hlt2
          · have : (cycleNextI hm) b₁ = b₂ := Fin.ext (by rw [hnv1]; exact heq)
            rw [this] at hb1_hi; linarith only [heqb, hb1_hi, hb2_lo]
          · have hnv_ge : cycleWcVal R e t c ≤ ((cycleNextI hm) b₁).val := by
              rw [hnv1]; exact le_trans hge1 (Nat.le_succ _)
            linarith only [heqb, hb1_hi, hb2_lo,
              hW2_mono ((cycleNextI hm) b₁) b₂ hns1 hs2 hnv_ge (by rw [hnv1]; exact hlt2)]

/-- Crossing characterization: two distinct cycle edges can cross at `y` only if one is the last
edge of forward arc `cs` and the other is the last edge of backward arc `2k - 2 - cs`. -/
private theorem cycleEdgeCurve_cross_char {V : Type*} {R : ReebGraph V} {m k : ℕ}
    {e : Fin m ≃ V} {b t : ℝ} {c : Fin (2 * k) → Fin m} (hctx : CycleDrawHyp R e b t c)
    (y : ℝ) (a₁ a₂ : Fin m) (hne_a : a₁ ≠ a₂)
    (hl1 : R.lo (e a₁) (e (cycleNextI hctx.hm a₁)) < y)
    (hr1 : y < R.hi (e a₁) (e (cycleNextI hctx.hm a₁)))
    (hl2 : R.lo (e a₂) (e (cycleNextI hctx.hm a₂)) < y)
    (hr2 : y < R.hi (e a₂) (e (cycleNextI hctx.hm a₂)))
    (heq_x : cycleEdgeCurve R hctx.hm e b t c a₁ y = cycleEdgeCurve R hctx.hm e b t c a₂ y) :
    ∃ cs : Fin (k - 1),
      (a₁.val = cycleCVal c (cs.val + 1) - 1 ∧ a₂.val = cycleCVal c (2 * k - 1 - cs.val) - 1) ∨
      (a₁.val = cycleCVal c (2 * k - 1 - cs.val) - 1 ∧ a₂.val = cycleCVal c (cs.val + 1) - 1) := by
  have hm := hctx.hm; have hk_pos := hctx.hk_pos
  have hseg_spec := cycleSeg_spec hctx
  have hseg_uniq := cycleSeg_uniq hctx
  have hxFun_range := fun j' ↦ by have h := cycleXFun_range hctx j'; dsimp only at h; exact h
  have hxFun_fwd_mono := cycleXFun_fwd_mono hctx
  have hxFun_bwd_anti := cycleXFun_bwd_anti hctx
  have hno_same_left := cycleEdgeCurve_no_same_left hctx y
  have hfloor_eq := fun n₁ n₂ x h1l h1r h2l h2r ↦
    nat_floor_eq_of_mem_Ioo (n₁ := n₁) (n₂ := n₂) (x := x) h1l h1r h2l h2r
  have hzone_of : ∀ (a : Fin m),
      R.lo (e a) (e ((cycleNextI hm) a)) < y → y < R.hi (e a) (e ((cycleNextI hm) a)) →
      ((cycleSeg c) a < k - 1 ∧ ((cycleSeg c) a : ℝ) < (cycleEdgeCurve R hm e b t c) a y ∧
        (cycleEdgeCurve R hm e b t c) a y < ((cycleSeg c) a : ℝ) + 1) ∨
      ((cycleSeg c) a = k - 1 ∧ ((k - 1 : ℕ) : ℝ) < (cycleEdgeCurve R hm e b t c) a y ∧
        (cycleEdgeCurve R hm e b t c) a y ≤ ((k - 1 : ℕ) : ℝ) + 45 / 100) ∨
      (k ≤ (cycleSeg c) a ∧ (cycleSeg c) a < 2 * k - 1 ∧
        ((2 * k - 2 - (cycleSeg c) a : ℕ) : ℝ) < (cycleEdgeCurve R hm e b t c) a y ∧
        (cycleEdgeCurve R hm e b t c) a y < ((2 * k - 2 - (cycleSeg c) a : ℕ) : ℝ) + 1) ∨
      ((cycleSeg c) a = 2 * k - 1 ∧ (cycleEdgeCurve R hm e b t c) a y < 0) := by
    intro a hla hra
    have hza := (cycleEdgeCurve_zone hctx) a hla hra
    obtain ⟨hsa, _, _⟩ := hseg_spec a
    by_cases hA : (cycleSeg c) a < k - 1
    · exact Or.inl ⟨hA, (hza.1 hA).1, (hza.1 hA).2.1⟩
    · by_cases hB : (cycleSeg c) a = k - 1
      · exact Or.inr (Or.inl ⟨hB, (hza.2.1 hB).1, (hza.2.1 hB).2.1⟩)
      · by_cases hC' : (cycleSeg c) a < 2 * k - 1
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, hC', (hza.2.2.1 (by omega) hC').1,
            (hza.2.2.1 (by omega) hC').2.1⟩))
        · have hD : (cycleSeg c) a = 2 * k - 1 := by omega
          exact Or.inr (Or.inr (Or.inr ⟨hD, (hza.2.2.2 hD).1⟩))
  have hno_same_fwd : ∀ (b₁ b₂ : Fin m), b₁.val < b₂.val → (cycleSeg c) b₁ = (cycleSeg c) b₂ →
    (cycleSeg c) b₁ < k →
      R.lo (e b₁) (e ((cycleNextI hm) b₁)) < y → y < R.hi (e b₁) (e ((cycleNextI hm) b₁)) →
      R.lo (e b₂) (e ((cycleNextI hm) b₂)) < y → y < R.hi (e b₂) (e ((cycleNextI hm) b₂)) →
      (cycleEdgeCurve R hm e b t c) b₁ y ≠ (cycleEdgeCurve R hm e b t c) b₂ y := by
    intro b₁ b₂ hlt hseg hsk hlb1 hrb1 hlb2 hrb2 heqb
    obtain ⟨hsb_lt, _, hsb2_hi⟩ := hseg_spec b₂
    rw [← hseg] at hsb_lt hsb2_hi
    have hb1_mid : b₁.val + 1 < (cycleCVal c) ((cycleSeg c) b₁ + 1) := by omega
    have hnv1 : ((cycleNextI hm) b₁).val = b₁.val + 1 := Nat.mod_eq_of_lt (by
      have : (cycleSeg c) b₁ + 1 < 2 * k := by omega
      have hlt_m : (cycleCVal c) ((cycleSeg c) b₁ + 1) < m := by simp [cycleCVal_eq, this]
      omega)
    have hns1 : (cycleSeg c) ((cycleNextI hm) b₁) = (cycleSeg c) b₁ :=
      hseg_uniq _ ((cycleSeg c) b₁) hsb_lt
      (by rw [hnv1]; have := (hseg_spec b₁).2.1; omega) (by rw [hnv1]; exact hb1_mid)
    have hz1 := (cycleEdgeCurve_zone hctx) b₁ hlb1 hrb1
    have hz2 := (cycleEdgeCurve_zone hctx) b₂ hlb2 hrb2
    have hb1_x : (cycleEdgeCurve R hm e b t c) b₁ y < (cycleXFun R e t c) ((cycleNextI hm) b₁) ∧
        ((cycleSeg c) b₁ % 2 = 0 → b + (cycleEps R e b t) < y) ∧ ((cycleSeg c) b₁ % 2 ≠ 0 →
          y < t - (cycleEps R e b t)) := by
      by_cases hs1 : (cycleSeg c) b₁ < k - 1
      · obtain ⟨_, hr', hye, hyo⟩ := (hz1.1 hs1).2.2.1 hb1_mid; exact ⟨hr', hye, hyo⟩
      · have hs1' : (cycleSeg c) b₁ = k - 1 := by omega
        obtain ⟨_, hr', hye, hyo⟩ := (hz1.2.1 hs1').2.2.1 hb1_mid; exact ⟨hr', hye, hyo⟩
    have hb2_x : (cycleXFun R e t c) b₂ < (cycleEdgeCurve R hm e b t c) b₂ y := by
      by_cases hs2 : (cycleSeg c) b₁ < k - 1
      · by_cases hl2 : b₂.val + 1 = (cycleCVal c) ((cycleSeg c) b₁ + 1)
        · by_cases hev : (cycleSeg c) b₁ % 2 = 0
          · exact ((((hz2.1 (hseg ▸ hs2)).2.2.2 (hseg ▸ hl2)).1 (hseg ▸ hev)).1
              (hb1_x.2.1 hev)).1
          · exact ((((hz2.1 (hseg ▸ hs2)).2.2.2 (hseg ▸ hl2)).2 (hseg ▸ hev)).1
              (hb1_x.2.2 hev)).1
        · exact ((hz2.1 (hseg ▸ hs2)).2.2.1 (by rw [← hseg]; omega)).1
      · have hs2' : (cycleSeg c) b₁ = k - 1 := by omega
        by_cases hl2 : b₂.val + 1 = (cycleCVal c) ((cycleSeg c) b₁ + 1)
        · by_cases hev : (cycleSeg c) b₁ % 2 = 0
          · exact (((hz2.2.1 (hseg ▸ hs2')).2.2.2 (hseg ▸ hl2)).1 (hseg ▸ hev)
            (hb1_x.2.1 hev)).1
          · exact (((hz2.2.1 (hseg ▸ hs2')).2.2.2 (hseg ▸ hl2)).2 (hseg ▸ hev)
            (hb1_x.2.2 hev)).1
        · exact ((hz2.2.1 (hseg ▸ hs2')).2.2.1 (by rw [← hseg]; omega)).1
    rcases eq_or_lt_of_le (show b₁.val + 1 ≤ b₂.val by omega) with heq | hlt2
    · have : (cycleNextI hm) b₁ = b₂ := Fin.ext (by rw [hnv1]; exact heq)
      rw [this] at hb1_x; linarith
    · linarith [hxFun_fwd_mono ((cycleNextI hm) b₁) b₂ (hns1.trans hseg) (by rw [hns1]; exact hsk)
        (by rw [hnv1]; exact hlt2)]
  have hno_same_bwd : ∀ (b₁ b₂ : Fin m), b₁.val < b₂.val → (cycleSeg c) b₁ = (cycleSeg c) b₂ →
      k ≤ (cycleSeg c) b₁ → (cycleSeg c) b₁ < 2 * k - 1 →
      R.lo (e b₁) (e ((cycleNextI hm) b₁)) < y → y < R.hi (e b₁) (e ((cycleNextI hm) b₁)) →
      R.lo (e b₂) (e ((cycleNextI hm) b₂)) < y → y < R.hi (e b₂) (e ((cycleNextI hm) b₂)) →
      (cycleEdgeCurve R hm e b t c) b₁ y ≠ (cycleEdgeCurve R hm e b t c) b₂ y := by
    intro b₁ b₂ hlt hseg hks hs2 hlb1 hrb1 hlb2 hrb2 heqb
    obtain ⟨hsb_lt, _, hsb2_hi⟩ := hseg_spec b₂
    rw [← hseg] at hsb_lt hsb2_hi
    have hb1_mid : b₁.val + 1 < (cycleCVal c) ((cycleSeg c) b₁ + 1) := by omega
    have hnv1 : ((cycleNextI hm) b₁).val = b₁.val + 1 := Nat.mod_eq_of_lt (by
      have : (cycleSeg c) b₁ + 1 < 2 * k := by omega
      have hlt_m : (cycleCVal c) ((cycleSeg c) b₁ + 1) < m := by simp [cycleCVal_eq, this]
      omega)
    have hns1 : (cycleSeg c) ((cycleNextI hm) b₁) = (cycleSeg c) b₁ :=
      hseg_uniq _ ((cycleSeg c) b₁) hsb_lt
      (by rw [hnv1]; have := (hseg_spec b₁).2.1; omega) (by rw [hnv1]; exact hb1_mid)
    have hz1 := (cycleEdgeCurve_zone hctx) b₁ hlb1 hrb1
    have hz2 := (cycleEdgeCurve_zone hctx) b₂ hlb2 hrb2
    obtain ⟨hb1_lo, _, hye, hyo⟩ := (hz1.2.2.1 hks hs2).2.2.1 hb1_mid
    have hb2_hi : (cycleEdgeCurve R hm e b t c) b₂ y < (cycleXFun R e t c) b₂ := by
      by_cases hl2 : b₂.val + 1 = (cycleCVal c) ((cycleSeg c) b₁ + 1)
      · by_cases hev : (cycleSeg c) b₁ % 2 = 0
        · exact (((hz2.2.2.1 (hseg ▸ hks) (hseg ▸ hs2)).2.2.2 (hseg ▸ hl2)).1 (hseg ▸ hev)).1
            (hye hev) |>.2
        · exact (((hz2.2.2.1 (hseg ▸ hks) (hseg ▸ hs2)).2.2.2 (hseg ▸ hl2)).2 (hseg ▸ hev)).1
            (hyo hev) |>.2
      · exact ((hz2.2.2.1 (hseg ▸ hks) (hseg ▸ hs2)).2.2.1 (by rw [← hseg]; omega)).2.1
    rcases eq_or_lt_of_le (show b₁.val + 1 ≤ b₂.val by omega) with heq | hlt2
    · have : (cycleNextI hm) b₁ = b₂ := Fin.ext (by rw [hnv1]; exact heq)
      rw [this] at hb1_lo; linarith
    · linarith [hxFun_bwd_anti ((cycleNextI hm) b₁) b₂ (hns1.trans hseg) (by rw [hns1]; exact hks)
        (by rw [hns1]; exact hs2) (by rw [hnv1]; exact hlt2)]
  have hslab_cross_only_last : ∀ (af ab : Fin m),
      (cycleSeg c) af < k - 1 → k ≤ (cycleSeg c) ab → (cycleSeg c) ab < 2 * k - 1 →
      (cycleSeg c) af = 2 * k - 2 - (cycleSeg c) ab →
      R.lo (e af) (e ((cycleNextI hm) af)) < y → y < R.hi (e af) (e ((cycleNextI hm) af)) →
      R.lo (e ab) (e ((cycleNextI hm) ab)) < y → y < R.hi (e ab) (e ((cycleNextI hm) ab)) →
      (cycleEdgeCurve R hm e b t c) af y = (cycleEdgeCurve R hm e b t c) ab y →
      af.val = (cycleCVal c) ((cycleSeg c) af + 1) - 1 ∧
        ab.val = (cycleCVal c) (2 * k - 1 - (cycleSeg c) af) - 1 := by
    intro af ab haf hab1 hab2 hcs_eq hlaf hraf hlab hrab heqx
    set cs : Fin (k - 1) := ⟨(cycleSeg c) af, haf⟩
    have hab_eq : (cycleSeg c) ab = 2 * k - 2 - cs.val := by dsimp [cs]; omega
    have hpar : (cycleSeg c) af % 2 = (cycleSeg c) ab % 2 := by omega
    have hstep : (cycleSeg c) ab + 1 = 2 * k - 1 - (cycleSeg c) af := by omega
    have haf_lt_2k : (cycleSeg c) af < 2 * k - 1 := by omega
    have hnext_same : ∀ x : Fin m, (cycleSeg c) x < 2 * k - 1 →
        x.val + 1 ≠ (cycleCVal c) ((cycleSeg c) x + 1) →
        ((cycleNextI hm) x).val = x.val + 1 ∧
        (cycleSeg c) ((cycleNextI hm) x) = (cycleSeg c) x ∧
        (cycleCVal c) ((cycleSeg c) ((cycleNextI hm) x)) < ((cycleNextI hm) x).val := by
      intro x hsx hne
      obtain ⟨_, hlo, hhi⟩ := hseg_spec x
      have hlt_m : (cycleCVal c) ((cycleSeg c) x + 1) < m := by
        simp [cycleCVal_eq, show (cycleSeg c) x + 1 < 2 * k by omega]
      have hnv : ((cycleNextI hm) x).val = x.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hns : (cycleSeg c) ((cycleNextI hm) x) = (cycleSeg c) x :=
        hseg_uniq _ ((cycleSeg c) x) (by omega) (by rw [hnv]; omega) (by rw [hnv]; omega)
      exact ⟨hnv, hns, by rw [hns, hnv]; omega⟩
    obtain ⟨_, _, hfa_hi⟩ := hseg_spec af
    obtain ⟨_, _, hba_hi⟩ := hseg_spec ab
    have hzf := ((cycleEdgeCurve_zone hctx) af hlaf hraf).1 haf
    have hzb := ((cycleEdgeCurve_zone hctx) ab hlab hrab).2.2.1 hab1 hab2
    have haf_last : af.val + 1 = (cycleCVal c) ((cycleSeg c) af + 1) := by
      by_contra hnot
      obtain ⟨_, hr_f, hye, hyo⟩ := hzf.2.2.1 (lt_of_le_of_ne hfa_hi hnot)
      obtain ⟨_, hns, hgt⟩ := hnext_same af haf_lt_2k hnot
      have hfx_hi : (cycleEdgeCurve R hm e b t c) af y < (cs.val : ℝ) + 4 / 10 := by
        have h := ((hxFun_range ((cycleNextI hm) af)).2.1 hgt (by rw [hns]; exact haf)).2
        rw [hns] at h
        dsimp [cs]; linarith only [hr_f, h]
      have hbx_lo : (cs.val : ℝ) + 55 / 100 < (cycleEdgeCurve R hm e b t c) ab y := by
        by_cases hbl : ab.val + 1 = (cycleCVal c) ((cycleSeg c) ab + 1)
        · by_cases hev : (cycleSeg c) ab % 2 = 0
          · have h1 := ((hzb.2.2.2 hbl).1 hev).1 (hye (hpar.trans hev))
            have : 2 * k - 2 - (cycleSeg c) ab = cs.val := hcs_eq.symm
            rw [this] at h1; exact h1.1
          · have h1 := ((hzb.2.2.2 hbl).2 hev).1 (hyo (by rwa [hpar]))
            have : 2 * k - 2 - (cycleSeg c) ab = cs.val := hcs_eq.symm
            rw [this] at h1; exact h1.1
        · obtain ⟨hl_b, _, _, _⟩ := hzb.2.2.1 (lt_of_le_of_ne hba_hi hbl)
          obtain ⟨_, hns', hgt'⟩ := hnext_same ab hab2 hbl
          have hlo_b := ((hxFun_range ((cycleNextI hm) ab)).2.2.2.1 hgt'
            (by rw [hns']; exact hab1) (by rw [hns']; exact hab2)).1
          have : 2 * k - 2 - (cycleSeg c) ((cycleNextI hm) ab) = cs.val := by
            rw [hns']; exact hcs_eq.symm
          rw [this] at hlo_b; linarith only [hl_b, hlo_b]
      linarith only [heqx, hfx_hi, hbx_lo]
    have hab_last : ab.val + 1 = (cycleCVal c) ((cycleSeg c) ab + 1) := by
      by_contra hnot
      obtain ⟨hl_b, _, hye, hyo⟩ := hzb.2.2.1 (lt_of_le_of_ne hba_hi hnot)
      obtain ⟨_, hns', hgt'⟩ := hnext_same ab hab2 hnot
      have hbx_lo : (cs.val : ℝ) + 6 / 10 < (cycleEdgeCurve R hm e b t c) ab y := by
        have hlo_b := ((hxFun_range ((cycleNextI hm) ab)).2.2.2.1 hgt'
          (by rw [hns']; exact hab1) (by rw [hns']; exact hab2)).1
        have : 2 * k - 2 - (cycleSeg c) ((cycleNextI hm) ab) = cs.val := by
          rw [hns']; exact hcs_eq.symm
        rw [this] at hlo_b; linarith only [hl_b, hlo_b]
      have hfx_hi : (cycleEdgeCurve R hm e b t c) af y < (cs.val : ℝ) + 45 / 100 := by
        by_cases hev : (cycleSeg c) af % 2 = 0
        · exact (((hzf.2.2.2 haf_last).1 hev).1 (hye (hpar.symm.trans hev))).2
        · exact (((hzf.2.2.2 haf_last).2 hev).1 (hyo (by rwa [← hpar]))).2
      linarith only [heqx, hfx_hi, hbx_lo]
    rw [hstep] at hab_last
    exact ⟨Nat.eq_sub_of_add_eq haf_last, Nat.eq_sub_of_add_eq hab_last⟩
  rcases hzone_of a₁ hl1 hr1 with ⟨h1a, h1l, h1r⟩ | ⟨h1a, h1l, h1r⟩ |
      ⟨h1a, h1b, h1l, h1r⟩ | ⟨h1a, h1r⟩ <;>
    rcases hzone_of a₂ hl2 hr2 with ⟨h2a, h2l, h2r⟩ | ⟨h2a, h2l, h2r⟩ |
      ⟨h2a, h2b, h2l, h2r⟩ | ⟨h2a, h2r⟩
  · have hs_eq :=
      hfloor_eq ((cycleSeg c) a₁) ((cycleSeg c) a₂)
        ((cycleEdgeCurve R hm e b t c) a₁ y) h1l h1r (heq_x ▸ h2l) (heq_x ▸ h2r)
    exfalso
    rcases lt_or_gt_of_ne (fun h ↦ hne_a (Fin.ext h)) with hlt | hgt
    · exact hno_same_fwd a₁ a₂ hlt hs_eq (by omega) hl1 hr1 hl2 hr2 heq_x
    · exact hno_same_fwd a₂ a₁ hgt hs_eq.symm (by omega) hl2 hr2 hl1 hr1 heq_x.symm
  · exfalso
    have := hfloor_eq ((cycleSeg c) a₁) (k -
      1) ((cycleEdgeCurve R hm e b t c) a₁ y) h1l h1r (heq_x ▸ h2l) (by linarith)
    omega
  · have hc_eq :=
    hfloor_eq ((cycleSeg c) a₁) (2 * k - 2 -
      (cycleSeg c) a₂) ((cycleEdgeCurve R hm e b t c) a₁ y) h1l h1r
      (heq_x ▸ h2l) (heq_x ▸ h2r)
    exact ⟨⟨(cycleSeg c) a₁, h1a⟩,
      Or.inl (hslab_cross_only_last a₁ a₂ h1a h2a h2b hc_eq hl1 hr1 hl2 hr2 heq_x)⟩
  · exfalso; linarith [Nat.cast_nonneg (α := ℝ) ((cycleSeg c) a₁)]
  · exfalso
    have := hfloor_eq (k -
      1) ((cycleSeg c) a₂) ((cycleEdgeCurve R hm e b t c) a₁ y) h1l (by linarith) (heq_x ▸ h2l)
      (heq_x ▸ h2r)
    omega
  · exfalso
    have hs_eq : (cycleSeg c) a₁ = (cycleSeg c) a₂ := h1a.trans h2a.symm
    rcases lt_or_gt_of_ne (fun h ↦ hne_a (Fin.ext h)) with hlt | hgt
    · exact hno_same_fwd a₁ a₂ hlt hs_eq (by omega) hl1 hr1 hl2 hr2 heq_x
    · exact hno_same_fwd a₂ a₁ hgt hs_eq.symm (by omega) hl2 hr2 hl1 hr1 heq_x.symm
  · exfalso
    have := hfloor_eq (k - 1) (2 * k - 2 -
      (cycleSeg c) a₂) ((cycleEdgeCurve R hm e b t c) a₁ y) h1l (by linarith)
      (heq_x ▸ h2l) (heq_x ▸ h2r)
    omega
  · exfalso; linarith [Nat.cast_nonneg (α := ℝ) (k - 1)]
  · have hc_eq :=
    hfloor_eq ((cycleSeg c) a₂) (2 * k - 2 -
      (cycleSeg c) a₁) ((cycleEdgeCurve R hm e b t c) a₂ y) h2l h2r
      (heq_x.symm ▸ h1l) (heq_x.symm ▸ h1r)
    have hres := hslab_cross_only_last a₂ a₁ h2a h1a h1b hc_eq hl2 hr2 hl1 hr1 heq_x.symm
    exact ⟨⟨(cycleSeg c) a₂, h2a⟩, Or.inr ⟨hres.2, hres.1⟩⟩
  · exfalso
    have := hfloor_eq (2 * k - 2 - (cycleSeg c) a₁) (k -
      1) ((cycleEdgeCurve R hm e b t c) a₁ y) h1l h1r (heq_x ▸ h2l)
      (by linarith)
    omega
  · exfalso
    have hc_eq := hfloor_eq (2 * k - 2 - (cycleSeg c) a₁) (2 * k - 2 -
      (cycleSeg c) a₂) ((cycleEdgeCurve R hm e b t c) a₁ y)
      h1l h1r (heq_x ▸ h2l) (heq_x ▸ h2r)
    have hs_eq : (cycleSeg c) a₁ = (cycleSeg c) a₂ := by omega
    rcases lt_or_gt_of_ne (fun h ↦ hne_a (Fin.ext h)) with hlt | hgt
    · exact hno_same_bwd a₁ a₂ hlt hs_eq h1a h1b hl1 hr1 hl2 hr2 heq_x
    · exact hno_same_bwd a₂ a₁ hgt hs_eq.symm h2a h2b hl2 hr2 hl1 hr1 heq_x.symm
  · exfalso; linarith [Nat.cast_nonneg (α := ℝ) (2 * k - 2 - (cycleSeg c) a₁)]
  · exfalso; linarith [Nat.cast_nonneg (α := ℝ) ((cycleSeg c) a₂)]
  · exfalso; linarith [Nat.cast_nonneg (α := ℝ) (k - 1)]
  · exfalso; linarith [Nat.cast_nonneg (α := ℝ) (2 * k - 2 - (cycleSeg c) a₂)]
  · exfalso
    rcases lt_or_gt_of_ne (fun h ↦ hne_a (Fin.ext h)) with hlt | hgt
    · exact hno_same_left a₁ a₂ hlt h1a h2a hl1 hr1 hl2 hr2 heq_x
    · exact hno_same_left a₂ a₁ hgt h2a h1a hl2 hr2 hl1 hr1 heq_x.symm

/-- Explicit `k - 1`-crossing Reeb drawing constructed from a greedy top-down decomposition. -/
private theorem exists_cycle_drawing_of_hyp {V : Type*} {R : ReebGraph V} {m k : ℕ}
    {e : Fin m ≃ V} {b t : ℝ} {c : Fin (2 * k) → Fin m} (hctx : CycleDrawHyp R e b t c) :
    ∃ D : ReebDrawing R, D.crossingCount = ((k - 1 : ℕ) : ℕ∞) := by
  have hm := hctx.hm; have he := hctx.he; have hk_pos := hctx.hk_pos
  obtain ⟨hε_pos, _, _, _⟩ := cycleEps_props hctx
  have hcVal_strict : ∀ s < 2 * k, cycleCVal c s < cycleCVal c (s + 1) :=
    fun _ hs ↦ cycleCVal_strict hctx hs
  have hseg_uniq := cycleSeg_uniq hctx
  have hinj := cycleXPos_injective hctx
  have hnext_adj := cycleNext_adj hctx
  have hbent_conds := fun i' ↦ by have h := cycleEdge_bent_conds hctx i'; dsimp only at h; exact h
  have hcurveK_cont := cycleEdgeCurve_continuous hctx
  have hcurveK_left := cycleEdgeCurve_left hctx
  have hcurveK_right := cycleEdgeCurve_right hctx
  have havoidK := cycleEdgeCurve_avoid hctx
  let xPos : V → ℝ := fun v ↦ (cycleXFun R e t c) (e.symm v)
  have hedge_ori : ∀ {u v : V} (_ : R.graph.Adj u v),
      ∃ i : Fin m, s(u, v) = s(e i, e ((cycleNextI hm) i)) ∧
        R.lo u v = R.lo (e i) (e ((cycleNextI hm) i)) ∧
        R.hi u v = R.hi (e i) (e ((cycleNextI hm) i)) := by
    intro u v h
    have h' : R.graph.Adj (e (e.symm u)) (e (e.symm v)) := by simpa using h
    rcases (he (e.symm u) (e.symm v)).mp h' with hstep | hstep
    · have hv : (cycleNextI hm) (e.symm u) = e.symm v := Fin.ext hstep
      exact ⟨e.symm u, by simp [hv], by simp [hv], by simp [hv]⟩
    · have hu : (cycleNextI hm) (e.symm v) = e.symm u := Fin.ext hstep
      exact ⟨e.symm v, by simp [hu, Sym2.eq_swap], by simp [hu, ReebGraph.lo_symm],
        by simp [hu, ReebGraph.hi_symm]⟩
  -- For any undirected edge `u ~ v`, its unique canonical tail index is `i` where
  -- `(i + 1) % m = j`!
  have hedge_tail_uniq : ∀ i₁ i₂ : Fin m, s(e i₁, e ((cycleNextI hm) i₁)) =
    s(e i₂, e ((cycleNextI hm) i₂)) →
    i₁ = i₂ := by
    intro i₁ i₂ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact e.injective h1
    · have ha : i₁.val = (i₂.val + 1) % m := congrArg Fin.val (e.injective h1)
      have hb : (i₁.val + 1) % m = i₂.val := congrArg Fin.val (e.injective h2)
      have hi1 := i₁.isLt; have hi2 := i₂.isLt
      have hsum : (i₂.val + 2) % m = i₂.val := by
        rw [show i₂.val + 2 = (i₂.val + 1) + 1 by omega, Nat.add_mod, ← ha]
        simpa [Nat.mod_eq_of_lt hi1] using hb
      by_cases hlt : i₂.val + 2 < m
      · rw [Nat.mod_eq_of_lt hlt] at hsum; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hsum; omega
  let xEdgeFun (u v : V) (h : R.graph.Adj u v) : ℝ → ℝ :=
    (cycleEdgeCurve R hm e b t c) (Classical.choose (hedge_ori h))
  have hxEdge_eq : ∀ {u v : V} (h : R.graph.Adj u v) (i : Fin m),
      s(u, v) = s(e i, e ((cycleNextI hm) i)) →
        xEdgeFun u v h = (cycleEdgeCurve R hm e b t c) i := by
    intro u v h i hs
    dsimp only [xEdgeFun]
    congr 1
    exact hedge_tail_uniq _ _ ((Classical.choose_spec (hedge_ori h)).1.symm.trans hs)
  let D : ReebDrawing R :=
    { xPos := xPos
      pos_injective := hinj
      xEdge := xEdgeFun
      xEdge_symm := fun u v h y _ ↦ by
        obtain ⟨i, hs, _, _⟩ := hedge_ori h
        rw [hxEdge_eq h i hs, hxEdge_eq h.symm i (by rw [Sym2.eq_swap]; exact hs)]
      xEdge_continuousOn := fun u v h ↦ (hcurveK_cont _).continuousOn
      xEdge_left := fun u v h ↦ by
        obtain ⟨i, hs, _, _⟩ := hedge_ori h
        rw [hxEdge_eq h i hs]
        rw [Sym2.eq_iff] at hs
        rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa [xPos] using hcurveK_left i
        · simpa [xPos] using hcurveK_right i
      xEdge_right := fun u v h ↦ by
        obtain ⟨i, hs, _, _⟩ := hedge_ori h
        rw [hxEdge_eq h i hs]
        rw [Sym2.eq_iff] at hs
        rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa [xPos] using hcurveK_right i
        · simpa [xPos] using hcurveK_left i
      xEdge_ne_vertex := fun u v h w hlo hhi ↦ by
        obtain ⟨i, hs, hlo_i, hhi_i⟩ := hedge_ori h
        rw [hxEdge_eq h i hs]
        rw [hlo_i] at hlo; rw [hhi_i] at hhi
        have hhw : R.height w = R.height (e (e.symm w)) := by simp
        rw [hhw] at hlo hhi ⊢
        exact havoidK i (e.symm w) hlo hhi }
  refine ⟨D, ?_⟩
  -- Explicit set of `k - 1` crossing pairs: for each slab `c_s : Fin (k - 1)`, the last edge of
  -- forward arc `c_s` (`i_fwd = cVal (c_s + 1) - 1`) and the last edge of backward arc
  -- `2*k - 2 - c_s` (`i_bwd = cVal (2*k - 1 - c_s) - 1`)!
  let fwdLast (cs : Fin (k - 1)) : Fin m :=
    ⟨(cycleCVal c) (cs.val + 1) - 1, by
      have : cs.val + 1 < 2 * k := by omega
      have hlt_m : (cycleCVal c) (cs.val + 1) < m := by simp [cycleCVal_eq, this]
      omega⟩
  let bwdLast (cs : Fin (k - 1)) : Fin m :=
    ⟨(cycleCVal c) (2 * k - 1 - cs.val) - 1, by
      have : 2 * k - 1 - cs.val < 2 * k := by omega
      have hlt_m : (cycleCVal c) (2 * k - 1 - cs.val) < m := by simp [cycleCVal_eq, this]
      omega⟩
  let slabPair (cs : Fin (k - 1)) : Sym2 (Sym2 V) :=
    s(s(e (fwdLast cs), e ((cycleNextI hm) (fwdLast cs))), s(e (bwdLast cs),
      e ((cycleNextI hm) (bwdLast cs))))
  let slabY (cs : Fin (k - 1)) : ℝ :=
    if cs.val % 2 =
      0 then b + (10 / 11 : ℝ) * (cycleEps R e b t) else t - (10 / 11 : ℝ) * (cycleEps R e b t)
  let slabPt (cs : Fin (k - 1)) : Sym2 (Sym2 V) × ℝ := (slabPair cs, slabY cs)
  have hfwdLast_seg : ∀ cs : Fin (k - 1), (cycleSeg c) (fwdLast cs) = cs.val ∧
      (fwdLast cs).val + 1 = (cycleCVal c) (cs.val + 1) := by
    intro cs
    have hlt : (cycleCVal c) cs.val < (cycleCVal c) (cs.val + 1) := hcVal_strict cs.val (by omega)
    refine ⟨hseg_uniq _ cs.val (by omega) (by dsimp [fwdLast]; omega)
      (by dsimp [fwdLast]; omega), by dsimp [fwdLast]; omega⟩
  have hbwdLast_seg : ∀ cs : Fin (k - 1), (cycleSeg c) (bwdLast cs) = 2 * k - 2 - cs.val ∧
      (bwdLast cs).val + 1 = (cycleCVal c) (2 * k - 1 - cs.val) := by
    intro cs
    have hlt : (cycleCVal c) (2 * k - 2 - cs.val) < (cycleCVal c) ((2 * k - 2 - cs.val) + 1) :=
      hcVal_strict (2 * k - 2 - cs.val) (by omega)
    have hstep : (2 * k - 2 - cs.val) + 1 = 2 * k - 1 - cs.val := by omega
    rw [hstep] at hlt
    refine ⟨hseg_uniq _ (2 * k - 2 - cs.val) (by omega) (by dsimp [bwdLast]; omega)
      (by dsimp [bwdLast]; rw [hstep]; omega), by dsimp [bwdLast]; omega⟩
  -- Prove `D.crossingSet = Set.range slabPt` and `Function.Injective slabPt`!
  have hslab_inj : Function.Injective slabPt := by
    intro c₁ c₂ h
    have hp : slabPair c₁ = slabPair c₂ := congrArg Prod.fst h
    dsimp only [slabPair] at hp
    rw [Sym2.eq_iff] at hp
    rcases hp with ⟨h1, _⟩ | ⟨h1, _⟩
    · have hi := hedge_tail_uniq _ _ h1
      have hs := congrArg (cycleSeg c) hi
      rw [(hfwdLast_seg c₁).1, (hfwdLast_seg c₂).1] at hs
      exact Fin.ext hs
    · have hi := hedge_tail_uniq _ _ h1
      have hs := congrArg (cycleSeg c) hi
      rw [(hfwdLast_seg c₁).1, (hbwdLast_seg c₂).1] at hs
      omega
  have hcross_eq : D.crossingSet = Set.range slabPt := by
    ext ⟨p, y⟩
    simp only [ReebDrawing.mem_crossingSet_iff, Set.mem_range]
    constructor
    · intro hcr
      rw [ReebDrawing.edgeCrossesAt_iff] at hcr
      obtain ⟨u₁, v₁, u₂, v₂, h₁, h₂, rfl, hne, hlo₁, hhi₁, hlo₂, hhi₂, hx⟩ := hcr
      obtain ⟨i₁, hs₁, hlo₁', hhi₁'⟩ := hedge_ori h₁
      obtain ⟨i₂, hs₂, hlo₂', hhi₂'⟩ := hedge_ori h₂
      have hx' : (cycleEdgeCurve R hm e b t c) i₁ y = (cycleEdgeCurve R hm e b t c) i₂ y := by
        simpa [D, hxEdge_eq h₁ i₁ hs₁, hxEdge_eq h₂ i₂ hs₂] using hx
      rw [hlo₁'] at hlo₁; rw [hhi₁'] at hhi₁; rw [hlo₂'] at hlo₂; rw [hhi₂'] at hhi₂
      have hi_ne : i₁ ≠ i₂ := fun heq ↦ hne (by rw [hs₁, hs₂, heq])
      have hy_uniq : ∀ cs : Fin (k - 1),
          R.lo (e (fwdLast cs)) (e ((cycleNextI hm) (fwdLast cs))) < y →
          y < R.hi (e (fwdLast cs)) (e ((cycleNextI hm) (fwdLast cs))) →
          R.lo (e (bwdLast cs)) (e ((cycleNextI hm) (bwdLast cs))) < y →
          y < R.hi (e (bwdLast cs)) (e ((cycleNextI hm) (bwdLast cs))) →
          (cycleEdgeCurve R hm e b t c) (fwdLast cs) y =
            (cycleEdgeCurve R hm e b t c) (bwdLast cs) y → y = slabY cs := by
        intro cs hlf1 hrf1 hlb1 hrb1 hxfb
        obtain ⟨hsf, hlf⟩ := hfwdLast_seg cs
        obtain ⟨hsb, hlb⟩ := hbwdLast_seg cs
        have hstep_b : (2 * k - 2 - cs.val) + 1 = 2 * k - 1 - cs.val := by omega
        have hpar : (2 * k - 2 - cs.val) % 2 = cs.val % 2 := by omega
        have hzf :=
          (((cycleEdgeCurve_zone hctx) (fwdLast cs) hlf1 hrf1).1 (by rw [hsf]; exact cs.isLt)).2.2.2
            (by rw [hsf]; exact hlf)
        have hzb := (((cycleEdgeCurve_zone hctx) (bwdLast cs) hlb1 hrb1).2.2.1 (by rw [hsb]; omega)
          (by rw [hsb]; omega)).2.2.2 (by rw [hsb, hstep_b]; exact hlb)
        have hcs_b : 2 * k - 2 - (cycleSeg c) (bwdLast cs) = cs.val := by rw [hsb]; omega
        by_cases hev : cs.val % 2 = 0
        · have hzf' := hzf.1 (by rw [hsf]; exact hev)
          have hzb' := hzb.1 (by rw [hsb, hpar]; exact hev)
          rw [hsf] at hzf'; rw [hcs_b] at hzb'
          rcases lt_trichotomy y (b + (cycleEps R e b t)) with hlt | heq | hgt
          · have hx1 := hzf'.2.2 hlt
            have hx2 := hzb'.2.2 hlt
            have heq' : (cs.val : ℝ) + 1 - (55 / 100 : ℝ) * ((y - b) / (cycleEps R e b t)) =
                (cs.val : ℝ) + (55 / 100 : ℝ) * ((y - b) / (cycleEps R e b t)) := by
              rw [← hx1, ← hx2]; exact hxfb
            have hfrac : (y - b) / (cycleEps R e b t) = 10 / 11 := by linarith
            have hy_eq : y - b = (10 / 11 : ℝ) * (cycleEps R e b t) := by
              rw [← hfrac, div_mul_cancel₀ _ hε_pos.ne']
            simp only [slabY, hev, ↓reduceIte]; linarith
          · linarith [hzf'.2.1 heq, hzb'.2.1 heq]
          · linarith [(hzf'.1 hgt).2, (hzb'.1 hgt).1]
        · have hzf' := hzf.2 (by rw [hsf]; exact hev)
          have hzb' := hzb.2 (by rw [hsb, hpar]; exact hev)
          rw [hsf] at hzf'; rw [hcs_b] at hzb'
          rcases lt_trichotomy y (t - (cycleEps R e b t)) with hlt | heq | hgt
          · linarith [(hzf'.1 hlt).2, (hzb'.1 hlt).1]
          · linarith [hzf'.2.1 heq, hzb'.2.1 heq]
          · have hx1 := hzf'.2.2 hgt
            have hx2 := hzb'.2.2 hgt
            have heq' : (cs.val : ℝ) + 1 - (55 / 100 : ℝ) * ((t - y) / (cycleEps R e b t)) =
                (cs.val : ℝ) + (55 / 100 : ℝ) * ((t - y) / (cycleEps R e b t)) := by
              rw [← hx1, ← hx2]; exact hxfb
            have hfrac : (t - y) / (cycleEps R e b t) = 10 / 11 := by linarith
            have hy_eq : t - y = (10 / 11 : ℝ) * (cycleEps R e b t) := by
              rw [← hfrac, div_mul_cancel₀ _ hε_pos.ne']
            simp only [slabY, hev, ↓reduceIte]; linarith
      obtain ⟨cs, ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩⟩ :=
        cycleEdgeCurve_cross_char hctx y i₁ i₂ hi_ne hlo₁ hhi₁ hlo₂ hhi₂ hx'
      · have hi1 : i₁ = fwdLast cs := Fin.ext ha1
        have hi2 : i₂ = bwdLast cs := Fin.ext ha2
        subst hi1; subst hi2
        exact ⟨cs, Prod.ext (by dsimp [slabPair]; rw [hs₁, hs₂])
          (hy_uniq cs hlo₁ hhi₁ hlo₂ hhi₂ hx').symm⟩
      · have hi1 : i₁ = bwdLast cs := Fin.ext ha1
        have hi2 : i₂ = fwdLast cs := Fin.ext ha2
        subst hi1; subst hi2
        exact ⟨cs, Prod.ext (by dsimp [slabPair]; rw [hs₁, hs₂, Sym2.eq_swap])
          (hy_uniq cs hlo₂ hhi₂ hlo₁ hhi₁ hx'.symm).symm⟩
    · -- Every `slabPair cs` crosses at `slabY cs`.
      rintro ⟨cs, hpt⟩
      rcases Prod.mk.inj hpt with ⟨rfl, rfl⟩
      have hne_pair : s(e (fwdLast cs), e ((cycleNextI hm) (fwdLast cs))) ≠
          s(e (bwdLast cs), e ((cycleNextI hm) (bwdLast cs))) := fun h ↦ by
        have := congrArg (cycleSeg c) (hedge_tail_uniq _ _ h)
        rw [(hfwdLast_seg cs).1, (hbwdLast_seg cs).1] at this; omega
      have hbc_f := hbent_conds (fwdLast cs)
      have hbc_b := hbent_conds (bwdLast cs)
      obtain ⟨hsf, hlf⟩ := hfwdLast_seg cs
      obtain ⟨hsb, hlb⟩ := hbwdLast_seg cs
      have hstep_b : (2 * k - 2 - cs.val) + 1 = 2 * k - 1 - cs.val := by omega
      have hpar : (2 * k - 2 - cs.val) % 2 = cs.val % 2 := by omega
      have hsf_lt : (cycleSeg c) (fwdLast cs) < 2 * k - 1 := by omega
      have hsb_ge : k ≤ (cycleSeg c) (bwdLast cs) := by omega
      have hsb_lt : (cycleSeg c) (bwdLast cs) < 2 * k - 1 := by omega
      have hcs_b : 2 * k - 2 - (cycleSeg c) (bwdLast cs) = cs.val := by rw [hsb]; omega
      by_cases hev : cs.val % 2 = 0
      · have hsy : slabY cs = b + (10 / 11 : ℝ) * (cycleEps R e b t) := by simp [slabY, hev]
        rw [hsy]
        let yStar : ℝ := b + (10 / 11 : ℝ) * (cycleEps R e b t)
        obtain ⟨hjf_b, hif_gt⟩ :=
          (hbc_f.1 ⟨by rw [hsf]; exact hlf, hsf_lt⟩).1 (by rw [hsf]; exact hev)
        obtain ⟨hjb_b, hib_gt⟩ := (hbc_b.1 ⟨by rw [hsb, hstep_b]; exact hlb, hsb_lt⟩).1
          (by rw [hsb, hpar]; exact hev)
        clear hbc_f hbc_b
        have hlo_f : R.lo (e (fwdLast cs)) (e ((cycleNextI hm) (fwdLast cs))) < yStar := by
          rw [ReebGraph.lo_eq_min, hjf_b, min_eq_right (by linarith only [hif_gt, hε_pos])]
          dsimp [yStar]; linarith only [hε_pos]
        have hhi_f : yStar < R.hi (e (fwdLast cs)) (e ((cycleNextI hm) (fwdLast cs))) := by
          rw [ReebGraph.hi_eq_max, hjf_b, max_eq_left (by linarith only [hif_gt, hε_pos])]
          dsimp [yStar]; linarith only [hif_gt, hε_pos]
        have hlo_b : R.lo (e (bwdLast cs)) (e ((cycleNextI hm) (bwdLast cs))) < yStar := by
          rw [ReebGraph.lo_eq_min, hjb_b, min_eq_right (by linarith only [hib_gt, hε_pos])]
          dsimp [yStar]; linarith only [hε_pos]
        have hhi_b : yStar < R.hi (e (bwdLast cs)) (e ((cycleNextI hm) (bwdLast cs))) := by
          rw [ReebGraph.hi_eq_max, hjb_b, max_eq_left (by linarith only [hib_gt, hε_pos])]
          dsimp [yStar]; linarith only [hib_gt, hε_pos]
        rw [D.edgeCrossesAt_mk_iff (hnext_adj (fwdLast cs)) (hnext_adj (bwdLast cs))]
        refine ⟨hne_pair, hlo_f, hhi_f, hlo_b, hhi_b, ?_⟩
        have hy_lt : yStar < b + cycleEps R e b t := by dsimp [yStar]; linarith only [hε_pos]
        have hx1 :=
          (((((cycleEdgeCurve_zone hctx) (fwdLast cs) hlo_f hhi_f).1
            (by rw [hsf]; exact cs.isLt)).2.2.2
            (by rw [hsf]; exact hlf)).1 (by rw [hsf]; exact hev)).2.2 hy_lt
        have hx2 :=
          (((((cycleEdgeCurve_zone hctx) (bwdLast cs) hlo_b hhi_b).2.2.1 hsb_ge
            hsb_lt).2.2.2 (by rw [hsb, hstep_b]; exact hlb)).1
            (by rw [hsb, hpar]; exact hev)).2.2 hy_lt
        rw [hsf] at hx1
        rw [hcs_b] at hx2
        change xEdgeFun _ _ (hnext_adj (fwdLast cs)) yStar =
          xEdgeFun _ _ (hnext_adj (bwdLast cs)) yStar
        rw [hxEdge_eq (hnext_adj (fwdLast cs)) (fwdLast cs) rfl,
          hxEdge_eq (hnext_adj (bwdLast cs)) (bwdLast cs) rfl, hx1, hx2]
        have hnum : yStar - b = (10 / 11 : ℝ) * (cycleEps R e b t) := by dsimp [yStar]; ring
        rw [hnum]; field_simp [hε_pos.ne']; ring
      · have hsy : slabY cs = t - (10 / 11 : ℝ) * (cycleEps R e b t) := by simp [slabY, hev]
        rw [hsy]
        let yStar : ℝ := t - (10 / 11 : ℝ) * (cycleEps R e b t)
        obtain ⟨hjf_t, hif_lt⟩ :=
          (hbc_f.1 ⟨by rw [hsf]; exact hlf, hsf_lt⟩).2 (by rw [hsf]; exact hev)
        obtain ⟨hjb_t, hib_lt⟩ := (hbc_b.1 ⟨by rw [hsb, hstep_b]; exact hlb, hsb_lt⟩).2
          (by rw [hsb, hpar]; exact hev)
        clear hbc_f hbc_b
        have hlo_f : R.lo (e (fwdLast cs)) (e ((cycleNextI hm) (fwdLast cs))) < yStar := by
          rw [ReebGraph.lo_eq_min, hjf_t, min_eq_left (by linarith only [hif_lt, hε_pos])]
          dsimp [yStar]; linarith only [hif_lt, hε_pos]
        have hhi_f : yStar < R.hi (e (fwdLast cs)) (e ((cycleNextI hm) (fwdLast cs))) := by
          rw [ReebGraph.hi_eq_max, hjf_t, max_eq_right (by linarith only [hif_lt, hε_pos])]
          dsimp [yStar]; linarith only [hε_pos]
        have hlo_b : R.lo (e (bwdLast cs)) (e ((cycleNextI hm) (bwdLast cs))) < yStar := by
          rw [ReebGraph.lo_eq_min, hjb_t, min_eq_left (by linarith only [hib_lt, hε_pos])]
          dsimp [yStar]; linarith only [hib_lt, hε_pos]
        have hhi_b : yStar < R.hi (e (bwdLast cs)) (e ((cycleNextI hm) (bwdLast cs))) := by
          rw [ReebGraph.hi_eq_max, hjb_t, max_eq_right (by linarith only [hib_lt, hε_pos])]
          dsimp [yStar]; linarith only [hε_pos]
        rw [D.edgeCrossesAt_mk_iff (hnext_adj (fwdLast cs)) (hnext_adj (bwdLast cs))]
        refine ⟨hne_pair, hlo_f, hhi_f, hlo_b, hhi_b, ?_⟩
        have hy_gt : t - cycleEps R e b t < yStar := by dsimp [yStar]; linarith only [hε_pos]
        have hx1 :=
          (((((cycleEdgeCurve_zone hctx) (fwdLast cs) hlo_f hhi_f).1
            (by rw [hsf]; exact cs.isLt)).2.2.2
            (by rw [hsf]; exact hlf)).2 (by rw [hsf]; exact hev)).2.2 hy_gt
        have hx2 :=
          (((((cycleEdgeCurve_zone hctx) (bwdLast cs) hlo_b hhi_b).2.2.1 hsb_ge
            hsb_lt).2.2.2 (by rw [hsb, hstep_b]; exact hlb)).2
            (by rw [hsb, hpar]; exact hev)).2.2 hy_gt
        rw [hsf] at hx1
        rw [hcs_b] at hx2
        change xEdgeFun _ _ (hnext_adj (fwdLast cs)) yStar =
          xEdgeFun _ _ (hnext_adj (bwdLast cs)) yStar
        rw [hxEdge_eq (hnext_adj (fwdLast cs)) (fwdLast cs) rfl,
          hxEdge_eq (hnext_adj (bwdLast cs)) (bwdLast cs) rfl, hx1, hx2]
        have hnum : t - yStar = (10 / 11 : ℝ) * (cycleEps R e b t) := by dsimp [yStar]; ring
        rw [hnum]; field_simp [hε_pos.ne']; ring
  rw [ReebDrawing.crossingCount_eq_encard, hcross_eq, ← Set.image_univ,
    hslab_inj.injOn.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]

/-- **Theorem `thm:cycle-drawing` (`main.tex:863-866`)**: every cycle Reeb graph `R` with top-down
iteration number `k = topDownIterationNumber R hC` admits a Reeb drawing with **exact crossing
count `k - 1`**. -/
theorem exists_cycle_drawing {V : Type*} (R : ReebGraph V) (hC : IsCycleGraph R.graph) :
    ∃ D : ReebDrawing R, D.crossingCount = ((topDownIterationNumber R hC - 1 : ℕ) : ℕ∞) := by
  obtain ⟨m, hm, e, b, t, he, hbt_bounds, hbt, c, hc0, hc_mono, hc_ht, hdown_int, hup_int, hwrap⟩ :=
    exists_greedy_topDown_decomposition R hC
  exact exists_cycle_drawing_of_hyp
    ⟨hm, he, hbt_bounds, hbt, topDownIterationNumber_pos R hC, hc0, hc_mono, hc_ht, hdown_int,
      hup_int, hwrap⟩

/-- Non-vacuity witness: a 4-vertex alternating cycle `C_4` (bowtie with `n = 2`) has top-down
iteration number `2` and admits a Reeb drawing with `1` crossing. -/
theorem exists_nondegenerate_cycle_k2 :
    ∃ (R : ReebGraph (Fin 4)) (hC : IsCycleGraph R.graph),
      topDownIterationNumber R hC = 2 ∧ ∃ D : ReebDrawing R, D.crossingCount = 1 := by
  let R : ReebGraph (Fin 4) :=
    { graph :=
        { Adj := fun i j ↦ (i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val
          symm := ⟨fun _ _ h ↦ h.symm⟩
          loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩ }
      height := fun i ↦ if i.val % 2 = 0 then 1 else 0
      height_ne_of_adj := fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp at h ⊢ }
  have hC : IsCycleGraph R.graph :=
    isCycleGraph_iff.mpr ⟨4, by omega, Equiv.refl _, fun _ _ ↦ Iff.rfl⟩
  have h2 : HasAlternatingExtremalSeq R 2 := by
    rw [hasAlternatingExtremalSeq_iff]
    refine ⟨by omega, 4, by omega, Equiv.refl _, 0, 1, fun _ _ ↦ Iff.rfl,
      fun v ↦ by fin_cases v <;> simp [R], by norm_num, id, strictMono_id,
      fun r ↦ by fin_cases r <;> simp [R]⟩
  have hk_ge : 2 ≤ topDownIterationNumber R hC := le_topDownIterationNumber R hC h2
  have hk_le : topDownIterationNumber R hC ≤ 2 := by
    obtain ⟨_, m', _, e', _, _, _, _, _, idx, hmono, _⟩ :=
      hasAlternatingExtremalSeq_iff.mp (hasAlternatingExtremalSeq_topDownIterationNumber R hC)
    have hm' : m' = 4 := by simpa using Fintype.card_congr e'
    have hle := Fintype.card_le_of_injective idx hmono.injective
    simp only [Fintype.card_fin] at hle; omega
  have hk_eq : topDownIterationNumber R hC = 2 := le_antisymm hk_le hk_ge
  obtain ⟨D, hD⟩ := exists_cycle_drawing R hC
  exact ⟨R, hC, hk_eq, D, by simpa [hk_eq] using hD⟩

end

end Papers.arxiv_2504_21329

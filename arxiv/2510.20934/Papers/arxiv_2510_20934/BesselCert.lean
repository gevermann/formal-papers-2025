module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Gonçalves, João Paulo Ferreira,
   "On a Sharp Fourier Extension Inequality on the Circle with Lacunary Spectrum",
   arXiv:2510.20934, https://arxiv.org/abs/2510.20934v1, DOI: https://doi.org/10.1112/mtk.70139.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20934.BesselEval

import PaperLib.Analysis.SpecialFunctions.BesselCardinal.ZeroBounds
import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
import PaperLib.Analysis.SpecialFunctions.BesselMcMahon
import PaperLib.Analysis.SpecialFunctions.BesselSextic.TurningPoint
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Certified Zero Isolation and Recurrence / Sub-Turning Riccati Checkers

This module proves strip uniqueness for `Real.besselJNatZero 1 r` on `[r π, (r + 1) π]` and builds
computable Boolean checkers `checkZeroNode` and `evalAndCheckCell` certifying enclosures of
$j_{1, r}$, $1 / J_0(j_{1, r})^2$, and $J_p(j_{1, r} / 3)^2$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_20934.besselJNatZero_one_lt_succ_mul_pi`,
  `Papers.arxiv_2510_20934.besselJNatZero_one_mem_Ioo`.
- `Papers.arxiv_2510_20934.checkZeroNode`, `Papers.arxiv_2510_20934.checkZeroNode_sound`.
- `Papers.arxiv_2510_20934.evalAndCheckCell`, `Papers.arxiv_2510_20934.evalAndCheckCell_sound`.

## Source correspondence

Supports the certified Grozev–Rahman quadrature evaluation for Lemma 7 and
Lemma 8 of `SFE.tex` (`arXiv:2510.20934v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_20934

open Filter Set
open scoped Nat Topology Real

private lemma abs_besselJ_zero_sub_le (a b : ℝ) :
    |Real.besselJ 0 a - Real.besselJ 0 b| ≤ |a - b| := by
  have hd : ∀ t : ℝ, DifferentiableAt ℝ (Real.besselJ 0) t := fun t ↦ by
    simpa using (Real.analyticAt_besselJ_natCast 0 t).differentiableAt
  have hbound : ∀ t : ℝ, ‖deriv (Real.besselJ 0) t‖ ≤ (1 : ℝ) := fun t ↦ by
    rw [Real.deriv_besselJ_zero_eq_neg_besselJ_one, Real.norm_eq_abs, abs_neg]
    simpa using Real.abs_besselJ_int_le_one 1 t
  simpa [Real.norm_eq_abs, one_mul] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ hd t) (fun t _ ↦ hbound t) convex_univ (mem_univ b) (mem_univ a)

private lemma abs_besselJ_one_sub_le (a b : ℝ) :
    |Real.besselJ 1 a - Real.besselJ 1 b| ≤ |a - b| := by
  have hd : ∀ t : ℝ, DifferentiableAt ℝ (Real.besselJ 1) t := fun t ↦ by
    simpa using (Real.hasDerivAt_besselJ_int 1 t).differentiableAt
  have hbound : ∀ t : ℝ, ‖deriv (Real.besselJ 1) t‖ ≤ (1 : ℝ) := fun t ↦ by
    have h1 := (Real.hasDerivAt_besselJ_int 1 t).deriv
    simp only [Int.cast_one] at h1
    rw [h1, Real.norm_eq_abs, abs_div, show |(2 : ℝ)| = 2 by norm_num,
      show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num]
    have hb0 : |Real.besselJ 0 t| ≤ 1 := by simpa using Real.abs_besselJ_int_le_one 0 t
    have hb2 : |Real.besselJ 2 t| ≤ 1 := by simpa using Real.abs_besselJ_int_le_one 2 t
    have htri : |Real.besselJ 0 t - Real.besselJ 2 t| ≤
        |Real.besselJ 0 t| + |Real.besselJ 2 t| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le (Real.besselJ 0 t) (-Real.besselJ 2 t)
    linarith
  simpa [Real.norm_eq_abs, one_mul] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ hd t) (fun t _ ↦ hbound t) convex_univ (mem_univ b) (mem_univ a)

/-- Upper strip bound `besselJNatZero 1 r < (r + 1) * π` for all `r : ℕ`. -/
theorem besselJNatZero_one_lt_succ_mul_pi (r : ℕ) :
    Real.besselJNatZero 1 r < ((r : ℝ) + 1) * π := by
  cases r with
  | zero => simp [Real.pi_pos]
  | succ k =>
    have hint := (Real.besselJNatZero_lt_succ_order_lt_succ 0 (Nat.succ_pos k)).2
    have h0 := Real.besselJOrderZero_lt_mul_pi (ν := 0) (by norm_num) (by norm_num)
      (m := k + 2) (by omega)
    have hcast := Real.besselJOrderZero_natCast 0 (k + 2)
    simp only [Nat.cast_zero] at hcast
    rw [hcast] at h0
    have hgoal : ((k.succ : ℝ) + 1) * π = ((k + 2 : ℕ) : ℝ) * π := by push_cast; ring
    rw [hgoal]
    exact hint.trans h0

/-- Sign-change certification of `j_{1, r}` in `[r * π, (r + 1) * π]`. -/
theorem besselJNatZero_one_mem_Ioo {r : ℕ} (hr : 1 ≤ r) {a b : ℝ}
    (ha : (r : ℝ) * π ≤ a) (hab : a < b) (hb : b ≤ ((r : ℝ) + 1) * π)
    (hsign : Real.besselJ 1 a * Real.besselJ 1 b < 0) :
    a < Real.besselJNatZero 1 r ∧ Real.besselJNatZero 1 r < b := by
  have ha_pos : 0 < a := lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr (by omega)) Real.pi_pos) ha
  have hcont : ContinuousOn (Real.besselJ 1) (Icc a b) :=
    (show Real.besselJ 1 = Real.besselJ ((1 : ℕ) : ℝ) by norm_num) ▸
      (Real.continuous_besselJ_natCast 1).continuousOn
  have hz_ex : ∃ z ∈ Icc a b, Real.besselJ 1 z = 0 := by
    by_cases hJa : Real.besselJ 1 a < 0
    · have hJb : 0 < Real.besselJ 1 b := by nlinarith
      exact intermediate_value_Icc hab.le hcont ⟨hJa.le, hJb.le⟩
    · push Not at hJa
      have hJa_pos : 0 < Real.besselJ 1 a := lt_of_le_of_ne hJa fun h ↦ by
        rw [← h, zero_mul] at hsign; exact hsign.false
      have hJb : Real.besselJ 1 b < 0 := by nlinarith
      exact intermediate_value_Icc' hab.le hcont ⟨hJb.le, hJa_pos.le⟩
  obtain ⟨z, hz, hJz⟩ := hz_ex
  have hz_gt : a < z := lt_of_le_of_ne hz.1 fun h ↦ by
    rw [h, hJz, zero_mul] at hsign; exact hsign.false
  have hz_lt : z < b := lt_of_le_of_ne hz.2 fun h ↦ by
    rw [← h, hJz, mul_zero] at hsign; exact hsign.false
  have hz1 : Real.besselJ ((1 : ℕ) : ℝ) z = 0 := by simpa using hJz
  obtain ⟨s, _, rfl⟩ :=
    (Real.besselJ_natCast_eq_zero_iff_exists_besselJNatZero 1 (ha_pos.trans hz_gt)).mp hz1
  have hsr : s = r := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := besselJNatZero_one_lt_succ_mul_pi s
      have h2 : ((s : ℝ) + 1) * π ≤ (r : ℝ) * π :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : s + 1 ≤ r)) Real.pi_pos.le
      linarith
    · have h1 := Real.pi_mul_le_besselJNatZero_one s
      have h2 : ((r : ℝ) + 1) * π ≤ (s : ℝ) * π :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : r + 1 ≤ s)) Real.pi_pos.le
      linarith
  subst hsr
  exact ⟨hz_gt, hz_lt⟩

/-- Boolean certificate checker for a positive zero `j_{1, r}` (`r ≥ 1`) and weight
`1 / J_0(j_{1, r})^2` at scale `10 ^ 7`. -/
def checkZeroNode (r jaLo sJ wLo wHi : ℕ) : Bool :=
  let j1a := besselEvalIv true jaLo sJ
  let j1b := besselEvalIv true (jaLo + 3000) sJ
  let j0 := besselEvalIv false jaLo sJ
  let j0Wide : ℤ × ℤ := (j0.1 - 3000, j0.2 + 3000)
  let sq := sqIvZ j0Wide
  decide (1 ≤ r ∧ r * piHiNat < jaLo ∧ jaLo + 3000 < (r + 1) * piLoNat ∧
    ((j1a.2 < 0 ∧ 0 < j1b.1) ∨ (0 < j1a.1 ∧ j1b.2 < 0)) ∧
    0 < sq.1 ∧
    wLo * sq.2 ≤ 10 ^ 7 * certScale * certScale ∧
    10 ^ 7 * certScale * certScale ≤ wHi * sq.1)

/-- Soundness of `checkZeroNode`. -/
theorem checkZeroNode_sound {r jaLo sJ wLo wHi : ℕ}
    (h : checkZeroNode r jaLo sJ wLo wHi = true) :
    ((jaLo : ℝ) / (certScale : ℝ) < Real.besselJNatZero 1 r ∧
      Real.besselJNatZero 1 r < ((jaLo + 3000 : ℕ) : ℝ) / (certScale : ℝ)) ∧
    ((wLo : ℝ) / 10 ^ 7 ≤ 1 / Real.besselJ 0 (Real.besselJNatZero 1 r) ^ 2 ∧
      1 / Real.besselJ 0 (Real.besselJNatZero 1 r) ^ 2 ≤ (wHi : ℝ) / 10 ^ 7) := by
  unfold checkZeroNode at h
  simp only [decide_eq_true_eq] at h
  rcases h with ⟨hr1, hlo_pi, hhi_pi, hsign, hsq_pos, hw_lo, hw_hi⟩
  have hS := certScale_pos
  rcases pi_bounds_nat with ⟨hpi_lo, hpi_hi⟩
  set a : ℝ := (jaLo : ℝ) / certScale
  set b : ℝ := ((jaLo + 3000 : ℕ) : ℝ) / certScale
  have hab : a < b := div_lt_div_of_pos_right (by exact_mod_cast (by omega : jaLo < jaLo + 3000)) hS
  have ha_pi : (r : ℝ) * π ≤ a := by
    calc (r : ℝ) * π ≤ (r : ℝ) * ((piHiNat : ℝ) / certScale) :=
          mul_le_mul_of_nonneg_left hpi_hi.le (Nat.cast_nonneg r)
      _ = ((r * piHiNat : ℕ) : ℝ) / certScale := by push_cast; ring
      _ ≤ a := div_le_div_of_nonneg_right (by exact_mod_cast hlo_pi.le) hS.le
  have hb_pi : b ≤ ((r : ℝ) + 1) * π := by
    calc b ≤ (((r + 1) * piLoNat : ℕ) : ℝ) / certScale :=
          div_le_div_of_nonneg_right (by exact_mod_cast hhi_pi.le) hS.le
      _ = ((r : ℝ) + 1) * ((piLoNat : ℝ) / certScale) := by push_cast; ring
      _ ≤ ((r : ℝ) + 1) * π := mul_le_mul_of_nonneg_left hpi_lo.le (by positivity)
  have hj1a := besselEvalIv_sound true jaLo sJ
  have hj1b := besselEvalIv_sound true (jaLo + 3000) sJ
  simp only [↓reduceIte] at hj1a hj1b
  have hprod_neg : Real.besselJ 1 a * Real.besselJ 1 b < 0 := by
    rcases hsign with ⟨ha_neg, hb_pos⟩ | ⟨ha_pos, hb_neg⟩
    · exact mul_neg_of_neg_of_pos
        (hj1a.2.trans_lt (div_neg_of_neg_of_pos (by exact_mod_cast ha_neg) hS))
        ((div_pos (by exact_mod_cast hb_pos) hS).trans_le hj1b.1)
    · exact mul_neg_of_pos_of_neg
        ((div_pos (by exact_mod_cast ha_pos) hS).trans_le hj1a.1)
        (hj1b.2.trans_lt (div_neg_of_neg_of_pos (by exact_mod_cast hb_neg) hS))
  have hj_mem := besselJNatZero_one_mem_Ioo hr1 ha_pi hab hb_pi hprod_neg
  refine ⟨hj_mem, ?_⟩
  set j := Real.besselJNatZero 1 r
  have hj0_a := besselEvalIv_sound false jaLo sJ
  simp only [Bool.false_eq_true, ↓reduceIte] at hj0_a
  have hja_diff : |j - a| ≤ 3000 / certScale := by
    rw [abs_of_pos (sub_pos.mpr hj_mem.1)]
    have : b - a = 3000 / certScale := by dsimp only [a, b]; push_cast; ring
    linarith [hj_mem.2]
  have hja_lip := (abs_besselJ_zero_sub_le j a).trans hja_diff
  rw [abs_le] at hja_lip
  set j0 := besselEvalIv false jaLo sJ
  set j0Wide : ℤ × ℤ := (j0.1 - 3000, j0.2 + 3000)
  have hj0_iv : (j0Wide.1 : ℝ) ≤ Real.besselJ 0 j * certScale ∧
      Real.besselJ 0 j * certScale ≤ (j0Wide.2 : ℝ) := by
    dsimp only [j0Wide]
    constructor
    · refine (div_le_iff₀ hS).mp ?_
      rw [Int.cast_sub, Int.cast_ofNat, sub_div]; linarith [hj0_a.1, hja_lip.1]
    · refine (le_div_iff₀ hS).mp ?_
      rw [Int.cast_add, Int.cast_ofNat, add_div]; linarith [hj0_a.2, hja_lip.2]
  have hsq := mem_sqIvZ hj0_iv
  rw [mul_pow] at hsq
  have hJ0_sq_pos : 0 < Real.besselJ 0 j ^ 2 :=
    sq_pos_of_ne_zero (Real.besselJ_zero_besselJNatZero_one_ne_zero r)
  constructor
  · rw [div_le_div_iff₀ (by norm_num) hJ0_sq_pos, one_mul]
    have hnat : (wLo : ℝ) * ((sqIvZ j0Wide).2 : ℝ) ≤ 10 ^ 7 * (certScale : ℝ) ^ 2 := by
      have : (wLo : ℝ) * ((sqIvZ j0Wide).2 : ℝ) ≤
          10 ^ 7 * (certScale : ℝ) * certScale := by exact_mod_cast hw_lo
      linarith [show 10 ^ 7 * (certScale : ℝ) * certScale = 10 ^ 7 * (certScale : ℝ) ^ 2 by ring]
    have hm := mul_le_mul_of_nonneg_left hsq.2 (Nat.cast_nonneg wLo)
    have hcomb : (wLo : ℝ) * (Real.besselJ 0 j ^ 2 * (certScale : ℝ) ^ 2) ≤
        10 ^ 7 * (certScale : ℝ) ^ 2 := hm.trans hnat
    have hcanc : (wLo : ℝ) * (Real.besselJ 0 j ^ 2 * (certScale : ℝ) ^ 2) =
        ((wLo : ℝ) * Real.besselJ 0 j ^ 2) * (certScale : ℝ) ^ 2 := by ring
    rw [hcanc] at hcomb
    exact le_of_mul_le_mul_right hcomb (sq_pos_of_pos hS)
  · rw [div_le_div_iff₀ hJ0_sq_pos (by norm_num), one_mul]
    have hnat : 10 ^ 7 * (certScale : ℝ) ^ 2 ≤ (wHi : ℝ) * ((sqIvZ j0Wide).1 : ℝ) := by
      have : 10 ^ 7 * (certScale : ℝ) * certScale ≤
          (wHi : ℝ) * ((sqIvZ j0Wide).1 : ℝ) := by exact_mod_cast hw_hi
      linarith [show 10 ^ 7 * (certScale : ℝ) * certScale = 10 ^ 7 * (certScale : ℝ) ^ 2 by ring]
    have hm := mul_le_mul_of_nonneg_left hsq.1 (Nat.cast_nonneg wHi)
    have hcomb : 10 ^ 7 * (certScale : ℝ) ^ 2 ≤
        (wHi : ℝ) * (Real.besselJ 0 j ^ 2 * (certScale : ℝ) ^ 2) := hnat.trans hm
    have hcanc : (wHi : ℝ) * (Real.besselJ 0 j ^ 2 * (certScale : ℝ) ^ 2) =
        ((wHi : ℝ) * Real.besselJ 0 j ^ 2) * (certScale : ℝ) ^ 2 := by ring
    rw [hcanc] at hcomb
    exact le_of_mul_le_mul_right hcomb (sq_pos_of_pos hS)

/-- Downcasts a `certScale` signed interval `u : ℤ × ℤ` (`u.1 / S ≤ v ≤ u.2 / S`) to a `10 ^ 9`
squared `ℕ × ℕ` interval `(qLo, qHi)` enclosing `v ^ 2 * 10 ^ 9`. -/
def downcastSq1e9 (u : ℤ × ℤ) : ℕ × ℕ :=
  let sq := sqIvZ u
  let d : ℕ := 10 ^ 31
  (sq.1 / d, (sq.2 + d - 1) / d)

private lemma downcastSq1e9_sound {v : ℝ} {u : ℤ × ℤ}
    (hu : (u.1 : ℝ) / (certScale : ℝ) ≤ v ∧ v ≤ (u.2 : ℝ) / (certScale : ℝ)) :
    ((downcastSq1e9 u).1 : ℝ) / 10 ^ 9 ≤ v ^ 2 ∧
      v ^ 2 ≤ ((downcastSq1e9 u).2 : ℝ) / 10 ^ 9 := by
  have hS := certScale_pos
  have hsq := mem_sqIvZ ⟨(div_le_iff₀ hS).mp hu.1, (le_div_iff₀ hS).mp hu.2⟩
  rw [mul_pow] at hsq
  dsimp only [downcastSq1e9]
  set sq := sqIvZ u
  have hd_eq := certScale_sq_eq
  constructor
  · have h1R : ((sq.1 / 10 ^ 31 : ℕ) : ℝ) * (10 ^ 31 : ℝ) ≤ (sq.1 : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self sq.1 (10 ^ 31)
    rw [div_le_iff₀ (by norm_num)]
    have hm := h1R.trans hsq.1
    rw [hd_eq] at hm; nlinarith
  · have h2R : (sq.2 : ℝ) ≤ (((sq.2 + 10 ^ 31 - 1) / 10 ^ 31 : ℕ) : ℝ) * (10 ^ 31 : ℝ) := by
      exact_mod_cast le_ceilDiv_mul sq.2 (by norm_num : 0 < 10 ^ 31)
    rw [le_div_iff₀ (by norm_num)]
    have hm := hsq.2.trans h2R
    rw [hd_eq] at hm; nlinarith

/-- Degree-8 lower polynomial `40320 * 10 ^ 16 * ∑_{k = 0}^8 (uM / 100)^k / k!`. -/
def expPoly8Num (uM : ℕ) : ℕ :=
  let c : ℕ := 100
  40320 * c ^ 8 +
  40320 * c ^ 7 * uM +
  20160 * c ^ 6 * uM ^ 2 +
  6720 * c ^ 5 * uM ^ 3 +
  1680 * c ^ 4 * uM ^ 4 +
  336 * c ^ 3 * uM ^ 5 +
  56 * c ^ 2 * uM ^ 6 +
  8 * c * uM ^ 7 +
  uM ^ 8

private lemma expPoly8Num_le_exp (uM : ℕ) :
    (expPoly8Num uM : ℝ) / (40320 * 10 ^ 16 : ℝ) ≤ Real.exp ((uM : ℝ) / 100) := by
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (uM : ℝ) / 100) 9)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one]
  dsimp only [expPoly8Num]
  norm_num [Nat.factorial]
  ring_nf
  exact le_rfl

/-- Evaluates and certifies a single `(r, p)` cell via point evaluation (`p ≤ 1`), three-term
recurrence (`recMode = true`), or sub-turning Riccati decay (`recMode = false`, `p ≥ 8`). -/
def evalAndCheckCell (jaLo sT p : ℕ) (recMode : Bool) (curr prev0 prev1 : ℤ × ℤ) :
    Bool × (ℕ × ℕ) :=
  let tLo : ℕ := jaLo / 3
  if p == 0 then
    let iv := besselEvalIv false tLo sT
    (decide (curr.1 ≤ iv.1 - 1001 ∧ iv.2 + 1001 ≤ curr.2), downcastSq1e9 curr)
  else if p == 1 then
    let iv := besselEvalIv true tLo sT
    (decide (curr.1 ≤ iv.1 - 1001 ∧ iv.2 + 1001 ≤ curr.2), downcastSq1e9 curr)
  else if recMode then
    let jIv : ℤ × ℤ := ((jaLo : ℤ), ((jaLo + 3000 : ℕ) : ℤ))
    let term1 : ℤ × ℤ :=
      (6 * ((p - 1 : ℕ) : ℤ) * (certScale : ℤ) * prev1.1,
       6 * ((p - 1 : ℕ) : ℤ) * (certScale : ℤ) * prev1.2)
    let term0 := mulIvZ jIv prev0
    let rhs : ℤ × ℤ := (term1.1 - term0.2, term1.2 - term0.1)
    let ok := decide (0 < jaLo ∧
      ((curr.1 ≤ 0 ∧ curr.1 * (jaLo : ℤ) ≤ rhs.1) ∨
       (0 ≤ curr.1 ∧ curr.1 * ((jaLo + 3000 : ℕ) : ℤ) ≤ rhs.1)) ∧
      ((curr.2 ≤ 0 ∧ rhs.2 ≤ curr.2 * ((jaLo + 3000 : ℕ) : ℤ)) ∨
       (0 ≤ curr.2 ∧ rhs.2 ≤ curr.2 * (jaLo : ℤ))))
    (ok, downcastSq1e9 curr)
  else
    let uM : ℕ := curr.1.toNat
    let cP : ℕ := curr.2.toNat
    if !decide (8 ≤ p ∧ 0 < jaLo ∧ jaLo + 3000 ≤ 3 * p * certScale) then
      (false, (0, 10 ^ 9))
    else
      let d : ℕ := ((3 * p * certScale - (jaLo + 3000)) * 100) / (3 * certScale)
      let ok := decide (900 * uM * uM * p ≤ 16 * d * d * d ∧
        46656 * 10 ^ 12 ≤ cP * cP * cP * p * p)
      let poly := expPoly8Num uM
      let num : ℕ := cP * 40320 * 10 ^ 19
      (ok, (0, (num + poly - 1) / poly))

/-- Soundness of `evalAndCheckCell`. -/
theorem evalAndCheckCell_sound {jaLo sT p : ℕ} {recMode : Bool} {curr prev0 prev1 : ℤ × ℤ}
    {j : ℝ}
    (hj : (jaLo : ℝ) / (certScale : ℝ) < j ∧ j < ((jaLo + 3000 : ℕ) : ℝ) / (certScale : ℝ))
    (hp0 : 2 ≤ p → recMode = true →
      (prev0.1 : ℝ) / (certScale : ℝ) ≤ Real.besselJ (((p - 2 : ℕ) : ℝ)) (j / 3) ∧
      Real.besselJ (((p - 2 : ℕ) : ℝ)) (j / 3) ≤ (prev0.2 : ℝ) / (certScale : ℝ))
    (hp1 : 2 ≤ p → recMode = true →
      (prev1.1 : ℝ) / (certScale : ℝ) ≤ Real.besselJ (((p - 1 : ℕ) : ℝ)) (j / 3) ∧
      Real.besselJ (((p - 1 : ℕ) : ℝ)) (j / 3) ≤ (prev1.2 : ℝ) / (certScale : ℝ))
    (hok : (evalAndCheckCell jaLo sT p recMode curr prev0 prev1).1 = true) :
    let qIv := (evalAndCheckCell jaLo sT p recMode curr prev0 prev1).2
    ((p ≤ 1 ∨ recMode = true) →
      (curr.1 : ℝ) / (certScale : ℝ) ≤ Real.besselJ (p : ℝ) (j / 3) ∧
        Real.besselJ (p : ℝ) (j / 3) ≤ (curr.2 : ℝ) / (certScale : ℝ)) ∧
    ((qIv.1 : ℝ) / 10 ^ 9 ≤ Real.besselJ (p : ℝ) (j / 3) ^ 2 ∧
      Real.besselJ (p : ℝ) (j / 3) ^ 2 ≤ (qIv.2 : ℝ) / 10 ^ 9) := by
  have hS := certScale_pos
  set t : ℝ := j / 3
  set tLo : ℕ := jaLo / 3
  have ht_diff : |t - (tLo : ℝ) / certScale| ≤ 1001 / certScale := by
    have h1 : 3 * tLo ≤ jaLo := Nat.mul_div_le jaLo 3
    have h2 : jaLo + 3000 ≤ 3 * (tLo + 1001) := by omega
    have h1R : (tLo : ℝ) / certScale ≤ t := by
      change (tLo : ℝ) / certScale ≤ j / 3
      calc (tLo : ℝ) / certScale = (3 * (tLo : ℝ)) / (3 * certScale) := by ring
        _ ≤ (jaLo : ℝ) / (3 * certScale) :=
            div_le_div_of_nonneg_right (by exact_mod_cast h1) (by positivity)
        _ = ((jaLo : ℝ) / certScale) / 3 := by ring
        _ ≤ j / 3 := by linarith [hj.1]
    have h2R : t ≤ ((tLo + 1001 : ℕ) : ℝ) / certScale := by
      change j / 3 ≤ ((tLo + 1001 : ℕ) : ℝ) / certScale
      calc j / 3 ≤ (((jaLo + 3000 : ℕ) : ℝ) / certScale) / 3 := by linarith [hj.2]
        _ = ((jaLo + 3000 : ℕ) : ℝ) / (3 * certScale) := by ring
        _ ≤ (3 * ((tLo + 1001 : ℕ) : ℝ)) / (3 * certScale) :=
            div_le_div_of_nonneg_right (by exact_mod_cast h2) (by positivity)
        _ = ((tLo + 1001 : ℕ) : ℝ) / certScale := by ring
    rw [abs_of_nonneg (sub_nonneg.mpr h1R)]
    have : ((tLo + 1001 : ℕ) : ℝ) / certScale - (tLo : ℝ) / certScale = 1001 / certScale := by
      push_cast; ring
    linarith
  by_cases hp_zero : p = 0
  · subst hp_zero
    unfold evalAndCheckCell at hok ⊢
    simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hok ⊢
    have hev := besselEvalIv_sound false tLo sT
    simp only [Bool.false_eq_true, ↓reduceIte] at hev
    have hlip := (abs_besselJ_zero_sub_le t ((tLo : ℝ) / certScale)).trans ht_diff
    rw [abs_le] at hlip
    have hc : (curr.1 : ℝ) / certScale ≤ Real.besselJ ((0 : ℕ) : ℝ) t ∧
        Real.besselJ ((0 : ℕ) : ℝ) t ≤ (curr.2 : ℝ) / certScale := by
      rw [Nat.cast_zero]
      have h1 :
          (((besselEvalIv false tLo sT).1 - 1001 : ℤ) : ℝ) / certScale ≤ Real.besselJ 0 t := by
        rw [Int.cast_sub, Int.cast_ofNat, sub_div]; linarith [hev.1, hlip.1]
      have h2 :
          Real.besselJ 0 t ≤ (((besselEvalIv false tLo sT).2 + 1001 : ℤ) : ℝ) / certScale := by
        rw [Int.cast_add, Int.cast_ofNat, add_div]; linarith [hev.2, hlip.2]
      exact ⟨(div_le_div_of_nonneg_right (by exact_mod_cast hok.1) hS.le).trans h1,
        h2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hok.2) hS.le)⟩
    exact ⟨fun _ ↦ hc, downcastSq1e9_sound hc⟩
  · by_cases hp_one : p = 1
    · subst hp_one
      unfold evalAndCheckCell at hok ⊢
      simp only [Nat.one_ne_zero, beq_iff_eq, ↓reduceIte, decide_eq_true_eq] at hok ⊢
      have hev := besselEvalIv_sound true tLo sT
      simp only [↓reduceIte] at hev
      have hlip := (abs_besselJ_one_sub_le t ((tLo : ℝ) / certScale)).trans ht_diff
      rw [abs_le] at hlip
      have hc : (curr.1 : ℝ) / certScale ≤ Real.besselJ ((1 : ℕ) : ℝ) t ∧
          Real.besselJ ((1 : ℕ) : ℝ) t ≤ (curr.2 : ℝ) / certScale := by
        rw [Nat.cast_one]
        have h1 :
            (((besselEvalIv true tLo sT).1 - 1001 : ℤ) : ℝ) / certScale ≤ Real.besselJ 1 t := by
          rw [Int.cast_sub, Int.cast_ofNat, sub_div]; linarith [hev.1, hlip.1]
        have h2 :
            Real.besselJ 1 t ≤ (((besselEvalIv true tLo sT).2 + 1001 : ℤ) : ℝ) / certScale := by
          rw [Int.cast_add, Int.cast_ofNat, add_div]; linarith [hev.2, hlip.2]
        exact ⟨(div_le_div_of_nonneg_right (by exact_mod_cast hok.1) hS.le).trans h1,
          h2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hok.2) hS.le)⟩
      exact ⟨fun _ ↦ hc, downcastSq1e9_sound hc⟩
    · have hp_ge2 : 2 ≤ p := by omega
      cases recMode with
      | true =>
        unfold evalAndCheckCell at hok ⊢
        simp only [beq_iff_eq, hp_zero, hp_one, ↓reduceIte, decide_eq_true_eq] at hok ⊢
        rcases hok with ⟨hja_pos, hlo_chk, hhi_chk⟩
        have hj_pos : 0 < j := lt_trans (div_pos (Nat.cast_pos.mpr hja_pos) hS) hj.1
        have hp0' := hp0 hp_ge2 rfl
        have hp1' := hp1 hp_ge2 rfl
        have hrec := Real.two_mul_self_mul_besselJ (((p - 1 : ℕ) : ℝ)) t
        have hrec_mul : j * certScale * (Real.besselJ (p : ℝ) t * certScale) =
            6 * ((p - 1 : ℕ) : ℝ) * certScale *
              (Real.besselJ (((p - 1 : ℕ) : ℝ)) t * certScale) -
            (j * certScale) * (Real.besselJ (((p - 2 : ℕ) : ℝ)) t * certScale) := by
          have hp_add : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by
            rw [Nat.cast_sub (by omega : 1 ≤ p)]; push_cast; ring
          have hp_sub : ((p - 1 : ℕ) : ℝ) - 1 = ((p - 2 : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub hp_ge2]; push_cast; ring
          rw [hp_add, hp_sub] at hrec
          have h3t : 3 * t = j := by dsimp only [t]; ring
          linear_combination -3 * (certScale : ℝ) ^ 2 * hrec -
            (certScale : ℝ) ^ 2 * (Real.besselJ (((p - 2 : ℕ) : ℝ)) t +
              Real.besselJ (p : ℝ) t) * h3t
        set jIv : ℤ × ℤ := ((jaLo : ℤ), ((jaLo + 3000 : ℕ) : ℤ))
        have hj_iv : (jIv.1 : ℝ) ≤ j * certScale ∧ j * certScale ≤ (jIv.2 : ℝ) :=
          ⟨(div_le_iff₀ hS).mp (by simpa only [jIv, Int.cast_natCast] using hj.1.le),
           (le_div_iff₀ hS).mp (by simpa only [jIv, Int.cast_natCast] using hj.2.le)⟩
        have ht0 := mem_mulIvZ hj_iv ⟨(div_le_iff₀ hS).mp hp0'.1, (le_div_iff₀ hS).mp hp0'.2⟩
        have ht1_lo : 6 * ((p - 1 : ℕ) : ℝ) * (certScale : ℝ) * (prev1.1 : ℝ) ≤
            6 * ((p - 1 : ℕ) : ℝ) * certScale *
              (Real.besselJ (((p - 1 : ℕ) : ℝ)) t * certScale) :=
          mul_le_mul_of_nonneg_left ((div_le_iff₀ hS).mp hp1'.1) (by positivity)
        have ht1_hi : 6 * ((p - 1 : ℕ) : ℝ) * certScale *
              (Real.besselJ (((p - 1 : ℕ) : ℝ)) t * certScale) ≤
            6 * ((p - 1 : ℕ) : ℝ) * (certScale : ℝ) * (prev1.2 : ℝ) :=
          mul_le_mul_of_nonneg_left ((le_div_iff₀ hS).mp hp1'.2) (by positivity)
        have hjS_pos : 0 < j * certScale := mul_pos hj_pos hS
        have hc : (curr.1 : ℝ) / certScale ≤ Real.besselJ (p : ℝ) t ∧
            Real.besselJ (p : ℝ) t ≤ (curr.2 : ℝ) / certScale := by
          constructor
          · rw [div_le_iff₀ hS]
            have hmul_le : (curr.1 : ℝ) * (j * certScale) ≤
                j * certScale * (Real.besselJ (p : ℝ) t * certScale) := by
              rw [hrec_mul]
              rcases hlo_chk with ⟨hneg, hle⟩ | ⟨hpos, hle⟩
              · have hc1 : (curr.1 : ℝ) ≤ 0 := by exact_mod_cast hneg
                have h1 := mul_le_mul_of_nonpos_left hj_iv.1 hc1
                have h2 : (curr.1 : ℝ) * (jIv.1 : ℝ) ≤
                    6 * ((p - 1 : ℕ) : ℝ) * certScale * (prev1.1 : ℝ) -
                      ((mulIvZ jIv prev0).2 : ℝ) := by
                  have h := (Int.cast_le (R := ℝ)).mpr hle
                  simpa only [jIv, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
                    Int.cast_natCast] using h
                exact h1.trans (h2.trans (sub_le_sub ht1_lo ht0.2))
              · have hc1 : 0 ≤ (curr.1 : ℝ) := by exact_mod_cast hpos
                have h1 := mul_le_mul_of_nonneg_left hj_iv.2 hc1
                have h2 : (curr.1 : ℝ) * (jIv.2 : ℝ) ≤
                    6 * ((p - 1 : ℕ) : ℝ) * certScale * (prev1.1 : ℝ) -
                      ((mulIvZ jIv prev0).2 : ℝ) := by
                  have h := (Int.cast_le (R := ℝ)).mpr hle
                  simpa only [jIv, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
                    Int.cast_natCast] using h
                exact h1.trans (h2.trans (sub_le_sub ht1_lo ht0.2))
            nlinarith
          · rw [le_div_iff₀ hS]
            have hmul_ge : j * certScale * (Real.besselJ (p : ℝ) t * certScale) ≤
                (curr.2 : ℝ) * (j * certScale) := by
              rw [hrec_mul]
              rcases hhi_chk with ⟨hneg, hle⟩ | ⟨hpos, hle⟩
              · have hc2 : (curr.2 : ℝ) ≤ 0 := by exact_mod_cast hneg
                have h1 := mul_le_mul_of_nonpos_left hj_iv.2 hc2
                have h2 : 6 * ((p - 1 : ℕ) : ℝ) * certScale * (prev1.2 : ℝ) -
                    ((mulIvZ jIv prev0).1 : ℝ) ≤ (curr.2 : ℝ) * (jIv.2 : ℝ) := by
                  have h := (Int.cast_le (R := ℝ)).mpr hle
                  simpa only [jIv, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
                    Int.cast_natCast] using h
                exact (sub_le_sub ht1_hi ht0.1).trans (h2.trans h1)
              · have hc2 : 0 ≤ (curr.2 : ℝ) := by exact_mod_cast hpos
                have h1 := mul_le_mul_of_nonneg_left hj_iv.1 hc2
                have h2 : 6 * ((p - 1 : ℕ) : ℝ) * certScale * (prev1.2 : ℝ) -
                    ((mulIvZ jIv prev0).1 : ℝ) ≤ (curr.2 : ℝ) * (jIv.1 : ℝ) := by
                  have h := (Int.cast_le (R := ℝ)).mpr hle
                  simpa only [jIv, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
                    Int.cast_natCast] using h
                exact (sub_le_sub ht1_hi ht0.1).trans (h2.trans h1)
            nlinarith
        exact ⟨fun _ ↦ hc, downcastSq1e9_sound hc⟩
      | false =>
        unfold evalAndCheckCell at hok ⊢
        simp only [beq_iff_eq, hp_zero, hp_one, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        by_cases hsub : (8 ≤ p ∧ 0 < jaLo ∧ jaLo + 3000 ≤ 3 * p * certScale)
        · simp only [hsub, and_self, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            decide_eq_true_eq] at hok ⊢
          rcases hsub with ⟨hp8, hja_pos, ht_le_p_nat⟩
          rcases hok with ⟨hokU, hokC⟩
          refine ⟨fun h ↦ h.elim (fun _ ↦ by omega) (fun h2 ↦ by simp at h2),
            by simpa using sq_nonneg (Real.besselJ (p : ℝ) t), ?_⟩
          have hj_pos : 0 < j := lt_trans (div_pos (Nat.cast_pos.mpr hja_pos) hS) hj.1
          have ht_pos : 0 < t := div_pos hj_pos (by norm_num)
          have ht_hi : t ≤ ((jaLo + 3000 : ℕ) : ℝ) / (3 * certScale) := by
            change j / 3 ≤ ((jaLo + 3000 : ℕ) : ℝ) / (3 * certScale)
            calc j / 3 ≤ (((jaLo + 3000 : ℕ) : ℝ) / certScale) / 3 := by linarith [hj.2]
              _ = ((jaLo + 3000 : ℕ) : ℝ) / (3 * certScale) := by ring
          have ht_le_p : t ≤ (p : ℝ) := by
            calc t ≤ ((jaLo + 3000 : ℕ) : ℝ) / (3 * certScale) := ht_hi
              _ ≤ (3 * (p : ℝ) * certScale) / (3 * certScale) :=
                  div_le_div_of_nonneg_right (by exact_mod_cast ht_le_p_nat) (by positivity)
              _ = (p : ℝ) := by field_simp [hS.ne']
          have hric := Real.besselJ_natCast_le_exp_sub_turning (by omega : 1 ≤ p) ht_pos ht_le_p
          have hJ_le : Real.besselJ (p : ℝ) t ≤ (60 / 100 : ℝ) * (p : ℝ) ^ (-(1 : ℝ) / 3) *
              Real.exp (-(2 / (3 * √(p : ℝ))) * ((p : ℝ) - t) ^ ((3 : ℝ) / 2)) :=
            hric.2.trans (mul_le_mul_of_nonneg_right
              (Real.besselJ_natCast_self_le_sixty_div_hundred hp8) (Real.exp_pos _).le)
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
          have hJ_sq : Real.besselJ (p : ℝ) t ^ 2 ≤ (36 / 100 : ℝ) * (p : ℝ) ^ (-(2 : ℝ) / 3) *
              Real.exp (-(4 / (3 * √(p : ℝ))) * ((p : ℝ) - t) ^ ((3 : ℝ) / 2)) := by
            refine (pow_le_pow_left₀ hric.1.le hJ_le 2).trans_eq ?_
            rw [mul_pow, mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ _), ← Real.rpow_mul hp_pos.le,
              ← Real.exp_nat_mul]
            refine congrArg₂ (· * ·) (by norm_num) (congrArg Real.exp ?_)
            push_cast; ring
          set uM : ℕ := curr.1.toNat
          set cP : ℕ := curr.2.toNat
          set d : ℕ := ((3 * p * certScale - (jaLo + 3000)) * 100) / (3 * certScale)
          have hd_le : (d : ℝ) / 100 ≤ (p : ℝ) - t := by
            have h1R : (d : ℝ) * (3 * certScale) ≤
                (3 * (p : ℝ) * certScale - ((jaLo + 3000 : ℕ) : ℝ)) * 100 := by
              have h1 :=
                Nat.div_mul_le_self ((3 * p * certScale - (jaLo + 3000)) * 100) (3 * certScale)
              have h1R' : ((d * (3 * certScale) : ℕ) : ℝ) ≤
                  (((3 * p * certScale - (jaLo + 3000)) * 100 : ℕ) : ℝ) := by exact_mod_cast h1
              simp only [Nat.cast_mul, Nat.cast_sub ht_le_p_nat] at h1R'
              push_cast at h1R' ⊢
              linarith
            rw [div_le_iff₀ (by norm_num)]
            have hdiv := (le_div_iff₀ (by positivity : (0 : ℝ) < 3 * certScale)).mpr h1R
            have hrew :
                (3 * (p : ℝ) * certScale - ((jaLo + 3000 : ℕ) : ℝ)) * 100 / (3 * certScale) =
                ((p : ℝ) - ((jaLo + 3000 : ℕ) : ℝ) / (3 * certScale)) * 100 := by
              field_simp [hS.ne']
            linarith
          have huM_le : (uM : ℝ) / 100 ≤ (4 / (3 * √(p : ℝ))) * ((p : ℝ) - t) ^ ((3 : ℝ) / 2) := by
            have hsq_le : ((uM : ℝ) / 100) ^ 2 ≤
                (16 / (9 * (p : ℝ))) * ((d : ℝ) / 100) ^ 3 := by
              rw [div_pow, div_pow, div_le_iff₀ (by norm_num),
                show (16 / (9 * (p : ℝ))) * ((d : ℝ) ^ 3 / 100 ^ 3) * 100 ^ 2 =
                  (16 * (d : ℝ) ^ 3) / (900 * (p : ℝ)) by ring,
                le_div_iff₀ (by positivity)]
              have hnat : 900 * (uM : ℝ) * uM * p ≤ 16 * (d : ℝ) * d * d := by exact_mod_cast hokU
              linarith [show (uM : ℝ) ^ 2 * (900 * p) = 900 * uM * uM * p by ring,
                show 16 * (d : ℝ) ^ 3 = 16 * d * d * d by ring]
            have hrhs_eq : ((4 / (3 * √(p : ℝ))) * ((d : ℝ) / 100) ^ ((3 : ℝ) / 2)) ^ 2 =
                (16 / (9 * (p : ℝ))) * ((d : ℝ) / 100) ^ 3 := by
              rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hp_pos.le,
                ← Real.rpow_natCast (((d : ℝ) / 100) ^ _), ← Real.rpow_mul (by positivity),
                show ((3 : ℝ) / 2) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              ring
            rw [← hrhs_eq] at hsq_le
            have hrt := Real.sqrt_le_sqrt hsq_le
            rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hrt
            exact hrt.trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) hd_le (by norm_num)) (by positivity))
          have hcP_ge : (36 / 100 : ℝ) * (p : ℝ) ^ (-(2 : ℝ) / 3) ≤ (cP : ℝ) / 10 ^ 6 := by
            have hcube : ((36 / 100 : ℝ) * (p : ℝ) ^ (-(2 : ℝ) / 3)) ^ 3 ≤
                ((cP : ℝ) / 10 ^ 6) ^ 3 := by
              rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ _), ← Real.rpow_mul hp_pos.le]
              norm_num
              rw [div_pow, inv_eq_one_div, mul_one_div,
                div_le_div_iff₀ (sq_pos_of_pos hp_pos) (by norm_num)]
              have hnat : (46656 : ℝ) * 10 ^ 12 ≤ (cP : ℝ) * cP * cP * p * p := by
                exact_mod_cast hokC
              linarith [show (729 / 15625 : ℝ) * (1000000 : ℝ) ^ 3 = 46656 * 10 ^ 12 by norm_num,
                show (cP : ℝ) ^ 3 * (p : ℝ) ^ 2 = cP * cP * cP * p * p by ring]
            by_contra! hlt
            linarith [pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 3 ≠ 0)]
          have hexp_le : Real.exp (-(4 / (3 * √(p : ℝ))) * ((p : ℝ) - t) ^ ((3 : ℝ) / 2)) ≤
              (40320 * 10 ^ 16 : ℝ) / (expPoly8Num uM : ℝ) := by
            have hpoly_pos : (0 : ℝ) < (expPoly8Num uM : ℝ) := by dsimp [expPoly8Num]; positivity
            have h1 := Real.exp_le_exp.mpr (show
              -(4 / (3 * √(p : ℝ))) * ((p : ℝ) - t) ^ ((3 : ℝ) / 2) ≤ -((uM : ℝ) / 100) by
                linarith)
            rw [Real.exp_neg] at h1
            have h2 := inv_anti₀ (by positivity) (expPoly8Num_le_exp uM)
            rw [inv_div] at h2
            exact h1.trans h2
          have hprod_le := hJ_sq.trans (mul_le_mul hcP_ge hexp_le (Real.exp_pos _).le
            (by positivity))
          refine hprod_le.trans ?_
          set poly := expPoly8Num uM
          have hpoly_pos : 0 < poly := by dsimp [poly, expPoly8Num]; positivity
          have hpolyR : (0 : ℝ) < (poly : ℝ) := by exact_mod_cast hpoly_pos
          have hceilR : (cP : ℝ) * 40320 * 10 ^ 19 ≤
              (((cP * 40320 * 10 ^ 19 + poly - 1) / poly : ℕ) : ℝ) * (poly : ℝ) := by
            exact_mod_cast le_ceilDiv_mul (cP * 40320 * 10 ^ 19) hpoly_pos
          rw [show ((cP : ℝ) / 10 ^ 6) * ((40320 * 10 ^ 16 : ℝ) / (poly : ℝ)) =
              ((cP : ℝ) * 40320 * 10 ^ 19) / ((poly : ℝ) * 10 ^ 9) by ring,
            div_le_div_iff₀ (mul_pos hpolyR (by norm_num)) (by norm_num)]
          linarith
        · simp [hsub] at hok

end Papers.arxiv_2510_20934

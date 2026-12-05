module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Derrida, "Lecture notes on large
   deviations in non-equilibrium diffusive systems", arXiv:2505.15618,
   https://arxiv.org/abs/2505.15618v1, DOI: https://doi.org/10.21468/SciPostPhysLectNotes.106.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_15618/README.md.
-/

public import Papers.arxiv_2505_15618.AdditivityPhaseTransitions

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bodineau–Derrida Parametric Integral Asymptotics (`arXiv:2505.15618v1`)

Companion leaf to `Papers.arxiv_2505_15618.AdditivityPhaseTransitions` proving the direct
small-`K` integral asymptotic expansion of `bdParamCurrent` and `bdParamRate` (`main.tex` §16)
to `O(K^4)` for general continuous transport coefficients
`D, σ` on `uIcc ρ₂ ρ₁` with `S₂ ≠ 0`, under standard Lean axioms.
-/

namespace Papers.arxiv_2505_15618

open MeasureTheory Set

public section

private lemma inv_sqrt_one_add_two_mul_approx {u : ℝ} (hu : |u| ≤ 1 / 4) :
    |(Real.sqrt (1 + 2 * u))⁻¹ - (1 - u + (3 / 2 : ℝ) * u ^ 2)| ≤ 20 * |u| ^ 3 := by
  have hu_lo : -(1 / 4 : ℝ) ≤ u := (abs_le.mp hu).1
  have hu_hi : u ≤ 1 / 4 := (abs_le.mp hu).2
  have h12 : (1 / 2 : ℝ) ≤ 1 + 2 * u := by linarith
  have h12_pos : 0 < 1 + 2 * u := by linarith
  let v := (Real.sqrt (1 + 2 * u))⁻¹
  let p := 1 - u + (3 / 2 : ℝ) * u ^ 2
  have hv_pos : 0 < v := inv_pos.mpr (Real.sqrt_pos.mpr h12_pos)
  have hp_ge : (3 / 4 : ℝ) ≤ p := by dsimp [p]; nlinarith [sq_nonneg u]
  have hden_ge : (3 / 8 : ℝ) ≤ (1 + 2 * u) * (v + p) := by nlinarith
  have hden_pos : 0 < (1 + 2 * u) * (v + p) := by linarith
  have hv2 : v ^ 2 * (1 + 2 * u) = 1 := by
    dsimp [v]; rw [inv_pow, Real.sq_sqrt h12_pos.le, inv_mul_cancel₀ h12_pos.ne']
  have hdiff : v - p = -u ^ 3 * (5 - (15 / 4 : ℝ) * u + (9 / 2 : ℝ) * u ^ 2) /
      ((1 + 2 * u) * (v + p)) := by
    rw [eq_div_iff hden_pos.ne']
    have hmul : (v - p) * ((1 + 2 * u) * (v + p)) = v ^ 2 * (1 + 2 * u) - (1 + 2 * u) * p ^ 2 := by
      ring
    rw [hmul, hv2]; dsimp [p]; ring
  rw [show (Real.sqrt (1 + 2 * u))⁻¹ - (1 - u + (3 / 2 : ℝ) * u ^ 2) = v - p from rfl, hdiff,
    abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos, abs_mul, abs_neg, abs_pow]
  have hpoly : |5 - (15 / 4 : ℝ) * u + (9 / 2 : ℝ) * u ^ 2| ≤ 7 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg u]
  calc |u| ^ 3 * |5 - (15 / 4 : ℝ) * u + (9 / 2 : ℝ) * u ^ 2|
      ≤ |u| ^ 3 * 7 := mul_le_mul_of_nonneg_left hpoly (pow_nonneg (abs_nonneg u) 3)
    _ ≤ 20 * |u| ^ 3 * ((1 + 2 * u) * (v + p)) := by nlinarith [pow_nonneg (abs_nonneg u) 3]

private lemma one_add_div_sqrt_sub_one_approx {u : ℝ} (hu : |u| ≤ 1 / 4) :
    |(1 + u) / Real.sqrt (1 + 2 * u) - 1 - ((1 / 2 : ℝ) * u ^ 2 - u ^ 3)| ≤ 20 * |u| ^ 4 := by
  have hu_lo : -(1 / 4 : ℝ) ≤ u := (abs_le.mp hu).1
  have hu_hi : u ≤ 1 / 4 := (abs_le.mp hu).2
  have h12 : (1 / 2 : ℝ) ≤ 1 + 2 * u := by linarith
  have h12_pos : 0 < 1 + 2 * u := by linarith
  let w := (1 + u) / Real.sqrt (1 + 2 * u)
  let q := 1 + (1 / 2 : ℝ) * u ^ 2 - u ^ 3
  have hw_pos : 0 < w := div_pos (by linarith) (Real.sqrt_pos.mpr h12_pos)
  have hq_ge : (1 / 2 : ℝ) ≤ q := by dsimp [q]; nlinarith [sq_nonneg u]
  have hden_ge : (1 / 4 : ℝ) ≤ (1 + 2 * u) * (w + q) := by nlinarith
  have hden_pos : 0 < (1 + 2 * u) * (w + q) := by linarith
  have hw2 : w ^ 2 * (1 + 2 * u) = (1 + u) ^ 2 := by
    dsimp [w]; rw [div_pow, Real.sq_sqrt h12_pos.le, div_mul_cancel₀ _ h12_pos.ne']
  have hdiff : w - q = u ^ 4 * ((15 / 4 : ℝ) + (1 / 2 : ℝ) * u + u ^ 2 - 2 * u ^ 3) /
      ((1 + 2 * u) * (w + q)) := by
    rw [eq_div_iff hden_pos.ne']
    have hmul : (w - q) * ((1 + 2 * u) * (w + q)) = w ^ 2 * (1 + 2 * u) - (1 + 2 * u) * q ^ 2 := by
      ring
    rw [hmul, hw2]; dsimp [q]; ring
  have hrew : (1 + u) / Real.sqrt (1 + 2 * u) - 1 - ((1 / 2 : ℝ) * u ^ 2 - u ^ 3) = w - q := by
    dsimp [w, q]; ring
  rw [hrew, hdiff, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos, abs_mul, abs_pow]
  have hpoly : |(15 / 4 : ℝ) + (1 / 2 : ℝ) * u + u ^ 2 - 2 * u ^ 3| ≤ 5 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg u]
  calc |u| ^ 4 * |(15 / 4 : ℝ) + (1 / 2 : ℝ) * u + u ^ 2 - 2 * u ^ 3|
      ≤ |u| ^ 4 * 5 := mul_le_mul_of_nonneg_left hpoly (pow_nonneg (abs_nonneg u) 4)
    _ ≤ 20 * |u| ^ 4 * ((1 + 2 * u) * (w + q)) := by nlinarith [pow_nonneg (abs_nonneg u) 4]

private lemma bdParamCurrent_jet_bound {D σ : ℝ → ℝ} {ρ₁ ρ₂ MD Mσ K : ℝ}
    (hD : ContinuousOn D (uIcc ρ₂ ρ₁)) (hσ : ContinuousOn σ (uIcc ρ₂ ρ₁))
    (hMD_pos : 0 < MD) (hMD : ∀ r ∈ uIcc ρ₂ ρ₁, |D r| ≤ MD)
    (hMσ : ∀ r ∈ uIcc ρ₂ ρ₁, |σ r| ≤ Mσ)
    (hsmall : ∀ r ∈ uIcc ρ₂ ρ₁, |K * σ r| ≤ 1 / 4) :
    |bdParamCurrent D σ ρ₁ ρ₂ K -
      (bdMoment D σ ρ₁ ρ₂ 1 - bdMoment D σ ρ₁ ρ₂ 2 * K +
        (3 / 2 : ℝ) * bdMoment D σ ρ₁ ρ₂ 3 * K ^ 2)| ≤
      (20 * MD * Mσ ^ 3 * |ρ₁ - ρ₂|) * |K| ^ 3 := by
  have h12 : ∀ r ∈ uIcc ρ₂ ρ₁, 0 < 1 + 2 * K * σ r := fun r hr ↦ by
    have h := (abs_le.mp (hsmall r hr)).1; linarith
  have hiD : IntervalIntegrable D volume ρ₂ ρ₁ := hD.intervalIntegrable
  have hiDσ : IntervalIntegrable (fun r ↦ σ r * D r) volume ρ₂ ρ₁ :=
    (hσ.mul hD).intervalIntegrable
  have hiDσ2 : IntervalIntegrable (fun r ↦ σ r ^ 2 * D r) volume ρ₂ ρ₁ :=
    ((hσ.pow 2).mul hD).intervalIntegrable
  have hcur_int : IntervalIntegrable (fun r ↦ D r / Real.sqrt (1 + 2 * K * σ r)) volume ρ₂ ρ₁ :=
    (hD.div ((continuousOn_const.add (continuousOn_const.mul hσ)).sqrt)
      fun r hr ↦ (Real.sqrt_pos.mpr (h12 r hr)).ne').intervalIntegrable
  have hpoly_int : IntervalIntegrable
      (fun r ↦ D r - K * (σ r * D r) + (3 / 2 : ℝ) * K ^ 2 * (σ r ^ 2 * D r)) volume ρ₂ ρ₁ :=
    ((hiD.sub (hiDσ.const_mul K)).add (hiDσ2.const_mul ((3 / 2 : ℝ) * K ^ 2)))
  have hpoly_eq : bdMoment D σ ρ₁ ρ₂ 1 - bdMoment D σ ρ₁ ρ₂ 2 * K +
      (3 / 2 : ℝ) * bdMoment D σ ρ₁ ρ₂ 3 * K ^ 2 =
      ∫ r in ρ₂..ρ₁, (D r - K * (σ r * D r) + (3 / 2 : ℝ) * K ^ 2 * (σ r ^ 2 * D r)) := by
    rw [intervalIntegral.integral_add (hiD.sub (hiDσ.const_mul K))
      (hiDσ2.const_mul ((3 / 2 : ℝ) * K ^ 2)),
      intervalIntegral.integral_sub hiD (hiDσ.const_mul K),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp only [bdMoment_apply, Nat.sub_self, pow_zero, one_mul,
      show (2 : ℕ) - 1 = 1 from rfl, pow_one, show (3 : ℕ) - 1 = 2 from rfl]; ring
  rw [bdParamCurrent_apply, hpoly_eq, ← intervalIntegral.integral_sub hcur_int hpoly_int,
    ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 20 * MD * Mσ ^ 3 * |K| ^ 3)
    fun r hr ↦ ?_).trans_eq (by ring)
  have hr' : r ∈ uIcc ρ₂ ρ₁ := uIoc_subset_uIcc hr
  have hrew : D r / Real.sqrt (1 + 2 * K * σ r) -
      (D r - K * (σ r * D r) + (3 / 2 : ℝ) * K ^ 2 * (σ r ^ 2 * D r)) =
      D r * ((Real.sqrt (1 + 2 * (K * σ r)))⁻¹ -
        (1 - K * σ r + (3 / 2 : ℝ) * (K * σ r) ^ 2)) := by
    rw [div_eq_mul_inv, mul_assoc (2 : ℝ) K (σ r)]; ring
  rw [Real.norm_eq_abs, hrew, abs_mul]
  calc |D r| * |(Real.sqrt (1 + 2 * (K * σ r)))⁻¹ -
        (1 - K * σ r + (3 / 2 : ℝ) * (K * σ r) ^ 2)|
      ≤ MD * (20 * |K * σ r| ^ 3) :=
        mul_le_mul (hMD r hr') (inv_sqrt_one_add_two_mul_approx (hsmall r hr'))
          (abs_nonneg _) hMD_pos.le
    _ = 20 * MD * |σ r| ^ 3 * |K| ^ 3 := by rw [abs_mul, mul_pow]; ring
    _ ≤ 20 * MD * Mσ ^ 3 * |K| ^ 3 := by gcongr; exact hMσ r hr'

private lemma bdParamRate_integral_jet_bound {D σ : ℝ → ℝ} {ρ₁ ρ₂ MD Mσ K : ℝ}
    (hD : ContinuousOn D (uIcc ρ₂ ρ₁)) (hσ : ContinuousOn σ (uIcc ρ₂ ρ₁))
    (hσ_ne : ∀ r ∈ uIcc ρ₂ ρ₁, σ r ≠ 0) (hMD_pos : 0 < MD)
    (hMD : ∀ r ∈ uIcc ρ₂ ρ₁, |D r| ≤ MD) (hMσ : ∀ r ∈ uIcc ρ₂ ρ₁, |σ r| ≤ Mσ)
    (hsmall : ∀ r ∈ uIcc ρ₂ ρ₁, |K * σ r| ≤ 1 / 4) :
    |(∫ r in ρ₂..ρ₁, (D r / σ r) * ((1 + K * σ r) / Real.sqrt (1 + 2 * K * σ r) - 1)) -
      ((1 / 2 : ℝ) * bdMoment D σ ρ₁ ρ₂ 2 * K ^ 2 - bdMoment D σ ρ₁ ρ₂ 3 * K ^ 3)| ≤
      (20 * MD * Mσ ^ 3 * |ρ₁ - ρ₂|) * |K| ^ 4 := by
  have h12 : ∀ r ∈ uIcc ρ₂ ρ₁, 0 < 1 + 2 * K * σ r := fun r hr ↦ by
    have h := (abs_le.mp (hsmall r hr)).1; linarith
  have hiDσ : IntervalIntegrable (fun r ↦ σ r * D r) volume ρ₂ ρ₁ :=
    (hσ.mul hD).intervalIntegrable
  have hiDσ2 : IntervalIntegrable (fun r ↦ σ r ^ 2 * D r) volume ρ₂ ρ₁ :=
    ((hσ.pow 2).mul hD).intervalIntegrable
  have hrate_int : IntervalIntegrable
      (fun r ↦ (D r / σ r) * ((1 + K * σ r) / Real.sqrt (1 + 2 * K * σ r) - 1))
      volume ρ₂ ρ₁ :=
    ((hD.div hσ hσ_ne).mul (((continuousOn_const.add (continuousOn_const.mul hσ)).div
      ((continuousOn_const.add (continuousOn_const.mul hσ)).sqrt)
      fun r hr ↦ (Real.sqrt_pos.mpr (h12 r hr)).ne').sub
      continuousOn_const)).intervalIntegrable
  have hpoly_int : IntervalIntegrable
      (fun r ↦ (1 / 2 : ℝ) * K ^ 2 * (σ r * D r) - K ^ 3 * (σ r ^ 2 * D r)) volume ρ₂ ρ₁ :=
    (hiDσ.const_mul ((1 / 2 : ℝ) * K ^ 2)).sub (hiDσ2.const_mul (K ^ 3))
  have hpoly_eq : (1 / 2 : ℝ) * bdMoment D σ ρ₁ ρ₂ 2 * K ^ 2 - bdMoment D σ ρ₁ ρ₂ 3 * K ^ 3 =
      ∫ r in ρ₂..ρ₁, ((1 / 2 : ℝ) * K ^ 2 * (σ r * D r) - K ^ 3 * (σ r ^ 2 * D r)) := by
    rw [intervalIntegral.integral_sub (hiDσ.const_mul ((1 / 2 : ℝ) * K ^ 2))
      (hiDσ2.const_mul (K ^ 3)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp only [bdMoment_apply, show (2 : ℕ) - 1 = 1 from rfl, pow_one,
      show (3 : ℕ) - 1 = 2 from rfl]; ring
  rw [hpoly_eq, ← intervalIntegral.integral_sub hrate_int hpoly_int, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 20 * MD * Mσ ^ 3 * |K| ^ 4)
    fun r hr ↦ ?_).trans_eq (by ring)
  have hr' : r ∈ uIcc ρ₂ ρ₁ := uIoc_subset_uIcc hr
  have hne := hσ_ne r hr'
  have hrew : (D r / σ r) * ((1 + K * σ r) / Real.sqrt (1 + 2 * K * σ r) - 1) -
      ((1 / 2 : ℝ) * K ^ 2 * (σ r * D r) - K ^ 3 * (σ r ^ 2 * D r)) =
      (D r / σ r) * ((1 + K * σ r) / Real.sqrt (1 + 2 * (K * σ r)) - 1 -
        ((1 / 2 : ℝ) * (K * σ r) ^ 2 - (K * σ r) ^ 3)) := by
    rw [mul_assoc (2 : ℝ) K (σ r)]; field_simp [hne]
  rw [Real.norm_eq_abs, hrew, abs_mul, abs_div]
  have hσ_pos : 0 < |σ r| := abs_pos.mpr hne
  calc |D r| / |σ r| * |(1 + K * σ r) / Real.sqrt (1 + 2 * (K * σ r)) - 1 -
        ((1 / 2 : ℝ) * (K * σ r) ^ 2 - (K * σ r) ^ 3)|
      ≤ (MD / |σ r|) * (20 * |K * σ r| ^ 4) :=
        mul_le_mul (div_le_div_of_nonneg_right (hMD r hr') hσ_pos.le)
          (one_add_div_sqrt_sub_one_approx (hsmall r hr')) (abs_nonneg _) (by positivity)
    _ = 20 * MD * |σ r| ^ 3 * |K| ^ 4 := by
        rw [abs_mul, mul_pow]; field_simp [hσ_pos.ne']
    _ ≤ 20 * MD * Mσ ^ 3 * |K| ^ 4 := by gcongr; exact hMσ r hr'

private lemma bdParam_rate_jet_bound {S₁ S₂ S₃ C₁ CJ q J K : ℝ}
    (hC₁ : 0 ≤ C₁) (hK1 : |K| ≤ 1)
    (hq : |q - (S₁ - S₂ * K + (3 / 2 : ℝ) * S₃ * K ^ 2)| ≤ C₁ * |K| ^ 3)
    (hJ : |J - ((1 / 2 : ℝ) * S₂ * K ^ 2 - S₃ * K ^ 3)| ≤ CJ * |K| ^ 4) :
    |q * J - ((1 / 2 : ℝ) * S₁ * S₂ * K ^ 2 - (S₁ * S₃ + (1 / 2 : ℝ) * S₂ ^ 2) * K ^ 3)| ≤
      ((|S₁| + |S₂| + (3 / 2 : ℝ) * |S₃| + C₁) * CJ +
        ((3 / 2 : ℝ) * |S₃| + C₁) * ((1 / 2 : ℝ) * |S₂| + |S₃|) + |S₂| * |S₃|) * |K| ^ 4 := by
  have hk0 : 0 ≤ |K| := abs_nonneg K
  have hk2 : |K| ^ 2 ≤ 1 := pow_le_one₀ hk0 hK1
  have hk3 : |K| ^ 3 ≤ 1 := pow_le_one₀ hk0 hK1
  have hk3k2 : |K| ^ 3 ≤ |K| ^ 2 := by
    rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hk0 2) hK1
  let qJ := S₁ - S₂ * K + (3 / 2 : ℝ) * S₃ * K ^ 2
  let errq := q - qJ
  let errJ := J - ((1 / 2 : ℝ) * S₂ * K ^ 2 - S₃ * K ^ 3)
  have hqJ_bd : |qJ| ≤ |S₁| + |S₂| + (3 / 2 : ℝ) * |S₃| := by
    have ha := abs_add_le (S₁ - S₂ * K) ((3 / 2 : ℝ) * S₃ * K ^ 2)
    have hb := abs_sub S₁ (S₂ * K)
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2), abs_pow] at ha
    rw [abs_mul] at hb
    have h2 : |S₂| * |K| ≤ |S₂| := mul_le_of_le_one_right (abs_nonneg S₂) hK1
    have h3 : |S₃| * |K| ^ 2 ≤ |S₃| := mul_le_of_le_one_right (abs_nonneg S₃) hk2
    dsimp [qJ]; linarith
  have hq_bd : |q| ≤ |S₁| + |S₂| + (3 / 2 : ℝ) * |S₃| + C₁ := by
    have ha := (show q = qJ + errq by dsimp [errq]; ring) ▸ abs_add_le qJ errq
    have hc : C₁ * |K| ^ 3 ≤ C₁ := mul_le_of_le_one_right hC₁ hk3
    linarith
  have hdecomp : q * J -
      ((1 / 2 : ℝ) * S₁ * S₂ * K ^ 2 - (S₁ * S₃ + (1 / 2 : ℝ) * S₂ ^ 2) * K ^ 3) =
      q * errJ + ((3 / 2 : ℝ) * S₃ * K ^ 2 + errq) * ((1 / 2 : ℝ) * S₂ * K ^ 2 - S₃ * K ^ 3) +
        S₂ * S₃ * K ^ 4 := by dsimp [qJ, errq, errJ]; ring
  rw [hdecomp]
  have hq_nn : 0 ≤ |S₁| + |S₂| + (3 / 2 : ℝ) * |S₃| + C₁ := by positivity
  have hA : |q * errJ| ≤ (|S₁| + |S₂| + (3 / 2 : ℝ) * |S₃| + C₁) * CJ * |K| ^ 4 := by
    rw [abs_mul]; exact (mul_le_mul hq_bd hJ (abs_nonneg _) hq_nn).trans_eq (by ring)
  have hb1 : |(3 / 2 : ℝ) * S₃ * K ^ 2 + errq| ≤ ((3 / 2 : ℝ) * |S₃| + C₁) * |K| ^ 2 := by
    have ha := abs_add_le ((3 / 2 : ℝ) * S₃ * K ^ 2) errq
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2), abs_pow] at ha
    have hc : C₁ * |K| ^ 3 ≤ C₁ * |K| ^ 2 := mul_le_mul_of_nonneg_left hk3k2 hC₁
    linarith
  have hb2 : |(1 / 2 : ℝ) * S₂ * K ^ 2 - S₃ * K ^ 3| ≤
      ((1 / 2 : ℝ) * |S₂| + |S₃|) * |K| ^ 2 := by
    have ha := abs_sub ((1 / 2 : ℝ) * S₂ * K ^ 2) (S₃ * K ^ 3)
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      abs_pow, abs_pow] at ha
    have hs : |S₃| * |K| ^ 3 ≤ |S₃| * |K| ^ 2 := mul_le_mul_of_nonneg_left hk3k2 (abs_nonneg S₃)
    linarith
  have hB : |((3 / 2 : ℝ) * S₃ * K ^ 2 + errq) * ((1 / 2 : ℝ) * S₂ * K ^ 2 - S₃ * K ^ 3)| ≤
      ((3 / 2 : ℝ) * |S₃| + C₁) * ((1 / 2 : ℝ) * |S₂| + |S₃|) * |K| ^ 4 := by
    rw [abs_mul]; exact (mul_le_mul hb1 hb2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hC : |S₂ * S₃ * K ^ 4| = |S₂| * |S₃| * |K| ^ 4 := by rw [abs_mul, abs_mul, abs_pow]
  have ht1 := abs_add_le (q * errJ +
    ((3 / 2 : ℝ) * S₃ * K ^ 2 + errq) * ((1 / 2 : ℝ) * S₂ * K ^ 2 - S₃ * K ^ 3))
    (S₂ * S₃ * K ^ 4)
  have ht2 := abs_add_le (q * errJ)
    (((3 / 2 : ℝ) * S₃ * K ^ 2 + errq) * ((1 / 2 : ℝ) * S₂ * K ^ 2 - S₃ * K ^ 3))
  exact (ht1.trans (add_le_add (ht2.trans (add_le_add hA hB)) hC.le)).trans_eq (by ring)

private lemma bdParam_jet_poly_bound {S₁ S₂ S₃ K : ℝ} (hS2 : S₂ ≠ 0) (hK1 : |K| ≤ 1) :
    |((1 / 2 : ℝ) * S₁ * S₂ * K ^ 2 - (S₁ * S₃ + (1 / 2 : ℝ) * S₂ ^ 2) * K ^ 3) -
      bdQuadCubicApprox S₁ S₂ S₃ (S₁ - S₂ * K + (3 / 2 : ℝ) * S₃ * K ^ 2)| ≤
      (|-(9 / 8 : ℝ) * S₁ * S₃ ^ 2 / S₂| +
        |(S₂ ^ 2 - S₁ * S₃) / (2 * S₂ ^ 3)| *
          ((9 / 2 : ℝ) * |S₂| ^ 2 * |S₃| + (27 / 4 : ℝ) * |S₂| * |S₃| ^ 2 +
            (27 / 8 : ℝ) * |S₃| ^ 3)) * |K| ^ 4 := by
  have hk2 : |K| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg K) hK1
  have hjet := (bdParam_jet_inversion_mod_fourth S₁ S₂ S₃ 0 0 0 K hS2).2.2.2.2.2.2
  rw [hjet, abs_mul, abs_pow, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (abs_nonneg K) 4)
  have hrew : ((S₂ ^ 2 - S₁ * S₃) * ((9 / 2 : ℝ) * S₂ ^ 2 * S₃ -
      (27 / 4 : ℝ) * S₂ * S₃ ^ 2 * K + (27 / 8 : ℝ) * S₃ ^ 3 * K ^ 2)) / (2 * S₂ ^ 3) =
      ((S₂ ^ 2 - S₁ * S₃) / (2 * S₂ ^ 3)) * ((9 / 2 : ℝ) * S₂ ^ 2 * S₃ -
      (27 / 4 : ℝ) * S₂ * S₃ ^ 2 * K + (27 / 8 : ℝ) * S₃ ^ 3 * K ^ 2) := by ring
  have hinner : |(9 / 2 : ℝ) * S₂ ^ 2 * S₃ - (27 / 4 : ℝ) * S₂ * S₃ ^ 2 * K +
      (27 / 8 : ℝ) * S₃ ^ 3 * K ^ 2| ≤
      (9 / 2 : ℝ) * |S₂| ^ 2 * |S₃| + (27 / 4 : ℝ) * |S₂| * |S₃| ^ 2 +
        (27 / 8 : ℝ) * |S₃| ^ 3 := by
    have ha1 := abs_add_le ((9 / 2 : ℝ) * S₂ ^ 2 * S₃ - (27 / 4 : ℝ) * S₂ * S₃ ^ 2 * K)
      ((27 / 8 : ℝ) * S₃ ^ 3 * K ^ 2)
    have ha2 := abs_sub ((9 / 2 : ℝ) * S₂ ^ 2 * S₃) ((27 / 4 : ℝ) * S₂ * S₃ ^ 2 * K)
    have h1 : |(9 / 2 : ℝ) * S₂ ^ 2 * S₃| = (9 / 2 : ℝ) * |S₂| ^ 2 * |S₃| := by
      simp [abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 2)]
    have h2 : |(27 / 4 : ℝ) * S₂ * S₃ ^ 2 * K| ≤ (27 / 4 : ℝ) * |S₂| * |S₃| ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 27 / 4)]
      exact mul_le_of_le_one_right (by positivity) hK1
    have h3 : |(27 / 8 : ℝ) * S₃ ^ 3 * K ^ 2| ≤ (27 / 8 : ℝ) * |S₃| ^ 3 := by
      rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 27 / 8)]
      exact mul_le_of_le_one_right (by positivity) hk2
    exact ha1.trans (add_le_add (ha2.trans (add_le_add h1.le h2)) h3)
  refine (abs_sub _ _).trans ?_
  rw [hrew, abs_mul]
  gcongr

private lemma bdParam_cubic_lip_bound {S₁ S₂ S₃ C₁ q K : ℝ}
    (hC₁ : 0 ≤ C₁) (hK1 : |K| ≤ 1)
    (hq : |q - (S₁ - S₂ * K + (3 / 2 : ℝ) * S₃ * K ^ 2)| ≤ C₁ * |K| ^ 3) :
    let Mq := |S₂| + (3 / 2 : ℝ) * |S₃| + C₁
    |bdQuadCubicApprox S₁ S₂ S₃ (S₁ - S₂ * K + (3 / 2 : ℝ) * S₃ * K ^ 2) -
      bdQuadCubicApprox S₁ S₂ S₃ q| ≤
      C₁ * (2 * |S₁ / (2 * S₂)| * Mq + 3 * |(S₂ ^ 2 - S₁ * S₃) / (2 * S₂ ^ 3)| * Mq ^ 2) *
        |K| ^ 4 := by
  intro Mq
  have hk0 : 0 ≤ |K| := abs_nonneg K
  have hk2k : |K| ^ 2 ≤ |K| := by rw [sq]; exact mul_le_of_le_one_right hk0 hK1
  have hk3k : |K| ^ 3 ≤ |K| := by
    rw [pow_succ]; exact (mul_le_of_le_one_right (pow_nonneg hk0 2) hK1).trans hk2k
  let qJ := S₁ - S₂ * K + (3 / 2 : ℝ) * S₃ * K ^ 2
  let u := qJ - S₁
  let v := q - S₁
  have hMq_nn : 0 ≤ Mq := by positivity
  have hu_bd : |u| ≤ (|S₂| + (3 / 2 : ℝ) * |S₃|) * |K| := by
    have hu_eq : u = K * (-S₂ + (3 / 2 : ℝ) * S₃ * K) := by dsimp [u, qJ]; ring
    rw [hu_eq, abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hk0
    have ha := abs_add_le (-S₂) ((3 / 2 : ℝ) * S₃ * K)
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)] at ha
    have hs : |S₃| * |K| ≤ |S₃| := mul_le_of_le_one_right (abs_nonneg S₃) hK1
    linarith
  have hu_Mq : |u| ≤ Mq * |K| :=
    hu_bd.trans (mul_le_mul_of_nonneg_right (by dsimp [Mq]; linarith) hk0)
  have hv_Mq : |v| ≤ Mq * |K| := by
    have ha := (show v = u + (q - qJ) by dsimp [u, v]; ring) ▸ abs_add_le u (q - qJ)
    have hc : C₁ * |K| ^ 3 ≤ C₁ * |K| := mul_le_mul_of_nonneg_left hk3k hC₁
    exact (ha.trans (add_le_add hu_bd (hq.trans hc))).trans_eq (by dsimp [Mq]; ring)
  have huv_eq : bdQuadCubicApprox S₁ S₂ S₃ qJ - bdQuadCubicApprox S₁ S₂ S₃ q =
      (qJ - q) * ((S₁ / (2 * S₂)) * (u + v) +
        ((S₂ ^ 2 - S₁ * S₃) / (2 * S₂ ^ 3)) * (u ^ 2 + u * v + v ^ 2)) := by
    simp only [bdQuadCubicApprox_apply, u, v]; ring
  have h1 : |u + v| ≤ 2 * Mq * |K| :=
    ((abs_add_le u v).trans (add_le_add hu_Mq hv_Mq)).trans_eq (by ring)
  have h2 : |u ^ 2 + u * v + v ^ 2| ≤ 3 * Mq ^ 2 * |K| := by
    have ht1 := abs_add_le (u ^ 2 + u * v) (v ^ 2)
    have ht2 := abs_add_le (u ^ 2) (u * v)
    rw [abs_pow] at ht1; rw [abs_pow, abs_mul] at ht2
    have hu2 : |u| ^ 2 ≤ (Mq * |K|) ^ 2 := by
      rw [sq, sq]; exact mul_le_mul hu_Mq hu_Mq (abs_nonneg u) (by positivity)
    have huv : |u| * |v| ≤ (Mq * |K|) ^ 2 := by
      rw [sq]; exact mul_le_mul hu_Mq hv_Mq (abs_nonneg v) (by positivity)
    have hv2 : |v| ^ 2 ≤ (Mq * |K|) ^ 2 := by
      rw [sq, sq]; exact mul_le_mul hv_Mq hv_Mq (abs_nonneg v) (by positivity)
    have hmk : (Mq * |K|) ^ 2 ≤ Mq ^ 2 * |K| := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left hk2k (sq_nonneg Mq)
    exact (ht1.trans (add_le_add (ht2.trans (add_le_add (hu2.trans hmk) (huv.trans hmk)))
      (hv2.trans hmk))).trans_eq (by ring)
  have hfac : |(S₁ / (2 * S₂)) * (u + v) +
      ((S₂ ^ 2 - S₁ * S₃) / (2 * S₂ ^ 3)) * (u ^ 2 + u * v + v ^ 2)| ≤
      (2 * |S₁ / (2 * S₂)| * Mq + 3 * |(S₂ ^ 2 - S₁ * S₃) / (2 * S₂ ^ 3)| * Mq ^ 2) * |K| := by
    have ha := abs_add_le ((S₁ / (2 * S₂)) * (u + v))
      (((S₂ ^ 2 - S₁ * S₃) / (2 * S₂ ^ 3)) * (u ^ 2 + u * v + v ^ 2))
    rw [abs_mul, abs_mul] at ha
    have hm1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (S₁ / (2 * S₂)))
    have hm2 := mul_le_mul_of_nonneg_left h2 (abs_nonneg ((S₂ ^ 2 - S₁ * S₃) / (2 * S₂ ^ 3)))
    exact (ha.trans (add_le_add hm1 hm2)).trans_eq (by ring)
  rw [huv_eq, abs_mul, abs_sub_comm]
  exact (mul_le_mul hq hfac (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- Direct small-`K` asymptotic expansion of the actual integral functionals `bdParamCurrent` and
`bdParamRate` for general continuous transport coefficients
`D, σ` on `uIcc ρ₂ ρ₁` with `S₂ ≠ 0`:
`q(K) = S₁ - S₂ K + (3/2) S₃ K^2 + O(K^3)`,
`I(q(K)) = (1/2) S₁ S₂ K^2 - (S₁ S₃ + (1/2) S₂^2) K^3 + O(K^4)`, and
`I(q(K)) - bdQuadCubicApprox S₁ S₂ S₃ (q(K)) = O(K^4)`. -/
theorem bdParamRate_sub_bdQuadCubicApprox_bound {D σ : ℝ → ℝ} {ρ₁ ρ₂ : ℝ}
    (hD : ContinuousOn D (uIcc ρ₂ ρ₁)) (hσ : ContinuousOn σ (uIcc ρ₂ ρ₁))
    (hσ_ne : ∀ r ∈ uIcc ρ₂ ρ₁, σ r ≠ 0) (hS2 : bdMoment D σ ρ₁ ρ₂ 2 ≠ 0) :
    let S₁ := bdMoment D σ ρ₁ ρ₂ 1
    let S₂ := bdMoment D σ ρ₁ ρ₂ 2
    let S₃ := bdMoment D σ ρ₁ ρ₂ 3
    ∃ δ C₁ C₂ C₃ : ℝ, 0 < δ ∧
      ∀ K : ℝ, |K| ≤ δ →
        |bdParamCurrent D σ ρ₁ ρ₂ K - (S₁ - S₂ * K + (3 / 2 : ℝ) * S₃ * K ^ 2)| ≤
          C₁ * |K| ^ 3 ∧
        |bdParamRate D σ ρ₁ ρ₂ K (bdParamCurrent D σ ρ₁ ρ₂ K) -
          ((1 / 2 : ℝ) * S₁ * S₂ * K ^ 2 - (S₁ * S₃ + (1 / 2 : ℝ) * S₂ ^ 2) * K ^ 3)| ≤
          C₂ * |K| ^ 4 ∧
        |bdParamRate D σ ρ₁ ρ₂ K (bdParamCurrent D σ ρ₁ ρ₂ K) -
          bdQuadCubicApprox S₁ S₂ S₃ (bdParamCurrent D σ ρ₁ ρ₂ K)| ≤
          C₃ * |K| ^ 4 := by
  intro S₁ S₂ S₃
  obtain ⟨MD₀, hMD₀⟩ := isCompact_uIcc.exists_bound_of_continuousOn hD
  obtain ⟨Mσ₀, hMσ₀⟩ := isCompact_uIcc.exists_bound_of_continuousOn hσ
  let MD : ℝ := max MD₀ 1
  let Mσ : ℝ := max Mσ₀ 1
  have hMD : ∀ r ∈ uIcc ρ₂ ρ₁, |D r| ≤ MD := fun r hr ↦
    (Real.norm_eq_abs (D r) ▸ hMD₀ r hr).trans (le_max_left _ _)
  have hMσ : ∀ r ∈ uIcc ρ₂ ρ₁, |σ r| ≤ Mσ := fun r hr ↦
    (Real.norm_eq_abs (σ r) ▸ hMσ₀ r hr).trans (le_max_left _ _)
  have hMD_pos : 0 < MD := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMσ_pos : 0 < Mσ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let δ : ℝ := 1 / (4 * Mσ)
  have hδ_pos : 0 < δ := div_pos zero_lt_one (by positivity)
  have hδ_le : δ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [le_max_right Mσ₀ (1 : ℝ)])
  let C₁ : ℝ := 20 * MD * Mσ ^ 3 * |ρ₁ - ρ₂|
  have hC₁_nn : 0 ≤ C₁ := by positivity
  let C₂ : ℝ := (|S₁| + |S₂| + (3 / 2 : ℝ) * |S₃| + C₁) * C₁ +
    ((3 / 2 : ℝ) * |S₃| + C₁) * ((1 / 2 : ℝ) * |S₂| + |S₃|) + |S₂| * |S₃|
  let Mq : ℝ := |S₂| + (3 / 2 : ℝ) * |S₃| + C₁
  let Cjet : ℝ := |-(9 / 8 : ℝ) * S₁ * S₃ ^ 2 / S₂| +
    |(S₂ ^ 2 - S₁ * S₃) / (2 * S₂ ^ 3)| *
      ((9 / 2 : ℝ) * |S₂| ^ 2 * |S₃| + (27 / 4 : ℝ) * |S₂| * |S₃| ^ 2 + (27 / 8 : ℝ) * |S₃| ^ 3)
  let C₃ : ℝ := C₂ + Cjet +
    C₁ * (2 * |S₁ / (2 * S₂)| * Mq + 3 * |(S₂ ^ 2 - S₁ * S₃) / (2 * S₂ ^ 3)| * Mq ^ 2)
  refine ⟨δ, C₁, C₂, C₃, hδ_pos, fun K hK ↦ ?_⟩
  have hK1 : |K| ≤ 1 := hK.trans hδ_le
  have hsmall : ∀ r ∈ uIcc ρ₂ ρ₁, |K * σ r| ≤ 1 / 4 := fun r hr ↦ by
    rw [abs_mul]
    calc |K| * |σ r| ≤ δ * Mσ := mul_le_mul hK (hMσ r hr) (abs_nonneg _) hδ_pos.le
      _ = 1 / 4 := by dsimp [δ]; field_simp [hMσ_pos.ne']
  have hq := bdParamCurrent_jet_bound hD hσ hMD_pos hMD hMσ hsmall
  have hJ := bdParamRate_integral_jet_bound hD hσ hσ_ne hMD_pos hMD hMσ hsmall
  have hI := bdParam_rate_jet_bound hC₁_nn hK1 hq hJ
  have hpoly := bdParam_jet_poly_bound (S₁ := S₁) (S₂ := S₂) (S₃ := S₃) hS2 hK1
  have hlip := bdParam_cubic_lip_bound hC₁_nn hK1 hq
  refine ⟨hq, by simpa only [bdParamRate_apply] using hI, ?_⟩
  rw [bdParamRate_apply]
  set q := bdParamCurrent D σ ρ₁ ρ₂ K
  set J := ∫ r in ρ₂..ρ₁, (D r / σ r) * ((1 + K * σ r) / Real.sqrt (1 + 2 * K * σ r) - 1)
  set qJ := S₁ - S₂ * K + (3 / 2 : ℝ) * S₃ * K ^ 2
  set iJ := (1 / 2 : ℝ) * S₁ * S₂ * K ^ 2 - (S₁ * S₃ + (1 / 2 : ℝ) * S₂ ^ 2) * K ^ 3
  have hsp : q * J - bdQuadCubicApprox S₁ S₂ S₃ q =
      (q * J - iJ) + (iJ - bdQuadCubicApprox S₁ S₂ S₃ qJ) +
        (bdQuadCubicApprox S₁ S₂ S₃ qJ - bdQuadCubicApprox S₁ S₂ S₃ q) := by ring
  rw [hsp]
  have ht1 := abs_add_le ((q * J - iJ) + (iJ - bdQuadCubicApprox S₁ S₂ S₃ qJ))
    (bdQuadCubicApprox S₁ S₂ S₃ qJ - bdQuadCubicApprox S₁ S₂ S₃ q)
  have ht2 := abs_add_le (q * J - iJ) (iJ - bdQuadCubicApprox S₁ S₂ S₃ qJ)
  exact (ht1.trans (add_le_add (ht2.trans (add_le_add hI hpoly)) hlip)).trans_eq
    (by dsimp only [C₃]; ring)

end

end Papers.arxiv_2505_15618

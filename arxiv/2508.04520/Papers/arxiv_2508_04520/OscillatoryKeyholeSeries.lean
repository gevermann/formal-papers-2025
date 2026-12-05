module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Min Huang, Yu Lin, Xiang-Sheng Wang,
   R. Wong, "Error bounds for the asymptotic expansions of the Jacobi polynomials",
   arXiv:2508.04520, https://arxiv.org/abs/2508.04520. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2508.04520/README.md.
-/

public import Papers.arxiv_2508_04520.OscillatoryKeyhole
public import Papers.arxiv_2508_04520.Lauwerier

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Contour.Cycle.Residue

/-!
# Oscillatory-Region Keyhole Slit Integrability, Cauchy Formula, and Series Expansion

Establishes horizontal slit integrability, `ε → 0⁺` convergence of `oscKeyholeIntegralEps` to
`oscKeyholeIntegral`, the keyhole Cauchy formula for `oscSteepestZ`, the keyhole representation
of `asymptoticCoeff α β j (exp (i γ))` via `Lauwerier`, the oscillatory remainder kernel
`oscRemainderKernel`, and the truncated geometric-series expansion
`oscKeyholeIntegral_div_sub_eq_sum` under standard Lean axioms.

## Source correspondence

* `arXiv:2508.04520v1` (`Jacobi-polynomials-leading-term.tex`): Section 3 (`\label{Eq:Ijc2}`,
  `\label{Eq:Aj2}`, `\label{Eq:Cpu2}`, `\label{Eq:I2juer}`, lines 1110–1168; Step 1 of Lemma
  `\label{Lem:Cp+u}`, lines 1432–1455).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TauCeti
open scoped ContDiff Interval Real Topology

namespace Papers.arxiv_2508_04520

/-! ### Section 1: Slit Integrability and `ε → 0⁺` Convergence -/

private theorem intervalIntegrable_abs_rpow {s : ℝ} (hs : -1 < s) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ |x| ^ s) volume a b :=
  ((intervalIntegral.intervalIntegrable_cpow' (a := a) (b := b) (r := (s : ℂ))
    (by simpa using hs)).norm).congr fun x _ ↦ by
      rw [Complex.norm_cpow_real, Complex.norm_real, Real.norm_eq_abs]

private theorem intervalIntegrable_of_continuousOn_Ioo_bound {f : ℝ → ℂ} {a b c s C : ℝ}
    (hab : a ≤ b) (hs : -1 < s) (hcont : ContinuousOn f (Set.Ioo a b))
    (hbound : ∀ t ∈ Set.Ioo a b, ‖f t‖ ≤ C * |t - c| ^ s) :
    IntervalIntegrable f volume a b := by
  have hmeas : AEStronglyMeasurable f (volume.restrict (Set.uIoc a b)) := by
    rw [Set.uIoc_of_le hab, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  have hdom : IntervalIntegrable (fun t : ℝ ↦ C * |t - c| ^ s) volume a b := by
    simpa [sub_add_cancel] using
      ((intervalIntegrable_abs_rpow hs (a - c) (b - c)).comp_sub_right c).const_mul C
  refine hdom.mono_fun' hmeas ?_
  change ∀ᵐ t ∂volume.restrict (Set.uIoc a b), ‖f t‖ ≤ C * |t - c| ^ s
  rw [ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton b)] with t htb htm
  rw [Set.uIoc_of_le hab] at htm
  exact hbound t ⟨htm.1, lt_of_le_of_ne htm.2 htb⟩

private theorem oscWUpper_pow_mul_sub_ne_zero {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2)
    {t : ℝ} (ht1 : t ≠ -1) (htc : t ≠ Real.cos γ) (ht2 : t ≠ 1) (m k : ℕ) (u : ℝ) :
    (oscWUpper γ t) ^ m * (oscWUpper γ t - (u : ℂ)) ^ k ≠ 0 := by
  have him := oscWUpper_im_ne_zero hγ0 hγπ ht1 htc ht2
  exact mul_ne_zero (pow_ne_zero m fun h0 ↦ him (by simp [h0]))
    (pow_ne_zero k fun h0 ↦ him (by simpa using congrArg Complex.im h0))

/-- Upper-half-plane boundary limit of `oscAmplitude α β γ z / (w(z)^m * (w(z) - u)^k)` along
`ℝ \ {-1, cos γ, 1}`. -/
theorem oscUpperLimit_div_oscW_pow_mul_sub (α β : ℝ) {γ : ℝ} (hγ0 : 0 < γ)
    (hγπ : γ ≤ Real.pi / 2) {t : ℝ} (ht1 : t ≠ -1) (htc : t ≠ Real.cos γ) (ht2 : t ≠ 1)
    (m k : ℕ) (u : ℝ) :
    oscUpperLimit (fun z ↦ oscAmplitude α β γ z / ((oscW γ z) ^ m * (oscW γ z - (u : ℂ)) ^ k))
        t =
      oscAmplitudeUpper α β γ t / ((oscWUpper γ t) ^ m * (oscWUpper γ t - (u : ℂ)) ^ k) :=
  oscUpperLimit_div_ofReal ht1 htc ht2
    (((tendsto_oscW_nhdsWithin_oscUpperHalf hγ0 (by linarith [Real.pi_pos])
        ht1 htc ht2).pow m).mul
      (((tendsto_oscW_nhdsWithin_oscUpperHalf hγ0 (by linarith [Real.pi_pos])
        ht1 htc ht2).sub tendsto_const_nhds).pow k))
    (oscWUpper_pow_mul_sub_ne_zero hγ0 hγπ ht1 htc ht2 m k u)

private theorem continuousAt_oscF_up (α β : ℝ) {γ t : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2)
    (ht1 : t ≠ -1) (htc : t ≠ Real.cos γ) (ht2 : t ≠ 1) (m k : ℕ) (u : ℝ) :
    ContinuousAt (fun s ↦ oscAmplitudeUpper α β γ s /
      ((oscWUpper γ s) ^ m * (oscWUpper γ s - (u : ℂ)) ^ k)) t :=
  (continuousAt_oscAmplitudeUpper α β ht1 htc ht2).div
    (((continuousAt_oscWUpper hγ0 (by linarith [Real.pi_pos]) ht1 htc ht2).pow m).mul
      (((continuousAt_oscWUpper hγ0 (by linarith [Real.pi_pos]) ht1 htc ht2).sub
        continuousAt_const).pow k))
    (oscWUpper_pow_mul_sub_ne_zero hγ0 hγπ ht1 htc ht2 m k u)

private theorem integrable_slit_near_one (α β : ℝ) {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2)
    (hα : -1 < α) (hβ0 : β ≤ 0) (m k : ℕ) (hk : k ≤ 1) (u : ℝ) {a b : ℝ} (hab : a ≤ b)
    (hsub : Set.Ioo a b ⊆ Set.Ioc 1 (1 + Real.sqrt (1 - Real.cos γ)) ∪
      Set.Ico (Real.cos (γ / 2)) 1) :
    IntervalIntegrable
      (fun t ↦ oscAmplitudeUpper α β γ t / ((oscWUpper γ t) ^ m * (oscWUpper γ t - (u : ℂ)) ^ k))
      volume a b := by
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  have hcos := osc_cos_mem_Ioo hγ0 hγπ
  have hc_nn : 0 ≤ Real.cos γ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hγπ⟩
  have hc2_gt : Real.cos γ < Real.cos (γ / 2) :=
    Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨hγ0.le, hlt.le⟩ (by linarith)
  have hc2_ge : 1 / 2 < Real.cos (γ / 2) := by
    simpa [Real.cos_pi_div_three] using Real.strictAntiOn_cos ⟨by positivity,
      by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos] : γ / 2 < Real.pi / 3)
  have hc2_lt : Real.cos (γ / 2) < 1 := by
    simpa [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨by linarith, by linarith⟩ (by positivity : 0 < γ / 2)
  have hsq_le1 : Real.sqrt (1 - Real.cos γ) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [hc_nn])
  have hmem_prop : ∀ t ∈ Set.Ioo a b, t ≠ -1 ∧ t ≠ Real.cos γ ∧ t ≠ 1 ∧
      t ∈ Set.Ioc 1 (Real.cos γ + 4 * Real.exp 1) ∪
        Set.Ico (Real.cos γ + Real.sin γ ^ 2 / 8) 1 ∪
        Set.Ioc (-1) (Real.cos γ - Real.sin γ ^ 2 / 8) ∪
        Set.Ico (-4 * Real.exp 1 + Real.cos γ) (-1) := fun t ht ↦ by
    rcases hsub ht with ht1 | ht2
    · exact ⟨by linarith [ht1.1], by linarith [ht1.1, hcos.2], ht1.1.ne',
        Or.inl (Or.inl (Or.inl ⟨ht1.1, by linarith [ht1.2, Real.exp_one_gt_two, hcos.1]⟩))⟩
    · have hlb : Real.cos γ + Real.sin γ ^ 2 / 8 ≤ t := by
        have hs : Real.sin γ ≤ 2 * Real.sin (γ / 2) := by
          have := sin_div_two_le_sin_half hγ0.le hlt.le; linarith
        have h1c : Real.cos γ = 2 * Real.cos (γ / 2) ^ 2 - 1 := by
          simpa [mul_div_cancel₀ γ (two_ne_zero : (2 : ℝ) ≠ 0)] using Real.cos_two_mul (γ / 2)
        have hs_nn : 0 ≤ Real.sin γ := Real.sin_nonneg_of_nonneg_of_le_pi hγ0.le hlt.le
        have hs2_eq := Real.sin_sq_add_cos_sq (γ / 2)
        nlinarith [ht2.1, sq_pos_of_pos (show 0 < 1 - Real.cos (γ / 2) by linarith)]
      exact ⟨by linarith [ht2.1], by linarith [ht2.1, hc2_gt], ht2.2.ne,
        Or.inl (Or.inl (Or.inr ⟨hlb, ht2.2⟩))⟩
  have hq1 : (0 : ℝ) < (1 / 4 : ℝ) ^ ((α + 1) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  set c_im : ℝ := γ * Real.sqrt (α + 1) / 580 * (1 / 4 : ℝ) ^ ((α + 1) / 2)
  have hc_im_pos : 0 < c_im :=
    mul_pos (div_pos (mul_pos hγ0 (Real.sqrt_pos.mpr (by linarith))) (by norm_num)) hq1
  set d_den : ℝ := (Real.cos (γ / 2) - Real.cos γ) * Real.sqrt γ ^ m
  have hd_pos : 0 < d_den := mul_pos (by linarith) (pow_pos (Real.sqrt_pos.mpr hγ0) m)
  set C : ℝ := (if k = 0 then 1 else c_im⁻¹) / d_den
  refine intervalIntegrable_of_continuousOn_Ioo_bound (c := 1) (C := C) hab
    (by linarith : -1 < (α - 1) / 2)
    (fun t ht ↦ by
      obtain ⟨ht1, htc, ht2, _⟩ := hmem_prop t ht
      exact (continuousAt_oscF_up α β hγ0 hγπ ht1 htc ht2 m k u).continuousWithinAt)
    fun t ht ↦ ?_
  obtain ⟨ht1, htc, ht2, hts⟩ := hmem_prop t ht
  have hw_ge := pow_le_pow_left₀ (Real.sqrt_nonneg γ) (sqrt_le_norm_oscWUpper hγ0 hγπ hts) m
  have h1c_ge : Real.cos (γ / 2) - Real.cos γ ≤ |t - Real.cos γ| := by
    rcases hsub ht with ht1' | ht2'
    · rw [abs_of_pos (by linarith [ht1'.1, hcos.2])]; linarith [ht1'.1]
    · rw [abs_of_pos (by linarith [ht2'.1, hc2_gt])]; linarith [ht2'.1]
  have htp1_ge : 1 ≤ |t + 1| := by
    rcases hsub ht with ht1' | ht2'
    · rw [abs_of_pos (by linarith [ht1'.1])]; linarith [ht1'.1]
    · rw [abs_of_pos (by linarith [ht2'.1])]; linarith [ht2'.1]
  have ht1_le1 : |t - 1| ≤ 1 := abs_le.mpr (by
    rcases hsub ht with ht1' | ht2'
    · constructor <;> linarith [ht1'.1, ht1'.2]
    · constructor <;> linarith [ht2'.1, ht2'.2])
  have ht1_pos : 0 < |t - 1| := abs_pos.mpr (sub_ne_zero.mpr ht2)
  have him_ge : c_im * |t - 1| ^ ((α + 1) / 2) ≤ ‖oscWUpper γ t - (u : ℂ)‖ := by
    have h1 := abs_im_oscWUpper_ge_near_one hγ0 hγπ hα (hsub ht)
    have hq_ge : 1 / 4 ≤ |(t + 1) / (2 * (t - Real.cos γ))| := by
      have htc_le : |t - Real.cos γ| ≤ 2 := abs_le.mpr (by
        rcases hsub ht with ht1' | ht2'
        · constructor <;> linarith [ht1'.1, ht1'.2, hcos.2]
        · constructor <;> linarith [ht2'.1, ht2'.2, hcos.2])
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), le_div_iff₀ (by positivity)]
      linarith [htp1_ge, htc_le]
    have hrp := Real.rpow_le_rpow (by positivity) hq_ge (by linarith : 0 ≤ (α + 1) / 2)
    have him_eq : |(oscWUpper γ t - (u : ℂ)).im| = |(oscWUpper γ t).im| := by simp
    refine le_trans ?_ (him_eq ▸ Complex.abs_im_le_norm (oscWUpper γ t - (u : ℂ)))
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrp (by positivity : 0 ≤ γ * Real.sqrt (α + 1) / 580))
      (Real.rpow_nonneg ht1_pos.le ((α + 1) / 2))
    have hc_eq : c_im * |t - 1| ^ ((α + 1) / 2) =
        γ * Real.sqrt (α + 1) / 580 * (1 / 4 : ℝ) ^ ((α + 1) / 2) *
          |t - 1| ^ ((α + 1) / 2) := rfl
    linarith
  have hamp_le : ‖oscAmplitudeUpper α β γ t‖ ≤
      |t - 1| ^ α / (Real.cos (γ / 2) - Real.cos γ) := by
    rw [norm_oscAmplitudeUpper α β ht1 htc ht2, abs_sub_comm 1 t]
    exact div_le_div₀ (by positivity) (mul_le_of_le_one_right (Real.rpow_nonneg ht1_pos.le _)
      (Real.rpow_le_one_of_one_le_of_nonpos htp1_ge hβ0)) (by linarith) h1c_ge
  rw [norm_div, norm_mul, norm_pow, norm_pow]
  have h1c_pos : 0 < Real.cos (γ / 2) - Real.cos γ := by linarith
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
  · simp only [pow_zero, mul_one, ↓reduceIte, C, d_den]
    refine (div_le_div₀ (div_nonneg (Real.rpow_nonneg ht1_pos.le _) h1c_pos.le) hamp_le
      (pow_pos (Real.sqrt_pos.mpr hγ0) m) hw_ge).trans ?_
    rw [div_div]
    have hrpow : |t - 1| ^ α ≤ |t - 1| ^ ((α - 1) / 2) :=
      Real.rpow_le_rpow_of_exponent_ge ht1_pos ht1_le1 (by linarith)
    exact (div_le_div_of_nonneg_right hrpow hd_pos.le).trans_eq (by ring)
  · simp only [pow_one, one_ne_zero, ↓reduceIte, C, d_den]
    have hrpow : |t - 1| ^ α / |t - 1| ^ ((α + 1) / 2) = |t - 1| ^ ((α - 1) / 2) := by
      rw [← Real.rpow_sub ht1_pos]
      congr 1; ring
    calc ‖oscAmplitudeUpper α β γ t‖ / (‖oscWUpper γ t‖ ^ m * ‖oscWUpper γ t - (u : ℂ)‖)
        ≤ (|t - 1| ^ α / (Real.cos (γ / 2) - Real.cos γ)) /
            (Real.sqrt γ ^ m * (c_im * |t - 1| ^ ((α + 1) / 2))) :=
          div_le_div₀ (div_nonneg (Real.rpow_nonneg ht1_pos.le _) h1c_pos.le) hamp_le
            (mul_pos (pow_pos (Real.sqrt_pos.mpr hγ0) m)
              (mul_pos hc_im_pos (Real.rpow_pos_of_pos ht1_pos _)))
            (mul_le_mul hw_ge him_ge (mul_nonneg hc_im_pos.le (Real.rpow_nonneg ht1_pos.le _))
              (pow_nonneg (norm_nonneg _) m))
      _ = c_im⁻¹ / ((Real.cos (γ / 2) - Real.cos γ) * Real.sqrt γ ^ m) *
            (|t - 1| ^ α / |t - 1| ^ ((α + 1) / 2)) := by
          field_simp [hc_im_pos.ne', h1c_pos.ne',
            (pow_ne_zero m (Real.sqrt_pos.mpr hγ0).ne'),
            (Real.rpow_pos_of_pos ht1_pos ((α + 1) / 2)).ne']
      _ = c_im⁻¹ / ((Real.cos (γ / 2) - Real.cos γ) * Real.sqrt γ ^ m) *
            |t - 1| ^ ((α - 1) / 2) := by rw [hrpow]

private theorem integrable_slit_near_neg_one (α β : ℝ) {γ : ℝ} (hγ0 : 0 < γ)
    (hγπ : γ ≤ Real.pi / 2) (hβ : -1 < β) (hα0 : α ≤ 0) (m k : ℕ) (hk : k ≤ 1) (u : ℝ)
    {a b : ℝ} (hab : a ≤ b)
    (hsub : Set.Ioo a b ⊆ Set.Ico (-1 - Real.sqrt (Real.cos γ + 1)) (-1) ∪
      Set.Ioc (-1) (1 - Real.sqrt 3)) :
    IntervalIntegrable
      (fun t ↦ oscAmplitudeUpper α β γ t / ((oscWUpper γ t) ^ m * (oscWUpper γ t - (u : ℂ)) ^ k))
      volume a b := by
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  have hcos := osc_cos_mem_Ioo hγ0 hγπ
  have hc_nn : 0 ≤ Real.cos γ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hγπ⟩
  have hs3_gt : (3 / 2 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs3_lt : Real.sqrt 3 < 7 / 4 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hsq_le2 : Real.sqrt (Real.cos γ + 1) ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_two, by linarith [Real.cos_le_one γ]⟩
  have hmem_prop : ∀ t ∈ Set.Ioo a b, t ≠ -1 ∧ t ≠ Real.cos γ ∧ t ≠ 1 ∧
      t ∈ Set.Ioc 1 (Real.cos γ + 4 * Real.exp 1) ∪
        Set.Ico (Real.cos γ + Real.sin γ ^ 2 / 8) 1 ∪
        Set.Ioc (-1) (Real.cos γ - Real.sin γ ^ 2 / 8) ∪
        Set.Ico (-4 * Real.exp 1 + Real.cos γ) (-1) := fun t ht ↦ by
    rcases hsub ht with ht1 | ht2
    · exact ⟨ht1.2.ne, by linarith [ht1.2, hc_nn], by linarith [ht1.2],
        Or.inr ⟨by linarith [ht1.1, hsq_le2, Real.exp_one_gt_two, hc_nn, Real.cos_le_one γ],
          ht1.2⟩⟩
    · exact ⟨ht2.1.ne', by linarith [ht2.2, hc_nn], by linarith [ht2.2],
        Or.inl (Or.inr ⟨ht2.1, by linarith [ht2.2, Real.sin_sq_le_one γ, hc_nn]⟩)⟩
  have hq1 : (0 : ℝ) < (1 / 8 : ℝ) ^ ((β + 1) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  set c_im : ℝ := γ * Real.sqrt (β + 1) / (74 * Real.pi * (Real.pi - γ)) *
    (1 / 8 : ℝ) ^ ((β + 1) / 2)
  have hc_im_pos : 0 < c_im :=
    mul_pos (div_pos (mul_pos hγ0 (Real.sqrt_pos.mpr (by linarith)))
      (mul_pos (mul_pos (by norm_num) Real.pi_pos) (by linarith [Real.pi_pos]))) hq1
  set d_den : ℝ := (Real.sqrt 3 - 1) * Real.sqrt γ ^ m
  have hd_pos : 0 < d_den := mul_pos (by linarith) (pow_pos (Real.sqrt_pos.mpr hγ0) m)
  set C : ℝ := (if k = 0 then (2 : ℝ) ^ ((β + 1) / 2) else c_im⁻¹) / d_den
  refine intervalIntegrable_of_continuousOn_Ioo_bound (c := -1) (C := C) hab
    (by linarith : -1 < (β - 1) / 2)
    (fun t ht ↦ by
      obtain ⟨ht1, htc, ht2, _⟩ := hmem_prop t ht
      exact (continuousAt_oscF_up α β hγ0 hγπ ht1 htc ht2 m k u).continuousWithinAt)
    fun t ht ↦ ?_
  obtain ⟨ht1, htc, ht2, hts⟩ := hmem_prop t ht
  have hw_ge := pow_le_pow_left₀ (Real.sqrt_nonneg γ) (sqrt_le_norm_oscWUpper hγ0 hγπ hts) m
  have h1t_ge : 1 ≤ |1 - t| := by
    rcases hsub ht with ht1' | ht2'
    · rw [abs_of_pos (by linarith [ht1'.2])]; linarith [ht1'.2]
    · rw [abs_of_pos (by linarith [ht2'.2])]; linarith [ht2'.2]
  have htc_ge : Real.sqrt 3 - 1 ≤ |t - Real.cos γ| := by
    rcases hsub ht with ht1' | ht2'
    · rw [abs_of_neg (by linarith [ht1'.2, hc_nn])]; linarith [ht1'.2, hc_nn]
    · rw [abs_of_neg (by linarith [ht2'.2, hc_nn])]; linarith [ht2'.2, hc_nn]
  have htp1_le2 : |t - (-1 : ℝ)| ≤ 2 := by
    rw [sub_neg_eq_add]; refine abs_le.mpr ?_
    rcases hsub ht with ht1' | ht2'
    · constructor <;> linarith [ht1'.1, ht1'.2]
    · constructor <;> linarith [ht2'.1, ht2'.2]
  have htp1_pos : 0 < |t - (-1 : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr ht1)
  have him_ge : c_im * |t - (-1 : ℝ)| ^ ((β + 1) / 2) ≤ ‖oscWUpper γ t - (u : ℂ)‖ := by
    have h1 := abs_im_oscWUpper_ge_near_neg_one hγ0 hγπ hβ (hsub ht)
    have hq_ge : 1 / 8 ≤ |(t - 1) / (2 * (t - Real.cos γ))| := by
      have htc_le : |t - Real.cos γ| ≤ 4 := abs_le.mpr (by
        rcases hsub ht with ht1' | ht2'
        · constructor <;> linarith [ht1'.1, ht1'.2, hcos.2]
        · constructor <;> linarith [ht2'.1, ht2'.2, hcos.2])
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), le_div_iff₀ (by positivity)]
      linarith [show 1 ≤ |t - 1| by rwa [abs_sub_comm], htc_le]
    have hrp := Real.rpow_le_rpow (by positivity) hq_ge (by linarith : 0 ≤ (β + 1) / 2)
    have him_eq : |(oscWUpper γ t - (u : ℂ)).im| = |(oscWUpper γ t).im| := by simp
    refine le_trans ?_ (him_eq ▸ Complex.abs_im_le_norm (oscWUpper γ t - (u : ℂ)))
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrp
      (by positivity : 0 ≤ γ * Real.sqrt (β + 1) / (74 * Real.pi * (Real.pi - γ))))
      (Real.rpow_nonneg htp1_pos.le ((β + 1) / 2))
    rw [sub_neg_eq_add] at hmul ⊢
    have hc_eq : c_im * |t + 1| ^ ((β + 1) / 2) =
        γ * Real.sqrt (β + 1) / (74 * Real.pi * (Real.pi - γ)) * (1 / 8 : ℝ) ^ ((β + 1) / 2) *
          |t + 1| ^ ((β + 1) / 2) := rfl
    linarith
  have hamp_le : ‖oscAmplitudeUpper α β γ t‖ ≤
      |t - (-1 : ℝ)| ^ β / (Real.sqrt 3 - 1) := by
    rw [norm_oscAmplitudeUpper α β ht1 htc ht2, sub_neg_eq_add]
    exact div_le_div₀ (by positivity) (mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_le_one_of_one_le_of_nonpos h1t_ge hα0)) (by linarith) htc_ge
  rw [norm_div, norm_mul, norm_pow, norm_pow]
  have hs3_pos : 0 < Real.sqrt 3 - 1 := by linarith
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
  · simp only [pow_zero, mul_one, ↓reduceIte, C, d_den]
    have hrpow_le : |t - (-1 : ℝ)| ^ β ≤
        (2 : ℝ) ^ ((β + 1) / 2) * |t - (-1 : ℝ)| ^ ((β - 1) / 2) := by
      rw [show |t - (-1 : ℝ)| ^ β =
          |t - (-1 : ℝ)| ^ ((β + 1) / 2) * |t - (-1 : ℝ)| ^ ((β - 1) / 2) by
        rw [← Real.rpow_add htp1_pos]; congr 1; ring]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow htp1_pos.le htp1_le2 (by linarith))
        (Real.rpow_nonneg htp1_pos.le _)
    refine (div_le_div₀ (div_nonneg (Real.rpow_nonneg htp1_pos.le _) hs3_pos.le) hamp_le
      (pow_pos (Real.sqrt_pos.mpr hγ0) m) hw_ge).trans ?_
    rw [div_div]
    exact (div_le_div_of_nonneg_right hrpow_le hd_pos.le).trans_eq (by ring)
  · simp only [pow_one, one_ne_zero, ↓reduceIte, C, d_den]
    have hrpow : |t - (-1 : ℝ)| ^ β / |t - (-1 : ℝ)| ^ ((β + 1) / 2) =
        |t - (-1 : ℝ)| ^ ((β - 1) / 2) := by
      rw [← Real.rpow_sub htp1_pos]
      congr 1; ring
    calc ‖oscAmplitudeUpper α β γ t‖ / (‖oscWUpper γ t‖ ^ m * ‖oscWUpper γ t - (u : ℂ)‖)
        ≤ (|t - (-1 : ℝ)| ^ β / (Real.sqrt 3 - 1)) /
            (Real.sqrt γ ^ m * (c_im * |t - (-1 : ℝ)| ^ ((β + 1) / 2))) :=
          div_le_div₀ (div_nonneg (Real.rpow_nonneg htp1_pos.le _) hs3_pos.le) hamp_le
            (mul_pos (pow_pos (Real.sqrt_pos.mpr hγ0) m)
              (mul_pos hc_im_pos (Real.rpow_pos_of_pos htp1_pos _)))
            (mul_le_mul hw_ge him_ge (mul_nonneg hc_im_pos.le (Real.rpow_nonneg htp1_pos.le _))
              (pow_nonneg (norm_nonneg _) m))
      _ = c_im⁻¹ / ((Real.sqrt 3 - 1) * Real.sqrt γ ^ m) *
            (|t - (-1 : ℝ)| ^ β / |t - (-1 : ℝ)| ^ ((β + 1) / 2)) := by
          field_simp [hc_im_pos.ne', hs3_pos.ne',
            (pow_ne_zero m (Real.sqrt_pos.mpr hγ0).ne'),
            (Real.rpow_pos_of_pos htp1_pos ((β + 1) / 2)).ne']
      _ = c_im⁻¹ / ((Real.sqrt 3 - 1) * Real.sqrt γ ^ m) *
            |t - (-1 : ℝ)| ^ ((β - 1) / 2) := by rw [hrpow]

/-- Interval integrability of the upper-limit integrand
`oscUpperLimit (fun z ↦ oscAmplitude α β γ z / ((oscW γ z) ^ m * (oscW γ z - u) ^ k))` along all
four horizontal slit intervals for `k ≤ 1`. -/
theorem intervalIntegrable_oscUpperLimit_div_oscW_pow_mul_sub (α β : ℝ) {γ : ℝ}
    (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2) (hα : -1 < α) (hα0 : α ≤ 0) (hβ : -1 < β)
    (hβ0 : β ≤ 0) (m : ℕ) {k : ℕ} (hk : k ≤ 1) (u : ℝ) :
    let F := fun z ↦ oscAmplitude α β γ z / ((oscW γ z) ^ m * (oscW γ z - (u : ℂ)) ^ k)
    IntervalIntegrable (oscUpperLimit F) volume (-4 * Real.exp 1 + Real.cos γ) (-1) ∧
      IntervalIntegrable (oscUpperLimit F) volume (-1) (Real.cos γ - Real.sin γ ^ 2 / 8) ∧
      IntervalIntegrable (oscUpperLimit F) volume (Real.cos γ + Real.sin γ ^ 2 / 8) 1 ∧
      IntervalIntegrable (oscUpperLimit F) volume 1 (Real.cos γ + 4 * Real.exp 1) := by
  intro F
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  have hcos := osc_cos_mem_Ioo hγ0 hγπ
  have hsin_pos : 0 < Real.sin γ ^ 2 / 8 :=
    div_pos (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hγ0 hlt)) (by norm_num)
  let F_up : ℝ → ℂ := fun t ↦
    oscAmplitudeUpper α β γ t / ((oscWUpper γ t) ^ m * (oscWUpper γ t - (u : ℂ)) ^ k)
  have hc_int (a b : ℝ) (hab : a ≤ b)
      (h_av : ∀ t ∈ Set.Icc a b, t ≠ -1 ∧ t ≠ Real.cos γ ∧ t ≠ 1) :
      IntervalIntegrable F_up volume a b := by
    refine ContinuousOn.intervalIntegrable (fun t ht ↦ ?_)
    rw [Set.uIcc_of_le hab] at ht
    obtain ⟨ht1, htc, ht2⟩ := h_av t ht
    exact (continuousAt_oscF_up α β hγ0 hγπ ht1 htc ht2 m k u).continuousWithinAt
  have h_ae (a b : ℝ) (hab : a ≤ b)
      (h_av : ∀ t ∈ Set.Ioo a b, t ≠ -1 ∧ t ≠ Real.cos γ ∧ t ≠ 1)
      (hi : IntervalIntegrable F_up volume a b)
        : IntervalIntegrable (oscUpperLimit F) volume a b := by
    refine hi.congr_ae ?_
    change ∀ᵐ t ∂volume.restrict (Set.uIoc a b), F_up t = oscUpperLimit F t
    rw [ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton b)] with t htb htm
    rw [Set.uIoc_of_le hab] at htm
    obtain ⟨ht1, htc, ht2⟩ := h_av t ⟨htm.1, lt_of_le_of_ne htm.2 htb⟩
    exact (oscUpperLimit_div_oscW_pow_mul_sub α β hγ0 hγπ ht1 htc ht2 m k u).symm
  obtain ⟨ε, hε0, hε⟩ := exists_between (oscEpsBound_pos hγ0 hγπ)
  have hord1 := oscSlit_neg_one_outer_ordering hγ0 hγπ hε
  have hord2 := oscSlit_center_neg_one_ordering hγ0 hγπ hε
  have hord3 := oscSlit_one_center_ordering hγ0 hγπ hε
  have hord4 := oscSlit_outer_one_ordering hγ0 hγπ hε
  have hd1_neg : -1 - Real.sqrt (Real.cos γ + 1) < -1 := by linarith
  have hd2_gt : -1 < 1 - Real.sqrt 3 := by linarith
  have hd3_lt : Real.cos (γ / 2) < 1 := by linarith
  have hd4_gt : 1 < 1 + Real.sqrt (1 - Real.cos γ) := by linarith
  have h1 := (hc_int (-4 * Real.exp 1 + Real.cos γ) (-1 - Real.sqrt (Real.cos γ + 1))
      (by linarith [hord1.1]) fun t ht ↦ ⟨by linarith [ht.2, hd1_neg],
        by linarith [ht.2, hd1_neg, hcos.1], by linarith [ht.2, hd1_neg]⟩).trans
    (integrable_slit_near_neg_one α β hγ0 hγπ hβ hα0 m k hk u hd1_neg.le
      fun t ht ↦ Or.inl ⟨ht.1.le, ht.2⟩)
  have h2 := (integrable_slit_near_neg_one α β hγ0 hγπ hβ hα0 m k hk u hd2_gt.le
      fun t ht ↦ Or.inr ⟨ht.1, ht.2.le⟩).trans
    (hc_int (1 - Real.sqrt 3) (Real.cos γ - Real.sin γ ^ 2 / 8) hord2.2.le fun t ht ↦
      ⟨by linarith [ht.1, hd2_gt], by linarith [ht.2, hsin_pos],
        by linarith [ht.2, hsin_pos, hcos.2]⟩)
  have h3 := (hc_int (Real.cos γ + Real.sin γ ^ 2 / 8) (Real.cos (γ / 2)) hord3.1.le fun t ht ↦
      ⟨by linarith [ht.1, hcos.1, hsin_pos], by linarith [ht.1, hsin_pos],
        by linarith [ht.2, hd3_lt]⟩).trans
    (integrable_slit_near_one α β hγ0 hγπ hα hβ0 m k hk u hd3_lt.le
      fun t ht ↦ Or.inr ⟨ht.1.le, ht.2⟩)
  have h4 := (integrable_slit_near_one α β hγ0 hγπ hα hβ0 m k hk u hd4_gt.le
      fun t ht ↦ Or.inl ⟨ht.1, ht.2.le⟩).trans
    (hc_int (1 + Real.sqrt (1 - Real.cos γ)) (Real.cos γ + 4 * Real.exp 1) hord4.2.le fun t ht ↦
      ⟨by linarith [ht.1, hd4_gt], by linarith [ht.1, hd4_gt, hcos.2],
        by linarith [ht.1, hd4_gt]⟩)
  refine ⟨h_ae _ _ (by linarith [hord1.1, hd1_neg]) (fun t ht ↦
      ⟨ht.2.ne, by linarith [ht.2, hcos.1], by linarith [ht.2]⟩) h1,
    h_ae _ _ (by linarith [hd2_gt, hord2.2]) (fun t ht ↦
      ⟨ht.1.ne', by linarith [ht.2, hsin_pos], by linarith [ht.2, hsin_pos, hcos.2]⟩) h2,
    h_ae _ _ (by linarith [hord3.1, hd3_lt]) (fun t ht ↦
      ⟨by linarith [ht.1, hcos.1, hsin_pos], by linarith [ht.1, hsin_pos], ht.2.ne⟩) h3,
    h_ae _ _ (by linarith [hd4_gt, hord4.2]) (fun t ht ↦
      ⟨by linarith [ht.1], by linarith [ht.1, hcos.2], ht.1.ne'⟩) h4⟩

/-- Convergence of the `ε`-regularized keyhole contour integral `oscKeyholeIntegralEps` to the
slit-closed keyhole contour integral `oscKeyholeIntegral` as `ε → 0⁺` for `k ≤ 1`. -/
theorem tendsto_oscKeyholeIntegralEps_pow_mul_sub (α β : ℝ) {γ : ℝ} (hγ0 : 0 < γ)
    (hγπ : γ ≤ Real.pi / 2) (hα : -1 < α) (hα0 : α ≤ 0) (hβ : -1 < β) (hβ0 : β ≤ 0)
    (m : ℕ) {k : ℕ} (hk : k ≤ 1) (u : ℝ) :
    Tendsto
      (fun ε : ℝ ↦ oscKeyholeIntegralEps γ ε
        (fun z ↦ oscAmplitude α β γ z / ((oscW γ z) ^ m * (oscW γ z - (u : ℂ)) ^ k)))
      (𝓝[>] 0)
      (𝓝 (oscKeyholeIntegral γ
        (fun z ↦ oscAmplitude α β γ z / ((oscW γ z) ^ m * (oscW γ z - (u : ℂ)) ^ k)))) := by
  let F : ℂ → ℂ := fun z ↦ oscAmplitude α β γ z / ((oscW γ z) ^ m * (oscW γ z - (u : ℂ)) ^ k)
  have hcos := osc_cos_mem_Ioo hγ0 hγπ
  have h1c : 0 < 1 - Real.cos γ := by linarith [hcos.2]
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin γ ^ 2 / 8 :=
    div_pos (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hγ0 hlt)) (by norm_num)
  have hi := intervalIntegrable_oscUpperLimit_div_oscW_pow_mul_sub α β hγ0 hγπ hα hα0 hβ hβ0 m hk u
  obtain ⟨ε₀, hε₀_pos, hε₀_lt⟩ := exists_between (oscEpsBound_pos hγ0 hγπ)
  have hord1 := oscSlit_neg_one_outer_ordering hγ0 hγπ hε₀_lt
  have hord2 := oscSlit_center_neg_one_ordering hγ0 hγπ hε₀_lt
  have hord3 := oscSlit_one_center_ordering hγ0 hγπ hε₀_lt
  have hord4 := oscSlit_outer_one_ordering hγ0 hγπ hε₀_lt
  have ht_rpow {s : ℝ} (hs : 0 < s) : Tendsto (fun ε : ℝ ↦ ε ^ s) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hs.ne'] using
      (Real.continuousAt_rpow_const 0 s (Or.inr hs.le)).tendsto.mono_left nhdsWithin_le_nhds
  let δ₀ : ℝ := min (oscEpsBound γ) (min ((1 - Real.cos γ) ^ 2 / 8) (Real.exp (-4 * u ^ 2)))
  have hδ₀_pos : 0 < δ₀ :=
    lt_min (oscEpsBound_pos hγ0 hγπ) (lt_min (div_pos (sq_pos_of_pos h1c) (by norm_num))
      (Real.exp_pos _))
  have harc_zero {g : ℝ → ℝ → ℂ} {C s : ℝ} (hC : 0 ≤ C) (hs : 0 < s)
      (hb : ∀ ε : ℝ, 0 < ε → ε < δ₀ → ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, ‖g ε θ‖ ≤ C * ε ^ s) :
      Tendsto (fun ε : ℝ ↦ ∫ θ in (0 : ℝ)..Real.pi, g ε θ) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
      norm_nonneg _) ?_ (by simpa using (ht_rpow hs).const_mul (C * Real.pi)))
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hδ₀_pos), self_mem_nhdsWithin] with ε
      hε_lt (hε0 : 0 < ε)
    have hcongr : (∫ θ in (0 : ℝ)..Real.pi, g ε θ) =
        ∫ θ in (0 : ℝ)..Real.pi, Set.indicator (Set.Ioo 0 Real.pi) (g ε) θ := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton Real.pi)] with θ hθ_ne hθ_mem
      rw [Set.uIoc_of_le Real.pi_pos.le] at hθ_mem
      exact (Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hθ_mem.1, lt_of_le_of_ne hθ_mem.2 hθ_ne⟩)
        (g ε)).symm
    rw [hcongr]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C :=
      C * ε ^ s) fun θ _ ↦ ?_).trans_eq
      (by rw [sub_zero, abs_of_pos Real.pi_pos]; ring)
    by_cases hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi
    · rw [Set.indicator_of_mem hθ]; exact hb ε hε0 hε_lt θ hθ
    · rw [Set.indicator_of_notMem hθ, norm_zero]; positivity
  have hu_mem (ε : ℝ) (hε0 : 0 < ε) (hε_lt : ε < δ₀) :
      u ∈ Set.Icc (-Real.sqrt (-Real.log ε) / 2) (Real.sqrt (-Real.log ε) / 2) := by
    have hlog := Real.log_lt_log hε0
      (lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_right _ _)))
    rw [Real.log_exp] at hlog
    have h2u : 2 * |u| ≤ Real.sqrt (-Real.log ε) :=
      Real.le_sqrt_of_sq_le (by rw [mul_pow, sq_abs]; linarith)
    have hu_abs : |u| ≤ Real.sqrt (-Real.log ε) / 2 := by linarith
    obtain ⟨h1, h2⟩ := abs_le.mp hu_abs
    exact ⟨by linarith, h2⟩
  have hden_ge {w : ℂ} (hw1 : 1 < ‖w‖) (hw2 : 1 / 4 < ‖w - (u : ℂ)‖) :
      1 / 4 ≤ ‖w ^ m * (w - (u : ℂ)) ^ k‖ := by
    rw [norm_mul, norm_pow, norm_pow]
    have h1 : 1 ≤ ‖w‖ ^ m := one_le_pow₀ hw1.le
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · simp only [pow_zero, mul_one]; linarith
    · simp only [pow_one]; nlinarith
  have ht_neg : Tendsto (fun ε : ℝ ↦ ∫ θ in (0 : ℝ)..Real.pi,
      deriv (oscMinusOneArcParam ε) θ * F (oscMinusOneArcParam ε θ)) (𝓝[>] 0) (𝓝 0) :=
    harc_zero (C := 16 / 3) (s := β + 1) (by norm_num) (by linarith) fun ε hε0 hε_lt θ hθ ↦ by
      have hε_b : ε < oscEpsBound γ := lt_of_lt_of_le hε_lt (min_le_left _ _)
      have hε_q : ε < (1 - Real.cos γ) ^ 2 / 8 :=
        lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_left _ _))
      have hden := hden_ge (one_lt_norm_oscW_oscMinusOneArcParam hγ0 hγπ hε0 hε_b hθ)
        (quarter_lt_norm_oscW_sub_oscMinusOneArcParam hγ0 hγπ hε0 hε_b hθ (hu_mem ε hε0 hε_lt))
      have hder : ‖deriv (oscMinusOneArcParam ε) θ‖ = ε := by
        rw [deriv_oscMinusOneArcParam, mul_assoc, norm_mul, Complex.norm_I, one_mul, norm_mul,
          mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hε0.le]
      have hz1 : ‖oscMinusOneArcParam ε θ + 1‖ = ε := by
        rw [oscMinusOneArcParam_def, show -1 + (ε : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) + 1 =
          (ε : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) by ring, norm_mul, mul_comm Complex.I _,
          Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hε0.le]
      have hzc : 3 / 4 ≤ ‖oscMinusOneArcParam ε θ - Real.cos γ‖ := by
        have h := norm_oscMinusOneArcParam_sub_cos_ge (θ := θ) hγ0 hγπ hε0
        have hc_nn : 0 ≤ Real.cos γ :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hγπ⟩
        nlinarith [sq_nonneg (1 - Real.cos γ)]
      have hamp : ‖oscAmplitude α β γ (oscMinusOneArcParam ε θ)‖ ≤ ε ^ β / (3 / 4) := by
        rw [norm_oscAmplitude, norm_sub_rev 1, hz1]
        exact div_le_div₀ (by positivity) (mul_le_of_le_one_left (Real.rpow_nonneg hε0.le _)
          (norm_oscMinusOneArcParam_sub_one_rpow_le hε0 hε_b hα0).1) (by norm_num) hzc
      dsimp only [F]; rw [norm_mul, hder, norm_div]
      calc ε * (‖oscAmplitude α β γ (oscMinusOneArcParam ε θ)‖ /
            ‖oscW γ (oscMinusOneArcParam ε θ) ^ m * (oscW γ (oscMinusOneArcParam ε θ) - u) ^ k‖)
          ≤ ε * ((ε ^ β / (3 / 4)) / (1 / 4)) := mul_le_mul_of_nonneg_left
            (div_le_div₀ (by positivity) hamp (by norm_num) hden) hε0.le
        _ = (16 / 3) * (ε ^ β * ε) := by ring
        _ = (16 / 3) * ε ^ (β + 1) := by rw [← Real.rpow_add_one hε0.ne' β]
  have ht_pos : Tendsto (fun ε : ℝ ↦ ∫ θ in (0 : ℝ)..Real.pi,
      deriv (oscPlusOneArcParam ε) θ * F (oscPlusOneArcParam ε θ)) (𝓝[>] 0) (𝓝 0) :=
    harc_zero (C := 8 / (1 - Real.cos γ)) (s := α + 1)
      (div_nonneg (by norm_num) h1c.le) (by linarith) fun ε hε0 hε_lt θ hθ ↦ by
      have hε_b : ε < oscEpsBound γ := lt_of_lt_of_le hε_lt (min_le_left _ _)
      have hε_q : ε < (1 - Real.cos γ) ^ 2 / 8 :=
        lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_left _ _))
      have hden := hden_ge (one_lt_norm_oscW_oscPlusOneArcParam hγ0 hγπ hε0 hε_b hε_q.le hθ)
        (quarter_lt_norm_oscW_sub_oscPlusOneArcParam
          hγ0 hγπ hε0 hε_b hε_q.le hθ (hu_mem ε hε0 hε_lt))
      have hder : ‖deriv (oscPlusOneArcParam ε) θ‖ = ε := by
        rw [deriv_oscPlusOneArcParam, mul_assoc, norm_mul, Complex.norm_I, one_mul, norm_mul,
          mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hε0.le]
      have h1z : ‖1 - oscPlusOneArcParam ε θ‖ = ε := by
        rw [norm_sub_rev, oscPlusOneArcParam_def,
          show 1 + (ε : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - 1 =
            (ε : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) by ring, norm_mul, mul_comm Complex.I _,
          Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hε0.le]
      have hzc : (1 - Real.cos γ) / 2 ≤ ‖oscPlusOneArcParam ε θ - Real.cos γ‖ := by
        have h := norm_oscPlusOneArcParam_sub_cos_ge (γ := γ) (θ := θ) hε0
        nlinarith [hcos.2]
      have hamp : ‖oscAmplitude α β γ (oscPlusOneArcParam ε θ)‖ ≤
          ε ^ α / ((1 - Real.cos γ) / 2) := by
        rw [norm_oscAmplitude, h1z]
        exact div_le_div₀ (by positivity) (mul_le_of_le_one_right (Real.rpow_nonneg hε0.le _)
          (norm_oscPlusOneArcParam_add_one_rpow_le hε0 hε_b hβ0).1)
          (by linarith [hcos.2]) hzc
      dsimp only [F]; rw [norm_mul, hder, norm_div]
      calc ε * (‖oscAmplitude α β γ (oscPlusOneArcParam ε θ)‖ /
            ‖oscW γ (oscPlusOneArcParam ε θ) ^ m * (oscW γ (oscPlusOneArcParam ε θ) - u) ^ k‖)
          ≤ ε * ((ε ^ α / ((1 - Real.cos γ) / 2)) / (1 / 4)) := mul_le_mul_of_nonneg_left
            (div_le_div₀ (by positivity) hamp (by norm_num) hden) hε0.le
        _ = (8 / (1 - Real.cos γ)) * (ε ^ α * ε) := by
            field_simp [h1c.ne']; ring
        _ = (8 / (1 - Real.cos γ)) * ε ^ (α + 1) := by rw [← Real.rpow_add_one hε0.ne' α]
  have hprim_r {a b : ℝ} (hab : a ≤ b) (hi_ab : IntervalIntegrable (oscUpperLimit F) volume a b)
      (hpos_l : 0 < b - a) :
      Tendsto (fun ε : ℝ ↦ ∫ t in a..(b - ε), oscUpperLimit F t) (𝓝[>] 0)
        (𝓝 (∫ t in a..b, oscUpperLimit F t)) := by
    have hc := intervalIntegral.continuousOn_primitive_interval' (μ := volume) hi_ab
      (Set.left_mem_uIcc (a := a) (b := b))
    have hsub_b : Tendsto (fun ε : ℝ ↦ b - ε) (𝓝[>] 0) (𝓝 b) := by
      have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := b)).sub hid
    have hlim : Tendsto (fun ε : ℝ ↦ b - ε) (𝓝[>] 0) (𝓝[Set.uIcc a b] b) :=
      tendsto_nhdsWithin_iff.mpr ⟨hsub_b, by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hpos_l), self_mem_nhdsWithin] with ε
          (hlt : ε < b - a) (h0 : 0 < ε)
        rw [Set.uIcc_of_le hab]; exact ⟨by linarith, by linarith⟩⟩
    exact (hc b Set.right_mem_uIcc).tendsto.comp hlim
  have hprim_l {a b : ℝ} (hab : a ≤ b) (hi_ab : IntervalIntegrable (oscUpperLimit F) volume a b)
      (hpos_l : 0 < b - a) :
      Tendsto (fun ε : ℝ ↦ ∫ t in (a + ε)..b, oscUpperLimit F t) (𝓝[>] 0)
        (𝓝 (∫ t in a..b, oscUpperLimit F t)) := by
    have hc := intervalIntegral.continuousOn_primitive_interval' (μ := volume) hi_ab.symm
      (Set.left_mem_uIcc (a := b) (b := a))
    have hadd_a : Tendsto (fun ε : ℝ ↦ a + ε) (𝓝[>] 0) (𝓝 a) := by
      have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := a)).add hid
    have hlim : Tendsto (fun ε : ℝ ↦ a + ε) (𝓝[>] 0) (𝓝[Set.uIcc b a] a) :=
      tendsto_nhdsWithin_iff.mpr ⟨hadd_a, by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hpos_l), self_mem_nhdsWithin] with ε
          (hlt : ε < b - a) (h0 : 0 < ε)
        rw [Set.uIcc_of_ge hab]; exact ⟨by linarith, by linarith⟩⟩
    have ht := ((hc a Set.right_mem_uIcc).tendsto.comp hlim).neg
    have h1 : (-∫ t in b..a, oscUpperLimit F t) = ∫ t in a..b, oscUpperLimit F t := by
      rw [intervalIntegral.integral_symm a b, neg_neg]
    have ht' : Tendsto (fun ε : ℝ ↦ -∫ t in b..(a + ε), oscUpperLimit F t) (𝓝[>] 0)
        (𝓝 (∫ t in a..b, oscUpperLimit F t)) := h1 ▸ ht
    exact ht'.congr fun ε ↦ (intervalIntegral.integral_symm b (a + ε)).symm
  have ht_s1 := hprim_r (by linarith [hord1.1, hord1.2]) hi.1 (by linarith [hord1.1, hord1.2])
  have ht_s2 := hprim_l (by linarith [hord2.1, hord2.2]) hi.2.1 (by linarith [hord2.1, hord2.2])
  have ht_s3 := hprim_r (by linarith [hord3.1, hord3.2]) hi.2.2.1 (by linarith [hord3.1, hord3.2])
  have ht_s4 := hprim_l (by linarith [hord4.1, hord4.2]) hi.2.2.2 (by linarith [hord4.1, hord4.2])
  have hsum := ((((((tendsto_const_nhds (x :=
      ∫ θ in (0 : ℝ)..Real.pi, deriv (oscOuterArcParam γ) θ * F (oscOuterArcParam γ θ)).add
    ht_s1).sub ht_neg).add ht_s2).sub
    (tendsto_const_nhds (x :=
      ∫ θ in (0 : ℝ)..Real.pi, deriv (oscCenterArcParam γ) θ * F (oscCenterArcParam γ θ)))).add
    ht_s3).sub ht_pos).add ht_s4
  simp only [sub_zero] at hsum
  rw [oscKeyholeIntegral_def]
  exact hsum.congr fun ε ↦ (oscKeyholeIntegralEps_def γ ε F).symm

/-! ### Section 2: Keyhole Cauchy Formula for `oscSteepestZ` -/

private theorem oscKeyholeIntegralEps_div_pow_sub_eq (α β : ℝ) {γ ε : ℝ} (hγ0 : 0 < γ)
    (hγπ : γ ≤ Real.pi / 2) (hε0 : 0 < ε) (hε : ε < oscEpsBound γ) (n : ℕ) (u : ℝ)
    (hε_im : ε < (oscSteepestZ γ u).im / 2) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * oscKeyholeIntegralEps γ ε
        (fun z ↦ oscAmplitude α β γ z / (oscW γ z - (u : ℂ)) ^ (n + 1)) =
      iteratedDeriv n (fun z ↦ oscAmplitude α β γ z /
        (dslope (oscW γ) (oscSteepestZ γ u) z) ^ (n + 1)) (oscSteepestZ γ u) /
        (n.factorial : ℂ) := by
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  have hcos := osc_cos_mem_Ioo hγ0 hγπ
  set z_u := oscSteepestZ γ u
  have hz_up : z_u ∈ oscUpperHalf := oscSteepestZ_mem_oscUpperHalf hγ0 hγπ u
  have hz_im_pos : 0 < z_u.im := mem_oscUpperHalf_iff.mp hz_up
  let H : ℂ → ℂ := dslope (oscW γ) z_u
  have hH_mul (z : ℂ) : (z - z_u) * H z = oscW γ z - (u : ℂ) := by
    rw [← oscW_oscSteepestZ hγ0 hγπ u]
    simpa [H, smul_eq_mul] using sub_smul_dslope (oscW γ) z_u z
  have hdw_ne : deriv (oscW γ) z_u ≠ 0 :=
    left_ne_zero_of_mul_eq_one (deriv_oscW_mul_deriv_oscSteepestZ hγ0 hγπ u)
  have hH_ne : ∀ z ∈ oscUpperHalf, H z ≠ 0 := fun z hz h0 ↦ by
    by_cases hzz : z = z_u
    · subst hzz; simp only [H, dslope_same] at h0; exact hdw_ne h0
    · have hm := hH_mul z; rw [h0, mul_zero] at hm
      exact hzz ((oscW_eq_ofReal_iff hγ0 hγπ hz u).mp (sub_eq_zero.mp hm.symm))
  let G : ℂ → ℂ := fun z ↦ oscAmplitude α β γ z / (H z) ^ (n + 1)
  have hG_diff : DifferentiableOn ℂ G oscUpperHalf :=
    (differentiableOn_oscAmplitude α β γ).div
      (((Complex.differentiableOn_dslope (isOpen_oscUpperHalf.mem_nhds hz_up)).mpr
        (differentiableOn_oscW hγ0 hlt)).pow (n + 1))
      fun z hz ↦ pow_ne_zero _ (hH_ne z hz)
  have hz_u_le : ‖z_u‖ ≤ 1 + Real.sqrt 2 := norm_oscSteepestZ_le γ u
  have hz_u_im_le : z_u.im ≤ 1 + Real.sqrt 2 :=
    (le_abs_self _).trans ((Complex.abs_im_le_norm z_u).trans hz_u_le)
  have hs2_lt2 : Real.sqrt 2 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hsin_pos : 0 < Real.sin γ ^ 2 / 8 :=
    div_pos (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hγ0 hlt)) (by norm_num)
  set δ_c : ℝ := min (z_u.im / 2) (Real.sin γ ^ 2 / 8)
  have hδ_c_pos : 0 < δ_c := lt_min (half_pos hz_im_pos) hsin_pos
  have hev_cif : ∀ᶠ δ in 𝓝[>] 0,
      (if 0 < δ then
        TauCeti.Contour.Cycle.integral
          (fun z ↦ oscAmplitude α β γ z / (oscW γ z - (u : ℂ)) ^ (n + 1))
          (oscKeyholeCycle γ ε δ hγ0 hγπ hε0)
      else 0) =
      2 * (Real.pi : ℂ) * Complex.I * (iteratedDeriv n G z_u / (n.factorial : ℂ)) := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hδ_c_pos), self_mem_nhdsWithin] with δ
      hδ_lt (hδ0 : 0 < δ)
    have hδ_lt1 : δ < z_u.im / 2 := lt_of_lt_of_le hδ_lt (min_le_left _ _)
    have hδ_lt2 : δ < Real.sin γ ^ 2 / 8 := lt_of_lt_of_le hδ_lt (min_le_right _ _)
    have him_diff : z_u.im / 2 < ‖z_u - ((1 : ℂ) + Complex.I * (δ : ℂ))‖ ∧
        z_u.im / 2 < ‖z_u - ((-1 : ℂ) + Complex.I * (δ : ℂ))‖ := by
      have h1 : ‖z_u - ((1 : ℂ) + Complex.I * (δ : ℂ))‖ ≥ z_u.im - δ := by
        simpa using (le_abs_self _).trans (Complex.abs_im_le_norm (z_u - (1 + Complex.I * (δ : ℂ))))
      have h2 : ‖z_u - ((-1 : ℂ) + Complex.I * (δ : ℂ))‖ ≥ z_u.im - δ := by
        simpa using (le_abs_self _).trans (Complex.abs_im_le_norm (z_u - (-1 +
          Complex.I * (δ : ℂ))))
      exact ⟨by linarith, by linarith⟩
    have hz_out : ‖z_u - (Real.cos γ + Complex.I * (δ : ℂ))‖ < 4 * Real.exp 1 := by
      have htri : ‖z_u - (Real.cos γ + Complex.I * (δ : ℂ))‖ ≤
          ‖z_u‖ + ‖(Real.cos γ : ℂ)‖ + ‖Complex.I * (δ : ℂ)‖ := by
        calc _ ≤ ‖z_u‖ + ‖(Real.cos γ : ℂ) + Complex.I * (δ : ℂ)‖ := norm_sub_le _ _
          _ ≤ ‖z_u‖ + (‖(Real.cos γ : ℂ)‖ + ‖Complex.I * (δ : ℂ)‖) :=
            add_le_add_right (norm_add_le _ _) _
          _ = _ := by ring
      have hcos1 : ‖(Real.cos γ : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one γ
      have hId : ‖Complex.I * (δ : ℂ)‖ = δ := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hδ0.le]
      linarith [Real.exp_one_gt_two]
    have hz_cen : Real.sin γ ^ 2 / 8 < ‖z_u - (Real.cos γ + Complex.I * (δ : ℂ))‖ := by
      have htri := norm_sub_norm_le (z_u - (Real.cos γ : ℂ)) (Complex.I * (δ : ℂ))
      rw [show z_u - (Real.cos γ : ℂ) - Complex.I * (δ : ℂ) =
        z_u - (Real.cos γ + Complex.I * (δ : ℂ)) by ring, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg hδ0.le] at htri
      linarith [sin_sq_div_three_le_norm_oscSteepestZ_sub_cos γ u]
    obtain ⟨hz_not, hwind⟩ := windingNumber_oscKeyholeCycle_eq_one hγ0 hγπ hε0
      (by linarith) hz_out hz_cen (hε_im.trans him_diff.2) (hε_im.trans him_diff.1)
    have hcongr : TauCeti.Contour.Cycle.integral
          (fun z ↦ oscAmplitude α β γ z / (oscW γ z - (u : ℂ)) ^ (n + 1))
          (oscKeyholeCycle γ ε δ hγ0 hγπ hε0) =
        TauCeti.Contour.Cycle.integral (fun z ↦ G z / (z - z_u) ^ (n + 1))
          (oscKeyholeCycle γ ε δ hγ0 hγπ hε0) := by
      refine TauCeti.Contour.Cycle.integral_congr fun z _ ↦ ?_
      dsimp only [G]; rw [div_div, ← mul_pow, mul_comm (H z), hH_mul]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hδ0 h, hcongr,
      TauCeti.Contour.Cycle.cauchyIntegralFormula_iteratedDeriv_nullHomologous
        isOpen_oscUpperHalf hG_diff (oscKeyholeCycle_isIn hγ0 hγπ hε0 hδ0)
        (oscKeyholeCycle_isNullHomologous hγ0 hγπ hε0 hδ0) hz_not n,
      hwind, mul_one]
  have hQ_cont : ContinuousOn (fun z ↦ (oscWExt γ z - (u : ℂ)) ^ (n + 1)) (oscSlitBar γ) :=
    ((continuousOn_oscWExt hγ0 hγπ).sub continuousOn_const).pow (n + 1)
  have hQ_arc : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      (oscWExt γ (oscOuterArcParam γ θ) - (u : ℂ)) ^ (n + 1) ≠ 0 ∧
      (oscWExt γ (oscMinusOneArcParam ε θ) - (u : ℂ)) ^ (n + 1) ≠ 0 ∧
      (oscWExt γ (oscCenterArcParam γ θ) - (u : ℂ)) ^ (n + 1) ≠ 0 ∧
      (oscWExt γ (oscPlusOneArcParam ε θ) - (u : ℂ)) ^ (n + 1) ≠ 0 := fun θ hθ ↦ by
    have hne_end (t : ℝ) (ht1 : t ≠ -1) (htc : t ≠ Real.cos γ) (ht2 : t ≠ 1) :
        (oscWExt γ (t : ℂ) - (u : ℂ)) ^ (n + 1) ≠ 0 := by
      rw [oscWExt_eq_ofReal]
      exact pow_ne_zero _ fun h0 ↦
        oscWUpper_im_ne_zero hγ0 hγπ ht1 htc ht2 (by simpa using congrArg Complex.im h0)
    have hne_im (z : ℂ) (hz : z ∈ oscUpperHalf) (him : z.im < z_u.im) :
        (oscWExt γ z - (u : ℂ)) ^ (n + 1) ≠ 0 := by
      rw [oscWExt_eq_of_im_pos (mem_oscUpperHalf_iff.mp hz)]
      exact pow_ne_zero _ (oscW_sub_ne_zero_of_ne_steepest hγ0 hγπ hz fun h0 ↦ by
        rw [h0] at him; exact him.false)
    have hord1 := oscSlit_neg_one_outer_ordering hγ0 hγπ hε
    have hord2 := oscSlit_center_neg_one_ordering hγ0 hγπ hε
    have hord3 := oscSlit_one_center_ordering hγ0 hγπ hε
    have hord4 := oscSlit_outer_one_ordering hγ0 hγπ hε
    rcases eq_or_lt_of_le hθ.1 with rfl | hθ0
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [oscOuterArcParam_def, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
          ← Complex.ofReal_add]
        exact hne_end (Real.cos γ + 4 * Real.exp 1)
          (by linarith [hcos.1, Real.exp_one_gt_two]) (by linarith [Real.exp_one_gt_two])
          (by linarith [hcos.1, Real.exp_one_gt_two])
      · rw [oscMinusOneArcParam_def, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
          show (-1 : ℂ) + (ε : ℂ) = ((-1 + ε : ℝ) : ℂ) by push_cast; ring]
        exact hne_end (-1 + ε) (by linarith)
          (by linarith [hord2.1, hord2.2, hsin_pos])
          (by linarith [hord2.1, hord2.2, hsin_pos, hcos.2])
      · rw [oscCenterArcParam_def, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
          ← Complex.ofReal_add]
        exact hne_end (Real.cos γ + Real.sin γ ^ 2 / 8)
          (by linarith [hcos.1]) (by linarith) (by linarith [hord3.1, hord3.2])
      · rw [oscPlusOneArcParam_def, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
          show (1 : ℂ) + (ε : ℂ) = ((1 + ε : ℝ) : ℂ) by push_cast; ring]
        exact hne_end (1 + ε) (by linarith) (by linarith [hcos.2]) (by linarith)
    · rcases eq_or_lt_of_le hθ.2 with rfl | hθpi
      · have hexp_pi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
          rw [mul_comm]; exact Complex.exp_pi_mul_I
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [oscOuterArcParam_def, hexp_pi,
            show (Real.cos γ : ℂ) + ((4 * Real.exp 1 : ℝ) : ℂ) * (-1) =
              ((Real.cos γ - 4 * Real.exp 1 : ℝ) : ℂ) by push_cast; ring]
          exact hne_end (Real.cos γ - 4 * Real.exp 1)
            (by linarith [hcos.2, Real.exp_one_gt_two]) (by linarith [Real.exp_one_gt_two])
            (by linarith [hcos.2, Real.exp_one_gt_two])
        · rw [oscMinusOneArcParam_def, hexp_pi,
            show (-1 : ℂ) + (ε : ℂ) * (-1) = ((-1 - ε : ℝ) : ℂ) by push_cast; ring]
          exact hne_end (-1 - ε) (by linarith) (by linarith [hcos.1]) (by linarith)
        · rw [oscCenterArcParam_def, hexp_pi,
            show (Real.cos γ : ℂ) + ((Real.sin γ ^ 2 / 8 : ℝ) : ℂ) * (-1) =
              ((Real.cos γ - Real.sin γ ^ 2 / 8 : ℝ) : ℂ) by push_cast; ring]
          exact hne_end (Real.cos γ - Real.sin γ ^ 2 / 8)
            (by linarith [hord2.1, hord2.2]) (by linarith) (by linarith [hcos.2])
        · rw [oscPlusOneArcParam_def, hexp_pi,
            show (1 : ℂ) + (ε : ℂ) * (-1) = ((1 - ε : ℝ) : ℂ) by push_cast; ring]
          exact hne_end (1 - ε) (by linarith [hord3.1, hord3.2, hcos.1])
            (by linarith [hord3.1, hord3.2, hsin_pos]) (by linarith)
      · have hioo : θ ∈ Set.Ioo (0 : ℝ) Real.pi := ⟨hθ0, hθpi⟩
        have him_eps (c : ℝ) :
            ((c : ℂ) + (ε : ℂ) * Complex.exp (Complex.I * (θ : ℂ))).im < z_u.im := by
          rw [mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          have hsin1 := Real.sin_le_one θ
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_re, Complex.I_im, Complex.add_re]; nlinarith
        refine ⟨?_, hne_im _ (oscMinusOneArcParam_mem_oscUpperHalf hε0 hioo) (by
            simpa [oscMinusOneArcParam_def] using him_eps (-1)), ?_,
          hne_im _ (oscPlusOneArcParam_mem_oscUpperHalf hε0 hioo) (by
            simpa [oscPlusOneArcParam_def] using him_eps 1)⟩
        · have hup := oscOuterArcParam_mem_oscUpperHalf (γ := γ) hioo
          rw [oscWExt_eq_of_im_pos (mem_oscUpperHalf_iff.mp hup)]
          exact pow_ne_zero _ (norm_ne_zero_iff.mp (by
            linarith [one_lt_norm_oscW_sub_oscOuterArcParam hγ0 hγπ hioo u]))
        · have hup := oscCenterArcParam_mem_oscUpperHalf hγ0 hlt hioo
          rw [oscWExt_eq_of_im_pos (mem_oscUpperHalf_iff.mp hup)]
          exact pow_ne_zero _ (norm_ne_zero_iff.mp (by
            linarith [one_lt_norm_oscW_sub_oscCenterArcParam hγ0 hγπ hioo u]))
  have htend := tendsto_oscKeyholeCycle_integral α β hγ0 hγπ hε0 hε
    (Q := fun z ↦ (oscW γ z - (u : ℂ)) ^ (n + 1))
    (Q_ext := fun z ↦ (oscWExt γ z - (u : ℂ)) ^ (n + 1)) hQ_cont
    (fun z hz ↦ by rw [oscWExt_eq_of_im_pos (mem_oscUpperHalf_iff.mp hz)])
    ⟨z_u.im, hz_im_pos, fun z hz him ↦ pow_ne_zero _ (oscW_sub_ne_zero_of_ne_steepest
      hγ0 hγπ hz fun h0 ↦ by rw [h0] at him; exact him.false)⟩
    hQ_arc fun t ht1 htc ht2 ↦ by
      rw [oscWExt_eq_ofReal]
      exact pow_ne_zero _ fun h0 ↦
        oscWUpper_im_ne_zero hγ0 hγπ ht1 htc ht2 (by simpa using congrArg Complex.im h0)
  have hlim := tendsto_nhds_unique htend (tendsto_const_nhds.congr' (EventuallyEq.symm hev_cif))
  rw [hlim, inv_mul_cancel_left₀ two_pi_I_ne_zero]

/-- `ε`-regularized keyhole Cauchy formula representing
`oscAmplitude α β γ (oscSteepestZ γ u) / deriv (oscW γ) (oscSteepestZ γ u)` along `Γ_0^+(ε)`
for sufficiently small `ε`. -/
theorem oscAmplitude_div_deriv_oscW_eq_keyholeEps (α β : ℝ) {γ ε : ℝ} (hγ0 : 0 < γ)
    (hγπ : γ ≤ Real.pi / 2) (hε0 : 0 < ε) (hε : ε < oscEpsBound γ) (u : ℝ)
    (hε_im : ε < (oscSteepestZ γ u).im / 2) :
    oscAmplitude α β γ (oscSteepestZ γ u) / deriv (oscW γ) (oscSteepestZ γ u) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        oscKeyholeIntegralEps γ ε (fun z ↦ oscAmplitude α β γ z / (oscW γ z - (u : ℂ))) := by
  have h := oscKeyholeIntegralEps_div_pow_sub_eq α β hγ0 hγπ hε0 hε 0 u hε_im
  simp only [zero_add, pow_one, iteratedDeriv_zero, dslope_same, Nat.factorial_zero, Nat.cast_one,
    div_one] at h
  exact h.symm

/-- Slit-closed keyhole Cauchy formula representing
`oscAmplitude α β γ (oscSteepestZ γ u) / deriv (oscW γ) (oscSteepestZ γ u)` along `Γ_0^+` for all
`u : ℝ`. -/
theorem oscAmplitude_div_deriv_oscW_eq_keyhole (α β : ℝ) {γ : ℝ} (hγ0 : 0 < γ)
    (hγπ : γ ≤ Real.pi / 2) (hα : -1 < α) (hα0 : α ≤ 0) (hβ : -1 < β) (hβ0 : β ≤ 0) (u : ℝ) :
    oscAmplitude α β γ (oscSteepestZ γ u) / deriv (oscW γ) (oscSteepestZ γ u) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        oscKeyholeIntegral γ (fun z ↦ oscAmplitude α β γ z / (oscW γ z - (u : ℂ))) := by
  have hz_im : 0 < (oscSteepestZ γ u).im := mem_oscUpperHalf_iff.mp
    (oscSteepestZ_mem_oscUpperHalf hγ0 hγπ u)
  have hev : ∀ᶠ ε in 𝓝[>] 0,
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        oscKeyholeIntegralEps γ ε (fun z ↦ oscAmplitude α β γ z / (oscW γ z - (u : ℂ))) =
      oscAmplitude α β γ (oscSteepestZ γ u) / deriv (oscW γ) (oscSteepestZ γ u) := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (lt_min (oscEpsBound_pos hγ0 hγπ)
      (half_pos hz_im))), self_mem_nhdsWithin] with ε hε_lt (hε0 : 0 < ε)
    exact (oscAmplitude_div_deriv_oscW_eq_keyholeEps α β hγ0 hγπ hε0
      (lt_of_lt_of_le hε_lt (min_le_left _ _)) u
      (lt_of_lt_of_le hε_lt (min_le_right _ _))).symm
  have htend := tendsto_oscKeyholeIntegralEps_pow_mul_sub α β hγ0 hγπ hα hα0 hβ hβ0 0
    le_rfl u
  simp only [pow_zero, pow_one, one_mul] at htend
  exact (tendsto_nhds_unique (htend.const_mul (2 * (Real.pi : ℂ) * Complex.I)⁻¹)
    (tendsto_const_nhds.congr' (EventuallyEq.symm hev))).symm

/-! ### Section 3: Asymptotic Coefficients, Remainder Kernel, and Geometric Expansion -/

private theorem osc_local_factors {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (v : ℂ) :
    let t₀ : ℂ := Complex.exp (Complex.I * γ)
    1 - t₀ * (1 + v) = (1 - t₀) * (1 + t₀ / (t₀ - 1) * v) ∧
    t₀ * (1 + v) + 1 = (t₀ + 1) * (1 + t₀ / (t₀ + 1) * v) ∧
    t₀ * (1 + v) - (Real.cos γ : ℂ) =
      (t₀ - Real.cos γ) * (1 + 2 * t₀ ^ 2 / (t₀ ^ 2 - 1) * v) := by
  intro t₀
  have hz : t₀ ∈ oscUpperHalf := by
    dsimp only [t₀]; rw [← oscSaddlePlus_def γ]; exact oscSaddlePlus_mem_oscUpperHalf hγ0 hγπ
  have ht0 : t₀ ≠ 0 := Complex.exp_ne_zero _
  have h1t : 1 - t₀ ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_oscUpperHalf hz)
  have ht1 : t₀ - 1 ≠ 0 := neg_ne_zero.mp (by simpa [neg_sub] using h1t)
  have ht2 : t₀ + 1 ≠ 0 := Complex.slitPlane_ne_zero (add_one_mem_slitPlane_of_mem_oscUpperHalf hz)
  have ht02 : t₀ ^ 2 - 1 ≠ 0 :=
    (show t₀ ^ 2 - 1 = (t₀ - 1) * (t₀ + 1) by ring) ▸ mul_ne_zero ht1 ht2
  have hcos_t₀ : t₀ - (Real.cos γ : ℂ) = (t₀ ^ 2 - 1) / (2 * t₀) := by
    have hsc : (Real.sin γ : ℂ) ^ 2 + (Real.cos γ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq γ
    have ht₀_val : t₀ = (Real.cos γ : ℂ) + (Real.sin γ : ℂ) * Complex.I := by
      rw [show t₀ = Complex.exp (Complex.I * γ) from rfl, mul_comm, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [eq_div_iff (mul_ne_zero two_ne_zero ht0), ht₀_val]
    ring_nf; rw [Complex.I_sq]; linear_combination -hsc
  refine ⟨by field_simp [ht1]; ring, by field_simp [ht2]; ring, ?_⟩
  rw [show t₀ * (1 + v) - (Real.cos γ : ℂ) = (t₀ - Real.cos γ) + t₀ * v by ring, hcos_t₀]
  field_simp [ht0, ht02]

/-- Keyhole representation (`\label{Eq:Aj2}`) of `asymptoticCoeff α β j (exp (i γ))` for
`0 < γ ≤ π / 2`, `-1 < α ≤ 0`, `-1 < β ≤ 0`, and `j : ℕ`. -/
theorem asymptoticCoeff_exp_I_eq_keyhole (α β : ℝ) {γ : ℝ} (hγ0 : 0 < γ)
    (hγπ : γ ≤ Real.pi / 2) (hα : -1 < α) (hα0 : α ≤ 0) (hβ : -1 < β) (hβ0 : β ≤ 0) (j : ℕ) :
    -((Real.Gamma ((j : ℝ) + 1 / 2) : ℂ) * (Complex.exp (2 * Complex.I * γ) - 1) ^ (1 / 2 : ℂ) /
        (4 * ((Real.pi ^ (3 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * γ) *
          (1 - Complex.exp (Complex.I * γ)) ^ (α : ℂ) *
          (Complex.exp (Complex.I * γ) + 1) ^ (β : ℂ))) *
      oscKeyholeIntegral γ (fun z ↦ oscAmplitude α β γ z / (oscW γ z) ^ (2 * j + 1)) =
      asymptoticCoeff α β j (Complex.exp (Complex.I * γ)) := by
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  set t₀ : ℂ := Complex.exp (Complex.I * γ)
  have ht₀_eq : oscSaddlePlus γ = t₀ := oscSaddlePlus_def γ
  have ht₀_up : t₀ ∈ oscUpperHalf := ht₀_eq ▸ oscSaddlePlus_mem_oscUpperHalf hγ0 hlt
  have ht₀_im : 0 < t₀.im := mem_oscUpperHalf_iff.mp ht₀_up
  have ht0 : t₀ ≠ 0 := Complex.exp_ne_zero _
  have ht1 : t₀ ≠ 1 := fun h ↦ ht₀_im.ne' (by simp [h])
  have ht2 : t₀ ≠ -1 := fun h ↦ ht₀_im.ne' (by simp [h])
  have h1t : 1 - t₀ ∈ Complex.slitPlane := one_sub_mem_slitPlane_of_mem_oscUpperHalf ht₀_up
  have ht1s : t₀ + 1 ∈ Complex.slitPlane := add_one_mem_slitPlane_of_mem_oscUpperHalf ht₀_up
  have htc : t₀ - Real.cos γ ∈ Complex.slitPlane :=
    sub_ofReal_mem_slitPlane_of_mem_oscUpperHalf ht₀_up (Real.cos γ)
  have hg0 : oscAmplitude α β γ t₀ ≠ 0 := by
    rw [oscAmplitude_def]
    exact div_ne_zero (mul_ne_zero
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero h1t)))
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero ht1s))))
      (Complex.slitPlane_ne_zero htc)
  have hg_loc : ∀ᶠ v in 𝓝 (0 : ℂ),
      oscAmplitude α β γ (t₀ * (1 + v)) = oscAmplitude α β γ t₀ * localAmp α β t₀ v := by
    filter_upwards [eventually_cpow_mul_one_add h1t (t₀ / (t₀ - 1)) (α : ℂ),
      eventually_cpow_mul_one_add ht1s (t₀ / (t₀ + 1)) (β : ℂ)] with v hc1 hc2
    obtain ⟨hf1, hf2, hf3⟩ := osc_local_factors hγ0 hlt v
    rw [oscAmplitude_def, oscAmplitude_def, localAmp_def, hf1, hf2, hf3, hc1, hc2, div_mul_div_comm]
    congr 1; ring
  have hW_loc : ∀ᶠ v in 𝓝 (0 : ℂ), (oscW γ (t₀ * (1 + v))) ^ 2 = localPsi t₀ v := by
    have hvΩ : ∀ᶠ v in 𝓝 (0 : ℂ), t₀ * (1 + v) ∈ oscUpperHalf :=
      (isOpen_oscUpperHalf.preimage (by fun_prop : Continuous fun v : ℂ ↦ t₀ * (1 + v))).mem_nhds
        (by simpa using ht₀_up)
    filter_upwards [hvΩ, eventually_log_mul_one_add h1t (t₀ / (t₀ - 1)),
      eventually_log_mul_one_add ht1s (t₀ / (t₀ + 1)),
      eventually_log_mul_one_add htc (2 * t₀ ^ 2 / (t₀ ^ 2 - 1))] with v hv hl1 hl2 hl3
    obtain ⟨hf1, hf2, hf3⟩ := osc_local_factors hγ0 hlt v
    rw [oscW_sq hγ0 hlt hv, oscPhase_def, ht₀_eq, oscPhase_def, localPsi_def, hf1, hf2, hf3,
      hl1, hl2, hl3]
    ring
  have hlauw := asymptoticCoeff_eq_iteratedDeriv_dslope j ht0 ht1 ht2 isOpen_oscUpperHalf ht₀_up
    (differentiableOn_oscW hγ0 hlt) hg0 (ht₀_eq ▸ oscW_saddlePlus γ) hg_loc hW_loc
  have hev_eps : ∀ᶠ ε in 𝓝[>] 0,
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        oscKeyholeIntegralEps γ ε (fun z ↦ oscAmplitude α β γ z / (oscW γ z) ^ (2 * j + 1)) =
      iteratedDeriv (2 * j) (fun z ↦ oscAmplitude α β γ z / (dslope (oscW γ) t₀ z) ^ (2 * j + 1))
        t₀ / ((2 * j).factorial : ℂ) := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (lt_min (oscEpsBound_pos hγ0 hγπ)
      (half_pos ht₀_im))), self_mem_nhdsWithin] with ε hε_lt (hε0 : 0 < ε)
    have h := oscKeyholeIntegralEps_div_pow_sub_eq α β hγ0 hγπ hε0
      (lt_of_lt_of_le hε_lt (min_le_left _ _)) (2 * j) 0
      (by simpa [ht₀_eq] using lt_of_lt_of_le hε_lt (min_le_right _ _))
    simpa [ht₀_eq] using h
  have htend := tendsto_oscKeyholeIntegralEps_pow_mul_sub α β hγ0 hγπ hα hα0 hβ hβ0 (2 * j + 1)
    (zero_le_one) 0
  simp only [pow_zero, mul_one, Complex.ofReal_zero, sub_zero] at htend
  have hkey := tendsto_nhds_unique (htend.const_mul (2 * (Real.pi : ℂ) * Complex.I)⁻¹)
    (tendsto_const_nhds.congr' (EventuallyEq.symm hev_eps))
  have hfac_ne : ((2 * j).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hkey' : iteratedDeriv (2 * j)
      (fun z ↦ oscAmplitude α β γ z / (dslope (oscW γ) t₀ z) ^ (2 * j + 1)) t₀ =
      ((2 * j).factorial : ℂ) * ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        oscKeyholeIntegral γ (fun z ↦ oscAmplitude α β γ z / (oscW γ z) ^ (2 * j + 1))) := by
    calc iteratedDeriv (2 * j)
          (fun z ↦ oscAmplitude α β γ z / (dslope (oscW γ) t₀ z) ^ (2 * j + 1)) t₀
        = (iteratedDeriv (2 * j)
            (fun z ↦ oscAmplitude α β γ z / (dslope (oscW γ) t₀ z) ^ (2 * j + 1)) t₀ /
            ((2 * j).factorial : ℂ)) * ((2 * j).factorial : ℂ) := by field_simp [hfac_ne]
      _ = ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            oscKeyholeIntegral γ (fun z ↦ oscAmplitude α β γ z / (oscW γ z) ^ (2 * j + 1))) *
            ((2 * j).factorial : ℂ) := by rw [← hkey]
      _ = ((2 * j).factorial : ℂ) * ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            oscKeyholeIntegral γ (fun z ↦ oscAmplitude α β γ z / (oscW γ z) ^ (2 * j + 1))) :=
          mul_comm _ _
  rw [← hlauw, hkey']
  have hcos_t₀ : t₀ - (Real.cos γ : ℂ) = (Complex.exp (2 * Complex.I * γ) - 1) / (2 * t₀) := by
    have hexp2 : Complex.exp (2 * Complex.I * γ) = t₀ ^ 2 := by
      simp only [t₀, ← Complex.exp_nat_mul]; push_cast; ring_nf
    have hsc : (Real.sin γ : ℂ) ^ 2 + (Real.cos γ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq γ
    have ht₀_val : t₀ = (Real.cos γ : ℂ) + (Real.sin γ : ℂ) * Complex.I := by
      rw [show t₀ = Complex.exp (Complex.I * γ) from rfl, mul_comm, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [hexp2, eq_div_iff (mul_ne_zero two_ne_zero ht0), ht₀_val]
    ring_nf; rw [Complex.I_sq]; linear_combination -hsc
  have he2_ne : Complex.exp (2 * Complex.I * γ) - 1 ≠ 0 := by
    intro h0; rw [h0, zero_div] at hcos_t₀; exact Complex.slitPlane_ne_zero htc hcos_t₀
  set s : ℂ := (Complex.exp (2 * Complex.I * γ) - 1) ^ (1 / 2 : ℂ)
  have hsq_half : s ^ 2 = Complex.exp (2 * Complex.I * γ) - 1 := by
    dsimp only [s]
    rw [Complex.cpow_def_of_ne_zero he2_ne, ← Complex.exp_nat_mul, Nat.cast_ofNat,
      show (2 : ℂ) * (Complex.log _ * (1 / 2 : ℂ)) = Complex.log _ by ring, Complex.exp_log he2_ne]
  have hhalf_ne : s ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hsq_half; exact he2_ne hsq_half.symm
  have hpi3 : Real.pi ^ (3 / 2 : ℝ) = Real.pi * Real.sqrt Real.pi := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add Real.pi_pos,
      Real.rpow_one]
  have hder_w : deriv (oscW γ) t₀ = -Complex.I / s := by
    rw [← ht₀_eq]; exact deriv_oscW_saddlePlus_eq_neg_I_div hγ0 hγπ
  have h1a : (1 - t₀) ^ (α : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero h1t))
  have h2b : (t₀ + 1) ^ (β : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero ht1s))
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsqpi_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  rw [hder_w, oscAmplitude_def, hcos_t₀, hpi3, Complex.ofReal_mul]
  field_simp [hhalf_ne, hpi_ne, hsqpi_ne, Complex.I_ne_zero, ht0, h1a, h2b, hfac_ne, hg0, he2_ne]
  rw [hsq_half, show ((j : ℝ) * 2 + 1) / 2 = (j : ℝ) + 1 / 2 by ring]
  ring

/-- Normalization identity at `j = 0`: the leading oscillatory keyhole integral of
`oscAmplitude α β γ z / oscW γ z` equals `1` after multiplying by the saddle prefactor. -/
theorem oscKeyholeIntegral_div_oscW (α β : ℝ) {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2)
    (hα : -1 < α) (hα0 : α ≤ 0) (hβ : -1 < β) (hβ0 : β ≤ 0) :
    -((Complex.exp (2 * Complex.I * γ) - 1) ^ (1 / 2 : ℂ) /
        (4 * (Real.pi : ℂ) * Complex.exp (Complex.I * γ) *
          (1 - Complex.exp (Complex.I * γ)) ^ (α : ℂ) *
          (Complex.exp (Complex.I * γ) + 1) ^ (β : ℂ))) *
      oscKeyholeIntegral γ (fun z ↦ oscAmplitude α β γ z / oscW γ z) = 1 := by
  have hj0 := asymptoticCoeff_exp_I_eq_keyhole α β hγ0 hγπ hα hα0 hβ hβ0 0
  simp only [Nat.mul_zero, zero_add, pow_one, Nat.cast_zero, Real.Gamma_one_half_eq,
    asymptoticCoeff_zero] at hj0
  have hpi3 : Real.pi ^ (3 / 2 : ℝ) = Real.pi * Real.sqrt Real.pi := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add Real.pi_pos,
      Real.rpow_one]
  have hpref : (Real.sqrt Real.pi : ℂ) * (Complex.exp (2 * Complex.I * γ) - 1) ^ (1 / 2 : ℂ) /
      (4 * ((Real.pi ^ (3 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * γ) *
        (1 - Complex.exp (Complex.I * γ)) ^ (α : ℂ) *
        (Complex.exp (Complex.I * γ) + 1) ^ (β : ℂ)) =
      (Complex.exp (2 * Complex.I * γ) - 1) ^ (1 / 2 : ℂ) /
      (4 * (Real.pi : ℂ) * Complex.exp (Complex.I * γ) *
        (1 - Complex.exp (Complex.I * γ)) ^ (α : ℂ) *
        (Complex.exp (Complex.I * γ) + 1) ^ (β : ℂ)) := by
    rw [hpi3, Complex.ofReal_mul]
    have hsqpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
    field_simp [hsqpi]
  rwa [hpref] at hj0

/-- Oscillatory keyhole remainder kernel `C_{p,+}(u)` integrating
`oscAmplitude α β γ z / ((oscW γ z) ^ (2 * p) * (oscW γ z - u))` along `Γ_0^+`
(`\label{Eq:Cpu2}`). -/
noncomputable def oscRemainderKernel (α β γ : ℝ) (p : ℕ) (u : ℝ) : ℂ :=
  oscKeyholeIntegral γ
    (fun z ↦ oscAmplitude α β γ z / ((oscW γ z) ^ (2 * p) * (oscW γ z - (u : ℂ))))

theorem oscRemainderKernel_def (α β γ : ℝ) (p : ℕ) (u : ℝ) :
    oscRemainderKernel α β γ p u =
      oscKeyholeIntegral γ
        (fun z ↦ oscAmplitude α β γ z / ((oscW γ z) ^ (2 * p) * (oscW γ z - (u : ℂ)))) := by
  rfl

private theorem geom_div_sub_identity (g w u : ℂ) (hw : w ≠ 0) (hwu : w - u ≠ 0) :
    ∀ n : ℕ, g / (w - u) =
      (∑ k ∈ Finset.range n, u ^ k * (g / w ^ (k + 1))) + u ^ n * (g / (w ^ n * (w - u)))
  | 0 => by simp
  | n + 1 => by
      rw [geom_div_sub_identity g w u hw hwu n, Finset.sum_range_succ, add_assoc]
      congr 1; rw [pow_succ w n]; field_simp [hw, pow_ne_zero n hw, hwu]; ring

private theorem intervalIntegrable_arc_div_oscW_pow_mul_sub (α β : ℝ) {γ : ℝ} (hγ0 : 0 < γ)
    (hγπ : γ ≤ Real.pi / 2) (hα : -1 < α) (hα0 : α ≤ 0) (hβ : -1 < β) (hβ0 : β ≤ 0)
    (m : ℕ) {k : ℕ} (_hk : k ≤ 1) (u : ℝ) :
    let F := fun z ↦ oscAmplitude α β γ z / ((oscW γ z) ^ m * (oscW γ z - (u : ℂ)) ^ k)
    IntervalIntegrable (fun θ ↦ deriv (oscOuterArcParam γ) θ * F (oscOuterArcParam γ θ))
        volume 0 Real.pi ∧
      IntervalIntegrable (fun θ ↦ deriv (oscCenterArcParam γ) θ * F (oscCenterArcParam γ θ))
        volume 0 Real.pi := by
  intro F
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin γ ^ 2 / 8 :=
    div_pos (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hγ0 hlt)) (by norm_num)
  have h_arc (f : ℝ → ℂ) (hcont_f : Continuous f) (hcont_d : Continuous (deriv f))
      (hmem : ∀ θ ∈ Set.Ioo 0 Real.pi, f θ ∈ oscUpperHalf)
      (hw1 : ∀ θ ∈ Set.Ioo 0 Real.pi, 1 < ‖oscW γ (f θ)‖)
      (hw2 : ∀ θ ∈ Set.Ioo 0 Real.pi, 1 < ‖oscW γ (f θ) - (u : ℂ)‖)
      (C : ℝ) (hC : 0 ≤ C)
      (hamp : ∀ θ ∈ Set.Ioo 0 Real.pi, ‖deriv f θ * oscAmplitude α β γ (f θ)‖ ≤ C) :
      IntervalIntegrable (fun θ ↦ deriv f θ * F (f θ)) volume 0 Real.pi := by
    refine intervalIntegrable_of_continuousOn_Ioo_bound (c := 0) (C := C)
      Real.pi_pos.le (by norm_num : (-1 : ℝ) < 0) (fun θ hθ ↦ ?_) fun θ hθ ↦ ?_
    · have hup := hmem θ hθ
      have hw_ne : oscW γ (f θ) ≠ 0 := norm_ne_zero_iff.mp (by linarith [hw1 θ hθ])
      have hwu_ne : oscW γ (f θ) - (u : ℂ) ≠ 0 := norm_ne_zero_iff.mp (by linarith [hw2 θ hθ])
      have hdw : ContinuousAt (fun t ↦ oscW γ (f t)) θ :=
        (((differentiableOn_oscW hγ0 hlt).continuousOn.continuousWithinAt hup).continuousAt
          (isOpen_oscUpperHalf.mem_nhds hup)).comp hcont_f.continuousAt
      have hda : ContinuousAt (fun t ↦ oscAmplitude α β γ (f t)) θ :=
        (((differentiableOn_oscAmplitude α β γ).continuousOn.continuousWithinAt hup).continuousAt
          (isOpen_oscUpperHalf.mem_nhds hup)).comp hcont_f.continuousAt
      exact (hcont_d.continuousAt.mul
        (hda.div ((hdw.pow m).mul ((hdw.sub continuousAt_const).pow k))
          (mul_ne_zero (pow_ne_zero m hw_ne) (pow_ne_zero k hwu_ne)))).continuousWithinAt
    · have h1 : 1 ≤ ‖oscW γ (f θ)‖ ^ m := one_le_pow₀ (hw1 θ hθ).le
      have h2 : 1 ≤ ‖oscW γ (f θ) - (u : ℂ)‖ ^ k := one_le_pow₀ (hw2 θ hθ).le
      have hden : 1 ≤ ‖(oscW γ (f θ)) ^ m * (oscW γ (f θ) - (u : ℂ)) ^ k‖ := by
        rw [norm_mul, norm_pow, norm_pow]; exact one_le_mul_of_one_le_of_one_le h1 h2
      dsimp only [F]
      rw [← mul_div_assoc, norm_div, Real.rpow_zero, mul_one]
      exact div_le_of_le_mul₀ (norm_nonneg _) hC
        ((hamp θ hθ).trans (le_mul_of_one_le_right hC hden))
  have hcont_out : Continuous (oscOuterArcParam γ) := by
    rw [show oscOuterArcParam γ = fun θ : ℝ ↦
        (Real.cos γ : ℂ) + ((4 * Real.exp 1 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) from
      funext (oscOuterArcParam_def γ)]
    fun_prop
  have hcont_dout : Continuous (deriv (oscOuterArcParam γ)) := by
    rw [show deriv (oscOuterArcParam γ) =
        fun θ : ℝ ↦ Complex.I * ((4 * Real.exp 1 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) by
      ext θ; exact deriv_oscOuterArcParam γ θ]
    fun_prop
  have hcont_cen : Continuous (oscCenterArcParam γ) := by
    rw [show oscCenterArcParam γ = fun θ : ℝ ↦
        (Real.cos γ : ℂ) + ((Real.sin γ ^ 2 / 8 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) from
      funext (oscCenterArcParam_def γ)]
    fun_prop
  have hcont_dcen : Continuous (deriv (oscCenterArcParam γ)) := by
    rw [show deriv (oscCenterArcParam γ) =
        fun θ : ℝ ↦ Complex.I * ((Real.sin γ ^ 2 / 8 : ℝ) : ℂ) *
          Complex.exp (Complex.I * (θ : ℂ)) by
      ext θ; exact deriv_oscCenterArcParam γ θ]
    fun_prop
  refine ⟨h_arc (oscOuterArcParam γ) hcont_out hcont_dout
      (fun _ hθ ↦ oscOuterArcParam_mem_oscUpperHalf hθ)
      (fun _ hθ ↦ one_lt_norm_oscW_oscOuterArcParam hγ0 hγπ hθ)
      (fun _ hθ ↦ one_lt_norm_oscW_sub_oscOuterArcParam hγ0 hγπ hθ u) 1 zero_le_one
      fun θ _ ↦ ?_,
    h_arc (oscCenterArcParam γ) hcont_cen hcont_dcen
      (fun _ hθ ↦ oscCenterArcParam_mem_oscUpperHalf hγ0 hlt hθ)
      (fun _ hθ ↦ one_lt_norm_oscW_oscCenterArcParam hγ0 hγπ hθ)
      (fun _ hθ ↦ one_lt_norm_oscW_sub_oscCenterArcParam hγ0 hγπ hθ u)
      (24 * γ ^ (2 * α)) (mul_nonneg (by norm_num) (Real.rpow_nonneg hγ0.le _))
      fun θ _ ↦ ?_⟩
  · have hder : ‖deriv (oscOuterArcParam γ) θ‖ = 4 * Real.exp 1 := by
      rw [deriv_oscOuterArcParam, mul_assoc, norm_mul, Complex.norm_I, one_mul, norm_mul,
        mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [norm_mul, hder, norm_oscAmplitude, norm_oscOuterArcParam_sub_cos]
    have h1 := (norm_oscOuterArcParam_sub_one_rpow_le (γ := γ) (θ := θ) hα0).1
    have h2 := (norm_oscOuterArcParam_add_one_rpow_le (γ := γ) (θ := θ) hβ0).1
    have hprod : ‖1 - oscOuterArcParam γ θ‖ ^ α * ‖oscOuterArcParam γ θ + 1‖ ^ β ≤ 1 := by
      rw [norm_sub_rev 1]; exact (mul_le_mul h1 h2 (by positivity) zero_le_one).trans_eq (one_mul 1)
    have hdiv : ‖1 - oscOuterArcParam γ θ‖ ^ α * ‖oscOuterArcParam γ θ + 1‖ ^ β /
        (4 * Real.exp 1) ≤ 1 / (4 * Real.exp 1) :=
      div_le_div_of_nonneg_right hprod (by positivity)
    exact (mul_le_mul_of_nonneg_left hdiv (by positivity)).trans_eq (by field_simp)
  · have hder : ‖deriv (oscCenterArcParam γ) θ‖ = Real.sin γ ^ 2 / 8 := by
      rw [deriv_oscCenterArcParam, mul_assoc, norm_mul, Complex.norm_I, one_mul, norm_mul,
        mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hsin_pos.le]
    rw [norm_mul, hder, norm_oscAmplitude, norm_oscCenterArcParam_sub_cos]
    have h1 := norm_oscCenterArcParam_sub_one_rpow_le (θ := θ) hγ0 hγπ hα hα0
    have h2 := norm_oscCenterArcParam_add_one_rpow_le (θ := θ) hγ0 hγπ hβ hβ0
    have hprod : ‖1 - oscCenterArcParam γ θ‖ ^ α * ‖oscCenterArcParam γ θ + 1‖ ^ β ≤
        24 * γ ^ (2 * α) := by
      rw [norm_sub_rev 1]
      exact (mul_le_mul h1 h2 (Real.rpow_nonneg (norm_nonneg _) _)
        (mul_nonneg (by norm_num) (Real.rpow_nonneg hγ0.le _))).trans_eq (by ring)
    have hdiv : ‖1 - oscCenterArcParam γ θ‖ ^ α * ‖oscCenterArcParam γ θ + 1‖ ^ β /
        (Real.sin γ ^ 2 / 8) ≤ (24 * γ ^ (2 * α)) / (Real.sin γ ^ 2 / 8) :=
      div_le_div_of_nonneg_right hprod hsin_pos.le
    have hsin_ne : Real.sin γ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hγ0 hlt).ne'
    exact (mul_le_mul_of_nonneg_left hdiv hsin_pos.le).trans_eq
      (by field_simp [hsin_pos.ne', hsin_ne])

/-- Truncated geometric-series expansion of the oscillatory keyhole integral into inverse-power
moments and `oscRemainderKernel` (`\label{Eq:I2juer}`). -/
theorem oscKeyholeIntegral_div_sub_eq_sum (α β : ℝ) {γ : ℝ} (hγ0 : 0 < γ)
    (hγπ : γ ≤ Real.pi / 2) (hα : -1 < α) (hα0 : α ≤ 0) (hβ : -1 < β) (hβ0 : β ≤ 0)
    (p : ℕ) (u : ℝ) :
    oscKeyholeIntegral γ (fun z ↦ oscAmplitude α β γ z / (oscW γ z - (u : ℂ))) =
      (∑ k ∈ Finset.range (2 * p),
        (u : ℂ) ^ k * oscKeyholeIntegral γ
          (fun z ↦ oscAmplitude α β γ z / (oscW γ z) ^ (k + 1))) +
      (u : ℂ) ^ (2 * p) * oscRemainderKernel α β γ p u := by
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  have hcos := osc_cos_mem_Ioo hγ0 hγπ
  have hsin_pos : 0 < Real.sin γ ^ 2 / 8 :=
    div_pos (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hγ0 hlt)) (by norm_num)
  obtain ⟨ε, hε0, hε⟩ := exists_between (oscEpsBound_pos hγ0 hγπ)
  have hord1 := oscSlit_neg_one_outer_ordering hγ0 hγπ hε
  have hord2 := oscSlit_center_neg_one_ordering hγ0 hγπ hε
  have hord3 := oscSlit_one_center_ordering hγ0 hγπ hε
  have hord4 := oscSlit_outer_one_ordering hγ0 hγπ hε
  let F_sub : ℂ → ℂ := fun z ↦ oscAmplitude α β γ z / (oscW γ z - (u : ℂ))
  let F_pow : ℕ → ℂ → ℂ := fun k z ↦ oscAmplitude α β γ z / (oscW γ z) ^ (k + 1)
  let F_rem : ℂ → ℂ := fun z ↦
    oscAmplitude α β γ z / ((oscW γ z) ^ (2 * p) * (oscW γ z - (u : ℂ)))
  have hi_arc (m k : ℕ) (hk : k ≤ 1) :=
    intervalIntegrable_arc_div_oscW_pow_mul_sub α β hγ0 hγπ hα hα0 hβ hβ0 m hk u
  have hi_slit (m k : ℕ) (hk : k ≤ 1) :=
    intervalIntegrable_oscUpperLimit_div_oscW_pow_mul_sub α β hγ0 hγπ hα hα0 hβ hβ0 m hk u
  have harc_expand (f : ℝ → ℂ)
      (hw_ne : ∀ θ ∈ Set.Ioo 0 Real.pi, oscW γ (f θ) ≠ 0)
      (hwu_ne : ∀ θ ∈ Set.Ioo 0 Real.pi, oscW γ (f θ) - (u : ℂ) ≠ 0)
      (hi_sub : IntervalIntegrable (fun θ ↦ deriv f θ * F_sub (f θ)) volume 0 Real.pi)
      (hi_pow : ∀ k : ℕ,
        IntervalIntegrable (fun θ ↦ deriv f θ * F_pow k (f θ)) volume 0 Real.pi)
      (hi_rem : IntervalIntegrable (fun θ ↦ deriv f θ * F_rem (f θ)) volume 0 Real.pi) :
      (∫ θ in (0 : ℝ)..Real.pi, deriv f θ * F_sub (f θ)) =
        (∑ k ∈ Finset.range (2 * p),
          (u : ℂ) ^ k * ∫ θ in (0 : ℝ)..Real.pi, deriv f θ * F_pow k (f θ)) +
        (u : ℂ) ^ (2 * p) * ∫ θ in (0 : ℝ)..Real.pi, deriv f θ * F_rem (f θ) := by
    let gk : ℕ → ℝ → ℂ := fun k θ ↦ (u : ℂ) ^ k * (deriv f θ * F_pow k (f θ))
    have hgk_int : ∀ k ∈ Finset.range (2 * p), IntervalIntegrable (gk k) volume 0 Real.pi :=
      fun k _ ↦ (hi_pow k).const_mul _
    have hsum_int : IntervalIntegrable (fun θ ↦ ∑ k ∈ Finset.range (2 * p), gk k θ)
        volume 0 Real.pi := by
      convert IntervalIntegrable.sum (Finset.range (2 * p)) hgk_int using 1; funext θ; simp
    have hrem_int : IntervalIntegrable (fun θ ↦ (u : ℂ) ^ (2 * p) * (deriv f θ * F_rem (f θ)))
        volume 0 Real.pi := hi_rem.const_mul _
    have hae : (fun θ ↦ deriv f θ * F_sub (f θ)) =ᵐ[volume.restrict (Set.uIoc 0 Real.pi)]
        fun θ ↦ (∑ k ∈ Finset.range (2 * p), gk k θ) +
          (u : ℂ) ^ (2 * p) * (deriv f θ * F_rem (f θ)) := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton Real.pi)] with θ hθ_ne hθ_mem
      rw [Set.uIoc_of_le Real.pi_pos.le] at hθ_mem
      have hioo : θ ∈ Set.Ioo 0 Real.pi := ⟨hθ_mem.1, lt_of_le_of_ne hθ_mem.2 hθ_ne⟩
      dsimp only [gk, F_sub, F_pow, F_rem]
      rw [geom_div_sub_identity (oscAmplitude α β γ (f θ)) (oscW γ (f θ)) (u : ℂ)
        (hw_ne θ hioo) (hwu_ne θ hioo) (2 * p), mul_add, Finset.mul_sum]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ by ring) (by ring)
    rw [intervalIntegral.integral_congr_ae_restrict hae,
      intervalIntegral.integral_add hsum_int hrem_int,
      intervalIntegral.integral_finsetSum hgk_int, intervalIntegral.integral_const_mul]
    exact congrArg (· + _) (Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _)
  have hslit_expand (a b : ℝ) (hab : a ≤ b)
      (h_av : ∀ t ∈ Set.Ioo a b, t ≠ -1 ∧ t ≠ Real.cos γ ∧ t ≠ 1)
      (hi_sub : IntervalIntegrable (oscUpperLimit F_sub) volume a b)
      (hi_pow : ∀ k : ℕ, IntervalIntegrable (oscUpperLimit (F_pow k)) volume a b)
      (hi_rem : IntervalIntegrable (oscUpperLimit F_rem) volume a b) :
      (∫ t in a..b, oscUpperLimit F_sub t) =
        (∑ k ∈ Finset.range (2 * p), (u : ℂ) ^ k * ∫ t in a..b, oscUpperLimit (F_pow k) t) +
        (u : ℂ) ^ (2 * p) * ∫ t in a..b, oscUpperLimit F_rem t := by
    let gk : ℕ → ℝ → ℂ := fun k t ↦ (u : ℂ) ^ k * oscUpperLimit (F_pow k) t
    have hgk_int : ∀ k ∈ Finset.range (2 * p), IntervalIntegrable (gk k) volume a b :=
      fun k _ ↦ (hi_pow k).const_mul _
    have hsum_int : IntervalIntegrable (fun t ↦ ∑ k ∈ Finset.range (2 * p), gk k t)
        volume a b := by
      convert IntervalIntegrable.sum (Finset.range (2 * p)) hgk_int using 1; funext t; simp
    have hrem_int : IntervalIntegrable (fun t ↦ (u : ℂ) ^ (2 * p) * oscUpperLimit F_rem t)
        volume a b := hi_rem.const_mul _
    have hae : oscUpperLimit F_sub =ᵐ[volume.restrict (Set.uIoc a b)]
        fun t ↦ (∑ k ∈ Finset.range (2 * p), gk k t) +
          (u : ℂ) ^ (2 * p) * oscUpperLimit F_rem t := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton b)] with t htb htm
      rw [Set.uIoc_of_le hab] at htm
      obtain ⟨ht1, htc, ht2⟩ := h_av t ⟨htm.1, lt_of_le_of_ne htm.2 htb⟩
      have h1 : oscUpperLimit F_sub t = oscAmplitudeUpper α β γ t / (oscWUpper γ t - (u : ℂ)) := by
        simpa [F_sub] using oscUpperLimit_div_oscW_pow_mul_sub α β hγ0 hγπ ht1 htc ht2 0 1 u
      have h2 (k : ℕ) : oscUpperLimit (F_pow k) t =
          oscAmplitudeUpper α β γ t / (oscWUpper γ t) ^ (k + 1) := by
        simpa [F_pow] using oscUpperLimit_div_oscW_pow_mul_sub α β hγ0 hγπ ht1 htc ht2 (k + 1) 0 u
      have h3 : oscUpperLimit F_rem t =
          oscAmplitudeUpper α β γ t / ((oscWUpper γ t) ^ (2 * p) * (oscWUpper γ t - (u : ℂ))) := by
        simpa [F_rem] using oscUpperLimit_div_oscW_pow_mul_sub α β hγ0 hγπ ht1 htc ht2 (2 * p) 1 u
      have him := oscWUpper_im_ne_zero hγ0 hγπ ht1 htc ht2
      have hw_ne : oscWUpper γ t ≠ 0 := fun h0 ↦ him (by simp [h0])
      have hwu_ne : oscWUpper γ t - (u : ℂ) ≠ 0 := fun h0 ↦
        him (by simpa using congrArg Complex.im h0)
      dsimp only [gk]
      simp_rw [h1, h2, h3]
      exact geom_div_sub_identity (oscAmplitudeUpper α β γ t) (oscWUpper γ t) (u : ℂ)
        hw_ne hwu_ne (2 * p)
    rw [intervalIntegral.integral_congr_ae_restrict hae,
      intervalIntegral.integral_add hsum_int hrem_int,
      intervalIntegral.integral_finsetSum hgk_int, intervalIntegral.integral_const_mul]
    exact congrArg (· + _) (Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _)
  have hout := harc_expand (oscOuterArcParam γ)
    (fun θ hθ ↦ norm_ne_zero_iff.mp (by linarith [one_lt_norm_oscW_oscOuterArcParam hγ0 hγπ hθ]))
    (fun θ hθ ↦ norm_ne_zero_iff.mp
      (by linarith [one_lt_norm_oscW_sub_oscOuterArcParam hγ0 hγπ hθ u]))
    (by simpa [F_sub] using (hi_arc 0 1 le_rfl).1)
    (fun k ↦ by simpa [F_pow] using (hi_arc (k + 1) 0 zero_le_one).1)
    (by simpa [F_rem] using (hi_arc (2 * p) 1 le_rfl).1)
  have hcen := harc_expand (oscCenterArcParam γ)
    (fun θ hθ ↦ norm_ne_zero_iff.mp (by linarith [one_lt_norm_oscW_oscCenterArcParam hγ0 hγπ hθ]))
    (fun θ hθ ↦ norm_ne_zero_iff.mp
      (by linarith [one_lt_norm_oscW_sub_oscCenterArcParam hγ0 hγπ hθ u]))
    (by simpa [F_sub] using (hi_arc 0 1 le_rfl).2)
    (fun k ↦ by simpa [F_pow] using (hi_arc (k + 1) 0 zero_le_one).2)
    (by simpa [F_rem] using (hi_arc (2 * p) 1 le_rfl).2)
  have hs1 := hslit_expand (-4 * Real.exp 1 + Real.cos γ) (-1)
    (by linarith [hord1.1, hord1.2])
    (fun t ht ↦ ⟨ht.2.ne, by linarith [ht.2, hcos.1], by linarith [ht.2]⟩)
    (by simpa [F_sub] using (hi_slit 0 1 le_rfl).1)
    (fun k ↦ by simpa [F_pow] using (hi_slit (k + 1) 0 zero_le_one).1)
    (by simpa [F_rem] using (hi_slit (2 * p) 1 le_rfl).1)
  have hs2 := hslit_expand (-1) (Real.cos γ - Real.sin γ ^ 2 / 8)
    (by linarith [hord2.1, hord2.2])
    (fun t ht ↦ ⟨ht.1.ne', by linarith [ht.2, hsin_pos], by linarith [ht.2, hsin_pos, hcos.2]⟩)
    (by simpa [F_sub] using (hi_slit 0 1 le_rfl).2.1)
    (fun k ↦ by simpa [F_pow] using (hi_slit (k + 1) 0 zero_le_one).2.1)
    (by simpa [F_rem] using (hi_slit (2 * p) 1 le_rfl).2.1)
  have hs3 := hslit_expand (Real.cos γ + Real.sin γ ^ 2 / 8) 1
    (by linarith [hord3.1, hord3.2])
    (fun t ht ↦ ⟨by linarith [ht.1, hcos.1, hsin_pos], by linarith [ht.1, hsin_pos], ht.2.ne⟩)
    (by simpa [F_sub] using (hi_slit 0 1 le_rfl).2.2.1)
    (fun k ↦ by simpa [F_pow] using (hi_slit (k + 1) 0 zero_le_one).2.2.1)
    (by simpa [F_rem] using (hi_slit (2 * p) 1 le_rfl).2.2.1)
  have hs4 := hslit_expand 1 (Real.cos γ + 4 * Real.exp 1)
    (by linarith [hord4.1, hord4.2])
    (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.1, hcos.2], ht.1.ne'⟩)
    (by simpa [F_sub] using (hi_slit 0 1 le_rfl).2.2.2)
    (fun k ↦ by simpa [F_pow] using (hi_slit (k + 1) 0 zero_le_one).2.2.2)
    (by simpa [F_rem] using (hi_slit (2 * p) 1 le_rfl).2.2.2)
  rw [oscRemainderKernel_def]
  change oscKeyholeIntegral γ F_sub =
    (∑ k ∈ Finset.range (2 * p), (u : ℂ) ^ k * oscKeyholeIntegral γ (F_pow k)) +
      (u : ℂ) ^ (2 * p) * oscKeyholeIntegral γ F_rem
  simp only [oscKeyholeIntegral_def, hout, hs1, hs2, hcen, hs3, hs4]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

end Papers.arxiv_2508_04520
end
end

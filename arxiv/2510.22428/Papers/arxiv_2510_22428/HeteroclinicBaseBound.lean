module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent E. Coll, Jr. and Lee B. Whitt,
   "Self-Generated Measures and the Centroid Rigidity of Power Laws", arXiv:2510.22428,
   https://arxiv.org/abs/2510.22428. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_22428/README.md.
-/

public import Papers.arxiv_2510_22428.HeteroclinicInverse

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Zero-Input Uniform Bound `scaleOpVal_zero_bound`

Establishes the uniform $O(p_1^{2/5})$ residual bound `scaleOpVal_zero_bound` for `scaleOpVal`
evaluated at the zero perturbation $u = 0$ across all $\tau \in \mathbb{R}$, by splitting into
small ($a \le p_1$), large ($a \ge p_1^{-1}$), and intermediate ($p_1 \le a \le p_1^{-1}$)
regimes (`arXiv:2510.22428`).

## Main declarations
- `scaleOpVal_zero_bound`: uniform bound `|scaleOpVal p₁ p₂ lam 0 τ| ≤ 20000 * p₁ ^ (2 / 5 : ℝ)`.
-/

public section

namespace Papers.arxiv_2510_22428

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Elementary Log, Power, and Weight Helpers -/

private lemma abs_log_div_le {N D Nr Dr dN dD : ℝ}
    (hN_pos : 0 < N) (hD_pos : 0 < D) (hNr : Nr = Dr)
    (hN : |N - Nr| ≤ dN) (hD : |D - Dr| ≤ dD) (h_half : 2 * (dN + dD) ≤ D) :
    |Real.log (N / D)| ≤ 2 * (dN + dD) / D := by
  have hd_nonneg : 0 ≤ dN + dD := by linarith [abs_nonneg (N - Nr), abs_nonneg (D - Dr)]
  have h_sub : |N / D - 1| ≤ (dN + dD) / D := by
    have heq : N / D - 1 = ((N - Nr) - (D - Dr)) / D := by
      field_simp [hD_pos.ne']; rw [hNr]; ring
    rw [heq, abs_div, abs_of_pos hD_pos, div_le_div_iff_of_pos_right hD_pos]
    exact (abs_sub _ _).trans (by linarith)
  have h_half_sub : (dN + dD) / D ≤ 1 / 2 := by rw [div_le_iff₀ hD_pos]; linarith
  have hND_lo : 1 / 2 ≤ N / D := by rw [abs_le] at h_sub; linarith
  have h_ub : Real.log (N / D) ≤ 2 * (dN + dD) / D := by
    have h1 : Real.log (N / D) ≤ N / D - 1 := Real.log_le_sub_one_of_pos (div_pos hN_pos hD_pos)
    have h2 : N / D - 1 ≤ (dN + dD) / D := (abs_le.mp h_sub).2
    have h3 : (dN + dD) / D ≤ 2 * (dN + dD) / D := by
      rw [div_le_div_iff_of_pos_right hD_pos]; linarith
    linarith
  have h_lb : -(2 * (dN + dD) / D) ≤ Real.log (N / D) := by
    have h1 : Real.log (D / N) ≤ D / N - 1 := Real.log_le_sub_one_of_pos (div_pos hD_pos hN_pos)
    have hlog_inv : Real.log (D / N) = -Real.log (N / D) := by
      rw [← Real.log_inv (N / D), inv_div]
    have h_eq : D / N - 1 = (1 - N / D) / (N / D) := by field_simp [hN_pos.ne', hD_pos.ne']
    have hnum : 1 - N / D ≤ (dN + dD) / D := by linarith [(abs_le.mp h_sub).1]
    have h_ratio : (1 - N / D) / (N / D) ≤ ((dN + dD) / D) / (1 / 2) := by
      rcases le_or_gt 0 (1 - N / D) with hpos | hneg
      · calc (1 - N / D) / (N / D) ≤ (1 - N / D) / (1 / 2) :=
              div_le_div_of_nonneg_left hpos (by norm_num) hND_lo
          _ ≤ ((dN + dD) / D) / (1 / 2) := div_le_div_of_nonneg_right hnum (by norm_num)
      · exact le_trans (div_nonpos_of_nonpos_of_nonneg hneg.le (div_pos hN_pos hD_pos).le)
          (div_nonneg (div_nonneg hd_nonneg hD_pos.le) (by norm_num))
    have h_div2 : ((dN + dD) / D) / (1 / 2) = 2 * (dN + dD) / D := by ring
    linarith
  exact abs_le.mpr ⟨h_lb, h_ub⟩

private lemma abs_rpow_sub_rpow_le {x y p : ℝ}
    (hx : 1 / 4 ≤ x) (hy : 1 / 4 ≤ y) (hx1 : x ≤ 1) (hy1 : y ≤ 1)
    (hp0 : 0 ≤ p) (hsmall : 4 * p * |x - y| ≤ 1) :
    |x ^ p - y ^ p| ≤ 8 * p * |x - y| := by
  suffices h : ∀ a b : ℝ, 1 / 4 ≤ a → a ≤ b → b ≤ 1 → 4 * p * (b - a) ≤ 1 →
      0 ≤ b ^ p - a ^ p ∧ b ^ p - a ^ p ≤ 8 * p * (b - a) by
    rcases le_total x y with hxy | hyx
    · have h1 := h x y hx hxy hy1 (by
        have heq : |x - y| = y - x := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
        rwa [← heq])
      rw [abs_sub_comm, abs_of_nonneg h1.1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact h1.2
    · have h1 := h y x hy hyx hx1 (by
        have heq : |x - y| = x - y := abs_of_nonneg (sub_nonneg.mpr hyx)
        rwa [← heq])
      rw [abs_of_nonneg h1.1, abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact h1.2
  intro a b ha hab hb hsm
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have h_le : a ^ p ≤ b ^ p := Real.rpow_le_rpow ha0.le hab hp0
  refine ⟨sub_nonneg.mpr h_le, ?_⟩
  have h_ba : 1 ≤ b / a := (one_le_div ha0).mpr hab
  have hlog_nn : 0 ≤ Real.log (b / a) := Real.log_nonneg h_ba
  have hlog_ub : Real.log (b / a) ≤ 4 * (b - a) := by
    have h1 : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
    have h2 : b / a - 1 = (b - a) / a := by field_simp [ha0.ne']
    have h3 : (b - a) / a ≤ (b - a) / (1 / 4) :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hab) (by norm_num) ha
    linarith
  set t := p * Real.log (b / a)
  have ht0 : 0 ≤ t := mul_nonneg hp0 hlog_nn
  have ht_ub : t ≤ 4 * p * (b - a) := by
    calc p * Real.log (b / a) ≤ p * (4 * (b - a)) := mul_le_mul_of_nonneg_left hlog_ub hp0
      _ = 4 * p * (b - a) := by ring
  have ht1 : |t| ≤ 1 := by rw [abs_of_nonneg ht0]; linarith
  have hexp_bd : (b / a) ^ p - 1 ≤ 8 * p * (b - a) := by
    have hrpow : (b / a) ^ p = Real.exp t := by
      rw [Real.rpow_def_of_pos (div_pos hb0 ha0) p, mul_comm]
    rw [hrpow]
    calc Real.exp t - 1 ≤ |Real.exp t - 1| := le_abs_self _
      _ ≤ 2 * |t| := Real.abs_exp_sub_one_le ht1
      _ = 2 * t := by rw [abs_of_nonneg ht0]
      _ ≤ 8 * p * (b - a) := by linarith
  have ha_pow1 : a ^ p ≤ 1 := Real.rpow_le_one ha0.le (hab.trans hb) hp0
  have h_fac : b ^ p - a ^ p = a ^ p * ((b / a) ^ p - 1) := by
    rw [Real.div_rpow hb0.le ha0.le]
    field_simp [(Real.rpow_pos_of_pos ha0 p).ne']
  rw [h_fac]
  calc a ^ p * ((b / a) ^ p - 1)
      ≤ 1 * (8 * p * (b - a)) :=
        mul_le_mul ha_pow1 hexp_bd (sub_nonneg.mpr (Real.one_le_rpow h_ba hp0)) (by norm_num)
    _ = 8 * p * (b - a) := one_mul _

private lemma inv_wFn_le {a x : ℝ} (ha : 0 < a) (hx_lo : a / 4 ≤ x) (hx_hi : x ≤ 3 * a / 4) :
    (a ≤ 1 → 1 / wFn x ≤ 4 / Real.sqrt a) ∧ (1 ≤ a → 1 / wFn x ≤ 4 * Real.sqrt a) := by
  have hx0 : 0 < x := by linarith
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hsq_lo : Real.sqrt a / 2 ≤ Real.sqrt x :=
    Real.le_sqrt_of_sq_le (by rw [div_pow, Real.sq_sqrt ha.le]; linarith)
  have h_inv : 1 / wFn x ≤ 2 / Real.sqrt a + (3 / 2 : ℝ) * Real.sqrt a := by
    rw [wFn_def, one_div_div]
    calc (1 + x) / Real.sqrt x
        ≤ (1 + 3 * a / 4) / (Real.sqrt a / 2) :=
          div_le_div₀ (by linarith) (by linarith) (by positivity) hsq_lo
      _ = 2 / Real.sqrt a + (3 / 2 : ℝ) * (a / Real.sqrt a) := by ring
      _ = 2 / Real.sqrt a + (3 / 2 : ℝ) * Real.sqrt a := by
          congr 2; field_simp [hsa.ne']; exact (Real.sq_sqrt ha.le).symm
  constructor
  · intro ha1
    have hsq_le_inv : Real.sqrt a ≤ 1 / Real.sqrt a := by
      rw [le_div_iff₀ hsa, ← sq, Real.sq_sqrt ha.le]; exact ha1
    calc 1 / wFn x ≤ 2 / Real.sqrt a + (3 / 2 : ℝ) * Real.sqrt a := h_inv
      _ ≤ 2 / Real.sqrt a + (3 / 2 : ℝ) * (1 / Real.sqrt a) := by gcongr
      _ = (7 / 2 : ℝ) * (Real.sqrt a)⁻¹ := by rw [div_eq_mul_inv, one_div]; ring
      _ ≤ 4 * (Real.sqrt a)⁻¹ := by gcongr; norm_num
      _ = 4 / Real.sqrt a := by rw [div_eq_mul_inv]
  · intro ha1
    have hinv_le_sq : 1 / Real.sqrt a ≤ Real.sqrt a := by
      rw [div_le_iff₀ hsa, ← sq, Real.sq_sqrt ha.le]; exact ha1
    calc 1 / wFn x ≤ 2 / Real.sqrt a + (3 / 2 : ℝ) * Real.sqrt a := h_inv
      _ = 2 * (1 / Real.sqrt a) + (3 / 2 : ℝ) * Real.sqrt a := by ring
      _ ≤ 2 * Real.sqrt a + (3 / 2 : ℝ) * Real.sqrt a := by gcongr
      _ ≤ 4 * Real.sqrt a := by linarith

private lemma fPert_zero_eq_fBase (p₁ p₂ x : ℝ) : fPert p₁ p₂ 0 x = fBase p₁ p₂ x := by
  simp [fPert_def]

private lemma scaleOpVal_zero_eq_log_ratio {p₁ p₂ lam : ℝ} (hp1_pos : 0 < p₁)
    (hp2_low : 1 - 10 * p₁ < p₂) (hp2_lt : p₂ < 1) (hp1_le : p₁ ≤ 1 / 5000) (τ : ℝ) :
    scaleOpVal p₁ p₂ lam 0 τ =
      (1 / wFn (Real.exp τ)) *
        Real.log (normMomentC (fBase p₁ p₂) (aPert p₁ p₂ 0 (Real.exp τ)) /
          (2 * lam * normMomentA (fBase p₁ p₂) (aPert p₁ p₂ 0 (Real.exp τ)) *
            rescaledShape (fBase p₁ p₂) (aPert p₁ p₂ 0 (Real.exp τ))
              (theta (fBase p₁ p₂) (aPert p₁ p₂ 0 (Real.exp τ))))) := by
  have hf0 : fPert p₁ p₂ 0 = fBase p₁ p₂ := funext (fPert_zero_eq_fBase p₁ p₂)
  have hb0 : ∀ t : ℝ, |(0 : ℝ → ℝ) t| ≤ (0 : ℝ) := fun _ ↦ by norm_num
  set x := Real.exp τ
  set a := aPert p₁ p₂ 0 x
  have ha : 0 < a := aPert_pos p₁ p₂ 0 x
  have hxb : xBar (fBase p₁ p₂) a = x := by
    rw [← hf0]
    exact xBar_aPert hp1_pos hp2_low hp2_lt (by norm_num : (0 : ℝ) ≤ 0) (by linarith)
      continuous_const hb0 (Real.exp_pos τ)
  have hfa : fBase p₁ p₂ a ≠ 0 := (fBase_pos ha).ne'
  have hth : a * theta (fBase p₁ p₂) a = x := by
    rw [← hxb]; exact mul_theta_eq_xBar ha.ne' hfa
  rw [scaleOpVal_def, hf0]
  change (1 / wFn x) * Real.log (fnG (fBase p₁ p₂) a / (2 * lam * fnF (fBase p₁ p₂) a *
    fBase p₁ p₂ x)) = _
  rw [normMomentC_eq_div ha.ne', normMomentA_eq_div ha.ne', rescaledShape_def, hth]
  congr 1
  have ha_ne : a ≠ 0 := ha.ne'
  field_simp

/-! ### 2. Zero-Input Uniform Bound -/

private lemma rpow_moment_identities {p : ℝ} (hp0 : 0 < p) :
    IntervalIntegrable (fun s : ℝ ↦ s ^ p) volume 0 1 ∧
    (∫ s in (0 : ℝ)..1, s ^ p) = 1 / (p + 1) ∧
    IntervalIntegrable (fun s : ℝ ↦ s * s ^ p) volume 0 1 ∧
    (∫ s in (0 : ℝ)..1, s * s ^ p) = 1 / (p + 2) ∧
    IntervalIntegrable (fun s : ℝ ↦ (s ^ p) ^ 2) volume 0 1 ∧
    (∫ s in (0 : ℝ)..1, (s ^ p) ^ 2) = 1 / (2 * p + 1) ∧
    1 / (2 * p + 1) = 2 * powerLawLambda p * (1 / (p + 1)) * ((p + 1) / (p + 2)) ^ p := by
  have hi1 : IntervalIntegrable (fun s : ℝ ↦ s ^ p) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hi2 : IntervalIntegrable (fun s : ℝ ↦ s * s ^ p) volume 0 1 := by
    have heq : (fun s : ℝ ↦ s * s ^ p) = fun s ↦ s ^ p * s := by ext s; ring
    rw [heq]; exact hi1.mul_continuousOn continuous_id.continuousOn
  have hi3 : IntervalIntegrable (fun s : ℝ ↦ (s ^ p) ^ 2) volume 0 1 := by
    refine (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < 2 * p)).congr_uIoo
      fun s hs ↦ ?_
    rw [uIoo_of_le (by norm_num)] at hs
    dsimp only
    rw [← Real.rpow_natCast (s ^ p) 2, ← Real.rpow_mul hs.1.le, mul_comm, Nat.cast_ofNat]
  have h1 : (∫ s in (0 : ℝ)..1, s ^ p) = 1 / (p + 1) := by
    rw [integral_rpow (Or.inl (by linarith))]
    simp [Real.zero_rpow (by linarith : p + 1 ≠ 0)]
  have h2 : (∫ s in (0 : ℝ)..1, s * s ^ p) = 1 / (p + 2) := by
    have h_eq : EqOn (fun s : ℝ ↦ s * s ^ p) (fun s : ℝ ↦ s ^ (p + 1)) (uIoo 0 1) := by
      intro s hs; rw [uIoo_of_le (by norm_num)] at hs
      dsimp only
      rw [mul_comm, Real.rpow_add_one hs.1.ne']
    rw [intervalIntegral.integral_congr_uIoo h_eq, integral_rpow (Or.inl (by linarith))]
    simp [Real.zero_rpow (by linarith : p + 1 + 1 ≠ 0)]; ring
  have h3 : (∫ s in (0 : ℝ)..1, (s ^ p) ^ 2) = 1 / (2 * p + 1) := by
    have h_eq : EqOn (fun s : ℝ ↦ (s ^ p) ^ 2) (fun s : ℝ ↦ s ^ (2 * p)) (uIoo 0 1) := by
      intro s hs; rw [uIoo_of_le (by norm_num)] at hs
      dsimp only
      rw [← Real.rpow_natCast (s ^ p) 2, ← Real.rpow_mul hs.1.le, mul_comm, Nat.cast_ofNat]
    rw [intervalIntegral.integral_congr_uIoo h_eq, integral_rpow (Or.inl (by linarith))]
    simp [Real.zero_rpow (by linarith : 2 * p + 1 ≠ 0)]
  have hlam : 1 / (2 * p + 1) =
      2 * powerLawLambda p * (1 / (p + 1)) * ((p + 1) / (p + 2)) ^ p := by
    rw [powerLawLambda_def]
    have hp1 : 0 < p + 1 := by linarith
    have hp2 : 0 < p + 2 := by linarith
    have h2p1 : 0 < 2 * p + 1 := by linarith
    have h_cancel : ((p + 2) / (p + 1)) ^ p * ((p + 1) / (p + 2)) ^ p = 1 := by
      rw [← Real.mul_rpow (div_pos hp2 hp1).le (div_pos hp1 hp2).le]
      have : ((p + 2) / (p + 1)) * ((p + 1) / (p + 2)) = 1 := by
        field_simp [hp1.ne', hp2.ne']
      rw [this, Real.one_rpow]
    calc 1 / (2 * p + 1)
        = (2 * ((p + 1) / (2 * (2 * p + 1))) * (1 / (p + 1))) * 1 := by
          field_simp [hp1.ne', h2p1.ne']
      _ = (2 * ((p + 1) / (2 * (2 * p + 1))) * (1 / (p + 1))) *
            (((p + 2) / (p + 1)) ^ p * ((p + 1) / (p + 2)) ^ p) := by rw [h_cancel]
      _ = 2 * (((p + 1) / (2 * (2 * p + 1))) * ((p + 2) / (p + 1)) ^ p) *
            (1 / (p + 1)) * ((p + 1) / (p + 2)) ^ p := by ring
  exact ⟨hi1, h1, hi2, h2, hi3, h3, hlam⟩

private lemma log_ratio_le_of_power_close {p₁ p₂ lam a p δ : ℝ}
    (hp1_pos : 0 < p₁) (hp0 : 0 < p) (hp1 : p < 1) (hδ0 : 0 ≤ δ) (hδ_bd : δ ≤ 1 / 2000)
    (hlam : lam = powerLawLambda p) (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1) (ha : 0 < a)
    (h_pt : ∀ s ∈ Ioo (0 : ℝ) 1, |rescaledShape (fBase p₁ p₂) a s - s ^ p| ≤ δ)
    (h_bds : ∀ s ∈ Ioo (0 : ℝ) 1,
      0 ≤ rescaledShape (fBase p₁ p₂) a s ∧ rescaledShape (fBase p₁ p₂) a s ≤ 1) :
    |Real.log (normMomentC (fBase p₁ p₂) a /
      (2 * lam * normMomentA (fBase p₁ p₂) a *
        rescaledShape (fBase p₁ p₂) a (theta (fBase p₁ p₂) a)))| ≤ 1200 * δ := by
  have hf0 : fPert p₁ p₂ 0 = fBase p₁ p₂ := funext (fPert_zero_eq_fBase p₁ p₂)
  have hc0 : Continuous (0 : ℝ → ℝ) := continuous_const
  have hb0 : ∀ τ : ℝ, |(0 : ℝ → ℝ) τ| ≤ (0 : ℝ) := fun _ ↦ by norm_num
  have hiA : IntervalIntegrable (fun s ↦ rescaledShape (fBase p₁ p₂) a s) volume 0 1 := by
    rw [← hf0]; exact integrable_rescaledShape_fPert p₂ hp1_pos hc0 hb0 ha
  have hiC : IntervalIntegrable (fun s ↦ rescaledShape (fBase p₁ p₂) a s ^ 2) volume 0 1 := by
    rw [← hf0]; exact integrable_rescaledShape_sq_fPert p₂ hp1_pos hc0 hb0 ha
  have hiB : IntervalIntegrable (fun s ↦ s * rescaledShape (fBase p₁ p₂) a s) volume 0 1 := by
    have heq : (fun s : ℝ ↦ s * rescaledShape (fBase p₁ p₂) a s) =
        fun s ↦ rescaledShape (fBase p₁ p₂) a s * s := by ext s; ring
    rw [heq]; exact hiA.mul_continuousOn continuous_id.continuousOn
  obtain ⟨hi1, hI1, hi2, hI2, hi3, hI3, h_id⟩ := rpow_moment_identities hp0
  set A := normMomentA (fBase p₁ p₂) a
  set B := normMomentB (fBase p₁ p₂) a
  set C := normMomentC (fBase p₁ p₂) a
  set th := theta (fBase p₁ p₂) a
  set Ap := 1 / (p + 1); set Bp := 1 / (p + 2); set Cp := 1 / (2 * p + 1)
  set thp := (p + 1) / (p + 2)
  have hA : |A - Ap| ≤ δ := by
    dsimp [A]; rw [normMomentA_def, ← hI1, ← intervalIntegral.integral_sub hiA hi1]
    refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
    refine (intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) (by norm_num)
      (hiA.sub hi1).abs intervalIntegrable_const h_pt).trans ?_
    simp [smul_eq_mul]
  have hB : |B - Bp| ≤ δ := by
    dsimp [B]; rw [normMomentB_def, ← hI2, ← intervalIntegral.integral_sub hiB hi2]
    refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
    refine (intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) (by norm_num)
      (hiB.sub hi2).abs (intervalIntegrable_const (c := δ)) (fun s hs ↦ ?_)).trans
      (by simp [smul_eq_mul])
    have heq : s * rescaledShape (fBase p₁ p₂) a s - s * s ^ p =
        s * (rescaledShape (fBase p₁ p₂) a s - s ^ p) := by ring
    rw [heq, abs_mul, abs_of_pos hs.1]
    calc s * |rescaledShape (fBase p₁ p₂) a s - s ^ p| ≤ 1 * δ :=
          mul_le_mul hs.2.le (h_pt s hs) (abs_nonneg _) (by norm_num)
      _ = δ := one_mul δ
  have hC : |C - Cp| ≤ 2 * δ := by
    dsimp [C]; rw [normMomentC_def, ← hI3, ← intervalIntegral.integral_sub hiC hi3]
    refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
    refine (intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) (by norm_num)
      (hiC.sub hi3).abs (intervalIntegrable_const (c := 2 * δ)) (fun s hs ↦ ?_)).trans
      (by simp [smul_eq_mul])
    have hsp0 : 0 ≤ s ^ p := (Real.rpow_pos_of_pos hs.1 p).le
    have hsp1 : s ^ p ≤ 1 := Real.rpow_le_one hs.1.le hs.2.le hp0.le
    have hsum2 : |rescaledShape (fBase p₁ p₂) a s + s ^ p| ≤ 2 := by
      rw [abs_of_nonneg (add_nonneg (h_bds s hs).1 hsp0)]; linarith [(h_bds s hs).2]
    calc |rescaledShape (fBase p₁ p₂) a s ^ 2 - (s ^ p) ^ 2|
        = |rescaledShape (fBase p₁ p₂) a s + s ^ p| *
            |rescaledShape (fBase p₁ p₂) a s - s ^ p| := by
          rw [← abs_mul]; congr 1; ring
      _ ≤ 2 * δ := mul_le_mul hsum2 (h_pt s hs) (abs_nonneg _) (by norm_num)
  have hAp : 1 / 2 ≤ Ap ∧ Ap ≤ 1 := by
    dsimp [Ap]; constructor <;> [rw [le_div_iff₀ (by linarith)]; rw [div_le_one (by linarith)]] <;>
      linarith
  have hBp : 1 / 3 ≤ Bp ∧ Bp ≤ 1 / 2 := by
    dsimp [Bp]; constructor <;> [rw [le_div_iff₀ (by linarith)]; rw [div_le_iff₀ (by linarith)]] <;>
      linarith
  have hCp : 1 / 3 ≤ Cp := by dsimp [Cp]; rw [le_div_iff₀ (by linarith)]; linarith
  have hthp : 1 / 2 ≤ thp ∧ thp ≤ 2 / 3 := by
    dsimp [thp]
    constructor <;> [rw [le_div_iff₀ (by linarith)]; rw [div_le_iff₀ (by linarith)]] <;> linarith
  have hA_lo : 1 / 3 ≤ A := by rw [abs_le] at hA; linarith [hAp.1]
  have hA_le1 : A ≤ 1 := by
    dsimp [A]; rw [normMomentA_def]
    refine (intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) (by norm_num)
      hiA intervalIntegrable_const (fun s hs ↦ (h_bds s hs).2)).trans (by simp [smul_eq_mul])
  have hA_pos : 0 < A := by linarith
  have hAp_pos : 0 < Ap := by linarith [hAp.1]
  have hth_diff : |th - thp| ≤ 9 * δ := by
    have hthp_eq : thp = Bp / Ap := by
      dsimp [thp, Bp, Ap]; field_simp [show p + 1 ≠ 0 by linarith, show p + 2 ≠ 0 by linarith]
    rw [show th = B / A from theta_def _ _, hthp_eq]
    have heq : B / A - Bp / Ap = ((B - Bp) * Ap + Bp * (Ap - A)) / (A * Ap) := by
      field_simp [hA_pos.ne', hAp_pos.ne']; ring
    rw [heq, abs_div, abs_of_pos (mul_pos hA_pos hAp_pos), div_le_iff₀ (mul_pos hA_pos hAp_pos)]
    have hnum : |(B - Bp) * Ap + Bp * (Ap - A)| ≤ (3 / 2 : ℝ) * δ := by
      calc |(B - Bp) * Ap + Bp * (Ap - A)|
          ≤ |B - Bp| * |Ap| + |Bp| * |Ap - A| := by
            simpa [abs_mul] using abs_add_le ((B - Bp) * Ap) (Bp * (Ap - A))
        _ ≤ δ * 1 + (1 / 2) * δ := by
            gcongr
            · rw [abs_of_pos hAp_pos]; exact hAp.2
            · rw [abs_of_nonneg (by linarith [hBp.1])]; exact hBp.2
            · rw [abs_sub_comm]; exact hA
        _ = (3 / 2 : ℝ) * δ := by ring
    have hden : (1 / 6 : ℝ) ≤ A * Ap := by nlinarith [hAp.1]
    calc |(B - Bp) * Ap + Bp * (Ap - A)| ≤ (3 / 2 : ℝ) * δ := hnum
      _ = 9 * δ * (1 / 6) := by ring
      _ ≤ 9 * δ * (A * Ap) := by gcongr
  have hth_mem : th ∈ Ioo (0 : ℝ) 1 := by
    rw [abs_le] at hth_diff; exact ⟨by linarith [hthp.1], by linarith [hthp.2]⟩
  have hth_bds : 1 / 4 ≤ th ∧ th ≤ 1 := ⟨by linarith [hth_mem.1, (abs_le.mp hth_diff).1, hthp.1],
    hth_mem.2.le⟩
  have h_rpow_diff : |th ^ p - thp ^ p| ≤ 72 * δ := by
    have hsm : 4 * p * |th - thp| ≤ 1 := by nlinarith
    calc |th ^ p - thp ^ p| ≤ 8 * p * |th - thp| :=
          abs_rpow_sub_rpow_le hth_bds.1 (by linarith [hthp.1]) hth_bds.2 (by linarith [hthp.2])
            hp0.le hsm
      _ ≤ 8 * 1 * (9 * δ) := by gcongr
      _ = 72 * δ := by ring
  have hg_diff : |rescaledShape (fBase p₁ p₂) a th - thp ^ p| ≤ 73 * δ := by
    calc |rescaledShape (fBase p₁ p₂) a th - thp ^ p|
        ≤ |rescaledShape (fBase p₁ p₂) a th - th ^ p| + |th ^ p - thp ^ p| := by
          simpa using abs_sub_le (rescaledShape (fBase p₁ p₂) a th) (th ^ p) (thp ^ p)
      _ ≤ δ + 72 * δ := add_le_add (h_pt th hth_mem) h_rpow_diff
      _ = 73 * δ := by ring
  set gth := rescaledShape (fBase p₁ p₂) a th
  have hthp_pow_le1 : thp ^ p ≤ 1 :=
    Real.rpow_le_one (by linarith [hthp.1]) (by linarith [hthp.2]) hp0.le
  set D := 2 * lam * A * gth
  set Dr := 2 * lam * Ap * thp ^ p
  have hD_diff : |D - Dr| ≤ 148 * δ := by
    have heq : D - Dr = 2 * lam * (A * (gth - thp ^ p) + (A - Ap) * thp ^ p) := by
      dsimp [D, Dr]; ring
    rw [heq, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos hlam_pos]
    have hin : |A * (gth - thp ^ p) + (A - Ap) * thp ^ p| ≤ 74 * δ := by
      calc |A * (gth - thp ^ p) + (A - Ap) * thp ^ p|
          ≤ |A| * |gth - thp ^ p| + |A - Ap| * |thp ^ p| := by
            simpa [abs_mul] using abs_add_le (A * (gth - thp ^ p)) ((A - Ap) * thp ^ p)
        _ ≤ 1 * (73 * δ) + δ * 1 := by
            gcongr
            · rw [abs_of_pos hA_pos]; exact hA_le1
            · rw [abs_of_nonneg (Real.rpow_pos_of_pos (by linarith [hthp.1]) p).le]
              exact hthp_pow_le1
        _ = 74 * δ := by ring
    calc 2 * lam * |A * (gth - thp ^ p) + (A - Ap) * thp ^ p|
        ≤ 2 * 1 * (74 * δ) := mul_le_mul (by linarith) hin (abs_nonneg _) (by norm_num)
      _ = 148 * δ := by ring
  have hDr_eq : Cp = Dr := by dsimp [Cp, Dr, Ap, thp]; rw [hlam]; exact h_id
  have hD_lo : 1 / 4 ≤ D := by rw [abs_le] at hD_diff; linarith [hCp]
  have hC_pos : 0 < C := by
    dsimp [C]; rw [← hf0]
    exact normMomentC_pos (continuousOn_fPert hc0) (tendsto_fPert_zero hp1_pos hb0)
      (fun _ hy ↦ fPert_pos hy) ha
  have h_half : 2 * (2 * δ + 148 * δ) ≤ D := by linarith
  have hlog := abs_log_div_le hC_pos (by linarith : 0 < D) hDr_eq hC hD_diff h_half
  have h_fin : 2 * (2 * δ + 148 * δ) / D ≤ 1200 * δ := by
    rw [div_le_iff₀ (by linarith : 0 < D)]
    calc 2 * (2 * δ + 148 * δ) = 1200 * δ * (1 / 4) := by ring
      _ ≤ 1200 * δ * D := by gcongr
  exact hlog.trans h_fin

private lemma inv_wFn_zero_le {p₁ p₂ : ℝ} (hp1_pos : 0 < p₁) (hp1_le : p₁ ≤ 1 / 5000)
    (hp2_low : 1 - 10 * p₁ < p₂) (hp2_lt : p₂ < 1) (τ : ℝ) :
    (aPert p₁ p₂ 0 (Real.exp τ) ≤ 1 →
      1 / wFn (Real.exp τ) ≤ 4 / Real.sqrt (aPert p₁ p₂ 0 (Real.exp τ))) ∧
    (1 ≤ aPert p₁ p₂ 0 (Real.exp τ) →
      1 / wFn (Real.exp τ) ≤ 4 * Real.sqrt (aPert p₁ p₂ 0 (Real.exp τ))) := by
  have hc0 : Continuous (0 : ℝ → ℝ) := continuous_const
  have hb0 : ∀ t : ℝ, |(0 : ℝ → ℝ) t| ≤ (0 : ℝ) := fun _ ↦ by norm_num
  have ha := aPert_pos p₁ p₂ 0 (Real.exp τ)
  have hxb_bds := xBar_fPert_bounds hp1_pos hp2_low hp2_lt (by norm_num : (0 : ℝ) ≤ 0)
    (by linarith) hc0 hb0 ha
  have hx_eq : xBar (fPert p₁ p₂ 0) (aPert p₁ p₂ 0 (Real.exp τ)) = Real.exp τ :=
    xBar_aPert hp1_pos hp2_low hp2_lt (by norm_num : (0 : ℝ) ≤ 0) (by linarith)
      hc0 hb0 (Real.exp_pos τ)
  change aPert p₁ p₂ 0 (Real.exp τ) / 4 ≤
      xBar (fPert p₁ p₂ 0) (aPert p₁ p₂ 0 (Real.exp τ)) ∧
    xBar (fPert p₁ p₂ 0) (aPert p₁ p₂ 0 (Real.exp τ)) ≤
      3 * aPert p₁ p₂ 0 (Real.exp τ) / 4 at hxb_bds
  rw [hx_eq] at hxb_bds
  exact inv_wFn_le ha hxb_bds.1 hxb_bds.2

private lemma scaleOpVal_zero_small_a {p₁ p₂ lam : ℝ} (hp1_pos : 0 < p₁)
    (hp1_le : p₁ ≤ 1 / 5000) (hp2_low : 1 - 10 * p₁ < p₂) (hp2_lt : p₂ < 1)
    (hlam : lam = powerLawLambda p₁) {τ : ℝ} (ha_le : aPert p₁ p₂ 0 (Real.exp τ) ≤ p₁) :
    |scaleOpVal p₁ p₂ lam 0 τ| ≤ 20000 * p₁ ^ (2 / 5 : ℝ) := by
  set x := Real.exp τ
  set a := aPert p₁ p₂ 0 x
  have ha : 0 < a := aPert_pos p₁ p₂ 0 x
  have ha1 : a ≤ 1 := ha_le.trans (by linarith)
  have ha_bd : a ≤ 1 / 2000 := ha_le.trans (by linarith)
  have hf0 : fPert p₁ p₂ 0 = fBase p₁ p₂ := funext (fPert_zero_eq_fBase p₁ p₂)
  have hlam_bd : |lam - 1 / 2| ≤ p₁ := by
    rw [hlam]; exact abs_powerLawLambda_sub_half_le hp1_pos.le (by linarith)
  have hlam_pos : 0 < lam := by rw [abs_le] at hlam_bd; linarith
  have hlam_le : lam ≤ 1 := by rw [abs_le] at hlam_bd; linarith
  have hp21_bds : 0 ≤ p₂ - p₁ ∧ p₂ - p₁ ≤ 1 := ⟨by linarith, by linarith⟩
  have h_pt : ∀ s ∈ Ioo (0 : ℝ) 1, |rescaledShape (fBase p₁ p₂) a s - s ^ p₁| ≤ a := by
    intro s hs
    have hs0 : 0 < s := hs.1; have hs1 : s < 1 := hs.2
    set z := (1 + a * s) / (1 + a)
    have hz0 : 0 < z := by positivity
    have hz1 : z ≤ 1 := by dsimp [z]; rw [div_le_one (by linarith)]; nlinarith
    have h_eq : rescaledShape (fBase p₁ p₂) a s = s ^ p₁ * z ^ (p₂ - p₁) := by
      rw [← hf0, rescaledShape_fPert_eq ha hs0]; simp [z]
    have hz_lo : z ≤ z ^ (p₂ - p₁) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hz0 hz1 hp21_bds.2
    have hz_hi : z ^ (p₂ - p₁) ≤ 1 := Real.rpow_le_one hz0.le hz1 hp21_bds.1
    have h1z : 1 - z ≤ a := by
      dsimp [z]; rw [one_sub_div (by linarith), div_le_iff₀ (by linarith)]
      nlinarith [hs0.le, hs1.le]
    have hsp1 : s ^ p₁ ≤ 1 := Real.rpow_le_one hs0.le hs1.le hp1_pos.le
    rw [h_eq]
    calc |s ^ p₁ * z ^ (p₂ - p₁) - s ^ p₁|
        = s ^ p₁ * (1 - z ^ (p₂ - p₁)) := by
          rw [show s ^ p₁ * z ^ (p₂ - p₁) - s ^ p₁ = -(s ^ p₁ * (1 - z ^ (p₂ - p₁))) by ring,
            abs_neg, abs_of_nonneg (mul_nonneg (Real.rpow_pos_of_pos hs0 _).le (by linarith))]
      _ ≤ 1 * a := mul_le_mul hsp1 (by linarith) (by linarith) (by norm_num)
      _ = a := one_mul a
  have h_bds : ∀ s ∈ Ioo (0 : ℝ) 1,
      0 ≤ rescaledShape (fBase p₁ p₂) a s ∧ rescaledShape (fBase p₁ p₂) a s ≤ 1 := by
    intro s hs
    have hs0 : 0 < s := hs.1; have hs1 : s < 1 := hs.2
    have h_eq : rescaledShape (fBase p₁ p₂) a s =
        s ^ p₁ * ((1 + a * s) / (1 + a)) ^ (p₂ - p₁) := by
      rw [← hf0, rescaledShape_fPert_eq ha hs0]; simp
    rw [h_eq]
    have hz0 : 0 ≤ (1 + a * s) / (1 + a) := by positivity
    have hz1 : (1 + a * s) / (1 + a) ≤ 1 := by rw [div_le_one (by linarith)]; nlinarith [hs1]
    exact ⟨mul_nonneg (Real.rpow_pos_of_pos hs0 _).le (Real.rpow_nonneg hz0 _),
      (mul_le_of_le_one_left (Real.rpow_nonneg hz0 _)
        (Real.rpow_le_one hs0.le hs1.le hp1_pos.le)).trans
        (Real.rpow_le_one hz0 hz1 hp21_bds.1)⟩
  have hlog := log_ratio_le_of_power_close hp1_pos hp1_pos (by linarith) ha.le ha_bd hlam
    hlam_pos hlam_le ha h_pt h_bds
  have hw := (inv_wFn_zero_le hp1_pos hp1_le hp2_low hp2_lt τ).1 ha1
  rw [scaleOpVal_zero_eq_log_ratio hp1_pos hp2_low hp2_lt hp1_le τ, abs_mul,
    abs_of_pos (div_pos one_pos (wFn_pos (Real.exp_pos τ)))]
  have h_mul : (4 / Real.sqrt a) * (1200 * a) = 4800 * Real.sqrt a := by
    field_simp [(Real.sqrt_pos.mpr ha).ne']; rw [Real.sq_sqrt ha.le]; ring
  have h_p1 : Real.sqrt a ≤ p₁ ^ (2 / 5 : ℝ) := by
    calc Real.sqrt a ≤ Real.sqrt p₁ := Real.sqrt_le_sqrt ha_le
      _ = p₁ ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow p₁
      _ ≤ p₁ ^ (2 / 5 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hp1_pos (by linarith) (by norm_num)
  calc (1 / wFn x) * |Real.log _|
      ≤ (4 / Real.sqrt a) * (1200 * a) := mul_le_mul hw hlog (abs_nonneg _) (by positivity)
    _ = 4800 * Real.sqrt a := h_mul
    _ ≤ 4800 * p₁ ^ (2 / 5 : ℝ) := by gcongr
    _ ≤ 20000 * p₁ ^ (2 / 5 : ℝ) := by gcongr; norm_num

private lemma scaleOpVal_zero_large_a {p₁ p₂ lam : ℝ} (hp1_pos : 0 < p₁)
    (hp1_le : p₁ ≤ 1 / 5000) (hp2_low : 1 - 10 * p₁ < p₂) (hp2_lt : p₂ < 1)
    (hlam_eq : powerLawLambda p₂ = powerLawLambda p₁) (hlam : lam = powerLawLambda p₁)
    {τ : ℝ} (ha_ge : p₁⁻¹ ≤ aPert p₁ p₂ 0 (Real.exp τ)) :
    |scaleOpVal p₁ p₂ lam 0 τ| ≤ 20000 * p₁ ^ (2 / 5 : ℝ) := by
  set x := Real.exp τ
  set a := aPert p₁ p₂ 0 x
  have ha : 0 < a := aPert_pos p₁ p₂ 0 x
  have ha_5000 : (5000 : ℝ) ≤ a := by
    calc (5000 : ℝ) = (1 / 5000 : ℝ)⁻¹ := by norm_num
      _ ≤ p₁⁻¹ := (inv_le_inv₀ (by norm_num) hp1_pos).mpr hp1_le
      _ ≤ a := ha_ge
  have ha1 : 1 ≤ a := by linarith
  have hp2_pos : 0 < p₂ := by linarith
  have hp21_lo : (9 / 10 : ℝ) ≤ p₂ - p₁ := by linarith
  have hp21_hi : p₂ - p₁ ≤ 1 := by linarith
  set δ := a ^ (-(9 / 10 : ℝ))
  have hδ0 : 0 ≤ δ := (Real.rpow_pos_of_pos ha _).le
  have hδ_bd : δ ≤ 1 / 2000 := by
    have h1 : a ^ (-(9 / 10 : ℝ)) ≤ (5000 : ℝ) ^ (-(9 / 10 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) ha_5000 (by norm_num)
    have h2 : (2000 : ℝ) ≤ (5000 : ℝ) ^ (9 / 10 : ℝ) := by
      refine le_of_pow_le_pow_left₀ (by norm_num : 10 ≠ 0) (by positivity) ?_
      rw [← Real.rpow_natCast ((5000 : ℝ) ^ (9 / 10 : ℝ)) 10, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h3 : (5000 : ℝ) ^ (-(9 / 10 : ℝ)) ≤ 1 / 2000 := by
      rw [Real.rpow_neg (by norm_num), one_div]
      exact (inv_le_inv₀ (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num)).mpr h2
    exact h1.trans h3
  have hf0 : fPert p₁ p₂ 0 = fBase p₁ p₂ := funext (fPert_zero_eq_fBase p₁ p₂)
  have hb0 : ∀ t : ℝ, |(0 : ℝ → ℝ) t| ≤ (0 : ℝ) := fun _ ↦ by norm_num
  have hlam2 : lam = powerLawLambda p₂ := hlam.trans hlam_eq.symm
  have hlam_bd : |lam - 1 / 2| ≤ p₁ := by
    rw [hlam]; exact abs_powerLawLambda_sub_half_le hp1_pos.le (by linarith)
  have hlam_pos : 0 < lam := by rw [abs_le] at hlam_bd; linarith
  have hlam_le : lam ≤ 1 := by rw [abs_le] at hlam_bd; linarith
  have h_pt : ∀ s ∈ Ioo (0 : ℝ) 1, |rescaledShape (fBase p₁ p₂) a s - s ^ p₂| ≤ δ := by
    intro s hs
    have hs0 : 0 < s := hs.1
    set z := (1 + a * s) / (1 + a)
    have h_eq : rescaledShape (fBase p₁ p₂) a s = s ^ p₁ * z ^ (p₂ - p₁) := by
      rw [← hf0, rescaledShape_fPert_eq ha hs0]; simp [z]
    have h_sp2 : s ^ p₂ = s ^ p₁ * s ^ (p₂ - p₁) := by
      rw [← Real.rpow_add hs0]; congr 1; ring
    have hz_lo : s ≤ z := by dsimp [z]; rw [le_div_iff₀ (by linarith)]; nlinarith [hs.2.le]
    have hz_hi : z ≤ s + 1 / (1 + a) := by
      dsimp [z]
      rw [div_le_iff₀ (by linarith), add_mul, one_div, inv_mul_cancel₀ (by linarith)]
      nlinarith [hs0.le]
    have h_pow_lo : s ^ (p₂ - p₁) ≤ z ^ (p₂ - p₁) :=
      Real.rpow_le_rpow hs0.le hz_lo (by linarith)
    have h_pow_hi : z ^ (p₂ - p₁) ≤ s ^ (p₂ - p₁) + (1 / (1 + a)) ^ (p₂ - p₁) :=
      (Real.rpow_le_rpow (by positivity) hz_hi (by linarith)).trans
        (Real.rpow_add_le_add_rpow hs0.le (by positivity) (by linarith) hp21_hi)
    have h_err : (1 / (1 + a)) ^ (p₂ - p₁) ≤ δ := by
      calc (1 / (1 + a)) ^ (p₂ - p₁) ≤ (1 / a) ^ (p₂ - p₁) :=
            Real.rpow_le_rpow (by positivity)
              (div_le_div_of_nonneg_left (by norm_num) ha (by linarith)) (by linarith)
        _ = a ^ (-(p₂ - p₁)) := by rw [one_div, Real.inv_rpow ha.le, Real.rpow_neg ha.le]
        _ ≤ a ^ (-(9 / 10 : ℝ)) := Real.rpow_le_rpow_of_exponent_le ha1 (by linarith)
    have hsp1 : s ^ p₁ ≤ 1 := Real.rpow_le_one hs0.le hs.2.le hp1_pos.le
    rw [h_eq, h_sp2]
    calc |s ^ p₁ * z ^ (p₂ - p₁) - s ^ p₁ * s ^ (p₂ - p₁)|
        = s ^ p₁ * (z ^ (p₂ - p₁) - s ^ (p₂ - p₁)) := by
          rw [← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs0 _),
            abs_of_nonneg (sub_nonneg.mpr h_pow_lo)]
      _ ≤ 1 * δ := mul_le_mul hsp1 (by linarith) (sub_nonneg.mpr h_pow_lo) (by norm_num)
      _ = δ := one_mul δ
  have h_bds : ∀ s ∈ Ioo (0 : ℝ) 1,
      0 ≤ rescaledShape (fBase p₁ p₂) a s ∧ rescaledShape (fBase p₁ p₂) a s ≤ 1 := by
    intro s hs
    have hs0 : 0 < s := hs.1; have hs1 : s < 1 := hs.2
    have h_eq : rescaledShape (fBase p₁ p₂) a s =
        s ^ p₁ * ((1 + a * s) / (1 + a)) ^ (p₂ - p₁) := by
      rw [← hf0, rescaledShape_fPert_eq ha hs0]; simp
    rw [h_eq]
    have hz0 : 0 ≤ (1 + a * s) / (1 + a) := by positivity
    have hz1 : (1 + a * s) / (1 + a) ≤ 1 := by rw [div_le_one (by linarith)]; nlinarith [hs1]
    exact ⟨mul_nonneg (Real.rpow_pos_of_pos hs0 _).le (Real.rpow_nonneg hz0 _),
      (mul_le_of_le_one_left (Real.rpow_nonneg hz0 _)
        (Real.rpow_le_one hs0.le hs1.le hp1_pos.le)).trans
        (Real.rpow_le_one hz0 hz1 (by linarith))⟩
  have hlog := log_ratio_le_of_power_close hp1_pos hp2_pos hp2_lt hδ0 hδ_bd hlam2
    hlam_pos hlam_le ha h_pt h_bds
  have hw := (inv_wFn_zero_le hp1_pos hp1_le hp2_low hp2_lt τ).2 ha1
  rw [scaleOpVal_zero_eq_log_ratio hp1_pos hp2_low hp2_lt hp1_le τ, abs_mul,
    abs_of_pos (div_pos one_pos (wFn_pos (Real.exp_pos τ)))]
  have h_mul : (4 * Real.sqrt a) * (1200 * δ) = 4800 * a ^ (-(2 / 5 : ℝ)) := by
    rw [Real.sqrt_eq_rpow]
    calc (4 * a ^ (1 / 2 : ℝ)) * (1200 * a ^ (-(9 / 10 : ℝ)))
        = 4800 * (a ^ (1 / 2 : ℝ) * a ^ (-(9 / 10 : ℝ))) := by ring
      _ = 4800 * a ^ ((1 / 2 : ℝ) + -(9 / 10 : ℝ)) := by rw [← Real.rpow_add ha]
      _ = 4800 * a ^ (-(2 / 5 : ℝ)) := by norm_num
  have h_p1 : a ^ (-(2 / 5 : ℝ)) ≤ p₁ ^ (2 / 5 : ℝ) := by
    calc a ^ (-(2 / 5 : ℝ)) ≤ (p₁⁻¹) ^ (-(2 / 5 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (inv_pos.mpr hp1_pos) ha_ge (by norm_num)
      _ = p₁ ^ (2 / 5 : ℝ) := by
          rw [Real.inv_rpow hp1_pos.le, Real.rpow_neg hp1_pos.le, inv_inv]
  calc (1 / wFn x) * |Real.log _|
      ≤ (4 * Real.sqrt a) * (1200 * δ) := mul_le_mul hw hlog (abs_nonneg _) (by positivity)
    _ = 4800 * a ^ (-(2 / 5 : ℝ)) := h_mul
    _ ≤ 4800 * p₁ ^ (2 / 5 : ℝ) := by gcongr
    _ ≤ 20000 * p₁ ^ (2 / 5 : ℝ) := by gcongr; norm_num

private lemma scaleOpVal_zero_mid_a {p₁ p₂ lam : ℝ} (hp1_pos : 0 < p₁)
    (hp1_le : p₁ ≤ 1 / 5000) (hp2_low : 1 - 10 * p₁ < p₂) (hp2_lt : p₂ < 1)
    (hlam : lam = powerLawLambda p₁) {τ : ℝ}
    (ha_lo : p₁ ≤ aPert p₁ p₂ 0 (Real.exp τ)) (ha_hi : aPert p₁ p₂ 0 (Real.exp τ) ≤ p₁⁻¹) :
    |scaleOpVal p₁ p₂ lam 0 τ| ≤ 20000 * p₁ ^ (2 / 5 : ℝ) := by
  set x := Real.exp τ
  set a := aPert p₁ p₂ 0 x
  have ha : 0 < a := aPert_pos p₁ p₂ 0 x
  have hf0 : fPert p₁ p₂ 0 = fBase p₁ p₂ := funext (fPert_zero_eq_fBase p₁ p₂)
  have hc0 : Continuous (0 : ℝ → ℝ) := continuous_const
  have hb0 : ∀ τ : ℝ, |(0 : ℝ → ℝ) τ| ≤ (0 : ℝ) := fun _ ↦ by norm_num
  have hA := normMomentA_fPert_sub_fRef_le hp1_pos (by linarith) hp2_low hp2_lt
    (by norm_num) hc0 hb0 ha
  have hC := normMomentC_fPert_sub_fRef_le hp1_pos (by linarith) hp2_low hp2_lt
    (by norm_num) hc0 hb0 ha
  have hth := theta_fPert_sub_fRef_le hp1_pos hp2_low hp2_lt
    (by norm_num : (0 : ℝ) ≤ 0) (by linarith) hc0 hb0 ha
  have hth_b := theta_fPert_bounds hp1_pos hp2_low hp2_lt
    (by norm_num : (0 : ℝ) ≤ 0) (by linarith) hc0 hb0 ha
  have href := fRef_moment_bounds ha
  have hlam_bd : |lam - 1 / 2| ≤ p₁ := by
    rw [hlam]; exact abs_powerLawLambda_sub_half_le hp1_pos.le (by linarith)
  have hlam_pos : 0 < lam := by rw [abs_le] at hlam_bd; linarith
  have hlam_le : lam ≤ 1 := by rw [abs_le] at hlam_bd; linarith
  rw [hf0] at hA hC hth hth_b
  set A := normMomentA (fBase p₁ p₂) a; set Ar := normMomentA fRef a
  set C := normMomentC (fBase p₁ p₂) a; set Cr := normMomentC fRef a
  set th := theta (fBase p₁ p₂) a; set thr := theta fRef a
  set g := rescaledShape (fBase p₁ p₂) a th; set gr := rescaledShape fRef a thr
  have hA_bd : |A - Ar| ≤ 25 * p₁ := by simpa using hA
  have hC_bd : |C - Cr| ≤ 50 * p₁ := by simpa using hC
  have hth_bd : |th - thr| ≤ 250 * p₁ := by simpa using hth
  have hA_le2 : A ≤ 101 / 100 := by rw [abs_le] at hA_bd; linarith only [hA_bd.2, href.1.2, hp1_le]
  have h_gr_diff : |rescaledShape fRef a th - gr| ≤ 250 * p₁ := by
    have heq : rescaledShape fRef a th - gr = (a / (1 + a)) * (th - thr) := by
      dsimp [gr]; rw [rescaledShape_def, rescaledShape_def, fRef_def, fRef_def, fRef_def]
      field_simp [show 1 + a ≠ 0 by linarith only [ha]]; ring
    rw [heq, abs_mul, abs_of_nonneg (by positivity)]
    have ha1a : a / (1 + a) ≤ 1 := (div_le_one (by linarith only [ha])).mpr (by linarith only [ha])
    calc (a / (1 + a)) * |th - thr|
        ≤ 1 * (250 * p₁) := mul_le_mul ha1a hth_bd (abs_nonneg _) (by norm_num)
      _ = 250 * p₁ := one_mul _
  have h_g_r_diff : |g - rescaledShape fRef a th| ≤ 24 * p₁ := by
    set ε := 1 - (p₂ - p₁)
    have hε0 : 0 ≤ ε := by dsimp [ε]; linarith only [hp2_lt, hp1_pos]
    have hε1 : ε ≤ 1 / 2 := by dsimp [ε]; linarith only [hp2_low, hp1_le]
    have hε_ub : ε ≤ 11 * p₁ := by dsimp [ε]; linarith only [hp2_low]
    set z := (1 + a * th) / (1 + a)
    have hz_lo : 1 / 4 ≤ z := by
      dsimp [z]; rw [le_div_iff₀ (by linarith only [ha])]; nlinarith only [ha, hth_b.1]
    have hz_hi : z ≤ 1 := by
      dsimp [z]; rw [div_le_one (by linarith only [ha])]; nlinarith only [ha, hth_b.2]
    have hzr := rpow_sub_self_le (by linarith only [hz_lo] : 0 < z) hz_hi hε0 hε1
    have hth_pow : 0 ≤ 1 - th ^ p₁ ∧ 1 - th ^ p₁ ≤ 2 * p₁ := by
      have h1 : th ^ p₁ ≤ 1 := Real.rpow_le_one (by linarith only [hth_b.1])
        (by linarith only [hth_b.2]) hp1_pos.le
      have h4_le : (1 / 4 : ℝ) ^ p₁ ≤ th ^ p₁ :=
        Real.rpow_le_rpow (by norm_num) hth_b.1 hp1_pos.le
      have hexp4 : 1 - 2 * p₁ ≤ (1 / 4 : ℝ) ^ p₁ := by
        have h4 : (1 / 4 : ℝ) ^ p₁ = Real.exp (-p₁ * (2 * Real.log 2)) := by
          rw [Real.rpow_def_of_pos (by norm_num)]
          have hl : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
            rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
          rw [hl]; ring_nf
        have hlog2 : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
        have h_add := Real.add_one_le_exp (-p₁ * (2 * Real.log 2))
        nlinarith only [h4, hlog2, h_add, hp1_pos]
      exact ⟨by linarith only [h1], by linarith only [h4_le, hexp4]⟩
    have hz_eq : rescaledShape fRef a th = z := by rw [rescaledShape_def, fRef_def, fRef_def]
    have hg_eq : g = th ^ p₁ * z ^ (1 - ε) := by
      dsimp [g]; rw [← hf0, rescaledShape_fPert_eq ha (by linarith only [hth_b.1])]
      simp [z, show p₂ - p₁ = 1 - ε by dsimp [ε]; ring]
    have hz_pow1 : z ^ (1 - ε) ≤ 1 := Real.rpow_le_one (by linarith only [hz_lo]) hz_hi
      (by linarith only [hε1])
    rw [hg_eq, hz_eq]
    calc |th ^ p₁ * z ^ (1 - ε) - z|
        = |(th ^ p₁ - 1) * z ^ (1 - ε) + (z ^ (1 - ε) - z)| := by congr 1; ring
      _ ≤ |th ^ p₁ - 1| * |z ^ (1 - ε)| + |z ^ (1 - ε) - z| := by
          simpa [abs_mul] using abs_add_le ((th ^ p₁ - 1) * z ^ (1 - ε)) (z ^ (1 - ε) - z)
      _ ≤ (2 * p₁) * 1 + 2 * ε := by
          gcongr
          · rw [abs_sub_comm, abs_of_nonneg hth_pow.1]; exact hth_pow.2
          · rw [abs_of_nonneg (Real.rpow_pos_of_pos (by linarith only [hz_lo] : 0 < z) _).le]
            exact hz_pow1
          · rw [abs_of_nonneg hzr.1]; exact hzr.2
      _ ≤ 24 * p₁ := by linarith only [hε_ub]
  have hg_bd : |g - gr| ≤ 274 * p₁ := by
    calc |g - gr| ≤ |g - rescaledShape fRef a th| + |rescaledShape fRef a th - gr| := by
          simpa using abs_sub_le g (rescaledShape fRef a th) gr
      _ ≤ 24 * p₁ + 250 * p₁ := add_le_add h_g_r_diff h_gr_diff
      _ = 274 * p₁ := by ring
  have hgr_bd : 0 ≤ gr ∧ gr ≤ 1 := by
    have hthr0 : 0 ≤ thr := by linarith only [href.2.2.2.1]
    have hthr1 : thr ≤ 1 := by linarith only [href.2.2.2.2]
    dsimp [gr]; rw [rescaledShape_def, fRef_def, fRef_def]
    exact ⟨div_nonneg (by nlinarith only [ha, hthr0]) (by linarith only [ha]),
      by rw [div_le_one (by linarith only [ha])]; nlinarith only [ha, hthr1]⟩
  set D := 2 * lam * A * g
  set Dr := 2 * (1 / 2) * Ar * gr
  have hD_diff : |D - Dr| ≤ 310 * p₁ := by
    have heq : D - Dr =
        2 * (lam - 1 / 2) * A * g + (A * (g - gr) + (A - Ar) * gr) := by
      dsimp [D, Dr]; ring
    have hg_le1 : |g| ≤ 1 := by
      have hth0 : 0 ≤ th := by linarith only [hth_b.1]
      have hth1 : th ≤ 1 := by linarith only [hth_b.2]
      dsimp [g]; rw [← hf0, rescaledShape_fPert_eq ha (by linarith only [hth_b.1])]
      have h_exp0 : Real.exp (wFn (a * th) * (0 : ℝ → ℝ) (Real.log (a * th)) -
          wFn a * (0 : ℝ → ℝ) (Real.log a)) = 1 := by simp
      rw [h_exp0, mul_one]
      have hz0 : 0 ≤ (1 + a * th) / (1 + a) :=
        div_nonneg (by nlinarith only [ha, hth0]) (by linarith only [ha])
      have hz1 : (1 + a * th) / (1 + a) ≤ 1 := by
        rw [div_le_one (by linarith only [ha])]; nlinarith only [ha, hth1]
      have hle : th ^ p₁ * ((1 + a * th) / (1 + a)) ^ (p₂ - p₁) ≤ 1 :=
        (mul_le_of_le_one_left (Real.rpow_nonneg hz0 _)
          (Real.rpow_le_one hth0 hth1 hp1_pos.le)).trans
          (Real.rpow_le_one hz0 hz1 (by linarith only [hp2_low, hp1_le]))
      rw [abs_of_nonneg (mul_nonneg (Real.rpow_pos_of_pos (by linarith only [hth_b.1]) _).le
        (Real.rpow_nonneg hz0 _))]
      exact hle
    have hA0 : 0 ≤ A := by rw [abs_le] at hA_bd; linarith only [hA_bd.1, href.1.1, hp1_le]
    calc |D - Dr|
        ≤ |2 * (lam - 1 / 2) * A * g| + (|A| * |g - gr| + |A - Ar| * |gr|) := by
          rw [heq]
          refine (abs_add_le _ _).trans ?_
          gcongr; simpa [abs_mul] using abs_add_le (A * (g - gr)) ((A - Ar) * gr)
      _ ≤ (2 * p₁ * (101 / 100) * 1) + ((101 / 100) * (274 * p₁) + (25 * p₁) * 1) := by
          have h1 : |2 * (lam - 1 / 2) * A * g| ≤ 2 * p₁ * (101 / 100) * 1 := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
              abs_of_nonneg hA0]
            exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hlam_bd (by norm_num))
              hA_le2 hA0 (by positivity)) hg_le1 (abs_nonneg g) (by positivity)
          have h2 : |A| * |g - gr| + |A - Ar| * |gr| ≤
              (101 / 100) * (274 * p₁) + (25 * p₁) * 1 := by
            rw [abs_of_nonneg hA0, abs_of_nonneg hgr_bd.1]
            exact add_le_add (mul_le_mul hA_le2 hg_bd (abs_nonneg _) (by positivity))
              (mul_le_mul hA_bd hgr_bd.2 hgr_bd.1 (by positivity))
          linarith only [h1, h2]
      _ ≤ 310 * p₁ := by linarith only [hp1_pos]
  have hDr_eq : Cr = Dr := by
    dsimp [Cr, Dr, Ar, gr, thr]
    rw [normMomentC_fRef ha, normMomentA_fRef ha, rescaledShape_def, theta_fRef ha, fRef_def,
      fRef_def]
    field_simp [show a + 1 ≠ 0 by linarith only [ha], show a + 2 ≠ 0 by linarith only [ha]]; ring
  have hD_lo : 1 / 4 ≤ D := by
    rw [abs_le] at hD_diff; linarith only [hD_diff.1, href.2.2.1.1, hp1_le, hDr_eq]
  have hC_pos : 0 < C := by
    dsimp [C]; rw [← hf0]
    exact normMomentC_pos (continuousOn_fPert hc0) (tendsto_fPert_zero hp1_pos hb0)
      (fun _ hy ↦ fPert_pos hy) ha
  have h_half : 2 * (50 * p₁ + 310 * p₁) ≤ D := by linarith only [hD_lo, hp1_le]
  have hlog := abs_log_div_le hC_pos (by linarith only [hD_lo]) hDr_eq hC_bd hD_diff h_half
  have hlog_bd : |Real.log (C / D)| ≤ 2880 * p₁ := by
    refine hlog.trans ?_
    rw [div_le_iff₀ (by linarith only [hD_lo])]
    calc 2 * (50 * p₁ + 310 * p₁) = 2880 * p₁ * (1 / 4) := by ring
      _ ≤ 2880 * p₁ * D := by gcongr
  have h_invw : 1 / wFn x ≤ 4 / Real.sqrt p₁ := by
    rcases le_total a 1 with ha1 | ha1
    · exact ((inv_wFn_zero_le hp1_pos hp1_le hp2_low hp2_lt τ).1 ha1).trans
        (div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hp1_pos)
          (Real.sqrt_le_sqrt ha_lo))
    · refine ((inv_wFn_zero_le hp1_pos hp1_le hp2_low hp2_lt τ).2 ha1).trans ?_
      have hsq_hi : Real.sqrt a ≤ 1 / Real.sqrt p₁ := by
        calc Real.sqrt a ≤ Real.sqrt (p₁⁻¹) := Real.sqrt_le_sqrt ha_hi
          _ = 1 / Real.sqrt p₁ := by rw [Real.sqrt_inv, one_div]
      calc 4 * Real.sqrt (aPert p₁ p₂ 0 (Real.exp τ))
          ≤ 4 * (1 / Real.sqrt p₁) := by gcongr
        _ = 4 / Real.sqrt p₁ := by ring
  rw [scaleOpVal_zero_eq_log_ratio hp1_pos hp2_low hp2_lt hp1_le τ, abs_mul,
    abs_of_pos (div_pos one_pos (wFn_pos (Real.exp_pos τ)))]
  have h_mul : (4 / Real.sqrt p₁) * (2880 * p₁) = 11520 * Real.sqrt p₁ := by
    field_simp [(Real.sqrt_pos.mpr hp1_pos).ne']; rw [Real.sq_sqrt hp1_pos.le]; ring
  have h_p1 : Real.sqrt p₁ ≤ p₁ ^ (2 / 5 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hp1_pos (by linarith) (by norm_num)
  calc (1 / wFn x) * |Real.log _|
      ≤ (4 / Real.sqrt p₁) * (2880 * p₁) := mul_le_mul h_invw hlog_bd (abs_nonneg _) (by positivity)
    _ = 11520 * Real.sqrt p₁ := h_mul
    _ ≤ 11520 * p₁ ^ (2 / 5 : ℝ) := by gcongr
    _ ≤ 20000 * p₁ ^ (2 / 5 : ℝ) := by gcongr; norm_num

/-- Uniform $O(p_1^{2/5})$ residual bound on the zero input $u = 0$ across all
$\tau \in \mathbb{R}$. -/
theorem scaleOpVal_zero_bound {p₁ p₂ lam : ℝ} (hp1_pos : 0 < p₁) (hp1_le : p₁ ≤ 1 / 5000)
    (hp2_low : 1 - 10 * p₁ < p₂) (hp2_lt : p₂ < 1)
    (hlam_eq : powerLawLambda p₂ = powerLawLambda p₁) (hlam : lam = powerLawLambda p₁) :
    ∀ τ : ℝ, |scaleOpVal p₁ p₂ lam 0 τ| ≤ 20000 * p₁ ^ (2 / 5 : ℝ) := by
  intro τ
  set a := aPert p₁ p₂ 0 (Real.exp τ)
  rcases le_or_gt a p₁ with ha_small | ha_gt
  · exact scaleOpVal_zero_small_a hp1_pos hp1_le hp2_low hp2_lt hlam ha_small
  · rcases le_or_gt p₁⁻¹ a with ha_large | ha_lt
    · exact scaleOpVal_zero_large_a hp1_pos hp1_le hp2_low hp2_lt hlam_eq hlam ha_large
    · exact scaleOpVal_zero_mid_a hp1_pos hp1_le hp2_low hp2_lt hlam ha_gt.le ha_lt.le

end Papers.arxiv_2510_22428

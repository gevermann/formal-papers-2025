module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. D. George, C. Vignat, "Exploring
   Integration by Differentiation", arXiv:2505.22896, https://arxiv.org/abs/2505.22896. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2505_22896.Basic
public import Papers.arxiv_2505_22896.Multivariate

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Multivariate Applications of Integration by Differentiation

Formalizes Section 5 (`paper2.tex:477-560`):
1. **Prudnikov (3.1.3.8) & shift-sign repair (`L479-503`)**: `pseudoDiffOp₂` shifts, repaired
   `∫_0^∞ ((u + w)(v + w))⁻¹ dw`, `∫_0^∞ ∫_0^∞ (x + y)⁻¹ exp(-(u x + v y)) dy dx`, and
   `not_integrableOn_sub_shift_poles` (`L491-497` omits `-` in `1/(∂_u + ∂_v)` giving
   non-integrable poles `((u - w)(v - w))⁻¹`, then drops `-` at `L502`).
2. **Prudnikov (3.1.3.7) (`L504-510`)**: real (`0 < ν`) and complex (`0 < ν.re`) formulas.
3. **Prudnikov (3.3.5.4) (`L511-559`)**: multivariate Euler-like integral on `(0, ∞)^n`.
-/

public section

namespace Papers.arxiv_2505_22896

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal Nat

/-! ### Section 5.1a: Prudnikov (3.1.3.8), Shift Operator, and Shift-Sign Repair -/

section Prudnikov3138

private lemma ae_mem_Ioi_prod : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioi (0 : ℝ))).prod
    (volume.restrict (Ioi (0 : ℝ)))), p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
  rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)

private lemma lintegral_exp_neg_mul_Ioi_eq_inv {r : ℝ} (hr : 0 < r) :
    ∫⁻ w : ℝ, ENNReal.ofReal (Real.exp (-(r * w))) ∂(volume.restrict (Ioi (0 : ℝ))) =
      ENNReal.ofReal r⁻¹ := by
  have hint := TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 hr
  have hev := TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 hr
  simp only [pow_zero, one_mul, zero_add, pow_one, Nat.factorial_zero, Nat.cast_one,
    one_div] at hint hev
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ (Real.exp_pos _).le), hev]

private lemma inv_add_mul_exp_neg_nonneg_ae {u v : ℝ} :
    0 ≤ᵐ[(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))]
      fun p : ℝ × ℝ ↦ (p.1 + p.2)⁻¹ * Real.exp (-(u * p.1 + v * p.2)) :=
  ae_mem_Ioi_prod.mono fun _ hp ↦ by
    have := mem_Ioi.mp hp.1; have := mem_Ioi.mp hp.2; positivity

private lemma iteratedDeriv_inv_eq (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    iteratedDeriv n (fun u : ℝ ↦ u⁻¹) x = (-1 : ℝ) ^ n * (n ! : ℝ) / x ^ (n + 1) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hcongr : iteratedDeriv n (fun u : ℝ ↦ u⁻¹) =ᶠ[𝓝 x]
        fun u ↦ (-1 : ℝ) ^ n * (n ! : ℝ) / u ^ (n + 1) :=
      (eventually_ne_nhds hx).mono fun _ hu ↦ ih hu
    rw [hcongr.deriv_eq]
    have hd_pow : HasDerivAt (fun u : ℝ ↦ u ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * x ^ n) x := by
      simpa using hasDerivAt_pow (n + 1) x
    have hd := (hd_pow.fun_inv (pow_ne_zero (n + 1) hx)).const_mul ((-1 : ℝ) ^ n * (n ! : ℝ))
    rw [show (fun u : ℝ ↦ (-1 : ℝ) ^ n * (n ! : ℝ) / u ^ (n + 1)) =
        fun u ↦ (-1 : ℝ) ^ n * (n ! : ℝ) * (u ^ (n + 1))⁻¹ by ext u; rw [div_eq_mul_inv],
      hd.deriv, Nat.factorial_succ, Nat.cast_mul, pow_succ' (-1 : ℝ) n]
    field_simp [hx]; ring

private lemma geom_inv_summable {r a : ℝ} (hr : 0 < r) (ha : |a| < r) :
    Summable (fun p : ℕ ↦ ‖r⁻¹ * (a / r) ^ p‖) ∧ (∑' p : ℕ, r⁻¹ * (a / r) ^ p) = (r - a)⁻¹ := by
  have har : |a / r| < 1 := by rwa [abs_div, abs_of_pos hr, div_lt_one hr]
  refine ⟨((summable_geometric_of_lt_one (norm_nonneg (a / r))
    (by rwa [Real.norm_eq_abs])).mul_left r⁻¹).congr fun p ↦ ?_, ?_⟩
  · rw [Real.norm_eq_abs (a / r), Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hr), abs_pow]
  · rw [tsum_mul_left, tsum_geometric_of_abs_lt_one har,
      show r⁻¹ * (1 - a / r)⁻¹ = (r * (1 - a / r))⁻¹ from (mul_inv r (1 - a / r)).symm,
      mul_sub, mul_one, mul_div_cancel₀ _ hr.ne']

private lemma pseudoDiffOp₂_shift_inv_general {u v a : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ha : |a| < min u v) :
    pseudoDiffOp₂ (fun p q ↦ (a ^ p / (p ! : ℝ)) * (a ^ q / (q ! : ℝ)))
      (fun s t ↦ (s * t)⁻¹) u v = ((u - a) * (v - a))⁻¹ := by
  obtain ⟨hsu, htu⟩ := geom_inv_summable hu (lt_of_lt_of_le ha (min_le_left u v))
  obtain ⟨hsv, htv⟩ := geom_inv_summable hv (lt_of_lt_of_le ha (min_le_right u v))
  rw [pseudoDiffOp₂_apply]
  have hterm : ∀ p : ℕ × ℕ,
      (a ^ p.1 / (p.1 ! : ℝ)) * (a ^ p.2 / (p.2 ! : ℝ)) * ((-1 : ℝ) ^ (p.1 + p.2) *
        iteratedDeriv p.1 (fun s ↦ iteratedDeriv p.2 (fun t ↦ (s * t)⁻¹) v) u) =
        (u⁻¹ * (a / u) ^ p.1) * (v⁻¹ * (a / v) ^ p.2) := fun p ↦ by
    have hinner : (fun s : ℝ ↦ iteratedDeriv p.2 (fun t : ℝ ↦ (s * t)⁻¹) v) =
        fun s : ℝ ↦ ((-1 : ℝ) ^ p.2 * (p.2 ! : ℝ) / v ^ (p.2 + 1)) * s⁻¹ := funext fun s ↦ by
      rw [show (fun t : ℝ ↦ (s * t)⁻¹) = fun t ↦ s⁻¹ * t⁻¹ from funext fun t ↦ mul_inv s t,
        iteratedDeriv_const_mul_field, iteratedDeriv_inv_eq p.2 hv.ne']; ring
    rw [hinner, iteratedDeriv_const_mul_field, iteratedDeriv_inv_eq p.1 hu.ne']
    have h1 : (-1 : ℝ) ^ (p.1 + p.2) * (-1 : ℝ) ^ p.2 * (-1 : ℝ) ^ p.1 = 1 := by
      rw [mul_assoc, ← pow_add, add_comm p.2 p.1, ← pow_add, ← two_mul, pow_mul]; norm_num
    rw [div_pow, div_pow, pow_succ u p.1, pow_succ v p.2]
    field_simp [(by positivity : (p.1 ! : ℝ) ≠ 0), (by positivity : (p.2 ! : ℝ) ≠ 0),
      hu.ne', hv.ne']
    calc a ^ p.1 * a ^ p.2 * (-1) ^ (p.1 + p.2) * (-1) ^ p.2 * (-1) ^ p.1
        = a ^ p.1 * a ^ p.2 * ((-1) ^ (p.1 + p.2) * (-1) ^ p.2 * (-1) ^ p.1) := by ring
      _ = a ^ p.1 * a ^ p.2 := by rw [h1, mul_one]
  simp_rw [hterm]; rw [← tsum_mul_tsum_of_summable_norm hsu hsv, htu, htv, mul_inv]

/-- Bivariate upward exponential shift `e^{+w(∂_u + ∂_v)} (u v)⁻¹ = ((u + w)(v + w))⁻¹` for
`|w| < min u v` (`paper2.tex:487-497`, repaired shift). -/
theorem pseudoDiffOp₂_shift_inv_add {u v w : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hw : |w| < min u v) :
    pseudoDiffOp₂ (fun p q ↦ ((-w) ^ p / (p ! : ℝ)) * ((-w) ^ q / (q ! : ℝ)))
      (fun s t ↦ (s * t)⁻¹) u v = ((u + w) * (v + w))⁻¹ := by
  simpa [sub_neg_eq_add] using
    pseudoDiffOp₂_shift_inv_general (a := -w) hu hv (by simpa [abs_neg] using hw)

/-- Bivariate downward exponential shift `e^{-w(∂_u + ∂_v)} (u v)⁻¹ = ((u - w)(v - w))⁻¹` for
`|w| < min u v` (`paper2.tex:496-497`). -/
theorem pseudoDiffOp₂_shift_inv_sub {u v w : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hw : |w| < min u v) :
    pseudoDiffOp₂ (fun p q ↦ (w ^ p / (p ! : ℝ)) * (w ^ q / (q ! : ℝ)))
      (fun s t ↦ (s * t)⁻¹) u v = ((u - w) * (v - w))⁻¹ :=
  pseudoDiffOp₂_shift_inv_general hu hv hw

/-- Integrability of the repaired Euler-shift integrand `((u + w)(v + w))⁻¹` on `(0, ∞)`. -/
theorem integrableOn_inv_add_mul_add {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IntegrableOn (fun w : ℝ ↦ ((u + w) * (v + w))⁻¹) (Ioi (0 : ℝ)) := by
  refine (integrableOn_add_rpow_Ioi_of_lt (a := (-2 : ℝ)) (c := 0) (m := min u v)
    (by norm_num) (by linarith [lt_min hu hv])).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
  have hwm : 0 < w + min u v := lt_trans (mem_Ioi.mp hw) (lt_add_of_pos_right w (lt_min hu hv))
  have hsq : (w + min u v) ^ 2 ≤ (u + w) * (v + w) := by
    rw [sq]; exact mul_le_mul (by linarith [min_le_left u v])
      (by linarith [min_le_right u v]) hwm.le (by linarith [mem_Ioi.mp hw])
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (mul_pos (by linarith [mem_Ioi.mp hw])
      (by linarith [mem_Ioi.mp hw]))), show (w + min u v) ^ (-2 : ℝ) = ((w + min u v) ^ 2)⁻¹ by
    rw [Real.rpow_neg hwm.le, ← Real.rpow_natCast]; norm_num]
  exact inv_anti₀ (pow_pos hwm 2) hsq

/-- Repaired Euler-shift integral (`paper2.tex:497-502`, distinct parameters `u ≠ v`):
`∫_0^∞ ((u + w)(v + w))⁻¹ dw = (log u - log v) / (u - v)`. -/
theorem integral_Ioi_inv_add_mul_add {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : u ≠ v) :
    ∫ w in Ioi (0 : ℝ), ((u + w) * (v + w))⁻¹ = (Real.log u - Real.log v) / (u - v) := by
  let g : ℝ → ℝ := fun w ↦ Real.log ((v + w) / (u + w)) / (u - v)
  have hderiv : ∀ w ∈ Ici (0 : ℝ), HasDerivAt g (((u + w) * (v + w))⁻¹) w := fun w hw ↦ by
    have huw : 0 < u + w := by linarith [mem_Ici.mp hw]
    have hvw : 0 < v + w := by linarith [mem_Ici.mp hw]
    have hev : (fun t ↦ (Real.log (v + t) - Real.log (u + t)) / (u - v)) =ᶠ[𝓝 w] g := by
      filter_upwards [isOpen_Ioi.mem_nhds (show w ∈ Ioi (-min u v) by
        simp only [mem_Ioi]; linarith [mem_Ici.mp hw, lt_min hu hv])] with t ht
      dsimp only [g]
      rw [Real.log_div (by linarith [mem_Ioi.mp ht, min_le_right u v])
        (by linarith [mem_Ioi.mp ht, min_le_left u v])]
    refine (((((hasDerivAt_id w).const_add v).log hvw.ne').sub
      (((hasDerivAt_id w).const_add u).log huw.ne')).div_const
      (u - v)).congr_of_eventuallyEq hev.symm |>.congr_deriv ?_
    simp only [id]; field_simp [huw.ne', hvw.ne', sub_ne_zero.mpr huv]; ring
  have hrat : Tendsto (fun w : ℝ ↦ (v + w) / (u + w)) atTop (𝓝 (1 : ℝ)) := by
    have hq := ((tendsto_const_nhds (x := v)).div_atTop tendsto_id |>.add
        (tendsto_const_nhds (x := (1 : ℝ)))).div
      ((tendsto_const_nhds (x := u)).div_atTop tendsto_id |>.add
        (tendsto_const_nhds (x := (1 : ℝ)))) (by norm_num : (0 : ℝ) + 1 ≠ 0)
    rw [zero_add, div_one] at hq
    refine hq.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun w hw ↦ ?_)
    have h1 : (v / w + 1) * w = v + w := by rw [add_mul, div_mul_cancel₀ _ hw.ne', one_mul]
    have h2 : (u / w + 1) * w = u + w := by rw [add_mul, div_mul_cancel₀ _ hw.ne', one_mul]
    dsimp only [Pi.div_apply, id]; rw [← h1, ← h2, mul_div_mul_right _ _ hw.ne']
  have htend : Tendsto g atTop (𝓝 (0 : ℝ)) := by
    simpa [g, Real.log_one] using
      ((Real.continuousAt_log one_ne_zero).tendsto.comp hrat).div_const (u - v)
  rw [integral_Ioi_of_hasDerivAt_of_nonneg
    (hderiv 0 (mem_Ici.mpr le_rfl)).continuousAt.continuousWithinAt
    (fun w hw ↦ hderiv w (Ioi_subset_Ici_self hw))
    (fun w hw ↦ by have := mem_Ioi.mp hw; positivity) htend]
  dsimp only [g]; rw [add_zero, add_zero, Real.log_div hv.ne' hu.ne']; ring

/-- Repaired Euler-shift integral at `u = v`: `∫_0^∞ ((u + w)(u + w))⁻¹ dw = u⁻¹`. -/
theorem integral_Ioi_inv_add_mul_add_eq {u : ℝ} (hu : 0 < u) :
    ∫ w in Ioi (0 : ℝ), ((u + w) * (u + w))⁻¹ = u⁻¹ := by
  have hderiv : ∀ w ∈ Ici (0 : ℝ), HasDerivAt (fun t ↦ -(u + t)⁻¹) (((u + w) * (u + w))⁻¹) w :=
    fun w hw ↦ (((hasDerivAt_id w).const_add u).inv
      (by dsimp only [id]; linarith [mem_Ici.mp hw])).neg.congr_deriv
      (by dsimp only [id]; rw [neg_div, neg_neg, one_div, sq])
  rw [integral_Ioi_of_hasDerivAt_of_nonneg
    (hderiv 0 (mem_Ici.mpr le_rfl)).continuousAt.continuousWithinAt
    (fun w hw ↦ hderiv w (Ioi_subset_Ici_self hw))
    (fun w hw ↦ by have := mem_Ioi.mp hw; positivity)
    (by simpa using (tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop tendsto_id)).neg)]
  simp

private lemma lintegral_add_inv_mul_exp_neg_eq {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((p.1 + p.2)⁻¹ * Real.exp (-(u * p.1 + v * p.2)))
        ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) =
      ENNReal.ofReal (∫ w in Ioi (0 : ℝ), ((u + w) * (v + w))⁻¹) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let Φ : (ℝ × ℝ) × ℝ → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal (Real.exp (-((z.1.1 + z.1.2) * z.2)) * Real.exp (-(u * z.1.1 + v * z.1.2)))
  have hΦ_meas : Measurable Φ := (Continuous.measurable (by fun_prop)).ennreal_ofReal
  have hm (r : ℝ) : AEMeasurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-(r * x)))) μ :=
    (Continuous.aemeasurable (by fun_prop)).ennreal_ofReal
  have h_lhs : ∫⁻ z, Φ z ∂((μ.prod μ).prod μ) = ∫⁻ p : ℝ × ℝ,
      ENNReal.ofReal ((p.1 + p.2)⁻¹ * Real.exp (-(u * p.1 + v * p.2))) ∂(μ.prod μ) := by
    rw [lintegral_prod _ hΦ_meas.aemeasurable]
    refine lintegral_congr_ae (ae_mem_Ioi_prod.mono fun p hp ↦ ?_); dsimp only
    have hfac : (fun w : ℝ ↦ Φ (p, w)) = fun w ↦
        ENNReal.ofReal (Real.exp (-(u * p.1 + v * p.2))) *
          ENNReal.ofReal (Real.exp (-((p.1 + p.2) * w))) := funext fun w ↦ by
      dsimp only [Φ]; rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
    rw [hfac, lintegral_const_mul _ (Continuous.measurable (by fun_prop)).ennreal_ofReal,
      lintegral_exp_neg_mul_Ioi_eq_inv (add_pos (mem_Ioi.mp hp.1) (mem_Ioi.mp hp.2)),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
  have h_rhs : ∫⁻ z, Φ z ∂((μ.prod μ).prod μ) =
      ENNReal.ofReal (∫ w in Ioi (0 : ℝ), ((u + w) * (v + w))⁻¹) := by
    rw [lintegral_prod_symm _ hΦ_meas.aemeasurable]
    have hinner : ∀ᵐ w : ℝ ∂μ,
        ∫⁻ p : ℝ × ℝ, Φ (p, w) ∂(μ.prod μ) = ENNReal.ofReal (((u + w) * (v + w))⁻¹) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
      have huw : 0 < u + w := by linarith [mem_Ioi.mp hw]
      have hvw : 0 < v + w := by linarith [mem_Ioi.mp hw]
      have hsplit : (fun p : ℝ × ℝ ↦ Φ (p, w)) = fun p ↦
          ENNReal.ofReal (Real.exp (-((u + w) * p.1))) *
            ENNReal.ofReal (Real.exp (-((v + w) * p.2))) := funext fun p ↦ by
        dsimp only [Φ]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
        congr 2; ring
      rw [hsplit, lintegral_prod_mul (hm _) (hm _), lintegral_exp_neg_mul_Ioi_eq_inv huw,
        lintegral_exp_neg_mul_Ioi_eq_inv hvw,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr huw.le), mul_inv]
    rw [lintegral_congr_ae hinner,
      ← ofReal_integral_eq_lintegral_ofReal (integrableOn_inv_add_mul_add hu hv)
        ((ae_restrict_mem measurableSet_Ioi).mono fun _ hw ↦ by
          have := mem_Ioi.mp hw; positivity)]
  exact h_lhs.symm.trans h_rhs

/-- Joint integrability on `(0, ∞) × (0, ∞)` of `(x + y)⁻¹ exp(-(u x + v y))` for `u, v > 0`
(`paper2.tex:481`). -/
theorem integrableOn_add_inv_mul_exp_neg_Ioi {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IntegrableOn (fun p : ℝ × ℝ ↦ (p.1 + p.2)⁻¹ * Real.exp (-(u * p.1 + v * p.2)))
      (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  refine ⟨(Measurable.mul (measurable_fst.add measurable_snd).inv
    (Continuous.measurable (by fun_prop))).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_congr_ae (inv_add_mul_exp_neg_nonneg_ae.mono fun p hnn ↦ by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn]), lintegral_add_inv_mul_exp_neg_eq hu hv]
  exact ENNReal.ofReal_lt_top

/-- Euler-shift reduction for Prudnikov (3.1.3.8) (`paper2.tex:481-497`):
`∫_0^∞ ∫_0^∞ (x + y)⁻¹ exp(-(u x + v y)) dy dx = ∫_0^∞ ((u + w)(v + w))⁻¹ dw`. -/
theorem integral_Ioi_Ioi_inv_add_eq_euler_shift {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), (x + y)⁻¹ * Real.exp (-(u * x + v * y)) =
      ∫ w in Ioi (0 : ℝ), ((u + w) * (v + w))⁻¹ := by
  have hint := integrableOn_add_inv_mul_exp_neg_Ioi hu hv
  rw [IntegrableOn, Measure.volume_eq_prod] at hint
  have hprod := setIntegral_prod _ hint
  rw [← Measure.prod_restrict] at hint
  have hoff := lintegral_add_inv_mul_exp_neg_eq hu hv
  rw [← ofReal_integral_eq_lintegral_ofReal hint inv_add_mul_exp_neg_nonneg_ae,
    ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae inv_add_mul_exp_neg_nonneg_ae)
      (setIntegral_nonneg measurableSet_Ioi fun _ hw ↦ by
        have := mem_Ioi.mp hw; positivity)] at hoff
  rw [hprod.symm, ← Measure.prod_restrict]; exact hoff

/-- Prudnikov Entry (3.1.3.8) (`paper2.tex:481`, distinct parameters `u ≠ v`):
`∫_0^∞ ∫_0^∞ (x + y)⁻¹ exp(-(u x + v y)) dy dx = (log u - log v) / (u - v)`. -/
theorem integral_Ioi_Ioi_inv_add_mul_exp_neg {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (huv : u ≠ v) :
    ∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), (x + y)⁻¹ * Real.exp (-(u * x + v * y)) =
      (Real.log u - Real.log v) / (u - v) :=
  (integral_Ioi_Ioi_inv_add_eq_euler_shift hu hv).trans (integral_Ioi_inv_add_mul_add hu hv huv)

/-- Prudnikov Entry (3.1.3.8) at equal parameters `u = v`:
`∫_0^∞ ∫_0^∞ (x + y)⁻¹ exp(-(u x + u y)) dy dx = u⁻¹`. -/
theorem integral_Ioi_Ioi_inv_add_mul_exp_neg_eq {u : ℝ} (hu : 0 < u) :
    ∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), (x + y)⁻¹ * Real.exp (-(u * x + u * y)) = u⁻¹ :=
  (integral_Ioi_Ioi_inv_add_eq_euler_shift hu hu).trans (integral_Ioi_inv_add_mul_add_eq hu)

/-- Erratum counterexample (`paper2.tex:491-497`): omitting the minus sign in `1 / (∂_u + ∂_v)`
and applying the downward shift `e^{-w(∂_u + ∂_v)} (u v)⁻¹ = ((u - w)(v - w))⁻¹` produces
non-integrable poles at `w = u` and `w = v` on `(0, ∞)` for every `u, v > 0`. -/
theorem not_integrableOn_sub_shift_poles {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ¬ IntegrableOn (fun w : ℝ ↦ ((u - w) * (v - w))⁻¹) (Ioi (0 : ℝ)) := by
  intro hint
  have hint_iv : IntervalIntegrable (fun w : ℝ ↦ ((u - w) * (v - w))⁻¹) volume 0 (u + v) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
      (hint.mono_set Ioc_subset_Ioi_self)
  have hO : (fun w : ℝ ↦ (w - u)⁻¹) =O[𝓝[≠] u] fun w : ℝ ↦ ((u - w) * (v - w))⁻¹ := by
    refine Asymptotics.IsBigO.of_bound (|v - u| + 1) ?_
    let δ : ℝ := min 1 (if u = v then 1 else |v - u|)
    have hδ : 0 < δ := lt_min zero_lt_one (by
      split_ifs with h <;> [exact zero_lt_one; exact abs_pos.mpr (sub_ne_zero.mpr (Ne.symm h))])
    filter_upwards [inter_mem_nhdsWithin {u}ᶜ (Metric.ball_mem_nhds u hδ)] with w hw
    have hball : |w - u| < δ := by simpa [Real.dist_eq] using hw.2
    have h1 : |w - u| < 1 := lt_of_lt_of_le hball (min_le_left _ _)
    have hwu : w ≠ u := hw.1
    have hwv : v - w ≠ 0 := sub_ne_zero.mpr fun hveq ↦ by
      by_cases huv : u = v
      · exact hwu (hveq.symm.trans huv.symm)
      · have h2 : |w - u| < |v - u| := by
          simpa [δ, huv] using lt_of_lt_of_le hball (min_le_right _ _)
        rw [hveq] at h2; exact lt_irrefl _ h2
    have heq : (w - u)⁻¹ = -(v - w) * ((u - w) * (v - w))⁻¹ := by
      rw [show u - w = -(w - u) by ring]; field_simp [sub_ne_zero.mpr hwu, hwv]
    rw [heq, Real.norm_eq_abs, abs_mul, abs_neg, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hle := abs_sub (v - u) (w - u)
    rw [sub_sub_sub_cancel_right] at hle; linarith
  exact not_intervalIntegrable_of_sub_inv_isBigO_punctured hO (by linarith)
    (Set.mem_uIcc.mpr (Or.inl ⟨hu.le, by linarith⟩)) hint_iv

/-- Witness (`u = 1, v = 2`) for `not_integrableOn_sub_shift_poles` (`paper2.tex:497`). -/
theorem not_integrableOn_sub_shift_poles_witness :
    ¬ IntegrableOn (fun w : ℝ ↦ ((1 - w) * (2 - w))⁻¹) (Ioi (0 : ℝ)) :=
  not_integrableOn_sub_shift_poles one_pos (by norm_num)

end Prudnikov3138

/-! ### Section 5.1b: Prudnikov (3.1.3.7) (`paper2.tex:504-510`) -/

section Prudnikov3137

private noncomputable def shearKernel (ν : ℂ) (u v x s : ℝ) : ℂ :=
  ((s : ℂ) ^ (ν - 1)) * (Real.exp (-(v * s)) : ℂ) * (Real.exp (-((u - v) * x)) : ℂ)

private noncomputable def shearTriK (ν : ℂ) (u v : ℝ) : ℝ × ℝ → ℂ :=
  Set.indicator {p : ℝ × ℝ | p.1 < p.2} (Function.uncurry (shearKernel ν u v))

private lemma shearKernel_add {ν : ℂ} {u v x y : ℝ} :
    shearKernel ν u v x (x + y) =
      ((x + y : ℂ) ^ (ν - 1)) * (Real.exp (-(u * x + v * y)) : ℂ) := by
  dsimp only [shearKernel]
  rw [← Complex.ofReal_add, mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring_nf

private lemma norm_shearKernel_le {ν : ℂ} {u v x s : ℝ} (hx : 0 < x) (hxs : x < s) :
    ‖shearKernel ν u v x s‖ ≤ s ^ (ν.re - 1) * Real.exp (-(min u v * s)) := by
  have hs : 0 < s := lt_trans hx hxs
  dsimp only [shearKernel]
  rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hs, Complex.sub_re,
    Complex.one_re, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg hs.le _)
  linarith [mul_le_mul_of_nonneg_right (min_le_left u v) hx.le,
    mul_le_mul_of_nonneg_right (min_le_right u v) (sub_pos.mpr hxs).le]

private lemma fun_indicator_Ioi_add_left {α : Type*} [Zero α] (f : ℝ → α) (x : ℝ) :
    (fun y : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun t ↦ f (x + t)) y) =
      fun y ↦ (Ioi x).indicator f (x + y) := by
  ext y; by_cases hy : 0 < y
  · rw [indicator_of_mem (mem_Ioi.mpr hy), indicator_of_mem (mem_Ioi.mpr (by linarith))]
  · rw [indicator_of_notMem (by simpa [mem_Ioi] using hy),
      indicator_of_notMem (by simp [mem_Ioi]; linarith)]

private lemma aesm_shearKernel_Ioi {ν : ℂ} {u v : ℝ} :
    AEStronglyMeasurable (Function.uncurry (shearKernel ν u v))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  rw [Measure.prod_restrict]
  refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioi.prod measurableSet_Ioi)
  intro p hp
  have hcpow : ContinuousAt (fun q : ℝ × ℝ ↦ (q.2 : ℂ) ^ (ν - 1)) p :=
    (_root_.continuousAt_cpow_const (Or.inl (by simpa using mem_Ioi.mp hp.2))).comp_of_eq
      (by fun_prop : ContinuousAt (fun q : ℝ × ℝ ↦ (q.2 : ℂ)) p) rfl
  exact ((hcpow.mul (by fun_prop)).mul (by fun_prop)).continuousWithinAt

private lemma shearTriK_col_ae {ν : ℂ} {u v s : ℝ} :
    (fun x : ℝ ↦ shearTriK ν u v (x, s)) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (Ioo (0 : ℝ) s).indicator (fun x ↦ shearKernel ν u v x s) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  by_cases hxs : x < s <;> simp [shearTriK, Function.uncurry, hxs, mem_Ioi.mp hx]

private lemma shearTriK_row_eq {ν : ℂ} {u v x s : ℝ} (hx : 0 < x) :
    (Ioi (0 : ℝ)).indicator (fun t ↦ shearTriK ν u v (x, t)) s =
      (Ioi x).indicator (fun t ↦ shearKernel ν u v x t) s := by
  by_cases hs0 : 0 < s <;> by_cases hxs : x < s <;>
    simp [shearTriK, Function.uncurry, indicator, mem_Ioi, hs0, hxs]
  linarith

private lemma integrable_shearTri {ν : ℂ} (hν : 0 < ν.re) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Integrable (shearTriK ν u v)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hK_meas : AEStronglyMeasurable (shearTriK ν u v) (μ.prod μ) :=
    aesm_shearKernel_Ioi.indicator (measurableSet_lt measurable_fst measurable_snd)
  rw [integrable_prod_iff' hK_meas]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
    rw [integrable_congr shearTriK_col_ae, integrable_indicator_iff measurableSet_Ioo,
      IntegrableOn, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr Ioo_subset_Ioi_self]
    refine (integrableOn_const (hs := Real.volume_Ioo.trans_lt ENNReal.ofReal_lt_top |>.ne)
      (C := s ^ (ν.re - 1) * Real.exp (-(min u v * s)))).mono'
      (Continuous.aestronglyMeasurable (by dsimp only [shearKernel]; fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact norm_shearKernel_le hx.1 hx.2
  · have hdom : Integrable (fun s : ℝ ↦ s ^ ((ν.re + 1) - 1) * Real.exp (-(min u v * s))) μ := by
      simpa [μ, IntegrableOn] using TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := ν.re + 1)
        (by linarith) (lt_min hu hv)
    refine hdom.mono' hK_meas.prod_swap.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := mem_Ioi.mp hs
    have hnorm : (fun x : ℝ ↦ ‖shearTriK ν u v (x, s)‖) =ᵐ[μ]
        (Ioo (0 : ℝ) s).indicator (fun x ↦ ‖shearKernel ν u v x s‖) :=
      (shearTriK_col_ae (ν := ν) (u := u) (v := v) (s := s)).mono fun x hx ↦ by
        dsimp only at hx ⊢; by_cases hx' : x ∈ Ioo (0 : ℝ) s
        · rw [hx, indicator_of_mem hx', indicator_of_mem hx']
        · rw [hx, indicator_of_notMem hx', indicator_of_notMem hx', norm_zero]
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
      integral_congr_ae hnorm, integral_indicator measurableSet_Ioo]
    change ∫ x in Ioo (0 : ℝ) s, ‖shearKernel ν u v x s‖ ∂(volume.restrict (Ioi (0 : ℝ))) ≤ _
    rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self]
    refine (setIntegral_mono_on
      ((by dsimp [shearKernel]; fun_prop : Continuous fun x : ℝ ↦
        ‖shearKernel ν u v x s‖).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (integrableOn_const (hs := Real.volume_Ioo.trans_lt ENNReal.ofReal_lt_top |>.ne))
      measurableSet_Ioo fun x hx ↦ norm_shearKernel_le hx.1 hx.2).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hs0.le, sub_zero, ← mul_assoc]
    congr 1; conv_lhs => lhs; rw [← Real.rpow_one s]
    rw [← Real.rpow_add hs0]; congr 1; ring

private lemma aesm_cpow_add_mul_exp_neg_Ioi {ν : ℂ} {u v : ℝ} :
    AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ((p.1 + p.2 : ℂ) ^ (ν - 1)) *
        (Real.exp (-(u * p.1 + v * p.2)) : ℂ))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  rw [Measure.prod_restrict]
  refine ContinuousOn.aestronglyMeasurable (fun p hp ↦ ?_)
    (measurableSet_Ioi.prod measurableSet_Ioi)
  have hcpow : ContinuousAt (fun q : ℝ × ℝ ↦ (q.1 + q.2 : ℂ) ^ (ν - 1)) p :=
    ((_root_.continuousAt_cpow_const (b := ν - 1) (Or.inl (by
        simpa using add_pos (mem_Ioi.mp hp.1) (mem_Ioi.mp hp.2)))).comp_of_eq
      (by fun_prop : ContinuousAt (fun q : ℝ × ℝ ↦ ((q.1 + q.2 : ℝ) : ℂ)) p) rfl).congr
      (.of_forall fun q ↦ by simp [Complex.ofReal_add])
  exact (hcpow.mul (by fun_prop)).continuousWithinAt

/-- Joint integrability on `(0, ∞) × (0, ∞)` of `(x + y)^{ν - 1} exp(-(u x + v y))` for
`0 < ν.re` and `u, v > 0` (`paper2.tex:506-510`). -/
theorem integrableOn_cpow_add_mul_exp_neg_Ioi {ν : ℂ} (hν : 0 < ν.re) {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) :
    IntegrableOn (fun p : ℝ × ℝ ↦ ((p.1 + p.2 : ℂ) ^ (ν - 1)) *
        (Real.exp (-(u * p.1 + v * p.2)) : ℂ)) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hK_int := integrable_shearTri hν hu hv
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  refine ⟨aesm_cpow_add_mul_exp_neg_Ioi, ?_⟩
  rw [HasFiniteIntegral]
  have heq : ∫⁻ p : ℝ × ℝ,
      ‖((p.1 + p.2 : ℂ) ^ (ν - 1)) * (Real.exp (-(u * p.1 + v * p.2)) : ℂ)‖ₑ ∂(μ.prod μ) =
      ∫⁻ z : ℝ × ℝ, ‖shearTriK ν u v z‖ₑ ∂(μ.prod μ) := by
    rw [lintegral_prod _ (aesm_cpow_add_mul_exp_neg_Ioi (ν := ν) (u := u) (v := v)).eNorm,
      lintegral_prod _ hK_int.aestronglyMeasurable.eNorm]
    refine lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ ?_)
    calc ∫⁻ y : ℝ, ‖((x + y : ℂ) ^ (ν - 1)) * (Real.exp (-(u * x + v * y)) : ℂ)‖ₑ ∂μ
        = ∫⁻ y : ℝ, (Ioi (0 : ℝ)).indicator (fun t ↦ ‖shearKernel ν u v x (x + t)‖ₑ) y := by
          rw [lintegral_indicator measurableSet_Ioi]
          exact setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by rw [shearKernel_add]
      _ = ∫⁻ s : ℝ, (Ioi x).indicator (fun t ↦ ‖shearKernel ν u v x t‖ₑ) s := by
          rw [fun_indicator_Ioi_add_left (fun t ↦ ‖shearKernel ν u v x t‖ₑ) x,
            lintegral_add_left_eq_self]
      _ = ∫⁻ s : ℝ, ‖shearTriK ν u v (x, s)‖ₑ ∂μ := by
          rw [(lintegral_indicator (μ := volume) measurableSet_Ioi
            (fun t ↦ ‖shearTriK ν u v (x, t)‖ₑ)).symm]
          refine lintegral_congr_ae (.of_forall fun s ↦ ?_)
          by_cases hs0 : 0 < s <;> by_cases hxs : x < s <;>
            simp [shearTriK, Function.uncurry, indicator, mem_Ioi, hs0, hxs]
          linarith [mem_Ioi.mp hx]
  rw [heq]; exact hK_int.hasFiniteIntegral

private lemma integral_Ioi_Ioi_cpow_eq_shear {ν : ℂ} (hν : 0 < ν.re) {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) :
    ∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
        ((x + y : ℂ) ^ (ν - 1)) * (Real.exp (-(u * x + v * y)) : ℂ) =
      ∫ s in Ioi (0 : ℝ), ∫ x in Ioo (0 : ℝ) s, shearKernel ν u v x s := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have houter : EqOn (fun x : ℝ ↦ ∫ y in Ioi (0 : ℝ),
        ((x + y : ℂ) ^ (ν - 1)) * (Real.exp (-(u * x + v * y)) : ℂ))
      (fun x : ℝ ↦ ∫ s : ℝ, shearTriK ν u v (x, s) ∂μ) (Ioi (0 : ℝ)) := fun x hx ↦ by
    dsimp only
    rw [setIntegral_congr_fun measurableSet_Ioi (fun y _ ↦ shearKernel_add.symm),
      ← integral_indicator measurableSet_Ioi,
      fun_indicator_Ioi_add_left (fun t ↦ shearKernel ν u v x t) x,
      integral_add_left_eq_self, ← integral_indicator measurableSet_Ioi]
    exact integral_congr_ae (.of_forall fun s ↦ (shearTriK_row_eq (mem_Ioi.mp hx)).symm)
  rw [setIntegral_congr_fun measurableSet_Ioi houter]
  change (∫ x : ℝ, ∫ s : ℝ, shearTriK ν u v (x, s) ∂μ ∂μ) = _
  rw [integral_integral_swap (f := fun x s ↦ shearTriK ν u v (x, s))
    (integrable_shearTri hν hu hv)]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  rw [integral_congr_ae shearTriK_col_ae, integral_indicator measurableSet_Ioo]
  change ∫ x in Ioo (0 : ℝ) s, shearKernel ν u v x s ∂(volume.restrict (Ioi (0 : ℝ))) = _
  rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self]

/-- Prudnikov Entry (3.1.3.7) (`paper2.tex:506-510`, complex `0 < ν.re` and `u ≠ v`):
`∫_0^∞ ∫_0^∞ (x + y)^{ν - 1} exp(-(u x + v y)) dy dx = Γ(ν) (u^ν - v^ν) / ((u - v)(u v)^ν)`. -/
theorem integral_Ioi_Ioi_cpow_add_mul_exp_neg {ν : ℂ} (hν : 0 < ν.re) {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) (huv : u ≠ v) :
    ∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
        ((x + y : ℂ) ^ (ν - 1)) * (Real.exp (-(u * x + v * y)) : ℂ) =
      Complex.Gamma ν *
        (((u : ℂ) ^ ν - (v : ℂ) ^ ν) / (((u - v : ℝ) : ℂ) * ((u * v : ℝ) : ℂ) ^ ν)) := by
  rw [integral_Ioi_Ioi_cpow_eq_shear hν hu hv]
  have huv' : u - v ≠ 0 := sub_ne_zero.mpr huv
  have hinner : EqOn (fun s : ℝ ↦ ∫ x in Ioo (0 : ℝ) s, shearKernel ν u v x s)
      (fun s : ℝ ↦ (((s : ℂ) ^ (ν - 1) * Complex.exp (-((v : ℂ) * s))) -
          ((s : ℂ) ^ (ν - 1) * Complex.exp (-((u : ℂ) * s)))) / ((u - v : ℝ) : ℂ))
      (Ioi (0 : ℝ)) := fun s hs ↦ by
    dsimp only
    rw [show (fun x : ℝ ↦ shearKernel ν u v x s) = fun x ↦
        ((s : ℂ) ^ (ν - 1) * (Real.exp (-(v * s)) : ℂ)) * (Real.exp (-((u - v) * x)) : ℂ)
        from rfl, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (mem_Ioi.mp hs).le, intervalIntegral.integral_ofReal]
    have hd : ∀ x ∈ uIcc (0 : ℝ) s,
        HasDerivAt (fun t : ℝ ↦ -(Real.exp (-((u - v) * t))) / (u - v))
          (Real.exp (-((u - v) * x))) x := fun x _ ↦ by
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-((u - v) * t)))
          (Real.exp (-((u - v) * x)) * (-(u - v))) x := by
        simpa [neg_mul] using ((hasDerivAt_id x).const_mul (u - v)).neg.exp
      convert hexp.neg.div_const (u - v) using 1; field_simp [huv']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-((u - v) * x))).intervalIntegrable 0 s)]
    simp only [mul_zero, neg_zero, Real.exp_zero]; push_cast
    have hc : (u : ℂ) - v ≠ 0 := by
      rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr huv'
    have hexp_uv : Complex.exp (-((v : ℂ) * s)) * Complex.exp (-((s : ℂ) * (u - v))) =
        Complex.exp (-((s : ℂ) * u)) := by rw [← Complex.exp_add]; congr 1; ring
    field_simp [hc]
    rw [show (s : ℂ) ^ (ν - 1) * Complex.exp (-((v : ℂ) * s)) *
          (-Complex.exp (-((s : ℂ) * (u - v))) - -1) =
        (s : ℂ) ^ (ν - 1) * (Complex.exp (-((v : ℂ) * s)) -
          Complex.exp (-((v : ℂ) * s)) * Complex.exp (-((s : ℂ) * (u - v)))) by ring, hexp_uv]
  have hint_term : ∀ r : ℝ, 0 < r →
      IntegrableOn (fun s : ℝ ↦ (s : ℂ) ^ (ν - 1) * Complex.exp (-((r : ℂ) * s)))
        (Ioi (0 : ℝ)) := fun r hr ↦ by
    refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hν hr).mono'
      (ContinuousOn.aestronglyMeasurable (fun s hs ↦ ?_) measurableSet_Ioi) ?_
    · exact (((_root_.continuousAt_cpow_const (b := ν - 1)
        (Or.inl (by simpa using mem_Ioi.mp hs))).comp Complex.continuous_ofReal.continuousAt).mul
        (by fun_prop)).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (mem_Ioi.mp hs), Complex.sub_re,
        Complex.one_re, show -((r : ℂ) * s) = (-(r * s) : ℝ) by push_cast; ring,
        Complex.norm_exp_ofReal]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_div,
    integral_sub (hint_term v hv) (hint_term u hu),
    Complex.integral_cpow_mul_exp_neg_mul_Ioi hν hv,
    Complex.integral_cpow_mul_exp_neg_mul_Ioi hν hu]
  simp only [one_div]; rw [Complex.inv_cpow_ofReal_nonneg hv.le ν,
    Complex.inv_cpow_ofReal_nonneg hu.le ν, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg hu.le hv.le ν]
  field_simp [Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hu.ne')),
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hv.ne')),
    Complex.ofReal_ne_zero.mpr huv']

/-- Prudnikov Entry (3.1.3.7) at equal parameters `u = v` (complex `0 < ν.re`, `u > 0`):
`∫_0^∞ ∫_0^∞ (x + y)^{ν - 1} exp(-(u x + u y)) dy dx = Γ(ν + 1) u^{-(ν + 1)}`. -/
theorem integral_Ioi_Ioi_cpow_add_mul_exp_neg_eq {ν : ℂ} (hν : 0 < ν.re) {u : ℝ} (hu : 0 < u) :
    ∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
        ((x + y : ℂ) ^ (ν - 1)) * (Real.exp (-(u * x + u * y)) : ℂ) =
      Complex.Gamma (ν + 1) * (u : ℂ) ^ (-(ν + 1)) := by
  rw [integral_Ioi_Ioi_cpow_eq_shear hν hu hu]
  have hinner : EqOn (fun s : ℝ ↦ ∫ x in Ioo (0 : ℝ) s, shearKernel ν u u x s)
      (fun s : ℝ ↦ (s : ℂ) ^ ((ν + 1) - 1) * Complex.exp (-((u : ℂ) * s))) (Ioi (0 : ℝ)) :=
    fun s hs ↦ by
      dsimp only
      have hs0 : 0 < s := mem_Ioi.mp hs
      rw [setIntegral_congr_fun measurableSet_Ioo (fun x _ ↦
          show shearKernel ν u u x s = (s : ℂ) ^ (ν - 1) * (Real.exp (-(u * s)) : ℂ) by
            dsimp [shearKernel]; simp),
        setIntegral_const, Real.volume_real_Ioo_of_le hs0.le, sub_zero,
        Complex.real_smul, add_sub_cancel_right]
      push_cast
      have hpow : (s : ℂ) * (s : ℂ) ^ (ν - 1) = (s : ℂ) ^ ν := by
        rw [mul_comm]; conv_lhs => rhs; rw [← Complex.cpow_one (s : ℂ)]
        rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hs0.ne'), sub_add_cancel]
      rw [← mul_assoc, hpow]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner,
    Complex.integral_cpow_mul_exp_neg_mul_Ioi (by simpa using add_pos hν one_pos) hu,
    show (1 / (u : ℂ)) ^ (ν + 1) = (u : ℂ) ^ (-(ν + 1)) by
      rw [one_div, Complex.inv_cpow_ofReal_nonneg hu.le (ν + 1), Complex.cpow_neg], mul_comm]

private lemma ofReal_add_cpow_mul_exp {ν u v x y : ℝ} (hxy : 0 < x + y) :
    ((x + y : ℂ) ^ ((ν : ℂ) - 1)) * (Real.exp (-(u * x + v * y)) : ℂ) =
      (((x + y) ^ (ν - 1) * Real.exp (-(u * x + v * y)) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_add, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_cpow hxy.le, ← Complex.ofReal_mul]

/-- Joint integrability on `(0, ∞) × (0, ∞)` of real `(x + y)^{ν - 1} exp(-(u x + v y))` for
`0 < ν` and `u, v > 0`. -/
theorem integrableOn_rpow_add_mul_exp_neg_Ioi {ν u v : ℝ} (hν : 0 < ν) (hu : 0 < u) (hv : 0 < v) :
    IntegrableOn (fun p : ℝ × ℝ ↦ (p.1 + p.2) ^ (ν - 1) * Real.exp (-(u * p.1 + v * p.2)))
      (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
  refine (Complex.reCLM.integrable_comp
    (integrableOn_cpow_add_mul_exp_neg_Ioi (ν := (ν : ℂ)) (by simpa using hν) hu hv)).congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
  rw [ofReal_add_cpow_mul_exp (add_pos (mem_Ioi.mp hp.1) (mem_Ioi.mp hp.2)),
    Complex.reCLM_apply, Complex.ofReal_re]

private lemma integral_Ioi_Ioi_cpow_ofReal_eq {ν u v : ℝ} :
    ∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
        ((x + y : ℂ) ^ ((ν : ℂ) - 1)) * (Real.exp (-(u * x + v * y)) : ℂ) =
      ((∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
        (x + y) ^ (ν - 1) * Real.exp (-(u * x + v * y)) : ℝ) : ℂ) := by
  have hinner : EqOn (fun x : ℝ ↦ ∫ y in Ioi (0 : ℝ),
        ((x + y : ℂ) ^ ((ν : ℂ) - 1)) * (Real.exp (-(u * x + v * y)) : ℂ))
      (fun x : ℝ ↦ ((∫ y in Ioi (0 : ℝ),
        (x + y) ^ (ν - 1) * Real.exp (-(u * x + v * y)) : ℝ) : ℂ)) (Ioi (0 : ℝ)) := fun x hx ↦ by
    dsimp only
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun y : ℝ ↦
        (((x + y) ^ (ν - 1) * Real.exp (-(u * x + v * y)) : ℝ) : ℂ))
      fun y hy ↦ ofReal_add_cpow_mul_exp (add_pos (mem_Ioi.mp hx) (mem_Ioi.mp hy)),
      integral_complex_ofReal]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_complex_ofReal]

/-- Prudnikov Entry (3.1.3.7) (`paper2.tex:506-510`, real `0 < ν` and `u ≠ v`):
`∫_0^∞ ∫_0^∞ (x + y)^{ν - 1} exp(-(u x + v y)) dy dx = Γ(ν) (u^ν - v^ν) / ((u - v)(u v)^ν)`. -/
theorem integral_Ioi_Ioi_rpow_add_mul_exp_neg {ν u v : ℝ} (hν : 0 < ν) (hu : 0 < u)
    (hv : 0 < v) (huv : u ≠ v) :
    ∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), (x + y) ^ (ν - 1) * Real.exp (-(u * x + v * y)) =
      Real.Gamma ν * (u ^ ν - v ^ ν) / ((u - v) * (u * v) ^ ν) := by
  have hc := integral_Ioi_Ioi_cpow_add_mul_exp_neg (ν := (ν : ℂ)) (by simpa using hν) hu hv huv
  rw [integral_Ioi_Ioi_cpow_ofReal_eq, show Complex.Gamma (ν : ℂ) *
      (((u : ℂ) ^ (ν : ℂ) - (v : ℂ) ^ (ν : ℂ)) /
        (((u - v : ℝ) : ℂ) * ((u * v : ℝ) : ℂ) ^ (ν : ℂ))) =
      ((Real.Gamma ν * (u ^ ν - v ^ ν) / ((u - v) * (u * v) ^ ν) : ℝ) : ℂ) by
    rw [Complex.Gamma_ofReal, ← Complex.ofReal_cpow hu.le, ← Complex.ofReal_cpow hv.le,
      ← Complex.ofReal_cpow (mul_pos hu hv).le]; push_cast; ring] at hc
  exact Complex.ofReal_inj.mp hc

/-- Prudnikov Entry (3.1.3.7) at equal parameters `u = v` (real `0 < ν`, `u > 0`):
`∫_0^∞ ∫_0^∞ (x + y)^{ν - 1} exp(-(u x + u y)) dy dx = Γ(ν + 1) u^{-(ν + 1)}`. -/
theorem integral_Ioi_Ioi_rpow_add_mul_exp_neg_eq {ν u : ℝ} (hν : 0 < ν) (hu : 0 < u) :
    ∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), (x + y) ^ (ν - 1) * Real.exp (-(u * x + u * y)) =
      Real.Gamma (ν + 1) * u ^ (-(ν + 1)) := by
  have hc := integral_Ioi_Ioi_cpow_add_mul_exp_neg_eq (ν := (ν : ℂ)) (by simpa using hν) hu
  rw [integral_Ioi_Ioi_cpow_ofReal_eq, show Complex.Gamma ((ν : ℂ) + 1) * (u : ℂ) ^
      (-((ν : ℂ) + 1)) = ((Real.Gamma (ν + 1) * u ^ (-(ν + 1)) : ℝ) : ℂ) by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.Gamma_ofReal, ← Complex.ofReal_neg,
      ← Complex.ofReal_cpow hu.le, ← Complex.ofReal_mul]] at hc
  exact Complex.ofReal_inj.mp hc

end Prudnikov3137

/-! ### Section 5.2: Prudnikov (3.3.5.4) Multivariate Euler-Like Integral -/

section Prudnikov3354

private noncomputable def eulerLhs {n : ℕ} (a₀ μ : ℝ) (a b ν : Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  (Real.exp (-(∑ k : Fin n, b k * x k)) / (a₀ + ∑ k : Fin n, a k * x k) ^ μ) *
    ∏ k : Fin n, x k ^ (ν k - 1)

private noncomputable def eulerRhs {n : ℕ} (a₀ μ : ℝ) (a b ν : Fin n → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(a₀ * t)) * t ^ (μ - 1) * ∏ k : Fin n, (b k + a k * t) ^ (-ν k)

private lemma euler_denom_pos {n : ℕ} {a₀ : ℝ} {a x : Fin n → ℝ} (ha₀ : 0 < a₀)
    (ha : ∀ k, 0 < a k) (hx : x ∈ Set.pi Set.univ (fun _ : Fin n ↦ Ioi (0 : ℝ))) :
    0 < a₀ + ∑ k : Fin n, a k * x k := by
  linarith [Finset.sum_nonneg (s := Finset.univ) fun k _ ↦
    mul_nonneg (ha k).le (mem_Ioi.mp (hx k (mem_univ k))).le]

private lemma eulerLhs_nonneg_ae {n : ℕ} {a₀ μ : ℝ} {a b ν : Fin n → ℝ} (ha₀ : 0 < a₀)
    (ha : ∀ k, 0 < a k) :
    0 ≤ᵐ[(volume : Measure (Fin n → ℝ)).restrict (Set.univ.pi (fun _ : Fin n ↦ Ioi (0 : ℝ)))]
      eulerLhs a₀ μ a b ν :=
  (ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)).mono fun _ hx ↦
    mul_nonneg (div_nonneg (Real.exp_pos _).le (Real.rpow_nonneg
      (euler_denom_pos ha₀ ha hx).le _))
      (Finset.prod_nonneg fun k _ ↦ Real.rpow_nonneg (mem_Ioi.mp (hx k (mem_univ k))).le _)

private lemma eulerRhs_nonneg_ae {n : ℕ} {a₀ μ : ℝ} {a b ν : Fin n → ℝ} (ha : ∀ k, 0 < a k)
    (hb : ∀ k, 0 < b k) :
    0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioi (0 : ℝ))] eulerRhs a₀ μ a b ν :=
  (ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (mem_Ioi.mp ht).le _))
      (Finset.prod_nonneg fun k _ ↦ Real.rpow_nonneg
        (add_pos_of_pos_of_nonneg (hb k) (mul_nonneg (ha k).le (mem_Ioi.mp ht).le)).le _)

private lemma eulerLhs_measurable {n : ℕ} {a₀ μ : ℝ} {a b ν : Fin n → ℝ} :
    Measurable (eulerLhs a₀ μ a b ν) :=
  (Measurable.div (Continuous.measurable (by fun_prop))
    ((Continuous.measurable (by fun_prop)).pow_const _)).mul
    (Finset.measurable_prod Finset.univ fun k _ ↦ (measurable_pi_apply k).pow_const _)

private lemma eulerRhs_measurable {n : ℕ} {a₀ μ : ℝ} {a b ν : Fin n → ℝ} :
    Measurable (eulerRhs a₀ μ a b ν) :=
  ((Continuous.measurable (by fun_prop)).mul (measurable_id.pow_const _)).mul
    (Finset.measurable_prod Finset.univ fun k _ ↦
      (Continuous.measurable (by fun_prop)).pow_const _)

private lemma lintegral_rpow_mul_exp_neg_Ioi {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫⁻ t : ℝ, ENNReal.ofReal (t ^ (a - 1) * Real.exp (-(r * t)))
        ∂(volume.restrict (Ioi (0 : ℝ))) = ENNReal.ofReal (Real.Gamma a * r ^ (-a)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi ha hr)
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦
        mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (Real.exp_pos _).le),
    Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr, one_div, Real.inv_rpow hr.le,
    Real.rpow_neg hr.le, mul_comm]

/-- Integrability on `(0, ∞)` of the reduced univariate Euler integral in Prudnikov Entry
(3.3.5.4) (`paper2.tex:517, 555-558`). -/
theorem integrableOn_multivariate_euler_rhs {n : ℕ} {a₀ μ : ℝ} {a b ν : Fin n → ℝ}
    (ha₀ : 0 < a₀) (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k) (hν : ∀ k, 0 < ν k)
    (hμ : 0 < μ) :
    IntegrableOn (fun t : ℝ ↦
        Real.exp (-(a₀ * t)) * t ^ (μ - 1) * ∏ k : Fin n, (b k + a k * t) ^ (-ν k))
      (Ioi (0 : ℝ)) := by
  let C : ℝ := ∏ k : Fin n, (b k) ^ (-ν k)
  change IntegrableOn (eulerRhs a₀ μ a b ν) (Ioi (0 : ℝ))
  refine ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hμ ha₀).const_mul C).mono'
    eulerRhs_measurable.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    eulerRhs_nonneg_ae (a₀ := a₀) (μ := μ) (ν := ν) ha hb] with t ht hnn
  have ht0 : 0 < t := mem_Ioi.mp ht
  have hprod_le : ∏ k : Fin n, (b k + a k * t) ^ (-ν k) ≤ C :=
    Finset.prod_le_prod₀ (fun k _ ↦ Real.rpow_nonneg
      (add_pos_of_pos_of_nonneg (hb k) (mul_nonneg (ha k).le ht0.le)).le _) fun k _ ↦
      Real.rpow_le_rpow_of_nonpos (hb k) (by linarith [mul_pos (ha k) ht0])
        (neg_nonpos.mpr (hν k).le)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact (mul_le_mul_of_nonneg_left hprod_le
    (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht0.le _))).trans_eq
    (by ring)

private lemma lintegral_multivariate_euler_eq {n : ℕ} {a₀ μ : ℝ} {a b ν : Fin n → ℝ}
    (ha₀ : 0 < a₀) (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k) (hν : ∀ k, 0 < ν k)
    (hμ : 0 < μ) :
    ENNReal.ofReal (Real.Gamma μ) *
        ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (eulerLhs a₀ μ a b ν x)
          ∂((volume : Measure (Fin n → ℝ)).restrict
            (Set.univ.pi (fun _ : Fin n ↦ Ioi (0 : ℝ)))) =
      ENNReal.ofReal (∏ k : Fin n, Real.Gamma (ν k)) *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (eulerRhs a₀ μ a b ν t) := by
  let O : Set (Fin n → ℝ) := Set.univ.pi (fun _ : Fin n ↦ Ioi (0 : ℝ))
  let μx : Measure (Fin n → ℝ) := (volume : Measure (Fin n → ℝ)).restrict O
  let μt : Measure ℝ := (volume : Measure ℝ).restrict (Ioi (0 : ℝ))
  have hO : MeasurableSet O := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
  have hμx_pi : μx = Measure.pi (fun _ : Fin n ↦ μt) := by
    rw [show μx = (volume : Measure (Fin n → ℝ)).restrict O from rfl,
      MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  let Φ : (Fin n → ℝ) × ℝ → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal (Real.exp (-(∑ k : Fin n, b k * z.1 k)) * (∏ k : Fin n, z.1 k ^ (ν k - 1)) *
      (z.2 ^ (μ - 1) * Real.exp (-((a₀ + ∑ k : Fin n, a k * z.1 k) * z.2))))
  have hΦ_meas : Measurable Φ :=
    ((Continuous.measurable (by fun_prop)).mul (Finset.measurable_prod Finset.univ fun k _ ↦
        ((measurable_pi_apply k).comp measurable_fst).pow_const _)).mul
      ((measurable_snd.pow_const _).mul (Continuous.measurable (by fun_prop))) |>.ennreal_ofReal
  have h_lhs : ∫⁻ z, Φ z ∂(μx.prod μt) = ENNReal.ofReal (Real.Gamma μ) *
      ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (eulerLhs a₀ μ a b ν x) ∂μx := by
    rw [lintegral_prod _ hΦ_meas.aemeasurable,
      ← lintegral_const_mul _ eulerLhs_measurable.ennreal_ofReal]
    refine lintegral_congr_ae ((ae_restrict_mem hO).mono fun x hx ↦ ?_); dsimp only
    have hax : 0 < a₀ + ∑ k : Fin n, a k * x k := euler_denom_pos ha₀ ha hx
    have hnn_x : 0 ≤ Real.exp (-(∑ k : Fin n, b k * x k)) * ∏ k : Fin n, x k ^ (ν k - 1) :=
      mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun k _ ↦
        Real.rpow_nonneg (mem_Ioi.mp (hx k (mem_univ k))).le _)
    have hfac : (fun t : ℝ ↦ Φ (x, t)) = fun t ↦
        ENNReal.ofReal (Real.exp (-(∑ k : Fin n, b k * x k)) * ∏ k : Fin n, x k ^ (ν k - 1)) *
          ENNReal.ofReal (t ^ (μ - 1) * Real.exp (-((a₀ + ∑ k : Fin n, a k * x k) * t))) :=
      funext fun t ↦ by dsimp only [Φ]; rw [← ENNReal.ofReal_mul hnn_x]
    have htm : Measurable fun t : ℝ ↦
        ENNReal.ofReal (t ^ (μ - 1) * Real.exp (-((a₀ + ∑ k : Fin n, a k * x k) * t))) :=
      ((measurable_id.pow_const _).mul (Continuous.measurable (by fun_prop))).ennreal_ofReal
    rw [hfac, lintegral_const_mul _ htm, lintegral_rpow_mul_exp_neg_Ioi hμ hax,
      ← ENNReal.ofReal_mul hnn_x, ← ENNReal.ofReal_mul (Real.Gamma_pos_of_pos hμ).le]
    dsimp only [eulerLhs]; congr 1; rw [Real.rpow_neg hax.le, div_eq_mul_inv]; ring
  have h_rhs : ∫⁻ z, Φ z ∂(μx.prod μt) = ENNReal.ofReal (∏ k : Fin n, Real.Gamma (ν k)) *
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (eulerRhs a₀ μ a b ν t) := by
    rw [lintegral_prod_symm _ hΦ_meas.aemeasurable,
      ← lintegral_const_mul _ eulerRhs_measurable.ennreal_ofReal]
    refine lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_); dsimp only
    have hnn_t : 0 ≤ Real.exp (-(a₀ * t)) * t ^ (μ - 1) :=
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (mem_Ioi.mp ht).le _)
    have hbat (k : Fin n) : 0 < b k + a k * t :=
      add_pos_of_pos_of_nonneg (hb k) (mul_nonneg (ha k).le (mem_Ioi.mp ht).le)
    let g : Fin n → ℝ → ℝ≥0∞ := fun k y ↦
      ENNReal.ofReal (y ^ (ν k - 1) * Real.exp (-((b k + a k * t) * y)))
    have hsplit : (fun x : Fin n → ℝ ↦ Φ (x, t)) =ᵐ[μx] fun x ↦
        ENNReal.ofReal (Real.exp (-(a₀ * t)) * t ^ (μ - 1)) * ∏ k : Fin n, g k (x k) := by
      filter_upwards [ae_restrict_mem hO] with x hx
      dsimp only [Φ, g]
      rw [← ENNReal.ofReal_prod_of_nonneg fun k _ ↦ mul_nonneg
          (Real.rpow_nonneg (mem_Ioi.mp (hx k (mem_univ k))).le _) (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul hnn_t, Finset.prod_mul_distrib, ← Real.exp_sum]
      congr 1
      have hexp : Real.exp (-(∑ k : Fin n, b k * x k)) *
          Real.exp (-((a₀ + ∑ k : Fin n, a k * x k) * t)) =
          Real.exp (-(a₀ * t)) * Real.exp (∑ k : Fin n, -((b k + a k * t) * x k)) := by
        rw [← Real.exp_add, ← Real.exp_add, Finset.sum_neg_distrib,
          show ∑ k : Fin n, (b k + a k * t) * x k =
              (∑ k : Fin n, b k * x k) + (∑ k : Fin n, a k * x k) * t by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun k _ ↦ by ring]
        congr 1; ring
      rw [mul_comm (t ^ (μ - 1)), ← mul_assoc, mul_assoc (Real.exp _), mul_comm (∏ k, _),
        ← mul_assoc (Real.exp _), hexp]; ring
    have hg_meas (k : Fin n) : Measurable (g k) :=
      ((measurable_id.pow_const _).mul (Continuous.measurable (by fun_prop))).ennreal_ofReal
    have hprod_meas : Measurable fun x : Fin n → ℝ ↦ ∏ k : Fin n, g k (x k) :=
      Finset.measurable_prod Finset.univ fun k _ ↦ (hg_meas k).comp (measurable_pi_apply k)
    rw [lintegral_congr_ae hsplit, lintegral_const_mul _ hprod_meas,
      hμx_pi, TauCeti.lintegral_fintype_prod_eq_prod (fun _ ↦ μt) hg_meas]
    simp_rw [fun k ↦ show ∫⁻ y : ℝ, g k y ∂μt =
        ENNReal.ofReal (Real.Gamma (ν k) * (b k + a k * t) ^ (-ν k)) from
      lintegral_rpow_mul_exp_neg_Ioi (hν k) (hbat k)]
    rw [← ENNReal.ofReal_prod_of_nonneg fun k _ ↦ mul_nonneg (Real.Gamma_pos_of_pos (hν k)).le
        (Real.rpow_nonneg (hbat k).le _), ← ENNReal.ofReal_mul hnn_t, Finset.prod_mul_distrib,
      ← ENNReal.ofReal_mul (Finset.prod_nonneg fun k _ ↦ (Real.Gamma_pos_of_pos (hν k)).le)]
    dsimp only [eulerRhs]; congr 1; ring
  exact h_lhs.symm.trans h_rhs

/-- Joint integrability over `(0, ∞)^n` of the multivariate Euler-like integrand in Prudnikov
Entry (3.3.5.4) (`paper2.tex:513`). -/
theorem integrableOn_multivariate_euler {n : ℕ} {a₀ μ : ℝ} {a b ν : Fin n → ℝ}
    (ha₀ : 0 < a₀) (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k) (hν : ∀ k, 0 < ν k)
    (hμ : 0 < μ) :
    IntegrableOn (fun x : Fin n → ℝ ↦
        (Real.exp (-(∑ k : Fin n, b k * x k)) / (a₀ + ∑ k : Fin n, a k * x k) ^ μ) *
          ∏ k : Fin n, x k ^ (ν k - 1))
      (Set.pi Set.univ (fun _ : Fin n ↦ Ioi (0 : ℝ))) := by
  let O : Set (Fin n → ℝ) := Set.univ.pi (fun _ : Fin n ↦ Ioi (0 : ℝ))
  change IntegrableOn (eulerLhs a₀ μ a b ν) O
  refine ⟨eulerLhs_measurable.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_congr_ae ((eulerLhs_nonneg_ae (μ := μ) (b := b) (ν := ν)
    ha₀ ha).mono fun x hnn ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn])]
  have heq := lintegral_multivariate_euler_eq ha₀ ha hb hν hμ
  have hrhs : IntegrableOn (eulerRhs a₀ μ a b ν) (Ioi (0 : ℝ)) :=
    integrableOn_multivariate_euler_rhs ha₀ ha hb hν hμ
  rw [← ofReal_integral_eq_lintegral_ofReal hrhs (eulerRhs_nonneg_ae ha hb),
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun k _ ↦ (Real.Gamma_pos_of_pos (hν k)).le)] at heq
  have hlt : ENNReal.ofReal (Real.Gamma μ) * ∫⁻ x : Fin n → ℝ, ENNReal.ofReal
      (eulerLhs a₀ μ a b ν x) ∂((volume : Measure (Fin n → ℝ)).restrict O) < ⊤ := by
    rw [heq]; exact ENNReal.ofReal_lt_top
  rcases ENNReal.mul_lt_top_iff.mp hlt with ⟨_, hI⟩ | h0 | hI
  · exact hI
  · exact absurd h0 (ENNReal.ofReal_pos.mpr (Real.Gamma_pos_of_pos hμ)).ne'
  · change (∫⁻ x : Fin n → ℝ, ENNReal.ofReal (eulerLhs a₀ μ a b ν x)
      ∂((volume : Measure (Fin n → ℝ)).restrict O)) < ⊤
    rw [hI]; exact ENNReal.zero_lt_top

/-- Prudnikov Entry (3.3.5.4) (`paper2.tex:513-517, 553-558`): for all `n : ℕ` and positive
parameters `a₀, μ, a_k, b_k, ν_k > 0`,
`∫_{(0,∞)^n} e^{-b·x} (a₀ + a·x)^{-μ} ∏ x_k^{ν_k - 1} dx =
  (∏ Γ(ν_k) / Γ(μ)) ∫_0^∞ e^{-a₀ t} t^{μ - 1} ∏ (b_k + a_k t)^{-ν_k} dt`. -/
theorem integral_multivariate_euler {n : ℕ} {a₀ μ : ℝ} {a b ν : Fin n → ℝ}
    (ha₀ : 0 < a₀) (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k) (hν : ∀ k, 0 < ν k)
    (hμ : 0 < μ) :
    ∫ x in Set.pi Set.univ (fun _ : Fin n ↦ Ioi (0 : ℝ)),
        (Real.exp (-(∑ k : Fin n, b k * x k)) / (a₀ + ∑ k : Fin n, a k * x k) ^ μ) *
          ∏ k : Fin n, x k ^ (ν k - 1) =
      ((∏ k : Fin n, Real.Gamma (ν k)) / Real.Gamma μ) *
        ∫ t in Ioi (0 : ℝ),
          Real.exp (-(a₀ * t)) * t ^ (μ - 1) * ∏ k : Fin n, (b k + a k * t) ^ (-ν k) := by
  let O : Set (Fin n → ℝ) := Set.univ.pi (fun _ : Fin n ↦ Ioi (0 : ℝ))
  change ∫ x in O, eulerLhs a₀ μ a b ν x =
    ((∏ k : Fin n, Real.Gamma (ν k)) / Real.Gamma μ) * ∫ t in Ioi (0 : ℝ), eulerRhs a₀ μ a b ν t
  have hnn_lhs := eulerLhs_nonneg_ae (μ := μ) (b := b) (ν := ν) ha₀ ha
  have hnn_rhs := eulerRhs_nonneg_ae (a₀ := a₀) (μ := μ) (ν := ν) ha hb
  have heq := lintegral_multivariate_euler_eq ha₀ ha hb hν hμ
  have hγν : 0 ≤ ∏ k : Fin n, Real.Gamma (ν k) :=
    Finset.prod_nonneg fun k _ ↦ (Real.Gamma_pos_of_pos (hν k)).le
  have hlhs : IntegrableOn (eulerLhs a₀ μ a b ν) O :=
    integrableOn_multivariate_euler ha₀ ha hb hν hμ
  have hrhs : IntegrableOn (eulerRhs a₀ μ a b ν) (Ioi (0 : ℝ)) :=
    integrableOn_multivariate_euler_rhs ha₀ ha hb hν hμ
  rw [← ofReal_integral_eq_lintegral_ofReal hlhs hnn_lhs, ← ofReal_integral_eq_lintegral_ofReal
      hrhs hnn_rhs, ← ENNReal.ofReal_mul (Real.Gamma_pos_of_pos hμ).le, ← ENNReal.ofReal_mul hγν,
    ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (Real.Gamma_pos_of_pos hμ).le
      (integral_nonneg_of_ae hnn_lhs)) (mul_nonneg hγν (integral_nonneg_of_ae hnn_rhs))] at heq
  rw [mul_comm (Real.Gamma μ)] at heq
  exact (eq_div_of_mul_eq (Real.Gamma_pos_of_pos hμ).ne' heq).trans (by ring)

end Prudnikov3354

end Papers.arxiv_2505_22896

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shumon Koga, Miroslav Krstic, "Safe
   Stabilization of the Stefan Problem with a High-Order Moving Boundary Dynamics by PDE
   Backstepping", arXiv:2510.06571, https://arxiv.org/abs/2510.06571v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06571.MovingDomainInequalities

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lyapunov Stability Analysis and Theorem 1 (`thm:stability`)

Formalizes the Lyapunov differential inequality and exponential stability theorem of Section IV
(`Stability_1.tex`, Eqs. (43)–(44), (52)–(53)) in Koga and Krstic (`arXiv:2510.06571`):

- `ClosedLoopStefanSol.lyapFuncW_hasDerivAt_le`: continuity of the exponentially weighted Lyapunov
  functional $W(t) = V(t) e^{-a s(t)}$ on $[0, \infty)$ and differential inequality
  $\dot{W}(t) \le -b W(t)$ for all $t > 0$.
- **Theorem 1 (`thm:stability`)** (`ClosedLoopStefanSol.exp_stable_H1`): global exponential
  stability in the moving-domain $H^1 \times \mathbb{R}^2$ measure $\Phi(t)$,
  $\Phi(t) \le M \Phi(0) e^{-bt}$ for all $t \ge 0$ with explicit constants $M > 0, b > 0$.
-/

@[expose] public section

namespace Papers.arxiv_2510_06571

open MeasureTheory Set Filter Topology Matrix

/-! ### 4. Lyapunov Differential Inequality and Theorem 1 (`thm:stability`) -/

private theorem lyapFuncW_algebraic_step
    {α s_r wPB c_min c_max μ K0 K1 sDot I_w2 I_wx2 I_wxx2 wx_s w_0 X0 X1
      KAX KX XSX XQX XPB XPX XΛ int_w_lin int_w int_wwt int_wxwxt s_st : ℝ}
    (hα : 0 < α) (hs_r : 0 < s_r) (hwPB : 0 < wPB)
    (hc_min : 0 < c_min) (hc_le : c_min ≤ c_max) (hμ : 0 < μ) (hsDot : 0 ≤ sDot)
    (hI_w2 : 0 ≤ I_w2) (hI_wx2 : 0 ≤ I_wx2) (hI_wxx2 : 0 ≤ I_wxx2)
    (hpoinc : I_w2 ≤ s_r ^ 2 / 2 * I_wx2)
    (hagmon : wx_s ^ 2 ≤ s_r * I_wxx2)
    (hw0_sq : w_0 ^ 2 ≤ s_r ^ 3 * I_wxx2)
    (hKAX_sq : KAX ^ 2 = XSX)
    (hXPB_sq : XPB ^ 2 ≤ wPB * XQX)
    (hXQX_nn : 0 ≤ XQX)
    (hXΛ : μ * (X0 ^ 2 + X1 ^ 2) ≤ XΛ)
    (hΛ_eq : XΛ = (α / (32 * s_r * wPB) / 2) * XQX - (9 * s_r ^ 3 / α) * XSX)
    (hP_low : c_min * (X0 ^ 2 + X1 ^ 2) ≤ XPX)
    (hP_up : XPX ≤ c_max * (X0 ^ 2 + X1 ^ 2))
    (hKX_le : KX ^ 2 ≤ (K0 ^ 2 + K1 ^ 2) * (X0 ^ 2 + X1 ^ 2))
    (hint_wwt : int_wwt = -α * I_wx2 - KAX * int_w_lin + sDot * KX * int_w)
    (hint_wxwxt : int_wxwxt = wx_s * (-sDot * wx_s) - α * I_wxx2 + KAX * w_0 - sDot * KX * wx_s)
    (htermA : -KAX * int_w_lin ≤ (α / (2 * s_r ^ 2)) * I_w2 + (s_r ^ 5 / (6 * α)) * KAX ^ 2)
    (htermB : KX * int_w ≤ (3 / (4 * s_r)) * I_w2 + (s_r ^ 2 / 3) * KX ^ 2) :
    let γP := α / (32 * s_r * wPB)
    let a := max (3 / (2 * s_r)) ((K0 ^ 2 + K1 ^ 2) / (γP * c_min))
    let b := min (6 * α / (7 * s_r ^ 2)) (μ / (γP * c_max))
    let V_val := (3 / (4 * s_r ^ 2)) * I_w2 + (1 / 2) * I_wx2 + γP * XPX
    ((3 / (4 * s_r ^ 2)) * (2 * int_wwt) + (1 / 2) * (wx_s ^ 2 * sDot + 2 * int_wxwxt) +
      γP * (-XQX + 2 * XPB * wx_s)) * Real.exp (-a * s_st) +
      V_val * (-a * sDot * Real.exp (-a * s_st)) ≤ -b * (V_val * Real.exp (-a * s_st)) := by
  intro γP a b V_val
  have hc_max : 0 < c_max := hc_min.trans_le hc_le
  have hγP : 0 < γP := by dsimp [γP]; positivity
  have ha : 0 < a := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hb : 0 < b := lt_min (by positivity) (by positivity)
  have hpoinc_w : (α / (2 * s_r ^ 2)) * I_w2 ≤ (α / 4) * I_wx2 := by
    have hid : (α / (2 * s_r ^ 2)) * ((s_r ^ 2 / 2) * I_wx2) = (α / 4) * I_wx2 := by
      field_simp [hs_r.ne']; ring
    exact (mul_le_mul_of_nonneg_left hpoinc (by positivity)).trans_eq hid
  have hKAX_le : (s_r ^ 5 / (6 * α)) * KAX ^ 2 ≤ (2 * s_r ^ 5 / (3 * α)) * KAX ^ 2 := by
    have h1 : s_r ^ 5 / (6 * α) ≤ 2 * s_r ^ 5 / (3 * α) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ 9 * α * s_r ^ 5 := by positivity
      linarith
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have hcomb : int_wwt ≤ -(3 * α / 4) * I_wx2 + (2 * s_r ^ 5 / (3 * α)) * KAX ^ 2 +
      sDot * ((3 / (4 * s_r)) * I_w2 + (s_r ^ 2 / 3) * KX ^ 2) := by
    have hsDot_mul := mul_le_mul_of_nonneg_left htermB hsDot
    rw [hint_wwt]
    have hlin1 : -α * I_wx2 + (α / 4) * I_wx2 = -(3 * α / 4) * I_wx2 := by ring
    have hlin2 : sDot * KX * int_w = sDot * (KX * int_w) := by ring
    linarith
  have hscale := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 3 / (2 * s_r ^ 2))
  have hid1 : (3 / (2 * s_r ^ 2)) * (-(3 * α / 4) * I_wx2) ≤ -(3 * α / (4 * s_r ^ 2)) * I_wx2 := by
    have hcoeff1 : (3 / (2 * s_r ^ 2)) * (-(3 * α / 4)) = -(9 * α / (8 * s_r ^ 2)) := by
      field_simp [hs_r.ne']; ring
    have heq : (3 / (2 * s_r ^ 2)) * (-(3 * α / 4) * I_wx2) = -(9 * α / (8 * s_r ^ 2)) * I_wx2 := by
      rw [← mul_assoc, hcoeff1]
    have hcoeff2 : 3 * α / (4 * s_r ^ 2) ≤ 9 * α / (8 * s_r ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ 12 * α * s_r ^ 2 := by positivity
      linarith
    exact heq.trans_le (mul_le_mul_of_nonneg_right (neg_le_neg hcoeff2) hI_wx2)
  have hid2 : (3 / (2 * s_r ^ 2)) * ((2 * s_r ^ 5 / (3 * α)) * KAX ^ 2) =
      (s_r ^ 3 / α) * KAX ^ 2 := by field_simp [hs_r.ne', hα.ne']
  have hid3 : (3 / (2 * s_r ^ 2)) * (sDot * ((3 / (4 * s_r)) * I_w2 + (s_r ^ 2 / 3) * KX ^ 2)) =
      sDot * ((9 / (8 * s_r ^ 3)) * I_w2 + (1 / 2) * KX ^ 2) := by
    field_simp [hs_r.ne']; ring
  have hXSX_eq : (s_r ^ 3 / α) * KAX ^ 2 = (s_r ^ 3 / α) * XSX :=
    congr_arg ((s_r ^ 3 / α) * ·) hKAX_sq
  rw [mul_add, mul_add] at hscale
  have hpiece1 : (3 / (2 * s_r ^ 2)) * int_wwt ≤
      -(3 * α / (4 * s_r ^ 2)) * I_wx2 + (s_r ^ 3 / α) * XSX +
      sDot * ((9 / (8 * s_r ^ 3)) * I_w2 + (1 / 2) * KX ^ 2) := by linarith
  have hpiece2 : (1 / 2) * (wx_s ^ 2 * sDot + 2 * int_wxwxt) ≤
      -(α / 2) * I_wxx2 + (8 * s_r ^ 3 / α) * XSX + sDot * ((1 / 2) * KX ^ 2) := by
    rw [hint_wxwxt]
    have hbd_dot : (1 / 2) * (wx_s ^ 2 * sDot +
        2 * (wx_s * (-sDot * wx_s) - α * I_wxx2 + KAX * w_0 - sDot * KX * wx_s)) =
        -α * I_wxx2 + KAX * w_0 - sDot * ((1 / 2) * wx_s ^ 2 + KX * wx_s) := by ring
    rw [hbd_dot]
    have hsq_dot : 0 ≤ (wx_s + KX) ^ 2 := sq_nonneg _
    have hquad_dot : 0 ≤ sDot * ((1 / 2) * wx_s ^ 2 + KX * wx_s + (1 / 2) * KX ^ 2) :=
      mul_nonneg hsDot (by linear_combination (1 / 2 : ℝ) * hsq_dot)
    have hyoung_w0 : KAX * w_0 ≤ (α / 2) * I_wxx2 + (8 * s_r ^ 3 / α) * XSX := by
      have hsq : 0 ≤ (α * w_0 - 16 * s_r ^ 3 * KAX) ^ 2 := sq_nonneg _
      have hpos : 0 < 32 * α * s_r ^ 3 := by positivity
      have hid : (32 * α * s_r ^ 3) *
          ((α / (32 * s_r ^ 3)) * w_0 ^ 2 + (8 * s_r ^ 3 / α) * KAX ^ 2 - KAX * w_0) =
          (α * w_0 - 16 * s_r ^ 3 * KAX) ^ 2 := by
        field_simp [hα.ne', hs_r.ne']; ring
      have hdiff : 0 ≤ (α / (32 * s_r ^ 3)) * w_0 ^ 2 +
          (8 * s_r ^ 3 / α) * KAX ^ 2 - KAX * w_0 :=
        nonneg_of_mul_nonneg_right (hid ▸ hsq) hpos
      have hw0_term : (α / (32 * s_r ^ 3)) * w_0 ^ 2 ≤ (α / 2) * I_wxx2 := by
        calc (α / (32 * s_r ^ 3)) * w_0 ^ 2
            ≤ (α / (32 * s_r ^ 3)) * (s_r ^ 3 * I_wxx2) :=
              mul_le_mul_of_nonneg_left hw0_sq (by positivity)
          _ = (α / 32) * I_wxx2 := by field_simp [hs_r.ne']
          _ ≤ (α / 2) * I_wxx2 := by
              have : 0 ≤ (15 * α / 32) * I_wxx2 := by positivity
              linarith
      rw [hKAX_sq] at hdiff; linarith
    linarith
  have hpiece3 : γP * (-XQX + 2 * XPB * wx_s) ≤ -(γP / 2) * XQX + (α / 4) * I_wxx2 := by
    have hyoung3 : 2 * XPB * wx_s ≤ (1 / 2) * XQX + 2 * wPB * wx_s ^ 2 := by
      rcases eq_or_lt_of_le hXQX_nn with h0 | hpos
      · have hXPB0 : XPB = 0 := by
          have h1 : XPB ^ 2 ≤ 0 := by rw [← h0, mul_zero] at hXPB_sq; exact hXPB_sq
          exact sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))
        rw [hXPB0, ← h0]; have hzero : 2 * 0 * wx_s = 0 := by ring
        rw [hzero]; positivity
      · have hsq : 0 ≤ (XQX * wx_s - 2 * XPB * (wPB * wx_s)) ^ 2 := sq_nonneg _
        have hid : (2 * XQX) * ((1 / 2) * XQX + 2 * wPB * wx_s ^ 2 - 2 * XPB * wx_s) =
            (XQX - 2 * XPB * wx_s) ^ 2 + 4 * (wPB * XQX - XPB ^ 2) * wx_s ^ 2 := by ring
        have hrhs : 0 ≤ (XQX - 2 * XPB * wx_s) ^ 2 +
            4 * (wPB * XQX - XPB ^ 2) * wx_s ^ 2 := by
          have h1 : 0 ≤ wPB * XQX - XPB ^ 2 := sub_nonneg.mpr hXPB_sq
          positivity
        have hdiff : 0 ≤ (1 / 2) * XQX + 2 * wPB * wx_s ^ 2 - 2 * XPB * wx_s :=
          nonneg_of_mul_nonneg_right (hid ▸ hrhs) (by positivity)
        linarith
    have hagmon_term : 2 * wPB * wx_s ^ 2 ≤ 8 * s_r * wPB * I_wxx2 := by
      have h1 : 2 * wPB * wx_s ^ 2 ≤ 2 * wPB * (s_r * I_wxx2) :=
        mul_le_mul_of_nonneg_left hagmon (by positivity)
      have h2 : 0 ≤ 6 * s_r * wPB * I_wxx2 := by positivity
      linarith
    have hbd3 : 2 * XPB * wx_s ≤ (1 / 2) * XQX + 8 * s_r * wPB * I_wxx2 := by linarith
    have hscale3 := mul_le_mul_of_nonneg_left hbd3 hγP.le
    have hidP : γP * (8 * s_r * wPB * I_wxx2) = (α / 4) * I_wxx2 := by
      dsimp [γP]; field_simp [hs_r.ne', hwPB.ne']; ring
    linarith
  have ha_bound : (9 / (8 * s_r ^ 3)) * I_w2 + KX ^ 2 ≤ a * V_val := by
    have ha1 : 9 / (8 * s_r ^ 3) ≤ a * (3 / (4 * s_r ^ 2)) := by
      have h1 : 3 / (2 * s_r) ≤ a := le_max_left _ _
      calc 9 / (8 * s_r ^ 3)
          = (3 / (2 * s_r)) * (3 / (4 * s_r ^ 2)) := by field_simp [hs_r.ne']; ring
        _ ≤ a * (3 / (4 * s_r ^ 2)) := mul_le_mul_of_nonneg_right h1 (by positivity)
    have ha2 : K0 ^ 2 + K1 ^ 2 ≤ a * (γP * c_min) := by
      have h1 : (K0 ^ 2 + K1 ^ 2) / (γP * c_min) ≤ a := le_max_right _ _
      exact (div_le_iff₀ (by positivity)).mp h1
    have hX_nn : 0 ≤ X0 ^ 2 + X1 ^ 2 := by positivity
    have hXPX_mul : γP * (c_min * (X0 ^ 2 + X1 ^ 2)) ≤ γP * XPX :=
      mul_le_mul_of_nonneg_left hP_low hγP.le
    have hKX_mul : KX ^ 2 ≤ (a * (γP * c_min)) * (X0 ^ 2 + X1 ^ 2) :=
      hKX_le.trans (mul_le_mul_of_nonneg_right ha2 hX_nn)
    have hI_mul : (9 / (8 * s_r ^ 3)) * I_w2 ≤ (a * (3 / (4 * s_r ^ 2))) * I_w2 :=
      mul_le_mul_of_nonneg_right ha1 hI_w2
    have hdist : a * V_val = (a * (3 / (4 * s_r ^ 2))) * I_w2 +
        (a * (1 / 2)) * I_wx2 + a * (γP * XPX) := by dsimp [V_val]; ring
    have ha_wx : 0 ≤ (a * (1 / 2)) * I_wx2 := by positivity
    have ha_X : (a * (γP * c_min)) * (X0 ^ 2 + X1 ^ 2) ≤ a * (γP * XPX) := by
      have hassoc : (a * (γP * c_min)) * (X0 ^ 2 + X1 ^ 2) =
          a * (γP * (c_min * (X0 ^ 2 + X1 ^ 2))) := by ring
      rw [hassoc]; exact mul_le_mul_of_nonneg_left hXPX_mul ha.le
    linarith
  have hb_bound : b * V_val ≤ (3 * α / (4 * s_r ^ 2)) * I_wx2 + μ * (X0 ^ 2 + X1 ^ 2) := by
    have hX_nn : 0 ≤ X0 ^ 2 + X1 ^ 2 := by positivity
    have hV_up : V_val ≤ (7 / 8) * I_wx2 + γP * c_max * (X0 ^ 2 + X1 ^ 2) := by
      dsimp [V_val]
      have hw_coeff : (3 / (4 * s_r ^ 2)) * I_w2 ≤ (3 / 8) * I_wx2 := by
        calc (3 / (4 * s_r ^ 2)) * I_w2
            ≤ (3 / (4 * s_r ^ 2)) * ((s_r ^ 2 / 2) * I_wx2) :=
              mul_le_mul_of_nonneg_left hpoinc (by positivity)
          _ = (3 / 8) * I_wx2 := by field_simp [hs_r.ne']; ring
      have hXPX_up : γP * XPX ≤ γP * (c_max * (X0 ^ 2 + X1 ^ 2)) :=
        mul_le_mul_of_nonneg_left hP_up hγP.le
      linarith
    have hb1 : b * (7 / 8) ≤ 3 * α / (4 * s_r ^ 2) := by
      have h1 : b ≤ 6 * α / (7 * s_r ^ 2) := min_le_left _ _
      calc b * (7 / 8)
          ≤ (6 * α / (7 * s_r ^ 2)) * (7 / 8) :=
            mul_le_mul_of_nonneg_right h1 (by norm_num)
        _ = 3 * α / (4 * s_r ^ 2) := by field_simp [hs_r.ne']; ring
    have hb2 : b * (γP * c_max) ≤ μ := by
      have h1 : b ≤ μ / (γP * c_max) := min_le_right _ _
      exact (le_div_iff₀ (by positivity)).mp h1
    have hV_mul : b * V_val ≤ b * ((7 / 8) * I_wx2 + γP * c_max * (X0 ^ 2 + X1 ^ 2)) :=
      mul_le_mul_of_nonneg_left hV_up hb.le
    have hdist : b * ((7 / 8) * I_wx2 + γP * c_max * (X0 ^ 2 + X1 ^ 2)) =
        (b * (7 / 8)) * I_wx2 + (b * (γP * c_max)) * (X0 ^ 2 + X1 ^ 2) := by ring
    have h1 : (b * (7 / 8)) * I_wx2 ≤ (3 * α / (4 * s_r ^ 2)) * I_wx2 :=
      mul_le_mul_of_nonneg_right hb1 hI_wx2
    have h2 : (b * (γP * c_max)) * (X0 ^ 2 + X1 ^ 2) ≤ μ * (X0 ^ 2 + X1 ^ 2) :=
      mul_le_mul_of_nonneg_right hb2 hX_nn
    linarith
  have hV_deriv_le : (3 / (4 * s_r ^ 2)) * (2 * int_wwt) +
      (1 / 2) * (wx_s ^ 2 * sDot + 2 * int_wxwxt) +
      γP * (-XQX + 2 * XPB * wx_s) ≤ (-b + a * sDot) * V_val := by
    have hsDot_mul : sDot * ((9 / (8 * s_r ^ 3)) * I_w2 + KX ^ 2) ≤ a * sDot * V_val :=
      (mul_le_mul_of_nonneg_left ha_bound hsDot).trans_eq (by ring)
    have hwxx_diss : -(α / 2) * I_wxx2 + (α / 4) * I_wxx2 ≤ 0 := by
      have : 0 ≤ (α / 4) * I_wxx2 := by positivity
      linarith
    have hXSX_sum : (s_r ^ 3 / α) * XSX + (8 * s_r ^ 3 / α) * XSX =
        (9 * s_r ^ 3 / α) * XSX := by ring
    have hXΛ' : μ * (X0 ^ 2 + X1 ^ 2) ≤
        (α / (32 * s_r * wPB) / 2) * XQX - (9 * s_r ^ 3 / α) * XSX := by
      linarith [hXΛ, hΛ_eq]
    have hpiece3' : γP * (-XQX + 2 * XPB * wx_s) ≤
        -(α / (32 * s_r * wPB) / 2) * XQX + (α / 4) * I_wxx2 := hpiece3
    have hcoeff1 : (3 / (4 * s_r ^ 2)) * (2 * int_wwt) = (3 / (2 * s_r ^ 2)) * int_wwt := by ring
    have hsDot_split : sDot * ((9 / (8 * s_r ^ 3)) * I_w2 + (1 / 2) * KX ^ 2) +
        sDot * ((1 / 2) * KX ^ 2) = sDot * ((9 / (8 * s_r ^ 3)) * I_w2 + KX ^ 2) := by ring
    have hrhs_split : (-b + a * sDot) * V_val = -b * V_val + a * sDot * V_val := by ring
    linarith
  have hexp_nn : 0 ≤ Real.exp (-a * s_st) := (Real.exp_pos _).le
  calc ((3 / (4 * s_r ^ 2)) * (2 * int_wwt) +
        (1 / 2) * (wx_s ^ 2 * sDot + 2 * int_wxwxt) +
        γP * (-XQX + 2 * XPB * wx_s)) * Real.exp (-a * s_st) +
        V_val * (-a * sDot * Real.exp (-a * s_st))
      = (((3 / (4 * s_r ^ 2)) * (2 * int_wwt) +
          (1 / 2) * (wx_s ^ 2 * sDot + 2 * int_wxwxt) +
          γP * (-XQX + 2 * XPB * wx_s)) - a * sDot * V_val) * Real.exp (-a * s_st) := by ring
    _ ≤ ((-b + a * sDot) * V_val - a * sDot * V_val) * Real.exp (-a * s_st) :=
        mul_le_mul_of_nonneg_right (sub_le_sub_right hV_deriv_le _) hexp_nn
    _ = -b * (V_val * Real.exp (-a * s_st)) := by ring

private theorem integral_sub_const_sq {s : ℝ} (hs : 0 ≤ s) :
    (∫ x in (0 : ℝ)..s, (x - s) ^ 2) = s ^ 3 / 3 := by
  let G : ℝ → ℝ := fun x ↦ ((x - s) * ((x - s) * (x - s))) / 3
  have hG : ∀ x ∈ Ioo 0 s, HasDerivAt G ((x - s) ^ 2) x := fun x _ ↦ by
    have h1 := (hasDerivAt_id x).sub_const s
    exact ((h1.mul (h1.mul h1)).div_const 3).congr_deriv (by simp; ring)
  have hGc : ContinuousOn G (Icc 0 s) :=
    ((continuousOn_id.sub continuousOn_const).mul
      ((continuousOn_id.sub continuousOn_const).mul
        (continuousOn_id.sub continuousOn_const))).div_const 3
  have hfc : ContinuousOn (fun x ↦ (x - s) ^ 2) (uIcc 0 s) :=
    ContinuousOn.mono
      (fun x _ ↦ ((continuousAt_id.sub continuousAt_const).pow 2).continuousWithinAt)
      Set.Subset.rfl
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hGc hG
    hfc.intervalIntegrable
  dsimp [G] at hftc
  have halg : (s - s) * ((s - s) * (s - s)) / 3 - (0 - s) * ((0 - s) * (0 - s)) / 3 =
      s ^ 3 / 3 := by ring
  exact hftc.trans halg

/-- Mixed spatial-temporal regularity $w_{tx} = w_{xt}$ and joint continuity of $w_{xt}$ on
$\{(x, t) : t > 0,\, 0 \le x \le s(t)\}$ derived directly from the heat equation
$T_t = \alpha T_{xx}$ and mixed partial continuity in `ClassicalStefanSol`. -/
theorem ClosedLoopStefanSol.hasBacksteppingMixedRegularity {p : StefanSecondOrderParams}
    {cfg : StefanInitialConfig} {s_r c₁ c₂ : ℝ}
    (sol : ClosedLoopStefanSol p cfg s_r c₁ c₂) :
    HasBacksteppingMixedRegularity p s_r c₁ c₂ sol.T sol.Tx sol.Txx sol.Txt sol.s sol.sDot := by
  let cl := sol.toClassical
  have hα : p.α ≠ 0 := p.hα.ne'
  have hε : p.ε ≠ 0 := p.hε.ne'
  have hβ : p.β ≠ 0 := p.hβ.ne'
  have hs_pos_all : ∀ r ≥ 0, 0 < sol.s r := fun r hr ↦ sol.hs_eq ▸ cl.hs_pos r hr
  have hs_deriv_all : ∀ r > 0, HasDerivAt sol.s (sol.sDot r) r := fun r hr ↦ by
    have hd := cl.hs_deriv r hr
    rwa [sol.hs_eq, sol.hsDot_eq] at hd
  have hT_cont_s : ContinuousOn (Function.uncurry sol.T)
      {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.1 ∈ Icc 0 (sol.s q.2)} := by
    convert cl.hT_cont
    · dsimp [cl]; rw [sol.hT_eq]
    · dsimp [cl]; rw [sol.hs_eq]
  have hTx_cont_s : ContinuousOn (Function.uncurry sol.Tx)
      {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.1 ∈ Icc 0 (sol.s q.2)} := by
    convert cl.hTx_cont
    · dsimp [cl]; rw [sol.hTx_eq]
    · dsimp [cl]; rw [sol.hs_eq]
  have hTxx_cont_s : ContinuousOn (Function.uncurry sol.Txx)
      {q : ℝ × ℝ | 0 < q.2 ∧ q.1 ∈ Icc 0 (sol.s q.2)} := by
    convert cl.hTxx_cont
    · dsimp [cl]; rw [sol.hTxx_eq]
    · dsimp [cl]; rw [sol.hs_eq]
  have hTt_cont_s : ContinuousOn (Function.uncurry sol.Tt)
      {q : ℝ × ℝ | 0 < q.2 ∧ q.1 ∈ Icc 0 (sol.s q.2)} := by
    convert cl.hTt_cont
    · dsimp [cl]; rw [sol.hTt_eq]
    · dsimp [cl]; rw [sol.hs_eq]
  have hTxt_cont_s : ContinuousOn (Function.uncurry sol.Txt)
      {q : ℝ × ℝ | 0 < q.2 ∧ q.1 ∈ Icc 0 (sol.s q.2)} := by
    convert cl.hTxt_cont
    · dsimp [cl]; rw [sol.hTxt_eq]
    · dsimp [cl]; rw [sol.hs_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro t ht x hx
    have hx' : x ∈ Ioo 0 (cl.s t) := by rwa [sol.hs_eq]
    have hTt_dx : HasDerivAt (fun y ↦ sol.Tt y t) (sol.Txt x t) x := by
      have hd := cl.hTt_dx t ht x hx'
      rwa [sol.hTt_eq, sol.hTxt_eq] at hd
    have hT_dx : HasDerivAt (fun y ↦ sol.T y t) (sol.Tx x t) x := by
      have hd := (cl.hT_dx_Icc t ht.le x (Ioo_subset_Icc_self hx')).hasDerivAt
        (Icc_mem_nhds hx'.1 hx'.2)
      rwa [sol.hT_eq, sol.hTx_eq] at hd
    have hsub_dx : HasDerivAt (fun y ↦ y - sol.s t) 1 x :=
      (hasDerivAt_id x).sub_const (sol.s t)
    set KAX : ℝ := gainVec2 p c₁ c₂ ⬝ᵥ (plantMat2 p *ᵥ refErrorState s_r sol.s sol.sDot t)
    set KX : ℝ := gainVec2 p c₁ c₂ ⬝ᵥ refErrorState s_r sol.s sol.sDot t
    have hd_rhs := ((hTt_dx.add
      (((hT_dx.sub_const p.T_m).const_mul (c₂ / p.α)).const_mul p.α)).sub
      (hsub_dx.mul_const KAX)).add_const (sol.sDot t * KX)
    refine (hd_rhs.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      have hy' : y ∈ Ioo 0 (cl.s t) := by rwa [sol.hs_eq]
      have hpde := cl.hpde t ht y hy'
      rw [sol.hTt_eq, sol.hTxx_eq] at hpde
      rw [bkstStateDt_def, bkstStateDxx_def, refErrorTemp_def]
      dsimp [KAX, KX]
      rw [mul_add, ← hpde]
    · rw [bkstStateDxt_def]
      dsimp [KAX, KX]
      simp only [gainVec2_def, inputVec2_def, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      set v0 := (plantMat2 p *ᵥ refErrorState s_r sol.s sol.sDot t) 0
      set v1 := (plantMat2 p *ᵥ refErrorState s_r sol.s sol.sDot t) 1
      field_simp [hα, hε, hβ]; ring
  · intro t ht x hx
    have hx' : x ∈ Ioo 0 (cl.s t) := by rwa [sol.hs_eq]
    have hTx_dt : HasDerivAt (fun r ↦ sol.Tx x r) (sol.Txt x t) t := by
      have hd := cl.hTx_dt t ht x hx'
      rwa [sol.hTx_eq, sol.hTxt_eq] at hd
    have hKX_dt : HasDerivAt (fun r ↦ gainVec2 p c₁ c₂ ⬝ᵥ refErrorState s_r sol.s sol.sDot r)
        (gainVec2 p c₁ c₂ ⬝ᵥ (plantMat2 p *ᵥ refErrorState s_r sol.s sol.sDot t +
          sol.Tx (sol.s t) t • inputVec2 p)) t := by
      have h0 : HasDerivAt (fun r ↦ refErrorState s_r sol.s sol.sDot r 0)
          ((plantMat2 p *ᵥ refErrorState s_r sol.s sol.sDot t +
            sol.Tx (sol.s t) t • inputVec2 p) 0) t := by
        simpa [refErrorState_def, plantMat2_def, inputVec2_def] using
          (hs_deriv_all t ht).sub_const s_r
      have h1 : HasDerivAt (fun r ↦ refErrorState s_r sol.s sol.sDot r 1)
          ((plantMat2 p *ᵥ refErrorState s_r sol.s sol.sDot t +
            sol.Tx (sol.s t) t • inputVec2 p) 1) t := by
        have hode := cl.hode t ht
        rw [sol.hsDDot_eq, sol.hsDot_eq, sol.hTx_eq, sol.hs_eq] at hode
        have hd := cl.hsDot_deriv t ht
        rw [sol.hsDot_eq, sol.hsDDot_eq] at hd
        refine hd.congr_deriv ?_
        simp only [plantMat2_def, inputVec2_def, refErrorState_def, Pi.add_apply, Pi.smul_apply,
          mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
        have h1' : p.ε * (sol.sDDot t - (0 * (sol.s t - s_r) + (-p.ε⁻¹) * sol.sDot t +
            sol.Tx (sol.s t) t * (-p.ε⁻¹ * p.β))) = 0 := by
          calc p.ε * (sol.sDDot t - (0 * (sol.s t - s_r) + (-p.ε⁻¹) * sol.sDot t +
                sol.Tx (sol.s t) t * (-p.ε⁻¹ * p.β)))
              = (p.ε * sol.sDDot t + sol.sDot t + p.β * sol.Tx (sol.s t) t) -
                  (1 - p.ε * p.ε⁻¹) * (sol.sDot t + p.β * sol.Tx (sol.s t) t) := by ring
            _ = 0 := by rw [hode, mul_inv_cancel₀ hε]; ring
        exact sub_eq_zero.mp ((mul_eq_zero.mp h1').resolve_left hε)
      have hfun : (fun r ↦ gainVec2 p c₁ c₂ ⬝ᵥ refErrorState s_r sol.s sol.sDot r) =
          fun r ↦ gainVec2 p c₁ c₂ 0 * refErrorState s_r sol.s sol.sDot r 0 +
            gainVec2 p c₁ c₂ 1 * refErrorState s_r sol.s sol.sDot r 1 := by
        ext r; simp [dotProduct, Fin.sum_univ_two]
      rw [hfun]
      refine ((h0.const_mul (gainVec2 p c₁ c₂ 0)).add
        (h1.const_mul (gainVec2 p c₁ c₂ 1))).congr_deriv ?_
      simp [dotProduct, Fin.sum_univ_two]
    have hev : ∀ᶠ r in 𝓝 t, x < sol.s r ∧ 0 < r :=
      ((hs_deriv_all t ht).continuousAt.eventually (Ioi_mem_nhds hx.2)).and
        (eventually_gt_nhds ht)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
    let t₁ : ℝ := t - δ / 2
    let t₂ : ℝ := t + δ / 2
    have ht₁ : t₁ < t := by dsimp [t₁]; linarith
    have ht₂ : t < t₂ := by dsimp [t₂]; linarith
    have hIcc_prop : ∀ r ∈ Icc t₁ t₂, x < sol.s r ∧ 0 < r := fun r hr ↦ by
      apply hδ
      rw [Real.dist_eq, abs_lt]
      dsimp [t₁, t₂] at hr
      constructor <;> linarith [hr.1, hr.2]
    have hs_cont_Icc : ContinuousOn sol.s (Icc t₁ t₂) := fun r hr ↦
      (hs_deriv_all r (hIcc_prop r hr).2).continuousAt.continuousWithinAt
    have hsub_dom1 : {q : ℝ × ℝ | q.2 ∈ Icc t₁ t₂ ∧ q.1 ∈ Icc x (sol.s q.2)} ⊆
        {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.1 ∈ Icc 0 (sol.s q.2)} := fun q hq ↦
      ⟨(hIcc_prop q.2 hq.1).2.le, hx.1.le.trans hq.2.1, hq.2.2⟩
    have hsub_dom2 : {q : ℝ × ℝ | q.2 ∈ Icc t₁ t₂ ∧ q.1 ∈ Icc x (sol.s q.2)} ⊆
        {q : ℝ × ℝ | 0 < q.2 ∧ q.1 ∈ Icc 0 (sol.s q.2)} := fun q hq ↦
      ⟨(hIcc_prop q.2 hq.1).2, hx.1.le.trans hq.2.1, hq.2.2⟩
    have hd_int := hasDerivAt_integral_upper_moving
      (F := fun y r ↦ refErrorTemp p sol.T y r) (Ft := fun y r ↦ sol.Tt y r)
      ht₁ ht₂ hs_cont_Icc (fun r hr ↦ (hIcc_prop r hr).1)
      ((hT_cont_s.mono hsub_dom1).sub continuousOn_const)
      (hTt_cont_s.mono hsub_dom2)
      (fun y r hr hy ↦ by
        have hr_pos : 0 < r := (hIcc_prop r (Ioo_subset_Icc_self hr)).2
        have hy' : y ∈ Ioo 0 (cl.s r) := by
          rw [sol.hs_eq]; exact ⟨hx.1.trans hy.1, hy.2⟩
        have hdt := cl.hT_dt r hr_pos y hy'
        rw [sol.hT_eq, sol.hTt_eq] at hdt
        have hfun : (fun τ ↦ refErrorTemp p sol.T y τ) = fun τ ↦ sol.T y τ - p.T_m :=
          funext fun τ ↦ refErrorTemp_def p sol.T y τ
        rw [hfun]
        exact hdt.sub_const p.T_m)
      (hs_deriv_all t ht)
    have hFs : refErrorTemp p sol.T (sol.s t) t = 0 := by
      rw [refErrorTemp_def]
      have hbc := cl.hbc_right t ht.le
      rw [sol.hT_eq, sol.hs_eq] at hbc
      linarith
    have hftc : (∫ y in x..(sol.s t), sol.Tt y t) =
        p.α * (sol.Tx (sol.s t) t - sol.Tx x t) := by
      have h_ae : ∀ᵐ y ∂volume, y ∈ uIoc x (sol.s t) → sol.Tt y t = p.α * sol.Txx y t := by
        filter_upwards [ae_iff.2 (show volume {y : ℝ | ¬ y ≠ sol.s t} = 0 by simp)] with y hne hy
        rw [uIoc_of_le hx.2.le] at hy
        have hy' : y ∈ Ioo 0 (cl.s t) := by
          rw [sol.hs_eq]; exact ⟨hx.1.trans hy.1, lt_of_le_of_ne hy.2 hne⟩
        have hp := cl.hpde t ht y hy'
        rwa [sol.hTt_eq, sol.hTxx_eq] at hp
      rw [intervalIntegral.integral_congr_ae h_ae, intervalIntegral.integral_const_mul]
      have hTx_c : ContinuousOn (fun y ↦ sol.Tx y t) (Icc x (sol.s t)) :=
        hTx_cont_s.comp (continuousOn_id.prodMk continuousOn_const)
          fun _ hy ↦ ⟨ht.le, hx.1.le.trans hy.1, hy.2⟩
      have hTxx_c : ContinuousOn (fun y ↦ sol.Txx y t) (uIcc x (sol.s t)) := by
        rw [uIcc_of_le hx.2.le]
        exact hTxx_cont_s.comp (continuousOn_id.prodMk continuousOn_const)
          fun _ hy ↦ ⟨ht, hx.1.le.trans hy.1, hy.2⟩
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2.le hTx_c
        (fun y hy ↦ by
          have hy' : y ∈ Ioo 0 (cl.s t) := by
            rw [sol.hs_eq]; exact ⟨hx.1.trans hy.1, hy.2⟩
          have hd := cl.hTx_dx t ht y hy'
          rwa [sol.hTx_eq, sol.hTxx_eq] at hd)
        hTxx_c.intervalIntegrable]
    have hfun : (fun r ↦ bkstStateDx p s_r c₁ c₂ sol.T sol.Tx sol.s sol.sDot x r) =
        fun r ↦ sol.Tx x r - (c₂ / p.α) * (∫ y in x..(sol.s r), refErrorTemp p sol.T y r) -
          (gainVec2 p c₁ c₂ ⬝ᵥ refErrorState s_r sol.s sol.sDot r) :=
      funext fun r ↦ bkstStateDx_def p s_r c₁ c₂ sol.T sol.Tx sol.s sol.sDot x r
    rw [hfun]
    refine ((hTx_dt.sub (hd_int.const_mul (c₂ / p.α))).sub hKX_dt).congr_deriv ?_
    rw [hFs, zero_mul, zero_add, hftc, bkstStateDxt_def]
    field_simp [hα]
  · let D := {q : ℝ × ℝ | 0 < q.2 ∧ q.1 ∈ Icc 0 (sol.s q.2)}
    have hD0 : D ⊆ {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.1 ∈ Icc 0 (sol.s q.2)} :=
      fun q hq ↦ ⟨hq.1.le, hq.2⟩
    have hs_cont_pos : ContinuousOn sol.s (Ioi 0) := fun r hr ↦
      (hs_deriv_all r hr).continuousAt.continuousWithinAt
    have hv_cont_pos : ContinuousOn sol.sDot (Ioi 0) := fun r hr ↦ by
      have hd := cl.hsDot_deriv r hr
      rw [sol.hsDot_eq, sol.hsDDot_eq] at hd
      exact hd.continuousAt.continuousWithinAt
    have hs_D : ContinuousOn (fun q : ℝ × ℝ ↦ sol.s q.2) D :=
      hs_cont_pos.comp continuousOn_snd fun _ hq ↦ hq.1
    have hv_D : ContinuousOn (fun q : ℝ × ℝ ↦ sol.sDot q.2) D :=
      hv_cont_pos.comp continuousOn_snd fun _ hq ↦ hq.1
    have hTx_s : ContinuousOn (fun q : ℝ × ℝ ↦ sol.Tx (sol.s q.2) q.2) D :=
      hTx_cont_s.comp (hs_D.prodMk continuousOn_snd) fun q hq ↦
        ⟨hq.1.le, (hs_pos_all q.2 hq.1.le).le, le_rfl⟩
    have hfun : Function.uncurry (bkstStateDxt p s_r c₁ c₂ sol.Tx sol.Txt sol.s sol.sDot) =
        fun q ↦ sol.Txt q.1 q.2 - c₂ * (sol.Tx (sol.s q.2) q.2 - sol.Tx q.1 q.2) -
          ((c₁ / p.β) * sol.sDot q.2 +
            (p.ε * c₂ / p.β) * (-p.ε⁻¹ * sol.sDot q.2 +
              sol.Tx (sol.s q.2) q.2 * (-p.ε⁻¹ * p.β))) := by
      ext ⟨x, r⟩
      dsimp [Function.uncurry]
      rw [bkstStateDxt_def]
      simp only [gainVec2_def, plantMat2_def, inputVec2_def, refErrorState_def,
        Pi.add_apply, Pi.smul_apply, mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      ring
    rw [hfun]
    exact (hTxt_cont_s.sub (continuousOn_const.mul (hTx_s.sub (hTx_cont_s.mono hD0)))).sub
      ((continuousOn_const.mul hv_D).add (continuousOn_const.mul
        ((continuousOn_const.mul hv_D).add (hTx_s.mul continuousOn_const))))

/-- **Lyapunov differential inequality (`Stability_1.tex`, Eqs. (44), (52)–(53))**:
Under Assumptions 1–3 and the stability gain condition `IsStableGainSecondOrder`, there exist
explicit constants $a > 0$, $b > 0$, and $\kappa_2 > 0$ such that the exponentially weighted
Lyapunov functional $W(t) = V(t) e^{-a s(t)}$ is continuous on $[0, \infty)$ and satisfies
$\dot{W}(t) \le -b W(t)$ for all $t > 0$. -/
theorem ClosedLoopStefanSol.lyapFuncW_hasDerivAt_le {p : StefanSecondOrderParams}
    {cfg : StefanInitialConfig} {s_r c₁ c₂ : ℝ}
    (hinit : IsAdmissibleStefanInitial p cfg) (hv₀ : IsNonnegInitialVelocity cfg)
    (hset : IsValidSetpointSecondOrder p cfg s_r)
    (hstab : IsStableGainSecondOrder p cfg s_r c₁ c₂)
    (sol : ClosedLoopStefanSol p cfg s_r c₁ c₂) :
    ∃ κ₂ a b : ℝ, 0 < κ₂ ∧ 0 < a ∧ 0 < b ∧
      ContinuousOn (lyapFuncW p s_r c₁ c₂ κ₂ a sol.T sol.Tx sol.s sol.sDot) (Ici 0) ∧
      ∀ t > 0, ∃ W' : ℝ,
        HasDerivAt (lyapFuncW p s_r c₁ c₂ κ₂ a sol.T sol.Tx sol.s sol.sDot) W' t ∧
        W' ≤ -b * lyapFuncW p s_r c₁ c₂ κ₂ a sol.T sol.Tx sol.s sol.sDot t := by
  have hreg := sol.hasBacksteppingMixedRegularity
  have hs_r_pos : 0 < s_r :=
    lt_of_lt_of_le (lt_of_lt_of_le hinit.1 (setpointLowerBoundSecondOrder_ge_s₀ hinit hv₀)) hset.le
  obtain ⟨_, _, hsDot_ge, hs_bounds⟩ := sol.safety_and_positivity hinit hv₀ hstab.1
  obtain ⟨κ₂, μ, hκ₂_pos, hμ_pos, hΛ_pos⟩ := exists_kappa2_lyapMatLambda_posDef hs_r_pos hstab
  obtain ⟨c_min, c_max, hc_min_pos, hc_le, hP_bd⟩ :=
    lyapMatP_quadratic_bounds p hstab.1.1 (lt_of_lt_of_le hstab.1.1 hstab.1.2.1).le hκ₂_pos
  have hc_max_pos : 0 < c_max := hc_min_pos.trans_le hc_le
  have hα := p.hα
  have hε := p.hε
  have hβ := p.hβ
  have hc₁_pos := hstab.1.1
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁_pos hstab.1.2.1
  have hwPB_pos : 0 < lyapWeightPB p c₁ c₂ κ₂ := by
    rw [lyapWeightPB_def, lyapParamD1_def, lyapParamD2_def]
    positivity
  set γP : ℝ := p.α / (32 * s_r * lyapWeightPB p c₁ c₂ κ₂)
  have hγP_pos : 0 < γP := by dsimp [γP]; positivity
  let K := gainVec2 p c₁ c₂
  set a : ℝ := max (3 / (2 * s_r)) ((K 0 ^ 2 + K 1 ^ 2) / (γP * c_min))
  have ha_pos : 0 < a := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set b : ℝ := min (6 * p.α / (7 * s_r ^ 2)) (μ / (γP * c_max))
  have hb_pos : 0 < b := lt_min (by positivity) (by positivity)
  let cl := sol.toClassical
  have hs_pos_all : ∀ t ≥ 0, 0 < sol.s t := fun t ht ↦ sol.hs_eq ▸ cl.hs_pos t ht
  have hs_deriv_all : ∀ t > 0, HasDerivAt sol.s (sol.sDot t) t := fun t ht ↦ by
    have hd := cl.hs_deriv t ht
    rwa [sol.hs_eq, sol.hsDot_eq] at hd
  have hT_cont_s : ContinuousOn (Function.uncurry sol.T)
      {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.1 ∈ Icc 0 (sol.s q.2)} := by
    convert cl.hT_cont
    · dsimp [cl]; rw [sol.hT_eq]
    · dsimp [cl]; rw [sol.hs_eq]
  have hTx_cont_s : ContinuousOn (Function.uncurry sol.Tx)
      {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.1 ∈ Icc 0 (sol.s q.2)} := by
    convert cl.hTx_cont
    · dsimp [cl]; rw [sol.hTx_eq]
    · dsimp [cl]; rw [sol.hs_eq]
  have hTxx_cont_s : ContinuousOn (Function.uncurry sol.Txx)
      {q : ℝ × ℝ | 0 < q.2 ∧ q.1 ∈ Icc 0 (sol.s q.2)} := by
    convert cl.hTxx_cont
    · dsimp [cl]; rw [sol.hTxx_eq]
    · dsimp [cl]; rw [sol.hs_eq]
  have hs_cont_all : ContinuousOn sol.s (Ici 0) := fun t ht ↦ by
    have hd := cl.hs_deriv_Ici t ht
    rw [sol.hs_eq, sol.hsDot_eq] at hd
    exact hd.continuousWithinAt
  have hsDot_cont_all : ContinuousOn sol.sDot (Ici 0) := fun t ht ↦ by
    have hd := cl.hsDot_deriv_Ici t ht
    rw [sol.hsDot_eq, sol.hsDDot_eq] at hd
    exact hd.continuousWithinAt
  let w := bkstState p s_r c₁ c₂ sol.T sol.s sol.sDot
  let wx := bkstStateDx p s_r c₁ c₂ sol.T sol.Tx sol.s sol.sDot
  let wxx := bkstStateDxx p c₂ sol.T sol.Txx
  let wt := bkstStateDt p s_r c₁ c₂ sol.T sol.Txx sol.s sol.sDot
  let wxt := bkstStateDxt p s_r c₁ c₂ sol.Tx sol.Txt sol.s sol.sDot
  -- Joint continuity of w and wx on {0 ≤ t ∧ x ∈ [0, s(t)]}
  have hw_wx_joint : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ →
      ContinuousOn (Function.uncurry w)
        {q : ℝ × ℝ | q.2 ∈ Icc t₁ t₂ ∧ q.1 ∈ Icc 0 (sol.s q.2)} ∧
      ContinuousOn (Function.uncurry wx)
        {q : ℝ × ℝ | q.2 ∈ Icc t₁ t₂ ∧ q.1 ∈ Icc 0 (sol.s q.2)} := by
    intro t₁ t₂ ht₁ ht₁₂
    let D := {q : ℝ × ℝ | q.2 ∈ Icc t₁ t₂ ∧ q.1 ∈ Icc 0 (sol.s q.2)}
    have hD1 : D ⊆ {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.1 ∈ Icc 0 (sol.s q.2)} :=
      fun q hq ↦ ⟨ht₁.trans hq.1.1, hq.2⟩
    have hu_cont : ContinuousOn (Function.uncurry (refErrorTemp p sol.T)) D :=
      (hT_cont_s.mono hD1).sub continuousOn_const
    have hxu_cont : ContinuousOn (Function.uncurry fun x r ↦ x * refErrorTemp p sol.T x r) D :=
      continuousOn_fst.mul hu_cont
    have hIu := (continuousOn_moving_upper_integral ht₁₂
      (hs_cont_all.mono fun _ hr ↦ ht₁.trans hr.1)
      (fun r hr ↦ hs_pos_all r (ht₁.trans hr.1)) hu_cont).2
    have hIyu := (continuousOn_moving_upper_integral ht₁₂
      (hs_cont_all.mono fun _ hr ↦ ht₁.trans hr.1)
      (fun r hr ↦ hs_pos_all r (ht₁.trans hr.1)) hxu_cont).2
    have hsplit : ∀ q ∈ D,
        (∫ y in q.1..(sol.s q.2), bkstKernel p c₂ (q.1 - y) * refErrorTemp p sol.T y q.2) =
        (c₂ / p.α) * (q.1 * (∫ y in q.1..(sol.s q.2), refErrorTemp p sol.T y q.2) -
          ∫ y in q.1..(sol.s q.2), y * refErrorTemp p sol.T y q.2) := by
      rintro ⟨x, r⟩ ⟨hr, hx⟩
      have hsub := uIcc_subset_Icc hx ⟨(hs_pos_all r (ht₁.trans hr.1)).le, le_rfl⟩
      have hu_sl : ContinuousOn (fun y ↦ refErrorTemp p sol.T y r) (Icc 0 (sol.s r)) :=
        hu_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ hy ↦ ⟨hr, hy⟩
      have hfun : (fun y ↦ bkstKernel p c₂ (x - y) * refErrorTemp p sol.T y r) =
          fun y ↦ (c₂ / p.α) * (x * refErrorTemp p sol.T y r - y * refErrorTemp p sol.T y r) := by
        ext y; rw [bkstKernel_def]; ring
      have hInt1 : IntervalIntegrable (fun y ↦ x * refErrorTemp p sol.T y r) volume x (sol.s r) :=
        ((hu_sl.mono hsub).intervalIntegrable).const_mul x
      have hInt2 : IntervalIntegrable (fun y ↦ y * refErrorTemp p sol.T y r) volume x (sol.s r) :=
        ((continuousOn_id.mul hu_sl).mono hsub).intervalIntegrable
      rw [hfun, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub hInt1 hInt2,
        intervalIntegral.integral_const_mul]
    have hIker : ContinuousOn
        (fun q : ℝ × ℝ ↦ ∫ y in q.1..(sol.s q.2),
          bkstKernel p c₂ (q.1 - y) * refErrorTemp p sol.T y q.2) D :=
      (continuousOn_const.mul ((continuousOn_fst.mul hIu).sub hIyu)).congr hsplit
    have hs_sub0 : ContinuousOn sol.s (Icc t₁ t₂) :=
      hs_cont_all.mono fun _ hr ↦ ht₁.trans hr.1
    have hv_sub0 : ContinuousOn sol.sDot (Icc t₁ t₂) :=
      hsDot_cont_all.mono fun _ hr ↦ ht₁.trans hr.1
    have hX_cont : ContinuousOn
        (fun r ↦ gainVec2 p c₁ c₂ ⬝ᵥ refErrorState s_r sol.s sol.sDot r) (Icc t₁ t₂) := by
      simp only [gainVec2_def, refErrorState_def, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact (continuousOn_const.mul (hs_sub0.sub continuousOn_const)).add
        (continuousOn_const.mul hv_sub0)
    have hphi_cont : ContinuousOn
        (fun q : ℝ × ℝ ↦ bkstPhi p c₁ c₂ (q.1 - sol.s q.2) ⬝ᵥ
          refErrorState s_r sol.s sol.sDot q.2) D := by
      have hfun : (fun q : ℝ × ℝ ↦ bkstPhi p c₁ c₂ (q.1 - sol.s q.2) ⬝ᵥ
            refErrorState s_r sol.s sol.sDot q.2) =
          fun q ↦ (q.1 - sol.s q.2) *
            (gainVec2 p c₁ c₂ ⬝ᵥ refErrorState s_r sol.s sol.sDot q.2) := by
        ext ⟨x, r⟩; simp [bkstPhi_def, dotProduct, Fin.sum_univ_two]; ring
      rw [hfun]
      have hs_D : ContinuousOn (fun q : ℝ × ℝ ↦ sol.s q.2) D :=
        hs_sub0.comp continuousOn_snd fun _ hq ↦ hq.1
      have hX_D : ContinuousOn
          (fun q : ℝ × ℝ ↦ gainVec2 p c₁ c₂ ⬝ᵥ refErrorState s_r sol.s sol.sDot q.2) D :=
        hX_cont.comp continuousOn_snd fun _ hq ↦ hq.1
      exact (continuousOn_fst.sub hs_D).mul hX_D
    refine ⟨(hu_cont.sub hIker).sub hphi_cont, ?_⟩
    exact ((hTx_cont_s.mono hD1).sub (continuousOn_const.mul hIu)).sub
      (hX_cont.comp continuousOn_snd fun _ hq ↦ hq.1)
  have hwt_joint : ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ ≤ t₂ →
      ContinuousOn (Function.uncurry wt)
        {q : ℝ × ℝ | q.2 ∈ Icc t₁ t₂ ∧ q.1 ∈ Icc 0 (sol.s q.2)} := by
    intro t₁ t₂ ht₁ ht₁₂
    let D := {q : ℝ × ℝ | q.2 ∈ Icc t₁ t₂ ∧ q.1 ∈ Icc 0 (sol.s q.2)}
    have hD0 : D ⊆ {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.1 ∈ Icc 0 (sol.s q.2)} :=
      fun q hq ↦ ⟨(ht₁.trans_le hq.1.1).le, hq.2⟩
    have hDpos : D ⊆ {q : ℝ × ℝ | 0 < q.2 ∧ q.1 ∈ Icc 0 (sol.s q.2)} :=
      fun q hq ↦ ⟨ht₁.trans_le hq.1.1, hq.2⟩
    have hs_sub : ContinuousOn sol.s (Icc t₁ t₂) :=
      hs_cont_all.mono fun _ hr ↦ (ht₁.trans_le hr.1).le
    have hv_sub : ContinuousOn sol.sDot (Icc t₁ t₂) :=
      hsDot_cont_all.mono fun _ hr ↦ (ht₁.trans_le hr.1).le
    have hwxx_c : ContinuousOn (Function.uncurry wxx) D :=
      (hTxx_cont_s.mono hDpos).add
        (continuousOn_const.mul ((hT_cont_s.mono hD0).sub continuousOn_const))
    have hKX_c : ContinuousOn
        (fun r ↦ gainVec2 p c₁ c₂ ⬝ᵥ refErrorState s_r sol.s sol.sDot r) (Icc t₁ t₂) := by
      simp only [gainVec2_def, refErrorState_def, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact (continuousOn_const.mul (hs_sub.sub continuousOn_const)).add
        (continuousOn_const.mul hv_sub)
    have hKAX_c : ContinuousOn
        (fun r ↦ gainVec2 p c₁ c₂ ⬝ᵥ (plantMat2 p *ᵥ refErrorState s_r sol.s sol.sDot r))
        (Icc t₁ t₂) := by
      simp only [gainVec2_def, plantMat2_def, refErrorState_def, mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, zero_mul, one_mul, zero_add]
      exact (continuousOn_const.mul hv_sub).add
        (continuousOn_const.mul (continuousOn_const.mul hv_sub))
    have hsub_s : ContinuousOn (fun q : ℝ × ℝ ↦ q.1 - sol.s q.2) D :=
      continuousOn_fst.sub (hs_sub.comp continuousOn_snd fun _ hq ↦ hq.1)
    have hKAX_D : ContinuousOn
        (fun q : ℝ × ℝ ↦ gainVec2 p c₁ c₂ ⬝ᵥ
          (plantMat2 p *ᵥ refErrorState s_r sol.s sol.sDot q.2)) D :=
      hKAX_c.comp continuousOn_snd fun _ hq ↦ hq.1
    have hv_D : ContinuousOn (fun q : ℝ × ℝ ↦ sol.sDot q.2) D :=
      hv_sub.comp continuousOn_snd fun _ hq ↦ hq.1
    have hKX_D : ContinuousOn
        (fun q : ℝ × ℝ ↦ gainVec2 p c₁ c₂ ⬝ᵥ refErrorState s_r sol.s sol.sDot q.2) D :=
      hKX_c.comp continuousOn_snd fun _ hq ↦ hq.1
    exact ((continuousOn_const.mul hwxx_c).sub (hsub_s.mul hKAX_D)).add (hv_D.mul hKX_D)
  -- Continuity of W on [0, ∞)
  have hW_cont : ContinuousOn (lyapFuncW p s_r c₁ c₂ κ₂ a sol.T sol.Tx sol.s sol.sDot) (Ici 0) := by
    intro t₀ ht₀
    have ht₀' : 0 ≤ t₀ := ht₀
    let t₂ : ℝ := t₀ + 1
    have ht₂_nn : (0 : ℝ) ≤ t₂ := by dsimp [t₂]; linarith
    obtain ⟨hw_c, hwx_c⟩ := hw_wx_joint 0 t₂ le_rfl ht₂_nn
    have hs_Icc : ContinuousOn sol.s (Icc 0 t₂) := hs_cont_all.mono fun _ hr ↦ hr.1
    have hv_Icc : ContinuousOn sol.sDot (Icc 0 t₂) := hsDot_cont_all.mono fun _ hr ↦ hr.1
    have hw2_c : ContinuousOn (Function.uncurry fun x r ↦ w x r ^ 2)
        {q : ℝ × ℝ | q.2 ∈ Icc 0 t₂ ∧ q.1 ∈ Icc 0 (sol.s q.2)} :=
      fun q hq ↦ (hw_c q hq).pow 2
    have hwx2_c : ContinuousOn (Function.uncurry fun x r ↦ wx x r ^ 2)
        {q : ℝ × ℝ | q.2 ∈ Icc 0 t₂ ∧ q.1 ∈ Icc 0 (sol.s q.2)} :=
      fun q hq ↦ (hwx_c q hq).pow 2
    have hI1 := (continuousOn_moving_upper_integral ht₂_nn hs_Icc
      (fun r hr ↦ hs_pos_all r hr.1) hw2_c).1
    have hI2 := (continuousOn_moving_upper_integral ht₂_nn hs_Icc
      (fun r hr ↦ hs_pos_all r hr.1) hwx2_c).1
    have hX_c : ContinuousOn (fun r ↦ refErrorState s_r sol.s sol.sDot r ⬝ᵥ
        (lyapMatP p c₁ c₂ κ₂ *ᵥ refErrorState s_r sol.s sol.sDot r)) (Icc 0 t₂) := by
      simp only [refErrorState_def, lyapMatP_def, mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hs0 : ContinuousOn (fun r ↦ sol.s r - s_r) (Icc 0 t₂) := hs_Icc.sub continuousOn_const
      exact (hs0.mul ((continuousOn_const.mul hs0).add (continuousOn_const.mul hv_Icc))).add
        (hv_Icc.mul ((continuousOn_const.mul hs0).add (continuousOn_const.mul hv_Icc)))
    have hV_c : ContinuousOn (lyapFuncV p s_r c₁ c₂ κ₂ sol.T sol.Tx sol.s sol.sDot) (Icc 0 t₂) :=
      ((continuousOn_const.mul hI1).add (continuousOn_const.mul hI2)).add
        (continuousOn_const.mul hX_c)
    have hexp_c : ContinuousOn (fun r ↦ Real.exp (-a * sol.s r)) (Icc 0 t₂) :=
      Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hs_Icc)
    have hW_Icc : ContinuousOn (lyapFuncW p s_r c₁ c₂ κ₂ a sol.T sol.Tx sol.s sol.sDot)
        (Icc 0 t₂) :=
      hV_c.mul hexp_c
    have ht₀_lt : t₀ < t₂ := by dsimp [t₂]; linarith
    have hmem : Icc 0 t₂ ∈ 𝓝[Ici (0 : ℝ)] t₀ := by
      rcases eq_or_lt_of_le ht₀' with rfl | ht₀_pos
      · exact Icc_mem_nhdsGE ht₀_lt
      · exact mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht₀_pos ht₀_lt)
    exact (hW_Icc t₀ ⟨ht₀', ht₀_lt.le⟩).mono_of_mem_nhdsWithin hmem
  refine ⟨κ₂, a, b, hκ₂_pos, ha_pos, hb_pos, hW_cont, ?_⟩
  -- Pointwise differential inequality W'(t) ≤ -b W(t) for t > 0
  intro t ht
  have hst_pos : 0 < sol.s t := hs_pos_all t ht.le
  have hst_bounds := hs_bounds t ht.le
  have hsDot_t : 0 ≤ sol.sDot t := hsDot_ge t ht.le
  have hws_all : ∀ r ≥ 0, w (sol.s r) r = 0 := fun r hr ↦ by
    refine bkstState_at_interface p s_r c₁ c₂ sol.T sol.s sol.sDot ?_
    have hbc := cl.hbc_right r hr
    rwa [sol.hT_eq, sol.hs_eq] at hbc
  have hws : w (sol.s t) t = 0 := hws_all t ht.le
  have hwx0 : wx 0 t = 0 := sol.bkstStateDx_zero ht
  let t₁ : ℝ := t / 2
  let t₂ : ℝ := t + 1
  have ht₁ : t₁ < t := by dsimp [t₁]; linarith
  have ht₂ : t < t₂ := by dsimp [t₂]; linarith
  have ht₁_pos : 0 < t₁ := by dsimp [t₁]; positivity
  obtain ⟨hw_c, hwx_c⟩ := hw_wx_joint t₁ t₂ ht₁_pos.le (by linarith)
  have hwt_c := hwt_joint t₁ t₂ ht₁_pos (by linarith)
  have hw_slice : ContinuousOn (fun x ↦ w x t) (Icc 0 (sol.s t)) :=
    hw_c.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨⟨ht₁.le, ht₂.le⟩, hx⟩
  have hwx_slice : ContinuousOn (fun x ↦ wx x t) (Icc 0 (sol.s t)) :=
    hwx_c.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨⟨ht₁.le, ht₂.le⟩, hx⟩
  have hwxx_slice : ContinuousOn (fun x ↦ wxx x t) (Icc 0 (sol.s t)) :=
    (hTxx_cont_s.comp (continuousOn_id.prodMk continuousOn_const)
      (fun (_ : ℝ) (hx : _ ∈ Icc 0 (sol.s t)) ↦ ⟨ht, hx⟩)).add
      (continuousOn_const.mul ((hT_cont_s.comp (continuousOn_id.prodMk continuousOn_const)
        (fun (_ : ℝ) (hx : _ ∈ Icc 0 (sol.s t)) ↦ ⟨ht.le, hx⟩)).sub continuousOn_const))
  have hwt_slice : ContinuousOn (fun x ↦ wt x t) (Icc 0 (sol.s t)) :=
    hwt_c.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨⟨ht₁.le, ht₂.le⟩, hx⟩
  have hw_dx : ∀ x ∈ Ioo 0 (sol.s t), HasDerivAt (fun y ↦ w y t) (wx x t) x := fun x hx ↦ by
    have hd := cl.bkstState_hasDerivWithinAt_x s_r c₁ c₂ ht.le
      (by rw [sol.hs_eq]; exact Ioo_subset_Icc_self hx)
    rw [sol.hT_eq, sol.hTx_eq, sol.hs_eq, sol.hsDot_eq] at hd
    exact hd.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have hwx_dx : ∀ x ∈ Ioo 0 (sol.s t), HasDerivAt (fun y ↦ wx y t) (wxx x t) x := fun x hx ↦ by
    have hd := cl.bkstStateDx_hasDerivAt_x s_r c₁ c₂ ht (by rwa [sol.hs_eq])
    rwa [sol.hT_eq, sol.hTx_eq, sol.hTxx_eq, sol.hs_eq, sol.hsDot_eq] at hd
  have hw_dt : ∀ x r, r ∈ Ioo t₁ t₂ → x ∈ Ioo 0 (sol.s r) →
      HasDerivAt (fun u ↦ w x u) (wt x r) r := fun x r hr hx ↦ by
    have hr_pos : 0 < r := ht₁_pos.trans hr.1
    have hd := cl.bkstState_hasDerivAt_t s_r c₁ c₂ hr_pos (by rwa [sol.hs_eq])
    rwa [sol.hT_eq, sol.hTxx_eq, sol.hs_eq, sol.hsDot_eq] at hd
  -- Poincaré and Agmon bounds at time t
  have hpoinc : (∫ x in (0 : ℝ)..(sol.s t), w x t ^ 2) ≤
      (s_r ^ 2 / 2) * (∫ x in (0 : ℝ)..(sol.s t), wx x t ^ 2) := by
    have hp := poincare_Icc_zero_right hst_pos hw_slice hwx_slice hw_dx hws
    have hsq_le : sol.s t ^ 2 / 2 ≤ s_r ^ 2 / 2 := by nlinarith [hst_pos, hst_bounds.2]
    have hint_nn : 0 ≤ ∫ x in (0 : ℝ)..(sol.s t), wx x t ^ 2 :=
      intervalIntegral.integral_nonneg hst_pos.le fun _ _ ↦ sq_nonneg _
    exact hp.trans (mul_le_mul_of_nonneg_right hsq_le hint_nn)
  have hagmon : wx (sol.s t) t ^ 2 ≤ s_r * (∫ x in (0 : ℝ)..(sol.s t), wxx x t ^ 2) := by
    have ha := boundary_sq_le_mul_integral_sq hst_pos hwx_slice hwxx_slice hwx_dx hwx0
    have hint_nn : 0 ≤ ∫ x in (0 : ℝ)..(sol.s t), wxx x t ^ 2 :=
      intervalIntegral.integral_nonneg hst_pos.le fun _ _ ↦ sq_nonneg _
    exact ha.trans (mul_le_mul_of_nonneg_right hst_bounds.2 hint_nn)
  -- Bound w(0, t)^2 ≤ s_r^3 * ∫ wxx^2
  have hw0_sq : w 0 t ^ 2 ≤ s_r ^ 3 * (∫ x in (0 : ℝ)..(sol.s t), wxx x t ^ 2) := by
    have hftc_w : (∫ x in (0 : ℝ)..(sol.s t), wx x t) = -w 0 t := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst_pos.le hw_slice hw_dx
        (hwx_slice.mono (uIcc_of_le hst_pos.le).subset).intervalIntegrable
      rw [hws, zero_sub] at h; exact h
    have hcs1 := intervalIntegral_sq_le_sub_mul_integral_sq hst_pos.le hwx_slice
    rw [hftc_w, neg_sq, sub_zero] at hcs1
    have hwx_pt : ∀ x ∈ Icc 0 (sol.s t), wx x t ^ 2 ≤
        s_r * (∫ y in (0 : ℝ)..(sol.s t), wxx y t ^ 2) := fun x ⟨hx0, hxs⟩ ↦ by
      have hsub : Icc 0 x ⊆ Icc 0 (sol.s t) := fun _ hy ↦ ⟨hy.1, hy.2.trans hxs⟩
      have hftc_wx : (∫ y in (0 : ℝ)..x, wxx y t) = wx x t := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx0
          (hwx_slice.mono hsub) (fun y hy ↦ hwx_dx y ⟨hy.1, hy.2.trans_le hxs⟩)
          (hwxx_slice.mono ((uIcc_of_le hx0).subset.trans hsub)).intervalIntegrable
        rw [hwx0, sub_zero] at h; exact h
      have hcs2 := intervalIntegral_sq_le_sub_mul_integral_sq hx0 (hwxx_slice.mono hsub)
      rw [hftc_wx, sub_zero] at hcs2
      have hwxx_sq_c : ContinuousOn (fun y ↦ wxx y t ^ 2) (Icc 0 (sol.s t)) :=
        fun y hy ↦ (hwxx_slice y hy).pow 2
      have hmono : (∫ y in (0 : ℝ)..x, wxx y t ^ 2) ≤
          ∫ y in (0 : ℝ)..(sol.s t), wxx y t ^ 2 :=
        intervalIntegral.integral_mono_interval le_rfl hx0 hxs
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          (hwxx_sq_c.mono (uIcc_of_le hst_pos.le).subset).intervalIntegrable
      have hint_nn : 0 ≤ ∫ y in (0 : ℝ)..(sol.s t), wxx y t ^ 2 :=
        intervalIntegral.integral_nonneg hst_pos.le fun _ _ ↦ sq_nonneg _
      have h1 : x * (∫ y in (0 : ℝ)..x, wxx y t ^ 2) ≤
          x * (∫ y in (0 : ℝ)..(sol.s t), wxx y t ^ 2) :=
        mul_le_mul_of_nonneg_left hmono hx0
      have h2 : x * (∫ y in (0 : ℝ)..(sol.s t), wxx y t ^ 2) ≤
          s_r * (∫ y in (0 : ℝ)..(sol.s t), wxx y t ^ 2) :=
        mul_le_mul_of_nonneg_right (hxs.trans hst_bounds.2) hint_nn
      exact hcs2.trans (h1.trans h2)
    have hwx_int : (∫ x in (0 : ℝ)..(sol.s t), wx x t ^ 2) ≤
        s_r ^ 2 * (∫ y in (0 : ℝ)..(sol.s t), wxx y t ^ 2) := by
      have hm := intervalIntegral.integral_mono_on hst_pos.le
        (ContinuousOn.mono (fun x hx ↦ (hwx_slice x hx).pow 2)
          (uIcc_of_le hst_pos.le).subset).intervalIntegrable
        (intervalIntegrable_const (μ := volume)) hwx_pt
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
      dsimp only [Pi.pow_apply] at hm
      have hint_nn : 0 ≤ ∫ y in (0 : ℝ)..(sol.s t), wxx y t ^ 2 :=
        intervalIntegral.integral_nonneg hst_pos.le fun _ _ ↦ sq_nonneg _
      calc (∫ x in (0 : ℝ)..(sol.s t), wx x t ^ 2)
          ≤ sol.s t * (s_r * ∫ y in (0 : ℝ)..(sol.s t), wxx y t ^ 2) := hm
        _ ≤ s_r * (s_r * ∫ y in (0 : ℝ)..(sol.s t), wxx y t ^ 2) :=
            mul_le_mul_of_nonneg_right hst_bounds.2 (by positivity)
        _ = s_r ^ 2 * (∫ y in (0 : ℝ)..(sol.s t), wxx y t ^ 2) := by ring
    have hint_nn : 0 ≤ ∫ y in (0 : ℝ)..(sol.s t), wxx y t ^ 2 :=
      intervalIntegral.integral_nonneg hst_pos.le fun _ _ ↦ sq_nonneg _
    calc w 0 t ^ 2
        ≤ sol.s t * (∫ x in (0 : ℝ)..(sol.s t), wx x t ^ 2) := hcs1
      _ ≤ s_r * (s_r ^ 2 * (∫ y in (0 : ℝ)..(sol.s t), wxx y t ^ 2)) :=
          mul_le_mul hst_bounds.2 hwx_int
            (intervalIntegral.integral_nonneg hst_pos.le fun _ _ ↦ sq_nonneg _) hs_r_pos.le
      _ = s_r ^ 3 * (∫ y in (0 : ℝ)..(sol.s t), wxx y t ^ 2) := by ring
  -- Differentiate ∫_0^{s(r)} w(x, r)^2 dx
  have hd_w2 : HasDerivAt (fun r ↦ ∫ x in (0 : ℝ)..(sol.s r), w x r ^ 2)
      (2 * ∫ x in (0 : ℝ)..(sol.s t), w x t * wt x t) t := by
    let D := {q : ℝ × ℝ | q.2 ∈ Icc t₁ t₂ ∧ q.1 ∈ Icc 0 (sol.s q.2)}
    have hw2_c : ContinuousOn (Function.uncurry fun x r ↦ w x r ^ 2) D :=
      fun q hq ↦ (hw_c q hq).pow 2
    have hwt2_c : ContinuousOn (Function.uncurry fun x r ↦ 2 * w x r * wt x r) D :=
      (continuousOn_const.mul hw_c).mul hwt_c
    have hd := hasDerivAt_integral_upper_moving
      (F := fun x r ↦ w x r ^ 2) (Ft := fun x r ↦ 2 * w x r * wt x r)
      ht₁ ht₂ (hs_cont_all.mono fun _ hr ↦ (ht₁_pos.trans_le hr.1).le)
      (fun r hr ↦ hs_pos_all r (ht₁_pos.trans_le hr.1).le)
      hw2_c hwt2_c
      (fun x r hr hx ↦ by
        have hsq : (fun u ↦ w x u ^ 2) = fun u ↦ w x u * w x u := funext fun u ↦ sq (w x u)
        rw [hsq]; exact ((hw_dt x r hr hx).mul (hw_dt x r hr hx)).congr_deriv (by ring))
      (hs_deriv_all t ht)
    refine hd.congr_deriv ?_
    rw [hws, sq, zero_mul, zero_mul, zero_add, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  -- Boundary relation wt(s(t), t) = -sDot(t) * wx(s(t), t) from w(s(r), r) = 0
  have hwt_s : wt (sol.s t) t = -sol.sDot t * wx (sol.s t) t := by
    have hD_pos : {q : ℝ × ℝ | q.2 ∈ Icc t₁ t₂ ∧ q.1 ∈ Icc 0 (sol.s q.2)} ⊆
        {q : ℝ × ℝ | 0 < q.2 ∧ q.1 ∈ Icc 0 (sol.s q.2)} :=
      fun q hq ↦ ⟨ht₁_pos.trans_le hq.1.1, hq.2⟩
    have h := eq_neg_mul_of_moving_interface_eq_zero_moving
      (w := w) (wx := wx) (wt := wt) (wxt := wxt)
      ht₁ ht₂ (hs_cont_all.mono fun _ hr ↦ (ht₁_pos.trans_le hr.1).le)
      (fun r hr ↦ hs_pos_all r (ht₁_pos.trans_le hr.1).le)
      hw_c hwx_c hwt_c (hreg.2.2.mono hD_pos)
      (fun r hr x hx ↦ by
        have hd := cl.bkstState_hasDerivWithinAt_x s_r c₁ c₂ (ht₁_pos.trans_le hr.1).le
          (by rw [sol.hs_eq]; exact Ioo_subset_Icc_self hx)
        rw [sol.hT_eq, sol.hTx_eq, sol.hs_eq, sol.hsDot_eq] at hd
        exact hd.hasDerivAt (Icc_mem_nhds hx.1 hx.2))
      (fun r hr x hx ↦ hw_dt x r hr hx)
      (fun x r hr hx ↦ hreg.2.1 r (ht₁_pos.trans hr.1) x hx)
      (fun x hx ↦ hreg.1 t ht x hx)
      (hs_deriv_all t ht)
      (fun r hr ↦ hws_all r (ht₁_pos.trans_le hr.1).le)
    linarith
  -- Differentiate ∫_0^{s(r)} wx(x, r)^2 dx
  have hd_wx2 : HasDerivAt (fun r ↦ ∫ x in (0 : ℝ)..(sol.s r), wx x r ^ 2)
      (wx (sol.s t) t ^ 2 * sol.sDot t + 2 * ∫ x in (0 : ℝ)..(sol.s t), wx x t * wxt x t) t := by
    let D := {q : ℝ × ℝ | q.2 ∈ Icc t₁ t₂ ∧ q.1 ∈ Icc 0 (sol.s q.2)}
    have hD_pos : D ⊆ {q : ℝ × ℝ | 0 < q.2 ∧ q.1 ∈ Icc 0 (sol.s q.2)} :=
      fun q hq ↦ ⟨ht₁_pos.trans_le hq.1.1, hq.2⟩
    have hwx2_c : ContinuousOn (Function.uncurry fun x r ↦ wx x r ^ 2) D :=
      fun q hq ↦ (hwx_c q hq).pow 2
    have hwxt2_c : ContinuousOn (Function.uncurry fun x r ↦ 2 * wx x r * wxt x r) D :=
      (continuousOn_const.mul hwx_c).mul (hreg.2.2.mono hD_pos)
    have hd := hasDerivAt_integral_upper_moving
      (F := fun x r ↦ wx x r ^ 2) (Ft := fun x r ↦ 2 * wx x r * wxt x r)
      ht₁ ht₂
      (hs_cont_all.mono fun _ hr ↦ (ht₁_pos.trans_le hr.1).le)
      (fun r hr ↦ hs_pos_all r (ht₁_pos.trans_le hr.1).le)
      hwx2_c hwxt2_c
      (fun x r hr hx ↦ by
        have hd1 := hreg.2.1 r (ht₁_pos.trans hr.1) x hx
        have hsq : (fun u ↦ wx x u ^ 2) = fun u ↦ wx x u * wx x u := funext fun u ↦ sq (wx x u)
        rw [hsq]; exact (hd1.mul hd1).congr_deriv (by ring))
      (hs_deriv_all t ht)
    refine hd.congr_deriv ?_
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  -- Differentiate X(r)^T P X(r)
  let X := refErrorState s_r sol.s sol.sDot
  let P := lyapMatP p c₁ c₂ κ₂
  let Q : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, κ₂]
  have hX_deriv : HasDerivAt X
      (closedLoopMat2 p c₁ c₂ *ᵥ X t + wx (sol.s t) t • inputVec2 p) t := by
    have hd := cl.refErrorState_hasDerivAt s_r ht
    rw [sol.hs_eq, sol.hsDot_eq, sol.hTx_eq] at hd
    refine hd.congr_deriv ?_
    ext i; fin_cases i
    · simp only [X, closedLoopMat2_def, plantMat2_def, inputVec2_def, gainVec2_def,
        refErrorState_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.add_apply,
        mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecMulVec_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.zero_eta]
      ring
    · simp only [X, wx, bkstStateDx_def, closedLoopMat2_def, plantMat2_def, inputVec2_def,
        gainVec2_def, refErrorState_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.add_apply, mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecMulVec_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.mk_one, intervalIntegral.integral_same]
      ring
  have hd_X : HasDerivAt (fun r ↦ X r ⬝ᵥ (P *ᵥ X r))
      (-(X t ⬝ᵥ (Q *ᵥ X t)) + 2 * (X t ⬝ᵥ (P *ᵥ inputVec2 p)) * wx (sol.s t) t) t := by
    have hX_pi : HasFDerivAt X
        (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ
          ((closedLoopMat2 p c₁ c₂ *ᵥ X t + wx (sol.s t) t • inputVec2 p) i)) t :=
      (hasDerivAt_iff_hasFDerivAt.mp hX_deriv).congr_fderiv (by ext r; simp)
    have hXi := hasFDerivAt_pi.mp hX_pi
    have h0 := (hXi 0).hasDerivAt
    have h1 := (hXi 1).hasDerivAt
    have hfun : (fun r ↦ X r ⬝ᵥ (P *ᵥ X r)) = fun r ↦
        X r 0 * (P 0 0 * X r 0 + P 0 1 * X r 1) +
        X r 1 * (P 1 0 * X r 0 + P 1 1 * X r 1) := by
      ext r; simp [dotProduct, mulVec, Fin.sum_univ_two]
    rw [hfun]
    have hd_poly := (h0.mul ((h0.const_mul (P 0 0)).add (h1.const_mul (P 0 1)))).add
      (h1.mul ((h0.const_mul (P 1 0)).add (h1.const_mul (P 1 1))))
    refine hd_poly.congr_deriv ?_
    have hlyap := lyapMatP_lyapunov_eq p hstab.1.1
      (lt_of_lt_of_le hstab.1.1 hstab.1.2.1).le κ₂
    have h00 := congr_fun (congr_fun hlyap 0) 0
    have h01 := congr_fun (congr_fun hlyap 0) 1
    have h10 := congr_fun (congr_fun hlyap 1) 0
    have h11 := congr_fun (congr_fun hlyap 1) 1
    simp only [P, Q, lyapMatP_def, closedLoopMat2_def, plantMat2_def, inputVec2_def, gainVec2_def,
      Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply,
      Matrix.neg_apply, ContinuousLinearMap.toSpanSingleton_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one,
      Pi.add_apply, Pi.smul_apply, mulVec, dotProduct, smul_eq_mul] at h00 h01 h10 h11 ⊢
    linear_combination (X t 0 ^ 2) * h00 + (X t 0 * X t 1) * (h01 + h10) + (X t 1 ^ 2) * h11
  -- Assemble HasDerivAt for V(r) and W(r) = V(r) * exp(-a * s(r))
  have hd_V := ((hd_w2.const_mul (3 / (4 * s_r ^ 2))).add (hd_wx2.const_mul (1 / 2))).add
    (hd_X.const_mul γP)
  have hd_exp : HasDerivAt (fun r ↦ Real.exp (-a * sol.s r))
      (-a * sol.sDot t * Real.exp (-a * sol.s t)) t := by
    refine (((hs_deriv_all t ht).const_mul (-a)).exp).congr_deriv ?_
    ring
  refine ⟨_, hd_V.mul hd_exp, ?_⟩
  -- Algebraic energy bounds for V'(t)
  set I_w2 := ∫ x in (0 : ℝ)..(sol.s t), w x t ^ 2
  set I_wx2 := ∫ x in (0 : ℝ)..(sol.s t), wx x t ^ 2
  set I_wxx2 := ∫ x in (0 : ℝ)..(sol.s t), wxx x t ^ 2
  let A_mat := plantMat2 p
  set KAX : ℝ := K ⬝ᵥ (A_mat *ᵥ X t)
  set KX : ℝ := K ⬝ᵥ X t
  -- Identity 1: ∫ w * wt = -α I_wx2 - KAX * ∫ w(x)*(x - s) + sDot * KX * ∫ w
  have hint_wwt : (∫ x in (0 : ℝ)..(sol.s t), w x t * wt x t) =
      -p.α * I_wx2 - KAX * (∫ x in (0 : ℝ)..(sol.s t), w x t * (x - sol.s t)) +
        sol.sDot t * KX * (∫ x in (0 : ℝ)..(sol.s t), w x t) := by
    have hfun : (fun x ↦ w x t * wt x t) = fun x ↦
        p.α * (w x t * wxx x t) - KAX * (w x t * (x - sol.s t)) +
          sol.sDot t * KX * w x t := by
      ext x; dsimp [wt, KAX, KX, K, A_mat, X]; rw [bkstStateDt_def]; ring
    have hi1 : IntervalIntegrable (fun x ↦ p.α * (w x t * wxx x t)) volume 0 (sol.s t) :=
      (((hw_slice.mul hwxx_slice).mono
        (uIcc_of_le hst_pos.le).subset).intervalIntegrable).const_mul _
    have hi2 : IntervalIntegrable (fun x ↦ KAX * (w x t * (x - sol.s t))) volume 0 (sol.s t) :=
      (((hw_slice.mul (continuousOn_id.sub continuousOn_const)).mono
        (uIcc_of_le hst_pos.le).subset).intervalIntegrable).const_mul _
    have hi3 : IntervalIntegrable (fun x ↦ sol.sDot t * KX * w x t) volume 0 (sol.s t) :=
      ((hw_slice.mono (uIcc_of_le hst_pos.le).subset).intervalIntegrable).const_mul _
    rw [hfun, intervalIntegral.integral_add (hi1.sub hi2) hi3,
      intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    have hibp : (∫ x in (0 : ℝ)..(sol.s t), w x t * wxx x t) = -I_wx2 := by
      have hderiv : ∀ x ∈ Ioo 0 (sol.s t),
          HasDerivAt (fun y ↦ w y t * wx y t) (wx x t ^ 2 + w x t * wxx x t) x := fun x hx ↦
        ((hw_dx x hx).mul (hwx_dx x hx)).congr_deriv (by ring)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst_pos.le
        (hw_slice.mul hwx_slice) hderiv
        (((hwx_slice.pow 2).add (hw_slice.mul hwxx_slice)).mono
          (uIcc_of_le hst_pos.le).subset).intervalIntegrable
      dsimp only [Pi.mul_apply] at hftc
      have hi_wx2 : IntervalIntegrable (fun y ↦ wx y t ^ 2) volume 0 (sol.s t) :=
        (ContinuousOn.mono (fun x hx ↦ (hwx_slice x hx).pow 2)
          (uIcc_of_le hst_pos.le).subset).intervalIntegrable
      have hi_wwxx : IntervalIntegrable (fun y ↦ w y t * wxx y t) volume 0 (sol.s t) :=
        (ContinuousOn.mono (fun x hx ↦ (hw_slice x hx).mul (hwxx_slice x hx))
          (uIcc_of_le hst_pos.le).subset).intervalIntegrable
      rw [hws, hwx0, zero_mul, mul_zero, sub_self,
        intervalIntegral.integral_add hi_wx2 hi_wwxx] at hftc
      dsimp [I_wx2]; linarith
    rw [hibp]; ring
  -- Identity 2: ∫ wx * wxt = wx(s,t)*wt(s,t) - α I_wxx2 + KAX * w(0,t) - sDot * KX * wx(s,t)
  have hint_wxwxt : (∫ x in (0 : ℝ)..(sol.s t), wx x t * wxt x t) =
      wx (sol.s t) t * wt (sol.s t) t - p.α * I_wxx2 + KAX * w 0 t -
        sol.sDot t * KX * wx (sol.s t) t := by
    have hibp1 : (∫ x in (0 : ℝ)..(sol.s t), wx x t * wxt x t) =
        wx (sol.s t) t * wt (sol.s t) t - ∫ x in (0 : ℝ)..(sol.s t), wxx x t * wt x t := by
      have hderiv : ∀ x ∈ Ioo 0 (sol.s t),
          HasDerivAt (fun y ↦ wx y t * wt y t) (wxx x t * wt x t + wx x t * wxt x t) x :=
        fun x hx ↦ ((hwx_dx x hx).mul (hreg.1 t ht x hx)).congr_deriv (by ring)
      have hD_pos : {q : ℝ × ℝ | q.2 ∈ Icc t₁ t₂ ∧ q.1 ∈ Icc 0 (sol.s q.2)} ⊆
          {q : ℝ × ℝ | 0 < q.2 ∧ q.1 ∈ Icc 0 (sol.s q.2)} :=
        fun q hq ↦ ⟨ht₁_pos.trans_le hq.1.1, hq.2⟩
      have hwxt_sl : ContinuousOn (fun x ↦ wxt x t) (Icc 0 (sol.s t)) :=
        (hreg.2.2.mono hD_pos).comp (continuousOn_id.prodMk continuousOn_const)
          fun _ hx ↦ ⟨⟨ht₁.le, ht₂.le⟩, hx⟩
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst_pos.le
        (hwx_slice.mul hwt_slice) hderiv
        (((hwxx_slice.mul hwt_slice).add (hwx_slice.mul hwxt_sl)).mono
          (uIcc_of_le hst_pos.le).subset).intervalIntegrable
      have hi_a : IntervalIntegrable (fun y ↦ wxx y t * wt y t) volume 0 (sol.s t) :=
        (ContinuousOn.mono (fun x hx ↦ (hwxx_slice x hx).mul (hwt_slice x hx))
          (uIcc_of_le hst_pos.le).subset).intervalIntegrable
      have hi_b : IntervalIntegrable (fun y ↦ wx y t * wxt y t) volume 0 (sol.s t) :=
        (ContinuousOn.mono (fun x hx ↦ (hwx_slice x hx).mul (hwxt_sl x hx))
          (uIcc_of_le hst_pos.le).subset).intervalIntegrable
      rw [intervalIntegral.integral_add hi_a hi_b] at hftc
      dsimp only [Pi.mul_apply] at hftc
      rw [hwx0, zero_mul, sub_zero] at hftc
      linarith
    have hfun : (fun x ↦ wxx x t * wt x t) = fun x ↦
        p.α * (wxx x t ^ 2) - KAX * (wxx x t * (x - sol.s t)) +
          sol.sDot t * KX * wxx x t := by
      ext x; dsimp [wt, KAX, KX, K, A_mat, X]; rw [bkstStateDt_def]; ring
    have hi1 : IntervalIntegrable (fun x ↦ p.α * (wxx x t ^ 2)) volume 0 (sol.s t) :=
      (((hwxx_slice.pow 2).mono (uIcc_of_le hst_pos.le).subset).intervalIntegrable).const_mul _
    have hi2 : IntervalIntegrable (fun x ↦ KAX * (wxx x t * (x - sol.s t))) volume 0 (sol.s t) :=
      (((hwxx_slice.mul (continuousOn_id.sub continuousOn_const)).mono
        (uIcc_of_le hst_pos.le).subset).intervalIntegrable).const_mul _
    have hi3 : IntervalIntegrable (fun x ↦ sol.sDot t * KX * wxx x t) volume 0 (sol.s t) :=
      ((hwxx_slice.mono (uIcc_of_le hst_pos.le).subset).intervalIntegrable).const_mul _
    have hint_wxx : (∫ x in (0 : ℝ)..(sol.s t), wxx x t) = wx (sol.s t) t := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst_pos.le hwx_slice hwx_dx
        (hwxx_slice.mono (uIcc_of_le hst_pos.le).subset).intervalIntegrable
      rw [hwx0, sub_zero] at h; exact h
    have hint_wxx_lin : (∫ x in (0 : ℝ)..(sol.s t), wxx x t * (x - sol.s t)) = w 0 t := by
      have hderiv : ∀ x ∈ Ioo 0 (sol.s t),
          HasDerivAt (fun y ↦ wx y t * (y - sol.s t) - w y t) (wxx x t * (x - sol.s t)) x :=
        fun x hx ↦
          (((hwx_dx x hx).mul ((hasDerivAt_id x).sub_const _)).sub (hw_dx x hx)).congr_deriv
            (by simp)
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst_pos.le
        ((hwx_slice.mul (continuousOn_id.sub continuousOn_const)).sub hw_slice) hderiv
        ((hwxx_slice.mul (continuousOn_id.sub continuousOn_const)).mono
          (uIcc_of_le hst_pos.le).subset).intervalIntegrable
      simp only [Pi.sub_apply, Pi.mul_apply, id_eq] at h
      rw [hws, hwx0, sub_self, mul_zero, zero_sub, zero_mul, zero_sub,
        sub_neg_eq_add] at h
      simpa using h
    rw [hibp1, hfun, intervalIntegral.integral_add (hi1.sub hi2) hi3,
      intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hint_wxx, hint_wxx_lin]
    dsimp [I_wxx2]; ring
  -- Young bounds for KAX^2 = X^T S X and X^T P B
  have hKAX_sq : KAX ^ 2 = X t ⬝ᵥ (lyapMatS p c₁ c₂ *ᵥ X t) := by
    have hε : p.ε ≠ 0 := p.hε.ne'
    simp only [KAX, K, A_mat, gainVec2_def, plantMat2_def, lyapMatS_def, mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one]
    field_simp [hε]; ring
  have hXPB_sq : (X t ⬝ᵥ (P *ᵥ inputVec2 p)) ^ 2 ≤
      lyapWeightPB p c₁ c₂ κ₂ * (X t ⬝ᵥ (Q *ᵥ X t)) := by
    set b0 : ℝ := (P *ᵥ inputVec2 p) 0
    set b1 : ℝ := (P *ᵥ inputVec2 p) 1
    have hdot : X t ⬝ᵥ (P *ᵥ inputVec2 p) = X t 0 * b0 + X t 1 * b1 := by
      simp [dotProduct, Fin.sum_univ_two, b0, b1]
    have hXQ : X t ⬝ᵥ (Q *ᵥ X t) = X t 0 ^ 2 + κ₂ * X t 1 ^ 2 := by
      simp [Q, dotProduct, mulVec, Fin.sum_univ_two]; ring
    have hwPB_eq : lyapWeightPB p c₁ c₂ κ₂ = b0 ^ 2 + κ₂⁻¹ * b1 ^ 2 := by
      have hε : p.ε ≠ 0 := p.hε.ne'
      have hc₂ : 0 ≤ c₂ := (lt_of_lt_of_le hstab.1.1 hstab.1.2.1).le
      have hd₂_ne : 1 + p.ε * c₂ ≠ 0 := by positivity [p.hε]
      simp only [lyapWeightPB_def, b0, b1, P, lyapMatP_def, lyapParamD1_def, lyapParamD2_def,
        inputVec2_def, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hε, hκ₂_pos.ne', hd₂_ne]; ring
    rw [hdot, hXQ, hwPB_eq]
    have hsq : 0 ≤ (b0 * (κ₂ * X t 1) - b1 * X t 0) ^ 2 := sq_nonneg _
    have hid : κ₂ * ((b0 ^ 2 + κ₂⁻¹ * b1 ^ 2) * (X t 0 ^ 2 + κ₂ * X t 1 ^ 2) -
        (X t 0 * b0 + X t 1 * b1) ^ 2) = (b0 * (κ₂ * X t 1) - b1 * X t 0) ^ 2 := by
      field_simp [hκ₂_pos.ne']; ring
    have hdiff : 0 ≤ (b0 ^ 2 + κ₂⁻¹ * b1 ^ 2) * (X t 0 ^ 2 + κ₂ * X t 1 ^ 2) -
        (X t 0 * b0 + X t 1 * b1) ^ 2 :=
      nonneg_of_mul_nonneg_right (hid ▸ hsq) hκ₂_pos
    linarith
  -- Young bounds for -KAX * ∫ w(x)*(x - s) and KX * ∫ w
  have htermA : -KAX * (∫ x in (0 : ℝ)..(sol.s t), w x t * (x - sol.s t)) ≤
      (p.α / (2 * s_r ^ 2)) * I_w2 + (s_r ^ 5 / (6 * p.α)) * KAX ^ 2 := by
    have hpt : ∀ x ∈ Icc 0 (sol.s t),
        -KAX * (w x t * (x - sol.s t)) ≤
        (p.α / (2 * s_r ^ 2)) * w x t ^ 2 +
          (s_r ^ 2 / (2 * p.α)) * (x - sol.s t) ^ 2 * KAX ^ 2 := fun x _ ↦ by
      have hsq : 0 ≤ (p.α * w x t + s_r ^ 2 * (x - sol.s t) * KAX) ^ 2 := sq_nonneg _
      have hpos : 0 < 2 * p.α * s_r ^ 2 := by positivity
      have hid : (2 * p.α * s_r ^ 2) *
          ((p.α / (2 * s_r ^ 2)) * w x t ^ 2 +
            (s_r ^ 2 / (2 * p.α)) * (x - sol.s t) ^ 2 * KAX ^ 2 -
            (-KAX * (w x t * (x - sol.s t)))) =
          (p.α * w x t + s_r ^ 2 * (x - sol.s t) * KAX) ^ 2 := by
        field_simp [p.hα.ne', hs_r_pos.ne']; ring
      have hdiff : 0 ≤ (p.α / (2 * s_r ^ 2)) * w x t ^ 2 +
          (s_r ^ 2 / (2 * p.α)) * (x - sol.s t) ^ 2 * KAX ^ 2 -
          (-KAX * (w x t * (x - sol.s t))) :=
        nonneg_of_mul_nonneg_right (hid ▸ hsq) hpos
      linarith
    have hi_lhs : IntervalIntegrable (fun x ↦ -KAX * (w x t * (x - sol.s t))) volume 0 (sol.s t) :=
      (((hw_slice.mul (continuousOn_id.sub continuousOn_const)).mono
        (uIcc_of_le hst_pos.le).subset).intervalIntegrable).const_mul _
    have hi_r1 : IntervalIntegrable (fun x ↦ (p.α / (2 * s_r ^ 2)) * w x t ^ 2)
        volume 0 (sol.s t) :=
      (ContinuousOn.mono (fun x hx ↦ (hw_slice x hx).pow 2)
        (uIcc_of_le hst_pos.le).subset).intervalIntegrable.const_mul _
    have hi_r2 : IntervalIntegrable
        (fun x ↦ (s_r ^ 2 / (2 * p.α)) * (x - sol.s t) ^ 2 * KAX ^ 2) volume 0 (sol.s t) :=
      (((continuousOn_id.sub continuousOn_const).pow 2).mono
        (uIcc_of_le hst_pos.le).subset).intervalIntegrable.const_mul _ |>.mul_const _
    have hm := intervalIntegral.integral_mono_on hst_pos.le hi_lhs (hi_r1.add hi_r2) hpt
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi_r1 hi_r2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_const_mul] at hm
    rw [integral_sub_const_sq hst_pos.le] at hm
    have hcub_le : sol.s t ^ 3 / 3 ≤ s_r ^ 3 / 3 := by
      have h1 : sol.s t ^ 2 ≤ s_r ^ 2 := by
        rw [sq, sq]; exact mul_self_le_mul_self hst_pos.le hst_bounds.2
      have h2 : sol.s t ^ 3 ≤ s_r ^ 3 := by
        calc sol.s t ^ 3 = sol.s t ^ 2 * sol.s t := by ring
          _ ≤ s_r ^ 2 * s_r := mul_le_mul h1 hst_bounds.2 hst_pos.le (sq_nonneg _)
          _ = s_r ^ 3 := by ring
      exact div_le_div_of_nonneg_right h2 (by norm_num)
    have hcoef_nn : 0 ≤ (s_r ^ 2 / (2 * p.α)) * KAX ^ 2 := by positivity
    have h2 : (s_r ^ 2 / (2 * p.α)) * (sol.s t ^ 3 / 3) * KAX ^ 2 ≤
        (s_r ^ 5 / (6 * p.α)) * KAX ^ 2 := by
      calc (s_r ^ 2 / (2 * p.α)) * (sol.s t ^ 3 / 3) * KAX ^ 2
          = ((s_r ^ 2 / (2 * p.α)) * KAX ^ 2) * (sol.s t ^ 3 / 3) := by ring
        _ ≤ ((s_r ^ 2 / (2 * p.α)) * KAX ^ 2) * (s_r ^ 3 / 3) :=
            mul_le_mul_of_nonneg_left hcub_le hcoef_nn
        _ = (s_r ^ 5 / (6 * p.α)) * KAX ^ 2 := by ring
    dsimp [I_w2]
    linarith only [hm, h2]
  have htermB : KX * (∫ x in (0 : ℝ)..(sol.s t), w x t) ≤
      (3 / (4 * s_r)) * I_w2 + (s_r ^ 2 / 3) * KX ^ 2 := by
    have hpt : ∀ x ∈ Icc 0 (sol.s t),
        KX * w x t ≤ (3 / (4 * s_r)) * w x t ^ 2 + (s_r / 3) * KX ^ 2 := fun x _ ↦ by
      have hsq : 0 ≤ (3 * w x t - 2 * s_r * KX) ^ 2 := sq_nonneg _
      have hpos : 0 < 12 * s_r := by positivity
      have hid : (12 * s_r) *
          ((3 / (4 * s_r)) * w x t ^ 2 + (s_r / 3) * KX ^ 2 - KX * w x t) =
          (3 * w x t - 2 * s_r * KX) ^ 2 := by
        field_simp [hs_r_pos.ne']; ring
      have hdiff : 0 ≤ (3 / (4 * s_r)) * w x t ^ 2 + (s_r / 3) * KX ^ 2 - KX * w x t :=
        nonneg_of_mul_nonneg_right (hid ▸ hsq) hpos
      linarith only [hdiff]
    have hi_lhs : IntervalIntegrable (fun x ↦ KX * w x t) volume 0 (sol.s t) :=
      ((hw_slice.mono (uIcc_of_le hst_pos.le).subset).intervalIntegrable).const_mul _
    have hi_r1 : IntervalIntegrable (fun x ↦ (3 / (4 * s_r)) * w x t ^ 2) volume 0 (sol.s t) :=
      (ContinuousOn.mono (fun x hx ↦ (hw_slice x hx).pow 2)
        (uIcc_of_le hst_pos.le).subset).intervalIntegrable.const_mul _
    have hi_r2 : IntervalIntegrable (fun _ : ℝ ↦ (s_r / 3) * KX ^ 2) volume 0 (sol.s t) :=
      intervalIntegrable_const
    have hm := intervalIntegral.integral_mono_on hst_pos.le hi_lhs (hi_r1.add hi_r2) hpt
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi_r1 hi_r2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero] at hm
    have h2 : sol.s t * ((s_r / 3) * KX ^ 2) ≤ (s_r ^ 2 / 3) * KX ^ 2 := by
      calc sol.s t * ((s_r / 3) * KX ^ 2)
          ≤ s_r * ((s_r / 3) * KX ^ 2) :=
            mul_le_mul_of_nonneg_right hst_bounds.2 (by positivity)
        _ = (s_r ^ 2 / 3) * KX ^ 2 := by ring
    dsimp [I_w2]
    linarith only [hm, h2]
  have hXQX_nn : 0 ≤ X t ⬝ᵥ (Q *ᵥ X t) := by
    have heq : X t ⬝ᵥ (Q *ᵥ X t) = X t 0 ^ 2 + κ₂ * X t 1 ^ 2 := by
      dsimp [Q]; simp [dotProduct, mulVec, Fin.sum_univ_two]; ring
    rw [heq]; positivity
  have hΛ_expand : X t ⬝ᵥ (lyapMatLambda p s_r c₁ c₂ κ₂ *ᵥ X t) =
      (p.α / (32 * s_r * lyapWeightPB p c₁ c₂ κ₂) / 2) * (X t ⬝ᵥ (Q *ᵥ X t)) -
        (9 * s_r ^ 3 / p.α) * (X t ⬝ᵥ (lyapMatS p c₁ c₂ *ᵥ X t)) := by
    rw [lyapMatLambda_def]; dsimp [Q]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  have hKX_le : KX ^ 2 ≤ (K 0 ^ 2 + K 1 ^ 2) * (X t 0 ^ 2 + X t 1 ^ 2) := by
    have hdot : KX = K 0 * X t 0 + K 1 * X t 1 := by simp [KX]
    rw [hdot]
    have hsq : 0 ≤ (K 0 * X t 1 - K 1 * X t 0) ^ 2 := sq_nonneg _
    have hid : (K 0 ^ 2 + K 1 ^ 2) * (X t 0 ^ 2 + X t 1 ^ 2) -
        (K 0 * X t 0 + K 1 * X t 1) ^ 2 = (K 0 * X t 1 - K 1 * X t 0) ^ 2 := by ring
    linarith only [hsq, hid]
  have hI_w2_nn : 0 ≤ I_w2 := intervalIntegral.integral_nonneg hst_pos.le fun _ _ ↦ sq_nonneg _
  have hI_wx2_nn : 0 ≤ I_wx2 := intervalIntegral.integral_nonneg hst_pos.le fun _ _ ↦ sq_nonneg _
  have hI_wxx2_nn : 0 ≤ I_wxx2 := intervalIntegral.integral_nonneg hst_pos.le fun _ _ ↦ sq_nonneg _
  rw [lyapFuncW_def, lyapFuncV_def]
  exact lyapFuncW_algebraic_step hα hs_r_pos hwPB_pos hc_min_pos hc_le hμ_pos hsDot_t
    hI_w2_nn hI_wx2_nn hI_wxx2_nn hpoinc hagmon hw0_sq hKAX_sq hXPB_sq hXQX_nn
    (hΛ_pos (X t)) hΛ_expand (hP_bd (X t)).1 (hP_bd (X t)).2 hKX_le
    hint_wwt (hint_wxwxt.trans (by rw [hwt_s])) htermA htermB

/-- **Theorem 1 (`thm:stability`, Eqs. (35)–(53))**: Let Assumptions 1–3 hold and let the
control gains $(c_1, c_2)$ satisfy the stability gain condition `IsStableGainSecondOrder`
(Eq. (36)). Then for any closed-loop classical solution of (1)–(6) with control law (29), there
exist explicit constants $M > 0$ and $b > 0$ such that
$\Phi(t) \le M \Phi(0) e^{-bt}$ for all $t \ge 0$, where
$\Phi(t) = \|w(\cdot, t)\|_{L^2(0, s(t))}^2 + \|w_x(\cdot, t)\|_{L^2(0, s(t))}^2 +
X(t)^\top X(t)$. -/
theorem ClosedLoopStefanSol.exp_stable_H1 {p : StefanSecondOrderParams}
    {cfg : StefanInitialConfig} {s_r c₁ c₂ : ℝ}
    (hinit : IsAdmissibleStefanInitial p cfg) (hv₀ : IsNonnegInitialVelocity cfg)
    (hset : IsValidSetpointSecondOrder p cfg s_r)
    (hstab : IsStableGainSecondOrder p cfg s_r c₁ c₂)
    (sol : ClosedLoopStefanSol p cfg s_r c₁ c₂) :
    ∃ M b : ℝ, 0 < M ∧ 0 < b ∧
      ∀ t ≥ 0, lyapNormPhi p s_r c₁ c₂ sol.T sol.Tx sol.s sol.sDot t ≤
        M * lyapNormPhi p s_r c₁ c₂ sol.T sol.Tx sol.s sol.sDot 0 * Real.exp (-b * t) := by
  have hs_r_pos : 0 < s_r :=
    lt_of_lt_of_le (lt_of_lt_of_le hinit.1 (setpointLowerBoundSecondOrder_ge_s₀ hinit hv₀)) hset.le
  obtain ⟨_, _, _, hs_bounds⟩ := sol.safety_and_positivity hinit hv₀ hstab.1
  obtain ⟨κ₂, a, b, hκ₂_pos, ha_pos, hb_pos, hW_cont, hW_deriv⟩ :=
    sol.lyapFuncW_hasDerivAt_le hinit hv₀ hset hstab
  obtain ⟨k_min, k_max, hk_min_pos, hk_le, hV_equiv⟩ :=
    lyapFuncV_equiv_lyapNormPhi p hs_r_pos hstab.1.1
      (lt_of_lt_of_le hstab.1.1 hstab.1.2.1).le hκ₂_pos
  let W := lyapFuncW p s_r c₁ c₂ κ₂ a sol.T sol.Tx sol.s sol.sDot
  let V := lyapFuncV p s_r c₁ c₂ κ₂ sol.T sol.Tx sol.s sol.sDot
  let Φ := lyapNormPhi p s_r c₁ c₂ sol.T sol.Tx sol.s sol.sDot
  refine ⟨(k_max / k_min) * Real.exp (a * (s_r - cfg.s₀)), b,
    mul_pos (div_pos (hk_min_pos.trans_le hk_le) hk_min_pos) (Real.exp_pos _), hb_pos, ?_⟩
  intro t ht
  -- Grönwall integration of W'(r) ≤ -b W(r) via monotonicity of r ↦ -exp(b*r) * W(r)
  have hW_decay : W t ≤ W 0 * Real.exp (-b * t) := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp
    · let g : ℝ → ℝ := fun r ↦ -(Real.exp (b * r) * W r)
      have hg_cont : ContinuousOn g (Icc 0 t) :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          (hW_cont.mono fun (_ : ℝ) (hr : _ ∈ Icc 0 t) ↦ hr.1)).neg
      have hg_deriv : ∀ r ∈ Ioo 0 t, 0 ≤ deriv g r := fun r hr ↦ by
        obtain ⟨W', hW', hW'_le⟩ := hW_deriv r hr.1
        have hd_exp : HasDerivAt (fun u : ℝ ↦ Real.exp (b * u)) (b * Real.exp (b * r)) r :=
          (((hasDerivAt_id r).const_mul b).exp).congr_deriv (by simp [mul_comm])
        have hd_g : HasDerivAt g (-(Real.exp (b * r) * (W' + b * W r))) r := by
          refine ((hd_exp.mul hW').neg).congr_deriv ?_
          ring
        rw [hd_g.deriv]
        have h1 : Real.exp (b * r) * (W' + b * W r) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
        linarith
      have hmono : MonotoneOn g (Icc 0 t) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hg_cont
          (fun r hr ↦ by
            rw [interior_Icc] at hr
            obtain ⟨W', hW', _⟩ := hW_deriv r hr.1
            have hd_exp : HasDerivAt (fun u : ℝ ↦ Real.exp (b * u)) (b * Real.exp (b * r)) r :=
              (((hasDerivAt_id r).const_mul b).exp).congr_deriv (by simp [mul_comm])
            exact ((hd_exp.mul hW').neg).differentiableAt.differentiableWithinAt)
          (fun r hr ↦ by
            rw [interior_Icc] at hr
            exact hg_deriv r hr)
      have h0t := hmono ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩ ht_pos.le
      dsimp [g] at h0t
      rw [mul_zero, Real.exp_zero, one_mul] at h0t
      have hexp_pos : 0 < Real.exp (b * t) := Real.exp_pos _
      have hmul : Real.exp (b * t) * W t ≤ W 0 := by linarith
      calc W t = Real.exp (-b * t) * (Real.exp (b * t) * W t) := by
            rw [← mul_assoc, ← Real.exp_add, show -b * t + b * t = 0 by ring,
              Real.exp_zero, one_mul]
        _ ≤ Real.exp (-b * t) * W 0 := mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
        _ = W 0 * Real.exp (-b * t) := mul_comm _ _
  have hs_pos_all : ∀ r ≥ 0, 0 < sol.s r := fun r hr ↦ sol.hs_eq ▸ sol.toClassical.hs_pos r hr
  have hI1_nn : ∀ r ≥ 0, 0 ≤ ∫ x in (0 : ℝ)..(sol.s r),
      bkstState p s_r c₁ c₂ sol.T sol.s sol.sDot x r ^ 2 := fun r hr ↦
    intervalIntegral.integral_nonneg (hs_pos_all r hr).le fun _ _ ↦ sq_nonneg _
  have hI2_nn : ∀ r ≥ 0, 0 ≤ ∫ x in (0 : ℝ)..(sol.s r),
      bkstStateDx p s_r c₁ c₂ sol.T sol.Tx sol.s sol.sDot x r ^ 2 := fun r hr ↦
    intervalIntegral.integral_nonneg (hs_pos_all r hr).le fun _ _ ↦ sq_nonneg _
  have hVt_low : k_min * Φ t ≤ V t :=
    (hV_equiv sol.T sol.Tx sol.s sol.sDot t (hI1_nn t ht) (hI2_nn t ht)).1
  have hV0_up : V 0 ≤ k_max * Φ 0 :=
    (hV_equiv sol.T sol.Tx sol.s sol.sDot 0 (hI1_nn 0 le_rfl) (hI2_nn 0 le_rfl)).2
  have hV_nonneg : ∀ r ≥ 0, 0 ≤ V r := fun r hr ↦ by
    have hΦ_nn : 0 ≤ Φ r := by
      dsimp [Φ]; rw [lyapNormPhi_def, refErrorState_def]
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 := hI1_nn r hr
      have h2 := hI2_nn r hr
      nlinarith [sq_nonneg (sol.s r - s_r), sq_nonneg (sol.sDot r)]
    exact le_trans (mul_nonneg hk_min_pos.le hΦ_nn)
      (hV_equiv sol.T sol.Tx sol.s sol.sDot r (hI1_nn r hr) (hI2_nn r hr)).1
  have hs0_eq : sol.s 0 = cfg.s₀ := sol.hs_eq ▸ sol.toClassical.hic_s
  have hV_decay : V t ≤ Real.exp (a * (s_r - cfg.s₀)) * V 0 * Real.exp (-b * t) := by
    have hexp_t : Real.exp (-a * s_r) ≤ Real.exp (-a * sol.s t) :=
      Real.exp_le_exp.mpr (by nlinarith [(hs_bounds t ht).2])
    have hexp_0 : Real.exp (-a * sol.s 0) ≤ Real.exp (-a * cfg.s₀) :=
      Real.exp_le_exp.mpr (by rw [hs0_eq])
    have h1 : V t * Real.exp (-a * s_r) ≤ V 0 * Real.exp (-a * cfg.s₀) * Real.exp (-b * t) := by
      calc V t * Real.exp (-a * s_r)
          ≤ W t := mul_le_mul_of_nonneg_left hexp_t (hV_nonneg t ht)
        _ ≤ W 0 * Real.exp (-b * t) := hW_decay
        _ ≤ (V 0 * Real.exp (-a * cfg.s₀)) * Real.exp (-b * t) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_0 (hV_nonneg 0 le_rfl))
              (Real.exp_pos _).le
    calc V t = (V t * Real.exp (-a * s_r)) * Real.exp (a * s_r) := by
          rw [mul_assoc, ← Real.exp_add, show -a * s_r + a * s_r = 0 by ring,
            Real.exp_zero, mul_one]
      _ ≤ (V 0 * Real.exp (-a * cfg.s₀) * Real.exp (-b * t)) * Real.exp (a * s_r) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (a * (s_r - cfg.s₀)) * V 0 * Real.exp (-b * t) := by
          have hexp_split : Real.exp (a * (s_r - cfg.s₀)) =
              Real.exp (-a * cfg.s₀) * Real.exp (a * s_r) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp_split]; ring
  calc Φ t ≤ V t / k_min := (le_div_iff₀ hk_min_pos).mpr (by linarith)
    _ ≤ (Real.exp (a * (s_r - cfg.s₀)) * V 0 * Real.exp (-b * t)) / k_min :=
        div_le_div_of_nonneg_right hV_decay hk_min_pos.le
    _ ≤ (Real.exp (a * (s_r - cfg.s₀)) * (k_max * Φ 0) * Real.exp (-b * t)) / k_min := by
        refine div_le_div_of_nonneg_right ?_ hk_min_pos.le
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hV0_up (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = (k_max / k_min) * Real.exp (a * (s_r - cfg.s₀)) * Φ 0 * Real.exp (-b * t) := by
        ring

end Papers.arxiv_2510_06571

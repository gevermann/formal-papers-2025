module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Dembny, Mikołaj Sierżęga,
   "Geometric aspects of the Harnack Inequality for a nonlocal heat equation", arXiv:2506.08187,
   https://arxiv.org/abs/2506.08187. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08187.IntroHarnack
import PaperLib.Analysis.PDE.FractionalHeat.PrincipalValue
import PaperLib.Analysis.PDE.FractionalHeat.AbelPoisson
import PaperLib.Analysis.PDE.FractionalHeat.Widder
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Sharp Nonlocal Li–Yau Inequality in One Dimension

Formalization of the sharp one-dimensional nonlocal Li–Yau logarithmic half-Laplacian lower bound
$-(-\Delta)^{1/2} \log u(x, t) \ge -2 / t$ repairing Theorem 1.1 (`main.tex`, lines 137–143) of
Mateusz Dembny and Mikołaj Sierżęga, *Geometric aspects of the Harnack Inequality for a nonlocal
heat equation*, `arXiv:2506.08187v1`, proved under standard Lean axioms.

This module proves:
1. `liYauLogFracHeat_sharp_classical`: every positive classical solution $u$ on
   $\mathbb{R} \times (0, T)$ has $\log u(\cdot, t)$ in the Cauchy tail space, admits a pointwise
   principal-value half-Laplacian, and satisfies $-(-\Delta)^{1/2} \log u(x, t) \ge -2 / t$.
2. `liYauLogFracHeat_sharp_isFracHeatHalfSolutionOn`, `liYauLogFracHeat_sharp_strong`, and
   `liYauLogFracHeat_sharp_isFracHeatHalfStrongSolutionOn`: direct formulations on the
   symmetric second-difference and strong-solution carriers.
3. `liYauLogFracHeat_sharp_attained_on_cauchyHeatKernel1D`: sharpness of the constant $-2 / t$
   at the spatial peak of the Cauchy heat kernel.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_08187

open MeasureTheory ProbabilityTheory FractionalEvolution PaperLib.PDE Set Filter
open scoped Real Topology

/-! ### Kernel estimates and Jensen bound for Widder-represented positive solutions -/

/-- Uniform spatial ratio bound for the one-dimensional Cauchy heat kernel across all initial
locations $z \in \mathbb{R}$. -/
private lemma cauchyHeatKernel1D_le_two_mul_one_add_sq {s : ℝ} (hs : 0 < s) (x y z : ℝ) :
    cauchyHeatKernel1D (y - z) s ≤
      2 * (1 + ((x - y) / s) ^ 2) * cauchyHeatKernel1D (x - z) s := by
  rw [cauchyHeatKernel1D_eq_div hs.ne', cauchyHeatKernel1D_eq_div hs.ne']
  have hdy : 0 < Real.pi * (s ^ 2 + (y - z) ^ 2) := mul_pos Real.pi_pos (by positivity)
  have hdx : 0 < Real.pi * (s ^ 2 + (x - z) ^ 2) := mul_pos Real.pi_pos (by positivity)
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
  have hpoly : s ^ 2 + (x - z) ^ 2 ≤
      2 * (1 + ((x - y) / s) ^ 2) * (s ^ 2 + (y - z) ^ 2) := by
    rw [div_pow]
    have h1 : 0 ≤ ((x - y) - (y - z)) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ 2 * (y - z) ^ 2 * (x - y) ^ 2 / s ^ 2 := by positivity
    have h3 : 2 * (1 + (x - y) ^ 2 / s ^ 2) * (s ^ 2 + (y - z) ^ 2) - (s ^ 2 + (x - z) ^ 2) =
        s ^ 2 + ((x - y) - (y - z)) ^ 2 + 2 * (y - z) ^ 2 * (x - y) ^ 2 / s ^ 2 := by
      field_simp [hs2.ne']
      ring
    linarith
  rw [show 2 * (1 + ((x - y) / s) ^ 2) * (s / (Real.pi * (s ^ 2 + (x - z) ^ 2))) =
      (2 * (1 + ((x - y) / s) ^ 2) * s) / (Real.pi * (s ^ 2 + (x - z) ^ 2)) by ring]
  rw [div_le_div_iff₀ hdy hdx]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hspi : 0 < s * Real.pi := mul_pos hs hpi
  nlinarith

/-- Pointwise Jensen bound on logarithmic spatial increments of a Widder-represented positive
solution. -/
private lemma log_diff_ge_integral_log_cauchyHeatKernel1D {s : ℝ} (hs : 0 < s)
    {w : ℝ → ℝ} (hw_nn : ∀ z : ℝ, 0 ≤ w z)
    {x y ux uy : ℝ} (hux_pos : 0 < ux) (huy_pos : 0 < uy)
    (hx_int : Integrable (fun z ↦ cauchyHeatKernel1D (x - z) s * w z) volume)
    (hy_int : Integrable (fun z ↦ cauchyHeatKernel1D (y - z) s * w z) volume)
    (hx_eq : ux = ∫ z, cauchyHeatKernel1D (x - z) s * w z)
    (hy_eq : uy = ∫ z, cauchyHeatKernel1D (y - z) s * w z) :
    (∫ z, (cauchyHeatKernel1D (x - z) s * w z / ux) *
        (Real.log (cauchyHeatKernel1D (y - z) s) - Real.log (cauchyHeatKernel1D (x - z) s))) ≤
      Real.log uy - Real.log ux := by
  let p : ℝ → ℝ := fun z ↦ cauchyHeatKernel1D (x - z) s * w z / ux
  let g : ℝ → ℝ := fun z ↦
    Real.log (cauchyHeatKernel1D (y - z) s) - Real.log (cauchyHeatKernel1D (x - z) s)
  let M : ℝ := 2 * (1 + ((x - y) / s) ^ 2)
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hp_nn : ∀ z : ℝ, 0 ≤ p z := fun z ↦
    div_nonneg (mul_nonneg (cauchyHeatKernel1D_pos hs _).le (hw_nn z)) hux_pos.le
  have hp_int : Integrable p volume := hx_int.div_const ux
  have hp_one : ∫ z, p z = 1 := by
    dsimp [p]
    rw [integral_div, ← hx_eq, div_self hux_pos.ne']
  have hg_bdd : ∀ z : ℝ, |g z| ≤ Real.log M := by
    intro z
    have hkx : 0 < cauchyHeatKernel1D (x - z) s := cauchyHeatKernel1D_pos hs _
    have hky : 0 < cauchyHeatKernel1D (y - z) s := cauchyHeatKernel1D_pos hs _
    have hup : cauchyHeatKernel1D (y - z) s / cauchyHeatKernel1D (x - z) s ≤ M :=
      (div_le_iff₀ hkx).mpr (cauchyHeatKernel1D_le_two_mul_one_add_sq hs x y z)
    have hlo : M⁻¹ ≤ cauchyHeatKernel1D (y - z) s / cauchyHeatKernel1D (x - z) s := by
      have hswap := cauchyHeatKernel1D_le_two_mul_one_add_sq hs y x z
      have hMeq : 2 * (1 + ((y - x) / s) ^ 2) = M := by dsimp [M]; ring
      rw [hMeq] at hswap
      rw [le_div_iff₀ hkx, ← div_eq_inv_mul, div_le_iff₀ hM_pos, mul_comm]
      exact hswap
    have hg_eq : g z = Real.log (cauchyHeatKernel1D (y - z) s / cauchyHeatKernel1D (x - z) s) :=
      (Real.log_div hky.ne' hkx.ne').symm
    rw [hg_eq, abs_le]
    refine ⟨?_, Real.log_le_log (div_pos hky hkx) hup⟩
    rw [← Real.log_inv]
    exact Real.log_le_log (inv_pos.mpr hM_pos) hlo
  have hg_cont : Continuous g := by
    dsimp [g]
    have h1 : Continuous fun z : ℝ ↦ cauchyHeatKernel1D (y - z) s := by
      simp_rw [cauchyHeatKernel1D_eq_div hs.ne']
      refine continuous_const.div ?_ fun z ↦ mul_ne_zero Real.pi_ne_zero (by positivity)
      fun_prop
    have h2 : Continuous fun z : ℝ ↦ cauchyHeatKernel1D (x - z) s := by
      simp_rw [cauchyHeatKernel1D_eq_div hs.ne']
      refine continuous_const.div ?_ fun z ↦ mul_ne_zero Real.pi_ne_zero (by positivity)
      fun_prop
    exact (h1.log fun z ↦ (cauchyHeatKernel1D_pos hs _).ne').sub
      (h2.log fun z ↦ (cauchyHeatKernel1D_pos hs _).ne')
  have hpg_int : Integrable (fun z ↦ p z * g z) volume := by
    refine (hp_int.mul_const (Real.log M)).mono' (hp_int.aestronglyMeasurable.mul
      hg_cont.aestronglyMeasurable) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nn z)]
    exact mul_le_mul_of_nonneg_left (hg_bdd z) (hp_nn z)
  let q : ℝ → ℝ := fun z ↦ cauchyHeatKernel1D (y - z) s * w z / uy
  have hq_int : Integrable q volume := hy_int.div_const uy
  have hq_one : ∫ z, q z = 1 := by
    dsimp [q]
    rw [integral_div, ← hy_eq, div_self huy_pos.ne']
  have hpt : ∀ z : ℝ, p z * g z - p z * (Real.log uy - Real.log ux) ≤ q z - p z := by
    intro z
    have hkx : 0 < cauchyHeatKernel1D (x - z) s := cauchyHeatKernel1D_pos hs _
    have hky : 0 < cauchyHeatKernel1D (y - z) s := cauchyHeatKernel1D_pos hs _
    let r : ℝ := (cauchyHeatKernel1D (y - z) s / cauchyHeatKernel1D (x - z) s) * (ux / uy)
    have hr_pos : 0 < r := by positivity
    have hlog_r : Real.log r = g z - (Real.log uy - Real.log ux) := by
      dsimp [r, g]
      rw [Real.log_mul (div_pos hky hkx).ne' (div_pos hux_pos huy_pos).ne',
        Real.log_div hky.ne' hkx.ne', Real.log_div hux_pos.ne' huy_pos.ne']
      ring
    have hpr : p z * r = q z := by
      dsimp [p, q, r]
      field_simp [hkx.ne', hux_pos.ne', huy_pos.ne']
    have hle := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hr_pos) (hp_nn z)
    calc p z * g z - p z * (Real.log uy - Real.log ux)
        = p z * Real.log r := by rw [hlog_r]; ring
      _ ≤ p z * (r - 1) := hle
      _ = q z - p z := by rw [mul_sub, mul_one, hpr]
  have hint_le : (∫ z, p z * g z - p z * (Real.log uy - Real.log ux)) ≤ ∫ z, q z - p z :=
    integral_mono (hpg_int.sub (hp_int.mul_const _)) (hq_int.sub hp_int) hpt
  have hsub1 : (∫ z, p z * g z - p z * (Real.log uy - Real.log ux)) =
      (∫ z, p z * g z) - (Real.log uy - Real.log ux) := by
    rw [integral_sub hpg_int (hp_int.mul_const _), integral_mul_const, hp_one, one_mul]
  have hsub2 : (∫ z, q z - p z) = 0 := by
    rw [integral_sub hq_int hp_int, hq_one, hp_one, sub_self]
  rw [hsub1, hsub2] at hint_le
  linarith

/-- Uniform-in-$z$ integrable envelope for the symmetric second difference of
$y \mapsto \log k(y - z, s)$ on $(0, \infty)$. -/
private lemma secondDiff_log_cauchyHeatKernel1D_uniform_bound {s : ℝ} (hs : 0 < s) (x : ℝ) :
    let B : ℝ → ℝ := fun h ↦
      if h ≤ s / 2 then 4 / s ^ 2 else 2 * Real.log (2 * (1 + (h / s) ^ 2)) / h ^ 2
    IntegrableOn B (Ioi 0) volume ∧
      ∀ z : ℝ, ∀ h : ℝ, 0 < h →
        |(Real.log (cauchyHeatKernel1D (x + h - z) s) +
            Real.log (cauchyHeatKernel1D (x - h - z) s) -
            2 * Real.log (cauchyHeatKernel1D (x - z) s)) / h ^ 2| ≤ B h := by
  intro B
  refine ⟨?_, ?_⟩
  · have hsplit : Ioi (0 : ℝ) = Ioc 0 (s / 2) ∪ Ioi (s / 2) :=
      (Ioc_union_Ioi_eq_Ioi (half_pos hs).le).symm
    rw [hsplit]
    refine IntegrableOn.union ?_ ?_
    · have hconst : IntegrableOn (fun _ : ℝ ↦ 4 / s ^ 2) (Ioc 0 (s / 2)) volume :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      exact hconst.congr_fun (fun h hh ↦ by simp [B, hh.2]) measurableSet_Ioc
    · have hrpow : IntegrableOn (fun h : ℝ ↦ (16 / Real.sqrt s) * h ^ (-(3 / 2 : ℝ)))
          (Ioi (s / 2)) volume :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) (half_pos hs)).const_mul _
      refine hrpow.mono' ?_ ?_
      · have hcont : ContinuousOn (fun h : ℝ ↦ 2 * Real.log (2 * (1 + (h / s) ^ 2)) / h ^ 2)
            (Ioi (s / 2)) := by
          refine ContinuousOn.div ?_ (by fun_prop) fun h (hh : s / 2 < h) ↦ ?_
          · refine continuousOn_const.mul (ContinuousOn.log ?_ fun h _ ↦ by positivity)
            fun_prop
          · exact pow_ne_zero 2 (lt_trans (half_pos hs) hh).ne'
        exact hcont.aestronglyMeasurable measurableSet_Ioi
          |>.congr (Filter.eventuallyEq_of_mem (ae_restrict_mem measurableSet_Ioi)
            fun h (hh : s / 2 < h) ↦ by simp [B, not_le.mpr hh])
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with h (hh : s / 2 < h)
        have hh0 : 0 < h := lt_trans (half_pos hs) hh
        simp only [B, not_le.mpr hh, ↓reduceIte, Real.norm_eq_abs]
        have harg_ge : 1 ≤ 2 * (1 + (h / s) ^ 2) := by
          have : 0 ≤ (h / s) ^ 2 := sq_nonneg _
          linarith
        have hnonneg : 0 ≤ 2 * Real.log (2 * (1 + (h / s) ^ 2)) / h ^ 2 :=
          div_nonneg (mul_nonneg zero_le_two (Real.log_nonneg harg_ge)) (sq_nonneg h)
        rw [abs_of_nonneg hnonneg]
        let q : ℝ := 2 * Real.sqrt (h / s)
        have hq_pos : 0 < q := mul_pos zero_lt_two (Real.sqrt_pos.mpr (div_pos hh0 hs))
        have hq4 : q ^ 4 = 16 * (h / s) ^ 2 := by
          dsimp [q]
          calc (2 * Real.sqrt (h / s)) ^ 4
              = ((2 * Real.sqrt (h / s)) ^ 2) ^ 2 := by ring
            _ = (4 * (Real.sqrt (h / s)) ^ 2) ^ 2 := by ring
            _ = (4 * (h / s)) ^ 2 := by rw [Real.sq_sqrt (div_pos hh0 hs).le]
            _ = 16 * (h / s) ^ 2 := by ring
        have hhalf_lt : 1 / 2 < h / s := by
          rw [div_lt_div_iff₀ zero_lt_two hs]
          linarith
        have h1_lt : 1 < 4 * (h / s) ^ 2 := by nlinarith
        have hle_q4 : 2 * (1 + (h / s) ^ 2) ≤ q ^ 4 := by
          rw [hq4]
          nlinarith
        have hlog_le : Real.log (2 * (1 + (h / s) ^ 2)) ≤ 4 * q := by
          calc Real.log (2 * (1 + (h / s) ^ 2))
              ≤ Real.log (q ^ 4) := Real.log_le_log (by positivity) hle_q4
            _ = 4 * Real.log q := by rw [Real.log_pow]; norm_num
            _ ≤ 4 * (q - 1) := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hq_pos)
                (by norm_num)
            _ ≤ 4 * q := by linarith
        have hsqrt_div : q / h ^ 2 = (2 / Real.sqrt s) * h ^ (-(3 / 2 : ℝ)) := by
          dsimp [q]
          rw [Real.sqrt_div hh0.le, Real.sqrt_eq_rpow]
          have hrp : h ^ ((1 : ℝ) / 2) / h ^ 2 = h ^ (-(3 / 2 : ℝ)) := by
            rw [← Real.rpow_natCast h 2, ← Real.rpow_sub hh0]
            norm_num
          calc 2 * (h ^ (1 / 2 : ℝ) / Real.sqrt s) / h ^ 2
              = (2 / Real.sqrt s) * (h ^ ((1 : ℝ) / 2) / h ^ 2) := by ring
            _ = (2 / Real.sqrt s) * h ^ (-(3 / 2 : ℝ)) := by rw [hrp]
        calc 2 * Real.log (2 * (1 + (h / s) ^ 2)) / h ^ 2
            ≤ 2 * (4 * q) / h ^ 2 := by gcongr
          _ = 8 * (q / h ^ 2) := by ring
          _ = (16 / Real.sqrt s) * h ^ (-(3 / 2 : ℝ)) := by rw [hsqrt_div]; ring
  · intro z h hh
    let w : ℝ := x - z
    let Q : ℝ := ((s ^ 2 + (w + h) ^ 2) * (s ^ 2 + (w - h) ^ 2)) / (s ^ 2 + w ^ 2) ^ 2
    have hd_pos : 0 < s ^ 2 + w ^ 2 := by positivity
    have hd1_pos : 0 < s ^ 2 + (w + h) ^ 2 := by positivity
    have hd2_pos : 0 < s ^ 2 + (w - h) ^ 2 := by positivity
    have hQ_pos : 0 < Q := by dsimp [Q]; positivity
    have hnum_eq : Real.log (cauchyHeatKernel1D (x + h - z) s) +
        Real.log (cauchyHeatKernel1D (x - h - z) s) -
        2 * Real.log (cauchyHeatKernel1D (x - z) s) = -Real.log Q := by
      have hk1 : cauchyHeatKernel1D (x + h - z) s = s / (Real.pi * (s ^ 2 + (w + h) ^ 2)) := by
        rw [cauchyHeatKernel1D_eq_div hs.ne']; dsimp [w]; ring_nf
      have hk2 : cauchyHeatKernel1D (x - h - z) s = s / (Real.pi * (s ^ 2 + (w - h) ^ 2)) := by
        rw [cauchyHeatKernel1D_eq_div hs.ne']; dsimp [w]; ring_nf
      have hk0 : cauchyHeatKernel1D (x - z) s = s / (Real.pi * (s ^ 2 + w ^ 2)) :=
        cauchyHeatKernel1D_eq_div hs.ne' w
      rw [hk1, hk2, hk0,
        Real.log_div hs.ne' (mul_pos Real.pi_pos hd1_pos).ne',
        Real.log_div hs.ne' (mul_pos Real.pi_pos hd2_pos).ne',
        Real.log_div hs.ne' (mul_pos Real.pi_pos hd_pos).ne',
        Real.log_mul Real.pi_pos.ne' hd1_pos.ne',
        Real.log_mul Real.pi_pos.ne' hd2_pos.ne',
        Real.log_mul Real.pi_pos.ne' hd_pos.ne']
      dsimp [Q]
      rw [Real.log_div (mul_pos hd1_pos hd2_pos).ne' (pow_ne_zero 2 hd_pos.ne'),
        Real.log_mul hd1_pos.ne' hd2_pos.ne', Real.log_pow]
      push_cast
      ring
    rw [hnum_eq, abs_div, abs_neg, abs_of_pos (sq_pos_of_pos hh)]
    have hQ_ident : Q = 1 + (2 * (s ^ 2 - w ^ 2) * h ^ 2 + h ^ 4) / (s ^ 2 + w ^ 2) ^ 2 := by
      dsimp [Q]
      field_simp [hd_pos.ne']
      ring
    have hQ_up : Q ≤ (1 + (h / s) ^ 2) ^ 2 := by
      have hle1 : Q ≤ (1 + h ^ 2 / (s ^ 2 + w ^ 2)) ^ 2 := by
        rw [hQ_ident]
        have : (1 + h ^ 2 / (s ^ 2 + w ^ 2)) ^ 2 -
            (1 + (2 * (s ^ 2 - w ^ 2) * h ^ 2 + h ^ 4) / (s ^ 2 + w ^ 2) ^ 2) =
            4 * w ^ 2 * h ^ 2 / (s ^ 2 + w ^ 2) ^ 2 := by
          field_simp [hd_pos.ne']
          ring
        have hnn : 0 ≤ 4 * w ^ 2 * h ^ 2 / (s ^ 2 + w ^ 2) ^ 2 := by positivity
        linarith
      have hle2 : 1 + h ^ 2 / (s ^ 2 + w ^ 2) ≤ 1 + (h / s) ^ 2 := by
        rw [div_pow]
        gcongr
        nlinarith
      exact hle1.trans (pow_le_pow_left₀ (by positivity) hle2 2)
    by_cases hle : h ≤ s / 2
    · simp only [B, hle, ↓reduceIte]
      have hlog_up : Real.log Q ≤ 4 * (h / s) ^ 2 := by
        calc Real.log Q
            ≤ Real.log ((1 + (h / s) ^ 2) ^ 2) := Real.log_le_log hQ_pos hQ_up
          _ = 2 * Real.log (1 + (h / s) ^ 2) := by rw [Real.log_pow]; norm_num
          _ ≤ 2 * ((1 + (h / s) ^ 2) - 1) := mul_le_mul_of_nonneg_left
              (Real.log_le_sub_one_of_pos (by positivity)) zero_le_two
          _ ≤ 4 * (h / s) ^ 2 := by nlinarith [sq_nonneg (h / s)]
      let u : ℝ := 2 * (h / s) ^ 2
      have hu_nn : 0 ≤ u := by dsimp [u]; positivity
      have hu_half : u ≤ 1 / 2 := by
        dsimp [u]
        have hhs : h / s ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hs zero_lt_two]
          linarith
        nlinarith [div_nonneg hh.le hs.le]
      have h1u_pos : 0 < 1 - u := by linarith
      have hQ_lo : 1 - u ≤ Q := by
        rw [hQ_ident]
        dsimp [u]
        rw [div_pow]
        have hdiff : (1 + (2 * (s ^ 2 - w ^ 2) * h ^ 2 + h ^ 4) / (s ^ 2 + w ^ 2) ^ 2) -
            (1 - 2 * (h ^ 2 / s ^ 2)) =
            (2 * s ^ 2 * w ^ 2 * h ^ 2 + 4 * s ^ 4 * h ^ 2 + 2 * w ^ 4 * h ^ 2 + s ^ 2 * h ^ 4) /
              (s ^ 2 * (s ^ 2 + w ^ 2) ^ 2) := by
          field_simp [(sq_pos_of_pos hs).ne', hd_pos.ne']
          ring
        have hnn : 0 ≤ (2 * s ^ 2 * w ^ 2 * h ^ 2 + 4 * s ^ 4 * h ^ 2 + 2 * w ^ 4 * h ^ 2 +
            s ^ 2 * h ^ 4) / (s ^ 2 * (s ^ 2 + w ^ 2) ^ 2) := by positivity
        linarith
      have hlog_lo : -Real.log Q ≤ 4 * (h / s) ^ 2 := by
        have hinv_le : (1 - u)⁻¹ ≤ 1 + 2 * u := by
          rw [inv_le_iff_one_le_mul₀' h1u_pos]
          nlinarith
        calc -Real.log Q
            ≤ -Real.log (1 - u) := neg_le_neg (Real.log_le_log h1u_pos hQ_lo)
          _ = Real.log ((1 - u)⁻¹) := (Real.log_inv (1 - u)).symm
          _ ≤ (1 - u)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u_pos)
          _ ≤ 2 * u := by linarith
          _ = 4 * (h / s) ^ 2 := by dsimp [u]; ring
      have habs_log : |Real.log Q| ≤ 4 * (h / s) ^ 2 :=
        abs_le.mpr ⟨by linarith, hlog_up⟩
      calc |Real.log Q| / h ^ 2
          ≤ (4 * (h / s) ^ 2) / h ^ 2 := by gcongr
        _ = 4 / s ^ 2 := by
          rw [div_pow]
          field_simp [(sq_pos_of_pos hh).ne', (sq_pos_of_pos hs).ne']
    · simp only [B, hle, ↓reduceIte]
      have hlog_up : Real.log Q ≤ 2 * Real.log (2 * (1 + (h / s) ^ 2)) := by
        have h2 : (1 + (h / s) ^ 2) ^ 2 ≤ (2 * (1 + (h / s) ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (h / s)]) 2
        calc Real.log Q
            ≤ Real.log ((2 * (1 + (h / s) ^ 2)) ^ 2) := Real.log_le_log hQ_pos (hQ_up.trans h2)
          _ = 2 * Real.log (2 * (1 + (h / s) ^ 2)) := by rw [Real.log_pow]; norm_num
      have hpoly1 : s ^ 2 + w ^ 2 ≤ 2 * (1 + (h / s) ^ 2) * (s ^ 2 + (w + h) ^ 2) := by
        rw [div_pow]
        have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
        have hdiff : 2 * (1 + h ^ 2 / s ^ 2) * (s ^ 2 + (w + h) ^ 2) - (s ^ 2 + w ^ 2) =
            s ^ 2 + (w + 2 * h) ^ 2 - 2 * h ^ 2 + 2 * (h ^ 2 / s ^ 2) * s ^ 2 +
              2 * (w + h) ^ 2 * h ^ 2 / s ^ 2 := by
          field_simp [hs2.ne']
          ring
        have hsimp : 2 * (h ^ 2 / s ^ 2) * s ^ 2 = 2 * h ^ 2 := by field_simp [hs2.ne']
        have hnn1 : 0 ≤ (w + 2 * h) ^ 2 := sq_nonneg _
        have hnn2 : 0 ≤ 2 * (w + h) ^ 2 * h ^ 2 / s ^ 2 := by positivity
        linarith
      have hpoly2 : s ^ 2 + w ^ 2 ≤ 2 * (1 + (h / s) ^ 2) * (s ^ 2 + (w - h) ^ 2) := by
        rw [div_pow]
        have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
        have hdiff : 2 * (1 + h ^ 2 / s ^ 2) * (s ^ 2 + (w - h) ^ 2) - (s ^ 2 + w ^ 2) =
            s ^ 2 + (w - 2 * h) ^ 2 - 2 * h ^ 2 + 2 * (h ^ 2 / s ^ 2) * s ^ 2 +
              2 * (w - h) ^ 2 * h ^ 2 / s ^ 2 := by
          field_simp [hs2.ne']
          ring
        have hsimp : 2 * (h ^ 2 / s ^ 2) * s ^ 2 = 2 * h ^ 2 := by field_simp [hs2.ne']
        have hnn1 : 0 ≤ (w - 2 * h) ^ 2 := sq_nonneg _
        have hnn2 : 0 ≤ 2 * (w - h) ^ 2 * h ^ 2 / s ^ 2 := by positivity
        linarith
      have hQ_lo : ((2 * (1 + (h / s) ^ 2)) ^ 2)⁻¹ ≤ Q := by
        dsimp [Q]
        have hpos_M : 0 < (2 * (1 + (h / s) ^ 2)) ^ 2 := by positivity
        have hpos_den : 0 < (s ^ 2 + w ^ 2) ^ 2 := by positivity
        rw [le_div_iff₀ hpos_den, ← div_eq_inv_mul, div_le_iff₀ hpos_M]
        have hmul := mul_le_mul hpoly1 hpoly2 hd_pos.le (by positivity)
        calc (s ^ 2 + w ^ 2) ^ 2 = (s ^ 2 + w ^ 2) * (s ^ 2 + w ^ 2) := sq _
          _ ≤ (2 * (1 + (h / s) ^ 2) * (s ^ 2 + (w + h) ^ 2)) *
                (2 * (1 + (h / s) ^ 2) * (s ^ 2 + (w - h) ^ 2)) := hmul
          _ = ((s ^ 2 + (w + h) ^ 2) * (s ^ 2 + (w - h) ^ 2)) *
                (2 * (1 + (h / s) ^ 2)) ^ 2 := by ring
      have hlog_lo : -Real.log Q ≤ 2 * Real.log (2 * (1 + (h / s) ^ 2)) := by
        calc -Real.log Q
            ≤ -Real.log (((2 * (1 + (h / s) ^ 2)) ^ 2)⁻¹) :=
              neg_le_neg (Real.log_le_log (by positivity) hQ_lo)
          _ = Real.log ((2 * (1 + (h / s) ^ 2)) ^ 2) := by rw [Real.log_inv, neg_neg]
          _ = 2 * Real.log (2 * (1 + (h / s) ^ 2)) := by rw [Real.log_pow]; norm_num
      have habs_log : |Real.log Q| ≤ 2 * Real.log (2 * (1 + (h / s) ^ 2)) :=
        abs_le.mpr ⟨by linarith, hlog_up⟩
      gcongr

/-! ### Sharp nonlocal Li–Yau inequality and strong-solution corollaries -/

/-- Sharp nonlocal Li–Yau inequality for positive classical solutions of the one-dimensional
fractional heat equation on $\mathbb{R} \times (0, T)$: $\log u(\cdot, t)$ lies in the Cauchy tail
space, admits a pointwise principal-value half-Laplacian, and satisfies
$-(-\Delta)^{1/2} \log u(x, t) \ge -2 / t$. -/
theorem liYauLogFracHeat_sharp_classical {u : ℝ → ℝ → ℝ} {T : ℝ}
    (hu : IsClassicalFracHeatSolution1D u T)
    (hpos : ∀ x : ℝ, ∀ t ∈ Ioo 0 T, 0 < u x t)
    (x : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    MemCauchyTail1D (fun y ↦ Real.log (u y t)) ∧
      HasPVHalfLaplacian1DAt (fun y ↦ Real.log (u y t)) x
        (pvHalfLaplacian1D (fun y ↦ Real.log (u y t)) x) ∧
      -2 / t ≤ -pvHalfLaplacian1D (fun y ↦ Real.log (u y t)) x := by
  let f : ℝ → ℝ := fun y ↦ Real.log (u y t)
  have hf_c2 : ContDiff ℝ 2 f := (hu.contDiff_space ht).log fun y ↦ (hpos y t ht).ne'
  have hf_tail : MemCauchyTail1D f := by
    let τ₀ : ℝ := t / 2
    let s₀ : ℝ := t - τ₀
    have hτ₀ : 0 < τ₀ := half_pos ht.1
    have hs₀ : 0 < s₀ := by dsimp [s₀, τ₀]; linarith [ht.1]
    have hτ₀_mem : τ₀ ∈ Ioo 0 T := ⟨hτ₀, by dsimp [τ₀]; linarith [ht.1, ht.2]⟩
    have hv₀ : IsStrongFracHeatSolution1D u τ₀ T := hu.isStrongFracHeatSolution1D hτ₀
    have hv₀_nn : ∀ z : ℝ, ∀ r ∈ Ico τ₀ T, 0 ≤ u z r := fun z r hr ↦
      (hpos z r ⟨lt_of_lt_of_le hτ₀ hr.1, hr.2⟩).le
    have ht_ioo : t ∈ Ioo τ₀ T := ⟨by dsimp [τ₀]; linarith [ht.1], ht.2⟩
    have hu0_eq : u 0 t = ∫ z, cauchyHeatKernel1D (0 - z) s₀ * u z τ₀ :=
      eq_integral_cauchyHeatKernel1D_of_isStrongFracHeatSolution1D hv₀ hv₀_nn 0 ht_ioo
    have hu0_int : Integrable (fun z ↦ cauchyHeatKernel1D (0 - z) s₀ * u z τ₀) volume :=
      integrable_cauchyHeatKernel1D_mul_of_isStrongFracHeatSolution1D hv₀ hv₀_nn le_rfl ht_ioo.1
        ht.2 0
    let K : ℝ := max 1 (1 / s₀ ^ 2)
    have hK_ge1 : 1 ≤ K := le_max_left _ _
    let C₀ : ℝ := |Real.log (u 0 t)| + Real.log (2 * K)
    have hdom_tail : MemCauchyTail1D (fun y ↦ C₀ + Real.log (1 + y ^ 2)) :=
      (memCauchyTail1D_const C₀).add memCauchyTail1D_log_one_add_sq
    rw [memCauchyTail1D_iff]
    refine hdom_tail.integrable.mono'
      (hf_c2.continuous.div (by fun_prop) fun y ↦ by positivity).aestronglyMeasurable ?_
    filter_upwards with y
    have huy_eq : u y t = ∫ z, cauchyHeatKernel1D (y - z) s₀ * u z τ₀ :=
      eq_integral_cauchyHeatKernel1D_of_isStrongFracHeatSolution1D hv₀ hv₀_nn y ht_ioo
    have huy_int : Integrable (fun z ↦ cauchyHeatKernel1D (y - z) s₀ * u z τ₀) volume :=
      integrable_cauchyHeatKernel1D_mul_of_isStrongFracHeatSolution1D hv₀ hv₀_nn le_rfl ht_ioo.1
        ht.2 y
    let My : ℝ := 2 * (1 + ((0 - y) / s₀) ^ 2)
    have hMy_pos : 0 < My := by dsimp [My]; positivity
    have huy_le : u y t ≤ My * u 0 t := by
      rw [huy_eq, hu0_eq, ← integral_const_mul]
      refine integral_mono huy_int (hu0_int.const_mul My) fun z ↦ ?_
      have hk := cauchyHeatKernel1D_le_two_mul_one_add_sq hs₀ 0 y z
      have h := mul_le_mul_of_nonneg_right hk (hv₀_nn z τ₀ ⟨le_rfl, hτ₀_mem.2⟩)
      simpa [My, mul_assoc] using h
    have hu0_le : u 0 t ≤ My * u y t := by
      rw [hu0_eq, huy_eq, ← integral_const_mul]
      refine integral_mono hu0_int (huy_int.const_mul My) fun z ↦ ?_
      have hk := cauchyHeatKernel1D_le_two_mul_one_add_sq hs₀ y 0 z
      have hMy_eq : 2 * (1 + ((y - 0) / s₀) ^ 2) = My := by dsimp [My]; ring
      rw [hMy_eq] at hk
      have h := mul_le_mul_of_nonneg_right hk (hv₀_nn z τ₀ ⟨le_rfl, hτ₀_mem.2⟩)
      simpa [mul_assoc] using h
    have hlog_up : Real.log (u y t) ≤ Real.log (u 0 t) + Real.log My := by
      calc Real.log (u y t) ≤ Real.log (My * u 0 t) :=
            Real.log_le_log (hpos y t ht) huy_le
        _ = Real.log My + Real.log (u 0 t) := Real.log_mul hMy_pos.ne' (hpos 0 t ht).ne'
        _ = Real.log (u 0 t) + Real.log My := add_comm _ _
    have hlog_lo : Real.log (u 0 t) - Real.log My ≤ Real.log (u y t) := by
      have h := Real.log_le_log (hpos 0 t ht) hu0_le
      rw [Real.log_mul hMy_pos.ne' (hpos y t ht).ne'] at h
      linarith
    have hMy_le : My ≤ 2 * K * (1 + y ^ 2) := by
      dsimp [My]
      have hys : ((0 - y) / s₀) ^ 2 ≤ K * y ^ 2 := by
        rw [zero_sub, div_pow, neg_sq, div_eq_mul_inv]
        have hinv : (s₀ ^ 2)⁻¹ ≤ K := le_max_of_le_right (by rw [one_div])
        nlinarith [sq_nonneg y]
      nlinarith [hK_ge1]
    have hlogMy_le : Real.log My ≤ Real.log (2 * K) + Real.log (1 + y ^ 2) := by
      calc Real.log My
          ≤ Real.log (2 * K * (1 + y ^ 2)) := Real.log_le_log hMy_pos hMy_le
        _ = Real.log (2 * K) + Real.log (1 + y ^ 2) :=
            Real.log_mul (by positivity) (by positivity)
    have habs_f : |f y| ≤ C₀ + Real.log (1 + y ^ 2) := by
      dsimp [f, C₀]
      rw [abs_le]
      have := le_abs_self (Real.log (u 0 t))
      have := neg_abs_le (Real.log (u 0 t))
      exact ⟨by linarith, by linarith⟩
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 1 + y ^ 2)]
    gcongr
  have hpv_at : HasPVHalfLaplacian1DAt f x (pvHalfLaplacian1D f x) :=
    hf_c2.hasPVHalfLaplacian1DAt_of_memCauchyTail1D hf_tail x
  refine ⟨hf_tail, hpv_at, ?_⟩
  have hf_sd : IntegrableOn (fun h ↦ (f (x + h) + f (x - h) - 2 * f x) / h ^ 2) (Ioi 0) volume :=
    hf_c2.integrableOn_secondDiff_of_memCauchyTail1D hf_tail x
  have hpv_eq : -pvHalfLaplacian1D f x =
      Real.pi⁻¹ * ∫ h in Ioi 0, (f (x + h) + f (x - h) - 2 * f x) / h ^ 2 := by
    rw [pvHalfLaplacian1D_eq_neg_pi_inv_mul_integral_Ioi hf_c2.continuous.locallyIntegrable
      hf_tail hf_sd]
    ring
  have hbound_tau : ∀ τ ∈ Ioo 0 t, -2 / (t - τ) ≤ -pvHalfLaplacian1D f x := by
    intro τ hτ
    let s : ℝ := t - τ
    have hs : 0 < s := sub_pos.mpr hτ.2
    have hv : IsStrongFracHeatSolution1D u τ T := hu.isStrongFracHeatSolution1D hτ.1
    have hv_nn : ∀ z : ℝ, ∀ r ∈ Ico τ T, 0 ≤ u z r := fun z r hr ↦
      (hpos z r ⟨lt_of_lt_of_le hτ.1 hr.1, hr.2⟩).le
    have ht_ioo : t ∈ Ioo τ T := ⟨hτ.2, ht.2⟩
    have hrep : ∀ y : ℝ, u y t = ∫ z, cauchyHeatKernel1D (y - z) s * u z τ := fun y ↦
      eq_integral_cauchyHeatKernel1D_of_isStrongFracHeatSolution1D hv hv_nn y ht_ioo
    have hint : ∀ y : ℝ, Integrable (fun z ↦ cauchyHeatKernel1D (y - z) s * u z τ) volume :=
      fun y ↦ integrable_cauchyHeatKernel1D_mul_of_isStrongFracHeatSolution1D hv hv_nn le_rfl
        hτ.2 ht.2 y
    let p : ℝ → ℝ := fun z ↦ cauchyHeatKernel1D (x - z) s * u z τ / u x t
    have hp_nn : ∀ z : ℝ, 0 ≤ p z := fun z ↦
      div_nonneg (mul_nonneg (cauchyHeatKernel1D_pos hs _).le
        (hv_nn z τ ⟨le_rfl, hτ.2.trans ht.2⟩)) (hpos x t ht).le
    have hp_int : Integrable p volume := (hint x).div_const (u x t)
    have hp_one : ∫ z, p z = 1 := by
      dsimp [p]
      rw [integral_div, ← hrep x, div_self (hpos x t ht).ne']
    let sdK : ℝ → ℝ → ℝ := fun z h ↦
      (Real.log (cauchyHeatKernel1D (x + h - z) s) +
        Real.log (cauchyHeatKernel1D (x - h - z) s) -
        2 * Real.log (cauchyHeatKernel1D (x - z) s)) / h ^ 2
    obtain ⟨hB_int, hB_bd⟩ := secondDiff_log_cauchyHeatKernel1D_uniform_bound hs x
    let μh : Measure ℝ := volume.restrict (Ioi 0)
    have hprod_dom : Integrable (fun q : ℝ × ℝ ↦
        (if q.1 ≤ s / 2 then 4 / s ^ 2 else 2 * Real.log (2 * (1 + (q.1 / s) ^ 2)) / q.1 ^ 2) *
          p q.2) (μh.prod volume) :=
      hB_int.mul_prod hp_int
    have hsdK_meas : Measurable fun q : ℝ × ℝ ↦ sdK q.2 q.1 := by
      dsimp [sdK]
      simp_rw [cauchyHeatKernel1D_def]
      fun_prop
    have hprod_int : Integrable (fun q : ℝ × ℝ ↦ p q.2 * sdK q.2 q.1) (μh.prod volume) := by
      refine hprod_dom.mono' ?_ ?_
      · exact (hp_int.aestronglyMeasurable.comp_snd).mul hsdK_meas.aestronglyMeasurable
      · have hset_meas : MeasurableSet {q : ℝ × ℝ | q.1 ∈ Ioi (0 : ℝ)} :=
          measurableSet_Ioi.preimage measurable_fst
        have hae_prod : ∀ᵐ q : ℝ × ℝ ∂(μh.prod volume), q.1 ∈ Ioi (0 : ℝ) := by
          rw [Measure.ae_prod_iff_ae_ae hset_meas]
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
          exact Filter.Eventually.of_forall fun _ ↦ hh
        filter_upwards [hae_prod] with ⟨h, z⟩ hh
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nn z), mul_comm]
        exact mul_le_mul_of_nonneg_right (hB_bd z h hh) (hp_nn z)
    have hpt_h : ∀ h : ℝ, 0 < h →
        (∫ z, p z * sdK z h) ≤ (f (x + h) + f (x - h) - 2 * f x) / h ^ 2 := by
      intro h hh
      have hj_plus := log_diff_ge_integral_log_cauchyHeatKernel1D hs
        (fun z ↦ hv_nn z τ ⟨le_rfl, hτ.2.trans ht.2⟩) (hpos x t ht) (hpos (x + h) t ht)
        (hint x) (hint (x + h)) (hrep x) (hrep (x + h))
      have hj_minus := log_diff_ge_integral_log_cauchyHeatKernel1D hs
        (fun z ↦ hv_nn z τ ⟨le_rfl, hτ.2.trans ht.2⟩) (hpos x t ht) (hpos (x - h) t ht)
        (hint x) (hint (x - h)) (hrep x) (hrep (x - h))
      have hint_plus : Integrable (fun z ↦ p z * (Real.log (cauchyHeatKernel1D (x + h - z) s) -
          Real.log (cauchyHeatKernel1D (x - z) s))) volume := by
        let M1 := 2 * (1 + ((x - (x + h)) / s) ^ 2)
        have hcont1 : Continuous fun z : ℝ ↦ Real.log (cauchyHeatKernel1D (x + h - z) s) -
            Real.log (cauchyHeatKernel1D (x - z) s) := by
          simp_rw [cauchyHeatKernel1D_eq_div hs.ne']
          refine Continuous.sub ?_ ?_
          · exact (continuous_const.div (by fun_prop) fun z ↦
              mul_ne_zero Real.pi_ne_zero (by positivity)).log fun z ↦
              div_ne_zero hs.ne' (mul_ne_zero Real.pi_ne_zero (by positivity))
          · exact (continuous_const.div (by fun_prop) fun z ↦
              mul_ne_zero Real.pi_ne_zero (by positivity)).log fun z ↦
              div_ne_zero hs.ne' (mul_ne_zero Real.pi_ne_zero (by positivity))
        refine (hp_int.mul_const (Real.log M1)).mono'
          (hp_int.aestronglyMeasurable.mul hcont1.aestronglyMeasurable) ?_
        filter_upwards with z
        have hkx : 0 < cauchyHeatKernel1D (x - z) s := cauchyHeatKernel1D_pos hs _
        have hky : 0 < cauchyHeatKernel1D (x + h - z) s := cauchyHeatKernel1D_pos hs _
        have hup := (div_le_iff₀ hkx).mpr (cauchyHeatKernel1D_le_two_mul_one_add_sq hs x (x + h) z)
        have hswap := cauchyHeatKernel1D_le_two_mul_one_add_sq hs (x + h) x z
        have hMeq : 2 * (1 + ((x + h - x) / s) ^ 2) = M1 := by dsimp [M1]; ring
        rw [hMeq] at hswap
        have hM1_pos : 0 < M1 := by dsimp [M1]; positivity
        have hlo : M1⁻¹ ≤ cauchyHeatKernel1D (x + h - z) s / cauchyHeatKernel1D (x - z) s := by
          rw [le_div_iff₀ hkx, ← div_eq_inv_mul, div_le_iff₀ hM1_pos, mul_comm]; exact hswap
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nn z), ← Real.log_div hky.ne' hkx.ne']
        refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, Real.log_le_log (div_pos hky hkx) hup⟩)
          (hp_nn z)
        rw [← Real.log_inv]
        exact Real.log_le_log (inv_pos.mpr hM1_pos) hlo
      have hint_minus : Integrable (fun z ↦ p z * (Real.log (cauchyHeatKernel1D (x - h - z) s) -
          Real.log (cauchyHeatKernel1D (x - z) s))) volume := by
        let M2 := 2 * (1 + ((x - (x - h)) / s) ^ 2)
        have hcont2 : Continuous fun z : ℝ ↦ Real.log (cauchyHeatKernel1D (x - h - z) s) -
            Real.log (cauchyHeatKernel1D (x - z) s) := by
          simp_rw [cauchyHeatKernel1D_eq_div hs.ne']
          refine Continuous.sub ?_ ?_
          · exact (continuous_const.div (by fun_prop) fun z ↦
              mul_ne_zero Real.pi_ne_zero (by positivity)).log fun z ↦
              div_ne_zero hs.ne' (mul_ne_zero Real.pi_ne_zero (by positivity))
          · exact (continuous_const.div (by fun_prop) fun z ↦
              mul_ne_zero Real.pi_ne_zero (by positivity)).log fun z ↦
              div_ne_zero hs.ne' (mul_ne_zero Real.pi_ne_zero (by positivity))
        refine (hp_int.mul_const (Real.log M2)).mono'
          (hp_int.aestronglyMeasurable.mul hcont2.aestronglyMeasurable) ?_
        filter_upwards with z
        have hkx : 0 < cauchyHeatKernel1D (x - z) s := cauchyHeatKernel1D_pos hs _
        have hky : 0 < cauchyHeatKernel1D (x - h - z) s := cauchyHeatKernel1D_pos hs _
        have hup := (div_le_iff₀ hkx).mpr (cauchyHeatKernel1D_le_two_mul_one_add_sq hs x (x - h) z)
        have hswap := cauchyHeatKernel1D_le_two_mul_one_add_sq hs (x - h) x z
        have hMeq : 2 * (1 + ((x - h - x) / s) ^ 2) = M2 := by dsimp [M2]; ring
        rw [hMeq] at hswap
        have hM2_pos : 0 < M2 := by dsimp [M2]; positivity
        have hlo : M2⁻¹ ≤ cauchyHeatKernel1D (x - h - z) s / cauchyHeatKernel1D (x - z) s := by
          rw [le_div_iff₀ hkx, ← div_eq_inv_mul, div_le_iff₀ hM2_pos, mul_comm]; exact hswap
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nn z), ← Real.log_div hky.ne' hkx.ne']
        refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, Real.log_le_log (div_pos hky hkx) hup⟩)
          (hp_nn z)
        rw [← Real.log_inv]
        exact Real.log_le_log (inv_pos.mpr hM2_pos) hlo
      have hsum_eq : (∫ z, p z * sdK z h) =
          ((∫ z, p z * (Real.log (cauchyHeatKernel1D (x + h - z) s) -
              Real.log (cauchyHeatKernel1D (x - z) s))) +
            ∫ z, p z * (Real.log (cauchyHeatKernel1D (x - h - z) s) -
              Real.log (cauchyHeatKernel1D (x - z) s))) / h ^ 2 := by
        rw [← integral_add hint_plus hint_minus, ← integral_div]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
        dsimp [sdK]
        ring
      rw [hsum_eq]
      have hsum_le : (∫ z, p z * (Real.log (cauchyHeatKernel1D (x + h - z) s) -
            Real.log (cauchyHeatKernel1D (x - z) s))) +
          (∫ z, p z * (Real.log (cauchyHeatKernel1D (x - h - z) s) -
            Real.log (cauchyHeatKernel1D (x - z) s))) ≤
          f (x + h) + f (x - h) - 2 * f x := by
        dsimp [f]; linarith
      exact div_le_div_of_nonneg_right hsum_le (sq_nonneg h)
    have hInt_lhs : Integrable (fun h ↦ ∫ z, p z * sdK z h) μh := hprod_int.integral_prod_left
    have hmono_h : (∫ h, (∫ z, p z * sdK z h) ∂μh) ≤
        ∫ h, (f (x + h) + f (x - h) - 2 * f x) / h ^ 2 ∂μh := by
      refine integral_mono_ae hInt_lhs hf_sd ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
      exact hpt_h h hh
    have hswap : (∫ h, (∫ z, p z * sdK z h) ∂μh) =
        ∫ z, p z * (∫ h, sdK z h ∂μh) := by
      rw [integral_integral_swap hprod_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      exact integral_const_mul (p z) _
    have hker_pv : ∀ z : ℝ, Real.pi⁻¹ * (∫ h, sdK z h ∂μh) ≥ -2 / s := by
      intro z
      let kz : ℝ → ℝ := fun y ↦ Real.log (cauchyHeatKernel1D (y - z) s)
      have hkz_c2 : ContDiff ℝ 2 kz := by
        dsimp [kz]
        simp_rw [cauchyHeatKernel1D_eq_div hs.ne']
        refine ContDiff.log ?_ fun y ↦ div_ne_zero hs.ne'
          (mul_ne_zero Real.pi_ne_zero (by positivity))
        exact contDiff_const.div (by fun_prop) fun y ↦ mul_ne_zero Real.pi_ne_zero (by positivity)
      have hkz_pv := hasPVHalfLaplacian1DAt_log_cauchyHeatKernel1D hs x z
      have hkz_tail : MemCauchyTail1D kz :=
        (LocallyIntegrable.forall_integrableOn_pvExterior1D_iff_memCauchyTail1D
          hkz_c2.continuous.locallyIntegrable x).mp fun ε hε ↦ hkz_pv.integrableOn hε
      have hkz_sd : IntegrableOn (fun h ↦ (kz (x + h) + kz (x - h) - 2 * kz x) / h ^ 2) (Ioi 0)
          volume := hkz_c2.integrableOn_secondDiff_of_memCauchyTail1D hkz_tail x
      have hpv_kz := pvHalfLaplacian1D_eq_neg_pi_inv_mul_integral_Ioi
        hkz_c2.continuous.locallyIntegrable hkz_tail hkz_sd
      have heq_sd : (∫ h, sdK z h ∂μh) =
          ∫ h in Ioi 0, (kz (x + h) + kz (x - h) - 2 * kz x) / h ^ 2 :=
        setIntegral_congr_fun measurableSet_Ioi fun h _ ↦ rfl
      have hge := neg_pvHalfLaplacian1D_log_cauchyHeatKernel1D_ge hs x z
      dsimp [kz] at hpv_kz
      rw [heq_sd]
      linarith
    have hz_int : Integrable (fun z ↦ p z * (Real.pi⁻¹ * ∫ h, sdK z h ∂μh)) volume := by
      have h1 := (hprod_int.integral_prod_right).const_mul Real.pi⁻¹
      refine h1.congr (Filter.Eventually.of_forall fun z ↦ ?_)
      dsimp only
      rw [integral_const_mul]
      ring
    have hz_mono : -2 / s ≤ ∫ z, p z * (Real.pi⁻¹ * ∫ h, sdK z h ∂μh) := by
      have h1 : (∫ z, p z * (-2 / s)) ≤ ∫ z, p z * (Real.pi⁻¹ * ∫ h, sdK z h ∂μh) :=
        integral_mono (hp_int.mul_const (-2 / s)) hz_int fun z ↦
          mul_le_mul_of_nonneg_left (hker_pv z) (hp_nn z)
      rwa [integral_mul_const, hp_one, one_mul] at h1
    rw [hpv_eq]
    calc -2 / s ≤ ∫ z, p z * (Real.pi⁻¹ * ∫ h, sdK z h ∂μh) := hz_mono
      _ = Real.pi⁻¹ * ∫ z, p z * (∫ h, sdK z h ∂μh) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by ring)
      _ = Real.pi⁻¹ * ∫ h, (∫ z, p z * sdK z h) ∂μh := by rw [hswap]
      _ ≤ Real.pi⁻¹ * ∫ h in Ioi 0, (f (x + h) + f (x - h) - 2 * f x) / h ^ 2 :=
        mul_le_mul_of_nonneg_left hmono_h (inv_nonneg.mpr Real.pi_pos.le)
  have htend : Tendsto (fun τ : ℝ ↦ -2 / (t - τ)) (𝓝[>] 0) (𝓝 (-2 / t)) := by
    have hc : ContinuousAt (fun τ : ℝ ↦ -2 / (t - τ)) 0 := by
      refine continuousAt_const.div (continuousAt_const.sub continuousAt_id) ?_
      simp [ht.1.ne']
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto htend
    (Filter.mem_of_superset (Ioo_mem_nhdsGT ht.1) fun τ hτ ↦ hbound_tau τ hτ)

/-- Sharp nonlocal Li–Yau inequality on the symmetric second-difference fractional heat carrier
`FractionalEvolution.IsFracHeatHalfSolutionOn`. -/
theorem liYauLogFracHeat_sharp_isFracHeatHalfSolutionOn {u : ℝ → ℝ → ℝ} {T : ℝ}
    (hu : IsFracHeatHalfSolutionOn u T)
    (hpos : ∀ x : ℝ, ∀ t ∈ Ioo 0 T, 0 < u x t)
    (x : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    MemCauchyTail1D (fun y ↦ Real.log (u y t)) ∧
      -2 / t ≤ -pvHalfLaplacian1D (fun y ↦ Real.log (u y t)) x ∧
      -2 / t ≤ -fracLaplacian1D (1 / 2) (fun y ↦ Real.log (u y t)) x := by
  have hcl := isFracHeatHalfSolutionOn_to_isClassicalFracHeatSolution1D hu
    fun z s hs ↦ (hpos z s hs).le
  obtain ⟨htail, _, hge⟩ := liYauLogFracHeat_sharp_classical hcl hpos x ht
  let f : ℝ → ℝ := fun y ↦ Real.log (u y t)
  have hf_c2 : ContDiff ℝ 2 f := (hcl.contDiff_space ht).log fun y ↦ (hpos y t ht).ne'
  have hf_sd_ioi : IntegrableOn (secondDiffKernel1D f x) (Ioi 0) volume := by
    refine (hf_c2.integrableOn_secondDiff_of_memCauchyTail1D htail x).congr_fun (fun h _ ↦ ?_)
      measurableSet_Ioi
    exact (secondDiffKernel1D_def f x h).symm
  have hf_sd : Integrable (secondDiffKernel1D f x) volume :=
    (integrable_secondDiffKernel1D_iff_integrableOn_Ioi f x).mpr hf_sd_ioi
  have hpv_eq_frac : pvHalfLaplacian1D f x = fracLaplacian1D (1 / 2) f x := by
    rw [pvHalfLaplacian1D_eq_neg_pi_inv_mul_integral_Ioi hf_c2.continuous.locallyIntegrable htail
      (hf_c2.integrableOn_secondDiff_of_memCauchyTail1D htail x)]
    have hcongr : (∫ h in Ioi 0, (f (x + h) + f (x - h) - 2 * f x) / h ^ 2) =
        halfLaplacian1D f x := by
      rw [halfLaplacian1D_def]
      exact setIntegral_congr_fun measurableSet_Ioi fun h _ ↦ (secondDiffKernel1D_def f x h).symm
    rw [hcongr, halfLaplacian1D_eq_neg_pi_mul_fracLaplacian1D hf_sd]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
  exact ⟨htail, hge, hpv_eq_frac ▸ hge⟩

/-- Sharp nonlocal Li–Yau inequality for positive strong principal-value fractional heat solutions
on $\mathbb{R} \times [0, T)$. -/
theorem liYauLogFracHeat_sharp_strong {u : ℝ → ℝ → ℝ} {T : ℝ}
    (hu : IsStrongFracHeatSolution1D u 0 T)
    (hpos : ∀ x : ℝ, ∀ t ∈ Ioo 0 T, 0 < u x t)
    (x : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    MemCauchyTail1D (fun y ↦ Real.log (u y t)) ∧
      HasPVHalfLaplacian1DAt (fun y ↦ Real.log (u y t)) x
        (pvHalfLaplacian1D (fun y ↦ Real.log (u y t)) x) ∧
      -2 / t ≤ -pvHalfLaplacian1D (fun y ↦ Real.log (u y t)) x :=
  liYauLogFracHeat_sharp_classical
    (isStrongFracHeatSolution1D_zero_to_isClassicalFracHeatSolution1D hu
      fun z s hs ↦ (hpos z s hs).le)
    hpos x ht

/-- Sharp nonlocal Li–Yau inequality on the symmetric second-difference strong-solution carrier
`FractionalEvolution.IsFracHeatHalfStrongSolutionOn`. -/
theorem liYauLogFracHeat_sharp_isFracHeatHalfStrongSolutionOn {u : ℝ → ℝ → ℝ} {T : ℝ}
    (hu : IsFracHeatHalfStrongSolutionOn u T)
    (hpos : ∀ x : ℝ, ∀ t ∈ Ioo 0 T, 0 < u x t)
    (x : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    MemCauchyTail1D (fun y ↦ Real.log (u y t)) ∧
      -2 / t ≤ -pvHalfLaplacian1D (fun y ↦ Real.log (u y t)) x ∧
      -2 / t ≤ -fracLaplacian1D (1 / 2) (fun y ↦ Real.log (u y t)) x :=
  liYauLogFracHeat_sharp_isFracHeatHalfSolutionOn hu.1 hpos x ht

/-- Sharpness of the nonlocal Li–Yau lower bound: equality $-2 / t$ is attained at the spatial peak
$y_0$ of the translated Cauchy heat kernel $y \mapsto k(y - y_0, t)$. -/
theorem liYauLogFracHeat_sharp_attained_on_cauchyHeatKernel1D {t : ℝ} (ht : 0 < t) (y₀ : ℝ) :
    -pvHalfLaplacian1D (fun y ↦ Real.log (cauchyHeatKernel1D (y - y₀) t)) y₀ = -2 / t :=
  (neg_pvHalfLaplacian1D_log_cauchyHeatKernel1D_eq_iff ht y₀ y₀).mpr rfl

end Papers.arxiv_2506_08187

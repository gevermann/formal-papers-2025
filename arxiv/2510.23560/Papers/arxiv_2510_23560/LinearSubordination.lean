module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asena Çetinkaya and Şahsene Altınkaya,
   "Briot-Bouquet differential subordinations of analytic functions involving the Mittag-Leffler
   function defined in Cardioid domain", arXiv:2510.23560 (v1), https://arxiv.org/abs/2510.23560.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2510_23560.Operators
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.UnivalentFunctions.HallenbeckRuscheweyh
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Linear Differential Subordinations for the Raducanu Mittag-Leffler Operator

Formalizes Section 2 (Theorems 2.1, 2.2, and 2.3) of Asena Çetinkaya and Şahsene Altınkaya,
*"Briot-Bouquet differential subordinations of analytic functions involving the Mittag-Leffler
function defined in Cardioid domain"* (`arXiv:2510.23560v1`), together with the real-part power
inequality $\mathrm{Re}(w^{1/\zeta}) \ge (\mathrm{Re}\, w)^{1/\zeta}$, sharp half-disc lower bounds
on `Metric.ball (0 : ℂ) (1 / 2)`, global unit-disc lower bounds on `Metric.ball (0 : ℂ) 1`,
sharpness witnesses, and universal unit-disc counterexamples to the unrescaled full-disc claim.

## Main declarations

- `cardioidHalfIntegral`, `cardioidHalfIntegral_eq`, `half_lt_cardioidHalfIntegral`,
  `cardioidHalfIntegral_pos`: half-disc cardioid subordination integral and closed form.
- `re_cpow_inv_ge_rpow_inv`: `(w.re) ^ ζ⁻¹ ≤ (w ^ ((ζ⁻¹ : ℝ) : ℂ)).re` for `0 < w.re`, `1 ≤ ζ`.
- `re_gt_cardioidHalfIntegral_of_linear_subord`,
  `re_cpow_inv_gt_cardioidHalfIntegral_of_linear_subord`, `re_gt_global_bound_of_linear_subord`,
  `re_cpow_inv_gt_global_bound_of_linear_subord`: general linear subordination lower bounds on
  `Metric.ball 0 (1 / 2)` and `Metric.ball 0 1`.
- `cardioidLinearExtremal`, `cardioidLinearExtremal_ode`, `cardioidLinearExtremal_neg_half`,
  `cardioidLinearExtremal_neg_three_quarters`: extremal quadratic polynomial.
- `theorem_2_1_halfDisc`, `theorem_2_1_sharp`, `theorem_2_1_globalBound`,
  `theorem_2_1_unitDisc_counterexample`: Theorem 2.1.
- `theorem_2_2_halfDisc`, `theorem_2_2_sharp`, `theorem_2_2_globalBound`,
  `theorem_2_2_unitDisc_counterexample`: Theorem 2.2.
- `theorem_2_3_halfDisc`, `theorem_2_3_sharp`, `theorem_2_3_globalBound`,
  `theorem_2_3_unitDisc_counterexample`: Theorem 2.3.

## Source correspondence

In `arXiv:2510.23560v1`, Section 2:
- Theorem 2.1 (`\label{teorem1}`, `\label{eq:sub}`, `\label{eqRE2}`): `theorem_2_1_halfDisc`,
  `theorem_2_1_sharp`, `theorem_2_1_globalBound`, `theorem_2_1_unitDisc_counterexample`.
- Theorem 2.2 (`\label{thm1}`, `\label{eq:sub2}`, `\label{eqRE222}`): `theorem_2_2_halfDisc`,
  `theorem_2_2_sharp`, `theorem_2_2_globalBound`, `theorem_2_2_unitDisc_counterexample`.
- Theorem 2.3 (unlabelled, `\label{eq:subo}`, `\label{eqRE3}`): `theorem_2_3_halfDisc`,
  `theorem_2_3_sharp`, `theorem_2_3_globalBound`, `theorem_2_3_unitDisc_counterexample`.
-/

public section

namespace Papers.arxiv_2510_23560

open Complex Filter MeasureTheory Metric Set Topology

/-! ### Part 0: Half-disc cardioid integral, real-part power bound, and linear subordination core -/

section LinearSubordinationCore

/-- The half-disc cardioid subordination integral
$I(c) = c \int_0^1 u^{c - 1} \frac{3 - 2 u + u^2 / 2}{3} \, du$. -/
noncomputable def cardioidHalfIntegral (c : ℝ) : ℝ :=
  c * ∫ u in (0 : ℝ)..1, u ^ (c - 1) * ((3 - 2 * u + u ^ 2 / 2) / 3)
theorem cardioidHalfIntegral_def :
    cardioidHalfIntegral = fun c ↦
      c * ∫ u in (0 : ℝ)..1, u ^ (c - 1) * ((3 - 2 * u + u ^ 2 / 2) / 3) := by rfl
@[grind =] theorem cardioidHalfIntegral_apply (c : ℝ) :
    cardioidHalfIntegral c =
      c * ∫ u in (0 : ℝ)..1, u ^ (c - 1) * ((3 - 2 * u + u ^ 2 / 2) / 3) := by rfl
private lemma integral_rpow_zero_one {r : ℝ} (hr : -1 < r) :
    ∫ u in (0 : ℝ)..1, u ^ r = (r + 1)⁻¹ := by
  rw [integral_rpow (Or.inl hr), Real.one_rpow, Real.zero_rpow (by linarith), sub_zero, one_div]
private lemma intervalIntegrable_ofReal {a b : ℝ} {f : ℝ → ℝ}
    (h : IntervalIntegrable f volume a b) : IntervalIntegrable (fun u ↦ (f u : ℂ)) volume a b :=
  ⟨Complex.ofRealCLM.integrable_comp h.1, Complex.ofRealCLM.integrable_comp h.2⟩
private lemma re_intervalIntegral_ofReal_mul {a b : ℝ} {f : ℝ → ℝ} {g : ℝ → ℂ}
    (hint : IntervalIntegrable (fun u ↦ (f u : ℂ) * g u) volume a b) :
    (∫ u in a..b, (f u : ℂ) * g u).re = ∫ u in a..b, f u * (g u).re := by
  simpa [Complex.reCLM_apply] using (Complex.reCLM.intervalIntegral_comp_comm hint).symm

/-- Closed-form evaluation of `cardioidHalfIntegral c` for `0 < c`. -/
theorem cardioidHalfIntegral_eq {c : ℝ} (hc : 0 < c) :
    cardioidHalfIntegral c = 1 - 2 * c / (3 * (c + 1)) + c / (6 * (c + 2)) := by
  rw [cardioidHalfIntegral_apply]
  have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (c - 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h2 : IntervalIntegrable (fun u : ℝ ↦ (2 / 3 : ℝ) * u ^ c) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
  have h3 : IntervalIntegrable (fun u : ℝ ↦ (1 / 6 : ℝ) * u ^ (c + 1)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
  have hcongr : ∫ u in (0 : ℝ)..1, u ^ (c - 1) * ((3 - 2 * u + u ^ 2 / 2) / 3) =
      ∫ u in (0 : ℝ)..1, (u ^ (c - 1) - (2 / 3 : ℝ) * u ^ c + (1 / 6 : ℝ) * u ^ (c + 1)) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu ↦ ?_)
    rw [Set.uIoc_of_le zero_le_one] at hu
    have huc : u ^ (c - 1) * u = u ^ c := by rw [← Real.rpow_add_one hu.1.ne', sub_add_cancel]
    have huc2 : u ^ (c - 1) * u ^ 2 = u ^ (c + 1) := by
      rw [show u ^ (2 : ℕ) = u ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hu.1]; ring_nf
    calc u ^ (c - 1) * ((3 - 2 * u + u ^ 2 / 2) / 3)
        = u ^ (c - 1) - (2 / 3 : ℝ) * (u ^ (c - 1) * u) +
            (1 / 6 : ℝ) * (u ^ (c - 1) * u ^ 2) := by ring
      _ = u ^ (c - 1) - (2 / 3 : ℝ) * u ^ c + (1 / 6 : ℝ) * u ^ (c + 1) := by rw [huc, huc2]
  rw [hcongr, intervalIntegral.integral_add (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_rpow_zero_one (by linarith : -1 < c - 1),
    integral_rpow_zero_one (by linarith : -1 < c),
    integral_rpow_zero_one (by linarith : -1 < c + 1), sub_add_cancel]
  field_simp [hc.ne', (show c + 1 ≠ 0 by linarith), (show c + 2 ≠ 0 by linarith)]; ring

/-- Sharp lower bound `1 / 2 < cardioidHalfIntegral c` for all `0 < c`. -/
theorem half_lt_cardioidHalfIntegral {c : ℝ} (hc : 0 < c) : 1 / 2 < cardioidHalfIntegral c := by
  rw [cardioidHalfIntegral_eq hc]
  have hdiff : 1 - 2 * c / (3 * (c + 1)) + c / (6 * (c + 2)) - 1 / 2 =
      (c + 3) / (3 * (c + 1) * (c + 2)) := by
    field_simp [(show c + 1 ≠ 0 by linarith), (show c + 2 ≠ 0 by linarith)]; ring
  have hpos : 0 < (c + 3) / (3 * (c + 1) * (c + 2)) := by positivity
  linarith

/-- Positivity `0 < cardioidHalfIntegral c` for all `0 < c`. -/
theorem cardioidHalfIntegral_pos {c : ℝ} (hc : 0 < c) : 0 < cardioidHalfIntegral c :=
  lt_trans (by norm_num) (half_lt_cardioidHalfIntegral hc)

private lemma cos_rpow_le_cos_mul {θ p : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 2)
    (hp0 : 0 < p) (hp1 : p ≤ 1) : (Real.cos θ) ^ p ≤ Real.cos (p * θ) := by
  let f : ℝ → ℝ := fun t ↦ Real.log (Real.cos (p * t)) - p * Real.log (Real.cos t)
  have hcos_pos : ∀ t ∈ Set.Icc (0 : ℝ) θ, 0 < Real.cos t := fun t ht ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht.1], by linarith [ht.2]⟩
  have hcos_p_pos : ∀ t ∈ Set.Icc (0 : ℝ) θ, 0 < Real.cos (p * t) := fun t ht ↦
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, ht.1],
      by linarith [mul_le_of_le_one_left ht.1 hp1, ht.2]⟩
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) θ,
      HasDerivAt f (p * (Real.tan t - Real.tan (p * t))) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun x ↦ Real.cos (p * x)) (-Real.sin (p * t) * (p * 1)) t :=
      ((hasDerivAt_id' t).const_mul p).cos
    refine ((h1.log (hcos_p_pos t ht).ne').sub
      (((Real.hasDerivAt_cos t).log (hcos_pos t ht).ne').const_mul p)).congr_deriv ?_
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]; ring
  have hmono : MonotoneOn f (Set.Icc 0 θ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 θ)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ?_)
    have ht_icc : t ∈ Set.Icc (0 : ℝ) θ := interior_subset ht
    rw [(hderiv t ht_icc).deriv]
    have htan : Real.tan (p * t) ≤ Real.tan t := by
      rcases eq_or_lt_of_le (mul_le_of_le_one_left ht_icc.1 hp1) with heq | hlt
      · rw [heq]
      · exact (Real.strictMonoOn_tan
          ⟨by nlinarith [Real.pi_pos, ht_icc.1], by linarith [ht_icc.2]⟩
          ⟨by linarith [Real.pi_pos, ht_icc.1], by linarith [ht_icc.2]⟩ hlt).le
    exact mul_nonneg hp0.le (sub_nonneg.mpr htan)
  have hfθ : 0 ≤ f θ := by
    rw [show (0 : ℝ) = f 0 by simp [f]]; exact hmono ⟨le_rfl, hθ0⟩ ⟨hθ0, le_rfl⟩ hθ0
  have hlog : Real.log (Real.cos θ) * p ≤ Real.log (Real.cos (p * θ)) := by
    dsimp only [f] at hfθ; linarith
  rw [Real.rpow_def_of_pos (hcos_pos θ ⟨hθ0, le_rfl⟩)]
  exact (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log (hcos_p_pos θ ⟨hθ0, le_rfl⟩))

/-- **Real-part power inequality:** for `0 < w.re` and `1 ≤ ζ`,
`w.re ^ ζ⁻¹ ≤ (w ^ ((ζ⁻¹ : ℝ) : ℂ)).re`. -/
theorem re_cpow_inv_ge_rpow_inv {w : ℂ} (hw : 0 < w.re) {ζ : ℝ} (hζ : 1 ≤ ζ) :
    w.re ^ ζ⁻¹ ≤ (w ^ ((ζ⁻¹ : ℝ) : ℂ)).re := by
  have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw
  have hp0 : 0 < ζ⁻¹ := inv_pos.mpr (lt_of_lt_of_le zero_lt_one hζ)
  have harg : |w.arg| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  have hcos_ineq : (Real.cos w.arg) ^ ζ⁻¹ ≤ Real.cos (ζ⁻¹ * w.arg) := by
    have h1 := cos_rpow_le_cos_mul (abs_nonneg w.arg) harg hp0 (inv_le_one_of_one_le₀ hζ)
    rwa [Real.cos_abs, show ζ⁻¹ * |w.arg| = |ζ⁻¹ * w.arg| by rw [abs_mul, abs_of_pos hp0],
      Real.cos_abs] at h1
  have hre_eq : w.re = ‖w‖ * Real.cos w.arg := by
    rw [cos_arg hw_ne, mul_div_cancel₀ _ (norm_pos_iff.mpr hw_ne).ne']
  have hcpow_re : (w ^ ((ζ⁻¹ : ℝ) : ℂ)).re = ‖w‖ ^ ζ⁻¹ * Real.cos (ζ⁻¹ * w.arg) := by
    rw [cpow_def_of_ne_zero hw_ne, exp_re, mul_re, log_re, log_im, ofReal_re, ofReal_im, mul_zero,
      sub_zero, mul_im, log_re, log_im, ofReal_re, ofReal_im, mul_zero, zero_add,
      ← Real.rpow_def_of_pos (norm_pos_iff.mpr hw_ne), mul_comm w.arg ζ⁻¹]
  rw [hre_eq, Real.mul_rpow (norm_nonneg w) (Real.cos_pos_of_mem_Ioo (abs_lt.mp harg)).le, hcpow_re]
  exact mul_le_mul_of_nonneg_left hcos_ineq (Real.rpow_nonneg (norm_nonneg w) _)

/-- **General half-disc linear subordination bound (real part):** if `0 < c`, `φ` is holomorphic on
`Metric.ball (0 : ℂ) 1` with `φ 0 = 1`, and `φ z + c⁻¹ * (z * deriv φ z) ≺ cardioidMap`, then
`cardioidHalfIntegral c < (φ z).re` for every `z ∈ Metric.ball (0 : ℂ) (1 / 2)`. -/
theorem re_gt_cardioidHalfIntegral_of_linear_subord {c : ℝ} (hc : 0 < c) {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hφ0 : φ 0 = 1)
    (hsub : IsSubordinate (fun z ↦ φ z + ((c : ℂ)⁻¹) * (z * deriv φ z)) cardioidMap)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (1 / 2)) :
    cardioidHalfIntegral c < (φ z).re := by
  let ψ : ℂ → ℂ := fun w ↦ φ (w / 2)
  have hhalf : Set.MapsTo (fun w : ℂ ↦ w / 2) (Metric.ball 0 1) (Metric.ball 0 1) := fun w hw ↦ by
    rw [mem_ball_zero_iff, norm_div, norm_ofNat]; linarith [mem_ball_zero_iff.mp hw]
  have hψ : DifferentiableOn ℂ ψ (Metric.ball 0 1) :=
    hφ.comp (differentiableOn_id.div_const (2 : ℂ)) hhalf
  have hψ_deriv : ∀ w ∈ Metric.ball (0 : ℂ) 1, w * deriv ψ w = (w / 2) * deriv φ (w / 2) :=
    fun w hw ↦ by
      have hdφ := (hφ.differentiableAt (isOpen_ball.mem_nhds (hhalf hw))).hasDerivAt
      have hdψ : HasDerivAt ψ (deriv φ (w / 2) * (1 / 2)) w :=
        hdφ.comp w ((hasDerivAt_id' w).div_const (2 : ℂ))
      rw [hdψ.deriv]; ring
  have hψ_sub : IsSubordinate (fun w ↦ ψ w + ((c : ℂ)⁻¹) * (w * deriv ψ w)) cardioidHalfMap :=
    (isSubordinate_half_of_isSubordinate_cardioid hsub).congr_left fun w hw ↦ by
      dsimp only [ψ]; rw [hψ_deriv w hw]
  obtain ⟨ω, hω, hω_eq⟩ := isSubordinate_iff.mp (hallenbeckRuscheweyh_subordination (μ := (c : ℂ))
    (by simp [hc.le]) (ofReal_ne_zero.mpr hc.ne') differentiableOn_cardioidHalfMap
    injOn_cardioidHalfMap_ball convex_image_cardioidHalfMap_ball hψ (by simp [ψ, hφ0]) hψ_sub).1
  have h2z : 2 * z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, norm_ofNat]; linarith [mem_ball_zero_iff.mp hz]
  set w : ℂ := ω (2 * z)
  have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := hω.mapsTo h2z
  have hφz_eq : φ z = (c : ℂ) * ∫ u in (0 : ℝ)..1,
      ((u ^ (c - 1) : ℝ) : ℂ) * cardioidHalfMap ((u : ℂ) * w) := by
    rw [show φ z = ψ (2 * z) by simp [ψ], hω_eq h2z, Function.comp_apply,
      hallenbeckRuscheweyhTransform_eq_integral (by simp [hc]) differentiableOn_cardioidHalfMap
        hw_ball]
    congr 1; refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu ↦ ?_)
    rw [Set.uIoc_of_le zero_le_one] at hu; rw [ofReal_cpow hu.1.le, ofReal_sub, ofReal_one]
  have hcont_h : ContinuousOn (fun u : ℝ ↦ cardioidHalfMap ((u : ℂ) * w)) (Set.uIcc 0 1) :=
    (differentiable_cardioidHalfMap.continuous.comp
      (continuous_ofReal.mul continuous_const)).continuousOn
  have hIc1 := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
    (by linarith : -1 < c - 1)
  have hIc := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith : -1 < c)
  have hre_φz : (φ z).re =
      c * ∫ u in (0 : ℝ)..1, u ^ (c - 1) * (cardioidHalfMap ((u : ℂ) * w)).re := by
    rw [hφz_eq, re_ofReal_mul,
      re_intervalIntegral_ofReal_mul ((intervalIntegrable_ofReal hIc1).mul_continuousOn hcont_h)]
  have hint_lhs1 : IntervalIntegrable
      (fun u : ℝ ↦ u ^ (c - 1) * ((3 - 2 * u + u ^ 2 / 2) / 3)) volume 0 1 :=
    hIc1.mul_continuousOn (by fun_prop)
  have hint_lhs : IntervalIntegrable
      (fun u : ℝ ↦ u ^ (c - 1) * ((3 - 2 * u + u ^ 2 / 2) / 3) +
        ((1 - ‖w‖) / 3) * u ^ c) volume 0 1 := hint_lhs1.add (hIc.const_mul _)
  have hint_rhs : IntervalIntegrable
      (fun u : ℝ ↦ u ^ (c - 1) * (cardioidHalfMap ((u : ℂ) * w)).re) volume 0 1 :=
    hIc1.mul_continuousOn (Complex.continuous_re.comp_continuousOn hcont_h)
  have hpt : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      u ^ (c - 1) * ((3 - 2 * u + u ^ 2 / 2) / 3) + ((1 - ‖w‖) / 3) * u ^ c ≤
        u ^ (c - 1) * (cardioidHalfMap ((u : ℂ) * w)).re := fun u hu ↦ by
    set r : ℝ := u * ‖w‖ / 2
    have hge := re_cardioidMap_ge_of_norm_le (r := r) (z := ((u : ℂ) * w) / 2)
      (by dsimp only [r]; nlinarith [hu.1, hu.2, norm_nonneg w, mem_ball_zero_iff.mp hw_ball])
      (by rw [norm_div, norm_mul, norm_real, Real.norm_of_nonneg hu.1.le, norm_ofNat])
    have hmargin : ((3 - 2 * u + u ^ 2 / 2) / 3) + ((1 - ‖w‖) / 3) * u ≤
        1 - 4 * r / 3 + 2 * r ^ 2 / 3 := by
      have hdiff : (1 - 4 * r / 3 + 2 * r ^ 2 / 3) - (3 - 2 * u + u ^ 2 / 2) / 3 =
          (2 / 3 : ℝ) * (u / 2 - r) * (2 - r - u / 2) := by ring
      have hsr : u / 2 - r = u * (1 - ‖w‖) / 2 := by dsimp only [r]; ring
      have hsr_nn : 0 ≤ u / 2 - r := by rw [hsr]; nlinarith [hu.1, mem_ball_zero_iff.mp hw_ball]
      have h2rs : 1 ≤ 2 - r - u / 2 := by
        dsimp only [r]; nlinarith [hu.1, hu.2, norm_nonneg w, mem_ball_zero_iff.mp hw_ball]
      nlinarith
    have huc : u ^ (c - 1) * u = u ^ c := by rw [← Real.rpow_add_one hu.1.ne', sub_add_cancel]
    rw [cardioidHalfMap_apply]
    calc u ^ (c - 1) * ((3 - 2 * u + u ^ 2 / 2) / 3) + ((1 - ‖w‖) / 3) * u ^ c
        = u ^ (c - 1) * (((3 - 2 * u + u ^ 2 / 2) / 3) + ((1 - ‖w‖) / 3) * u) := by
          rw [← huc]; ring
      _ ≤ u ^ (c - 1) * (cardioidMap (((u : ℂ) * w) / 2)).re :=
          mul_le_mul_of_nonneg_left (hmargin.trans hge) (Real.rpow_nonneg hu.1.le _)
  have hmono_int : (∫ u in (0 : ℝ)..1, u ^ (c - 1) * ((3 - 2 * u + u ^ 2 / 2) / 3) +
      ((1 - ‖w‖) / 3) * u ^ c) ≤
      ∫ u in (0 : ℝ)..1, u ^ (c - 1) * (cardioidHalfMap ((u : ℂ) * w)).re := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    exact MeasureTheory.integral_mono_ae hint_lhs.1 hint_rhs.1
      ((ae_restrict_mem measurableSet_Ioc).mono hpt)
  rw [intervalIntegral.integral_add hint_lhs1 (hIc.const_mul _),
    intervalIntegral.integral_const_mul, integral_rpow_zero_one (by linarith : -1 < c)] at hmono_int
  have h1w : 0 < 1 - ‖w‖ := sub_pos.mpr (mem_ball_zero_iff.mp hw_ball)
  have hmargin_pos : 0 < c * (((1 - ‖w‖) / 3) * (c + 1)⁻¹) := by positivity
  rw [hre_φz, cardioidHalfIntegral_apply]; nlinarith

/-- **General half-disc linear subordination bound (fractional power):** under the hypotheses of
`re_gt_cardioidHalfIntegral_of_linear_subord` and `1 ≤ ζ`,
`(cardioidHalfIntegral c) ^ ζ⁻¹ < ((φ z) ^ ((ζ⁻¹ : ℝ) : ℂ)).re` on `Metric.ball 0 (1 / 2)`. -/
theorem re_cpow_inv_gt_cardioidHalfIntegral_of_linear_subord {c ζ : ℝ} (hc : 0 < c) (hζ : 1 ≤ ζ)
    {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hφ0 : φ 0 = 1)
    (hsub : IsSubordinate (fun z ↦ φ z + ((c : ℂ)⁻¹) * (z * deriv φ z)) cardioidMap)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (1 / 2)) :
    (cardioidHalfIntegral c) ^ ζ⁻¹ < ((φ z) ^ ((ζ⁻¹ : ℝ) : ℂ)).re := by
  have hre := re_gt_cardioidHalfIntegral_of_linear_subord hc hφ hφ0 hsub hz
  have hpos := cardioidHalfIntegral_pos hc
  exact (Real.rpow_lt_rpow hpos.le hre (inv_pos.mpr (lt_of_lt_of_le zero_lt_one hζ))).trans_le
    (re_cpow_inv_ge_rpow_inv (hpos.trans hre) hζ)

/-- **General global unit-disc linear subordination bound (real part):** if `0 < c`, `φ` is
holomorphic on `Metric.ball (0 : ℂ) 1`, and `φ z + c⁻¹ * (z * deriv φ z) ≺ cardioidMap`, then
`4 / (3 * (c + 2)) < (φ z).re` for every `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem re_gt_global_bound_of_linear_subord {c : ℝ} (hc : 0 < c) {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hsub : IsSubordinate (fun z ↦ φ z + ((c : ℂ)⁻¹) * (z * deriv φ z)) cardioidMap)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    4 / (3 * (c + 2)) < (φ z).re := by
  let g : ℂ → ℂ := fun w ↦ φ w + ((c : ℂ)⁻¹) * (w * deriv φ w)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    hφ.add ((differentiableOn_id.mul (hφ.deriv isOpen_ball)).const_mul _)
  have huz_mem : ∀ u ∈ Set.Icc (0 : ℝ) 1, (u : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := fun u hu ↦ by
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hu.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) hu.2).trans_lt (mem_ball_zero_iff.mp hz)
  let F : ℝ → ℂ := fun u ↦ ((u ^ c : ℝ) : ℂ) * φ ((u : ℂ) * z)
  let F' : ℝ → ℂ := fun u ↦ ((c * u ^ (c - 1) : ℝ) : ℂ) * g ((u : ℂ) * z)
  have hcont_g : ContinuousOn (fun u : ℝ ↦ g ((u : ℂ) * z)) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact hg_diff.continuousOn.comp (continuous_ofReal.mul continuous_const).continuousOn huz_mem
  have hF_cont : ContinuousOn F (Set.Icc 0 1) :=
    (continuous_ofReal.comp (Real.continuous_rpow_const hc.le)).continuousOn.mul
      (hφ.continuousOn.comp (continuous_ofReal.mul continuous_const).continuousOn huz_mem)
  have hF_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (F' u) u := fun u hu ↦ by
    have hrpow : HasDerivAt (fun t : ℝ ↦ ((t ^ c : ℝ) : ℂ)) (((c * u ^ (c - 1) : ℝ) : ℂ)) u := by
      simpa using (Real.hasDerivAt_rpow_const (p := c) (Or.inl hu.1.ne')).ofReal_comp
    have hφ_at := (hφ.differentiableAt
      (isOpen_ball.mem_nhds (huz_mem u ⟨hu.1.le, hu.2.le⟩))).hasDerivAt
    have hcomp : HasDerivAt (fun t : ℝ ↦ φ ((t : ℂ) * z)) (deriv φ ((u : ℂ) * z) * z) u := by
      have hC : HasDerivAt (fun w : ℂ ↦ φ (w * z)) (deriv φ ((u : ℂ) * z) * z) (u : ℂ) := by
        simpa [Function.comp_def] using hφ_at.comp (u : ℂ) ((hasDerivAt_id' (u : ℂ)).mul_const z)
      exact hC.comp_ofReal
    refine (hrpow.mul hcomp).congr_deriv ?_
    dsimp only [F', g]
    have huc : u ^ c = u ^ (c - 1) * u := by rw [← Real.rpow_add_one hu.1.ne', sub_add_cancel]
    have hc_ne : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
    rw [huc]; push_cast; field_simp [hc_ne]
  have hI1 := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith : -1 < c - 1)
  have hI2 := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith : -1 < c + 1)
  have hF'_int : IntervalIntegrable F' volume 0 1 :=
    (intervalIntegrable_ofReal (hI1.const_mul c)).mul_continuousOn hcont_g
  have hφz_eq : φ z = ∫ u in (0 : ℝ)..1, F' u := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF_cont hF_deriv hF'_int]
    simp [F, Real.one_rpow, Real.zero_rpow hc.ne']
  have hre_φz : (φ z).re = c * ∫ u in (0 : ℝ)..1, u ^ (c - 1) * (g ((u : ℂ) * z)).re := by
    rw [hφz_eq, re_intervalIntegral_ofReal_mul hF'_int, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  obtain ⟨ω, hω, hω_eq⟩ := isSubordinate_iff.mp hsub
  have hint_lhs : IntervalIntegrable
      (fun u : ℝ ↦ (2 / 3 : ℝ) * u ^ (c - 1) - (2 / 3 : ℝ) * u ^ (c + 1) +
        (2 / 3 : ℝ) * (1 - ‖z‖ ^ 2) * u ^ (c + 1)) volume 0 1 :=
    ((hI1.const_mul _).sub (hI2.const_mul _)).add (hI2.const_mul _)
  have hint_rhs : IntervalIntegrable
      (fun u : ℝ ↦ u ^ (c - 1) * (g ((u : ℂ) * z)).re) volume 0 1 :=
    hI1.mul_continuousOn (Complex.continuous_re.comp_continuousOn hcont_g)
  have hpt : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      (2 / 3 : ℝ) * u ^ (c - 1) - (2 / 3 : ℝ) * u ^ (c + 1) +
        (2 / 3 : ℝ) * (1 - ‖z‖ ^ 2) * u ^ (c + 1) ≤ u ^ (c - 1) * (g ((u : ℂ) * z)).re :=
    fun u hu ↦ by
      have huz := huz_mem u ⟨hu.1.le, hu.2⟩
      have hω_norm : ‖ω ((u : ℂ) * z)‖ ≤ u * ‖z‖ := by
        simpa [norm_mul, norm_real, Real.norm_of_nonneg hu.1.le] using hω.norm_le_norm huz
      have huc2 : u ^ (c - 1) * u ^ 2 = u ^ (c + 1) := by
        rw [show u ^ (2 : ℕ) = u ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hu.1]; ring_nf
      rw [show g ((u : ℂ) * z) = cardioidMap (ω ((u : ℂ) * z)) from hω_eq huz]
      calc (2 / 3 : ℝ) * u ^ (c - 1) - (2 / 3 : ℝ) * u ^ (c + 1) +
              (2 / 3 : ℝ) * (1 - ‖z‖ ^ 2) * u ^ (c + 1)
          = u ^ (c - 1) * ((2 / 3 : ℝ) * (1 - (u * ‖z‖) ^ 2)) := by rw [← huc2]; ring
        _ ≤ u ^ (c - 1) * (cardioidMap (ω ((u : ℂ) * z))).re :=
            mul_le_mul_of_nonneg_left (re_cardioidMap_ge_two_thirds_one_sub_sq hω_norm)
              (Real.rpow_nonneg hu.1.le _)
  have hmono_int : (∫ u in (0 : ℝ)..1, (2 / 3 : ℝ) * u ^ (c - 1) - (2 / 3 : ℝ) * u ^ (c + 1) +
      (2 / 3 : ℝ) * (1 - ‖z‖ ^ 2) * u ^ (c + 1)) ≤
      ∫ u in (0 : ℝ)..1, u ^ (c - 1) * (g ((u : ℂ) * z)).re := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    exact MeasureTheory.integral_mono_ae hint_lhs.1 hint_rhs.1
      ((ae_restrict_mem measurableSet_Ioc).mono hpt)
  rw [intervalIntegral.integral_add ((hI1.const_mul _).sub (hI2.const_mul _)) (hI2.const_mul _),
    intervalIntegral.integral_sub (hI1.const_mul _) (hI2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_rpow_zero_one (by linarith : -1 < c - 1),
    integral_rpow_zero_one (by linarith : -1 < c + 1), sub_add_cancel] at hmono_int
  have hmain : c * ((2 / 3 : ℝ) * c⁻¹ - (2 / 3 : ℝ) * (c + 1 + 1)⁻¹) = 4 / (3 * (c + 2)) := by
    field_simp [hc.ne', (show c + 2 ≠ 0 by linarith), (show c + 1 + 1 ≠ 0 by linarith)]; ring
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]
  have hmargin : 0 < c * ((2 / 3 : ℝ) * (1 - ‖z‖ ^ 2) * (c + 1 + 1)⁻¹) := by positivity
  rw [hre_φz]; nlinarith

/-- **General global unit-disc linear subordination bound (fractional power):** under the
hypotheses of `re_gt_global_bound_of_linear_subord` and `1 ≤ ζ`,
`(4 / (3 * (c + 2))) ^ ζ⁻¹ < ((φ z) ^ ((ζ⁻¹ : ℝ) : ℂ)).re` on `Metric.ball 0 1`. -/
theorem re_cpow_inv_gt_global_bound_of_linear_subord {c ζ : ℝ} (hc : 0 < c) (hζ : 1 ≤ ζ)
    {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hsub : IsSubordinate (fun z ↦ φ z + ((c : ℂ)⁻¹) * (z * deriv φ z)) cardioidMap)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (4 / (3 * (c + 2))) ^ ζ⁻¹ < ((φ z) ^ ((ζ⁻¹ : ℝ) : ℂ)).re := by
  have hre := re_gt_global_bound_of_linear_subord hc hφ hsub hz
  have hpos : (0 : ℝ) < 4 / (3 * (c + 2)) := by positivity
  exact (Real.rpow_lt_rpow hpos.le hre (inv_pos.mpr (lt_of_lt_of_le zero_lt_one hζ))).trans_le
    (re_cpow_inv_ge_rpow_inv (hpos.trans hre) hζ)

/-- The extremal quadratic polynomial
$q_c(z) = 1 + \frac{4 c}{3 (c + 1)} z + \frac{2 c}{3 (c + 2)} z^2$ solving
$q_c(z) + c^{-1} z q_c'(z) = h_c(z)$. -/
noncomputable def cardioidLinearExtremal (c : ℝ) (z : ℂ) : ℂ :=
  1 + ((4 * c / (3 * (c + 1)) : ℝ) : ℂ) * z + ((2 * c / (3 * (c + 2)) : ℝ) : ℂ) * z ^ 2
theorem cardioidLinearExtremal_def (c : ℝ) :
    cardioidLinearExtremal c = fun z ↦
      1 + ((4 * c / (3 * (c + 1)) : ℝ) : ℂ) * z +
        ((2 * c / (3 * (c + 2)) : ℝ) : ℂ) * z ^ 2 := by rfl
@[grind =] theorem cardioidLinearExtremal_apply (c : ℝ) (z : ℂ) :
    cardioidLinearExtremal c z =
      1 + ((4 * c / (3 * (c + 1)) : ℝ) : ℂ) * z +
        ((2 * c / (3 * (c + 2)) : ℝ) : ℂ) * z ^ 2 := by rfl
@[simp] theorem cardioidLinearExtremal_zero (c : ℝ) : cardioidLinearExtremal c 0 = 1 := by
  simp [cardioidLinearExtremal_apply]

/-- Derivative of `cardioidLinearExtremal c` at any `z : ℂ`. -/
theorem hasDerivAt_cardioidLinearExtremal (c : ℝ) (z : ℂ) :
    HasDerivAt (cardioidLinearExtremal c)
      (((4 * c / (3 * (c + 1)) : ℝ) : ℂ) + 2 * ((2 * c / (3 * (c + 2)) : ℝ) : ℂ) * z) z := by
  rw [cardioidLinearExtremal_def]
  have h1 : HasDerivAt (fun w : ℂ ↦ 1 + ((4 * c / (3 * (c + 1)) : ℝ) : ℂ) * w)
      ((4 * c / (3 * (c + 1)) : ℝ) : ℂ) z := by
    simpa using ((hasDerivAt_id' z).const_mul _).const_add (1 : ℂ)
  exact h1.add (((hasDerivAt_pow 2 z).const_mul _).congr_deriv (by push_cast; ring))

/-- Differential equation `q_c(z) + c⁻¹ * (z * q_c'(z)) = cardioidMap z` for `0 < c`. -/
theorem cardioidLinearExtremal_ode {c : ℝ} (hc : 0 < c) (z : ℂ) :
    cardioidLinearExtremal c z + ((c : ℂ)⁻¹) * (z * deriv (cardioidLinearExtremal c) z) =
      cardioidMap z := by
  rw [(hasDerivAt_cardioidLinearExtremal c z).deriv, cardioidLinearExtremal_apply,
    cardioidMap_apply]
  have hc_ne : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  have hc1_ne : (c : ℂ) + 1 ≠ 0 := by exact_mod_cast (show c + 1 ≠ 0 by linarith)
  have hc2_ne : (c : ℂ) + 2 ≠ 0 := by exact_mod_cast (show c + 2 ≠ 0 by linarith)
  push_cast; field_simp [hc_ne, hc1_ne, hc2_ne]; ring

/-- Value of `cardioidLinearExtremal c` at `z = -1 / 2`. -/
theorem cardioidLinearExtremal_neg_half {c : ℝ} (hc : 0 < c) :
    cardioidLinearExtremal c (-1 / 2) = (cardioidHalfIntegral c : ℂ) := by
  rw [cardioidLinearExtremal_apply, cardioidHalfIntegral_eq hc]
  have hc1_ne : (c : ℂ) + 1 ≠ 0 := by exact_mod_cast (show c + 1 ≠ 0 by linarith)
  have hc2_ne : (c : ℂ) + 2 ≠ 0 := by exact_mod_cast (show c + 2 ≠ 0 by linarith)
  push_cast; field_simp [hc1_ne, hc2_ne]; ring

/-- Value of `cardioidLinearExtremal c` at `z = -3 / 4` (`0 < c`). -/
theorem cardioidLinearExtremal_neg_three_quarters {c : ℝ} (hc : 0 < c) :
    cardioidLinearExtremal c (-3 / 4) =
      ((1 - c / (c + 1) + 3 * c / (8 * (c + 2)) : ℝ) : ℂ) := by
  rw [cardioidLinearExtremal_apply]
  have hc1_ne : (c : ℂ) + 1 ≠ 0 := by exact_mod_cast (show c + 1 ≠ 0 by linarith)
  have hc2_ne : (c : ℂ) + 2 ≠ 0 := by exact_mod_cast (show c + 2 ≠ 0 by linarith)
  push_cast; field_simp [hc1_ne, hc2_ne]; ring

private lemma cardioidLinearExtremal_tendsto_neg_half {c ζ : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ ((cardioidLinearExtremal c (x : ℂ)) ^ ((ζ⁻¹ : ℝ) : ℂ)).re)
      (𝓝[>] (-1 / 2 : ℝ)) (𝓝 ((cardioidHalfIntegral c) ^ ζ⁻¹)) := by
  have hval : cardioidLinearExtremal c ((-1 / 2 : ℝ) : ℂ) = (cardioidHalfIntegral c : ℂ) := by
    simpa using cardioidLinearExtremal_neg_half hc
  have hpos := cardioidHalfIntegral_pos hc
  have hslit : cardioidLinearExtremal c ((-1 / 2 : ℝ) : ℂ) ∈ Complex.slitPlane := by
    rw [hval]; exact Or.inl (by simpa using hpos)
  have hcont_poly : ContinuousAt (fun x : ℝ ↦ cardioidLinearExtremal c (x : ℂ)) (-1 / 2) := by
    rw [cardioidLinearExtremal_def]; fun_prop
  have hcont_pow : ContinuousAt (fun x : ℝ ↦ (cardioidLinearExtremal c (x : ℂ)) ^
      ((ζ⁻¹ : ℝ) : ℂ)) (-1 / 2) :=
    ContinuousAt.comp (g := fun w : ℂ ↦ w ^ ((ζ⁻¹ : ℝ) : ℂ))
      (continuousAt_cpow_const hslit) hcont_poly
  have hcont_re : ContinuousAt (fun x : ℝ ↦ ((cardioidLinearExtremal c (x : ℂ)) ^
      ((ζ⁻¹ : ℝ) : ℂ)).re) (-1 / 2) :=
    Complex.continuous_re.continuousAt.comp hcont_pow
  have hlim_eq : ((cardioidLinearExtremal c ((-1 / 2 : ℝ) : ℂ)) ^ ((ζ⁻¹ : ℝ) : ℂ)).re =
      (cardioidHalfIntegral c) ^ ζ⁻¹ := by
    rw [hval, ← ofReal_cpow hpos.le, ofReal_re]
  rw [← hlim_eq]; exact hcont_re.tendsto.mono_left nhdsWithin_le_nhds

private lemma cardioidLinearExtremal_counterexample_vals {c ζ : ℝ} (hc : 0 < c) (hζ : 1 ≤ ζ) :
    ((cardioidLinearExtremal c (-3 / 4)) ^ ((ζ⁻¹ : ℝ) : ℂ)).re <
        (cardioidHalfIntegral c) ^ ζ⁻¹ ∧
      ((cardioidLinearExtremal c (-1 / 2)) ^ ((ζ⁻¹ : ℝ) : ℂ)).re =
        (cardioidHalfIntegral c) ^ ζ⁻¹ := by
  have hval_half : ((cardioidLinearExtremal c (-1 / 2)) ^ ((ζ⁻¹ : ℝ) : ℂ)).re =
      (cardioidHalfIntegral c) ^ ζ⁻¹ := by
    rw [cardioidLinearExtremal_neg_half hc, ← ofReal_cpow (cardioidHalfIntegral_pos hc).le,
      ofReal_re]
  refine ⟨?_, hval_half⟩
  set v : ℝ := 1 - c / (c + 1) + 3 * c / (8 * (c + 2))
  have hv_pos : 0 < v := by
    have hv_eq : v = 1 / (c + 1) + 3 * c / (8 * (c + 2)) := by
      dsimp only [v]; field_simp [(show c + 1 ≠ 0 by linarith), (show c + 2 ≠ 0 by linarith)]; ring
    rw [hv_eq]; positivity
  have hv_lt : v < cardioidHalfIntegral c := by
    rw [cardioidHalfIntegral_eq hc]
    have hdiff : 1 - 2 * c / (3 * (c + 1)) + c / (6 * (c + 2)) - v =
        c * (3 * c + 11) / (24 * (c + 1) * (c + 2)) := by
      dsimp only [v]
      field_simp [(show c + 1 ≠ 0 by linarith), (show c + 2 ≠ 0 by linarith)]; ring
    have hpos : 0 < c * (3 * c + 11) / (24 * (c + 1) * (c + 2)) := by positivity
    linarith
  rw [cardioidLinearExtremal_neg_three_quarters hc, ← ofReal_cpow hv_pos.le, ofReal_re]
  exact Real.rpow_lt_rpow hv_pos.le hv_lt (inv_pos.mpr (lt_of_lt_of_le zero_lt_one hζ))

private lemma dslope_mul_cardioidLinearExtremal (c : ℝ) :
    dslope (fun z : ℂ ↦ z * cardioidLinearExtremal c z) 0 = cardioidLinearExtremal c := by
  ext z; by_cases hz : z = 0
  · subst hz; rw [dslope_same]
    simpa using ((hasDerivAt_id' (0 : ℂ)).fun_mul (hasDerivAt_cardioidLinearExtremal c 0)).deriv
  · rw [dslope_of_ne _ hz, slope_def_field]; simp [hz]

private lemma exists_poly_mittagLefflerOp_eq_extremal {α β γ c : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) :
    ∃ f : ℂ → ℂ, IsNormalizedAnalytic f ∧
      ∀ z : ℂ, mittagLefflerOp α β γ f z = z * cardioidLinearExtremal c z := by
  let b : ℕ → ℂ := fun n ↦ match n with
    | 0 => 1
    | 1 => ((4 * c / (3 * (c + 1)) : ℝ) : ℂ)
    | 2 => ((2 * c / (3 * (c + 2)) : ℝ) : ℂ)
    | _ => 0
  obtain ⟨f, hf, hfeq⟩ := exists_poly_mittagLefflerOp_eq (α := (α : ℂ)) (β := (β : ℂ))
    (γ := (γ : ℂ)) (by simp [hα]) (by simp [hβ]) (by simp [hγ]) (N := 3) (by omega) b rfl
  refine ⟨f, hf, fun z ↦ ?_⟩
  rw [hfeq z, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, cardioidLinearExtremal_apply]
  simp only [b, Nat.reduceAdd, pow_one, one_mul]; ring

private lemma isSubordinate_cardioidMap_refl : IsSubordinate cardioidMap cardioidMap :=
  isSubordinate_iff.mpr ⟨id, isSchwarzMap_iff.mpr ⟨differentiableOn_id, fun _ hz ↦ hz, rfl⟩,
    fun _ _ ↦ rfl⟩

end LinearSubordinationCore

/-! ### Part 1: Theorem 2.1 (contiguous recurrence in `γ`) -/

section Theorem21

private lemma thm_2_1_linear_eq {α β γ lam : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hlam : 0 < lam)
    {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    Set.EqOn
      (fun z ↦ (1 - (lam : ℂ)) * dslope (mittagLefflerOp α β γ f) 0 z +
        (lam : ℂ) * dslope (mittagLefflerOp α β (γ + 1) f) 0 z)
      (fun z ↦ dslope (mittagLefflerOp α β γ f) 0 z +
        (((γ / lam : ℝ) : ℂ)⁻¹) * (z * deriv (dslope (mittagLefflerOp α β γ f) 0) z))
      (Metric.ball 0 1) := fun z hz ↦ by
  have hrec := dslope_mittagLefflerOp_add_one_gamma_eq (α := (α : ℂ)) (by simp [hα]) (β : ℂ)
    (γ : ℂ) hf.differentiableOn hz
  have hγ_ne : (γ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hγ.ne'
  have hlam_ne : (lam : ℂ) ≠ 0 := ofReal_ne_zero.mpr hlam.ne'
  have hstep : dslope (mittagLefflerOp α β ((γ : ℂ) + 1) f) 0 z =
      dslope (mittagLefflerOp α β γ f) 0 z +
        (γ : ℂ)⁻¹ * (z * deriv (dslope (mittagLefflerOp α β γ f) 0) z) := by
    apply mul_left_cancel₀ hγ_ne; rw [hrec]; field_simp [hγ_ne]
  dsimp only; rw [hstep, ofReal_div, inv_div]; field_simp [hγ_ne, hlam_ne]; ring

/-- **Theorem 2.1 (repaired sharp half-disc lower bound):** on `Metric.ball (0 : ℂ) (1 / 2)`,
`(cardioidHalfIntegral (γ / lam)) ^ ζ⁻¹ <
  ((dslope (mittagLefflerOp α β γ f) 0 z) ^ (ζ⁻¹ : ℂ)).re`. -/
theorem theorem_2_1_halfDisc {α β γ lam ζ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hlam : 0 < lam) (hζ : 1 ≤ ζ) {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hsub : IsSubordinate (fun z ↦ (1 - (lam : ℂ)) * dslope (mittagLefflerOp α β γ f) 0 z +
      (lam : ℂ) * dslope (mittagLefflerOp α β (γ + 1) f) 0 z) cardioidMap)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (1 / 2)) :
    (cardioidHalfIntegral (γ / lam)) ^ ζ⁻¹ <
      ((dslope (mittagLefflerOp α β γ f) 0 z) ^ ((ζ⁻¹ : ℝ) : ℂ)).re := by
  have hop := isNormalizedAnalytic_mittagLefflerOp (α := (α : ℂ)) (β := (β : ℂ))
    (by simp [hα]) (by simp [hβ]) (γ : ℂ) hf
  exact re_cpow_inv_gt_cardioidHalfIntegral_of_linear_subord (div_pos hγ hlam) hζ
    ((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr
      hop.differentiableOn)
    hop.dslope_zero (hsub.congr_left (thm_2_1_linear_eq hα hγ hlam hf)) hz

/-- **Theorem 2.1 (global unit-disc lower bound):** on all of `Metric.ball (0 : ℂ) 1`,
`(4 / (3 * (γ / lam + 2))) ^ ζ⁻¹ < ((dslope (mittagLefflerOp α β γ f) 0 z) ^ (ζ⁻¹ : ℂ)).re`. -/
theorem theorem_2_1_globalBound {α β γ lam ζ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hlam : 0 < lam) (hζ : 1 ≤ ζ) {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hsub : IsSubordinate (fun z ↦ (1 - (lam : ℂ)) * dslope (mittagLefflerOp α β γ f) 0 z +
      (lam : ℂ) * dslope (mittagLefflerOp α β (γ + 1) f) 0 z) cardioidMap)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (4 / (3 * (γ / lam + 2))) ^ ζ⁻¹ <
      ((dslope (mittagLefflerOp α β γ f) 0 z) ^ ((ζ⁻¹ : ℝ) : ℂ)).re := by
  have hop := isNormalizedAnalytic_mittagLefflerOp (α := (α : ℂ)) (β := (β : ℂ))
    (by simp [hα]) (by simp [hβ]) (γ : ℂ) hf
  exact re_cpow_inv_gt_global_bound_of_linear_subord (div_pos hγ hlam) hζ
    ((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr
      hop.differentiableOn)
    (hsub.congr_left (thm_2_1_linear_eq hα hγ hlam hf)) hz

private lemma exists_thm_2_1_extremal {α β γ lam : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hlam : 0 < lam) :
    ∃ f : ℂ → ℂ, IsNormalizedAnalytic f ∧
      IsSubordinate (fun z ↦ (1 - (lam : ℂ)) * dslope (mittagLefflerOp α β γ f) 0 z +
        (lam : ℂ) * dslope (mittagLefflerOp α β (γ + 1) f) 0 z) cardioidMap ∧
      dslope (mittagLefflerOp α β γ f) 0 = cardioidLinearExtremal (γ / lam) := by
  obtain ⟨f, hf, hfeq⟩ := exists_poly_mittagLefflerOp_eq_extremal (c := γ / lam) hα hβ hγ
  have hd : dslope (mittagLefflerOp α β γ f) 0 = cardioidLinearExtremal (γ / lam) := by
    rw [show mittagLefflerOp α β γ f = fun z ↦ z * cardioidLinearExtremal (γ / lam) z from
      funext hfeq]
    exact dslope_mul_cardioidLinearExtremal (γ / lam)
  refine ⟨f, hf, isSubordinate_cardioidMap_refl.congr_left fun z hz ↦ ?_, hd⟩
  have hlin := thm_2_1_linear_eq (β := β) hα hγ hlam hf hz
  dsimp only at hlin; rw [hlin, hd, cardioidLinearExtremal_ode (div_pos hγ hlam) z]

/-- **Theorem 2.1 (sharpness on `Metric.ball 0 (1 / 2)`):** for every `α, β, γ, lam > 0` and
`ζ : ℝ`, an extremal `f ∈ 𝒜` satisfies the hypothesis of Theorem 2.1 and approaches
`(cardioidHalfIntegral (γ / lam)) ^ ζ⁻¹` as `x → (-1 / 2)⁺`. -/
theorem theorem_2_1_sharp {α β γ lam : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hlam : 0 < lam) (ζ : ℝ) :
    ∃ f : ℂ → ℂ, IsNormalizedAnalytic f ∧
      IsSubordinate (fun z ↦ (1 - (lam : ℂ)) * dslope (mittagLefflerOp α β γ f) 0 z +
        (lam : ℂ) * dslope (mittagLefflerOp α β (γ + 1) f) 0 z) cardioidMap ∧
      Tendsto (fun x : ℝ ↦ ((dslope (mittagLefflerOp α β γ f) 0 (x : ℂ)) ^
        ((ζ⁻¹ : ℝ) : ℂ)).re) (𝓝[>] (-1 / 2 : ℝ))
        (𝓝 ((cardioidHalfIntegral (γ / lam)) ^ ζ⁻¹)) := by
  obtain ⟨f, hf, hsub, hd⟩ := exists_thm_2_1_extremal hα hβ hγ hlam
  exact ⟨f, hf, hsub, hd ▸ cardioidLinearExtremal_tendsto_neg_half (div_pos hγ hlam)⟩

/-- **Theorem 2.1 (universal unit-disc counterexample):** for every `α, β, γ, lam > 0` and `ζ ≥ 1`,
there exists `f ∈ 𝒜` satisfying the hypothesis of Theorem 2.1 for which the claimed bound fails
strictly at `z = -3 / 4 ∈ Metric.ball 0 1` and fails to be strict at
`z = -1 / 2 ∈ Metric.ball 0 1`. -/
theorem theorem_2_1_unitDisc_counterexample {α β γ lam ζ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (hlam : 0 < lam) (hζ : 1 ≤ ζ) :
    ∃ f : ℂ → ℂ, IsNormalizedAnalytic f ∧
      IsSubordinate (fun z ↦ (1 - (lam : ℂ)) * dslope (mittagLefflerOp α β γ f) 0 z +
        (lam : ℂ) * dslope (mittagLefflerOp α β (γ + 1) f) 0 z) cardioidMap ∧
      ((dslope (mittagLefflerOp α β γ f) 0 (-3 / 4)) ^ ((ζ⁻¹ : ℝ) : ℂ)).re <
        (cardioidHalfIntegral (γ / lam)) ^ ζ⁻¹ ∧
      ((dslope (mittagLefflerOp α β γ f) 0 (-1 / 2)) ^ ((ζ⁻¹ : ℝ) : ℂ)).re =
        (cardioidHalfIntegral (γ / lam)) ^ ζ⁻¹ := by
  obtain ⟨f, hf, hsub, hd⟩ := exists_thm_2_1_extremal hα hβ hγ hlam
  obtain ⟨h1, h2⟩ := cardioidLinearExtremal_counterexample_vals (div_pos hγ hlam) hζ
  exact ⟨f, hf, hsub, hd ▸ h1, hd ▸ h2⟩

end Theorem21

/-! ### Part 2: Theorem 2.2 (contiguous recurrence in `β`) -/

section Theorem22

private lemma thm_2_2_linear_eq {α β γ lam : ℝ} (hα : 0 < α) (hβ : 0 < β) (hlam : 0 < lam)
    {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    Set.EqOn
      (fun z ↦ (1 - (lam : ℂ)) * dslope (mittagLefflerOp α (β + 1) γ f) 0 z +
        (lam : ℂ) * dslope (mittagLefflerOp α β γ f) 0 z)
      (fun z ↦ dslope (mittagLefflerOp α (β + 1) γ f) 0 z +
        (((β / (lam * α) : ℝ) : ℂ)⁻¹) *
          (z * deriv (dslope (mittagLefflerOp α (β + 1) γ f) 0) z))
      (Metric.ball 0 1) := fun z hz ↦ by
  have hβ_ne : (β : ℂ) ≠ 0 := ofReal_ne_zero.mpr hβ.ne'
  have hα_ne : (α : ℂ) ≠ 0 := ofReal_ne_zero.mpr hα.ne'
  have hlam_ne : (lam : ℂ) ≠ 0 := ofReal_ne_zero.mpr hlam.ne'
  have hrec := dslope_mittagLefflerOp_add_one_beta_eq (α := (α : ℂ)) (by simp [hα]) hβ_ne (γ : ℂ)
    hf.differentiableOn hz
  have hstep : dslope (mittagLefflerOp α β γ f) 0 z =
      dslope (mittagLefflerOp α ((β : ℂ) + 1) γ f) 0 z +
        ((α : ℂ) / (β : ℂ)) *
          (z * deriv (dslope (mittagLefflerOp α ((β : ℂ) + 1) γ f) 0) z) := by
    apply mul_left_cancel₀ hβ_ne; rw [hrec]; field_simp [hβ_ne]
  dsimp only; rw [hstep, ofReal_div, ofReal_mul, inv_div]; field_simp [hα_ne, hβ_ne, hlam_ne]; ring

/-- **Theorem 2.2 (repaired sharp half-disc lower bound):** on `Metric.ball (0 : ℂ) (1 / 2)`,
`(cardioidHalfIntegral (β / (lam * α))) ^ ζ⁻¹ <
  ((dslope (mittagLefflerOp α (β + 1) γ f) 0 z) ^ (ζ⁻¹ : ℂ)).re`. -/
theorem theorem_2_2_halfDisc {α β γ lam ζ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hlam : 0 < lam)
    (hζ : 1 ≤ ζ) {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hsub : IsSubordinate (fun z ↦ (1 - (lam : ℂ)) * dslope (mittagLefflerOp α (β + 1) γ f) 0 z +
      (lam : ℂ) * dslope (mittagLefflerOp α β γ f) 0 z) cardioidMap)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (1 / 2)) :
    (cardioidHalfIntegral (β / (lam * α))) ^ ζ⁻¹ <
      ((dslope (mittagLefflerOp α (β + 1) γ f) 0 z) ^ ((ζ⁻¹ : ℝ) : ℂ)).re := by
  have hop := isNormalizedAnalytic_mittagLefflerOp (α := (α : ℂ)) (β := (β : ℂ) + 1)
    (by simp [hα]) (by simp; linarith) (γ : ℂ) hf
  exact re_cpow_inv_gt_cardioidHalfIntegral_of_linear_subord (div_pos hβ (mul_pos hlam hα)) hζ
    ((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr
      hop.differentiableOn)
    hop.dslope_zero (hsub.congr_left (thm_2_2_linear_eq hα hβ hlam hf)) hz

/-- **Theorem 2.2 (global unit-disc lower bound):** on all of `Metric.ball (0 : ℂ) 1`,
`(4 / (3 * (β / (lam * α) + 2))) ^ ζ⁻¹ <
  ((dslope (mittagLefflerOp α (β + 1) γ f) 0 z) ^ (ζ⁻¹ : ℂ)).re`. -/
theorem theorem_2_2_globalBound {α β γ lam ζ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hlam : 0 < lam)
    (hζ : 1 ≤ ζ) {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hsub : IsSubordinate (fun z ↦ (1 - (lam : ℂ)) * dslope (mittagLefflerOp α (β + 1) γ f) 0 z +
      (lam : ℂ) * dslope (mittagLefflerOp α β γ f) 0 z) cardioidMap)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (4 / (3 * (β / (lam * α) + 2))) ^ ζ⁻¹ <
      ((dslope (mittagLefflerOp α (β + 1) γ f) 0 z) ^ ((ζ⁻¹ : ℝ) : ℂ)).re := by
  have hop := isNormalizedAnalytic_mittagLefflerOp (α := (α : ℂ)) (β := (β : ℂ) + 1)
    (by simp [hα]) (by simp; linarith) (γ : ℂ) hf
  exact re_cpow_inv_gt_global_bound_of_linear_subord (div_pos hβ (mul_pos hlam hα)) hζ
    ((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr
      hop.differentiableOn)
    (hsub.congr_left (thm_2_2_linear_eq hα hβ hlam hf)) hz

private lemma exists_thm_2_2_extremal {α β γ lam : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hlam : 0 < lam) :
    ∃ f : ℂ → ℂ, IsNormalizedAnalytic f ∧
      IsSubordinate (fun z ↦ (1 - (lam : ℂ)) * dslope (mittagLefflerOp α (β + 1) γ f) 0 z +
        (lam : ℂ) * dslope (mittagLefflerOp α β γ f) 0 z) cardioidMap ∧
      dslope (mittagLefflerOp α (β + 1) γ f) 0 = cardioidLinearExtremal (β / (lam * α)) := by
  obtain ⟨f, hf, hfeq⟩ := exists_poly_mittagLefflerOp_eq_extremal (c := β / (lam * α)) hα
    (show 0 < β + 1 by linarith) hγ
  have hfeq' : mittagLefflerOp α ((β : ℂ) + 1) γ f =
      fun z ↦ z * cardioidLinearExtremal (β / (lam * α)) z := funext fun z ↦ by
    simpa [ofReal_add, ofReal_one] using hfeq z
  have hd : dslope (mittagLefflerOp α (β + 1) γ f) 0 = cardioidLinearExtremal (β / (lam * α)) := by
    rw [hfeq']; exact dslope_mul_cardioidLinearExtremal (β / (lam * α))
  refine ⟨f, hf, isSubordinate_cardioidMap_refl.congr_left fun z hz ↦ ?_, hd⟩
  have hlin := thm_2_2_linear_eq (γ := γ) hα hβ hlam hf hz
  dsimp only at hlin; rw [hlin, hd, cardioidLinearExtremal_ode (div_pos hβ (mul_pos hlam hα)) z]

/-- **Theorem 2.2 (sharpness on `Metric.ball 0 (1 / 2)`):** for every `α, β, γ, lam > 0` and
`ζ : ℝ`, an extremal `f ∈ 𝒜` satisfies the hypothesis of Theorem 2.2 and approaches
`(cardioidHalfIntegral (β / (lam * α))) ^ ζ⁻¹` as `x → (-1 / 2)⁺`. -/
theorem theorem_2_2_sharp {α β γ lam : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hlam : 0 < lam) (ζ : ℝ) :
    ∃ f : ℂ → ℂ, IsNormalizedAnalytic f ∧
      IsSubordinate (fun z ↦ (1 - (lam : ℂ)) * dslope (mittagLefflerOp α (β + 1) γ f) 0 z +
        (lam : ℂ) * dslope (mittagLefflerOp α β γ f) 0 z) cardioidMap ∧
      Tendsto (fun x : ℝ ↦ ((dslope (mittagLefflerOp α (β + 1) γ f) 0 (x : ℂ)) ^
        ((ζ⁻¹ : ℝ) : ℂ)).re) (𝓝[>] (-1 / 2 : ℝ))
        (𝓝 ((cardioidHalfIntegral (β / (lam * α))) ^ ζ⁻¹)) := by
  obtain ⟨f, hf, hsub, hd⟩ := exists_thm_2_2_extremal hα hβ hγ hlam
  exact ⟨f, hf, hsub, hd ▸ cardioidLinearExtremal_tendsto_neg_half (div_pos hβ (mul_pos hlam hα))⟩

/-- **Theorem 2.2 (universal unit-disc counterexample):** for every `α, β, γ, lam > 0` and `ζ ≥ 1`,
there exists `f ∈ 𝒜` satisfying the hypothesis of Theorem 2.2 for which the claimed bound fails
strictly at `z = -3 / 4 ∈ Metric.ball 0 1` and fails to be strict at
`z = -1 / 2 ∈ Metric.ball 0 1`. -/
theorem theorem_2_2_unitDisc_counterexample {α β γ lam ζ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (hlam : 0 < lam) (hζ : 1 ≤ ζ) :
    ∃ f : ℂ → ℂ, IsNormalizedAnalytic f ∧
      IsSubordinate (fun z ↦ (1 - (lam : ℂ)) * dslope (mittagLefflerOp α (β + 1) γ f) 0 z +
        (lam : ℂ) * dslope (mittagLefflerOp α β γ f) 0 z) cardioidMap ∧
      ((dslope (mittagLefflerOp α (β + 1) γ f) 0 (-3 / 4)) ^ ((ζ⁻¹ : ℝ) : ℂ)).re <
        (cardioidHalfIntegral (β / (lam * α))) ^ ζ⁻¹ ∧
      ((dslope (mittagLefflerOp α (β + 1) γ f) 0 (-1 / 2)) ^ ((ζ⁻¹ : ℝ) : ℂ)).re =
        (cardioidHalfIntegral (β / (lam * α))) ^ ζ⁻¹ := by
  obtain ⟨f, hf, hsub, hd⟩ := exists_thm_2_2_extremal hα hβ hγ hlam
  obtain ⟨h1, h2⟩ := cardioidLinearExtremal_counterexample_vals (div_pos hβ (mul_pos hlam hα)) hζ
  exact ⟨f, hf, hsub, hd ▸ h1, hd ▸ h2⟩

end Theorem22

/-! ### Part 3: Theorem 2.3 (Bernardi integral operator) -/

section Theorem23

private lemma thm_2_3_linear_eq {α β γ σ lam : ℝ} (hα : 0 < α) (hσ : -1 < σ) (hlam1 : lam < 1)
    {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    Set.EqOn
      (fun z ↦ (1 - (lam : ℂ)) * dslope (mittagLefflerOp α β γ f) 0 z +
        (lam : ℂ) * dslope (mittagLefflerOp α β γ (bernardiOp σ f)) 0 z)
      (fun z ↦ dslope (mittagLefflerOp α β γ (bernardiOp σ f)) 0 z +
        ((((σ + 1) / (1 - lam) : ℝ) : ℂ)⁻¹) *
          (z * deriv (dslope (mittagLefflerOp α β γ (bernardiOp σ f)) 0) z))
      (Metric.ball 0 1) := fun z hz ↦ by
  have hσ1_ne : (σ : ℂ) + 1 ≠ 0 := by exact_mod_cast (show σ + 1 ≠ 0 by linarith)
  have h1lam_ne : (1 : ℂ) - (lam : ℂ) ≠ 0 := by exact_mod_cast (show 1 - lam ≠ 0 by linarith)
  have hrec := dslope_mittagLefflerOp_bernardiOp_eq (α := (α : ℂ)) (σ := (σ : ℂ))
    (by simp [hα]) (β : ℂ) (γ : ℂ) (by simp [hσ]) hf.differentiableOn hz
  have hstep : dslope (mittagLefflerOp α β γ f) 0 z =
      dslope (mittagLefflerOp α β γ (bernardiOp σ f)) 0 z +
        ((σ : ℂ) + 1)⁻¹ *
          (z * deriv (dslope (mittagLefflerOp α β γ (bernardiOp σ f)) 0) z) := by
    apply mul_left_cancel₀ hσ1_ne; rw [hrec]; field_simp [hσ1_ne]
  dsimp only
  rw [hstep, ofReal_div, ofReal_add, ofReal_one, ofReal_sub, ofReal_one, inv_div]
  field_simp [hσ1_ne, h1lam_ne]; ring

/-- **Theorem 2.3 (repaired sharp half-disc lower bound):** on `Metric.ball (0 : ℂ) (1 / 2)`,
`(cardioidHalfIntegral ((σ + 1) / (1 - lam))) ^ ζ⁻¹ <
  ((dslope (mittagLefflerOp α β γ (bernardiOp σ f)) 0 z) ^ (ζ⁻¹ : ℂ)).re`. -/
theorem theorem_2_3_halfDisc {α β γ σ lam ζ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hσ : -1 < σ)
    (hlam1 : lam < 1) (hζ : 1 ≤ ζ) {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hsub : IsSubordinate (fun z ↦ (1 - (lam : ℂ)) * dslope (mittagLefflerOp α β γ f) 0 z +
      (lam : ℂ) * dslope (mittagLefflerOp α β γ (bernardiOp σ f)) 0 z) cardioidMap)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (1 / 2)) :
    (cardioidHalfIntegral ((σ + 1) / (1 - lam))) ^ ζ⁻¹ <
      ((dslope (mittagLefflerOp α β γ (bernardiOp σ f)) 0 z) ^ ((ζ⁻¹ : ℝ) : ℂ)).re := by
  have hop := isNormalizedAnalytic_mittagLefflerOp (α := (α : ℂ)) (β := (β : ℂ))
    (by simp [hα]) (by simp [hβ]) (γ : ℂ)
    (isNormalizedAnalytic_bernardiOp (σ := (σ : ℂ)) (by simp [hσ]) hf)
  exact re_cpow_inv_gt_cardioidHalfIntegral_of_linear_subord
    (div_pos (show 0 < σ + 1 by linarith) (show 0 < 1 - lam by linarith)) hζ
    ((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr
      hop.differentiableOn)
    hop.dslope_zero (hsub.congr_left (thm_2_3_linear_eq hα hσ hlam1 hf)) hz

/-- **Theorem 2.3 (global unit-disc lower bound):** on all of `Metric.ball (0 : ℂ) 1`,
`(4 / (3 * ((σ + 1) / (1 - lam) + 2))) ^ ζ⁻¹ <
  ((dslope (mittagLefflerOp α β γ (bernardiOp σ f)) 0 z) ^ (ζ⁻¹ : ℂ)).re`. -/
theorem theorem_2_3_globalBound {α β γ σ lam ζ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hσ : -1 < σ)
    (hlam1 : lam < 1) (hζ : 1 ≤ ζ) {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hsub : IsSubordinate (fun z ↦ (1 - (lam : ℂ)) * dslope (mittagLefflerOp α β γ f) 0 z +
      (lam : ℂ) * dslope (mittagLefflerOp α β γ (bernardiOp σ f)) 0 z) cardioidMap)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (4 / (3 * ((σ + 1) / (1 - lam) + 2))) ^ ζ⁻¹ <
      ((dslope (mittagLefflerOp α β γ (bernardiOp σ f)) 0 z) ^ ((ζ⁻¹ : ℝ) : ℂ)).re := by
  have hop := isNormalizedAnalytic_mittagLefflerOp (α := (α : ℂ)) (β := (β : ℂ))
    (by simp [hα]) (by simp [hβ]) (γ : ℂ)
    (isNormalizedAnalytic_bernardiOp (σ := (σ : ℂ)) (by simp [hσ]) hf)
  exact re_cpow_inv_gt_global_bound_of_linear_subord
    (div_pos (show 0 < σ + 1 by linarith) (show 0 < 1 - lam by linarith)) hζ
    ((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr
      hop.differentiableOn)
    (hsub.congr_left (thm_2_3_linear_eq hα hσ hlam1 hf)) hz

private lemma bernardiOp_cubic_eqOn {σ : ℝ} (hσ : -1 < σ) (b₁ b₂ : ℂ) :
    Set.EqOn (bernardiOp σ (fun z : ℂ ↦ z + b₁ * z ^ 2 + b₂ * z ^ 3))
      (fun z : ℂ ↦ z + ((σ : ℂ) + 1) / ((σ : ℂ) + 2) * b₁ * z ^ 2 +
        ((σ : ℂ) + 1) / ((σ : ℂ) + 3) * b₂ * z ^ 3) (Metric.ball 0 1) := fun z hz ↦ by
  let g : ℂ → ℂ := fun w ↦ w + b₁ * w ^ 2 + b₂ * w ^ 3
  let a : ℕ → ℂ := fun k ↦ match k with | 1 => 1 | 2 => b₁ | 3 => b₂ | _ => 0
  have hcoeff : ∀ k : ℕ, taylorCoeffZero g k = a k := fun k ↦
    taylorCoeffZero_eq_of_hasSum_on_ball (a := a) (fun w _ ↦ by
      have hsum : HasSum (fun j : ℕ ↦ a j * w ^ j) (∑ j ∈ Finset.range 4, a j * w ^ j) :=
        hasSum_sum_of_ne_finset_zero fun j hj ↦ by
          simp only [Finset.mem_range, not_lt] at hj
          have : a j = 0 := by match j, hj with | n + 4, _ => rfl
          simp [this]
      convert hsum using 1; simp [Finset.sum_range_succ, a, g]) k
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := by dsimp only [g]; fun_prop
  have hs := hasSum_bernardiOp (σ := (σ : ℂ)) (by simp [hσ]) hg_diff hz
  have hfin : HasSum (fun n : ℕ ↦ ((σ : ℂ) + 1) / ((σ : ℂ) + 1 + n) * taylorCoeffZero g (n + 1) *
      z ^ (n + 1)) (∑ n ∈ Finset.range 3, ((σ : ℂ) + 1) / ((σ : ℂ) + 1 + n) *
        taylorCoeffZero g (n + 1) * z ^ (n + 1)) :=
    hasSum_sum_of_ne_finset_zero fun n hn ↦ by
      simp only [Finset.mem_range, not_lt] at hn; rw [hcoeff (n + 1)]
      have : a (n + 1) = 0 := by match n, hn with | m + 3, _ => rfl
      simp [this]
  rw [hs.unique hfin, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, hcoeff 1, hcoeff 2, hcoeff 3]
  have hσ1_ne : (σ : ℂ) + 1 ≠ 0 := by exact_mod_cast (show σ + 1 ≠ 0 by linarith)
  simp only [a, Nat.cast_zero, add_zero, div_self hσ1_ne, one_mul, Nat.cast_one, Nat.cast_ofNat,
    Nat.reduceAdd, pow_one]
  rw [show (σ : ℂ) + 1 + 1 = (σ : ℂ) + 2 by ring, show (σ : ℂ) + 1 + 2 = (σ : ℂ) + 3 by ring]

private lemma exists_thm_2_3_extremal {α β γ σ lam : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hσ : -1 < σ) (hlam1 : lam < 1) :
    ∃ f : ℂ → ℂ, IsNormalizedAnalytic f ∧
      IsSubordinate (fun z ↦ (1 - (lam : ℂ)) * dslope (mittagLefflerOp α β γ f) 0 z +
        (lam : ℂ) * dslope (mittagLefflerOp α β γ (bernardiOp σ f)) 0 z) cardioidMap ∧
      Set.EqOn (dslope (mittagLefflerOp α β γ (bernardiOp σ f)) 0)
        (cardioidLinearExtremal ((σ + 1) / (1 - lam))) (Metric.ball 0 1) := by
  set c : ℝ := (σ + 1) / (1 - lam)
  have hc : 0 < c := div_pos (show 0 < σ + 1 by linarith) (show 0 < 1 - lam by linarith)
  let b₁ : ℂ := ((σ : ℂ) + 2) / ((σ : ℂ) + 1) * ((4 * c / (3 * (c + 1)) : ℝ) : ℂ)
  let b₂ : ℂ := ((σ : ℂ) + 3) / ((σ : ℂ) + 1) * ((2 * c / (3 * (c + 2)) : ℝ) : ℂ)
  let b : ℕ → ℂ := fun n ↦ match n with | 0 => 1 | 1 => b₁ | 2 => b₂ | _ => 0
  obtain ⟨f, hf, hfeq⟩ := exists_poly_mittagLefflerOp_eq (α := (α : ℂ)) (β := (β : ℂ))
    (γ := (γ : ℂ)) (by simp [hα]) (by simp [hβ]) (by simp [hγ]) (N := 3) (by omega) b rfl
  have hml_eq : mittagLefflerOp α β γ f = fun z ↦ z + b₁ * z ^ 2 + b₂ * z ^ 3 := funext fun z ↦ by
    rw [hfeq z, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add]; simp only [b, Nat.reduceAdd, pow_one, one_mul]
  have hσ1_ne : (σ : ℂ) + 1 ≠ 0 := by exact_mod_cast (show σ + 1 ≠ 0 by linarith)
  have hσ2_ne : (σ : ℂ) + 2 ≠ 0 := by exact_mod_cast (show σ + 2 ≠ 0 by linarith)
  have hσ3_ne : (σ : ℂ) + 3 ≠ 0 := by exact_mod_cast (show σ + 3 ≠ 0 by linarith)
  have hcomp_eqOn : Set.EqOn (mittagLefflerOp α β γ (bernardiOp σ f))
      (fun z ↦ z * cardioidLinearExtremal c z) (Metric.ball 0 1) := fun z hz ↦ by
    rw [mittagLefflerOp_bernardiOp_eqOn (α := (α : ℂ)) (σ := (σ : ℂ)) (by simp [hα]) (β : ℂ)
      (γ : ℂ) (by simp [hσ]) hf.differentiableOn hz, hml_eq, bernardiOp_cubic_eqOn hσ b₁ b₂ hz]
    dsimp only [b₁, b₂]; rw [cardioidLinearExtremal_apply]; field_simp [hσ1_ne, hσ2_ne, hσ3_ne]
  have hd_eqOn : Set.EqOn (dslope (mittagLefflerOp α β γ (bernardiOp σ f)) 0)
      (cardioidLinearExtremal c) (Metric.ball 0 1) := by
    rw [← dslope_mul_cardioidLinearExtremal c]; exact dslope_congr_ball hcomp_eqOn
  refine ⟨f, hf, isSubordinate_cardioidMap_refl.congr_left fun z hz ↦ ?_, hd_eqOn⟩
  have hlin := thm_2_3_linear_eq (β := β) (γ := γ) hα hσ hlam1 hf hz
  dsimp only at hlin
  rw [hlin, hd_eqOn hz, (hd_eqOn.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq,
    cardioidLinearExtremal_ode hc z]

/-- **Theorem 2.3 (sharpness on `Metric.ball 0 (1 / 2)`):** for every `α, β, γ > 0`, `-1 < σ`,
`lam < 1`, and `ζ : ℝ`, an extremal `f ∈ 𝒜` satisfies the hypothesis of Theorem 2.3 and
approaches `(cardioidHalfIntegral ((σ + 1) / (1 - lam))) ^ ζ⁻¹` as `x → (-1 / 2)⁺`. -/
theorem theorem_2_3_sharp {α β γ σ lam : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hσ : -1 < σ) (hlam1 : lam < 1) (ζ : ℝ) :
    ∃ f : ℂ → ℂ, IsNormalizedAnalytic f ∧
      IsSubordinate (fun z ↦ (1 - (lam : ℂ)) * dslope (mittagLefflerOp α β γ f) 0 z +
        (lam : ℂ) * dslope (mittagLefflerOp α β γ (bernardiOp σ f)) 0 z) cardioidMap ∧
      Tendsto (fun x : ℝ ↦ ((dslope (mittagLefflerOp α β γ (bernardiOp σ f)) 0 (x : ℂ)) ^
        ((ζ⁻¹ : ℝ) : ℂ)).re) (𝓝[>] (-1 / 2 : ℝ))
        (𝓝 ((cardioidHalfIntegral ((σ + 1) / (1 - lam))) ^ ζ⁻¹)) := by
  obtain ⟨f, hf, hsub, hd_eqOn⟩ := exists_thm_2_3_extremal hα hβ hγ hσ hlam1
  refine ⟨f, hf, hsub,
    (cardioidLinearExtremal_tendsto_neg_half
      (div_pos (show 0 < σ + 1 by linarith) (show 0 < 1 - lam by linarith))).congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show (-1 / 2 : ℝ) < 0 by norm_num)] with x hx
  have hx_ball : (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  rw [hd_eqOn hx_ball]

/-- **Theorem 2.3 (universal unit-disc counterexample):** for every `α, β, γ > 0`, `-1 < σ`,
`lam < 1`, and `ζ ≥ 1`, there exists `f ∈ 𝒜` satisfying the hypothesis of Theorem 2.3 for which
the claimed bound fails strictly at `z = -3 / 4 ∈ Metric.ball 0 1` and fails to be strict at
`z = -1 / 2 ∈ Metric.ball 0 1`. -/
theorem theorem_2_3_unitDisc_counterexample {α β γ σ lam ζ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (hσ : -1 < σ) (hlam1 : lam < 1) (hζ : 1 ≤ ζ) :
    ∃ f : ℂ → ℂ, IsNormalizedAnalytic f ∧
      IsSubordinate (fun z ↦ (1 - (lam : ℂ)) * dslope (mittagLefflerOp α β γ f) 0 z +
        (lam : ℂ) * dslope (mittagLefflerOp α β γ (bernardiOp σ f)) 0 z) cardioidMap ∧
      ((dslope (mittagLefflerOp α β γ (bernardiOp σ f)) 0 (-3 / 4)) ^ ((ζ⁻¹ : ℝ) : ℂ)).re <
        (cardioidHalfIntegral ((σ + 1) / (1 - lam))) ^ ζ⁻¹ ∧
      ((dslope (mittagLefflerOp α β γ (bernardiOp σ f)) 0 (-1 / 2)) ^ ((ζ⁻¹ : ℝ) : ℂ)).re =
        (cardioidHalfIntegral ((σ + 1) / (1 - lam))) ^ ζ⁻¹ := by
  obtain ⟨f, hf, hsub, hd_eqOn⟩ := exists_thm_2_3_extremal hα hβ hγ hσ hlam1
  obtain ⟨h1, h2⟩ := cardioidLinearExtremal_counterexample_vals
    (div_pos (show 0 < σ + 1 by linarith) (show 0 < 1 - lam by linarith)) hζ
  have hm34 : (-3 / 4 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have hm12 : (-1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  exact ⟨f, hf, hsub, by rw [hd_eqOn hm34]; exact h1, by rw [hd_eqOn hm12]; exact h2⟩

end Theorem23

end Papers.arxiv_2510_23560

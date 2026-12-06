module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yi C. Huang, "Refined Qualitative Properties of Euclidean Heat Content", arXiv:2504.19217v1
(staged 2025-04-27 source), https://arxiv.org/abs/2504.19217v1. Original paper copyright (c) 2025
Yi C. Huang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2504_19217.Basic

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

/-!
# Time Derivatives, Convexity, and Semigroup Identities for Heat Content

Establishes the kernel time-derivative formulas, differentiation under the integral sign for
$H_\Omega(t)$ on $(0, \infty)$, the semigroup representation of the first three derivatives
(in particular `(0.2)` / `(e:convexkey)`), monotonicity and convexity of $H_\Omega$ on
$[0, \infty)$, nonpositivity of $H_\Omega'''$, and log-convexity of $H_\Omega$.

## Main declarations

* `Papers.arxiv_2504_19217.hasDerivAt_heatKernel_eq`, `Papers.arxiv_2504_19217.deriv_heatKernel_eq`:
  equation `(e:kernel)` for $\partial_t p_t(x, y)$.
* `Papers.arxiv_2504_19217.heatKernelSecondPoly`,
  `Papers.arxiv_2504_19217.iteratedDeriv_two_heatKernel_eq`:
  exact second time-derivative formula $\partial_t^2 p_t(x, y)$.
* `Papers.arxiv_2504_19217.hasDerivAt_heatContent`,
  `Papers.arxiv_2504_19217.deriv_heatContent_eq_integral`,
  `Papers.arxiv_2504_19217.hasDerivAt_deriv_heatContent`,
  `Papers.arxiv_2504_19217.iteratedDeriv_two_heatContent_eq_integral`:
  differentiation under the integral sign for $H_\Omega(t)$ on $(0, \infty)$.
* `Papers.arxiv_2504_19217.laplacian_heatKernel_convolution_indicator_eq`:
  $\Delta (e^{t\Delta}\chi_\Omega)(x) = \int_\Omega \partial_t p_t(x, y)\,dy$.
* `Papers.arxiv_2504_19217.iteratedDeriv_two_heatContent_two_mul_eq`,
  `Papers.arxiv_2504_19217.iteratedDeriv_two_mul_heatContent_two_mul_eq`:
  equation `(e:convexkey)` for $\frac{d^2}{dt^2} H_\Omega(2t)$.
* `Papers.arxiv_2504_19217.deriv_heatContent_nonpos`,
  `Papers.arxiv_2504_19217.iteratedDeriv_two_heatContent_nonneg`,
  `Papers.arxiv_2504_19217.iteratedDeriv_three_heatContent_nonpos`:
  signs of the first three derivatives ($H_\Omega' \le 0$, $H_\Omega'' \ge 0$, $H_\Omega''' \le 0$).
* `Papers.arxiv_2504_19217.antitoneOn_heatContent`, `Papers.arxiv_2504_19217.convexOn_heatContent`,
  `Papers.arxiv_2504_19217.monotoneOn_deriv_heatContent`,
  `Papers.arxiv_2504_19217.antitoneOn_iteratedDeriv_two_heatContent`:
  monotonicity and convexity of $H_\Omega$, $H_\Omega'$, and $H_\Omega''$.
* `Papers.arxiv_2504_19217.semigroup_logConvex_heatContent`:
  $(H_\Omega'(t))^2 \le H_\Omega''(t) H_\Omega(t)$ for $t > 0$.

## Source correspondence

* Source: Yi C. Huang, *Refined Qualitative Properties of Euclidean Heat Content*,
  `arXiv:2504.19217v1` (staged 2025-04-27 source), monotonicity and convexity from `(e:form)`,
  `(e:convexkey)`, $\Delta(e^{t\Delta}\chi_\Omega)(x) = \int_\Omega \partial_t p_t(x, y)\,dy$,
  `(e:kernel)`, and $\frac{d^3}{dt^3} H_\Omega(t) \le 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_19217

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Real Set Topology
open scoped ContDiff Convolution InnerProductSpace

/-! ### 1. Kernel Time Derivatives and Uniform Bounds -/

section KernelTimeDerivs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Time derivative of the Euclidean heat kernel at `t > 0`:
`∂_t K_t(z) = (1 / t) * (-dim E / 2 + ‖z‖² / (4 * t)) * K_t(z)`. -/
theorem hasDerivAt_heatKernel_eq {t : ℝ} (ht : 0 < t) (z : E) :
    HasDerivAt (fun s ↦ TauCeti.heatKernel s z)
      ((1 / t) * (-(finrank ℝ E : ℝ) / 2 + ‖z‖ ^ 2 / (4 * t)) *
        TauCeti.heatKernel t z) t := by
  refine (TauCeti.hasDerivAt_heatKernel ht z).congr_deriv ?_
  rw [TauCeti.laplacian_heatKernel]
  ring

/-- For `t > 0` and `z : E`,
`deriv (fun s ↦ K_s(z)) t = (1 / t) * (-dim E / 2 + ‖z‖² / (4 * t)) * K_t(z)`. -/
theorem deriv_heatKernel_eq {t : ℝ} (ht : 0 < t) (z : E) :
    deriv (fun s ↦ TauCeti.heatKernel s z) t =
      (1 / t) * (-(finrank ℝ E : ℝ) / 2 + ‖z‖ ^ 2 / (4 * t)) *
        TauCeti.heatKernel t z :=
  (hasDerivAt_heatKernel_eq ht z).deriv

/-- Quadratic polynomial `Q_n(u) = u² / 16 - (n + 2) u / 4 + n (n + 2) / 4` appearing in the
second time derivative `∂_t² K_t(z) = Q_n(‖z‖² / t) * K_t(z) / t²`. -/
@[expose] def heatKernelSecondPoly (n u : ℝ) : ℝ :=
  u ^ 2 / 16 - (n + 2) / 4 * u + n * (n + 2) / 4

/-- Definitional expansion of `heatKernelSecondPoly`. -/
theorem heatKernelSecondPoly_def (n u : ℝ) :
    heatKernelSecondPoly n u = u ^ 2 / 16 - (n + 2) / 4 * u + n * (n + 2) / 4 :=
  rfl

/-- Second time-derivative `HasDerivAt` formula for `TauCeti.heatKernel` at `t > 0`. -/
theorem hasDerivAt_deriv_heatKernel {t : ℝ} (ht : 0 < t) (z : E) :
    HasDerivAt (fun s ↦ deriv (fun u ↦ TauCeti.heatKernel u z) s)
      (heatKernelSecondPoly (finrank ℝ E : ℝ) (‖z‖ ^ 2 / t) *
        TauCeti.heatKernel t z / t ^ 2) t := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set r2 : ℝ := ‖z‖ ^ 2
  let g : ℝ → ℝ := fun s ↦ (1 / s) * (-n / 2 + r2 / (4 * s)) * TauCeti.heatKernel s z
  have hg_eq : (fun s ↦ deriv (fun u ↦ TauCeti.heatKernel u z) s) =ᶠ[𝓝 t] g := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    exact deriv_heatKernel_eq hs z
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 / s) * (-n / 2 + r2 / (4 * s)))
      ((-1 / t ^ 2) * (-n / 2 + r2 / (4 * t)) + (1 / t) * (-r2 / (4 * t ^ 2))) t := by
    have hinv : HasDerivAt (fun s : ℝ ↦ 1 / s) (-1 / t ^ 2) t := by
      simpa [one_div, neg_div] using hasDerivAt_inv ht.ne'
    have hlin : HasDerivAt (fun s : ℝ ↦ -n / 2 + r2 / (4 * s)) (-r2 / (4 * t ^ 2)) t := by
      have h4 : HasDerivAt (fun s : ℝ ↦ (r2 / 4) * s⁻¹) ((r2 / 4) * (-(t ^ 2)⁻¹)) t :=
        (hasDerivAt_inv ht.ne').const_mul (r2 / 4)
      refine ((hasDerivAt_const t (-n / 2)).add h4).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
      · simp [div_eq_mul_inv]; ring
      · ring
    exact hinv.mul hlin
  have hprod := h1.mul (hasDerivAt_heatKernel_eq ht z)
  refine (hprod.congr_of_eventuallyEq hg_eq).congr_deriv ?_
  simp only [heatKernelSecondPoly_def, n, r2]
  field_simp [ht.ne']
  ring

/-- `iteratedDeriv 2` formula for `TauCeti.heatKernel` at `t > 0`. -/
theorem iteratedDeriv_two_heatKernel_eq {t : ℝ} (ht : 0 < t) (z : E) :
    iteratedDeriv 2 (fun s ↦ TauCeti.heatKernel s z) t =
      heatKernelSecondPoly (finrank ℝ E : ℝ) (‖z‖ ^ 2 / t) *
        TauCeti.heatKernel t z / t ^ 2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_heatKernel ht z).deriv

private lemma rpow_mul_exp_neg_le_one (a : ℝ) :
    a * Real.exp (-a) ≤ 1 := by
  have h := Real.add_one_le_exp a
  have hexp_pos : 0 < Real.exp a := Real.exp_pos a
  rw [Real.exp_neg]
  calc a * (Real.exp a)⁻¹ ≤ (Real.exp a) * (Real.exp a)⁻¹ := by
        gcongr
        linarith
    _ = 1 := mul_inv_cancel₀ hexp_pos.ne'

private lemma sq_mul_exp_neg_le_four {a : ℝ} (ha : 0 ≤ a) :
    a ^ 2 * Real.exp (-a) ≤ 4 := by
  have h := Real.add_one_le_exp (a / 2)
  have hexp : a / 2 ≤ Real.exp (a / 2) := by linarith
  have hsq : a ^ 2 / 4 ≤ Real.exp a := by
    calc a ^ 2 / 4 = (a / 2) ^ 2 := by ring
      _ ≤ (Real.exp (a / 2)) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg ha zero_le_two) hexp 2
      _ = Real.exp a := by rw [← Real.exp_nat_mul]; congr 1; ring
  rw [Real.exp_neg]
  calc a ^ 2 * (Real.exp a)⁻¹ ≤ (4 * Real.exp a) * (Real.exp a)⁻¹ := by
        gcongr
        linarith
    _ = 4 := by field_simp [(Real.exp_pos a).ne']

private lemma exists_bound_deriv_heatKernel {t : ℝ} (ht : 0 < t) :
    ∃ B : ℝ, ∀ s ∈ ball t (t / 2), ∀ z : E,
      ‖deriv (fun u ↦ TauCeti.heatKernel u z) s‖ ≤ B := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set c0 : ℝ := (4 * π * (t / 2)) ^ (-n / 2)
  refine ⟨(2 / t) * (n / 2 + 1) * c0, fun s hs z ↦ ?_⟩
  have hs_pos : t / 2 < s := by
    rw [mem_ball, Real.dist_eq, abs_lt] at hs
    linarith [hs.1]
  have hs0 : 0 < s := by linarith
  set a : ℝ := ‖z‖ ^ 2 / (4 * s)
  have ha : 0 ≤ a := by positivity
  have hK_le : TauCeti.heatKernel s z ≤ c0 * Real.exp (-a) := by
    rw [TauCeti.heatKernel_apply, show -‖z‖ ^ 2 / (4 * s) = -a by simp only [a]; ring]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr)
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) zero_le_two)
  rw [deriv_heatKernel_eq hs0 z, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (one_div_pos.mpr hs0), abs_of_pos (TauCeti.heatKernel_pos hs0 z)]
  have hcoeff : |-n / 2 + a| ≤ n / 2 + a := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos zero_lt_two,
      abs_of_nonneg ha]
  have hs_inv : 1 / s ≤ 2 / t := by
    rw [div_le_div_iff₀ hs0 ht]
    linarith
  have hc0 : 0 ≤ c0 := by positivity
  calc (1 / s) * |-n / 2 + a| * TauCeti.heatKernel s z
      ≤ (1 / s) * (n / 2 + a) * (c0 * Real.exp (-a)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hcoeff (by positivity)) hK_le
          (TauCeti.heatKernel_pos hs0 z).le (by positivity)
    _ = (1 / s) * c0 * ((n / 2) * Real.exp (-a) + a * Real.exp (-a)) := by ring
    _ ≤ (1 / s) * c0 * ((n / 2) * 1 + 1) := by
        gcongr
        · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
        · exact rpow_mul_exp_neg_le_one a
    _ = (1 / s) * (n / 2 + 1) * c0 := by ring
    _ ≤ (2 / t) * (n / 2 + 1) * c0 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs_inv (by positivity)) hc0

private lemma exists_bound_iteratedDeriv_two_heatKernel {t : ℝ} (ht : 0 < t) :
    ∃ B : ℝ, ∀ s ∈ ball t (t / 2), ∀ z : E,
      ‖iteratedDeriv 2 (fun u ↦ TauCeti.heatKernel u z) s‖ ≤ B := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set c0 : ℝ := (4 * π * (t / 2)) ^ (-n / 2)
  refine ⟨(4 + (n + 2) + n * (n + 2) / 4) * c0 / (t / 2) ^ 2, fun s hs z ↦ ?_⟩
  have hs_pos : t / 2 < s := by
    rw [mem_ball, Real.dist_eq, abs_lt] at hs
    linarith [hs.1]
  have hs0 : 0 < s := by linarith
  set a : ℝ := ‖z‖ ^ 2 / (4 * s)
  have ha : 0 ≤ a := by positivity
  have hK_le : TauCeti.heatKernel s z ≤ c0 * Real.exp (-a) := by
    rw [TauCeti.heatKernel_apply, show -‖z‖ ^ 2 / (4 * s) = -a by simp only [a]; ring]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr)
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) zero_le_two)
  rw [iteratedDeriv_two_heatKernel_eq hs0 z, Real.norm_eq_abs, abs_div, abs_mul,
    abs_of_pos (sq_pos_of_pos hs0), abs_of_pos (TauCeti.heatKernel_pos hs0 z)]
  have hu : ‖z‖ ^ 2 / s = 4 * a := by simp only [a]; ring
  have hpoly : |heatKernelSecondPoly n (4 * a)| ≤ a ^ 2 + (n + 2) * a + n * (n + 2) / 4 := by
    rw [heatKernelSecondPoly_def]
    have hsplit : (4 * a) ^ 2 / 16 - (n + 2) / 4 * (4 * a) + n * (n + 2) / 4 =
        a ^ 2 - (n + 2) * a + n * (n + 2) / 4 := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    refine add_le_add ((abs_sub _ _).trans ?_) ?_
    · rw [abs_of_nonneg (sq_nonneg a), abs_of_nonneg (by positivity)]
    · rw [abs_of_nonneg (by positivity)]
  have hnum : |heatKernelSecondPoly n (4 * a)| * TauCeti.heatKernel s z ≤
      (4 + (n + 2) + n * (n + 2) / 4) * c0 := by
    calc |heatKernelSecondPoly n (4 * a)| * TauCeti.heatKernel s z
        ≤ (a ^ 2 + (n + 2) * a + n * (n + 2) / 4) * (c0 * Real.exp (-a)) := by
          refine mul_le_mul hpoly hK_le (TauCeti.heatKernel_pos hs0 z).le (by positivity)
      _ = c0 * (a ^ 2 * Real.exp (-a) + (n + 2) * (a * Real.exp (-a)) +
          (n * (n + 2) / 4) * Real.exp (-a)) := by ring
      _ ≤ c0 * (4 + (n + 2) * 1 + (n * (n + 2) / 4) * 1) := by
          gcongr
          · exact sq_mul_exp_neg_le_four ha
          · exact rpow_mul_exp_neg_le_one a
          · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
      _ = (4 + (n + 2) + n * (n + 2) / 4) * c0 := by ring
  rw [hu]
  calc |heatKernelSecondPoly n (4 * a)| * TauCeti.heatKernel s z / s ^ 2
      ≤ (4 + (n + 2) + n * (n + 2) / 4) * c0 / s ^ 2 :=
        div_le_div_of_nonneg_right hnum (sq_nonneg s)
    _ ≤ (4 + (n + 2) + n * (n + 2) / 4) * c0 / (t / 2) ^ 2 := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        exact pow_le_pow_left₀ (by positivity) hs_pos.le 2

end KernelTimeDerivs

section HeatContentDerivs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### 2. Differentiation of `heatContent` Under the Integral Sign -/

private lemma integrable_heatKernel_prod {Ω : Set E} (hΩfin : volume Ω ≠ ⊤)
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun p : E × E ↦ TauCeti.heatKernel t (p.1 - p.2))
      ((volume.restrict Ω).prod (volume.restrict Ω)) := by
  have _ : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hΩfin
  refine (integrable_const ((4 * π * t) ^ (-(finrank ℝ E : ℝ) / 2))).mono' ?_
    (ae_of_all _ fun p ↦ ?_)
  · exact ((TauCeti.contDiff_heatKernel t (k := 0)).continuous.comp
      (continuous_fst.sub continuous_snd)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (TauCeti.heatKernel_pos ht _).le]
    exact TauCeti.heatKernel_le ht _

private lemma heatContent_eq_prod_integral {Ω : Set E} (hΩfin : volume Ω ≠ ⊤)
    {t : ℝ} (ht : 0 < t) :
    heatContent Ω t =
      ∫ p : E × E, TauCeti.heatKernel t (p.1 - p.2)
        ∂((volume.restrict Ω).prod (volume.restrict Ω)) := by
  have _ : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hΩfin
  rw [heatContent_of_pos Ω ht]
  exact (integral_prod (fun p : E × E ↦ TauCeti.heatKernel t (p.1 - p.2))
    (integrable_heatKernel_prod hΩfin ht)).symm

/-- For `Ω` of finite measure (`volume Ω ≠ ⊤`) and `t > 0`, `heatContent Ω` is differentiable at
`t` with derivative `∫ x in Ω, ∫ y in Ω, ∂_t K_t(x - y)`. -/
theorem hasDerivAt_heatContent {Ω : Set E} (hΩfin : volume Ω ≠ ⊤) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (heatContent Ω)
      (∫ x in Ω, ∫ y in Ω, deriv (fun s ↦ TauCeti.heatKernel s (x - y)) t) t := by
  have _ : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hΩfin
  let μ : Measure (E × E) := (volume.restrict Ω).prod (volume.restrict Ω)
  obtain ⟨B, hB⟩ := exists_bound_deriv_heatKernel (E := E) ht
  have hs_ball : ball t (t / 2) ∈ 𝓝 t := ball_mem_nhds t (half_pos ht)
  have hF_meas : ∀ᶠ s in 𝓝 t,
      AEStronglyMeasurable (fun p : E × E ↦ TauCeti.heatKernel s (p.1 - p.2)) μ :=
    Eventually.of_forall fun s ↦ ((TauCeti.contDiff_heatKernel s (k := 0)).continuous.comp
      (continuous_fst.sub continuous_snd)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable
      (fun p : E × E ↦ deriv (fun s ↦ TauCeti.heatKernel s (p.1 - p.2)) t) μ := by
    have hcont : Continuous fun p : E × E ↦
        (1 / t) * (-(finrank ℝ E : ℝ) / 2 + ‖p.1 - p.2‖ ^ 2 / (4 * t)) *
          TauCeti.heatKernel t (p.1 - p.2) :=
      (continuous_const.mul (continuous_const.add
        (((continuous_fst.sub continuous_snd).norm.pow 2).div_const _))).mul
        ((TauCeti.contDiff_heatKernel t (k := 0)).continuous.comp
          (continuous_fst.sub continuous_snd))
    exact hcont.aestronglyMeasurable.congr (ae_of_all _ fun p ↦ (deriv_heatKernel_eq ht _).symm)
  have h_diff : ∀ᵐ p ∂μ, ∀ s ∈ ball t (t / 2),
      HasDerivAt (fun u ↦ TauCeti.heatKernel u (p.1 - p.2))
        (deriv (fun u ↦ TauCeti.heatKernel u (p.1 - p.2)) s) s := by
    refine ae_of_all _ fun p s hs ↦ ?_
    have hs0 : 0 < s := by
      rw [mem_ball, Real.dist_eq, abs_lt] at hs
      linarith [hs.1]
    exact (hasDerivAt_heatKernel_eq hs0 (p.1 - p.2)).congr_deriv (deriv_heatKernel_eq hs0 _).symm
  obtain ⟨hF'_int, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_ball hF_meas
    (integrable_heatKernel_prod hΩfin ht) hF'_meas
    (ae_of_all _ fun p s hs ↦ hB s hs (p.1 - p.2)) (integrable_const B) h_diff
  have hcongr : heatContent Ω =ᶠ[𝓝 t]
      fun s ↦ ∫ p : E × E, TauCeti.heatKernel s (p.1 - p.2) ∂μ := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    exact heatContent_eq_prod_integral hΩfin hs
  refine (hderiv.congr_of_eventuallyEq hcongr).congr_deriv ?_
  exact integral_prod _ hF'_int

/-- For `Ω` of finite measure (`volume Ω ≠ ⊤`) and `t > 0`, the first time derivative of
`heatContent Ω` at `t` equals the double integral `∫ x in Ω, ∫ y in Ω, ∂_t K_t(x - y)`. -/
theorem deriv_heatContent_eq_integral {Ω : Set E} (hΩfin : volume Ω ≠ ⊤) {t : ℝ} (ht : 0 < t) :
    deriv (heatContent Ω) t =
      ∫ x in Ω, ∫ y in Ω, deriv (fun s ↦ TauCeti.heatKernel s (x - y)) t :=
  (hasDerivAt_heatContent hΩfin ht).deriv

/-- For `Ω` of finite measure (`volume Ω ≠ ⊤`) and `t > 0`, `deriv (heatContent Ω)` is
differentiable at `t` with derivative `∫ x in Ω, ∫ y in Ω, ∂_t² K_t(x - y)`. -/
theorem hasDerivAt_deriv_heatContent {Ω : Set E} (hΩfin : volume Ω ≠ ⊤) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv (heatContent Ω))
      (∫ x in Ω, ∫ y in Ω, iteratedDeriv 2 (fun s ↦ TauCeti.heatKernel s (x - y)) t) t := by
  have _ : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hΩfin
  let μ : Measure (E × E) := (volume.restrict Ω).prod (volume.restrict Ω)
  obtain ⟨B, hB⟩ := exists_bound_iteratedDeriv_two_heatKernel (E := E) ht
  have hs_ball : ball t (t / 2) ∈ 𝓝 t := ball_mem_nhds t (half_pos ht)
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable
      (fun p : E × E ↦ deriv (fun u ↦ TauCeti.heatKernel u (p.1 - p.2)) s) μ := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    have hcont : Continuous fun p : E × E ↦
        (1 / s) * (-(finrank ℝ E : ℝ) / 2 + ‖p.1 - p.2‖ ^ 2 / (4 * s)) *
          TauCeti.heatKernel s (p.1 - p.2) :=
      (continuous_const.mul (continuous_const.add
        (((continuous_fst.sub continuous_snd).norm.pow 2).div_const _))).mul
        ((TauCeti.contDiff_heatKernel s (k := 0)).continuous.comp
          (continuous_fst.sub continuous_snd))
    exact hcont.aestronglyMeasurable.congr (ae_of_all _ fun p ↦ (deriv_heatKernel_eq hs _).symm)
  have hF_int : Integrable
      (fun p : E × E ↦ deriv (fun u ↦ TauCeti.heatKernel u (p.1 - p.2)) t) μ := by
    obtain ⟨B₁, hB₁⟩ := exists_bound_deriv_heatKernel (E := E) ht
    exact (integrable_const B₁).mono' hF_meas.self_of_nhds
      (ae_of_all _ fun p ↦ hB₁ t (mem_ball_self (half_pos ht)) (p.1 - p.2))
  have hF'_meas : AEStronglyMeasurable
      (fun p : E × E ↦ iteratedDeriv 2 (fun u ↦ TauCeti.heatKernel u (p.1 - p.2)) t) μ := by
    have hcont : Continuous fun p : E × E ↦
        heatKernelSecondPoly (finrank ℝ E : ℝ) (‖p.1 - p.2‖ ^ 2 / t) *
          TauCeti.heatKernel t (p.1 - p.2) / t ^ 2 := by
      have hpoly : Continuous fun p : E × E ↦
          heatKernelSecondPoly (finrank ℝ E : ℝ) (‖p.1 - p.2‖ ^ 2 / t) := by
        simp only [heatKernelSecondPoly_def]
        exact ((((continuous_fst.sub continuous_snd).norm.pow 2).div_const t).pow 2 |>.div_const
          16 |>.sub (continuous_const.mul
            (((continuous_fst.sub continuous_snd).norm.pow 2).div_const t))).add continuous_const
      exact (hpoly.mul ((TauCeti.contDiff_heatKernel t (k := 0)).continuous.comp
        (continuous_fst.sub continuous_snd))).div_const _
    exact hcont.aestronglyMeasurable.congr
      (ae_of_all _ fun p ↦ (iteratedDeriv_two_heatKernel_eq ht _).symm)
  have h_diff : ∀ᵐ p ∂μ, ∀ s ∈ ball t (t / 2),
      HasDerivAt (fun u ↦ deriv (fun r ↦ TauCeti.heatKernel r (p.1 - p.2)) u)
        (iteratedDeriv 2 (fun r ↦ TauCeti.heatKernel r (p.1 - p.2)) s) s := by
    refine ae_of_all _ fun p s hs ↦ ?_
    have hs0 : 0 < s := by
      rw [mem_ball, Real.dist_eq, abs_lt] at hs
      linarith [hs.1]
    exact (hasDerivAt_deriv_heatKernel hs0 (p.1 - p.2)).congr_deriv
      (iteratedDeriv_two_heatKernel_eq hs0 _).symm
  obtain ⟨hF'_int, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_ball hF_meas
    hF_int hF'_meas (ae_of_all _ fun p s hs ↦ hB s hs (p.1 - p.2)) (integrable_const B) h_diff
  have hcongr : deriv (heatContent Ω) =ᶠ[𝓝 t]
      fun s ↦ ∫ p : E × E, deriv (fun u ↦ TauCeti.heatKernel u (p.1 - p.2)) s ∂μ := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    have h1 := deriv_heatContent_eq_integral hΩfin hs
    have hF_int_s : Integrable
        (fun p : E × E ↦ deriv (fun u ↦ TauCeti.heatKernel u (p.1 - p.2)) s) μ := by
      obtain ⟨Bs, hBs⟩ := exists_bound_deriv_heatKernel (E := E) hs
      refine (integrable_const Bs).mono' ?_
        (ae_of_all _ fun p ↦ hBs s (mem_ball_self (half_pos hs)) (p.1 - p.2))
      have hcont : Continuous fun p : E × E ↦
          (1 / s) * (-(finrank ℝ E : ℝ) / 2 + ‖p.1 - p.2‖ ^ 2 / (4 * s)) *
            TauCeti.heatKernel s (p.1 - p.2) :=
        (continuous_const.mul (continuous_const.add
          (((continuous_fst.sub continuous_snd).norm.pow 2).div_const _))).mul
          ((TauCeti.contDiff_heatKernel s (k := 0)).continuous.comp
            (continuous_fst.sub continuous_snd))
      exact hcont.aestronglyMeasurable.congr (ae_of_all _ fun p ↦ (deriv_heatKernel_eq hs _).symm)
    rw [h1, integral_prod _ hF_int_s]
  refine (hderiv.congr_of_eventuallyEq hcongr).congr_deriv ?_
  exact integral_prod _ hF'_int

/-- For `Ω` of finite measure (`volume Ω ≠ ⊤`) and `t > 0`, the second time derivative of
`heatContent Ω` at `t` equals the double integral `∫ x in Ω, ∫ y in Ω, ∂_t² K_t(x - y)`. -/
theorem iteratedDeriv_two_heatContent_eq_integral {Ω : Set E} (hΩfin : volume Ω ≠ ⊤) {t : ℝ}
    (ht : 0 < t) :
    iteratedDeriv 2 (heatContent Ω) t =
      ∫ x in Ω, ∫ y in Ω, iteratedDeriv 2 (fun s ↦ TauCeti.heatKernel s (x - y)) t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_heatContent hΩfin ht).deriv

/-! ### 3. Semigroup Derivative Identities and Derivative Signs -/

private lemma measurable_indicator_one {Ω : Set E} (hΩm : MeasurableSet Ω) :
    AEStronglyMeasurable (Ω.indicator (fun _ ↦ (1 : ℝ))) volume :=
  (measurable_const.indicator hΩm).aestronglyMeasurable

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
private lemma norm_indicator_one_le (Ω : Set E) (y : E) :
    ‖Ω.indicator (fun _ ↦ (1 : ℝ)) y‖ ≤ 1 := by
  by_cases hy : y ∈ Ω <;> simp [hy]

private lemma integrable_indicator_one {Ω : Set E} (hΩm : MeasurableSet Ω)
    (hΩfin : volume Ω ≠ ⊤) : Integrable (Ω.indicator (fun _ ↦ (1 : ℝ))) volume :=
  (integrableOn_const hΩfin).integrable_indicator hΩm

/-- For measurable `Ω`, `t > 0`, and `x : E`, `Δ (K_t ⋆ χ_Ω)(x) = ∫ y in Ω, ∂_t K_t(x - y)`. -/
theorem laplacian_heatKernel_convolution_indicator_eq {Ω : Set E} (hΩm : MeasurableSet Ω)
    {t : ℝ} (ht : 0 < t) (x : E) :
    Δ (TauCeti.heatKernel t ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) x =
      ∫ y in Ω, deriv (fun s ↦ TauCeti.heatKernel s (x - y)) t := by
  rw [TauCeti.laplacian_heatKernel_convolution ht (measurable_indicator_one hΩm)
    (ae_of_all _ (norm_indicator_one_le Ω)) x, convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hsub := MeasureTheory.integral_sub_left_eq_self
    (fun y : E ↦ Δ (TauCeti.heatKernel t : E → ℝ) (x - y) * Ω.indicator (fun _ ↦ (1 : ℝ)) y)
    (volume : Measure E) x
  simp only [sub_sub_cancel] at hsub
  rw [hsub, ← integral_indicator hΩm]
  congr 1 with y
  by_cases hy : y ∈ Ω
  · simp only [Set.indicator_of_mem hy, mul_one]
    exact (TauCeti.hasDerivAt_heatKernel ht (x - y)).deriv.symm
  · simp [hy]

private lemma integrable_iteratedFDeriv_heatKernel_conv_indicator {Ω : Set E}
    (hΩm : MeasurableSet Ω) (hΩfin : volume Ω ≠ ⊤) {t : ℝ} (ht : 0 < t) (m : ℕ) :
    Integrable (fun x : E ↦
      iteratedFDeriv ℝ m (TauCeti.heatKernel t ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) x) volume := by
  have h1 : Integrable (fun x : E ↦
      (iteratedFDeriv ℝ m (TauCeti.heatKernel t : E → ℝ) ⋆[
        ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin m ↦ E) ℝ, volume]
          Ω.indicator (fun _ ↦ (1 : ℝ))) x) volume :=
    (TauCeti.integrable_iteratedFDeriv_heatKernel ht m).integrable_convolution
      (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin m ↦ E) ℝ)
      (integrable_indicator_one hΩm hΩfin)
  refine h1.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [TauCeti.iteratedFDeriv_heatKernel_convolution ht (measurable_indicator_one hΩm)
    (ae_of_all _ (norm_indicator_one_le Ω)) m x, convolution_def]
  simp [ContinuousMultilinearMap.smulRightL_apply]

private lemma integrable_heatKernel_conv_indicator {Ω : Set E} (hΩm : MeasurableSet Ω)
    (hΩfin : volume Ω ≠ ⊤) {t : ℝ} (ht : 0 < t) :
    Integrable (TauCeti.heatKernel t ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) volume :=
  (TauCeti.integrable_heatKernel ht).integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ)
    (integrable_indicator_one hΩm hΩfin)

private lemma integrable_laplacian_heatKernel_conv_indicator {Ω : Set E} (hΩm : MeasurableSet Ω)
    (hΩfin : volume Ω ≠ ⊤) {t : ℝ} (ht : 0 < t) :
    Integrable (Δ (TauCeti.heatKernel t ⋆ Ω.indicator (fun _ ↦ (1 : ℝ)))) volume := by
  have h2 := integrable_iteratedFDeriv_heatKernel_conv_indicator hΩm hΩfin ht 2
  have hL : Δ (TauCeti.heatKernel t ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) = fun x ↦
      (∑ i : Fin (finrank ℝ E), ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ
        ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i])
        (iteratedFDeriv ℝ 2 (TauCeti.heatKernel t ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) x) :=
    funext (TauCeti.laplacian_eq_traceL_iteratedFDeriv _)
  rw [hL]
  exact ContinuousLinearMap.integrable_comp _ h2

private lemma bound_norm_laplacian_heatKernel_conv_indicator {Ω : Set E} (_hΩm : MeasurableSet Ω)
    {t : ℝ} (ht : 0 < t) (x : E) :
    ‖Δ (TauCeti.heatKernel t ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) x‖ ≤
      finrank ℝ E * ∫ z : E, ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel t : E → ℝ) z‖ := by
  have h1 := TauCeti.norm_laplacian_le
    (TauCeti.heatKernel t ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) x
  have h2 := TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le ht
    (ae_of_all _ (norm_indicator_one_le Ω)) 2 x
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans_eq (mul_one _)) (Nat.cast_nonneg _))

private lemma integrable_fderiv_apply_heatKernel_conv_indicator {Ω : Set E} (hΩm : MeasurableSet Ω)
    (hΩfin : volume Ω ≠ ⊤) {t : ℝ} (ht : 0 < t) (v : E) :
    Integrable (fun x : E ↦
      fderiv ℝ (TauCeti.heatKernel t ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) x v) volume := by
  have h1 := integrable_iteratedFDeriv_heatKernel_conv_indicator hΩm hΩfin ht 1
  have heq : (fun x : E ↦ fderiv ℝ (TauCeti.heatKernel t ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) x v) =
      fun x ↦ (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ E) ℝ (fun _ ↦ v))
        (iteratedFDeriv ℝ 1 (TauCeti.heatKernel t ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) x) := by
    funext x
    simp [iteratedFDeriv_one_apply]
  rw [heq]
  exact ContinuousLinearMap.integrable_comp _ h1

private lemma integrable_snd_deriv_apply_heatKernel_conv_indicator {Ω : Set E}
    (hΩm : MeasurableSet Ω) (hΩfin : volume Ω ≠ ⊤) {t : ℝ} (ht : 0 < t) (v : E) :
    Integrable (fun x : E ↦ fderiv ℝ (fun y ↦
      fderiv ℝ (TauCeti.heatKernel t ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) y v) x v) volume := by
  have h2 := integrable_iteratedFDeriv_heatKernel_conv_indicator hΩm hΩfin ht 2
  have hcd : ContDiff ℝ (∞ : WithTop ℕ∞)
      (TauCeti.heatKernel t ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) :=
    TauCeti.contDiff_heatKernel_convolution ht
      (ae_of_all _ (norm_indicator_one_le Ω))
  have heq : (fun x : E ↦ fderiv ℝ (fun y ↦
      fderiv ℝ (TauCeti.heatKernel t ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) y v) x v) =
      fun x ↦ (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![v, v])
        (iteratedFDeriv ℝ 2 (TauCeti.heatKernel t ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) x) := by
    funext x
    have h1 := (hcd.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x
    rw [fderiv_clm_apply h1 (differentiableAt_const _)]
    simp [iteratedFDeriv_two_apply]
  rw [heq]
  exact ContinuousLinearMap.integrable_comp _ h2

private lemma integrable_fderiv_laplacian_apply_heatKernel_conv_indicator {Ω : Set E}
    (hΩm : MeasurableSet Ω) (hΩfin : volume Ω ≠ ⊤) {t : ℝ} (ht : 0 < t) (v : E) :
    Integrable (fun x : E ↦
      fderiv ℝ (Δ (TauCeti.heatKernel t ⋆ Ω.indicator (fun _ ↦ (1 : ℝ)))) x v) volume := by
  have h3 := integrable_iteratedFDeriv_heatKernel_conv_indicator hΩm hΩfin ht 3
  let T : (E [×3]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ∑ i : Fin (finrank ℝ E), ContinuousMultilinearMap.apply ℝ (fun _ : Fin 3 ↦ E) ℝ
      ![v, stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i]
  have hcd : ContDiff ℝ (∞ : WithTop ℕ∞)
      (TauCeti.heatKernel t ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) :=
    TauCeti.contDiff_heatKernel_convolution ht
      (ae_of_all _ (norm_indicator_one_le Ω))
  let L : (E [×2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ∑ i : Fin (finrank ℝ E), ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ
      ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i]
  have hL : Δ (TauCeti.heatKernel t ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) =
      L ∘ iteratedFDeriv ℝ 2 (TauCeti.heatKernel t ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) := by
    funext x
    simp [TauCeti.laplacian_eq_traceL_iteratedFDeriv, L]
  have heq : (fun x : E ↦
      fderiv ℝ (Δ (TauCeti.heatKernel t ⋆ Ω.indicator (fun _ ↦ (1 : ℝ)))) x v) = T ∘
        iteratedFDeriv ℝ 3 (TauCeti.heatKernel t ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) := by
    funext x
    have hdiff2 : DifferentiableAt ℝ
        (iteratedFDeriv ℝ 2 (TauCeti.heatKernel t ⋆ Ω.indicator (fun _ ↦ (1 : ℝ)))) x :=
      hcd.differentiable_iteratedFDeriv (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 2)) x
    rw [hL, (L.hasFDerivAt.comp x hdiff2.hasFDerivAt).fderiv]
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, L, T,
      sum_apply, ContinuousMultilinearMap.apply_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [iteratedFDeriv_succ_apply_left]
    rfl
  rw [heq]
  exact T.integrable_comp h3

private lemma integrable_snd_deriv_laplacian_apply_heatKernel_conv_indicator {Ω : Set E}
    (hΩm : MeasurableSet Ω) (hΩfin : volume Ω ≠ ⊤) {t : ℝ} (ht : 0 < t) (v : E) :
    Integrable (fun x : E ↦ fderiv ℝ (fun y ↦
      fderiv ℝ (Δ (TauCeti.heatKernel t ⋆ Ω.indicator (fun _ ↦ (1 : ℝ)))) y v) x v) volume := by
  have h4 := integrable_iteratedFDeriv_heatKernel_conv_indicator hΩm hΩfin ht 4
  let T : (E [×4]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ∑ i : Fin (finrank ℝ E), ContinuousMultilinearMap.apply ℝ (fun _ : Fin 4 ↦ E) ℝ
      ![v, v, stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i]
  have hcd : ContDiff ℝ (∞ : WithTop ℕ∞)
      (TauCeti.heatKernel t ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) :=
    TauCeti.contDiff_heatKernel_convolution ht
      (ae_of_all _ (norm_indicator_one_le Ω))
  let L : (E [×2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ∑ i : Fin (finrank ℝ E), ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ
      ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i]
  have hL : Δ (TauCeti.heatKernel t ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) =
      L ∘ iteratedFDeriv ℝ 2 (TauCeti.heatKernel t ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) := by
    funext x
    simp [TauCeti.laplacian_eq_traceL_iteratedFDeriv, L]
  let Lv : (E [×3]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ∑ i : Fin (finrank ℝ E), ContinuousMultilinearMap.apply ℝ (fun _ : Fin 3 ↦ E) ℝ
      ![v, stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i]
  have h1 : (fun y ↦ fderiv ℝ (Δ (TauCeti.heatKernel t ⋆ Ω.indicator (fun _ ↦ (1 : ℝ)))) y v) =
      Lv ∘ iteratedFDeriv ℝ 3 (TauCeti.heatKernel t ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) := by
    funext y
    have hd2 := hcd.differentiable_iteratedFDeriv (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 2)) y
    rw [hL, (L.hasFDerivAt.comp y hd2.hasFDerivAt).fderiv]
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
      sum_apply, ContinuousMultilinearMap.apply_apply, L, Lv]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [iteratedFDeriv_succ_apply_left]
    rfl
  have heq : (fun x : E ↦ fderiv ℝ (fun y ↦
      fderiv ℝ (Δ (TauCeti.heatKernel t ⋆ Ω.indicator (fun _ ↦ (1 : ℝ)))) y v) x v) =
      T ∘ iteratedFDeriv ℝ 4 (TauCeti.heatKernel t ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) := by
    funext x
    have hd3 := hcd.differentiable_iteratedFDeriv (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 3)) x
    rw [h1, (Lv.hasFDerivAt.comp x hd3.hasFDerivAt).fderiv]
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
      sum_apply, ContinuousMultilinearMap.apply_apply, Lv, T]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [iteratedFDeriv_succ_apply_left]
    rfl
  rw [heq]
  exact T.integrable_comp h4

private lemma integral_mul_laplacian_eq_neg_sum_pair {f g : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfg' : ∀ i : Fin (finrank ℝ E), Integrable (fun x ↦
      f x * fderiv ℝ g x (stdOrthonormalBasis ℝ E i)) volume)
    (hf'g' : ∀ i : Fin (finrank ℝ E), Integrable (fun x ↦
      fderiv ℝ f x (stdOrthonormalBasis ℝ E i) * fderiv ℝ g x (stdOrthonormalBasis ℝ E i)) volume)
    (hfg'' : ∀ i : Fin (finrank ℝ E), Integrable (fun x ↦
      f x * fderiv ℝ (fun y ↦ fderiv ℝ g y (stdOrthonormalBasis ℝ E i)) x
        (stdOrthonormalBasis ℝ E i)) volume) :
    ∫ x, f x * Δ g x = -∑ i : Fin (finrank ℝ E),
      ∫ x, fderiv ℝ f x (stdOrthonormalBasis ℝ E i) *
        fderiv ℝ g x (stdOrthonormalBasis ℝ E i) := by
  let b := stdOrthonormalBasis ℝ E
  have h1g : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hΔg (x : E) : Δ g x = ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ g y (b i)) x (b i) :=
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (h1g.differentiable one_ne_zero x)
  simp_rw [hΔg, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ ↦ hfg'' i, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure E))
    (hf'g' i) (hfg'' i) (hfg' i) (fun x _ ↦ hf.differentiable (by norm_num) x)
    (fun x _ ↦ (h1g.differentiable one_ne_zero x).clm_apply (differentiableAt_const _))
  linarith

private lemma integral_mul_laplacian_eq_neg_sum {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_inf : ∃ C, ∀ x, |f x| ≤ C)
    (hDf1 : ∀ v, Integrable (fun x ↦ fderiv ℝ f x v) volume)
    (hDf_inf : ∃ C, ∀ x, ‖fderiv ℝ f x‖ ≤ C)
    (hD2f1 : ∀ i : Fin (finrank ℝ E), Integrable (fun x ↦ fderiv ℝ (fun y ↦
      fderiv ℝ f y (stdOrthonormalBasis ℝ E i)) x (stdOrthonormalBasis ℝ E i)) volume) :
    ∫ x, f x * Δ f x = -∑ i : Fin (finrank ℝ E),
      ∫ x, fderiv ℝ f x (stdOrthonormalBasis ℝ E i) ^ 2 := by
  obtain ⟨Cf, hCf⟩ := hf_inf
  obtain ⟨CDf, hCDf⟩ := hDf_inf
  let b := stdOrthonormalBasis ℝ E
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hint1 (i : Fin (finrank ℝ E)) :
      Integrable (fun x ↦ f x * fderiv ℝ (fun y ↦ fderiv ℝ f y (b i)) x (b i)) volume := by
    refine ((hD2f1 i).norm.const_mul Cf).mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · exact (hf.continuous.mul (((h1.clm_apply contDiff_const).continuous_fderiv
        one_ne_zero).clm_apply continuous_const)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hCf x) le_rfl (abs_nonneg _) (by linarith [abs_nonneg (f x), hCf x])
  have hint2 (i : Fin (finrank ℝ E)) :
      Integrable (fun x ↦ fderiv ℝ f x (b i) * fderiv ℝ f x (b i)) volume := by
    refine ((hDf1 (b i)).norm.const_mul (CDf * ‖b i‖)).mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · exact ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const).mul
        ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const) |>.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hCDf x) (norm_nonneg _))) le_rfl (abs_nonneg _)
        (mul_nonneg (by linarith [norm_nonneg (fderiv ℝ f x), hCDf x]) (norm_nonneg _))
  have hint3 (i : Fin (finrank ℝ E)) :
      Integrable (fun x ↦ f x * fderiv ℝ f x (b i)) volume := by
    refine ((hDf1 (b i)).norm.const_mul Cf).mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · exact (hf.continuous.mul ((hf.continuous_fderiv (by norm_num)).clm_apply
        continuous_const)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hCf x) le_rfl (abs_nonneg _) (by linarith [abs_nonneg (f x), hCf x])
  rw [integral_mul_laplacian_eq_neg_sum_pair hf hf hint3 hint2 hint1]
  simp_rw [sq]

private lemma hasDerivAt_integral_mul_heatKernel_convolution
    {w g : E → ℝ} (hw : Integrable w volume) (_hg : AEStronglyMeasurable g volume)
    {M : ℝ} (hM : ∀ᵐ y, ‖g y‖ ≤ M) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ ∫ z, w z * (TauCeti.heatKernel s ⋆ g) z)
      (∫ z, w z * Δ (TauCeti.heatKernel t ⋆ g) z) t := by
  have hM0 : 0 ≤ M := by
    obtain ⟨y, hy⟩ := hM.exists
    exact (norm_nonneg _).trans hy
  obtain ⟨C2, hC2⟩ := TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_le (E := E) 2
  set C0 : ℝ := max C2 0
  let B : ℝ := (finrank ℝ E : ℝ) * (C0 * (t / 2) ^ (-1 : ℝ)) * M
  have hs_ball : ball t (t / 2) ∈ 𝓝 t := ball_mem_nhds t (half_pos ht)
  have hF_meas : ∀ᶠ s in 𝓝 t,
      AEStronglyMeasurable (fun z ↦ w z * (TauCeti.heatKernel s ⋆ g) z) volume := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    exact hw.aestronglyMeasurable.mul
      (TauCeti.contDiff_heatKernel_convolution hs hM).continuous.aestronglyMeasurable
  have hF_int : Integrable (fun z ↦ w z * (TauCeti.heatKernel t ⋆ g) z) volume := by
    refine (hw.norm.mul_const M).mono' hF_meas.self_of_nhds (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (TauCeti.norm_heatKernel_convolution_le ht hM z) (abs_nonneg _)
  have hF'_meas : AEStronglyMeasurable (fun z ↦ w z * Δ (TauCeti.heatKernel t ⋆ g) z) volume :=
    hw.aestronglyMeasurable.mul ((TauCeti.contDiff_heatKernel_convolution ht hM).of_le
      (by simp) |>.continuous_laplacian.aestronglyMeasurable)
  have h_bound : ∀ᵐ z ∂volume, ∀ s ∈ ball t (t / 2),
      ‖w z * Δ (TauCeti.heatKernel s ⋆ g) z‖ ≤ ‖w z‖ * B := by
    refine ae_of_all _ fun z s hs ↦ ?_
    have hs0 : t / 2 < s := by
      rw [mem_ball, Real.dist_eq, abs_lt] at hs
      linarith [hs.1]
    have hs_pos : 0 < s := by linarith
    have hL1 := TauCeti.norm_laplacian_le (TauCeti.heatKernel s ⋆ g) z
    have hL2 := TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le hs_pos hM 2 z
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv] at hL1
    have hK2 : ∫ y : E, ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel s : E → ℝ) y‖ ≤
        C0 * (t / 2) ^ (-1 : ℝ) := by
      have hc := hC2 s hs_pos
      simp only [Nat.cast_ofNat] at hc
      have hpow : s ^ (-(2 : ℝ) / 2) ≤ (t / 2) ^ (-1 : ℝ) := by
        rw [show -(2 : ℝ) / 2 = -1 by norm_num]
        exact Real.rpow_le_rpow_of_nonpos (half_pos ht) hs0.le (by norm_num)
      calc ∫ y : E, ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel s : E → ℝ) y‖
          ≤ C2 * s ^ (-(2 : ℝ) / 2) := hc
        _ ≤ C0 * (t / 2) ^ (-1 : ℝ) := by
            gcongr
            exact le_max_left _ _
    have hΔ_le : ‖Δ (TauCeti.heatKernel s ⋆ g) z‖ ≤ B := by
      calc ‖Δ (TauCeti.heatKernel s ⋆ g) z‖
          ≤ finrank ℝ E * ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel s ⋆ g) z‖ := hL1
        _ ≤ finrank ℝ E *
            ((∫ y : E, ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel s : E → ℝ) y‖) * M) :=
            mul_le_mul_of_nonneg_left hL2 (Nat.cast_nonneg _)
        _ ≤ finrank ℝ E * ((C0 * (t / 2) ^ (-1 : ℝ)) * M) := by gcongr
        _ = B := by simp only [B]; ring
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left hΔ_le (abs_nonneg _)
  have h_diff : ∀ᵐ z ∂volume, ∀ s ∈ ball t (t / 2),
      HasDerivAt (fun u ↦ w z * (TauCeti.heatKernel u ⋆ g) z)
        (w z * Δ (TauCeti.heatKernel s ⋆ g) z) s := by
    refine ae_of_all _ fun z s hs ↦ ?_
    have hs0 : 0 < s := by
      rw [mem_ball, Real.dist_eq, abs_lt] at hs
      linarith [hs.1]
    exact (TauCeti.hasDerivAt_heatKernel_convolution hs0 hM z).const_mul (w z)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_ball hF_meas hF_int hF'_meas
    h_bound (hw.norm.mul_const B) h_diff).2

/-- For measurable `Ω` of finite measure and `a, b > 0`,
`H_Ω(a + b) = ∫ z, (K_a ⋆ χ_Ω)(z) * (K_b ⋆ χ_Ω)(z)`. -/
theorem heatContent_add_eq_integral_mul_convolution {Ω : Set E} (hΩm : MeasurableSet Ω)
    (hΩfin : volume Ω ≠ ⊤) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    heatContent Ω (a + b) =
      ∫ z, (TauCeti.heatKernel a ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) z *
        (TauCeti.heatKernel b ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) z := by
  let S := TauCeti.heatSemigroup (E := E) (F := ℝ) (p := 2) ENNReal.ofNat_ne_top
  let χ := indicatorLp Ω hΩm hΩfin
  have h1 : heatContent Ω (a + b) = ⟪S.realOperator a χ, S.realOperator b χ⟫_ℝ := by
    rw [heatContent_eq_inner_heatSemigroup hΩm hΩfin (by positivity)]
    change ⟪S.realOperator (a + b) χ, χ⟫_ℝ = ⟪S.realOperator a χ, S.realOperator b χ⟫_ℝ
    rw [S.toStronglyContinuousSemigroup.realOperator_add_apply a b ha.le hb.le χ,
      inner_heatSemigroup_realOperator_eq, real_inner_comm]
  rw [h1, L2.inner_def]
  have ha' : a.toNNReal ≠ 0 := (Real.toNNReal_pos.2 ha).ne'
  have hb' : b.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hb).ne'
  have hrepa : (S.realOperator a χ : E → ℝ) =ᵐ[volume]
      TauCeti.heatKernel a ⋆ Ω.indicator (fun _ ↦ (1 : ℝ)) := by
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def,
      TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply]
    have h := TauCeti.heatSemigroup_ae_eq_convolution_coeFn (E := E) (F := ℝ) (p := 2)
      ENNReal.ofNat_ne_top ha' χ
    simp only [Real.coe_toNNReal a ha.le] at h
    exact h.trans (EventuallyEq.of_eq
      (convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ) EventuallyEq.rfl
        (indicatorLp_ae_eq hΩm hΩfin)))
  have hrepb : (S.realOperator b χ : E → ℝ) =ᵐ[volume]
      TauCeti.heatKernel b ⋆ Ω.indicator (fun _ ↦ (1 : ℝ)) := by
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def,
      TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply]
    have h := TauCeti.heatSemigroup_ae_eq_convolution_coeFn (E := E) (F := ℝ) (p := 2)
      ENNReal.ofNat_ne_top hb' χ
    simp only [Real.coe_toNNReal b hb.le] at h
    exact h.trans (EventuallyEq.of_eq
      (convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ) EventuallyEq.rfl
        (indicatorLp_ae_eq hΩm hΩfin)))
  refine integral_congr_ae ?_
  filter_upwards [hrepa, hrepb] with z hza hzb
  simp [hza, hzb, mul_comm]

/-- For measurable `Ω` of finite measure and `a, b > 0`,
`H_Ω'(a + b) = ∫ z, (K_a ⋆ χ_Ω)(z) * Δ(K_b ⋆ χ_Ω)(z)`. -/
theorem deriv_heatContent_add_eq_integral_mul_laplacian {Ω : Set E} (hΩm : MeasurableSet Ω)
    (hΩfin : volume Ω ≠ ⊤) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    deriv (heatContent Ω) (a + b) =
      ∫ z, (TauCeti.heatKernel a ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) z *
        Δ (TauCeti.heatKernel b ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) z := by
  have hd1 := hasDerivAt_integral_mul_heatKernel_convolution
    (integrable_heatKernel_conv_indicator hΩm hΩfin ha) (measurable_indicator_one hΩm)
    (ae_of_all _ (norm_indicator_one_le Ω)) hb
  have hd2 : HasDerivAt (fun s ↦ heatContent Ω (a + s)) (deriv (heatContent Ω) (a + b)) b := by
    have hcomp := (hasDerivAt_heatContent hΩfin (add_pos ha hb)).comp b
      ((hasDerivAt_id b).const_add a)
    refine hcomp.congr_deriv ?_
    rw [(hasDerivAt_heatContent hΩfin (add_pos ha hb)).deriv, mul_one]
  have heq : (fun s ↦ heatContent Ω (a + s)) =ᶠ[𝓝 b] fun s ↦
      ∫ z, (TauCeti.heatKernel a ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) z *
        (TauCeti.heatKernel s ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) z := by
    filter_upwards [eventually_gt_nhds hb] with s hs
    exact heatContent_add_eq_integral_mul_convolution hΩm hΩfin ha hs
  exact hd2.unique (hd1.congr_of_eventuallyEq heq)

/-- For measurable `Ω` of finite measure and `t > 0`,
`H_Ω'(2t) = -∑ i, ∫ z, (∂_{e_i} (K_t ⋆ χ_Ω)(z))²`. -/
theorem deriv_heatContent_two_mul_eq_neg_energy {Ω : Set E} (hΩm : MeasurableSet Ω)
    (hΩfin : volume Ω ≠ ⊤) {t : ℝ} (ht : 0 < t) :
    deriv (heatContent Ω) (2 * t) =
      -∑ i : Fin (finrank ℝ E),
        ∫ z, fderiv ℝ (TauCeti.heatKernel t ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) z
          (stdOrthonormalBasis ℝ E i) ^ 2 := by
  rw [two_mul, deriv_heatContent_add_eq_integral_mul_laplacian hΩm hΩfin ht ht]
  have hcd : ContDiff ℝ 2 (TauCeti.heatKernel t ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) :=
    (TauCeti.contDiff_heatKernel_convolution ht
      (ae_of_all _ (norm_indicator_one_le Ω))).of_le (by simp)
  refine integral_mul_laplacian_eq_neg_sum hcd
    ⟨1, fun x ↦ by
      simpa [Real.norm_eq_abs] using TauCeti.norm_heatKernel_convolution_le ht
        (ae_of_all _ (norm_indicator_one_le Ω)) x⟩
    (fun v ↦ integrable_fderiv_apply_heatKernel_conv_indicator hΩm hΩfin ht v)
    ⟨∫ z, ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel t : E → ℝ) z‖, fun x ↦ by
      simpa [norm_iteratedFDeriv_one] using
        TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le ht
          (ae_of_all _ (norm_indicator_one_le Ω)) 1 x⟩
    (fun i ↦ integrable_snd_deriv_apply_heatKernel_conv_indicator hΩm hΩfin ht _)

/-- For measurable `Ω` of finite measure and `t > 0`, `H_Ω'(t) ≤ 0`. -/
theorem deriv_heatContent_nonpos {Ω : Set E} (hΩm : MeasurableSet Ω) (hΩfin : volume Ω ≠ ⊤)
    {t : ℝ} (ht : 0 < t) : deriv (heatContent Ω) t ≤ 0 := by
  have ht2 : 0 < t / 2 := half_pos ht
  have heq := deriv_heatContent_two_mul_eq_neg_energy hΩm hΩfin ht2
  rw [show 2 * (t / 2) = t by ring] at heq
  rw [heq]
  exact neg_nonpos.mpr (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun z ↦ sq_nonneg _)

/-- For measurable `Ω` of finite measure and `a, b > 0`,
`H_Ω''(a + b) = ∫ z, Δ(K_a ⋆ χ_Ω)(z) * Δ(K_b ⋆ χ_Ω)(z)`. -/
theorem iteratedDeriv_two_heatContent_add_eq_integral_mul {Ω : Set E} (hΩm : MeasurableSet Ω)
    (hΩfin : volume Ω ≠ ⊤) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    iteratedDeriv 2 (heatContent Ω) (a + b) =
      ∫ z, Δ (TauCeti.heatKernel a ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) z *
        Δ (TauCeti.heatKernel b ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) z := by
  have hd1 := hasDerivAt_integral_mul_heatKernel_convolution
    (integrable_laplacian_heatKernel_conv_indicator hΩm hΩfin hb) (measurable_indicator_one hΩm)
    (ae_of_all _ (norm_indicator_one_le Ω)) ha
  have hcomm : (fun s ↦ deriv (heatContent Ω) (s + b)) =ᶠ[𝓝 a] fun s ↦
      ∫ z, Δ (TauCeti.heatKernel b ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) z *
        (TauCeti.heatKernel s ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) z := by
    filter_upwards [eventually_gt_nhds ha] with s hs
    rw [deriv_heatContent_add_eq_integral_mul_laplacian hΩm hΩfin hs hb]
    congr 1 with z
    ring
  have hd2 : HasDerivAt (fun s ↦ deriv (heatContent Ω) (s + b))
      (iteratedDeriv 2 (heatContent Ω) (a + b)) a := by
    have hcomp := (hasDerivAt_deriv_heatContent hΩfin (add_pos ha hb)).comp a
      ((hasDerivAt_id a).add_const b)
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    refine hcomp.congr_deriv ?_
    rw [(hasDerivAt_deriv_heatContent hΩfin (add_pos ha hb)).deriv, mul_one]
  have heq := hd2.unique (hd1.congr_of_eventuallyEq hcomm)
  calc iteratedDeriv 2 (heatContent Ω) (a + b)
      = ∫ z, Δ (TauCeti.heatKernel b ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) z *
          Δ (TauCeti.heatKernel a ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) z := heq
    _ = ∫ z, Δ (TauCeti.heatKernel a ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) z *
          Δ (TauCeti.heatKernel b ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) z := by
        congr 1 with z
        ring

/-- **Semigroup `L²`-norm identity for `H_Ω''(2t)`.** For measurable `Ω` of finite measure and
`t > 0`, `H_Ω''(2t) = ∫ z, (Δ (K_t ⋆ χ_Ω)(z))²`. -/
theorem iteratedDeriv_two_heatContent_two_mul_eq {Ω : Set E} (hΩm : MeasurableSet Ω)
    (hΩfin : volume Ω ≠ ⊤) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv 2 (heatContent Ω) (2 * t) =
      ∫ z, Δ (TauCeti.heatKernel t ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) z ^ 2 := by
  rw [two_mul, iteratedDeriv_two_heatContent_add_eq_integral_mul hΩm hΩfin ht ht]
  congr 1 with z
  ring

/-- **Second time derivative of `s ↦ H_Ω(2s)`.** For measurable `Ω` of finite measure and `t > 0`,
`iteratedDeriv 2 (fun s ↦ H_Ω(2s)) t = 4 * ∫ z, (Δ (K_t ⋆ χ_Ω)(z))²`. -/
theorem iteratedDeriv_two_mul_heatContent_two_mul_eq {Ω : Set E} (hΩm : MeasurableSet Ω)
    (hΩfin : volume Ω ≠ ⊤) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv 2 (fun s ↦ heatContent Ω (2 * s)) t =
      4 * ∫ z, Δ (TauCeti.heatKernel t ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) z ^ 2 := by
  have h1 : ∀ s, 0 < s →
      HasDerivAt (fun r ↦ heatContent Ω (2 * r)) (2 * deriv (heatContent Ω) (2 * s)) s := by
    intro s hs
    have hc := (hasDerivAt_heatContent hΩfin (by positivity : 0 < 2 * s)).comp s
      ((hasDerivAt_id s).const_mul 2)
    refine hc.congr_deriv ?_
    rw [(hasDerivAt_heatContent hΩfin (by positivity : 0 < 2 * s)).deriv]
    ring
  have hderiv_eq : (fun s ↦ deriv (fun r ↦ heatContent Ω (2 * r)) s) =ᶠ[𝓝 t]
      fun s ↦ 2 * deriv (heatContent Ω) (2 * s) := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    exact (h1 s hs).deriv
  have h2 : HasDerivAt (fun s ↦ 2 * deriv (heatContent Ω) (2 * s))
      (4 * iteratedDeriv 2 (heatContent Ω) (2 * t)) t := by
    have hc := (hasDerivAt_deriv_heatContent hΩfin (by positivity : 0 < 2 * t)).comp t
      ((hasDerivAt_id t).const_mul 2)
    have hmul := hc.const_mul 2
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    refine hmul.congr_deriv ?_
    rw [(hasDerivAt_deriv_heatContent hΩfin (by positivity : 0 < 2 * t)).deriv]
    ring
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    (h2.congr_of_eventuallyEq hderiv_eq).deriv,
    iteratedDeriv_two_heatContent_two_mul_eq hΩm hΩfin ht]

/-- For measurable `Ω` of finite measure and `t > 0`, `0 ≤ H_Ω''(t)`. -/
theorem iteratedDeriv_two_heatContent_nonneg {Ω : Set E} (hΩm : MeasurableSet Ω)
    (hΩfin : volume Ω ≠ ⊤) {t : ℝ} (ht : 0 < t) :
    0 ≤ iteratedDeriv 2 (heatContent Ω) t := by
  have heq := iteratedDeriv_two_heatContent_two_mul_eq hΩm hΩfin (half_pos ht)
  rw [show 2 * (t / 2) = t by ring] at heq
  rw [heq]
  exact integral_nonneg fun z ↦ sq_nonneg _

private lemma shifted_heatKernel_deriv_props {τ : ℝ} (hτ : 0 < τ) (x : E) :
    (∀ y, Δ (fun z : E ↦ TauCeti.heatKernel τ (x - z)) y =
      Δ (TauCeti.heatKernel τ : E → ℝ) (x - y)) ∧
    (∃ C ≥ 0, ∀ y, ‖fderiv ℝ (fun z : E ↦ TauCeti.heatKernel τ (x - z)) y‖ ≤ C) ∧
    (∀ v : E, Integrable (fun y ↦
      fderiv ℝ (fun z : E ↦ TauCeti.heatKernel τ (x - z)) y v) volume) ∧
    (∀ v : E, Integrable (fun y ↦
      fderiv ℝ (fun z ↦ fderiv ℝ (fun w : E ↦ TauCeti.heatKernel τ (x - w)) z v) y v)
        volume) := by
  let K : E → ℝ := fun z ↦ TauCeti.heatKernel τ (x - z)
  have hKτ_cd : ContDiff ℝ 2 (TauCeti.heatKernel τ : E → ℝ) := TauCeti.contDiff_heatKernel τ
  have hK_fderiv (z : E) : fderiv ℝ K z = -(fderiv ℝ (TauCeti.heatKernel τ) (x - z)) := by
    have hK' : K = (TauCeti.heatKernel τ) ∘ (fun w ↦ x - w) := rfl
    have hd := (hKτ_cd.differentiable (by norm_num) (x - z)).hasFDerivAt.comp z
      ((hasFDerivAt_const x z).sub (hasFDerivAt_id z))
    rw [hK', hd.fderiv]
    ext v
    simp
  refine ⟨fun y ↦ ?_, ?_, fun v ↦ ?_, fun v ↦ ?_⟩
  · let e : E ≃ᵃⁱ[ℝ] E :=
      (LinearIsometryEquiv.neg ℝ).toAffineIsometryEquiv.trans
        (AffineIsometryEquiv.constVAdd ℝ E x)
    have he : K = (TauCeti.heatKernel τ : E → ℝ) ∘ e := by
      funext z
      simp [K, e, vadd_eq_add, sub_eq_add_neg]
    change Δ K y = Δ (TauCeti.heatKernel τ : E → ℝ) (x - y)
    rw [he, TauCeti.laplacian_comp_affineIsometryEquiv_right]
    simp [e, vadd_eq_add, sub_eq_add_neg]
  · obtain ⟨C1K, hC1K_pos, hC1K⟩ :=
      TauCeti.exists_norm_iteratedFDeriv_heatKernel_le (E := E) hτ 1
    refine ⟨C1K * (4 * π * (2 * τ)) ^ (-(finrank ℝ E : ℝ) / 2),
      mul_nonneg hC1K_pos.le (by positivity), fun y ↦ ?_⟩
    change ‖fderiv ℝ K y‖ ≤ _
    rw [hK_fderiv y, norm_neg, ← norm_iteratedFDeriv_one]
    exact (hC1K (x - y)).trans
      (mul_le_mul_of_nonneg_left (TauCeti.heatKernel_le (by positivity) _) hC1K_pos.le)
  · have hfd : (fun y ↦ fderiv ℝ K y v) =
        fun y ↦ -(fderiv ℝ (TauCeti.heatKernel τ) (x - y) v) := by
      funext y
      simp [hK_fderiv y]
    change Integrable (fun y ↦ fderiv ℝ K y v) volume
    rw [hfd]
    have h1 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ E) ℝ
      (fun _ ↦ v)).integrable_comp (TauCeti.integrable_iteratedFDeriv_heatKernel hτ 1)
    refine (h1.comp_sub_left x).neg.congr (ae_of_all _ fun y ↦ ?_)
    simp [iteratedFDeriv_one_apply]
  · have hfd2 : (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ K z v) y v) =
        fun y ↦ iteratedFDeriv ℝ 2 (TauCeti.heatKernel τ) (x - y) ![v, v] := by
      funext y
      have h1_eq : (fun z ↦ fderiv ℝ K z v) =
          (-(fun z ↦ fderiv ℝ (TauCeti.heatKernel τ) (x - z) v)) := by
        funext z
        simp [hK_fderiv z]
      rw [h1_eq]
      have hd1 :=
        (hKτ_cd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (x - y)
      have hcomp := hd1.hasFDerivAt.comp y ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
      have hneg := (hcomp.clm_apply (hasFDerivAt_const v y)).neg
      rw [show (-fun z ↦ (fderiv ℝ (TauCeti.heatKernel τ) (x - z)) v) =
        (-fun y ↦ ((fderiv ℝ (TauCeti.heatKernel τ) ∘ HSub.hSub x) y) v) from rfl,
        hneg.fderiv]
      simp [iteratedFDeriv_two_apply]
    change Integrable (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ K z v) y v) volume
    rw [hfd2]
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![v, v]).integrable_comp
      (TauCeti.integrable_iteratedFDeriv_heatKernel hτ 2)).comp_sub_left x

private lemma heatKernel_convolution_laplacian_eq {Ω : Set E} (hΩm : MeasurableSet Ω)
    (hΩfin : volume Ω ≠ ⊤) {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r) (x : E) :
    (TauCeti.heatKernel τ ⋆ Δ (TauCeti.heatKernel r ⋆ Ω.indicator (fun _ ↦ (1 : ℝ)))) x =
      Δ (TauCeti.heatKernel (τ + r) ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) x := by
  let u := TauCeti.heatKernel r ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))
  have hcd_u : ContDiff ℝ 2 u :=
    (TauCeti.contDiff_heatKernel_convolution hr
      (ae_of_all _ (norm_indicator_one_le Ω))).of_le (by simp)
  have hu1 : Integrable u volume := integrable_heatKernel_conv_indicator hΩm hΩfin hr
  have hu_inf : ∀ y, |u y| ≤ 1 := fun y ↦ by
    simpa [Real.norm_eq_abs] using TauCeti.norm_heatKernel_convolution_le hr
      (ae_of_all _ (norm_indicator_one_le Ω)) y
  have hKτ1 := TauCeti.integrable_heatKernel (E := E) hτ
  have hKτ_cd : ContDiff ℝ 2 (TauCeti.heatKernel τ : E → ℝ) := TauCeti.contDiff_heatKernel τ
  have hconv_assoc : TauCeti.heatKernel τ ⋆ u =
      TauCeti.heatKernel (τ + r) ⋆ Ω.indicator (fun _ ↦ (1 : ℝ)) := by
    rw [← TauCeti.heatKernel_convolution_heatKernel hτ hr]
    exact (convolution_assoc_of_integrable_of_ae_norm_le
      (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
      (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
      (fun a b c ↦ mul_smul a b c) hKτ1
      (TauCeti.integrable_heatKernel hr) (measurable_indicator_one hΩm)
      (ae_of_all _ (norm_indicator_one_le Ω))).symm
  rw [← hconv_assoc, TauCeti.laplacian_heatKernel_convolution hτ hu1.aestronglyMeasurable
    (ae_of_all _ hu_inf) x]
  simp only [heatKernel_convolution_eq_integral]
  let b := stdOrthonormalBasis ℝ E
  let K : E → ℝ := fun z ↦ TauCeti.heatKernel τ (x - z)
  have hK_cd : ContDiff ℝ 2 K := hKτ_cd.comp (contDiff_const.sub contDiff_id)
  have hK_bound : ∀ y, |K y| ≤ (4 * π * τ) ^ (-(finrank ℝ E : ℝ) / 2) := fun y ↦ by
    simpa [K, abs_of_pos (TauCeti.heatKernel_pos hτ (x - y))] using TauCeti.heatKernel_le hτ (x - y)
  obtain ⟨hK_sym, ⟨CK1, hCK1_nn, hK1_le⟩, hK1_int, hK2_int⟩ :=
    shifted_heatKernel_deriv_props hτ x
  have hu1_inf (y : E) :
      ‖fderiv ℝ u y‖ ≤ ∫ z, ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel r : E → ℝ) z‖ := by
    simpa [norm_iteratedFDeriv_one] using
      TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le hr
        (ae_of_all _ (norm_indicator_one_le Ω)) 1 y
  have hu2_int (i : Fin (finrank ℝ E)) :
      Integrable (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ u z (b i)) y (b i)) volume :=
    integrable_snd_deriv_apply_heatKernel_conv_indicator hΩm hΩfin hr (b i)
  have hu1_int (v : E) : Integrable (fun y ↦ fderiv ℝ u y v) volume :=
    integrable_fderiv_apply_heatKernel_conv_indicator hΩm hΩfin hr v
  have h1 := integral_mul_laplacian_eq_neg_sum_pair hK_cd hcd_u
    (fun i ↦ ((hu1_int (b i)).norm.const_mul ((4 * π * τ) ^ (-(finrank ℝ E : ℝ) / 2))).mono'
      (hK_cd.continuous.mul ((hcd_u.continuous_fderiv (by norm_num)).clm_apply continuous_const)
        |>.aestronglyMeasurable)
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hK_bound y) le_rfl (abs_nonneg _) (by positivity)))
    (fun i ↦ ((hu1_int (b i)).norm.const_mul (CK1 * ‖b i‖)).mono'
      (((hK_cd.continuous_fderiv (by norm_num)).clm_apply continuous_const).mul
        ((hcd_u.continuous_fderiv (by norm_num)).clm_apply continuous_const)
          |>.aestronglyMeasurable)
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hK1_le y) (norm_nonneg _))) le_rfl (abs_nonneg _)
          (mul_nonneg hCK1_nn (norm_nonneg _))))
    (fun i ↦ ((hu2_int i).norm.const_mul ((4 * π * τ) ^ (-(finrank ℝ E : ℝ) / 2))).mono'
      (hK_cd.continuous.mul ((((hcd_u.fderiv_right (by norm_num)).clm_apply
        contDiff_const).continuous_fderiv one_ne_zero).clm_apply continuous_const)
        |>.aestronglyMeasurable)
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hK_bound y) le_rfl (abs_nonneg _) (by positivity)))
  have h2 := integral_mul_laplacian_eq_neg_sum_pair hcd_u hK_cd
    (fun i ↦ ((hK1_int (b i)).norm).mono'
      (hcd_u.continuous.mul ((hK_cd.continuous_fderiv (by norm_num)).clm_apply continuous_const)
        |>.aestronglyMeasurable)
      (ae_of_all _ fun y ↦ by
        simp_rw [Real.norm_eq_abs]
        rw [abs_mul]
        dsimp only [b]
        exact mul_le_of_le_one_left (abs_nonneg _) (hu_inf y)))
    (fun i ↦ ((hK1_int (b i)).norm.const_mul
        ((∫ z, ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel r : E → ℝ) z‖) * ‖b i‖)).mono'
      (((hcd_u.continuous_fderiv (by norm_num)).clm_apply continuous_const).mul
        ((hK_cd.continuous_fderiv (by norm_num)).clm_apply continuous_const)
          |>.aestronglyMeasurable)
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hu1_inf y) (norm_nonneg _))) le_rfl (abs_nonneg _)
          (by positivity)))
    (fun i ↦ ((hK2_int (b i)).norm).mono'
      (hcd_u.continuous.mul ((((hK_cd.fderiv_right (by norm_num)).clm_apply
        contDiff_const).continuous_fderiv one_ne_zero).clm_apply continuous_const)
        |>.aestronglyMeasurable)
      (ae_of_all _ fun y ↦ by
        simp_rw [Real.norm_eq_abs]
        rw [abs_mul]
        dsimp only [b]
        exact mul_le_of_le_one_left (abs_nonneg _) (hu_inf y)))
  have hsum_eq : ∑ i : Fin (finrank ℝ E), ∫ y, fderiv ℝ K y (b i) * fderiv ℝ u y (b i) =
      ∑ i : Fin (finrank ℝ E), ∫ y, fderiv ℝ u y (b i) * fderiv ℝ K y (b i) :=
    Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (ae_of_all _ fun y ↦ mul_comm _ _)
  have heq : ∫ y, TauCeti.heatKernel τ (x - y) * Δ u y =
      ∫ y, Δ (TauCeti.heatKernel τ : E → ℝ) (x - y) * u y := by
    have h := h1.trans ((neg_inj.mpr hsum_eq).trans h2.symm)
    simpa only [K, hK_sym, mul_comm (u _)] using h
  rw [convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hsub := MeasureTheory.integral_sub_left_eq_self
    (fun y : E ↦ Δ (TauCeti.heatKernel τ : E → ℝ) (x - y) * u y) (volume : Measure E) x
  simp only [sub_sub_cancel] at hsub
  rw [hsub]
  exact heq

/-- For measurable `Ω` of finite measure and `t > 0`, `iteratedDeriv 2 (heatContent Ω)` has
derivative `∫ z, Δ (K_{t/2} ⋆ χ_Ω)(z) * Δ (Δ (K_{t/2} ⋆ χ_Ω))(z)` at `t`. -/
theorem hasDerivAt_iteratedDeriv_two_heatContent {Ω : Set E} (hΩm : MeasurableSet Ω)
    (hΩfin : volume Ω ≠ ⊤) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (iteratedDeriv 2 (heatContent Ω))
      (∫ z, Δ (TauCeti.heatKernel (t / 2) ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) z *
        Δ (Δ (TauCeti.heatKernel (t / 2) ⋆ Ω.indicator (fun _ ↦ (1 : ℝ)))) z) t := by
  set r : ℝ := t / 4
  have hr : 0 < r := by positivity
  let w := Δ (TauCeti.heatKernel (t / 2) ⋆ Ω.indicator (fun _ ↦ (1 : ℝ)))
  let g := Δ (TauCeti.heatKernel r ⋆ Ω.indicator (fun _ ↦ (1 : ℝ)))
  have hw : Integrable w volume :=
    integrable_laplacian_heatKernel_conv_indicator hΩm hΩfin (half_pos ht)
  have hg : AEStronglyMeasurable g volume :=
    (integrable_laplacian_heatKernel_conv_indicator hΩm hΩfin hr).aestronglyMeasurable
  let Mg : ℝ := finrank ℝ E * ∫ z, ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel r : E → ℝ) z‖
  have hMg : ∀ᵐ y, ‖g y‖ ≤ Mg :=
    ae_of_all _ fun y ↦ bound_norm_laplacian_heatKernel_conv_indicator hΩm hr y
  have hd1 := hasDerivAt_integral_mul_heatKernel_convolution hw hg hMg hr
  have hd_shift : HasDerivAt (fun s ↦ ∫ z, w z * (TauCeti.heatKernel (s - 3 * r) ⋆ g) z)
      (∫ z, w z * Δ (TauCeti.heatKernel r ⋆ g) z) t := by
    have htr : t - 3 * r = r := by simp only [r]; ring
    have hcomp := (htr ▸ hd1).comp t ((hasDerivAt_id t).sub_const (3 * r))
    refine hcomp.congr_deriv ?_
    rw [htr, mul_one]
  have hcongr : iteratedDeriv 2 (heatContent Ω) =ᶠ[𝓝 t]
      fun s ↦ ∫ z, w z * (TauCeti.heatKernel (s - 3 * r) ⋆ g) z := by
    have h3r : 3 * r < t := by simp only [r]; linarith
    filter_upwards [eventually_gt_nhds h3r] with s hs
    have hs3r : 0 < s - 3 * r := sub_pos.mpr hs
    have hadd : (s - 3 * r) + r = s - 2 * r := by ring
    have hadd2 : (t / 2) + (s - 2 * r) = s := by simp only [r]; ring
    symm
    calc ∫ z, w z * (TauCeti.heatKernel (s - 3 * r) ⋆ g) z
        = ∫ z, w z *
            Δ (TauCeti.heatKernel ((s - 3 * r) + r) ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) z := by
          congr 1 with z
          rw [heatKernel_convolution_laplacian_eq hΩm hΩfin hs3r hr z]
      _ = iteratedDeriv 2 (heatContent Ω) ((t / 2) + (s - 2 * r)) := by
          rw [hadd]
          exact (iteratedDeriv_two_heatContent_add_eq_integral_mul hΩm hΩfin (half_pos ht)
            (by linarith)).symm
      _ = iteratedDeriv 2 (heatContent Ω) s := by rw [hadd2]
  refine (hd_shift.congr_of_eventuallyEq hcongr).congr_deriv ?_
  have hfun : TauCeti.heatKernel r ⋆ g =
      Δ (TauCeti.heatKernel (t / 2) ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) := by
    funext x
    dsimp only [g]
    rw [heatKernel_convolution_laplacian_eq hΩm hΩfin hr hr x,
      show r + r = t / 2 by simp only [r]; ring]
  rw [hfun]

/-- For measurable `Ω` of finite measure and `t > 0`, the third time derivative of
`heatContent Ω` is nonpositive (`iteratedDeriv 3 (heatContent Ω) t ≤ 0`). -/
theorem iteratedDeriv_three_heatContent_nonpos {Ω : Set E} (hΩm : MeasurableSet Ω)
    (hΩfin : volume Ω ≠ ⊤) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv 3 (heatContent Ω) t ≤ 0 := by
  have hd := hasDerivAt_iteratedDeriv_two_heatContent hΩm hΩfin ht
  rw [show (3 : ℕ) = 2 + 1 by rfl, iteratedDeriv_succ, hd.deriv]
  have ht2 : 0 < t / 2 := half_pos ht
  let f := Δ (TauCeti.heatKernel (t / 2) ⋆ Ω.indicator (fun _ ↦ (1 : ℝ)))
  have hcd_u : ContDiff ℝ (∞ : WithTop ℕ∞)
      (TauCeti.heatKernel (t / 2) ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) :=
    TauCeti.contDiff_heatKernel_convolution ht2
      (ae_of_all _ (norm_indicator_one_le Ω))
  have hcd_f : ContDiff ℝ 2 f := hcd_u.laplacian (m := 2) (by simp)
  have hf_inf : ∃ C, ∀ x, |f x| ≤ C :=
    ⟨finrank ℝ E * ∫ z, ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel (t / 2) : E → ℝ) z‖,
      fun x ↦ by
        simpa [Real.norm_eq_abs] using bound_norm_laplacian_heatKernel_conv_indicator hΩm ht2 x⟩
  have hDf_inf : ∃ C, ∀ x, ‖fderiv ℝ f x‖ ≤ C := by
    refine ⟨finrank ℝ E * ∫ z, ‖iteratedFDeriv ℝ 3 (TauCeti.heatKernel (t / 2) : E → ℝ) z‖,
      fun x ↦ ?_⟩
    let L : (E [×2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      ∑ i : Fin (finrank ℝ E), ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ
        ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i]
    have hL : f = L ∘ iteratedFDeriv ℝ 2
        (TauCeti.heatKernel (t / 2) ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) := by
      funext y
      simp [f, TauCeti.laplacian_eq_traceL_iteratedFDeriv, L]
    have hd2 :=
      hcd_u.differentiable_iteratedFDeriv (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 2)) x
    rw [hL, (L.hasFDerivAt.comp x hd2.hasFDerivAt).fderiv]
    have hL_norm : ‖L‖ ≤ finrank ℝ E := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i : Fin (finrank ℝ E), ‖ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ
            ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i]‖
          ≤ ∑ _ : Fin (finrank ℝ E), (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun m ↦ ?_
            rw [ContinuousMultilinearMap.apply_apply, one_mul]
            refine (m.le_opNorm _).trans ?_
            have hprod :
                ∏ j : Fin 2, ‖![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i] j‖ = 1 := by
              simp [Fin.prod_univ_two, (stdOrthonormalBasis ℝ E).norm_eq_one i]
            rw [hprod, mul_one]
        _ = finrank ℝ E := by simp
    have hD3 : ‖fderiv ℝ (iteratedFDeriv ℝ 2
        (TauCeti.heatKernel (t / 2) ⋆ Ω.indicator (fun _ ↦ (1 : ℝ)))) x‖ ≤
        ∫ z, ‖iteratedFDeriv ℝ 3 (TauCeti.heatKernel (t / 2) : E → ℝ) z‖ := by
      rw [norm_fderiv_iteratedFDeriv, show (2 + 1 : ℕ) = 3 by rfl]
      exact (TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le ht2
        (ae_of_all _ (norm_indicator_one_le Ω)) 3 x).trans_eq
        (mul_one _)
    calc ‖L.comp (fderiv ℝ (iteratedFDeriv ℝ 2
          (TauCeti.heatKernel (t / 2) ⋆ Ω.indicator (fun _ ↦ (1 : ℝ)))) x)‖
        ≤ ‖L‖ * ‖fderiv ℝ (iteratedFDeriv ℝ 2
          (TauCeti.heatKernel (t / 2) ⋆ Ω.indicator (fun _ ↦ (1 : ℝ)))) x‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ finrank ℝ E * ∫ z, ‖iteratedFDeriv ℝ 3 (TauCeti.heatKernel (t / 2) : E → ℝ) z‖ :=
          mul_le_mul hL_norm hD3 (norm_nonneg _) (Nat.cast_nonneg _)
  rw [integral_mul_laplacian_eq_neg_sum hcd_f hf_inf
    (fun v ↦ integrable_fderiv_laplacian_apply_heatKernel_conv_indicator hΩm hΩfin ht2 v)
    hDf_inf
    (fun i ↦ integrable_snd_deriv_laplacian_apply_heatKernel_conv_indicator hΩm hΩfin ht2 _)]
  exact neg_nonpos.mpr (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun z ↦ sq_nonneg _)

/-! ### 4. Monotonicity, Convexity, and Log-Convexity -/

/-- For measurable `Ω` of finite measure, `heatContent Ω` is antitone on `[0, ∞)`. -/
theorem antitoneOn_heatContent {Ω : Set E} (hΩm : MeasurableSet Ω) (hΩfin : volume Ω ≠ ⊤) :
    AntitoneOn (heatContent Ω) (Set.Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (continuousOn_heatContent hΩm hΩfin) ?_ ?_
  · rw [interior_Ici]
    exact fun t ht ↦ (hasDerivAt_heatContent hΩfin ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    exact fun t ht ↦ deriv_heatContent_nonpos hΩm hΩfin ht

/-- For measurable `Ω` of finite measure, `deriv (heatContent Ω)` is monotone on `(0, ∞)`. -/
theorem monotoneOn_deriv_heatContent {Ω : Set E} (hΩm : MeasurableSet Ω)
    (hΩfin : volume Ω ≠ ⊤) : MonotoneOn (deriv (heatContent Ω)) (Set.Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
  · exact fun t ht ↦ (hasDerivAt_deriv_heatContent hΩfin ht).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    exact fun t ht ↦
      (hasDerivAt_deriv_heatContent hΩfin ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro t ht
    have h2 := iteratedDeriv_two_heatContent_nonneg hΩm hΩfin ht
    rwa [iteratedDeriv_succ, iteratedDeriv_one] at h2

/-- For measurable `Ω` of finite measure, `heatContent Ω` is convex on `[0, ∞)`. -/
theorem convexOn_heatContent {Ω : Set E} (hΩm : MeasurableSet Ω) (hΩfin : volume Ω ≠ ⊤) :
    ConvexOn ℝ (Set.Ici 0) (heatContent Ω) := by
  have hmono : MonotoneOn (deriv (heatContent Ω)) (interior (Set.Ici 0)) := by
    simpa [interior_Ici] using monotoneOn_deriv_heatContent hΩm hΩfin
  refine hmono.convexOn_of_deriv (convex_Ici 0) (continuousOn_heatContent hΩm hΩfin) ?_
  rw [interior_Ici]
  exact fun t ht ↦
    (hasDerivAt_heatContent hΩfin ht).differentiableAt.differentiableWithinAt

/-- For measurable `Ω` of finite measure, `iteratedDeriv 2 (heatContent Ω)` is antitone on
`(0, ∞)`. -/
theorem antitoneOn_iteratedDeriv_two_heatContent {Ω : Set E} (hΩm : MeasurableSet Ω)
    (hΩfin : volume Ω ≠ ⊤) : AntitoneOn (iteratedDeriv 2 (heatContent Ω)) (Set.Ioi 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) ?_ ?_ ?_
  · exact fun t ht ↦
      (hasDerivAt_iteratedDeriv_two_heatContent hΩm hΩfin ht).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    exact fun t ht ↦
      (hasDerivAt_iteratedDeriv_two_heatContent hΩm hΩfin
        ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro t ht
    have h3 := iteratedDeriv_three_heatContent_nonpos hΩm hΩfin ht
    rwa [show (3 : ℕ) = 2 + 1 by rfl, iteratedDeriv_succ] at h3

/-- **Log-convexity of Euclidean heat content.** For measurable `Ω` of finite measure and
`t > 0`, `(H_Ω'(t))² ≤ H_Ω''(t) * H_Ω(t)`, proved via Cauchy–Schwarz on the semigroup
representations `H_Ω(2r) = ∫ u_r²`, `H_Ω'(2r) = ∫ u_r Δu_r`, and `H_Ω''(2r) = ∫ (Δu_r)²`. -/
theorem semigroup_logConvex_heatContent {Ω : Set E} (hΩm : MeasurableSet Ω)
    (hΩfin : volume Ω ≠ ⊤) {t : ℝ} (ht : 0 < t) :
    deriv (heatContent Ω) t ^ 2 ≤
      iteratedDeriv 2 (heatContent Ω) t * heatContent Ω t := by
  set r : ℝ := t / 2
  have hr : 0 < r := half_pos ht
  have ht2 : 2 * r = t := by simp only [r]; ring
  let u := TauCeti.heatKernel r ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))
  let v := Δ u
  have hu_mem : Integrable (fun z ↦ u z ^ 2) volume := by
    refine ((integrable_heatKernel_conv_indicator hΩm hΩfin hr).norm.mul_const 1).mono'
      ((TauCeti.contDiff_heatKernel_convolution hr
        (ae_of_all _ (norm_indicator_one_le Ω))).continuous.pow 2 |>.aestronglyMeasurable)
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq, mul_one]
    have hle : |u z| ≤ 1 := by
      simpa [Real.norm_eq_abs] using
        TauCeti.norm_heatKernel_convolution_le hr (ae_of_all _ (norm_indicator_one_le Ω)) z
    calc u z * u z ≤ |u z * u z| := le_abs_self _
      _ = |u z| * |u z| := abs_mul _ _
      _ ≤ 1 * |u z| := mul_le_mul_of_nonneg_right hle (abs_nonneg _)
      _ = ‖u z‖ := by rw [one_mul, Real.norm_eq_abs]
  have hv_mem : Integrable (fun z ↦ v z ^ 2) volume := by
    let Mv : ℝ := finrank ℝ E * ∫ z, ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel r : E → ℝ) z‖
    refine ((integrable_laplacian_heatKernel_conv_indicator hΩm hΩfin hr).norm.mul_const Mv).mono'
      (((TauCeti.contDiff_heatKernel_convolution hr
        (ae_of_all _ (norm_indicator_one_le Ω))).of_le (by simp)).continuous_laplacian.pow 2
        |>.aestronglyMeasurable)
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
    have hle : |v z| ≤ Mv := by
      simpa [Real.norm_eq_abs] using bound_norm_laplacian_heatKernel_conv_indicator hΩm hr z
    calc v z * v z ≤ |v z * v z| := le_abs_self _
      _ = |v z| * |v z| := abs_mul _ _
      _ ≤ Mv * |v z| := mul_le_mul_of_nonneg_right hle (abs_nonneg _)
      _ = ‖v z‖ * Mv := by rw [Real.norm_eq_abs, mul_comm]
  have huv_mem : Integrable (fun z ↦ u z * v z) volume := by
    refine ((integrable_laplacian_heatKernel_conv_indicator hΩm hΩfin hr).norm.mul_const 1).mono'
      (((TauCeti.contDiff_heatKernel_convolution hr
        (ae_of_all _ (norm_indicator_one_le Ω))).continuous).mul
        (((TauCeti.contDiff_heatKernel_convolution hr
          (ae_of_all _ (norm_indicator_one_le Ω))).of_le (by simp)).continuous_laplacian)
          |>.aestronglyMeasurable)
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_one]
    have hle : |u z| ≤ 1 := by
      simpa [Real.norm_eq_abs] using
        TauCeti.norm_heatKernel_convolution_le hr (ae_of_all _ (norm_indicator_one_le Ω)) z
    calc |u z| * |v z| ≤ 1 * |v z| := mul_le_mul_of_nonneg_right hle (abs_nonneg _)
      _ = ‖v z‖ := by rw [one_mul, Real.norm_eq_abs]
  have hH : heatContent Ω t = ∫ z, u z ^ 2 := by
    rw [← ht2, heatContent_two_mul_eq_integral_sq hΩm hΩfin hr]
  have hHp : deriv (heatContent Ω) t = ∫ z, u z * v z := by
    rw [← ht2, two_mul, deriv_heatContent_add_eq_integral_mul_laplacian hΩm hΩfin hr hr]
  have hHpp : iteratedDeriv 2 (heatContent Ω) t = ∫ z, v z ^ 2 := by
    rw [← ht2, iteratedDeriv_two_heatContent_two_mul_eq hΩm hΩfin hr]
  rw [hH, hHp, hHpp]
  set A : ℝ := ∫ z, v z ^ 2
  set B : ℝ := ∫ z, u z * v z
  set C : ℝ := ∫ z, u z ^ 2
  have hquad : ∀ c : ℝ, 0 ≤ c ^ 2 * A + 2 * c * B + C := fun c ↦ by
    have hnn : 0 ≤ ∫ z, (c * v z + u z) ^ 2 := integral_nonneg fun z ↦ sq_nonneg _
    have hexp : ∀ z, (c * v z + u z) ^ 2 =
        (c ^ 2 * v z ^ 2 + (2 * c) * (u z * v z)) + u z ^ 2 := fun z ↦ by ring
    simp_rw [hexp] at hnn
    have h12 : Integrable (fun z ↦ c ^ 2 * v z ^ 2 + 2 * c * (u z * v z)) volume :=
      (hv_mem.const_mul (c ^ 2)).add (huv_mem.const_mul (2 * c))
    rw [integral_add h12 hu_mem, integral_add (hv_mem.const_mul _) (huv_mem.const_mul _),
      integral_const_mul, integral_const_mul] at hnn
    simpa [A, B, C] using hnn
  have hA : 0 ≤ A := integral_nonneg fun z ↦ sq_nonneg _
  rcases hA.eq_or_lt with hA0 | hA_pos
  · have hB0 : B = 0 := by
      by_contra hne
      have hq := hquad (-(C + 1) / (2 * B))
      have h0 : (-(C + 1) / (2 * B)) ^ 2 * A + 2 * (-(C + 1) / (2 * B)) * B + C = -1 := by
        rw [← hA0]
        field_simp [hne]
        ring
      linarith
    rw [hB0, ← hA0]
    norm_num
  · have hq := hquad (-B / A)
    have hsim : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp [hA_pos.ne']
      ring
    rw [hsim, div_nonneg_iff] at hq
    rcases hq with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

end HeatContentDerivs

end Papers.arxiv_2504_19217

end

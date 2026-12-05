module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhe Xue, Weiran Sun, Zhennan Zhou, Min
   Tang, "Crossover from ballistic transport to normal diffusion: a kinetic view",
   arXiv:2501.02240 (v1), https://arxiv.org/abs/2501.02240. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02240.BallisticProfile
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional

/-!
# One-Dimensional Ballistic Propagator and Sokhotski–Weierstrass Boundary Limit

Establishes the one-dimensional specialization (`\S4.2.2`, Theorem 3.1(a),
`\eqref{onedimensionrho}`) of `rhoBallistic` in terms of `equilibriumArcsineDensity`, and proves
the Sokhotski–Weierstrass boundary limits for `ballisticH1D` inside (`|y| < 1`) and outside
(`1 < |y|`) the light cone (`\eqref{ImH}`).

## Main declarations

- `Papers.«arxiv-2501.02240».rhoBallistic_one_eq_intervalIntegral`,
  `Papers.«arxiv-2501.02240».rhoBallistic_one_eq_scaled_intervalIntegral`: explicit 1D propagator
  formulas (`\eqref{onedimensionrho}`).
- `Papers.«arxiv-2501.02240».ballisticH1D`,
  `Papers.«arxiv-2501.02240».ballisticH1D_eq_inv_two_mul_sqrt`,
  `Papers.«arxiv-2501.02240».ballisticH_one_eq`: 1D Laplace–Fourier kernel and simplification.
- `Papers.«arxiv-2501.02240».tendsto_neg_inv_pi_mul_im_ballisticH1D_of_abs_lt_one`,
  `Papers.«arxiv-2501.02240».tendsto_neg_inv_pi_mul_im_ballisticH1D_of_abs_gt_one`:
  Sokhotski–Weierstrass boundary limits inside and outside the light cone (`\S4.2.2`).

## Source correspondence

In `main.tex`:
- Theorem 3.1(a), `\S4.2.2` (`\eqref{onedimensionrho}`, `\eqref{ImH}`):
  `rhoBallistic_one_eq_scaled_intervalIntegral`, `ballisticH1D`,
  `tendsto_neg_inv_pi_mul_im_ballisticH1D_of_abs_lt_one`,
  `tendsto_neg_inv_pi_mul_im_ballisticH1D_of_abs_gt_one`.
-/

public section

namespace Papers.arxiv_2501_02240

open MeasureTheory ProbabilityTheory Complex Real Filter Topology Set
open scoped RealInnerProductSpace InnerProductSpace ENNReal

noncomputable section

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma continuous_euclidSingle0 :
    Continuous fun y : ℝ ↦ (EuclideanSpace.single 0 y : Vec 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
    (continuous_pi_iff.mpr fun i ↦ by fin_cases i; exact continuous_id)

/-- Exact 1D equilibrium-arcsine representation of `rhoBallistic`:
`\rho(t, x) = \int_{-1}^1 \rho_{\mathrm{in}}(x - t y e_0) / (\pi \sqrt{1 - y^2}) \, dy`. -/
theorem rhoBallistic_one_eq_intervalIntegral {rhoIn : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hc : Continuous rhoIn) (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    rhoBallistic rhoIn t x =
      ∫ y in (-1 : ℝ)..1, rhoIn (x - t • EuclideanSpace.single 0 y) *
        equilibriumArcsineDensity y := by
  have heq : ∀ y : Vec 1, EuclideanSpace.single (0 : Fin 1) (y 0) = y := fun y ↦ by
    ext i; fin_cases i; simp
  rw [rhoBallistic_def]
  have hmap : ∫ y : Vec 1, rhoIn (x - t • y) ∂(ballisticMeasure 1 : Measure _) =
      ∫ u : ℝ, rhoIn (x - t • EuclideanSpace.single 0 u)
        ∂((ballisticMeasure 1 : Measure (Vec 1)).map (fun y : Vec 1 ↦ y 0)) := by
    have hm : Measurable (fun y : Vec 1 ↦ y 0) :=
      ((continuous_apply (0 : Fin 1)).comp
        (EuclideanSpace.equiv (Fin 1) ℝ).continuous).measurable
    have hc_fn : Continuous fun u : ℝ ↦ rhoIn (x - t • EuclideanSpace.single 0 u) :=
      hc.comp (Continuous.sub (continuous_const (y := x))
        (Continuous.smul (continuous_const (y := t)) continuous_euclidSingle0))
    rw [integral_map hm.aemeasurable hc_fn.aestronglyMeasurable]
    congr 1 with y; rw [heq]
  rw [hmap, map_eval_ballisticMeasure_one, integral_equilibriumArcsineMeasure_eq_intervalIntegral]

/-- Explicit 1D propagator `\eqref{onedimensionrho}` for `t > 0`:
`\rho(t, x) = \int_{-t}^t \frac{\rho_{\mathrm{in}}(x - y e_0)}{\pi t \sqrt{1 - (y/t)^2}} \, dy`. -/
theorem rhoBallistic_one_eq_scaled_intervalIntegral {rhoIn : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hc : Continuous rhoIn) {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin 1)) :
    rhoBallistic rhoIn t x =
      ∫ y in (-t)..t, rhoIn (x - EuclideanSpace.single 0 y) /
        (Real.pi * t * Real.sqrt (1 - (y / t) ^ 2)) := by
  rw [rhoBallistic_one_eq_intervalIntegral hc t x]
  let g : ℝ → ℝ := fun y ↦ rhoIn (x - EuclideanSpace.single 0 y) /
    (Real.pi * t * Real.sqrt (1 - (y / t) ^ 2))
  have hmul : (∫ u in (-1 : ℝ)..1, g (t * u)) = t⁻¹ * ∫ y in (-t)..t, g y := by
    have h := intervalIntegral.integral_comp_mul_left g ht.ne' (a := -1) (b := 1)
    rwa [mul_neg, mul_one, smul_eq_mul] at h
  have hg : ∫ u in (-1 : ℝ)..1, rhoIn (x - t • EuclideanSpace.single 0 u) *
      equilibriumArcsineDensity u = t * ∫ u in (-1 : ℝ)..1, g (t * u) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp [g]
    have hsingle : EuclideanSpace.single (0 : Fin 1) (t * u) = t • EuclideanSpace.single 0 u := by
      ext i; fin_cases i; simp [smul_eq_mul]
    rw [hsingle, show t * u / t = u by field_simp [ht.ne'], equilibriumArcsineDensity_def]
    field_simp [Real.pi_pos.ne', ht.ne']
  rw [hg, hmul, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]

/-- 1D Laplace–Fourier kernel `H_{1\mathrm{D}}(w) = (1 + \sqrt{1 - w^2}) /`
`((1 + \sqrt{1 - w^2})^2 - w^2)` appearing in `\S4.2.2`. -/
def ballisticH1D (w : ℂ) : ℂ :=
  (1 + Complex.sqrt (1 - w ^ 2)) / ((1 + Complex.sqrt (1 - w ^ 2)) ^ 2 - w ^ 2)

/-- Simplification `H_{1\mathrm{D}}(w) = (2 \sqrt{1 - w^2})^{-1}` for every `w : ℂ`. -/
lemma ballisticH1D_eq_inv_two_mul_sqrt (w : ℂ) :
    ballisticH1D w = (2 * Complex.sqrt (1 - w ^ 2))⁻¹ := by
  set z₀ : ℂ := Complex.sqrt (1 - w ^ 2)
  have hsq : z₀ ^ 2 = 1 - w ^ 2 := Complex.sq_sqrt _
  have hden : (1 + z₀) ^ 2 - w ^ 2 = 2 * z₀ * (1 + z₀) := by linear_combination -hsq
  have h1z : 1 + z₀ ≠ 0 := by
    intro h0; have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    linarith [Complex.sqrt_re_nonneg (1 - w ^ 2)]
  rw [ballisticH1D, show (1 + z₀) ^ 2 - w ^ 2 = (1 + z₀) * (2 * z₀) by rw [hden]; ring]
  rw [div_mul_eq_div_div, div_self h1z, one_div]

private lemma csqrt_ofReal_nonneg {a : ℝ} (ha : 0 ≤ a) :
    Complex.sqrt (a : ℂ) = ((Real.sqrt a : ℝ) : ℂ) := by
  have hsq : Complex.sqrt (a : ℂ) ^ 2 = ((Real.sqrt a : ℝ) : ℂ) ^ 2 := by
    rw [Complex.sq_sqrt, ← Complex.ofReal_pow, Real.sq_sqrt ha]
  rcases mul_eq_zero.mp (show (Complex.sqrt (a : ℂ) - Real.sqrt a) *
      (Complex.sqrt (a : ℂ) + Real.sqrt a) = 0 by linear_combination hsq) with h | h
  · exact sub_eq_zero.mp h
  · have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
    have hr0 : Real.sqrt a = 0 := by linarith [Complex.sqrt_re_nonneg (a : ℂ), Real.sqrt_nonneg a]
    have ha0 : a = 0 := by
      have h1 := Real.sq_sqrt ha; rw [hr0] at h1; linarith
    simp [ha0]

/-- Identification `ballisticH 1 (single 0 r) = ballisticH1D (i r)` (`\S4.2.2`). -/
lemma ballisticH_one_eq (r : ℝ) :
    ballisticH 1 (EuclideanSpace.single 0 r) = ballisticH1D (Complex.I * (r : ℂ)) := by
  have hsq : 1 - (Complex.I * (r : ℂ)) ^ 2 = ((1 + r ^ 2 : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq]; push_cast; ring
  rw [ballisticH1D_eq_inv_two_mul_sqrt, hsq, csqrt_ofReal_nonneg (by positivity),
    ballisticH_eq_paper_formula]
  let e₀ : VelocitySpace 1 := baseVel 1
  have hv1 : velocityMeasure 1 =
      (1 / 2 : ℝ≥0∞) • Measure.dirac e₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac (-e₀) := by
    rw [velocityMeasure_def]
    exact TauCeti.Probability.uniformSphereMeasure_eq_of_finrank_eq_one (by simp) e₀
  have h2pt : ∀ Φ : VelocitySpace 1 → ℝ, (∫ v : VelocitySpace 1, Φ v ∂velocityMeasure 1) =
      (1 / 2 : ℝ) * (Φ e₀ + Φ (-e₀)) := fun Φ ↦ by
    rw [hv1, integral_add_measure ((integrable_dirac (by finiteness)).smul_measure (by finiteness))
      ((integrable_dirac (by finiteness)).smul_measure (by finiteness)), integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac]
    simp [smul_eq_mul]; ring
  have he : ⟪EuclideanSpace.single (0 : Fin 1) r, (e₀ : Vec 1)⟫ = r := by
    simp [e₀, baseVel_coe, EuclideanSpace.inner_single_left]
  have hne : ⟪EuclideanSpace.single (0 : Fin 1) r, ((-e₀ : VelocitySpace 1) : Vec 1)⟫ = -r := by
    simp [e₀, baseVel_coe, inner_neg_right, EuclideanSpace.inner_single_left]
  rw [h2pt, h2pt, he, hne]; simp only [neg_sq]
  set u := Real.sqrt (1 + r ^ 2)
  have hu1 : 1 ≤ u := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg r])
  have h32 : (1 + u) ^ (3 / 2 : ℝ) = (1 + u) * (1 + u) ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith), Real.rpow_one]
  have hu2 : (1 + u) ^ 2 + r ^ 2 = 2 * u * (1 + u) := by
    have hs : u ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (by positivity); linarith
  have hup : (1 + u) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
  rw [h32, hu2]; push_cast
  field_simp [hup, (by linarith : u ≠ 0), (by linarith : 1 + u ≠ 0)]
  exact div_self (by exact_mod_cast (by linarith : 1 + u ≠ 0))

/-- Exact Sokhotski–Weierstrass boundary limit in 1D inside the light cone `0 < |y| < 1`
(`\S4.2.2`): principal square root selects Case 1 (`+(2 \pi \sqrt{1 - y^2})^{-1} > 0`),
excluding Case 2 (`-(2 \pi \sqrt{1 - y^2})^{-1} < 0`). -/
theorem tendsto_neg_inv_pi_mul_im_ballisticH1D_of_abs_lt_one {y : ℝ} (hy0 : y ≠ 0)
    (hy1 : |y| < 1) :
    Tendsto (fun δ : ℝ ↦
        -((Real.pi * y)⁻¹ * (ballisticH1D (-((y + Complex.I * δ)⁻¹))).im))
      (𝓝[>] 0) (𝓝 (2 * Real.pi * Real.sqrt (1 - y ^ 2))⁻¹) := by
  have hy2 : y ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg y]
  have hy2p : 0 < y ^ 2 := sq_pos_of_ne_zero hy0
  set c : ℝ := y ^ (-2 : ℤ) - 1
  have hc : 0 < c := by
    dsimp [c]; rw [zpow_neg, zpow_two, ← sq]
    exact sub_pos.mpr ((one_lt_inv₀ hy2p).mpr hy2)
  set w : ℝ → ℂ := fun δ ↦ 1 - (-(((y : ℂ) + Complex.I * (δ : ℂ))⁻¹)) ^ 2
  have hw_im_sign : ∀ δ > 0, (w δ).im = (2 * y * δ) / (y ^ 2 + δ ^ 2) ^ 2 := fun δ _ ↦ by
    dsimp [w]; rw [neg_sq, inv_pow]
    have hsq : ((y : ℂ) + Complex.I * δ) ^ 2 =
        ((y ^ 2 - δ ^ 2 : ℝ) : ℂ) + ((2 * y * δ : ℝ) : ℂ) * Complex.I := by
      push_cast; linear_combination ((δ : ℂ) ^ 2) * Complex.I_sq
    have hns : Complex.normSq (((y : ℂ) + Complex.I * δ) ^ 2) = (y ^ 2 + δ ^ 2) ^ 2 := by
      rw [hsq, Complex.normSq_add_mul_I]; ring
    rw [Complex.inv_im, hns, hsq, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have hw_lim : Tendsto w (𝓝[>] 0) (𝓝 ((-c : ℝ) : ℂ)) := by
    have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0
    have hc_eq : ((-c : ℝ) : ℂ) = 1 - (-(((y : ℂ) + Complex.I * 0)⁻¹)) ^ 2 := by
      dsimp [c]; rw [zpow_neg, zpow_two]; push_cast; field_simp [hyc]; ring
    rw [hc_eq]
    refine ((tendsto_const_nhds.sub ((((tendsto_const_nhds.add
      (tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto))).inv₀
      (by simp [hy0])).neg).pow 2))).mono_left nhdsWithin_le_nhds
  have hsqrt_re_eq : ∀ z : ℂ, (Complex.sqrt z).re = Real.sqrt ((‖z‖ + z.re) / 2) := fun z ↦ by
    conv_lhs => rw [Complex.sqrt_eq_real_add_ite]
    split_ifs <;> simp [Complex.mul_re]
  have hsqrt_im_eq : ∀ z : ℂ, (Complex.sqrt z).im =
      (if 0 ≤ z.im then 1 else -1) * Real.sqrt ((‖z‖ - z.re) / 2) := fun z ↦ by
    conv_lhs => rw [Complex.sqrt_eq_real_add_ite]
    split_ifs <;> simp [Complex.mul_im]
  have hre0 : Tendsto (fun δ ↦ (Complex.sqrt (w δ)).re) (𝓝[>] 0) (𝓝 0) := by
    simp_rw [hsqrt_re_eq]
    have h1 : Tendsto (fun δ ↦ (‖w δ‖ + (w δ).re) / 2) (𝓝[>] 0)
        (𝓝 ((‖((-c : ℝ) : ℂ)‖ + ((-c : ℝ) : ℂ).re) / 2)) :=
      ((continuous_norm.tendsto _).comp hw_lim |>.add
        ((Complex.continuous_re.tendsto _).comp hw_lim)).div_const 2
    have h2 : (‖((-c : ℝ) : ℂ)‖ + ((-c : ℝ) : ℂ).re) / 2 = 0 := by
      simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
    rw [h2] at h1
    simpa only [Real.sqrt_zero, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h1
  have him_val : Tendsto (fun δ ↦ (Complex.sqrt (w δ)).im) (𝓝[>] 0)
      (𝓝 ((y / |y|) * Real.sqrt c)) := by
    have harg : Tendsto (fun δ ↦ Real.sqrt ((‖w δ‖ - (w δ).re) / 2)) (𝓝[>] 0)
        (𝓝 (Real.sqrt c)) := by
      have h1 : Tendsto (fun δ ↦ (‖w δ‖ - (w δ).re) / 2) (𝓝[>] 0)
          (𝓝 ((‖((-c : ℝ) : ℂ)‖ - ((-c : ℝ) : ℂ).re) / 2)) :=
        ((continuous_norm.tendsto _).comp hw_lim |>.sub
          ((Complex.continuous_re.tendsto _).comp hw_lim)).div_const 2
      have h2 : (‖((-c : ℝ) : ℂ)‖ - ((-c : ℝ) : ℂ).re) / 2 = c := by
        simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
      rw [h2] at h1; exact (Real.continuous_sqrt.tendsto c).comp h1
    rcases lt_or_gt_of_ne hy0 with hyn | hyp
    · rw [abs_of_neg hyn, show y / -y = -1 by field_simp [hy0], neg_one_mul]
      refine harg.neg.congr' ?_; filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      have him_neg : ¬ (0 ≤ (w δ).im) := by
        rw [not_le, hw_im_sign δ hδ]; exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
      rw [hsqrt_im_eq, ite_eq_right_iff.mpr (fun h ↦ (him_neg h).elim), neg_one_mul]
    · rw [abs_of_pos hyp, div_self hy0, one_mul]
      refine harg.congr' ?_; filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      have him_pos : 0 ≤ (w δ).im := by rw [hw_im_sign δ hδ]; positivity
      rw [hsqrt_im_eq, ite_eq_left_iff.mpr (fun h ↦ (h him_pos).elim), one_mul]
  have hsqrt_lim : Tendsto (fun δ ↦ Complex.sqrt (w δ)) (𝓝[>] 0)
      (𝓝 (((y / |y| * Real.sqrt c : ℝ) : ℂ) * Complex.I)) := by
    have hc0 := (Complex.continuous_ofReal.tendsto 0).comp hre0
    have hci := ((Complex.continuous_ofReal.tendsto (y / |y| * Real.sqrt c)).comp him_val).mul
      (tendsto_const_nhds (x := Complex.I))
    have hsum := hc0.add hci
    rw [Complex.ofReal_zero, zero_add] at hsum
    exact hsum.congr fun δ ↦ Complex.re_add_im (Complex.sqrt (w δ))
  have hlim_c : Tendsto (fun δ : ℝ ↦ ballisticH1D (-((y + Complex.I * δ)⁻¹))) (𝓝[>] 0)
      (𝓝 ((2 * (((y / |y| * Real.sqrt c : ℝ) : ℂ) * Complex.I))⁻¹)) := by
    have hnz_r : y / |y| * Real.sqrt c ≠ 0 :=
      mul_ne_zero (div_ne_zero hy0 (abs_ne_zero.mpr hy0)) (Real.sqrt_pos.mpr hc).ne'
    have hnz : 2 * (((y / |y| * Real.sqrt c : ℝ) : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero two_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hnz_r) Complex.I_ne_zero)
    have h2 : Tendsto (fun δ ↦ (2 * Complex.sqrt (w δ))⁻¹) (𝓝[>] 0)
        (𝓝 ((2 * (((y / |y| * Real.sqrt c : ℝ) : ℂ) * Complex.I))⁻¹)) :=
      ((tendsto_const_nhds (x := (2 : ℂ))).mul hsqrt_lim).inv₀ hnz
    exact h2.congr fun δ ↦ (ballisticH1D_eq_inv_two_mul_sqrt _).symm
  have him_lim := (Complex.continuous_im.tendsto _).comp hlim_c
  have hres := ((tendsto_const_nhds (x := (Real.pi * y)⁻¹)).mul him_lim).neg
  have hc_id : Real.sqrt c = Real.sqrt (1 - y ^ 2) / |y| := by
    have hce : c = (1 - y ^ 2) / |y| ^ 2 := by
      dsimp [c]; rw [zpow_neg, zpow_two, sq_abs]; field_simp [hy0]
    rw [hce, Real.sqrt_div (by linarith), Real.sqrt_sq (abs_nonneg y)]
  have hlim_eq : -((Real.pi * y)⁻¹ *
      (2 * (((y / |y| * Real.sqrt c : ℝ) : ℂ) * Complex.I))⁻¹.im) =
      (2 * Real.pi * Real.sqrt (1 - y ^ 2))⁻¹ := by
    rw [Complex.inv_im, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
      sub_zero, mul_one, zero_add]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hs : Real.sqrt (1 - y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    rw [hc_id]; field_simp [hpi, hy0, hs]
    rw [sq_abs]; ring
  rwa [hlim_eq] at hres

/-- Outside the light cone `1 < |y|`, the Sokhotski–Weierstrass boundary imaginary part
vanishes (`\S4.2.2`). -/
theorem tendsto_neg_inv_pi_mul_im_ballisticH1D_of_abs_gt_one {y : ℝ} (hy : 1 < |y|) :
    Tendsto (fun δ : ℝ ↦
        -((Real.pi * y)⁻¹ * (ballisticH1D (-((y + Complex.I * δ)⁻¹))).im))
      (𝓝[>] 0) (𝓝 0) := by
  have hy0 : y ≠ 0 := by intro h0; rw [h0, abs_zero] at hy; linarith
  have hy2 : 1 < y ^ 2 := by rw [← sq_abs]; nlinarith
  set c : ℝ := 1 - y ^ (-2 : ℤ)
  have hc : 0 < c := by
    dsimp [c]; rw [zpow_neg, zpow_two, ← sq]; exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hy2)
  set w : ℝ → ℂ := fun δ ↦ 1 - (-(((y : ℂ) + Complex.I * (δ : ℂ))⁻¹)) ^ 2
  have hw_lim : Tendsto w (𝓝[>] 0) (𝓝 ((c : ℝ) : ℂ)) := by
    have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0
    have hc_eq : ((c : ℝ) : ℂ) = 1 - (-(((y : ℂ) + Complex.I * 0)⁻¹)) ^ 2 := by
      dsimp [c]; rw [zpow_neg, zpow_two]; push_cast; field_simp [hyc]; ring
    rw [hc_eq]
    refine ((tendsto_const_nhds.sub ((((tendsto_const_nhds.add
      (tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto))).inv₀
      (by simp [hy0])).neg).pow 2))).mono_left nhdsWithin_le_nhds
  have hsqrt := (Complex.continuousAt_sqrt
    (Or.inl (by rw [Complex.ofReal_re]; exact hc.le : (0 : ℝ) ≤ ((c : ℝ) : ℂ).re))).tendsto.comp
      hw_lim
  have hlim_c : Tendsto (fun δ : ℝ ↦ ballisticH1D (-((y + Complex.I * δ)⁻¹))) (𝓝[>] 0)
      (𝓝 ((2 * ((Real.sqrt c : ℝ) : ℂ))⁻¹)) := by
    rw [csqrt_ofReal_nonneg hc.le] at hsqrt
    have h2 : Tendsto (fun δ ↦ (2 * Complex.sqrt (w δ))⁻¹) (𝓝[>] 0)
        (𝓝 ((2 * ((Real.sqrt c : ℝ) : ℂ))⁻¹)) :=
      ((tendsto_const_nhds (x := (2 : ℂ))).mul hsqrt).inv₀
        (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc).ne'))
    exact h2.congr fun δ ↦ (ballisticH1D_eq_inv_two_mul_sqrt _).symm
  have him := (Complex.continuous_im.tendsto _).comp hlim_c
  simpa using ((tendsto_const_nhds (x := (Real.pi * y)⁻¹)).mul him).neg

end

end Papers.arxiv_2501_02240

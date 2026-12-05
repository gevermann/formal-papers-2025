module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Franco, J. J. L. Velázquez, "Critical
   lack of equilibrium in stochastic kinetic proofreading", arXiv:2508.19983,
   https://arxiv.org/abs/2508.19983. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19983.HalfLineBromwich

import PaperLib.Analysis.Complex.HardySpace.HalfPlane
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Vertical-Line Contour Shifting and Uniform Strip Bounds

This module proves Cauchy residue-shift lemmas (`verticalLineIntegral_shift_no_pole`,
`verticalLineIntegral_shift_one_pole`) and uniform vertical-strip bounds on $1 - \varphi_2(z)$
and $e^{z t} \hat{n}_k(z)$ for Section 5 Bromwich contour deformation.

## Main declarations

- `Papers.arxiv_2508_19983.verticalLineIntegral_shift_no_pole`,
  `Papers.arxiv_2508_19983.verticalLineIntegral_shift_one_pole`: Cauchy vertical-line shift
  across analytic strips and across one simple pole.
- `Papers.arxiv_2508_19983.exists_norm_one_sub_halfPhiTwo_ge_on_strip`: uniform positive
  lower bound on $\|1 - \varphi_2(z)\|$ over compact-width strips right of $z_2$.
- `Papers.arxiv_2508_19983.exists_strip_decay_cexp_halfLaplaceCExt`: uniform $O(|y|^{-2})$
  decay of $e^{z t} \hat{n}_k(z)$ across strips $\{a \le \mathrm{Re}(z) \le b\}$ with $z_2 < a$.

## Source correspondence

In `main.tex` (`arXiv:2508.19983`), Section 5 (lines 1327–1480,
1506–1640, 1662–1709): contour deformation of Bromwich integrals across $0$, $z_S$, and $z_A$
to the right of the branch cut $[z_1^*, z_2]$.
-/

public section

open Complex Filter MeasureTheory Set Topology

namespace Papers.arxiv_2508_19983

section ContourShiftAndStripBounds

/-- Horizontal-strip Cauchy contour shift with no singularities inside $\{a \le \mathrm{Re}(z)
\le b\}$. -/
theorem verticalLineIntegral_shift_no_pole {a b : ℝ} (hab : a < b) {f : ℂ → ℂ}
    (hdiff : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → DifferentiableAt ℂ f z)
    (hdecay : ∃ C : ℝ, 0 ≤ C ∧ ∃ Y : ℝ, 1 ≤ Y ∧
      ∀ z : ℂ, a ≤ z.re → z.re ≤ b → Y ≤ |z.im| → ‖f z‖ ≤ C / |z.im| ^ 2)
    (hint_a : Complex.VerticalIntegrable f a) (hint_b : Complex.VerticalIntegrable f b) :
    verticalLineIntegral b f = verticalLineIntegral a f := by
  obtain ⟨C, hC0, Y, hY1, hbd⟩ := hdecay
  have hrect : ∀ R : ℝ, Y ≤ R →
      ((∫ x : ℝ in a..b, f ((x : ℂ) + (-R : ℂ) * I)) -
        (∫ x : ℝ in a..b, f ((x : ℂ) + (R : ℂ) * I))) +
      I * ((∫ y : ℝ in (-R)..R, f ((b : ℂ) + (y : ℂ) * I)) -
        (∫ y : ℝ in (-R)..R, f ((a : ℂ) + (y : ℂ) * I))) = 0 := fun R _ ↦ by
    have hD : DifferentiableOn ℂ f
        (uIcc ((a : ℂ) + (-R : ℂ) * I).re ((b : ℂ) + (R : ℂ) * I).re ×ℂ
          uIcc ((a : ℂ) + (-R : ℂ) * I).im ((b : ℂ) + (R : ℂ) * I).im) := by
      intro z hz
      have hzr : z.re ∈ Icc a b := by
        simpa [uIcc_of_le hab.le] using hz.1
      exact (hdiff z hzr.1 hzr.2).differentiableWithinAt
    have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
      ((a : ℂ) + (-R : ℂ) * I) ((b : ℂ) + (R : ℂ) * I) hD
    simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, neg_re, neg_im,
      mul_zero, sub_zero, add_zero, neg_zero, mul_one, zero_add, smul_eq_mul,
      Complex.ofReal_neg] at h0
    linear_combination h0
  have hhoriz : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun R : ℝ ↦ ∫ x : ℝ in a..b, f ((x : ℂ) + (sgn * R : ℂ) * I)) atTop (𝓝 0) := by
    intro sgn hsgn
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Tendsto (fun R : ℝ ↦ (C / R ^ 2) * |b - a|) atTop (𝓝 0) := by
      have hinv : Tendsto (fun R : ℝ ↦ C / R ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
      simpa using hinv.mul_const |b - a|
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0
    filter_upwards [eventually_ge_atTop Y] with R hR
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
    have hx' : x ∈ Icc a b := by
      rw [← uIcc_of_le hab.le]; exact uIoc_subset_uIcc hx
    have hre_a : a ≤ ((x : ℂ) + (sgn * R : ℂ) * I).re := by simp [hx'.1]
    have hre_b : ((x : ℂ) + (sgn * R : ℂ) * I).re ≤ b := by simp [hx'.2]
    have hR0 : 0 ≤ R := (zero_le_one.trans hY1).trans hR
    have him : |((x : ℂ) + (sgn * R : ℂ) * I).im| = R := by
      simp [abs_mul, hsgn, abs_of_nonneg hR0]
    have hR' : Y ≤ |((x : ℂ) + (sgn * R : ℂ) * I).im| := him.symm ▸ hR
    have h1 := hbd _ hre_a hre_b hR'
    rwa [him] at h1
  have hbot : Tendsto (fun R : ℝ ↦ ∫ x : ℝ in a..b, f ((x : ℂ) + (-R : ℂ) * I)) atTop (𝓝 0) := by
    simpa using hhoriz (-1) (by norm_num)
  have htop : Tendsto (fun R : ℝ ↦ ∫ x : ℝ in a..b, f ((x : ℂ) + (R : ℂ) * I)) atTop (𝓝 0) := by
    simpa using hhoriz 1 (by norm_num)
  have hdiff_v : Tendsto
      (fun R : ℝ ↦ (∫ y : ℝ in (-R)..R, f ((b : ℂ) + (y : ℂ) * I)) -
        (∫ y : ℝ in (-R)..R, f ((a : ℂ) + (y : ℂ) * I)))
      atTop (𝓝 ((∫ y : ℝ, f ((b : ℂ) + (y : ℂ) * I)) -
        (∫ y : ℝ, f ((a : ℂ) + (y : ℂ) * I)))) :=
    (MeasureTheory.intervalIntegral_tendsto_integral hint_b tendsto_neg_atTop_atBot tendsto_id).sub
      (MeasureTheory.intervalIntegral_tendsto_integral hint_a tendsto_neg_atTop_atBot tendsto_id)
  have hlim_zero : Tendsto (fun R : ℝ ↦
      ((∫ x : ℝ in a..b, f ((x : ℂ) + (-R : ℂ) * I)) -
        (∫ x : ℝ in a..b, f ((x : ℂ) + (R : ℂ) * I))) +
      I * ((∫ y : ℝ in (-R)..R, f ((b : ℂ) + (y : ℂ) * I)) -
        (∫ y : ℝ in (-R)..R, f ((a : ℂ) + (y : ℂ) * I))))
      atTop (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop Y).mono fun R hR ↦ (hrect R hR).symm)
  have hlim_val : Tendsto (fun R : ℝ ↦
      ((∫ x : ℝ in a..b, f ((x : ℂ) + (-R : ℂ) * I)) -
        (∫ x : ℝ in a..b, f ((x : ℂ) + (R : ℂ) * I))) +
      I * ((∫ y : ℝ in (-R)..R, f ((b : ℂ) + (y : ℂ) * I)) -
        (∫ y : ℝ in (-R)..R, f ((a : ℂ) + (y : ℂ) * I))))
      atTop (𝓝 (I * ((∫ y : ℝ, f ((b : ℂ) + (y : ℂ) * I)) -
        (∫ y : ℝ, f ((a : ℂ) + (y : ℂ) * I))))) := by
    simpa using (hbot.sub htop).add (hdiff_v.const_mul I)
  have heq0 := tendsto_nhds_unique hlim_val hlim_zero
  have hsub0 : (∫ y : ℝ, f ((b : ℂ) + (y : ℂ) * I)) - (∫ y : ℝ, f ((a : ℂ) + (y : ℂ) * I)) = 0 :=
    (mul_eq_zero.mp heq0).resolve_left Complex.I_ne_zero
  rw [verticalLineIntegral_def, verticalLineIntegral_def, sub_eq_zero.mp hsub0]

/-- Horizontal-strip Cauchy residue shift across one simple pole $p \in (a, b) \times \mathbb{R}$
written as $z \mapsto (z - p)^{-1} F(z)$. -/
theorem verticalLineIntegral_shift_one_pole {a b : ℝ} {p : ℂ} (ha : a < p.re) (hb : p.re < b)
    {F : ℂ → ℂ} (hF : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → DifferentiableAt ℂ F z)
    (hdecay : ∃ C : ℝ, 0 ≤ C ∧ ∃ Y : ℝ, 1 ≤ Y ∧
      ∀ z : ℂ, a ≤ z.re → z.re ≤ b → Y ≤ |z.im| → ‖(z - p)⁻¹ * F z‖ ≤ C / |z.im| ^ 2)
    (hint_a : Complex.VerticalIntegrable (fun z ↦ (z - p)⁻¹ * F z) a)
    (hint_b : Complex.VerticalIntegrable (fun z ↦ (z - p)⁻¹ * F z) b) :
    verticalLineIntegral b (fun z ↦ (z - p)⁻¹ * F z) -
      verticalLineIntegral a (fun z ↦ (z - p)⁻¹ * F z) = F p := by
  obtain ⟨C, hC0, Y, hY1, hbd⟩ := hdecay
  set R₀ : ℝ := max Y (|p.im| + 1)
  have hrect : ∀ R : ℝ, R₀ ≤ R →
      ((∫ x : ℝ in a..b, ((x : ℂ) + (-R : ℂ) * I - p)⁻¹ * F ((x : ℂ) + (-R : ℂ) * I)) -
        (∫ x : ℝ in a..b, ((x : ℂ) + (R : ℂ) * I - p)⁻¹ * F ((x : ℂ) + (R : ℂ) * I))) +
      I * ((∫ y : ℝ in (-R)..R, ((b : ℂ) + (y : ℂ) * I - p)⁻¹ * F ((b : ℂ) + (y : ℂ) * I)) -
        (∫ y : ℝ in (-R)..R, ((a : ℂ) + (y : ℂ) * I - p)⁻¹ * F ((a : ℂ) + (y : ℂ) * I))) =
      2 * (Real.pi : ℂ) * I * F p := fun R hR ↦ by
    have hRim : |p.im| < R := lt_of_lt_of_le (by linarith [le_max_right Y (|p.im| + 1)]) hR
    have hc : -R < p.im := by linarith [(abs_lt.mp hRim).1]
    have hd : p.im < R := (abs_lt.mp hRim).2
    have hF' : ∀ z ∈ Icc a b ×ℂ Icc (-R) R, DifferentiableAt ℂ F z := fun z hz ↦
      hF z hz.1.1 hz.1.2
    have hcauchy := Complex.integral_boundary_rect_sub_inv_smul (E := ℂ) (F := F) ha hb hc hd hF'
    simp only [smul_eq_mul, Complex.ofReal_neg] at hcauchy
    linear_combination hcauchy
  have hhoriz : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun R : ℝ ↦
        ∫ x : ℝ in a..b, ((x : ℂ) + (sgn * R : ℂ) * I - p)⁻¹ * F ((x : ℂ) + (sgn * R : ℂ) * I))
        atTop (𝓝 0) := by
    intro sgn hsgn
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Tendsto (fun R : ℝ ↦ (C / R ^ 2) * |b - a|) atTop (𝓝 0) := by
      have hinv : Tendsto (fun R : ℝ ↦ C / R ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
      simpa using hinv.mul_const |b - a|
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0
    filter_upwards [eventually_ge_atTop Y] with R hR
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
    have hx' : x ∈ Icc a b := by
      rw [← uIcc_of_le (ha.trans hb).le]; exact uIoc_subset_uIcc hx
    have hre_a : a ≤ ((x : ℂ) + (sgn * R : ℂ) * I).re := by simp [hx'.1]
    have hre_b : ((x : ℂ) + (sgn * R : ℂ) * I).re ≤ b := by simp [hx'.2]
    have hR0 : 0 ≤ R := (zero_le_one.trans hY1).trans hR
    have him : |((x : ℂ) + (sgn * R : ℂ) * I).im| = R := by
      simp [abs_mul, hsgn, abs_of_nonneg hR0]
    have hR' : Y ≤ |((x : ℂ) + (sgn * R : ℂ) * I).im| := him.symm ▸ hR
    have h1 := hbd _ hre_a hre_b hR'
    rwa [him] at h1
  have hbot : Tendsto (fun R : ℝ ↦
      ∫ x : ℝ in a..b, ((x : ℂ) + (-R : ℂ) * I - p)⁻¹ * F ((x : ℂ) + (-R : ℂ) * I))
      atTop (𝓝 0) := by simpa using hhoriz (-1) (by norm_num)
  have htop : Tendsto (fun R : ℝ ↦
      ∫ x : ℝ in a..b, ((x : ℂ) + (R : ℂ) * I - p)⁻¹ * F ((x : ℂ) + (R : ℂ) * I))
      atTop (𝓝 0) := by simpa using hhoriz 1 (by norm_num)
  have hdiff_v : Tendsto
      (fun R : ℝ ↦
        (∫ y : ℝ in (-R)..R, ((b : ℂ) + (y : ℂ) * I - p)⁻¹ * F ((b : ℂ) + (y : ℂ) * I)) -
        (∫ y : ℝ in (-R)..R, ((a : ℂ) + (y : ℂ) * I - p)⁻¹ * F ((a : ℂ) + (y : ℂ) * I)))
      atTop (𝓝 ((∫ y : ℝ, ((b : ℂ) + (y : ℂ) * I - p)⁻¹ * F ((b : ℂ) + (y : ℂ) * I)) -
        (∫ y : ℝ, ((a : ℂ) + (y : ℂ) * I - p)⁻¹ * F ((a : ℂ) + (y : ℂ) * I)))) :=
    (MeasureTheory.intervalIntegral_tendsto_integral hint_b tendsto_neg_atTop_atBot tendsto_id).sub
      (MeasureTheory.intervalIntegral_tendsto_integral hint_a tendsto_neg_atTop_atBot tendsto_id)
  have hlim_const : Tendsto (fun R : ℝ ↦
      ((∫ x : ℝ in a..b, ((x : ℂ) + (-R : ℂ) * I - p)⁻¹ * F ((x : ℂ) + (-R : ℂ) * I)) -
        (∫ x : ℝ in a..b, ((x : ℂ) + (R : ℂ) * I - p)⁻¹ * F ((x : ℂ) + (R : ℂ) * I))) +
      I * ((∫ y : ℝ in (-R)..R, ((b : ℂ) + (y : ℂ) * I - p)⁻¹ * F ((b : ℂ) + (y : ℂ) * I)) -
        (∫ y : ℝ in (-R)..R, ((a : ℂ) + (y : ℂ) * I - p)⁻¹ * F ((a : ℂ) + (y : ℂ) * I))))
      atTop (𝓝 (2 * (Real.pi : ℂ) * I * F p)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop R₀).mono fun R hR ↦ (hrect R hR).symm)
  have hlim_val : Tendsto (fun R : ℝ ↦
      ((∫ x : ℝ in a..b, ((x : ℂ) + (-R : ℂ) * I - p)⁻¹ * F ((x : ℂ) + (-R : ℂ) * I)) -
        (∫ x : ℝ in a..b, ((x : ℂ) + (R : ℂ) * I - p)⁻¹ * F ((x : ℂ) + (R : ℂ) * I))) +
      I * ((∫ y : ℝ in (-R)..R, ((b : ℂ) + (y : ℂ) * I - p)⁻¹ * F ((b : ℂ) + (y : ℂ) * I)) -
        (∫ y : ℝ in (-R)..R, ((a : ℂ) + (y : ℂ) * I - p)⁻¹ * F ((a : ℂ) + (y : ℂ) * I))))
      atTop (𝓝 (I * ((∫ y : ℝ, ((b : ℂ) + (y : ℂ) * I - p)⁻¹ * F ((b : ℂ) + (y : ℂ) * I)) -
        (∫ y : ℝ, ((a : ℂ) + (y : ℂ) * I - p)⁻¹ * F ((a : ℂ) + (y : ℂ) * I))))) := by
    simpa using (hbot.sub htop).add (hdiff_v.const_mul I)
  have heq := tendsto_nhds_unique hlim_val hlim_const
  have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  set S : ℂ := (∫ y : ℝ, ((b : ℂ) + (y : ℂ) * I - p)⁻¹ * F ((b : ℂ) + (y : ℂ) * I)) -
    (∫ y : ℝ, ((a : ℂ) + (y : ℂ) * I - p)⁻¹ * F ((a : ℂ) + (y : ℂ) * I))
  rw [verticalLineIntegral_def, verticalLineIntegral_def, ← mul_sub]
  change (1 / (2 * (Real.pi : ℂ))) * S = F p
  have heq' : I * S = 2 * (Real.pi : ℂ) * I * F p := heq
  calc (1 / (2 * (Real.pi : ℂ))) * S
      = (2 * (Real.pi : ℂ) * I)⁻¹ * (I * S) := by
          field_simp [Complex.I_ne_zero, Real.pi_ne_zero]
    _ = (2 * (Real.pi : ℂ) * I)⁻¹ * (2 * (Real.pi : ℂ) * I * F p) := by rw [heq']
    _ = F p := by field_simp [hpi]

/-- Uniform lower bound on $\|1 - \varphi_2(z)\|$ over any closed vertical strip
$\{a \le \mathrm{Re}(z) \le b\}$ strictly right of $z_2$. -/
theorem exists_norm_one_sub_halfPhiTwo_ge_on_strip {α E Δ σ a b : ℝ} (hα : 0 < α) (hED : 0 < E + Δ)
    (ha : halfBranchZ2 α E Δ σ < a) (hab : a ≤ b) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b → c ≤ ‖1 - halfPhiTwo α E Δ σ z‖ := by
  have hlarge : ∀ z : ℂ, a ≤ z.re → 4 * α ≤ |z.im| → 1 ≤ ‖1 - halfPhiTwo α E Δ σ z‖ := by
    intro z hza him
    have hz_z2 : halfBranchZ2 α E Δ σ < z.re := ha.trans_le hza
    have hw1 : 1 < (halfRescaledW α E Δ σ z).re :=
      (one_lt_halfRescaledW_re_iff hα E Δ σ z).mpr hz_z2
    have hnorm_w := norm_le_norm_add_sqrtW2SubOne hw1
    have him_om : |z.im| ≤ ‖halfOmega α E Δ σ z‖ := by
      have him' : (halfOmega α E Δ σ z).im = z.im := by
        rw [halfOmega_def]; simp [Complex.exp_ofReal_im]
      exact him' ▸ Complex.abs_im_le_norm _
    have h2le : 2 ≤ ‖halfPhiTwo α E Δ σ z‖ := by
      have heq : halfPhiTwo α E Δ σ z =
          Complex.exp (((E + Δ) / 2 : ℝ) : ℂ) *
            (halfRescaledW α E Δ σ z + sqrtW2SubOne (halfRescaledW α E Δ σ z)) := by
        rw [halfPhiTwo_def, halfThetaTwo_eq_exp_mul_add_sqrtW2SubOne hα.ne', ← mul_assoc,
          ← Complex.exp_add]
        congr 2; push_cast; ring
      rw [heq, norm_mul, Complex.norm_exp, Complex.ofReal_re]
      have hge1 : Real.exp ((E + Δ) / 2) * ‖halfRescaledW α E Δ σ z‖ ≤
          Real.exp ((E + Δ) / 2) *
            ‖halfRescaledW α E Δ σ z + sqrtW2SubOne (halfRescaledW α E Δ σ z)‖ :=
        mul_le_mul_of_nonneg_left hnorm_w (Real.exp_pos _).le
      have hscale : Real.exp ((E + Δ) / 2) * ‖halfRescaledW α E Δ σ z‖ =
          ‖halfOmega α E Δ σ z‖ / (2 * α) := by
        rw [halfRescaledW_def, norm_div, show ‖2 * (α : ℂ) * Complex.exp (((E + Δ) / 2 : ℝ) : ℂ)‖ =
            2 * α * Real.exp ((E + Δ) / 2) by
          rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_of_nonneg hα.le, Complex.norm_exp, Complex.ofReal_re]]
        field_simp [hα.ne', (Real.exp_pos ((E + Δ) / 2)).ne']
      have hdiv2 : 2 ≤ ‖halfOmega α E Δ σ z‖ / (2 * α) := by
        have h1 : 4 * α ≤ ‖halfOmega α E Δ σ z‖ := him.trans him_om
        rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    have hrev := norm_sub_norm_le (halfPhiTwo α E Δ σ z) (1 : ℂ)
    rw [norm_one] at hrev
    rw [norm_sub_rev]; linarith
  set K : Set ℂ := Icc a b ×ℂ Icc (-(4 * α)) (4 * α)
  have hK_compact : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hK_ne : K.Nonempty :=
    ⟨(a : ℂ), ⟨⟨by simp, by simp [hab]⟩, ⟨by simp; linarith, by simp; linarith⟩⟩⟩
  have hcont : ContinuousOn (fun z : ℂ ↦ ‖1 - halfPhiTwo α E Δ σ z‖) K := by
    refine ContinuousOn.norm (continuousOn_const.sub ?_)
    intro z hz
    have hza : a ≤ z.re := hz.1.1
    have hnot : z ∉ Complex.ofReal ''
        Set.Icc (halfBranchZ1Star α E Δ σ) (halfBranchZ2 α E Δ σ) := by
      rintro ⟨x, ⟨_, hx2⟩, rfl⟩; simp only [Complex.ofReal_re] at hza; linarith
    have hw_cut : halfRescaledW α E Δ σ z ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1 := by
      rwa [halfRescaledW_mem_Icc_iff hα E Δ σ z]
    have hd_omega : DifferentiableAt ℂ (halfOmega α E Δ σ) z := by
      rw [show halfOmega α E Δ σ = fun u ↦ u + Complex.exp (σ : ℂ) +
          (α : ℂ) * Complex.exp (Δ : ℂ) + (α : ℂ) * Complex.exp (E : ℂ) from
        funext (halfOmega_def α E Δ σ)]
      fun_prop
    have hd_sqrt : DifferentiableAt ℂ (halfSqrtDisc α E Δ σ) z := by
      rw [show halfSqrtDisc α E Δ σ = fun u ↦ 2 * (α : ℂ) *
          Complex.exp (((E + Δ) / 2 : ℝ) : ℂ) * sqrtW2SubOne (halfRescaledW α E Δ σ u) from
        funext (halfSqrtDisc_def α E Δ σ)]
      exact ((differentiableAt_sqrtW2SubOne hw_cut).comp z (hd_omega.div_const _)).const_mul _
    have hd_phi2 : DifferentiableAt ℂ (halfPhiTwo α E Δ σ) z := by
      rw [show halfPhiTwo α E Δ σ = fun u ↦
          (halfOmega α E Δ σ u + halfSqrtDisc α E Δ σ u) / (2 * (α : ℂ)) from
        funext (halfPhiTwo_eq α E Δ σ)]
      exact (hd_omega.add hd_sqrt).div_const _
    exact hd_phi2.continuousAt.continuousWithinAt
  obtain ⟨z₀, hz₀K, hz₀_min⟩ := hK_compact.exists_isMinOn hK_ne hcont
  set c₀ : ℝ := ‖1 - halfPhiTwo α E Δ σ z₀‖
  have hc₀_pos : 0 < c₀ := norm_pos_iff.mpr (one_sub_halfPhiTwo_ne_zero hα hED σ z₀)
  refine ⟨min 1 c₀, lt_min zero_lt_one hc₀_pos, fun z hza hzb ↦ ?_⟩
  by_cases him : 4 * α ≤ |z.im|
  · exact (min_le_left 1 c₀).trans (hlarge z hza him)
  · have hle : |z.im| ≤ 4 * α := le_of_not_ge him
    have hzK : z ∈ K := ⟨⟨hza, hzb⟩, abs_le.mp hle⟩
    exact (min_le_right 1 c₀).trans (hz₀_min hzK)

/-- Uniform vertical-strip decay bound on $z \mapsto e^{z t} \hat{n}_k(z)$ for
$|z.\mathrm{im}| \ge 1$ over any closed vertical strip $\{a \le \mathrm{Re}(z) \le b\}$ with
$z_2 < a$. -/
theorem exists_strip_decay_cexp_halfLaplaceCExt {α E Δ σ a b : ℝ} (hα : 0 < α) (hED : 0 < E + Δ)
    (ha : halfBranchZ2 α E Δ σ < a) (hab : a ≤ b) (t : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b → 1 ≤ |z.im| →
      ‖Complex.exp (z * (t : ℂ)) * halfLaplaceCExt α E Δ σ k z‖ ≤ C / |z.im| ^ 2 := by
  obtain ⟨c, hc_pos, hc_bd⟩ := exists_norm_one_sub_halfPhiTwo_ge_on_strip hα hED ha hab
  set P : ℝ := Real.exp ((E + Δ) / 2)
  set E_b : ℝ := max (Real.exp (a * t)) (Real.exp (b * t))
  set C : ℝ := E_b * Real.exp (-(k : ℝ) * E) *
    (1 + (|Real.exp Δ - 1| / c) *
      ((∑ j ∈ Finset.range (k + 1), P ^ j) + Real.exp E * ∑ j ∈ Finset.range k, P ^ j))
  refine ⟨C, by positivity, fun z hza hzb him ↦ ?_⟩
  have hz_z2 : halfBranchZ2 α E Δ σ < z.re := ha.trans_le hza
  have hexp_t : ‖Complex.exp (z * (t : ℂ))‖ ≤ E_b := by
    rw [Complex.norm_exp]; simp only [mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
    rcases le_or_gt 0 t with ht | ht
    · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hzb ht)).trans (le_max_right _ _)
    · exact (Real.exp_le_exp.mpr (by nlinarith)).trans (le_max_left _ _)
  have hden : |z.im| ^ 2 ≤ ‖z * (z - (halfPoleS E σ : ℂ))‖ := by
    have h1 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    have h2 : |z.im| ≤ ‖z - (halfPoleS E σ : ℂ)‖ := by
      have : (z - (halfPoleS E σ : ℂ)).im = z.im := by simp
      exact this ▸ Complex.abs_im_le_norm _
    rw [norm_mul, sq]
    exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
  have him_pos : 0 < |z.im| ^ 2 := sq_pos_of_pos (lt_of_lt_of_le zero_lt_one him)
  have hpref : ‖Complex.exp (-((k : ℕ) : ℂ) * (E : ℂ)) / (z * (z - (halfPoleS E σ : ℂ)))‖ ≤
      Real.exp (-(k : ℝ) * E) / |z.im| ^ 2 := by
    rw [norm_div, Complex.norm_exp, show (-((k : ℕ) : ℂ) * (E : ℂ)).re = -(k : ℝ) * E by simp]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le him_pos hden
  have hphi_bd : ‖halfPhi α E Δ σ z‖ ≤ P := norm_halfPhi_le_exp_half hα E Δ σ hz_z2
  have hdenB : c ≤ ‖1 - halfPhiTwo α E Δ σ z‖ := hc_bd z hza hzb
  have hsum1 : ‖∑ j ∈ Finset.range (k + 1), halfPhi α E Δ σ z ^ j‖ ≤
      ∑ j ∈ Finset.range (k + 1), P ^ j :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hphi_bd j)
  have hsum0 : ‖∑ j ∈ Finset.range k, halfPhi α E Δ σ z ^ j‖ ≤ ∑ j ∈ Finset.range k, P ^ j :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hphi_bd j)
  have hbr : ‖1 + ((Complex.exp (Δ : ℂ) - 1) / (1 - halfPhiTwo α E Δ σ z)) *
        ((∑ j ∈ Finset.range (k + 1), halfPhi α E Δ σ z ^ j) -
          Complex.exp (E : ℂ) * ∑ j ∈ Finset.range k, halfPhi α E Δ σ z ^ j)‖ ≤
      1 + (|Real.exp Δ - 1| / c) *
        ((∑ j ∈ Finset.range (k + 1), P ^ j) + Real.exp E * ∑ j ∈ Finset.range k, P ^ j) := by
    have hexpD : ‖Complex.exp (Δ : ℂ) - 1‖ = |Real.exp Δ - 1| := by
      rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
    have hexpE : ‖Complex.exp (E : ℂ)‖ = Real.exp E := by
      rw [Complex.norm_exp, Complex.ofReal_re]
    have hdiv : ‖(Complex.exp (Δ : ℂ) - 1) / (1 - halfPhiTwo α E Δ σ z)‖ ≤
        |Real.exp Δ - 1| / c := by
      rw [norm_div, hexpD]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hc_pos hdenB
    have hsub : ‖(∑ j ∈ Finset.range (k + 1), halfPhi α E Δ σ z ^ j) -
          Complex.exp (E : ℂ) * ∑ j ∈ Finset.range k, halfPhi α E Δ σ z ^ j‖ ≤
        (∑ j ∈ Finset.range (k + 1), P ^ j) + Real.exp E * ∑ j ∈ Finset.range k, P ^ j := by
      calc _ ≤ ‖∑ j ∈ Finset.range (k + 1), halfPhi α E Δ σ z ^ j‖ +
              ‖Complex.exp (E : ℂ) * ∑ j ∈ Finset.range k, halfPhi α E Δ σ z ^ j‖ :=
            norm_sub_le _ _
        _ = ‖∑ j ∈ Finset.range (k + 1), halfPhi α E Δ σ z ^ j‖ +
              Real.exp E * ‖∑ j ∈ Finset.range k, halfPhi α E Δ σ z ^ j‖ := by
            rw [norm_mul, hexpE]
        _ ≤ (∑ j ∈ Finset.range (k + 1), P ^ j) + Real.exp E * ∑ j ∈ Finset.range k, P ^ j := by
            gcongr
    calc _ ≤ ‖(1 : ℂ)‖ + ‖((Complex.exp (Δ : ℂ) - 1) / (1 - halfPhiTwo α E Δ σ z)) *
              ((∑ j ∈ Finset.range (k + 1), halfPhi α E Δ σ z ^ j) -
                Complex.exp (E : ℂ) * ∑ j ∈ Finset.range k, halfPhi α E Δ σ z ^ j)‖ :=
          norm_add_le _ _
      _ = 1 + ‖(Complex.exp (Δ : ℂ) - 1) / (1 - halfPhiTwo α E Δ σ z)‖ *
              ‖(∑ j ∈ Finset.range (k + 1), halfPhi α E Δ σ z ^ j) -
                Complex.exp (E : ℂ) * ∑ j ∈ Finset.range k, halfPhi α E Δ σ z ^ j‖ := by
          rw [norm_one, norm_mul]
      _ ≤ 1 + (|Real.exp Δ - 1| / c) *
              ((∑ j ∈ Finset.range (k + 1), P ^ j) + Real.exp E * ∑ j ∈ Finset.range k, P ^ j) := by
          gcongr
  rw [norm_mul, halfLaplaceCExt_def, norm_mul]
  calc ‖Complex.exp (z * (t : ℂ))‖ *
        (‖Complex.exp (-((k : ℕ) : ℂ) * (E : ℂ)) / (z * (z - (halfPoleS E σ : ℂ)))‖ *
          ‖1 + ((Complex.exp (Δ : ℂ) - 1) / (1 - halfPhiTwo α E Δ σ z)) *
            ((∑ j ∈ Finset.range (k + 1), halfPhi α E Δ σ z ^ j) -
              Complex.exp (E : ℂ) * ∑ j ∈ Finset.range k, halfPhi α E Δ σ z ^ j)‖)
      ≤ E_b * ((Real.exp (-(k : ℝ) * E) / |z.im| ^ 2) *
          (1 + (|Real.exp Δ - 1| / c) *
            ((∑ j ∈ Finset.range (k + 1), P ^ j) + Real.exp E * ∑ j ∈ Finset.range k, P ^ j))) :=
        mul_le_mul hexp_t (mul_le_mul hpref hbr (norm_nonneg _) (by positivity))
          (by positivity) (by positivity)
    _ = C / |z.im| ^ 2 := by simp only [C]; ring

end ContourShiftAndStripBounds

end Papers.arxiv_2508_19983

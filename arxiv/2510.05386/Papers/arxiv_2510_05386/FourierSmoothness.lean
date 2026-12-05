module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikil Foss, Andrew Lamperski, "A Neural
   Network Algorithm for KL Divergence Estimation with Quantitative Error Bounds",
   arXiv:2510.05386 (v1), https://arxiv.org/abs/2510.05386. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Papers.arxiv_2510_05386.Defs
public import Papers.arxiv_2510_05386.SphereIntegrals

import PaperLib.Analysis.Fourier.PaleyWienerHankel.BoundedSymbol
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Geometry.Euclidean.Volume.Polar

/-!
# Spectral $L^1$ Bounds and Affine ReLU Integral Representation (`lem:integral`)

This module formalizes the $L^1(\mathbb{R}^n)$ spectral moment bounds `\eqref{eq:L1Bounds}` and the
integral representation of smooth functions via ReLU features on $\mathbb{S}^{n-1} \times [-R, R]$
plus an affine term (Lemma 6, `\label{lem:integral}`) from Appendix A.2 of Foss and Lamperski
(`arXiv:2510.05386v1`).

## Main declarations

- `integrable_norm_fourier_mul_pow`, `integral_norm_fourier_mul_pow_le`: $L^1(\mathbb{R}^n)$
  spectral moment estimates
  $\int_{\mathbb{R}^n} |\hat{g}(\omega)| (2\pi \|\omega\|_2)^i \, d\omega \le
  \frac{2 A_{n-1}}{(2\pi)^n} \rho$ for $i \in \{0, 1, 2\}$ (`\eqref{eq:L1Bounds}`).
- `exists_integral_rep_with_affine`: representation of $g \in L^1(\mathbb{R}^n)$ with
  $\|g\|_{F^{n+3}} \le \rho$ almost everywhere on $\overline{B}_R(0)$ as a ReLU feature integral
  over $\mathbb{S}^{n-1} \times [-R, R]$ plus an affine term $v^\top x + r$
  (Lemma 6, `\label{lem:integral}`).

## Source correspondence

- `approximation.tex` (Lemma 6 `\label{lem:integral}`, `\label{eq:L1Bounds}`).
-/

namespace Papers.arxiv_2510_05386

open MeasureTheory Set
open scoped ENNReal FourierTransform

public section


/-! ### Radial Bounds and $L^1$ Spectral Moment Estimates (`\eqref{eq:L1Bounds}`) -/

private lemma integrableOn_and_integral_Ioi_rpow_div_le {n i : ℕ} (hn : 1 ≤ n) (hi : i ≤ 2) :
    IntegrableOn (fun r : ℝ ↦ r ^ (i + n - 1) / (1 + r ^ (n + 3))) (Ioi 0) volume ∧
      ∫ r in Ioi (0 : ℝ), r ^ (i + n - 1) / (1 + r ^ (n + 3)) ≤ 2 := by
  let f : ℝ → ℝ := fun r ↦ r ^ (i + n - 1) / (1 + r ^ (n + 3))
  have hf_cont : ContinuousOn f (Ioi 0) :=
    (continuous_id.pow _).continuousOn.div
      (continuous_const.add (continuous_id.pow _)).continuousOn
      fun r hr ↦ by linarith [pow_pos hr (n + 3)]
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have hle_left : ∀ r ∈ Ioc (0 : ℝ) 1, f r ≤ 1 := fun r hr ↦
    (div_le_one (by linarith [pow_nonneg hr.1.le (n + 3)])).mpr
      (le_trans (pow_le_one₀ hr.1.le hr.2) (by linarith [pow_nonneg hr.1.le (n + 3)]))
  have hint_left : IntegrableOn f (Ioc 0 1) volume := by
    refine Integrable.mono' (integrableOn_const (C := 1) (hs := measure_Ioc_lt_top.ne))
      ((hf_cont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg hr.1.le _)
      (by linarith [pow_nonneg hr.1.le (n + 3)]))]
    exact hle_left r hr
  let p : ℝ := (i : ℝ) - 4
  have hp_lt : p < -1 := by have : (i : ℝ) ≤ 2 := Nat.cast_le.mpr hi; dsimp [p]; linarith
  have hle_right : ∀ r ∈ Ioi (1 : ℝ), f r ≤ r ^ p := fun r hr ↦ by
    have hr_pos : 0 < r := lt_trans zero_lt_one hr
    refine (div_le_div_of_nonneg_left (pow_nonneg hr_pos.le _) (pow_pos hr_pos _)
      (by linarith)).trans_eq ?_
    rw [div_eq_iff (pow_ne_zero _ hr_pos.ne'), ← Real.rpow_natCast r (i + n - 1),
      ← Real.rpow_natCast r (n + 3), ← Real.rpow_add hr_pos]
    congr 1
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one, Nat.cast_add]; dsimp [p]; ring
  have hint_rpow := integrableOn_Ioi_rpow_of_lt hp_lt zero_lt_one
  have hint_right : IntegrableOn f (Ioi 1) volume := by
    refine Integrable.mono' hint_rpow
      ((hf_cont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr_pos : 0 < r := lt_trans zero_lt_one hr
    rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg hr_pos.le _)
      (by linarith [pow_nonneg hr_pos.le (n + 3)]))]
    exact hle_right r hr
  refine ⟨hsplit ▸ hint_left.union hint_right, ?_⟩
  rw [hsplit, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint_left hint_right]
  have h1 : ∫ r in Ioc (0 : ℝ) 1, f r ≤ 1 :=
    (setIntegral_mono_on hint_left (integrableOn_const (C := 1) (hs := measure_Ioc_lt_top.ne))
      measurableSet_Ioc hle_left).trans_eq (by simp [Measure.real])
  have h2 : ∫ r in Ioi (1 : ℝ), f r ≤ 1 := by
    refine (setIntegral_mono_on hint_right hint_rpow measurableSet_Ioi hle_right).trans ?_
    rw [integral_Ioi_rpow_of_lt hp_lt zero_lt_one, Real.one_rpow]
    have hi_nn : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    have hi_le : (i : ℝ) ≤ 2 := Nat.cast_le.mpr hi
    have hden_pos : 0 < 3 - (i : ℝ) := by linarith
    rw [show -1 / (p + 1) = 1 / (3 - (i : ℝ)) by
      dsimp [p]; rw [show (i : ℝ) - 4 + 1 = -(3 - (i : ℝ)) by ring, div_neg, neg_div, neg_neg],
      div_le_one hden_pos]
    linarith
  linarith

private lemma pointwise_fourier_smoothness_bound {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hg_int : Integrable g volume)
    (hg_smooth : fourierSmoothnessNormReal (n + 3) g ≤ ENNReal.ofReal ρ)
    (ω : EuclideanSpace ℝ (Fin n)) :
    ‖𝓕 (fun x ↦ (g x : ℂ)) ω‖ * (1 + (2 * Real.pi * ‖ω‖) ^ (n + 3)) ≤ ρ := by
  let gC : EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦ (g x : ℂ)
  have hcont_lhs : Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ‖𝓕 gC ξ‖ * (1 + (2 * Real.pi * ‖ξ‖) ^ (n + 3))) :=
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hg_int.ofReal).norm.mul
      (continuous_const.add ((continuous_const.mul continuous_norm).pow _))
  have hae : ∀ᵐ ξ ∂volume, ‖𝓕 gC ξ‖ * (1 + (2 * Real.pi * ‖ξ‖) ^ (n + 3)) ≤ ρ := by
    rw [fourierSmoothnessNormReal_def, fourierSmoothnessNorm_def] at hg_smooth
    have hbdd : Filter.IsBoundedUnder (fun x1 x2 ↦ x1 ≤ x2) (ae volume)
        (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          ENNReal.ofReal (‖𝓕 gC ξ‖ * (1 + (2 * Real.pi * ‖ξ‖) ^ (n + 3)))) :=
      Filter.isBoundedUnder_of ⟨⊤, fun _ ↦ le_top⟩
    filter_upwards [ae_le_essSup hbdd] with ξ hξ
    exact (ENNReal.ofReal_le_ofReal_iff hρ).mp (le_trans hξ hg_smooth)
  by_contra hlt; push Not at hlt
  have hpos := (isOpen_lt continuous_const hcont_lhs).measure_pos volume ⟨ω, hlt⟩
  rw [ae_iff] at hae
  exact hpos.ne' (measure_mono_null (fun _ hξ ↦ not_le.mpr hξ) hae)

private lemma integrableOn_and_integral_radial_weight_le {n i : ℕ} (hn : 1 ≤ n) (hi : i ≤ 2) :
    IntegrableOn
      (fun s : ℝ ↦ s ^ (n - 1) * ((2 * Real.pi * s) ^ i / (1 + (2 * Real.pi * s) ^ (n + 3))))
      (Ioi 0) volume ∧
      ∫ s in Ioi (0 : ℝ),
        s ^ (n - 1) * ((2 * Real.pi * s) ^ i / (1 + (2 * Real.pi * s) ^ (n + 3))) ≤
        2 / (2 * Real.pi) ^ n := by
  have hc : 0 < 2 * Real.pi := by positivity
  obtain ⟨hint_u, hle_u⟩ := integrableOn_and_integral_Ioi_rpow_div_le hn hi
  let φ : ℝ → ℝ := fun u ↦ u ^ (i + n - 1) / (1 + u ^ (n + 3))
  have hcomp_int : IntegrableOn (fun s : ℝ ↦ φ (2 * Real.pi * s)) (Ioi 0) volume := by
    refine ((hint_u.integrable_indicator measurableSet_Ioi).comp_mul_left'
      hc.ne').integrableOn.congr_fun (fun s hs ↦ ?_) measurableSet_Ioi
    have hs' : 2 * Real.pi * s ∈ Ioi (0 : ℝ) := mul_pos hc hs
    simp [φ, indicator_of_mem hs']
  have hfun_eq : EqOn
      (fun s : ℝ ↦ s ^ (n - 1) * ((2 * Real.pi * s) ^ i / (1 + (2 * Real.pi * s) ^ (n + 3))))
      (fun s : ℝ ↦ ((2 * Real.pi) ^ (n - 1))⁻¹ * φ (2 * Real.pi * s)) (Ioi 0) := fun s _ ↦ by
    dsimp [φ]; rw [show i + n - 1 = i + (n - 1) by omega, pow_add, mul_pow]
    have hne : (2 * Real.pi) ^ (n - 1) ≠ 0 := pow_ne_zero _ hc.ne'
    field_simp; ring
  have hconst_int : IntegrableOn
      (fun s : ℝ ↦ ((2 * Real.pi) ^ (n - 1))⁻¹ * φ (2 * Real.pi * s)) (Ioi 0) volume :=
    hcomp_int.const_mul _
  refine ⟨hconst_int.congr_fun hfun_eq.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hfun_eq, integral_const_mul,
    show ∫ s in Ioi (0 : ℝ), φ (2 * Real.pi * s) = (2 * Real.pi)⁻¹ * ∫ u in Ioi (0 : ℝ), φ u by
      simpa [smul_eq_mul] using MeasureTheory.integral_comp_mul_left_Ioi φ 0 hc,
    ← mul_assoc, show ((2 * Real.pi) ^ (n - 1))⁻¹ * (2 * Real.pi)⁻¹ = ((2 * Real.pi) ^ n)⁻¹ by
      rw [← mul_inv, ← pow_succ]; congr 2; omega,
    inv_mul_eq_div]
  exact div_le_div_of_nonneg_right hle_u (by positivity)

private lemma integrableOn_and_integral_ray_fourier_le {n i : ℕ} (hn : 1 ≤ n) (hi : i ≤ 2)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hg_int : Integrable g volume)
    (hg_smooth : fourierSmoothnessNormReal (n + 3) g ≤ ENNReal.ofReal ρ)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    IntegrableOn
      (fun s : ℝ ↦ s ^ (n - 1) * (‖𝓕 (fun x ↦ (g x : ℂ)) (s • w)‖ * (2 * Real.pi * s) ^ i))
      (Ioi 0) volume ∧
      ∫ s in Ioi (0 : ℝ),
        s ^ (n - 1) * (‖𝓕 (fun x ↦ (g x : ℂ)) (s • w)‖ * (2 * Real.pi * s) ^ i) ≤
        (2 / (2 * Real.pi) ^ n) * ρ := by
  let gC : EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦ (g x : ℂ)
  have hcont_ray : Continuous (fun s : ℝ ↦
      s ^ (n - 1) * (‖𝓕 gC (s • w)‖ * (2 * Real.pi * s) ^ i)) :=
    (continuous_id.pow _).mul
      (((VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hg_int.ofReal).comp
          (continuous_id.smul continuous_const)).norm.mul
        ((continuous_const.mul continuous_id).pow _))
  obtain ⟨hint_rad, hle_rad⟩ := integrableOn_and_integral_radial_weight_le (n := n) (i := i) hn hi
  have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
  have hdom : ∀ s ∈ Ioi (0 : ℝ),
      s ^ (n - 1) * (‖𝓕 gC (s • w)‖ * (2 * Real.pi * s) ^ i) ≤
        ρ * (s ^ (n - 1) * ((2 * Real.pi * s) ^ i / (1 + (2 * Real.pi * s) ^ (n + 3)))) := by
    intro s (hs : 0 < s)
    have hpt := pointwise_fourier_smoothness_bound hρ hg_int hg_smooth (s • w)
    rw [norm_smul, hw_norm, mul_one, Real.norm_of_nonneg hs.le] at hpt
    have hden_pos : 0 < 1 + (2 * Real.pi * s) ^ (n + 3) := by positivity
    have h1 : ‖𝓕 gC (s • w)‖ * (2 * Real.pi * s) ^ i ≤
        ρ * ((2 * Real.pi * s) ^ i / (1 + (2 * Real.pi * s) ^ (n + 3))) := by
      rw [mul_div_assoc', le_div_iff₀ hden_pos]
      nlinarith [pow_nonneg (by positivity : 0 ≤ 2 * Real.pi * s) i]
    exact (mul_le_mul_of_nonneg_left h1 (pow_nonneg hs.le _)).trans_eq (by ring)
  have hint_ray : IntegrableOn
      (fun s : ℝ ↦ s ^ (n - 1) * (‖𝓕 gC (s • w)‖ * (2 * Real.pi * s) ^ i)) (Ioi 0) volume := by
    refine Integrable.mono' (hint_rad.const_mul ρ) hcont_ray.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hs.le _)
      (mul_nonneg (norm_nonneg _) (pow_nonneg (by positivity) _)))]
    exact hdom s hs
  refine ⟨hint_ray, ?_⟩
  calc
    ∫ s in Ioi (0 : ℝ), s ^ (n - 1) * (‖𝓕 gC (s • w)‖ * (2 * Real.pi * s) ^ i)
      ≤ ∫ s in Ioi (0 : ℝ),
          ρ * (s ^ (n - 1) * ((2 * Real.pi * s) ^ i / (1 + (2 * Real.pi * s) ^ (n + 3)))) :=
        setIntegral_mono_on hint_ray (hint_rad.const_mul ρ) measurableSet_Ioi hdom
    _ = ρ * ∫ s in Ioi (0 : ℝ),
          s ^ (n - 1) * ((2 * Real.pi * s) ^ i / (1 + (2 * Real.pi * s) ^ (n + 3))) :=
        integral_const_mul _ _
    _ ≤ (2 / (2 * Real.pi) ^ n) * ρ :=
        (mul_le_mul_of_nonneg_left hle_rad hρ).trans_eq (mul_comm _ _)

private lemma volume_toSphere_real_univ {n : ℕ} (hn : 1 ≤ n) :
    ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere).real Set.univ = sphereArea n := by
  rw [Measure.real, TauCeti.toSphere_volume_apply_univ (E := EuclideanSpace ℝ (Fin n)),
    finrank_euclideanSpace_fin, ENNReal.toReal_ofReal (by positivity), sphereArea_eq hn]

/-- Integrability of the $L^1(\mathbb{R}^n)$ spectral moments
$\omega \mapsto |\hat{g}(\omega)| (2\pi \|\omega\|_2)^i$ for $i \in \{0, 1, 2\}$. -/
theorem integrable_norm_fourier_mul_pow {n i : ℕ} (hn : 1 ≤ n) (hi : i ≤ 2)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hg_int : Integrable g volume)
    (hg_smooth : fourierSmoothnessNormReal (n + 3) g ≤ ENNReal.ofReal ρ) :
    Integrable
      (fun ω : EuclideanSpace ℝ (Fin n) ↦ ‖𝓕 (fun x ↦ (g x : ℂ)) ω‖ * (2 * Real.pi * ‖ω‖) ^ i)
      volume := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  let gC : EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦ (g x : ℂ)
  have hcont : Continuous
      (fun ω : EuclideanSpace ℝ (Fin n) ↦ ‖𝓕 gC ω‖ * (2 * Real.pi * ‖ω‖) ^ i) :=
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hg_int.ofReal).norm.mul
      ((continuous_const.mul continuous_norm).pow _)
  let Φ : EuclideanSpace ℝ (Fin n) → ℝ := fun ω ↦
    ρ * ((2 * Real.pi * ‖ω‖) ^ i / (1 + (2 * Real.pi * ‖ω‖) ^ (n + 3)))
  have hΦ_cont : Continuous Φ :=
    continuous_const.mul (((continuous_const.mul continuous_norm).pow _).div
      (continuous_const.add ((continuous_const.mul continuous_norm).pow _))
      (fun ω ↦ by positivity))
  have hΦ_hasFin : HasFiniteIntegral Φ volume := by
    rw [hasFiniteIntegral_iff_norm,
      show (fun ω ↦ ENNReal.ofReal ‖Φ ω‖) = fun ω ↦ ENNReal.ofReal (Φ ω) by
        ext ω; rw [Real.norm_of_nonneg (by dsimp [Φ]; positivity)],
      TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (hΦ_cont.measurable.ennreal_ofReal),
      finrank_euclideanSpace_fin]
    obtain ⟨hint_rad, _⟩ := integrableOn_and_integral_radial_weight_le (n := n) (i := i) hn hi
    have hray_eq : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) * ENNReal.ofReal (Φ (r • (u : _)))) =
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (ρ * (r ^ (n - 1) *
            ((2 * Real.pi * r) ^ i / (1 + (2 * Real.pi * r) ^ (n + 3))))) := fun u ↦ by
      have hu1 : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      rw [← ENNReal.ofReal_mul (pow_nonneg hr.le _)]
      congr 1; simp only [Φ, norm_smul, hu1, mul_one, Real.norm_of_nonneg hr.le]; ring
    simp_rw [hray_eq]
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_rad.const_mul ρ)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r); positivity),
      lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (by rw [TauCeti.toSphere_volume_apply_univ (E := EuclideanSpace ℝ (Fin n))]
          exact ENNReal.ofReal_lt_top)
  have hΦ_int : Integrable Φ volume := ⟨hΦ_cont.aestronglyMeasurable, hΦ_hasFin⟩
  refine hΦ_int.mono' hcont.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hpt := pointwise_fourier_smoothness_bound hρ hg_int hg_smooth ω
  have hden_pos : 0 < 1 + (2 * Real.pi * ‖ω‖) ^ (n + 3) := by positivity
  dsimp [Φ]; rw [mul_div_assoc', le_div_iff₀ hden_pos]
  nlinarith [pow_nonneg (by positivity : 0 ≤ 2 * Real.pi * ‖ω‖) i]

/-- $L^1(\mathbb{R}^n)$ spectral moment bound (`\eqref{eq:L1Bounds}`):
$\int_{\mathbb{R}^n} |\hat{g}(\omega)| (2\pi \|\omega\|_2)^i \, d\omega
\le \frac{2 A_{n-1}}{(2\pi)^n} \rho$ for all $n \ge 1$ and $i \in \{0, 1, 2\}$. -/
theorem integral_norm_fourier_mul_pow_le {n i : ℕ} (hn : 1 ≤ n) (hi : i ≤ 2)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hg_int : Integrable g volume)
    (hg_smooth : fourierSmoothnessNormReal (n + 3) g ≤ ENNReal.ofReal ρ) :
    ∫ ω : EuclideanSpace ℝ (Fin n), ‖𝓕 (fun x ↦ (g x : ℂ)) ω‖ * (2 * Real.pi * ‖ω‖) ^ i ≤
      (2 * sphereArea n / (2 * Real.pi) ^ n) * ρ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hint := integrable_norm_fourier_mul_pow hn hi hρ hg_int hg_smooth
  rw [TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hint, finrank_euclideanSpace_fin]
  have hray : ∀ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (∫ s in Ioi (0 : ℝ),
        s ^ (n - 1) • (‖𝓕 (fun x ↦ (g x : ℂ)) (s • (w : EuclideanSpace ℝ (Fin n)))‖ *
          (2 * Real.pi * ‖s • (w : EuclideanSpace ℝ (Fin n))‖) ^ i)) ≤
        (2 / (2 * Real.pi) ^ n) * ρ := fun w ↦ by
    have hw1 : ‖(w : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
    have hcongr : EqOn
        (fun s : ℝ ↦ s ^ (n - 1) •
          (‖𝓕 (fun x ↦ (g x : ℂ)) (s • (w : EuclideanSpace ℝ (Fin n)))‖ *
            (2 * Real.pi * ‖s • (w : EuclideanSpace ℝ (Fin n))‖) ^ i))
        (fun s : ℝ ↦ s ^ (n - 1) *
          (‖𝓕 (fun x ↦ (g x : ℂ)) (s • (w : EuclideanSpace ℝ (Fin n)))‖ * (2 * Real.pi * s) ^ i))
        (Ioi 0) := fun s hs ↦ by
      simp [smul_eq_mul, norm_smul, hw1, Real.norm_of_nonneg (le_of_lt hs)]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    exact (integrableOn_and_integral_ray_fourier_le hn hi hρ hg_int hg_smooth w.2).2
  have hsph_int : Integrable
      (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ∫ s in Ioi (0 : ℝ),
          s ^ (n - 1) • (‖𝓕 (fun x ↦ (g x : ℂ)) (s • (w : EuclideanSpace ℝ (Fin n)))‖ *
            (2 * Real.pi * ‖s • (w : EuclideanSpace ℝ (Fin n))‖) ^ i))
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) := by
    refine (TauCeti.integrable_and_integral_eq_integral_prod_toSphere _
      hint).1.integral_prod_left.congr (ae_of_all _ fun w ↦ ?_)
    exact (TauCeti.integral_volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1)
      fun s ↦ ‖𝓕 (fun x ↦ (g x : ℂ)) (s • (w : EuclideanSpace ℝ (Fin n)))‖ *
        (2 * Real.pi * ‖s • (w : EuclideanSpace ℝ (Fin n))‖) ^ i).trans
      (by rw [finrank_euclideanSpace_fin])
  calc
    ∫ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫ s in Ioi (0 : ℝ),
          s ^ (n - 1) • (‖𝓕 (fun x ↦ (g x : ℂ)) (s • (w : EuclideanSpace ℝ (Fin n)))‖ *
            (2 * Real.pi * ‖s • (w : EuclideanSpace ℝ (Fin n))‖) ^ i))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
      ≤ ∫ _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (2 / (2 * Real.pi) ^ n) * ρ
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
        integral_mono hsph_int (integrable_const _) hray
    _ = ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ) *
          ((2 / (2 * Real.pi) ^ n) * ρ) := by rw [integral_const, smul_eq_mul]
    _ = (2 * sphereArea n / (2 * Real.pi) ^ n) * ρ := by
        rw [volume_toSphere_real_univ hn]; ring

/-! ### One-Dimensional Taylor–ReLU Identity and Lemma 6 (`\label{lem:integral}`) -/

private lemma re_mul_cexp_eq_taylor_relu {R u a : ℝ} (hu : u ∈ Icc (-R) R) (z : ℂ) :
    (z * Complex.exp (Complex.I * (a : ℂ) * (u : ℂ))).re =
      (z * Complex.exp (-Complex.I * (a : ℂ) * (R : ℂ))).re +
        (u + R) * (Complex.I * (a : ℂ) * z * Complex.exp (-Complex.I * (a : ℂ) * (R : ℂ))).re +
        ∫ t in Icc (-R) R,
          ((Complex.I * (a : ℂ)) ^ 2 * z * Complex.exp (Complex.I * (a : ℂ) * (t : ℂ))).re *
            Real.relu (u - t) := by
  let c : ℂ := Complex.I * (a : ℂ)
  let h0 : ℝ → ℝ := fun t ↦ (z * Complex.exp (c * (t : ℂ))).re
  let h1 : ℝ → ℝ := fun t ↦ (c * z * Complex.exp (c * (t : ℂ))).re
  let h2 : ℝ → ℝ := fun t ↦ (c ^ 2 * z * Complex.exp (c * (t : ℂ))).re
  have hderiv_cexp : ∀ (w : ℂ) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ w * Complex.exp (c * (s : ℂ)))
        (c * w * Complex.exp (c * (t : ℂ))) t := fun w t ↦ by
    have h1' : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
    convert (h1'.cexp).const_mul w using 1; ring
  have hderiv0 : ∀ t : ℝ, HasDerivAt h0 (h1 t) t :=
    fun t ↦ Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hderiv_cexp z t)
  have hderiv1 : ∀ t : ℝ, HasDerivAt h1 (h2 t) t := fun t ↦ by
    have he := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hderiv_cexp (c * z) t)
    have hval : Complex.reCLM (c * (c * z) * Complex.exp (c * (t : ℂ))) = h2 t := by
      rw [show c * (c * z) = c ^ 2 * z by ring, Complex.reCLM_apply]
    simpa [h1, Function.comp_def, hval] using he
  let F : ℝ → ℝ := fun t ↦ (u - t) * h1 t + h0 t
  have hderivF : ∀ t : ℝ, HasDerivAt F (h2 t * (u - t)) t := fun t ↦ by
    have hsub : HasDerivAt (fun s : ℝ ↦ u - s) (-1) t := (hasDerivAt_id t).const_sub u
    convert (hsub.mul (hderiv1 t)).add (hderiv0 t) using 1; ring
  have hcont_h2 : Continuous h2 := Complex.continuous_re.comp
    (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)))
  have hcont_int : Continuous (fun t : ℝ ↦ h2 t * Real.relu (u - t)) :=
    hcont_h2.mul (Real.lipschitzWith_relu.continuous.comp (continuous_const.sub continuous_id))
  have hint_eq :
      ∫ t in Icc (-R) R, h2 t * Real.relu (u - t) =
        ∫ t in (-R)..R, h2 t * Real.relu (u - t) := by
    rw [← setIntegral_congr_set Ioc_ae_eq_Icc,
      intervalIntegral.integral_of_le (by linarith [hu.1, hu.2] : -R ≤ R)]
  rw [hint_eq, ← intervalIntegral.integral_add_adjacent_intervals (a := -R) (b := u) (c := R)
      (hcont_int.intervalIntegrable _ _) (hcont_int.intervalIntegrable _ _)]
  have hright_zero : ∫ t in u..R, h2 t * Real.relu (u - t) = 0 := by
    have hcongr : EqOn (fun t : ℝ ↦ h2 t * Real.relu (u - t)) (fun _ ↦ 0) (uIcc u R) :=
      fun t ht ↦ by
        rw [uIcc_of_le hu.2] at ht; simp [Real.relu_of_nonpos (sub_nonpos.mpr ht.1)]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  have hleft_eq : ∫ t in (-R)..u, h2 t * Real.relu (u - t) = ∫ t in (-R)..u, h2 t * (u - t) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hu.1] at ht; simp [Real.relu_of_nonneg (sub_nonneg.mpr ht.2)]
  rw [hright_zero, add_zero, hleft_eq,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderivF t)
      ((hcont_h2.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _)]
  have he_neg : c * ((-R : ℝ) : ℂ) = -Complex.I * (a : ℂ) * (R : ℂ) := by
    dsimp [c]; push_cast; ring
  dsimp [F, h0, h1, c]; rw [he_neg]; ring

private lemma abs_re_cexp_second_deriv_le (s b : ℝ) (z : ℂ) (hs : 0 ≤ s) :
    |((2 * Real.pi * Complex.I * (s : ℂ)) ^ 2 * z *
        Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (b : ℂ))).re| ≤
      ‖z‖ * (2 * Real.pi * s) ^ 2 := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_mul, show -2 * Real.pi * Complex.I * (s : ℂ) * (b : ℂ) =
      ((-2 * Real.pi * s * b : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one, norm_pow, norm_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_nonneg, Complex.norm_I, mul_one, Real.norm_of_nonneg hs]
  ring_nf; exact le_rfl

private lemma abs_re_cexp_first_deriv_le (a R : ℝ) (z : ℂ) (ha : 0 ≤ a) :
    |(Complex.I * (a : ℂ) * z * Complex.exp (-Complex.I * (a : ℂ) * (R : ℂ))).re| ≤
      ‖z‖ * a := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, show -Complex.I * (a : ℂ) * (R : ℂ) =
      ((-a * R : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg ha]
  ring_nf; exact le_rfl

private noncomputable def spectralReluDensity {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ),
    (((2 * Real.pi * Complex.I * (s : ℂ)) ^ 2 * 𝓕 (fun x ↦ (g x : ℂ)) (s • w) *
      Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (b : ℂ))).re) * s ^ (n - 1)

private lemma measurable_fourier_ofReal {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    Measurable (𝓕 (fun x ↦ (g x : ℂ))) := by
  let gC : EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦ (g x : ℂ)
  by_cases hgC : AEStronglyMeasurable gC volume
  · have hchar_cont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (Real.fourierChar (-innerSL ℝ p.2 p.1) : ℂ)) :=
      continuous_subtype_val.comp (Real.continuous_fourierChar.comp
        (continuous_neg.comp (continuous_snd.inner continuous_fst)))
    have hprod : StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (Real.fourierChar (-innerSL ℝ p.2 p.1) : ℂ) • hgC.mk gC p.2) :=
      continuous_smul.comp_stronglyMeasurable (hchar_cont.stronglyMeasurable.prodMk
        (hgC.stronglyMeasurable_mk.comp_measurable measurable_snd))
    have heq : 𝓕 gC = fun ω ↦ ∫ x, (Real.fourierChar (-innerSL ℝ x ω) : ℂ) • hgC.mk gC x := by
      ext ω; simp only [Real.fourier_eq, Circle.smul_def, smul_eq_mul, innerSL_apply_apply]
      exact integral_congr_ae (by filter_upwards [hgC.ae_eq_mk] with x hx; rw [hx])
    rw [heq]; exact (hprod.integral_prod_right' (ν := volume)).measurable
  · have h0 : 𝓕 gC = 0 := by
      ext ω
      have hnot : ¬ Integrable (fun x ↦ (Real.fourierChar (-innerSL ℝ x ω) : ℂ) • gC x) volume := by
        intro hint; apply hgC
        rw [show gC = fun x ↦ (Real.fourierChar (innerSL ℝ x ω) : ℂ) •
            ((Real.fourierChar (-innerSL ℝ x ω) : ℂ) • gC x) by
          ext x; rw [smul_smul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, add_neg_cancel,
            AddChar.map_zero_eq_one, Circle.coe_one, one_smul]]
        exact (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
          (continuous_id.inner continuous_const))).stronglyMeasurable.aestronglyMeasurable.smul
          hint.aestronglyMeasurable
      simp only [Real.fourier_eq, Circle.smul_def, smul_eq_mul]; exact integral_undef hnot
    rw [h0]; exact measurable_const

private lemma measurable_uncurry_spectralReluDensity {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    Measurable (Function.uncurry (spectralReluDensity g)) := by
  let F : (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ → ℝ := fun p ↦
    (((2 * Real.pi * Complex.I * (p.2 : ℂ)) ^ 2 * 𝓕 (fun x ↦ (g x : ℂ)) (p.2 • p.1.1) *
      Complex.exp (-2 * Real.pi * Complex.I * (p.2 : ℂ) * (p.1.2 : ℂ))).re) * p.2 ^ (n - 1)
  have hF_meas : StronglyMeasurable F := Measurable.stronglyMeasurable <|
    (Complex.measurable_re.comp ((((by fun_prop : Measurable fun p :
        (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ ↦ (2 * Real.pi * Complex.I * (p.2 : ℂ)) ^ 2).mul
      ((measurable_fourier_ofReal g).comp
        (continuous_snd.smul (continuous_fst.comp continuous_fst)).measurable)).mul
      (by fun_prop : Measurable fun p : (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ ↦
        Complex.exp (-2 * Real.pi * Complex.I * (p.2 : ℂ) * (p.1.2 : ℂ)))))).mul
      (measurable_snd.pow_const _)
  rw [show Function.uncurry (spectralReluDensity g) =
      fun wb : EuclideanSpace ℝ (Fin n) × ℝ ↦ ∫ s in Ioi (0 : ℝ), F (wb, s) from rfl]
  exact (hF_meas.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).measurable

private lemma abs_spectralReluDensity_le {n : ℕ} (hn : 1 ≤ n)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hg_int : Integrable g volume)
    (hg_smooth : fourierSmoothnessNormReal (n + 3) g ≤ ENNReal.ofReal ρ)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (b : ℝ) :
    |spectralReluDensity g w b| ≤ (2 / (2 * Real.pi) ^ n) * ρ := by
  obtain ⟨hint_ray, hle_ray⟩ :=
    integrableOn_and_integral_ray_fourier_le (i := 2) hn (by omega) hρ hg_int hg_smooth hw
  refine ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans ?_
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hint_ray
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_)).trans hle_ray
  dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hs.le _)]
  exact (mul_le_mul_of_nonneg_right
    (abs_re_cexp_second_deriv_le s b (𝓕 (fun x ↦ (g x : ℂ)) (s • w)) hs.le)
    (pow_nonneg hs.le _)).trans_eq (by ring)

private noncomputable def reluFreqIntegrand {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : ℝ) (x ω : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if ω = 0 then 0 else
    ∫ b in Icc (-R) R,
      (((2 * Real.pi * Complex.I * (‖ω‖ : ℂ)) ^ 2 * 𝓕 (fun y ↦ (g y : ℂ)) ω *
        Complex.exp (-2 * Real.pi * Complex.I * (‖ω‖ : ℂ) * (b : ℂ))).re) *
        Real.relu (inner ℝ (‖ω‖⁻¹ • ω) x + b)

private lemma relu_inner_add_abs_le {n : ℕ} {R : ℝ} {u x : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
    {b : ℝ} (hb : b ∈ Icc (-R) R) :
    |Real.relu (inner ℝ u x + b)| ≤ 2 * R := by
  rw [abs_of_nonneg (Real.relu_nonneg _)]
  refine (Real.relu_le_abs _).trans ((abs_add_le _ _).trans ?_)
  have h1 : |inner ℝ u x| ≤ R :=
    (abs_real_inner_le_norm _ _).trans (by rw [hu, one_mul]; exact mem_closedBall_zero_iff.mp hx)
  linarith [abs_le.mpr hb]

private lemma integrable_reluFreqIntegrand {n : ℕ} (hn : 1 ≤ n) {R ρ : ℝ} (hR : 0 < R)
    (hρ : 0 ≤ ρ) {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_int : Integrable g volume)
    (hg_smooth : fourierSmoothnessNormReal (n + 3) g ≤ ENNReal.ofReal ρ)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :
    Integrable (reluFreqIntegrand g R x) volume := by
  let gC : EuclideanSpace ℝ (Fin n) → ℂ := fun y ↦ (g y : ℂ)
  have hcont_fourier : Continuous (𝓕 gC) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hg_int.ofReal
  have hmeas : StronglyMeasurable (reluFreqIntegrand g R x) := by
    refine StronglyMeasurable.ite (measurableSet_singleton 0) stronglyMeasurable_const ?_
    let F : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦
      (((2 * Real.pi * Complex.I * (‖p.1‖ : ℂ)) ^ 2 * 𝓕 gC p.1 *
        Complex.exp (-2 * Real.pi * Complex.I * (‖p.1‖ : ℂ) * (p.2 : ℂ))).re) *
        Real.relu (‖p.1‖⁻¹ * inner ℝ p.1 x + p.2)
    have hF_meas : StronglyMeasurable F := by
      refine Measurable.stronglyMeasurable ?_
      have hn : Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (‖p.1‖ : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp (continuous_norm.measurable.comp measurable_fst)
      exact (Complex.measurable_re.comp
          ((((measurable_const.mul hn).pow_const 2).mul
            (hcont_fourier.comp continuous_fst).measurable).mul
            (Complex.measurable_exp.comp
              ((measurable_const.mul hn).mul
                (Complex.continuous_ofReal.measurable.comp measurable_snd))))).mul
        (Real.lipschitzWith_relu.continuous.measurable.comp
          (((continuous_norm.measurable.comp measurable_fst).inv.mul
            ((continuous_id.inner continuous_const).measurable.comp measurable_fst)).add
            measurable_snd))
    have h_eq :
        (fun ω ↦ ∫ b in Icc (-R) R,
          (((2 * Real.pi * Complex.I * (‖ω‖ : ℂ)) ^ 2 * 𝓕 gC ω *
            Complex.exp (-2 * Real.pi * Complex.I * (‖ω‖ : ℂ) * (b : ℂ))).re) *
            Real.relu (inner ℝ (‖ω‖⁻¹ • ω) x + b)) =
          fun ω ↦ ∫ b in Icc (-R) R, F (ω, b) := by
      ext ω; refine setIntegral_congr_fun measurableSet_Icc fun b _ ↦ ?_
      simp [F, inner_smul_left, conj_trivial]
    rw [h_eq]; exact hF_meas.integral_prod_right' (ν := volume.restrict (Icc (-R) R))
  have hint2 := integrable_norm_fourier_mul_pow (i := 2) hn (by omega) hρ hg_int hg_smooth
  refine (hint2.const_mul (4 * R ^ 2)).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  dsimp [reluFreqIntegrand]; split_ifs with hω
  · simp [hω]
  · have hω_pos : 0 < ‖ω‖ := norm_pos_iff.mpr hω
    have hunit : ‖‖ω‖⁻¹ • ω‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hω_pos.le), inv_mul_cancel₀ hω_pos.ne']
    have hfin_Icc : IsFiniteMeasure (volume.restrict (Icc (-R) R)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
    calc
      ‖∫ b in Icc (-R) R,
          (((2 * Real.pi * Complex.I * (‖ω‖ : ℂ)) ^ 2 * 𝓕 gC ω *
            Complex.exp (-2 * Real.pi * Complex.I * (‖ω‖ : ℂ) * (b : ℂ))).re) *
            Real.relu (inner ℝ (‖ω‖⁻¹ • ω) x + b)‖
        ≤ (2 * R) * (‖𝓕 gC ω‖ * (2 * Real.pi * ‖ω‖) ^ 2) *
            (volume.restrict (Icc (-R) R)).real Set.univ := by
          refine norm_integral_le_of_norm_le_const
            (ae_restrict_of_forall_mem measurableSet_Icc fun b hb ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul (abs_re_cexp_second_deriv_le ‖ω‖ b (𝓕 gC ω) (norm_nonneg ω))
            (relu_inner_add_abs_le hunit hx hb) (abs_nonneg _)
            (by positivity)).trans_eq (by ring)
      _ = (4 * R ^ 2) * (‖𝓕 gC ω‖ * (2 * Real.pi * ‖ω‖) ^ 2) := by
          rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Icc, sub_neg_eq_add,
            ENNReal.toReal_ofReal (by linarith)]
          ring

private lemma sphere_integral_Icc_spectralReluDensity_eq {n : ℕ} (hn : 1 ≤ n)
    {R ρ : ℝ} (hR : 0 < R) (hρ : 0 ≤ ρ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_int : Integrable g volume)
    (hg_smooth : fourierSmoothnessNormReal (n + 3) g ≤ ENNReal.ofReal ρ)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :
    ∫ w in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (∫ b in Icc (-R) R,
        spectralReluDensity g w b * Real.relu (inner ℝ w x + b)) ∂μHE[n - 1] =
      ∫ ω : EuclideanSpace ℝ (Fin n), reluFreqIntegrand g R x ω := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  let gC : EuclideanSpace ℝ (Fin n) → ℂ := fun y ↦ (g y : ℂ)
  have hcont_fourier : Continuous (𝓕 gC) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hg_int.ofReal
  have hrelu_int := integrable_reluFreqIntegrand hn hR hρ hg_int hg_smooth hx
  conv_lhs =>
    arg 1; arg 1; rw [← show Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1 = n - 1 by simp]
  rw [TauCeti.euclideanHausdorffMeasure_restrict_sphere,
    (MeasurableEmbedding.subtype_coe Metric.isClosed_sphere.measurableSet).integral_map,
    TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hrelu_int, finrank_euclideanSpace_fin]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  have hw1 : ‖(w : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
  let H : ℝ × ℝ → ℝ := fun p ↦
    (((2 * Real.pi * Complex.I * (p.1 : ℂ)) ^ 2 * 𝓕 gC (p.1 • (w : EuclideanSpace ℝ (Fin n))) *
      Complex.exp (-2 * Real.pi * Complex.I * (p.1 : ℂ) * (p.2 : ℂ))).re) *
      p.1 ^ (n - 1) * Real.relu (inner ℝ (w : EuclideanSpace ℝ (Fin n)) x + p.2)
  have hH_meas : StronglyMeasurable H := Measurable.stronglyMeasurable <|
    ((Complex.measurable_re.comp ((((by fun_prop : Measurable fun p : ℝ × ℝ ↦
        (2 * Real.pi * Complex.I * (p.1 : ℂ)) ^ 2).mul
      (hcont_fourier.comp (continuous_fst.smul continuous_const)).measurable).mul
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦
        Complex.exp (-2 * Real.pi * Complex.I * (p.1 : ℂ) * (p.2 : ℂ)))))).mul
      (measurable_fst.pow_const _)).mul
      (Real.lipschitzWith_relu.continuous.measurable.comp (measurable_const.add measurable_snd))
  obtain ⟨hint_ray, _⟩ :=
    integrableOn_and_integral_ray_fourier_le (i := 2) hn (by omega) hρ hg_int hg_smooth w.2
  have hH_prod_int : Integrable H
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Icc (-R) R))) := by
    refine (hint_ray.mul_prod
      (integrableOn_const (C := 2 * R) (hs := measure_Icc_lt_top.ne))).mono'
      hH_meas.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)] with
      ⟨s, b⟩ (hs : 0 < s) hb
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hs.le _)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right
      (abs_re_cexp_second_deriv_le s b (𝓕 gC (s • (w : EuclideanSpace ℝ (Fin n)))) hs.le)
      (pow_nonneg hs.le _)) (relu_inner_add_abs_le hw1 hx hb)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hlhs_eq :
      (∫ b in Icc (-R) R, spectralReluDensity g (w : EuclideanSpace ℝ (Fin n)) b *
        Real.relu (inner ℝ (w : EuclideanSpace ℝ (Fin n)) x + b)) =
        ∫ b in Icc (-R) R, ∫ s in Ioi (0 : ℝ), H (s, b) :=
    setIntegral_congr_fun measurableSet_Icc fun b _ ↦ by
      dsimp [spectralReluDensity, H]; rw [← integral_mul_const]
  have hrhs_eq :
      (∫ s in Ioi (0 : ℝ),
        s ^ (n - 1) • reluFreqIntegrand g R x (s • (w : EuclideanSpace ℝ (Fin n)))) =
        ∫ s in Ioi (0 : ℝ), ∫ b in Icc (-R) R, H (s, b) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hsw_ne : s • (w : EuclideanSpace ℝ (Fin n)) ≠ 0 :=
      smul_ne_zero hs.ne' (ne_of_apply_ne norm (by simp [hw1]))
    have hsw_norm : ‖s • (w : EuclideanSpace ℝ (Fin n))‖ = s := by
      rw [norm_smul, hw1, mul_one, Real.norm_of_nonneg hs.le]
    have hsw_dir : s⁻¹ • (s • (w : EuclideanSpace ℝ (Fin n))) = w := by
      rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    simp only [reluFreqIntegrand, hsw_ne, ↓reduceIte, hsw_norm, smul_eq_mul]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun b _ ↦ ?_
    rw [hsw_dir]; dsimp only [H, gC]; ring
  change (∫ b in Icc (-R) R, spectralReluDensity g (w : EuclideanSpace ℝ (Fin n)) b *
      Real.relu (inner ℝ (w : EuclideanSpace ℝ (Fin n)) x + b)) =
    ∫ s in Ioi (0 : ℝ),
      s ^ (n - 1) • reluFreqIntegrand g R x (s • (w : EuclideanSpace ℝ (Fin n)))
  rw [hlhs_eq, hrhs_eq]
  exact (MeasureTheory.integral_integral_swap (f := Function.curry H) hH_prod_int).symm

/-- Integral representation of smooth functions (`\label{lem:integral}`):
for $n \ge 1$, $R > 0$, $\rho \ge 0$, and $g \in L^1(\mathbb{R}^n, \mathbb{R})$ with
$\|g\|_{F^{n+3}} \le \rho$, there exist measurable
$\xi : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}$, $v \in \mathbb{R}^n$, and $r \in \mathbb{R}$
satisfying the $L^\infty$, $\ell_2$, and scalar bounds and representing $g(x)$ almost everywhere on
$\overline{B}_R(0)$ as
$\int_{\mathbb{S}^{n-1}} \int_{-R}^R \xi(w, b) \sigma(w^\top x + b) \, db \, d\mu_{n-1}(w)
+ v^\top x + r$. -/
theorem exists_integral_rep_with_affine {n : ℕ} (hn : 1 ≤ n) {R ρ : ℝ}
    (hR : 0 < R) (hρ : 0 ≤ ρ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_int : Integrable g volume)
    (hg_smooth : fourierSmoothnessNormReal (n + 3) g ≤ ENNReal.ofReal ρ) :
    ∃ (ξ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (v : EuclideanSpace ℝ (Fin n)) (r : ℝ),
      Measurable (Function.uncurry ξ) ∧
      (∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ b ∈ Icc (-R) R,
        |ξ w b| ≤ (2 / (2 * Real.pi) ^ n) * ρ) ∧
      ‖v‖ ≤ (2 * sphereArea n / (2 * Real.pi) ^ n) * ρ ∧
      |r| ≤ (R + 1) * (2 * sphereArea n / (2 * Real.pi) ^ n) * ρ ∧
      ∀ᵐ x ∂volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R),
        (∫ w in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (∫ b in Icc (-R) R, ξ w b * Real.relu (inner ℝ w x + b)) ∂μHE[n - 1]) +
            inner ℝ v x + r = g x := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  let gC : EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦ (g x : ℂ)
  have hgC_int : Integrable gC volume := hg_int.ofReal
  have hcont_fourier : Continuous (𝓕 gC) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hgC_int
  have hFgC_int : Integrable (𝓕 gC) volume := by
    have h0 := integrable_norm_fourier_mul_pow (i := 0) hn (by omega) hρ hg_int hg_smooth
    simp only [pow_zero, mul_one] at h0
    exact h0.mono' hcont_fourier.aestronglyMeasurable (ae_of_all _ fun _ ↦ le_rfl)
  have hmom0 := integral_norm_fourier_mul_pow_le (i := 0) hn (by omega) hρ hg_int hg_smooth
  have hmom1 := integral_norm_fourier_mul_pow_le (i := 1) hn (by omega) hρ hg_int hg_smooth
  have hint1 := integrable_norm_fourier_mul_pow (i := 1) hn (by omega) hρ hg_int hg_smooth
  simp only [pow_zero, mul_one] at hmom0; simp only [pow_one] at hmom1 hint1
  let vTerm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun ω ↦
    if ω = 0 then 0 else
      ((Complex.I * (2 * Real.pi * ‖ω‖ : ℝ) * 𝓕 gC ω *
        Complex.exp (-Complex.I * (2 * Real.pi * ‖ω‖ : ℝ) * (R : ℂ))).re) • (‖ω‖⁻¹ • ω)
  let rTerm : EuclideanSpace ℝ (Fin n) → ℝ := fun ω ↦
    (𝓕 gC ω * Complex.exp (-Complex.I * (2 * Real.pi * ‖ω‖ : ℝ) * (R : ℂ))).re +
      R * (Complex.I * (2 * Real.pi * ‖ω‖ : ℝ) * 𝓕 gC ω *
        Complex.exp (-Complex.I * (2 * Real.pi * ‖ω‖ : ℝ) * (R : ℂ))).re
  have hphase_meas : Measurable (fun ω : EuclideanSpace ℝ (Fin n) ↦
      Complex.exp (-Complex.I * (2 * Real.pi * ‖ω‖ : ℝ) * (R : ℂ))) :=
    Complex.measurable_exp.comp (((measurable_const.mul (Complex.continuous_ofReal.measurable.comp
      (measurable_const.mul continuous_norm.measurable)))).mul measurable_const)
  have hd1_meas : Measurable (fun ω : EuclideanSpace ℝ (Fin n) ↦
      (Complex.I * (2 * Real.pi * ‖ω‖ : ℝ) * 𝓕 gC ω *
        Complex.exp (-Complex.I * (2 * Real.pi * ‖ω‖ : ℝ) * (R : ℂ))).re) :=
    Complex.measurable_re.comp ((((measurable_const.mul (Complex.continuous_ofReal.measurable.comp
      (measurable_const.mul continuous_norm.measurable))).mul hcont_fourier.measurable).mul
      hphase_meas))
  have hvTerm_meas : StronglyMeasurable vTerm := StronglyMeasurable.ite (measurableSet_singleton 0)
    stronglyMeasurable_const (hd1_meas.smul
      (continuous_norm.measurable.inv.smul continuous_id.measurable)).stronglyMeasurable
  have hvTerm_norm : ∀ ω : EuclideanSpace ℝ (Fin n),
      ‖vTerm ω‖ ≤ ‖𝓕 gC ω‖ * (2 * Real.pi * ‖ω‖) := fun ω ↦ by
    dsimp [vTerm]; split_ifs with hω
    · simp [hω]
    · have hω_pos : 0 < ‖ω‖ := norm_pos_iff.mpr hω
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hω_pos.le),
        inv_mul_cancel₀ hω_pos.ne', mul_one, Real.norm_eq_abs]
      exact abs_re_cexp_first_deriv_le (2 * Real.pi * ‖ω‖) R (𝓕 gC ω) (by positivity)
  have hvTerm_int : Integrable vTerm volume :=
    hint1.mono' hvTerm_meas.aestronglyMeasurable (ae_of_all _ hvTerm_norm)
  have hrTerm_meas : StronglyMeasurable rTerm :=
    ((Complex.measurable_re.comp (hcont_fourier.measurable.mul hphase_meas)).add
      (measurable_const.mul hd1_meas)).stronglyMeasurable
  have hrTerm_norm : ∀ ω : EuclideanSpace ℝ (Fin n),
      ‖rTerm ω‖ ≤ ‖𝓕 gC ω‖ + R * (‖𝓕 gC ω‖ * (2 * Real.pi * ‖ω‖)) := fun ω ↦ by
    rw [Real.norm_eq_abs]; dsimp [rTerm]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, show -Complex.I * (2 * Real.pi * ‖ω‖ : ℝ) * (R : ℂ) =
          ((-2 * Real.pi * ‖ω‖ * R : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    · rw [abs_mul, abs_of_pos hR]
      exact mul_le_mul_of_nonneg_left
        (abs_re_cexp_first_deriv_le (2 * Real.pi * ‖ω‖) R (𝓕 gC ω) (by positivity)) hR.le
  have hrTerm_int : Integrable rTerm volume :=
    (hFgC_int.norm.add (hint1.const_mul R)).mono' hrTerm_meas.aestronglyMeasurable
      (ae_of_all _ hrTerm_norm)
  refine ⟨spectralReluDensity g, ∫ ω, vTerm ω, ∫ ω, rTerm ω,
    measurable_uncurry_spectralReluDensity g,
    fun w hw b _ ↦ abs_spectralReluDensity_le hn hρ hg_int hg_smooth hw b, ?_, ?_, ?_⟩
  · exact (norm_integral_le_integral_norm _).trans
      ((integral_mono hvTerm_int.norm hint1 hvTerm_norm).trans hmom1)
  · calc
      |∫ ω, rTerm ω| ≤ ∫ ω, ‖rTerm ω‖ :=
        (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
      _ ≤ ∫ ω, (‖𝓕 gC ω‖ + R * (‖𝓕 gC ω‖ * (2 * Real.pi * ‖ω‖))) :=
          integral_mono hrTerm_int.norm (hFgC_int.norm.add (hint1.const_mul R)) hrTerm_norm
      _ = (∫ ω, ‖𝓕 gC ω‖) + R * ∫ ω, ‖𝓕 gC ω‖ * (2 * Real.pi * ‖ω‖) := by
          rw [integral_add hFgC_int.norm (hint1.const_mul R), integral_const_mul]
      _ ≤ (R + 1) * (2 * sphereArea n / (2 * Real.pi) ^ n) * ρ := by nlinarith [hmom0, hmom1, hR]
  · filter_upwards [ae_restrict_of_ae (hgC_int.ae_eq_fourierInv_fourier hFgC_int),
      ae_restrict_mem measurableSet_closedBall] with x hx_inv hx_ball
    have hx_norm : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx_ball
    have hrelu_int := integrable_reluFreqIntegrand hn hR hρ hg_int hg_smooth hx_ball
    have hinner_comm : inner ℝ (∫ ω, vTerm ω) x = ∫ ω, inner ℝ (vTerm ω) x :=
      ((innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).flip x |>.integral_comp_comm hvTerm_int).symm
    have hg_eq_re : g x = (∫ ω, (Real.fourierChar (innerSL ℝ ω x) : ℂ) • 𝓕 gC ω).re := by
      have h1 := congrArg Complex.re hx_inv
      simp only [gC, Real.fourierInv_eq, Complex.ofReal_re] at h1
      exact h1
    have hre_comm : (∫ ω, (Real.fourierChar (innerSL ℝ ω x) : ℂ) • 𝓕 gC ω).re =
        ∫ ω, ((Real.fourierChar (innerSL ℝ ω x) : ℂ) • 𝓕 gC ω).re := by
      have hchar_cont : Continuous
          (fun ω : EuclideanSpace ℝ (Fin n) ↦ (Real.fourierChar (innerSL ℝ ω x) : ℂ)) :=
        continuous_subtype_val.comp
          (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const))
      exact (Complex.reCLM.integral_comp_comm (hFgC_int.norm.mono'
        (hchar_cont.stronglyMeasurable.aestronglyMeasurable.smul hFgC_int.aestronglyMeasurable)
        (ae_of_all _ fun _ ↦ by simp))).symm
    have hae_point :
        (fun ω : EuclideanSpace ℝ (Fin n) ↦
          ((Real.fourierChar (innerSL ℝ ω x) : ℂ) • 𝓕 gC ω).re) =ᵐ[volume]
          fun ω ↦ reluFreqIntegrand g R x ω + inner ℝ (vTerm ω) x + rTerm ω := by
      filter_upwards [show ∀ᵐ ω : EuclideanSpace ℝ (Fin n) ∂volume, ω ≠ 0 by
        rw [ae_iff]; simp] with ω hω
      have hω_pos : 0 < ‖ω‖ := norm_pos_iff.mpr hω
      have hunit : ‖‖ω‖⁻¹ • ω‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hω_pos.le), inv_mul_cancel₀ hω_pos.ne']
      have hu_mem : inner ℝ (‖ω‖⁻¹ • ω) x ∈ Icc (-R) R :=
        abs_le.mp ((abs_real_inner_le_norm _ _).trans (by rw [hunit, one_mul]; exact hx_norm))
      have hchar_eq : (Real.fourierChar (innerSL ℝ ω x) : ℂ) • 𝓕 gC ω =
          𝓕 gC ω * Complex.exp
            (Complex.I * ((2 * Real.pi * ‖ω‖ : ℝ) : ℂ) * (inner ℝ (‖ω‖⁻¹ • ω) x : ℂ)) := by
        rw [Real.fourierChar_apply, smul_eq_mul, mul_comm]; congr 2
        have hinner_scale : ‖ω‖ * inner ℝ (‖ω‖⁻¹ • ω) x = inner ℝ ω x := by
          rw [inner_smul_left, conj_trivial, ← mul_assoc, mul_inv_cancel₀ hω_pos.ne', one_mul]
        simp only [innerSL_apply_apply]; push_cast; rw [← hinner_scale]; push_cast; ring
      rw [hchar_eq, re_mul_cexp_eq_taylor_relu hu_mem (𝓕 gC ω)]
      have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Icc (-R) R = Icc (-R) R := by ext b; simp [and_comm]
      have hrel_eq : reluFreqIntegrand g R x ω =
          ∫ t in Icc (-R) R,
            (((Complex.I * ((2 * Real.pi * ‖ω‖ : ℝ) : ℂ)) ^ 2 * 𝓕 gC ω *
              Complex.exp (Complex.I * ((2 * Real.pi * ‖ω‖ : ℝ) : ℂ) * (t : ℂ))).re) *
              Real.relu (inner ℝ (‖ω‖⁻¹ • ω) x - t) := by
        rw [← (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
          (MeasurableEquiv.neg ℝ).measurableEmbedding, hpre]
        simp only [reluFreqIntegrand, hω, ↓reduceIte]
        refine setIntegral_congr_fun measurableSet_Icc fun b _ ↦ ?_
        rw [show (2 * ↑Real.pi * Complex.I * ↑‖ω‖ : ℂ) = Complex.I * ↑(2 * Real.pi * ‖ω‖) by
              push_cast; ring,
            show (-2 * ↑Real.pi * Complex.I * ↑‖ω‖ * ↑b : ℂ) =
              Complex.I * ↑(2 * Real.pi * ‖ω‖) * ↑(-b) by push_cast; ring, sub_neg_eq_add]
      have hvin : inner ℝ (vTerm ω) x =
          (inner ℝ (‖ω‖⁻¹ • ω) x + R) *
            (Complex.I * ((2 * Real.pi * ‖ω‖ : ℝ) : ℂ) * 𝓕 gC ω *
              Complex.exp (-Complex.I * ((2 * Real.pi * ‖ω‖ : ℝ) : ℂ) * (R : ℂ))).re -
            R * (Complex.I * ((2 * Real.pi * ‖ω‖ : ℝ) : ℂ) * 𝓕 gC ω *
              Complex.exp (-Complex.I * ((2 * Real.pi * ‖ω‖ : ℝ) : ℂ) * (R : ℂ))).re := by
        simp only [vTerm, hω, ↓reduceIte, inner_smul_left, conj_trivial]; ring
      dsimp [rTerm]; rw [hrel_eq, hvin]; ring
    have hv_inner_int : Integrable (fun ω ↦ inner ℝ (vTerm ω) x) volume :=
      hvTerm_int.inner_const x
    rw [sphere_integral_Icc_spectralReluDensity_eq hn hR hρ hg_int hg_smooth hx_ball,
      hinner_comm,
      ← integral_add (f := reluFreqIntegrand g R x) (g := fun ω ↦ inner ℝ (vTerm ω) x)
        hrelu_int hv_inner_int,
      ← integral_add (f := fun ω ↦ reluFreqIntegrand g R x ω + inner ℝ (vTerm ω) x)
        (g := rTerm) (hrelu_int.add hv_inner_int) hrTerm_int,
      hg_eq_re, hre_comm]
    exact (integral_congr_ae hae_point).symm

end

end Papers.arxiv_2510_05386

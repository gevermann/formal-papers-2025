module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Razvan C Fetecau, Hansol Park, Vishnu
   Vaidya, "Global energy minimizers for a diffusion-aggregation model on sphere",
   arXiv:2509.23227, https://arxiv.org/abs/2509.23227, DOI:
   https://doi.org/10.1088/1361-6544/ae6961. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_23227.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Cap-Support Zonal Kernels, Transition Function Monotonicity, and Energy Identities

One-dimensional analysis of the spherical-cap zonal moments $\bar{I}_0(\phi), \bar{I}_1(\phi)$,
center-of-mass ratio $s(\phi)$, bifurcation function $F(\phi)$, and energy-comparison factors
$\bar{g}_1(\phi), \bar{g}_2(\phi), \bar{h}(\phi)$ on $\mathbb{S}^d$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_23227.csKernel1_eq_ibp`, `Papers.arxiv_2509_23227.csKernel0_pos`,
  `Papers.arxiv_2509_23227.csKernel1_pos`, `Papers.arxiv_2509_23227.transitionF_pos`
* `Papers.arxiv_2509_23227.continuousOn_csCenterRatio`,
  `Papers.arxiv_2509_23227.continuousOn_transitionF`,
  `Papers.arxiv_2509_23227.hasDerivAt_transitionF`
* `Papers.arxiv_2509_23227.strictAntiOn_csCenterRatio`,
  `Papers.arxiv_2509_23227.strictMonoOn_transitionF`,
  `Papers.arxiv_2509_23227.hasDerivAt_csG1_mul_csG2`,
  `Papers.arxiv_2509_23227.strictAntiOn_csG1_mul_csG2`

## Source correspondence

* `arXiv:2509.23227`, `main.tex`:
  - `\label{eqn:s-phi}`, `\label{lem:F-monotone}`: `csCenterRatio_mem_Ioo`,
    `tendsto_csCenterRatio_nhdsGT_zero`, `strictAntiOn_csCenterRatio`,
    `tendsto_transitionF_nhdsGT_zero`, `transitionF_pi`, `strictMonoOn_transitionF`
  - `\label{eqn:g1g2bar}`,
    `\label{rmk:calc-extend}`: `csKernel1_pos`, `csAuxH_pos`, `csG1_eq`,
    `hasDerivAt_csG1_mul_csG2`, `deriv_csG1_mul_csG2_mul_deriv_transitionF_neg`,
    `strictAntiOn_csG1_mul_csG2`
  - `\label{appendix:F-monotone}`,
    `\label{eqn:ineq-Gint}`: `hasDerivAt_transitionF`, `deriv_transitionF_div_transitionF`,
    `csKernel1_eq_ibp`, `capMoment_cos_sub_one_eq_ibp`,
    `capMoment_det_two_mul_eq_double_integral`, `strictAntiOn_cos_sub_div_sin_sq`,
    `deriv_transitionF_pos`

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2509_23227

open MeasureTheory Metric Set Filter
open Real hiding pi
open scoped Topology Interval

/-! ### Rescaled unit-interval representation, integration by parts, and positivity -/

private def capChart (r u : ℝ) : ℝ := arccos (1 - r * u)
private abbrev kExp (k : ℕ) : ℝ := ((k : ℝ) - 1) / 2
private lemma cos_sub_pos {θ φ : ℝ} (h0 : 0 ≤ θ) (hlt : θ < φ) (hπ : φ ≤ Real.pi) :
    0 < cos θ - cos φ :=
  sub_pos.mpr (strictAntiOn_cos ⟨h0, hlt.le.trans hπ⟩ ⟨h0.trans hlt.le, hπ⟩ hlt)
private lemma cos_mem_Ioo {φ : ℝ} (hφ : φ ∈ Ioo 0 Real.pi) : cos φ ∈ Ioo (-1) 1 :=
  ⟨by have h := cos_sub_pos hφ.1.le hφ.2 le_rfl; rw [cos_pi] at h; linarith,
   by have h := cos_sub_pos le_rfl hφ.1 hφ.2.le; rw [cos_zero] at h; linarith⟩
private lemma one_sub_cos_mem_Ioc {φ : ℝ} (hφ : φ ∈ Ioc 0 Real.pi) : 1 - cos φ ∈ Ioc 0 2 :=
  ⟨by simpa only [cos_zero] using cos_sub_pos le_rfl hφ.1 hφ.2, by linarith [neg_one_le_cos φ]⟩
private lemma to_Ioo {φ : ℝ} (hφ : 0 < φ) (q : ℝ → ℝ) :
    ∫ θ in (0 : ℝ)..φ, q θ = ∫ θ in Ioo 0 φ, q θ := by
  rw [intervalIntegral.integral_of_le hφ.le, setIntegral_congr_set Ioo_ae_eq_Ioc]

private lemma hasDerivWithinAt_capChart {r u : ℝ} (hr : r ∈ Ioc 0 2) (hu : u ∈ Ioo 0 1) :
    HasDerivWithinAt (capChart r) (r / sqrt (r * u * (2 - r * u))) (Ioo 0 1) u := by
  have hi : HasDerivAt (fun t : ℝ ↦ 1 - r * t) (-r) u := by
    simpa using ((hasDerivAt_id u).const_mul r).const_sub 1
  refine ((hasDerivAt_arccos (by nlinarith [hr.1, hr.2, hu.1, hu.2])
    (by nlinarith [hr.1, hu.1])).comp u hi).hasDerivWithinAt.congr_deriv ?_
  rw [show 1 - (1 - r * u) ^ 2 = r * u * (2 - r * u) by ring]; ring_nf

private lemma injOn_capChart {r : ℝ} (hr : r ∈ Ioc 0 2) : InjOn (capChart r) (Ioo 0 1) := by
  intro u₁ hu₁ u₂ hu₂ heq
  have hm : ∀ u ∈ Ioo (0 : ℝ) 1, 1 - r * u ∈ Icc (-1 : ℝ) 1 := fun u hu ↦
    ⟨by nlinarith [hr.1, hr.2, hu.1, hu.2], by nlinarith [hr.1, hu.1]⟩
  exact mul_left_cancel₀ hr.1.ne'
    (by linarith [strictAntiOn_arccos.injOn (hm _ hu₁) (hm _ hu₂) heq])

private lemma image_capChart_Ioo {φ : ℝ} (hφ : φ ∈ Ioc 0 Real.pi) :
    capChart (1 - cos φ) '' Ioo 0 1 = Ioo 0 φ := by
  let r := 1 - cos φ; have hr := one_sub_cos_mem_Ioc hφ; ext θ; constructor
  · rintro ⟨u, hu, rfl⟩
    have hm : 1 - r * u ∈ Icc (-1 : ℝ) 1 :=
      ⟨by nlinarith [hr.1, hr.2, hu.1, hu.2], by nlinarith [hr.1, hu.1]⟩
    have h := strictAntiOn_arccos ⟨neg_one_le_cos φ, cos_le_one φ⟩ hm (by nlinarith [hr.1, hu.2])
    rw [arccos_cos hφ.1.le hφ.2] at h
    exact ⟨by simpa only [capChart, arccos_one] using
      strictAntiOn_arccos hm ⟨by norm_num, le_rfl⟩ (by nlinarith [hr.1, hu.1]), h⟩
  · intro hθ; have hc2 := cos_sub_pos hθ.1.le hθ.2 hφ.2
    have hc1 : 0 < 1 - cos θ := by
      simpa only [cos_zero] using cos_sub_pos le_rfl hθ.1 (hθ.2.le.trans hφ.2)
    refine ⟨(1 - cos θ) / r, ⟨div_pos hc1 hr.1, (div_lt_one hr.1).mpr (by linarith)⟩, ?_⟩
    rw [capChart, mul_div_cancel₀ _ hr.1.ne', sub_sub_cancel,
      arccos_cos hθ.1.le (hθ.2.le.trans hφ.2)]

private lemma abs_deriv_capChart_smul (k : ℕ) (β : ℝ) {φ u : ℝ} (hφ : φ ∈ Ioc 0 Real.pi)
    (hu : u ∈ Ioo 0 1) (w : ℝ → ℝ) :
    let r := 1 - cos φ
    |r / sqrt (r * u * (2 - r * u))| • ((cos (capChart r u) - cos φ) ^ β *
      sin (capChart r u) ^ k * w (capChart r u)) = r ^ (β + ((k : ℝ) + 1) / 2) *
        (u ^ kExp k * (1 - u) ^ β * (2 - r * u) ^ kExp k * w (capChart r u)) := by
  intro r; have hr := one_sub_cos_mem_Ioc hφ; have hr0 := hr.1; have hu0 := hu.1
  have hu1 := sub_pos.mpr hu.2; have h2 : 0 < 2 - r * u := by nlinarith [hr.2, hu.2]
  let S := r * u * (2 - r * u); have hp : 0 < S := mul_pos (mul_pos hr0 hu0) h2
  have hcos : cos (capChart r u) = 1 - r * u :=
    cos_arccos (by nlinarith [hr.1, hr.2, hu.1, hu.2]) (by nlinarith [hr.1, hu.1])
  have hsin : sin (capChart r u) = sqrt S := by
    rw [capChart, sin_arccos, show 1 - (1 - r * u) ^ 2 = S by dsimp [S]; ring]
  rw [smul_eq_mul, abs_of_pos (div_pos hr0 (sqrt_pos.mpr hp)),
    show cos (capChart r u) - cos φ = r * (1 - u) by rw [hcos]; dsimp [r]; ring, hsin,
    mul_rpow hr0.le hu1.le, sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hp.le,
    show (1 : ℝ) / 2 * (k : ℝ) = (k : ℝ) / 2 by ring, div_eq_mul_inv, ← rpow_neg hp.le]
  trans (r * r ^ β) * (1 - u) ^ β * (S ^ (-(1 / 2 : ℝ)) * S ^ ((k : ℝ) / 2)) * w (capChart r u)
  · ring
  · rw [← rpow_add hp, show -(1 / 2 : ℝ) + (k : ℝ) / 2 = kExp k by dsimp [kExp]; ring]
    dsimp [S]; rw [mul_rpow (mul_pos hr0 hu0).le h2.le, mul_rpow hr0.le hu0.le]
    trans (r * r ^ β * r ^ kExp k) *
      (u ^ kExp k * (1 - u) ^ β * (2 - r * u) ^ kExp k * w (capChart r u))
    · ring
    · nth_rw 1 [← rpow_one r]; rw [← rpow_add hr0, ← rpow_add hr0]
      congr 2; dsimp [kExp]; ring

private lemma intervalIntegrable_capMoment (k : ℕ) {β φ : ℝ} (hβ : -1 < β)
    (hφ : φ ∈ Ioc 0 Real.pi) (hkr : φ < Real.pi ∨ 1 ≤ k) {w : ℝ → ℝ} (hw : Continuous w) :
    IntervalIntegrable (fun θ ↦ (cos θ - cos φ) ^ β * sin θ ^ k * w θ) volume 0 φ := by
  let r := 1 - cos φ; have hr := one_sub_cos_mem_Ioc hφ
  have hk : 0 < kExp k + 1 := by dsimp [kExp]; have := Nat.cast_nonneg (α := ℝ) k; linarith
  have hb : IntervalIntegrable (fun u ↦ u ^ kExp k * (1 - u) ^ β) volume 0 1 := by
    simpa only [add_sub_cancel_right] using TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow
      (a := kExp k + 1) (b := β + 1) hk (by linarith) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hwc : Continuous fun u ↦ w (capChart r u) := by
    dsimp [capChart]; exact hw.comp (by fun_prop)
  have hc : ContinuousOn (fun u ↦ (2 - r * u) ^ kExp k * w (capChart r u)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    refine (ContinuousOn.rpow_const (by fun_prop) fun u hu ↦ ?_).mul hwc.continuousOn
    rcases hkr with hlt | hk1
    · have h2 := cos_sub_pos hφ.1.le hlt le_rfl; rw [cos_pi] at h2
      exact Or.inl (by dsimp [r]; nlinarith [hr.1, hu.1, hu.2])
    · exact Or.inr (by dsimp [kExp]; have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1; linarith)
  have hu : IntegrableOn
      (fun u ↦ u ^ kExp k * (1 - u) ^ β * (2 - r * u) ^ kExp k * w (capChart r u)) (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      ((hb.mul_continuousOn hc).congr fun _ _ ↦ by ring_nf)
  have himg := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun _ h ↦ hasDerivWithinAt_capChart hr h) (injOn_capChart hr)
    (fun θ ↦ (cos θ - cos φ) ^ β * sin θ ^ k * w θ)).mpr
  rw [image_capChart_Ioo hφ] at himg
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hφ.1.le).mpr <| himg <|
    IntegrableOn.congr_fun (hu.const_mul (r ^ (β + ((k : ℝ) + 1) / 2)))
      (fun u h ↦ (abs_deriv_capChart_smul k β hφ h w).symm) measurableSet_Ioo

private lemma capMoment_eq_rescaled (k : ℕ) (β : ℝ) {φ : ℝ} (hφ : φ ∈ Ioc 0 Real.pi) (w : ℝ → ℝ) :
    ∫ θ in (0 : ℝ)..φ, (cos θ - cos φ) ^ β * sin θ ^ k * w θ =
      (1 - cos φ) ^ (β + ((k : ℝ) + 1) / 2) * ∫ u in Ioo (0 : ℝ) 1,
        u ^ kExp k * (1 - u) ^ β * (2 - (1 - cos φ) * u) ^ kExp k *
          w (arccos (1 - (1 - cos φ) * u)) := by
  have hr := one_sub_cos_mem_Ioc hφ
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun _ hu ↦ hasDerivWithinAt_capChart hr hu) (injOn_capChart hr)
    (fun θ ↦ (cos θ - cos φ) ^ β * sin θ ^ k * w θ)
  rwa [image_capChart_Ioo hφ, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hφ.1.le,
    setIntegral_congr_fun measurableSet_Ioo (fun u hu ↦ abs_deriv_capChart_smul k β hφ hu w),
    integral_const_mul] at h

private lemma capMoment_cos_eq_ibp {d : ℕ} (hd : 1 ≤ d) {β φ : ℝ} (hβ : 0 < β)
    (hφ : φ ∈ Ioc 0 Real.pi) :
    ∫ θ in (0 : ℝ)..φ, (cos θ - cos φ) ^ β * sin θ ^ (d - 1) * cos θ =
      (β / (d : ℝ)) * ∫ θ in (0 : ℝ)..φ, (cos θ - cos φ) ^ (β - 1) * sin θ ^ (d + 1) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let u : ℝ → ℝ := fun θ ↦ max (cos θ - cos φ) 0 ^ β
  let u' : ℝ → ℝ := fun θ ↦ -β * (cos θ - cos φ) ^ (β - 1) * sin θ
  let v : ℝ → ℝ := fun θ ↦ (1 / (d : ℝ)) * sin θ ^ d
  let v' : ℝ → ℝ := fun θ ↦ sin θ ^ (d - 1) * cos θ
  have hu_c : ContinuousOn u [[0, φ]] :=
    (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hβ.le).continuousOn
  have hu_d : ∀ θ ∈ Ioo (min 0 φ) (max 0 φ), HasDerivAt u (u' θ) θ := by
    rw [min_eq_left hφ.1.le, max_eq_right hφ.1.le]; intro θ hθ
    have hloc : u =ᶠ[𝓝 θ] fun x ↦ (cos x - cos φ) ^ β := by
      filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with x hx
      simp only [u, max_eq_left (cos_sub_pos hx.1.le hx.2 hφ.2).le]
    have hd1 : HasDerivAt (fun x ↦ cos x - cos φ) (-sin θ) θ := by
      simpa using (hasDerivAt_cos θ).sub_const (cos φ)
    exact ((hd1.rpow_const (Or.inl (cos_sub_pos hθ.1.le hθ.2 hφ.2).ne')).congr_deriv
      (by dsimp [u']; ring)).congr_of_eventuallyEq hloc
  have hv_d : ∀ θ ∈ Ioo (min 0 φ) (max 0 φ), HasDerivAt v (v' θ) θ := fun θ _ ↦
    (((hasDerivAt_pow d (sin θ)).comp θ (hasDerivAt_sin θ)).const_mul
      (1 / (d : ℝ))).congr_deriv (by dsimp [v']; field_simp [hd_ne])
  have hu'_i : IntervalIntegrable u' volume 0 φ :=
    (intervalIntegrable_capMoment 1 (β := β - 1) (by linarith) hφ (Or.inr le_rfl)
      (w := fun _ ↦ -β) continuous_const).congr fun θ _ ↦ by dsimp [u']; ring
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hu_c (by fun_prop)
    hu_d hv_d hu'_i ((by fun_prop : Continuous v').intervalIntegrable 0 φ)
  have hlhs : (∫ θ in (0 : ℝ)..φ, (cos θ - cos φ) ^ β * sin θ ^ (d - 1) * cos θ) =
      ∫ θ in (0 : ℝ)..φ, u θ * v' θ := intervalIntegral.integral_congr fun θ hθ ↦ by
    rw [uIcc_of_le hφ.1.le] at hθ; dsimp [u, v']
    have hc := antitoneOn_cos ⟨hθ.1, hθ.2.trans hφ.2⟩ ⟨hφ.1.le, hφ.2⟩ hθ.2
    rw [max_eq_left (sub_nonneg.mpr hc), mul_assoc]
  rw [hlhs, hibp, show u φ = 0 by simp [u, zero_rpow hβ.ne'],
    show v 0 = 0 by simp [v, zero_pow (by omega : d ≠ 0)], zero_mul, mul_zero, sub_zero, zero_sub,
    ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun θ _ ↦ by dsimp [u', v]; rw [pow_succ']; ring

/-- Integration-by-parts identity for $\bar{I}_1(\phi)$ when $d \ge 1$, $m > 1$, and
$\phi \in (0, \pi]$. -/
theorem csKernel1_eq_ibp {d : ℕ} (hd : 1 ≤ d) {m φ : ℝ} (hm : 1 < m) (hφ : φ ∈ Ioc 0 Real.pi) :
    csKernel1 d m φ = (1 / ((d : ℝ) * (m - 1))) *
      ∫ θ in (0 : ℝ)..φ, (cos θ - cos φ) ^ (1 / (m - 1) - 1) * sin θ ^ (d + 1) := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  rw [csKernel1_def, capMoment_cos_eq_ibp hd (one_div_pos.mpr hm1) hφ]; congr 1
  field_simp [hm1.ne']

/-- Second integration-by-parts identity for the differentiated cap moment when $1 < m < 2$,
$d \ge 1$, and $\phi \in (0, \pi]$. -/
theorem capMoment_cos_sub_one_eq_ibp {d : ℕ} (hd : 1 ≤ d) {m φ : ℝ} (hm1 : 1 < m) (hm2 : m < 2)
    (hφ : φ ∈ Ioc 0 Real.pi) :
    (∫ θ in (0 : ℝ)..φ, (cos θ - cos φ) ^ (1 / (m - 1) - 1) * sin θ ^ (d - 1) * cos θ) =
      ((2 - m) / ((d : ℝ) * (m - 1))) *
        ∫ θ in (0 : ℝ)..φ, (cos θ - cos φ) ^ (1 / (m - 1) - 2) * sin θ ^ (d + 1) := by
  have hm1' : 0 < m - 1 := sub_pos.mpr hm1
  have hβ : 0 < 1 / (m - 1) - 1 := by rw [sub_pos, lt_one_div (by norm_num) hm1']; linarith
  have h := capMoment_cos_eq_ibp hd hβ hφ
  rw [show 1 / (m - 1) - 1 - 1 = 1 / (m - 1) - 2 by ring] at h
  rw [h]; congr 1; field_simp [hm1'.ne']; ring_nf

private lemma capMoment_pos_of_pos_on (d : ℕ) {m φ : ℝ} (hm : 1 < m) (hφ : φ ∈ Ioc 0 Real.pi)
    {w : ℝ → ℝ} (hw : Continuous w) (hw_pos : ∀ θ ∈ Ioo 0 φ, 0 < w θ) :
    0 < ∫ θ in (0 : ℝ)..φ, (cos θ - cos φ) ^ (1 / (m - 1)) * sin θ ^ (d - 1) * w θ := by
  have hα : 0 ≤ 1 / (m - 1) := (one_div_pos.mpr (sub_pos.mpr hm)).le
  have hc : Continuous fun θ : ℝ ↦ (cos θ - cos φ) ^ (1 / (m - 1)) * sin θ ^ (d - 1) * w θ :=
    ((Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hα).mul (by fun_prop)).mul hw
  exact intervalIntegral.intervalIntegral_pos_of_pos_on (hc.intervalIntegrable 0 φ)
    (fun θ hθ ↦ mul_pos (mul_pos (rpow_pos_of_pos (cos_sub_pos hθ.1.le hθ.2 hφ.2) _)
      (pow_pos (sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans_le hφ.2)) _)) (hw_pos θ hθ)) hφ.1

private lemma csKernel1_sub_mul_csKernel0 (d : ℕ) {m : ℝ} (hm : 1 < m) (φ a : ℝ) :
    csKernel1 d m φ - a * csKernel0 d m φ =
      ∫ θ in (0 : ℝ)..φ, (cos θ - cos φ) ^ (1 / (m - 1)) * sin θ ^ (d - 1) * (cos θ - a) := by
  have hα : 0 ≤ 1 / (m - 1) := (one_div_pos.mpr (sub_pos.mpr hm)).le
  have hb : Continuous fun θ : ℝ ↦ (cos θ - cos φ) ^ (1 / (m - 1)) * sin θ ^ (d - 1) :=
    (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hα).mul (by fun_prop)
  rw [csKernel1_def, csKernel0_def, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub
      ((hb.fun_mul continuous_cos).intervalIntegrable 0 φ)
      ((hb.const_mul a).intervalIntegrable 0 φ)]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

private lemma csKernel1_lt_csKernel0 (d : ℕ) {m φ : ℝ} (hm : 1 < m) (hφ : φ ∈ Ioc 0 Real.pi) :
    csKernel1 d m φ < csKernel0 d m φ := by
  have hneg : csKernel0 d m φ - csKernel1 d m φ =
      ∫ θ in (0 : ℝ)..φ, (cos θ - cos φ) ^ (1 / (m - 1)) * sin θ ^ (d - 1) * (1 - cos θ) := by
    rw [show csKernel0 d m φ - csKernel1 d m φ = -(csKernel1 d m φ - 1 * csKernel0 d m φ) by ring,
      csKernel1_sub_mul_csKernel0 d hm φ 1, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  linarith [hneg, capMoment_pos_of_pos_on d hm hφ (w := fun θ ↦ 1 - cos θ) (by fun_prop)
    fun θ hθ ↦ by simpa only [cos_zero] using cos_sub_pos le_rfl hθ.1 (hθ.2.le.trans hφ.2)]

/-- Strict positivity of $\bar{I}_1(\phi)$ for $d \ge 1$, $m > 1$, and $\phi \in (0, \pi]$. -/
theorem csKernel1_pos {d : ℕ} (hd : 1 ≤ d) {m φ : ℝ} (hm : 1 < m) (hφ : φ ∈ Ioc 0 Real.pi) :
    0 < csKernel1 d m φ := by
  rw [csKernel1_eq_ibp hd hm hφ]
  have hm1 : 0 < m - 1 := sub_pos.mpr hm; have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hint : IntervalIntegrable
      (fun θ ↦ (cos θ - cos φ) ^ (1 / (m - 1) - 1) * sin θ ^ (d + 1)) volume 0 φ := by
    simpa only [mul_one] using intervalIntegrable_capMoment (d + 1)
      (by have := one_div_pos.mpr hm1; linarith) hφ (Or.inr (by omega))
      continuous_const (w := fun _ ↦ 1)
  exact mul_pos (by positivity) (intervalIntegral.intervalIntegral_pos_of_pos_on hint
    (fun θ hθ ↦ mul_pos (rpow_pos_of_pos (cos_sub_pos hθ.1.le hθ.2 hφ.2) _)
      (pow_pos (sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans_le hφ.2)) _)) hφ.1)

/-- Strict positivity of $\bar{I}_0(\phi)$ for $d \ge 1$, $m > 1$, and $\phi \in (0, \pi]$. -/
theorem csKernel0_pos {d : ℕ} (hd : 1 ≤ d) {m φ : ℝ} (hm : 1 < m) (hφ : φ ∈ Ioc 0 Real.pi) :
    0 < csKernel0 d m φ := (csKernel1_pos hd hm hφ).trans (csKernel1_lt_csKernel0 d hm hφ)

/-- Strict positivity of $F(\phi)$ for $d \ge 1$, $m > 1$, and $\phi \in (0, \pi]$. -/
theorem transitionF_pos {d : ℕ} (hd : 1 ≤ d) {m φ : ℝ} (hm : 1 < m) (hφ : φ ∈ Ioc 0 Real.pi) :
    0 < transitionF d m φ := by
  rw [transitionF_def]; have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hd0 := mul_pos (Nat.cast_pos.mpr hd) (unitBallVolume_pos d)
  exact mul_pos (mul_pos (mul_pos (div_pos hm1 (by linarith)) (rpow_pos_of_pos hd0 _))
    (csKernel1_pos hd hm hφ)) (rpow_pos_of_pos (csKernel0_pos hd hm hφ) _)

/-- Strict positivity of $\bar{h}(\phi)$ for $d \ge 1$, $m > 1$, and $\phi \in (0, \pi]$. -/
theorem csAuxH_pos {d : ℕ} (hd : 1 ≤ d) {m φ : ℝ} (hm : 1 < m) (hφ : φ ∈ Ioc 0 Real.pi) :
    0 < csAuxH d m φ := by
  rw [csAuxH_def]; have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hd0 := mul_pos (Nat.cast_pos.mpr hd) (unitBallVolume_pos d)
  exact mul_pos (div_pos (by linarith) (mul_pos (mul_pos two_pos (sq_pos_of_pos hm1))
    (rpow_pos_of_pos hd0 _)))
    (div_pos (csKernel1_pos hd hm hφ) (rpow_pos_of_pos (csKernel0_pos hd hm hφ) _))

/-! ### Endpoint values at $\phi = \pi$ -/

/-- At $\phi = \pi$, the cap moment $\bar{I}_0(\pi)$ equals $I_0(-1)$. -/
@[simp] theorem csKernel0_pi (d : ℕ) (m : ℝ) : csKernel0 d m Real.pi = fsKernel0 d m (-1) := by
  rw [csKernel0_def, fsKernel0_def, cos_pi]

/-- At $\phi = \pi$, the cap moment $\bar{I}_1(\pi)$ equals $I_1(-1)$. -/
@[simp] theorem csKernel1_pi (d : ℕ) (m : ℝ) : csKernel1 d m Real.pi = fsKernel1 d m (-1) := by
  rw [csKernel1_def, fsKernel1_def, cos_pi]

/-- At $\phi = \pi$, the cap center-of-mass ratio $s(\pi)$ equals the full-support ratio at $-1$. -/
@[simp] theorem csCenterRatio_pi (d : ℕ) (m : ℝ) :
    csCenterRatio d m Real.pi = fsCenterRatio d m (-1) := by
  rw [csCenterRatio_def, fsCenterRatio_def, csKernel0_pi, csKernel1_pi]

/-- At $\phi = \pi$, the cap transition function $F(\pi)$ equals $H(-1)$. -/
@[simp] theorem transitionF_pi (d : ℕ) (m : ℝ) :
    transitionF d m Real.pi = transitionH d m (-1) := by
  rw [transitionF_def, transitionH_def, csKernel0_pi, csKernel1_pi]

/-- At $\phi = \pi$, the cap energy weight $\bar{h}(\pi)$ equals $h(-1)$. -/
@[simp] theorem csAuxH_pi (d : ℕ) (m : ℝ) : csAuxH d m Real.pi = fsAuxH d m (-1) := by
  rw [csAuxH_def, fsAuxH_def, csKernel0_pi, csKernel1_pi]

/-! ### Continuity, parametric derivatives, and boundary limits -/

private lemma capMoment_eq_max_integral {α φ : ℝ} (hα : 0 < α) (hφ : φ ∈ Icc 0 Real.pi)
    {W : ℝ → ℝ} (hW : Continuous W) :
    (∫ θ in (0 : ℝ)..φ, (cos θ - cos φ) ^ α * W θ) =
      ∫ θ in (0 : ℝ)..Real.pi, max (cos θ - cos φ) 0 ^ α * W θ := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun θ ↦ max (cos θ - cos φ) 0 ^ α * W θ) volume a b :=
    fun a b ↦
      ((Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hα.le).mul hW).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 φ) (hi φ Real.pi)]
  have h1 : (∫ θ in (0 : ℝ)..φ, max (cos θ - cos φ) 0 ^ α * W θ) =
      ∫ θ in (0 : ℝ)..φ, (cos θ - cos φ) ^ α * W θ :=
    intervalIntegral.integral_congr fun θ hθ ↦ by
      rw [uIcc_of_le hφ.1] at hθ
      rw [max_eq_left (sub_nonneg.mpr (antitoneOn_cos ⟨hθ.1, hθ.2.trans hφ.2⟩ hφ hθ.2))]
  have h2 : (∫ θ in φ..Real.pi, max (cos θ - cos φ) 0 ^ α * W θ) = 0 := by
    rw [intervalIntegral.integral_congr fun θ hθ ↦ ?_, intervalIntegral.integral_zero]
    rw [uIcc_of_le hφ.2] at hθ
    rw [max_eq_right (sub_nonpos.mpr (antitoneOn_cos hφ ⟨hφ.1.trans hθ.1, hθ.2⟩ hθ.1)),
      zero_rpow hα.ne', zero_mul]
  rw [h1, h2, add_zero]

private lemma continuous_max_cap_integral {α : ℝ} (hα : 0 < α) {W : ℝ → ℝ} (hW : Continuous W) :
    Continuous fun φ : ℝ ↦ ∫ θ in (0 : ℝ)..Real.pi, max (cos θ - cos φ) 0 ^ α * W θ := by
  have hθc : ∀ φ : ℝ, Continuous fun θ ↦ max (cos θ - cos φ) 0 ^ α * W θ :=
    fun _ ↦ (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hα.le).mul hW
  refine intervalIntegral.continuous_of_dominated_interval (bound := fun θ ↦ (2 : ℝ) ^ α * ‖W θ‖)
    (fun φ ↦ (hθc φ).aestronglyMeasurable) (fun φ ↦ Eventually.of_forall fun θ _ ↦ ?_)
    ((continuous_const.mul hW.norm).intervalIntegrable 0 Real.pi)
    (Eventually.of_forall fun _ _ ↦
      (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hα.le).mul continuous_const)
  have hm0 : 0 ≤ max (cos θ - cos φ) 0 := le_max_right _ _
  have hm2 : max (cos θ - cos φ) 0 ≤ 2 := max_le (by linarith [cos_le_one θ, neg_one_le_cos φ])
    zero_le_two
  rw [norm_mul, Real.norm_of_nonneg (rpow_nonneg hm0 α)]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow hm0 hm2 hα.le) (norm_nonneg _)

private lemma continuousOn_csKernel0_Icc (d : ℕ) {m : ℝ} (hm : 1 < m) :
    ContinuousOn (csKernel0 d m) (Icc 0 Real.pi) := by
  have hα : 0 < 1 / (m - 1) := one_div_pos.mpr (sub_pos.mpr hm)
  exact (continuous_max_cap_integral hα (W := fun θ ↦ sin θ ^ (d - 1))
    (by fun_prop)).continuousOn.congr fun φ hφ ↦ by
    rw [csKernel0_def]; exact capMoment_eq_max_integral hα hφ (by fun_prop)

/-- Continuity of $\bar{I}_0(\phi)$ on $(0, \pi]$ for $m > 1$. -/
theorem continuousOn_csKernel0 (d : ℕ) {m : ℝ} (hm : 1 < m) :
    ContinuousOn (csKernel0 d m) (Ioc 0 Real.pi) :=
  (continuousOn_csKernel0_Icc d hm).mono Ioc_subset_Icc_self

/-- Continuity of $\bar{I}_1(\phi)$ on $(0, \pi]$ for $m > 1$. -/
theorem continuousOn_csKernel1 (d : ℕ) {m : ℝ} (hm : 1 < m) :
    ContinuousOn (csKernel1 d m) (Ioc 0 Real.pi) := by
  have hα : 0 < 1 / (m - 1) := one_div_pos.mpr (sub_pos.mpr hm)
  refine ((continuous_max_cap_integral hα (W := fun θ ↦ sin θ ^ (d - 1) * cos θ)
    (by fun_prop)).continuousOn.mono Ioc_subset_Icc_self).congr fun φ hφ ↦ ?_
  rw [csKernel1_def]; simpa only [mul_assoc] using capMoment_eq_max_integral hα ⟨hφ.1.le, hφ.2⟩
    (W := fun θ ↦ sin θ ^ (d - 1) * cos θ) (by fun_prop)

/-- Continuity of $s(\phi)$ on $(0, \pi]$ for $d \ge 1$ and $m > 1$. -/
theorem continuousOn_csCenterRatio {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 1 < m) :
    ContinuousOn (csCenterRatio d m) (Ioc 0 Real.pi) :=
  ((continuousOn_csKernel1 d hm).div (continuousOn_csKernel0 d hm)
    fun _ hφ ↦ (csKernel0_pos hd hm hφ).ne').congr fun φ _ ↦ csCenterRatio_def d m φ

/-- Continuity of $F(\phi)$ on $(0, \pi]$ for $d \ge 1$ and $m > 1$. -/
theorem continuousOn_transitionF {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 1 < m) :
    ContinuousOn (transitionF d m) (Ioc 0 Real.pi) := by
  set C := ((m - 1) / m) * ((d : ℝ) * unitBallVolume d) ^ (m - 1)
  have hr : ContinuousOn (fun φ ↦ csKernel0 d m φ ^ (m - 2)) (Ioc 0 Real.pi) :=
    (continuousOn_csKernel0 d hm).rpow_const fun _ hφ ↦ Or.inl (csKernel0_pos hd hm hφ).ne'
  exact (((continuousOn_const (c := C)).mul (continuousOn_csKernel1 d hm)).mul hr).congr
    fun φ _ ↦ transitionF_def d m φ

private lemma intervalIntegrable_sub_rpow_indicator {α : ℝ} (hα : 0 < α) (s a b : ℝ) :
    IntervalIntegrable (fun t ↦ (Iio s).indicator (fun t ↦ (s - t) ^ (α - 1)) t) volume a b := by
  have hb : IntervalIntegrable (fun t ↦ (s - t) ^ (α - 1)) volume (s - (s - a)) (s - (s - b)) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := s - a) (b := s - b) (r := α - 1)
      (by linarith)).comp_sub_left s
  rw [sub_sub_cancel, sub_sub_cancel] at hb
  exact ⟨hb.1.indicator measurableSet_Iio, hb.2.indicator measurableSet_Iio⟩

private lemma integral_neg_rpow_indicator {α : ℝ} (hα : 0 < α) (s a b : ℝ) :
    (∫ t in a..b, -α * (Iio s).indicator (fun t ↦ (s - t) ^ (α - 1)) t) =
      max (s - b) 0 ^ α - max (s - a) 0 ^ α := by
  let P : ℝ → ℝ := fun t ↦ max (s - t) 0 ^ α
  have hPc : ContinuousOn P (uIcc a b) :=
    (Continuous.rpow_const (by fun_prop : Continuous fun t : ℝ ↦ max (s - t) 0)
      fun _ ↦ Or.inr hα.le).continuousOn
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right hPc (fun t _ ↦ ?_)
    ((intervalIntegrable_sub_rpow_indicator hα s a b).const_mul (-α))
  rcases lt_or_ge t s with hts | hst
  · have hloc : P =ᶠ[𝓝 t] fun x ↦ (s - x) ^ α := by
      filter_upwards [Iio_mem_nhds hts] with x hx
      simp only [P, max_eq_left (sub_nonneg.mpr (le_of_lt hx))]
    have hd1 : HasDerivAt (fun x ↦ s - x) (-1) t := by simpa using (hasDerivAt_id t).const_sub s
    exact (((hd1.rpow_const (Or.inl (sub_pos.mpr hts).ne')).congr_deriv
      (by rw [indicator_of_mem hts]; ring)).congr_of_eventuallyEq hloc).hasDerivWithinAt
  · rw [indicator_of_notMem (not_lt.mpr hst), mul_zero]
    exact (hasDerivWithinAt_const t (Ioi t) (0 : ℝ)).congr
      (fun x hx ↦ by simp [P, max_eq_right (sub_nonpos.mpr (hst.trans (le_of_lt hx))), hα.ne'])
      (by simp [P, max_eq_right (sub_nonpos.mpr hst), hα.ne'])

private lemma continuousAt_deriv_cap_integral {α c₀ : ℝ} (hα : 0 < α) (hc₀ : c₀ ∈ Ioo (-1) 1)
    {W : ℝ → ℝ} (hW : Continuous W) :
    ContinuousAt (fun c ↦ ∫ θ in (0 : ℝ)..arccos c, (cos θ - c) ^ (α - 1) * W θ) c₀ := by
  let a := (c₀ - 1) / 2; let b := (c₀ + 1) / 2
  let B : ℝ → ℝ := fun u ↦ u ^ (-1 / 2 : ℝ) * (1 - u) ^ (α - 1)
  let G : ℝ × ℝ → ℝ := fun p ↦
    (2 - (1 - p.1) * p.2) ^ (-1 / 2 : ℝ) * W (arccos (1 - (1 - p.1) * p.2))
  have hGc : ContinuousOn G (Icc a b ×ˢ Icc 0 1) :=
    (ContinuousOn.rpow_const (by fun_prop) fun p hp ↦ Or.inl
      (by dsimp [a, b] at hp; nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2, hc₀.1, hc₀.2])).mul
      (hW.comp (by fun_prop)).continuousOn
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hGc
  have hBi : IntegrableOn B (Ioo (0 : ℝ) 1) := by
    have h : IntegrableOn (fun u : ℝ ↦ u ^ (1 / 2 - 1 : ℝ) * (1 - u) ^ (α - 1)) (Ioo (0 : ℝ) 1) :=
      TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨by positivity, hα⟩
    rwa [show (1 / 2 - 1 : ℝ) = (-1 / 2 : ℝ) by ring] at h
  have hloc : (fun c ↦ ∫ θ in (0 : ℝ)..arccos c, (cos θ - c) ^ (α - 1) * W θ) =ᶠ[𝓝 c₀]
      fun c ↦ (1 - c) ^ (α - 1 / 2) * ∫ u in Ioo (0 : ℝ) 1, B u * G (c, u) := by
    filter_upwards [Ioo_mem_nhds hc₀.1 hc₀.2] with c hc
    have hres := capMoment_eq_rescaled 0 (α - 1) ⟨arccos_pos.mpr hc.2, arccos_le_pi c⟩ W
    simp only [pow_zero, mul_one, cos_arccos hc.1.le hc.2.le, kExp, Nat.cast_zero, zero_sub,
      zero_add] at hres
    rw [hres, show α - 1 + 1 / 2 = α - 1 / 2 by ring]; congr 1
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by dsimp [B, G]; ring_nf
  have hc1 : ContinuousAt (fun c : ℝ ↦ (1 - c) ^ (α - 1 / 2)) c₀ :=
    (continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by simp; linarith [hc₀.2]))
  have hab : Ioo a b ∈ 𝓝 c₀ :=
    Ioo_mem_nhds (by dsimp [a]; linarith [hc₀.1]) (by dsimp [b]; linarith [hc₀.2])
  refine (hc1.mul (continuousAt_of_dominated (bound := fun u ↦ M * B u)
    ?_ ?_ (hBi.const_mul M) ?_)).congr_of_eventuallyEq hloc
  · filter_upwards [hab] with c hc
    have hGu : ContinuousOn (fun u ↦ G (c, u)) (Ioo 0 1) :=
      hGc.comp (by fun_prop : Continuous fun u : ℝ ↦ (c, u)).continuousOn
        fun u hu ↦ ⟨⟨hc.1.le, hc.2.le⟩, ⟨hu.1.le, hu.2.le⟩⟩
    exact hBi.1.mul (hGu.aestronglyMeasurable measurableSet_Ioo)
  · filter_upwards [hab] with c hc
    rw [ae_restrict_iff' measurableSet_Ioo]; refine Eventually.of_forall fun u hu ↦ ?_
    have hBp : 0 ≤ B u := mul_nonneg (rpow_nonneg hu.1.le _) (rpow_nonneg (sub_pos.mpr hu.2).le _)
    rw [norm_mul, Real.norm_of_nonneg hBp, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM (c, u) ⟨⟨hc.1.le, hc.2.le⟩, ⟨hu.1.le, hu.2.le⟩⟩) hBp
  · rw [ae_restrict_iff' measurableSet_Ioo]; refine Eventually.of_forall fun u hu ↦ ?_
    have h2 : 2 - (1 - c₀) * u ≠ 0 := by nlinarith [hc₀.1, hc₀.2, hu.1, hu.2]
    have hq : Continuous fun c : ℝ ↦ 2 - (1 - c) * u := by fun_prop
    exact continuousAt_const.mul ((hq.continuousAt.rpow_const (Or.inl h2)).mul
      (hW.comp (by fun_prop)).continuousAt)

private lemma hasDerivAt_max_cap_integral {α c₀ : ℝ} (hα : 0 < α) (hc₀ : c₀ ∈ Ioo (-1) 1)
    {W : ℝ → ℝ} (hW : Continuous W) :
    HasDerivAt (fun c ↦ ∫ θ in (0 : ℝ)..Real.pi, max (cos θ - c) 0 ^ α * W θ)
      (-α * ∫ θ in (0 : ℝ)..arccos c₀, (cos θ - c₀) ^ (α - 1) * W θ) c₀ := by
  let J : ℝ → ℝ := fun c ↦ ∫ θ in (0 : ℝ)..Real.pi, max (cos θ - c) 0 ^ α * W θ
  let g : ℝ → ℝ := fun c ↦ ∫ θ in (0 : ℝ)..arccos c, (cos θ - c) ^ (α - 1) * W θ
  let a := (-1 + c₀) / 2; have hac₀ : a < c₀ := by dsimp [a]; linarith [hc₀.1]
  have ha : a ∈ Ioo (-1) 1 := ⟨by dsimp [a]; linarith [hc₀.1], hac₀.trans hc₀.2⟩
  have hgc : ContinuousOn (fun t ↦ -α * g t) (Ioo (-1) 1) :=
    continuousOn_const.mul
      fun _ hc ↦ (continuousAt_deriv_cap_integral hα hc hW).continuousWithinAt
  have hprim : (fun c ↦ J a + ∫ t in a..c, -α * g t) =ᶠ[𝓝 c₀] J := by
    filter_upwards [Ioo_mem_nhds hac₀ hc₀.2] with b hb
    let k₀ : ℝ → ℝ → ℝ := fun θ t ↦ -α * (Iio (cos θ)).indicator (fun t ↦ (cos θ - t) ^ (α - 1)) t
    let K : ℝ → ℝ → ℝ := fun θ t ↦ k₀ θ t * W θ
    have hK_ind : Function.uncurry K = {p : ℝ × ℝ | p.2 < cos p.1}.indicator
        fun p ↦ -α * (cos p.1 - p.2) ^ (α - 1) * W p.1 := by
      ext ⟨θ, t⟩; by_cases h : t < cos θ <;> simp [Function.uncurry, K, k₀, h]
    have hKm : AEStronglyMeasurable (Function.uncurry K)
        ((volume.restrict (Ioc 0 Real.pi)).prod (volume.restrict (Ioc a b))) := by
      rw [hK_ind]
      exact (((measurable_const.mul (((continuous_cos.measurable.comp measurable_fst).sub
        measurable_snd).pow_const (α - 1))).mul
        (hW.measurable.comp measurable_fst)).aestronglyMeasurable).indicator
        (isOpen_lt continuous_snd (continuous_cos.comp continuous_fst)).measurableSet
    have hKi : Integrable (Function.uncurry K)
        ((volume.restrict (Ioc 0 Real.pi)).prod (volume.restrict (Ioc a b))) := by
      rw [integrable_prod_iff hKm]; refine ⟨Eventually.of_forall fun θ ↦
        ((intervalIntegrable_sub_rpow_indicator hα (cos θ) a b).1.const_mul (-α)).mul_const
          (W θ), ?_⟩
      have hne : ∀ θ : ℝ, (∫ t, ‖K θ t‖ ∂volume.restrict (Ioc a b)) =
          (max (cos θ - a) 0 ^ α - max (cos θ - b) 0 ^ α) * ‖W θ‖ := fun θ ↦ by
        have hpt : ∀ t : ℝ, ‖K θ t‖ = -k₀ θ t * ‖W θ‖ := fun t ↦ by
          by_cases ht : t < cos θ
          · simp only [K, k₀, ht, mem_Iio, indicator_of_mem, norm_mul, Real.norm_eq_abs, abs_neg,
              abs_of_pos hα, abs_of_nonneg (rpow_nonneg (sub_pos.mpr ht).le _)]; ring
          · simp [K, k₀, ht]
        simp_rw [hpt, integral_mul_const, integral_neg, k₀,
          ← intervalIntegral.integral_of_le hb.1.le, integral_neg_rpow_indicator hα (cos θ) a b]
        ring
      simp_rw [Function.uncurry_apply_pair, hne]
      exact (((Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hα.le).sub
        (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hα.le)).mul
        (continuous_norm.comp hW)).integrableOn_Ioc
    have hKθ : ∀ t ∈ Ioc a b, (∫ θ, K θ t ∂volume.restrict (Ioc 0 Real.pi)) = -α * g t := by
      intro t ht; have ht' : t ∈ Ioo (-1) 1 := ⟨ha.1.trans ht.1, ht.2.trans_lt hb.2⟩
      set φt := arccos t
      have hφt : φt ∈ Ioo 0 Real.pi := ⟨arccos_pos.mpr ht'.2, arccos_lt_pi.mpr ht'.1⟩
      have hc : EqOn (fun θ ↦ K θ t)
          ((Iio φt).indicator fun θ ↦ -α * ((cos θ - t) ^ (α - 1) * W θ)) (Ioc 0 Real.pi) :=
        fun θ hθ ↦ by
          have hiff : t < cos θ ↔ θ < φt := by
            rw [← cos_arccos ht'.1.le ht'.2.le]
            exact ⟨fun hlt ↦ lt_of_not_ge fun hge ↦ not_le_of_gt hlt
                (antitoneOn_cos ⟨hφt.1.le, hφt.2.le⟩ ⟨hθ.1.le, hθ.2⟩ hge),
              fun hlt ↦ strictAntiOn_cos ⟨hθ.1.le, hθ.2⟩ ⟨hφt.1.le, hφt.2.le⟩ hlt⟩
          by_cases hlt : θ < φt
          · simp only [K, k₀, hiff.mpr hlt, mem_Iio, hlt, indicator_of_mem]; ring
          · simp [K, k₀, mt hiff.mp hlt, hlt]
      rw [setIntegral_congr_fun measurableSet_Ioc hc, integral_indicator measurableSet_Iio,
        Measure.restrict_restrict measurableSet_Iio, show Iio φt ∩ Ioc 0 Real.pi = Ioo 0 φt by
          ext θ; simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
          exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.le.trans hφt.2.le⟩⟩,
        setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hφt.1.le,
        intervalIntegral.integral_const_mul]
    have hswap := integral_integral_swap hKi
    have hi : ∀ θ : ℝ, (∫ t, K θ t ∂volume.restrict (Ioc a b)) =
        max (cos θ - b) 0 ^ α * W θ - max (cos θ - a) 0 ^ α * W θ := fun θ ↦ by
      simp_rw [K, integral_mul_const, k₀, ← intervalIntegral.integral_of_le hb.1.le,
        integral_neg_rpow_indicator hα (cos θ) a b]; ring
    have hint_c : ∀ c : ℝ,
        IntervalIntegrable (fun θ ↦ max (cos θ - c) 0 ^ α * W θ) volume 0 Real.pi := fun c ↦
      ((Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hα.le).mul hW).intervalIntegrable
        0 Real.pi
    rw [setIntegral_congr_fun measurableSet_Ioc hKθ, ← intervalIntegral.integral_of_le hb.1.le]
      at hswap
    simp_rw [hi, ← intervalIntegral.integral_of_le Real.pi_pos.le] at hswap
    rw [intervalIntegral.integral_sub (hint_c b) (hint_c a)] at hswap
    change J a + (∫ t in a..b, -α * g t) = J b; linarith [hswap]
  have hi_ac : IntervalIntegrable (fun t ↦ -α * g t) volume a c₀ :=
    (hgc.mono (by rw [uIcc_of_le hac₀.le]; exact Icc_subset_Ioo ha.1 hc₀.2)).intervalIntegrable
  have hftc := intervalIntegral.integral_hasDerivAt_right hi_ac
    (hgc.stronglyMeasurableAtFilter isOpen_Ioo c₀ hc₀)
    (hgc.continuousAt (Ioo_mem_nhds hc₀.1 hc₀.2))
  exact (hftc.const_add (J a)).congr_of_eventuallyEq hprim.symm

private lemma hasDerivAt_capMoment {α φ : ℝ} (hα : 0 < α) (hφ : φ ∈ Ioo 0 Real.pi)
    {W : ℝ → ℝ} (hW : Continuous W) :
    HasDerivAt (fun x ↦ ∫ θ in (0 : ℝ)..x, (cos θ - cos x) ^ α * W θ)
      (α * sin φ * ∫ θ in (0 : ℝ)..φ, (cos θ - cos φ) ^ (α - 1) * W θ) φ := by
  have hloc : (fun x ↦ ∫ θ in (0 : ℝ)..x, (cos θ - cos x) ^ α * W θ) =ᶠ[𝓝 φ]
      fun x ↦ ∫ θ in (0 : ℝ)..Real.pi, max (cos θ - cos x) 0 ^ α * W θ := by
    filter_upwards [Ioo_mem_nhds hφ.1 hφ.2] with x hx
    exact capMoment_eq_max_integral hα ⟨hx.1.le, hx.2.le⟩ hW
  have hcomp := (hasDerivAt_max_cap_integral hα (cos_mem_Ioo hφ) hW).comp φ (hasDerivAt_cos φ)
  rw [arccos_cos hφ.1.le hφ.2.le] at hcomp
  exact (hcomp.congr_deriv (by ring)).congr_of_eventuallyEq hloc

/-- Derivative of $\bar{I}_0(\phi)$ for $m > 1$ and $\phi \in (0, \pi)$. -/
theorem hasDerivAt_csKernel0 (d : ℕ) {m φ : ℝ} (hm : 1 < m) (hφ : φ ∈ Ioo 0 Real.pi) :
    HasDerivAt (csKernel0 d m) ((sin φ / (m - 1)) *
      ∫ θ in (0 : ℝ)..φ, (cos θ - cos φ) ^ (1 / (m - 1) - 1) * sin θ ^ (d - 1)) φ := by
  have h := hasDerivAt_capMoment (one_div_pos.mpr (sub_pos.mpr hm)) hφ
    (W := fun θ ↦ sin θ ^ (d - 1)) (by fun_prop)
  exact (h.congr_deriv (by rw [one_div_mul_eq_div])).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ csKernel0_def d m x)

/-- Derivative of $\bar{I}_1(\phi)$ for $m > 1$ and $\phi \in (0, \pi)$. -/
theorem hasDerivAt_csKernel1 (d : ℕ) {m φ : ℝ} (hm : 1 < m) (hφ : φ ∈ Ioo 0 Real.pi) :
    HasDerivAt (csKernel1 d m) ((sin φ / (m - 1)) *
      ∫ θ in (0 : ℝ)..φ, (cos θ - cos φ) ^ (1 / (m - 1) - 1) * sin θ ^ (d - 1) * cos θ) φ := by
  have h := hasDerivAt_capMoment (one_div_pos.mpr (sub_pos.mpr hm)) hφ
    (W := fun θ ↦ sin θ ^ (d - 1) * cos θ) (by fun_prop)
  have h' : HasDerivAt (csKernel1 d m) _ φ := h.congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ by rw [csKernel1_def]; simp only [mul_assoc])
  exact h'.congr_deriv (by simp only [mul_assoc, one_div_mul_eq_div])

/-- Derivative of $F(\phi)$ for $d \ge 1$, $m > 1$, and $\phi \in (0, \pi)$. -/
theorem hasDerivAt_transitionF {d : ℕ} (hd : 1 ≤ d) {m φ : ℝ} (hm : 1 < m)
    (hφ : φ ∈ Ioo 0 Real.pi) :
    HasDerivAt (transitionF d m)
      (transitionF d m φ * ((sin φ / (m - 1)) *
        (((∫ θ in (0 : ℝ)..φ, (cos θ - cos φ) ^ (1 / (m - 1) - 1) * sin θ ^ (d - 1) * cos θ) /
            csKernel1 d m φ) + (m - 2) *
          ((∫ θ in (0 : ℝ)..φ, (cos θ - cos φ) ^ (1 / (m - 1) - 1) * sin θ ^ (d - 1)) /
            csKernel0 d m φ)))) φ := by
  have hφ' : φ ∈ Ioc 0 Real.pi := ⟨hφ.1, hφ.2.le⟩
  have h0 := csKernel0_pos hd hm hφ'; have h1 := csKernel1_pos hd hm hφ'
  set C := ((m - 1) / m) * ((d : ℝ) * unitBallVolume d) ^ (m - 1)
  have hprod : HasDerivAt (transitionF d m) _ φ :=
    (((hasDerivAt_csKernel1 d hm hφ).const_mul C).mul
      ((hasDerivAt_csKernel0 d hm hφ).rpow_const (p := m - 2)
        (Or.inl h0.ne'))).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by rw [transitionF_def]; rfl)
  refine hprod.congr_deriv ?_
  rw [transitionF_def, show m - 2 - 1 = m - 2 + (-1) by ring, rpow_add h0, rpow_neg_one]
  dsimp [C]; field_simp [h0.ne', h1.ne', (sub_pos.mpr hm).ne']

/-- Logarithmic derivative identity for $F(\phi)$ on $\phi \in (0, \pi)$ for $d \ge 1$ and
$m > 1$. -/
theorem deriv_transitionF_div_transitionF {d : ℕ} (hd : 1 ≤ d) {m φ : ℝ} (hm : 1 < m)
    (hφ : φ ∈ Ioo 0 Real.pi) :
    deriv (transitionF d m) φ / transitionF d m φ = (sin φ / (m - 1)) *
      (((∫ θ in (0 : ℝ)..φ, (cos θ - cos φ) ^ (1 / (m - 1) - 1) * sin θ ^ (d - 1) * cos θ) /
          csKernel1 d m φ) + (m - 2) *
        ((∫ θ in (0 : ℝ)..φ, (cos θ - cos φ) ^ (1 / (m - 1) - 1) * sin θ ^ (d - 1)) /
          csKernel0 d m φ)) := by
  rw [(hasDerivAt_transitionF hd hm hφ).deriv,
    mul_div_cancel_left₀ _ (transitionF_pos hd hm ⟨hφ.1, hφ.2.le⟩).ne']

/-! ### Korkine double-integral identity, $s(\phi)$ properties, and $F(\phi)$ monotonicity -/

private lemma cap_korkine_eq_and_pos (k : ℕ) {β φ : ℝ} (hβ : -1 < β) (hφ : φ ∈ Ioo 0 Real.pi)
    {f : ℝ → ℝ} (hf : StrictAntiOn f (Ioo 0 φ))
    (huf : IntegrableOn (fun θ ↦ (cos θ - cos φ) ^ β * sin θ ^ k * f θ) (Ioo 0 φ))
    (hufg : IntegrableOn (fun θ ↦ (cos θ - cos φ) ^ (β + 1) * sin θ ^ k * f θ) (Ioo 0 φ)) :
    let u := fun θ ↦ (cos θ - cos φ) ^ β * sin θ ^ k
    let s := Ioo (0 : ℝ) φ
    let H : ℝ × ℝ → ℝ := fun p ↦ u p.1 * u p.2 * (f p.1 - f p.2) * (cos p.1 - cos p.2)
    2 * ((∫ θ in (0 : ℝ)..φ, (cos θ - cos φ) ^ (β + 1) * sin θ ^ k * f θ) *
          (∫ θ in (0 : ℝ)..φ, u θ) -
        (∫ θ in (0 : ℝ)..φ, u θ * f θ) *
          (∫ θ in (0 : ℝ)..φ, (cos θ - cos φ) ^ (β + 1) * sin θ ^ k)) =
      (∫ p in s ×ˢ s, H p) ∧ 0 < ∫ p in s ×ˢ s, H p := by
  intro u s H; let g : ℝ → ℝ := fun θ ↦ cos θ - cos φ
  have hg : StrictAntiOn g s := fun x hx y hy hxy ↦ sub_lt_sub_right
    (strictAntiOn_cos ⟨hx.1.le, hx.2.le.trans hφ.2.le⟩ ⟨hy.1.le, hy.2.le.trans hφ.2.le⟩ hxy) _
  have hu : IntegrableOn u s := (intervalIntegrable_iff_integrableOn_Ioo_of_le hφ.1.le).mp <| by
    simpa only [mul_one] using intervalIntegrable_capMoment k hβ ⟨hφ.1, hφ.2.le⟩ (Or.inl hφ.2)
      continuous_const (w := fun _ ↦ 1)
  have eq_ug : EqOn (fun θ ↦ (cos θ - cos φ) ^ (β + 1) * sin θ ^ k) (fun θ ↦ u θ * g θ) s :=
    fun θ hθ ↦ by
      dsimp only; rw [rpow_add (cos_sub_pos hθ.1.le hθ.2 hφ.2.le), rpow_one]; dsimp [u, g]; ring
  have eq_ufg : EqOn (fun θ ↦ (cos θ - cos φ) ^ (β + 1) * sin θ ^ k * f θ)
      (fun θ ↦ u θ * f θ * g θ) s := fun θ hθ ↦ by
    dsimp only; rw [rpow_add (cos_sub_pos hθ.1.le hθ.2 hφ.2.le), rpow_one]; dsimp [u, g]; ring
  have hug : IntegrableOn (fun θ ↦ u θ * g θ) s :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hφ.1.le).mp <| by
      simpa only [mul_one] using intervalIntegrable_capMoment k (by linarith) ⟨hφ.1, hφ.2.le⟩
        (Or.inl hφ.2) continuous_const (w := fun _ ↦ 1)).congr_fun eq_ug measurableSet_Ioo
  have hufg' := hufg.congr_fun eq_ufg measurableSet_Ioo
  have hpm : ∀ {a b : ℝ → ℝ}, IntegrableOn a s → IntegrableOn b s →
      IntegrableOn (fun p : ℝ × ℝ ↦ a p.1 * b p.2) (s ×ˢ s) := fun ha hb ↦ by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]; exact ha.smul_prod hb
  have hpv : ∀ a b : ℝ → ℝ, (∫ x in s, a x) * (∫ x in s, b x) = ∫ p in s ×ˢ s, a p.1 * b p.2 :=
    fun a b ↦ by rw [Measure.volume_eq_prod, setIntegral_prod_mul]
  have hi1 := (hpm hufg' hu).add (hpm hu hufg'); have hi2 := (hpm huf hug).add (hpm hug huf)
  have hc : EqOn (fun p : ℝ × ℝ ↦
      (u p.1 * f p.1 * g p.1 * u p.2 + u p.1 * (u p.2 * f p.2 * g p.2)) -
        (u p.1 * f p.1 * (u p.2 * g p.2) + u p.1 * g p.1 * (u p.2 * f p.2))) H (s ×ˢ s) :=
    fun _ _ ↦ by dsimp [H, g]; ring
  have hss : MeasurableSet (s ×ˢ s) := measurableSet_Ioo.prod measurableSet_Ioo
  refine ⟨?_, ?_⟩
  · rw [to_Ioo hφ.1, to_Ioo hφ.1, to_Ioo hφ.1, to_Ioo hφ.1,
      setIntegral_congr_fun measurableSet_Ioo eq_ufg,
      setIntegral_congr_fun measurableSet_Ioo eq_ug,
      show ∀ p q r w : ℝ, 2 * (p * q - r * w) = (p * q + q * p) - (r * w + w * r)
        from fun _ _ _ _ ↦ by ring, hpv, hpv, hpv, hpv]
    have hs0 := integral_sub hi1 hi2; have ha1 := integral_add (hpm hufg' hu) (hpm hu hufg')
    have ha2 := integral_add (hpm huf hug) (hpm hug huf)
    dsimp only [Pi.add_apply, Pi.sub_apply] at hs0 ha1 ha2
    rw [← ha1, ← ha2, ← hs0]; exact setIntegral_congr_fun hss hc
  · have hu_pos : ∀ θ ∈ s, 0 < u θ := fun θ hθ ↦
      mul_pos (rpow_pos_of_pos (cos_sub_pos hθ.1.le hθ.2 hφ.2.le) _)
        (pow_pos (sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans hφ.2)) _)
    have hHp : ∀ p ∈ s ×ˢ s, p.1 ≠ p.2 → 0 < H p := fun p hp hne ↦ by
      have hfg : 0 < (f p.1 - f p.2) * (cos p.1 - cos p.2) := by
        have hgs : ∀ {x y}, x ∈ s → y ∈ s → x < y → cos y < cos x := fun hx hy hlt ↦ by
          simpa only [g, sub_lt_sub_iff_right] using hg hx hy hlt
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact mul_pos (sub_pos.mpr (hf hp.1 hp.2 hlt)) (sub_pos.mpr (hgs hp.1 hp.2 hlt))
        · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hf hp.2 hp.1 hgt))
            (sub_neg.mpr (hgs hp.2 hp.1 hgt))
      simpa only [H, mul_assoc] using mul_pos (mul_pos (hu_pos p.1 hp.1) (hu_pos p.2 hp.2)) hfg
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsub : Ioo 0 (φ / 2) ×ˢ Ioo (φ / 2) φ ⊆ Function.support H ∩ (s ×ˢ s) := fun p hp ↦
        have hp' : p ∈ s ×ˢ s :=
          ⟨⟨hp.1.1, hp.1.2.trans (by linarith [hφ.1])⟩,
           ⟨(by linarith [hφ.1] : 0 < φ / 2).trans hp.2.1, hp.2.2⟩⟩
        ⟨Function.mem_support.mpr (hHp p hp' (by linarith [hp.1.2, hp.2.1])).ne', hp'⟩
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_pos ((Measure.measure_Ioo_pos _).mpr (by linarith [hφ.1])).ne'
        ((Measure.measure_Ioo_pos _).mpr (by linarith [hφ.1])).ne'
    · rw [EventuallyLE, ae_restrict_iff' hss]; refine Eventually.of_forall fun p hp ↦ ?_
      by_cases hne : p.1 = p.2; · simp [H, hne]
      · exact (hHp p hp hne).le
    · exact (hi1.sub hi2).congr_fun hc hss

/-- Strict lower bound $\cos\phi < s(\phi)$ for $d \ge 1$, $m > 1$, and $\phi \in (0, \pi]$. -/
theorem cos_lt_csCenterRatio {d : ℕ} (hd : 1 ≤ d) {m φ : ℝ} (hm : 1 < m)
    (hφ : φ ∈ Ioc 0 Real.pi) : cos φ < csCenterRatio d m φ := by
  rw [csCenterRatio_def, lt_div_iff₀ (csKernel0_pos hd hm hφ), ← sub_pos,
    csKernel1_sub_mul_csKernel0 d hm]
  exact capMoment_pos_of_pos_on d hm hφ (by fun_prop) fun _ hθ ↦ cos_sub_pos hθ.1.le hθ.2 hφ.2

/-- For $d \ge 1$, $m > 1$, and $\phi \in (0, \pi]$, $s(\phi) \in (0, 1)$. -/
theorem csCenterRatio_mem_Ioo {d : ℕ} (hd : 1 ≤ d) {m φ : ℝ} (hm : 1 < m)
    (hφ : φ ∈ Ioc 0 Real.pi) : csCenterRatio d m φ ∈ Ioo 0 1 := by
  have h0 := csKernel0_pos hd hm hφ; rw [csCenterRatio_def]
  exact ⟨div_pos (csKernel1_pos hd hm hφ) h0,
    (div_lt_one h0).mpr (csKernel1_lt_csKernel0 d hm hφ)⟩

/-- As $\phi \to 0^+$, the cap center-of-mass ratio $s(\phi)$ converges to $1$ for $d \ge 1$ and
$m > 1$. -/
theorem tendsto_csCenterRatio_nhdsGT_zero {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 1 < m) :
    Tendsto (csCenterRatio d m) (𝓝[>] 0) (𝓝 1) := by
  have hcos : Tendsto cos (𝓝[>] 0) (𝓝 1) := by
    rw [← cos_zero]
    exact (continuous_cos.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hcos tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with φ hφ
  · exact (cos_lt_csCenterRatio hd hm ⟨hφ.1, hφ.2.le⟩).le
  · exact (csCenterRatio_mem_Ioo hd hm ⟨hφ.1, hφ.2.le⟩).2.le

/-- As $\phi \to 0^+$, the cap transition function $F(\phi)$ converges to $0$ for $d \ge 1$ and
$m > 1$. -/
theorem tendsto_transitionF_nhdsGT_zero {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 1 < m) :
    Tendsto (transitionF d m) (𝓝[>] 0) (𝓝 0) := by
  set C := ((m - 1) / m) * ((d : ℝ) * unitBallVolume d) ^ (m - 1); have hm1 := sub_pos.mpr hm
  have hc : Tendsto (csKernel0 d m) (𝓝[Icc 0 Real.pi] 0) (𝓝 (csKernel0 d m 0)) :=
    (continuousOn_csKernel0_Icc d hm).continuousWithinAt (left_mem_Icc.mpr Real.pi_pos.le)
  rw [show csKernel0 d m 0 = 0 by simp [csKernel0_def] ] at hc
  have h0_tend : Tendsto (csKernel0 d m) (𝓝[>] 0) (𝓝 0) := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT Real.pi_pos]
    exact hc.mono_left (nhdsWithin_mono 0 Ioo_subset_Icc_self)
  have h_eq : transitionF d m =ᶠ[𝓝[>] 0]
      fun φ ↦ C * csCenterRatio d m φ * csKernel0 d m φ ^ (m - 1) := by
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with φ hφ
    have h0 := csKernel0_pos hd hm ⟨hφ.1, hφ.2.le⟩
    rw [transitionF_def, csCenterRatio_def, show m - 1 = 1 + (m - 2) by ring, rpow_add h0,
      rpow_one]
    dsimp [C]; rw [show 1 + (m - 2) = m - 1 by ring]; field_simp [h0.ne']
  have hr := (continuousAt_rpow_const 0 (m - 1) (Or.inr hm1.le)).tendsto.comp h0_tend
  rw [zero_rpow hm1.ne'] at hr
  have hp := ((tendsto_const_nhds (x := C)).mul (tendsto_csCenterRatio_nhdsGT_zero hd hm)).mul hr
  rw [mul_one, mul_zero] at hp; exact hp.congr' h_eq.symm

/-- Strict negativity of $s'(\phi)$ on $\phi \in (0, \pi)$ for $d \ge 1$ and $m > 1$. -/
theorem deriv_csCenterRatio_neg {d : ℕ} (hd : 1 ≤ d) {m φ : ℝ} (hm : 1 < m)
    (hφ : φ ∈ Ioo 0 Real.pi) : deriv (csCenterRatio d m) φ < 0 := by
  have hφ' : φ ∈ Ioc 0 Real.pi := ⟨hφ.1, hφ.2.le⟩
  set I₀ := csKernel0 d m φ; set I₁ := csKernel1 d m φ
  have h0_pos : 0 < I₀ := csKernel0_pos hd hm hφ'; have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hsin_φ := sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
  have hβ : -1 < 1 / (m - 1) - 1 := by have := one_div_pos.mpr hm1; linarith
  have hi : ∀ γ : ℝ, -1 < γ →
      IntegrableOn (fun θ ↦ (cos θ - cos φ) ^ γ * sin θ ^ (d - 1) * cos θ) (Ioo 0 φ) :=
    fun _ hγ ↦ (intervalIntegrable_iff_integrableOn_Ioo_of_le hφ.1.le).mp
      (intervalIntegrable_capMoment (d - 1) hγ hφ' (Or.inl hφ.2) continuous_cos)
  obtain ⟨hK_eq, hpos⟩ := cap_korkine_eq_and_pos (d - 1) hβ hφ
    (strictAntiOn_cos.mono fun x hx ↦ ⟨hx.1.le, hx.2.le.trans hφ.2.le⟩) (hi _ hβ)
    (hi _ (by linarith))
  rw [sub_add_cancel] at hK_eq
  let u : ℝ → ℝ := fun θ ↦ (cos θ - cos φ) ^ (1 / (m - 1) - 1) * sin θ ^ (d - 1)
  set J₀ := ∫ θ in (0 : ℝ)..φ, u θ; set J₁ := ∫ θ in (0 : ℝ)..φ, u θ * cos θ
  have hdet : J₁ * I₀ - J₀ * I₁ < 0 := by
    rw [show I₀ = csKernel0 d m φ from rfl, show I₁ = csKernel1 d m φ from rfl,
      csKernel0_def, csKernel1_def]
    linarith [hK_eq, hpos]
  have hd_q : HasDerivAt (csCenterRatio d m) _ φ :=
    ((hasDerivAt_csKernel1 d hm hφ).div (hasDerivAt_csKernel0 d hm hφ)
      h0_pos.ne').congr_of_eventuallyEq (Eventually.of_forall fun x ↦ csCenterRatio_def d m x)
  rw [hd_q.deriv, show (sin φ / (m - 1) * J₁ * I₀ - I₁ * (sin φ / (m - 1) * J₀)) / I₀ ^ 2 =
    (sin φ / ((m - 1) * I₀ ^ 2)) * (J₁ * I₀ - J₀ * I₁) by field_simp [hm1.ne', h0_pos.ne'] ]
  exact mul_neg_of_pos_of_neg (by positivity) hdet

/-- The cap center-of-mass ratio $s(\phi)$ is strictly decreasing on $(0, \pi]$ for $d \ge 1$ and
$m > 1$. -/
theorem strictAntiOn_csCenterRatio {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 1 < m) :
    StrictAntiOn (csCenterRatio d m) (Ioc 0 Real.pi) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 Real.pi) (continuousOn_csCenterRatio hd hm) ?_
  rw [interior_Ioc]; exact fun φ hφ ↦ deriv_csCenterRatio_neg hd hm hφ

/-- Strict decreasing property of $\theta \mapsto \frac{\cos\theta - \cos\phi}{\sin^2\theta}$ on
$\theta \in (0, \pi)$ for every $\phi \in \mathbb{R}$. -/
theorem strictAntiOn_cos_sub_div_sin_sq (φ : ℝ) :
    StrictAntiOn (fun θ ↦ (cos θ - cos φ) / sin θ ^ 2) (Ioo 0 Real.pi) := by
  have hc : ContinuousOn (fun θ ↦ (cos θ - cos φ) / sin θ ^ 2) (Ioo 0 Real.pi) :=
    (ContinuousOn.sub continuous_cos.continuousOn continuousOn_const).div
      (continuous_sin.pow 2).continuousOn fun _ hθ ↦
      pow_ne_zero 2 (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 Real.pi) hc ?_
  rw [isOpen_Ioo.interior_eq]; intro θ hθ; have hsin := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hdn : HasDerivAt (fun x ↦ cos x - cos φ) (-sin θ) θ := by
    simpa using (hasDerivAt_cos θ).sub_const (cos φ)
  have hdd : HasDerivAt (fun x ↦ sin x ^ 2) (2 * sin θ * cos θ) θ :=
    ((hasDerivAt_pow 2 (sin θ)).comp θ (hasDerivAt_sin θ)).congr_deriv (by ring)
  have hdq : HasDerivAt (fun x ↦ (cos x - cos φ) / sin x ^ 2) _ θ :=
    hdn.div hdd (pow_ne_zero 2 hsin.ne')
  rw [hdq.deriv, show -sin θ * sin θ ^ 2 - (cos θ - cos φ) * (2 * sin θ * cos θ) =
      -sin θ * ((cos θ - cos φ) ^ 2 + sin φ ^ 2) by
      linear_combination -sin θ * sin_sq_add_cos_sq θ + sin θ * sin_sq_add_cos_sq φ]
  have hcθ := cos_mem_Ioo hθ
  have hprod : cos θ * cos φ < 1 := by
    rcases lt_trichotomy (cos φ) 0 with hn | hz | hp
    · exact lt_of_lt_of_le (by simpa using mul_lt_mul_of_neg_right hcθ.1 hn)
        (by linarith [neg_one_le_cos φ])
    · simp [hz]
    · exact lt_of_lt_of_le (by simpa using mul_lt_mul_of_pos_right hcθ.2 hp) (cos_le_one φ)
  have hps : 0 < (cos θ - cos φ) ^ 2 + sin φ ^ 2 := by
    rw [show (cos θ - cos φ) ^ 2 + sin φ ^ 2 = cos θ ^ 2 * sin φ ^ 2 + (1 - cos θ * cos φ) ^ 2 by
      linear_combination (1 - cos θ ^ 2) * sin_sq_add_cos_sq φ]
    nlinarith [sq_nonneg (cos θ * sin φ)]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hsin) hps) (by positivity)

private def subquadDoubleInt (d : ℕ) (m φ : ℝ) : ℝ :=
  ∫ p in Ioo (0 : ℝ) φ ×ˢ Ioo (0 : ℝ) φ,
    (cos p.1 - cos φ) ^ (1 / (m - 1) - 2) * (cos p.2 - cos φ) ^ (1 / (m - 1) - 2) *
      sin p.1 ^ (d - 1) * sin p.2 ^ (d - 1) * (cos p.2 - cos p.1) * sin p.1 ^ 2 *
      sin p.2 ^ 2 * ((cos p.2 - cos φ) / sin p.2 ^ 2 - (cos p.1 - cos φ) / sin p.1 ^ 2)

private lemma subquad_korkine_aux {d : ℕ} (hd : 1 ≤ d) {m φ : ℝ} (hm1 : 1 < m) (hm2 : m < 2)
    (hφ : φ ∈ Ioo 0 Real.pi) :
    2 * ((∫ θ in (0 : ℝ)..φ, (cos θ - cos φ) ^ (1 / (m - 1) - 2) * sin θ ^ (d + 1)) *
          (∫ θ in (0 : ℝ)..φ, (cos θ - cos φ) ^ (1 / (m - 1)) * sin θ ^ (d - 1)) -
        (∫ θ in (0 : ℝ)..φ, (cos θ - cos φ) ^ (1 / (m - 1) - 1) * sin θ ^ (d - 1)) *
          (∫ θ in (0 : ℝ)..φ, (cos θ - cos φ) ^ (1 / (m - 1) - 1) * sin θ ^ (d + 1))) =
      subquadDoubleInt d m φ ∧ 0 < subquadDoubleInt d m φ := by
  let γ := 1 / (m - 1) - 2; have hm1' : 0 < m - 1 := sub_pos.mpr hm1
  have hγ : -1 < γ := by
    have : 1 < 1 / (m - 1) := by rw [lt_one_div (by norm_num) hm1']; linarith
    dsimp [γ]; linarith
  let s := Ioo (0 : ℝ) φ; let f : ℝ → ℝ := fun θ ↦ (cos θ - cos φ) / sin θ ^ 2
  have hdp : ∀ x : ℝ, x ^ (d + 1) = x ^ (d - 1) * x ^ 2 := fun x ↦ by
    rw [← pow_add, show d - 1 + 2 = d + 1 by omega]
  have eq_f : ∀ δ : ℝ, EqOn (fun θ ↦ (cos θ - cos φ) ^ (δ + 1) * sin θ ^ (d - 1))
      (fun θ ↦ (cos θ - cos φ) ^ δ * sin θ ^ (d + 1) * f θ) s := fun δ θ hθ ↦ by
    have hs := (sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans hφ.2)).ne'
    dsimp only [f]; rw [rpow_add (cos_sub_pos hθ.1.le hθ.2 hφ.2.le), rpow_one, hdp]
    field_simp [hs]
  have his : ∀ δ : ℝ, -1 < δ → IntegrableOn
      (fun θ ↦ (cos θ - cos φ) ^ δ * sin θ ^ (d + 1) * f θ) s := fun δ hδ ↦
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hφ.1.le).mp <| by
      simpa only [mul_one] using intervalIntegrable_capMoment (d - 1) (by linarith) ⟨hφ.1, hφ.2.le⟩
        (Or.inl hφ.2) continuous_const (w := fun _ ↦ 1)).congr_fun (eq_f δ) measurableSet_Ioo
  obtain ⟨hKe, hJp⟩ := cap_korkine_eq_and_pos (d + 1) hγ hφ
    ((strictAntiOn_cos_sub_div_sin_sq φ).mono fun x hx ↦ ⟨hx.1, hx.2.trans hφ.2⟩)
    (his γ hγ) (his (γ + 1) (by linarith))
  have hJ_eq : (∫ p in s ×ˢ s, ((cos p.1 - cos φ) ^ γ * sin p.1 ^ (d + 1)) *
      ((cos p.2 - cos φ) ^ γ * sin p.2 ^ (d + 1)) * (f p.1 - f p.2) * (cos p.1 - cos p.2)) =
      subquadDoubleInt d m φ :=
    setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p _ ↦ by
      simp only [f, γ, hdp (sin p.1), hdp (sin p.2)]; ring
  refine ⟨?_, hJ_eq ▸ hJp⟩
  have hi1 : (∫ θ in (0 : ℝ)..φ, (cos θ - cos φ) ^ (γ + 1) * sin θ ^ (d + 1) * f θ) =
      ∫ θ in (0 : ℝ)..φ, (cos θ - cos φ) ^ (1 / (m - 1)) * sin θ ^ (d - 1) := by
    rw [to_Ioo hφ.1, to_Ioo hφ.1, ← setIntegral_congr_fun measurableSet_Ioo (eq_f (γ + 1))]
    congr 1; ext θ; rw [show γ + 1 + 1 = 1 / (m - 1) by dsimp [γ]; ring]
  have hi2 : (∫ θ in (0 : ℝ)..φ, (cos θ - cos φ) ^ γ * sin θ ^ (d + 1) * f θ) =
      ∫ θ in (0 : ℝ)..φ, (cos θ - cos φ) ^ (1 / (m - 1) - 1) * sin θ ^ (d - 1) := by
    rw [to_Ioo hφ.1, to_Ioo hφ.1, ← setIntegral_congr_fun measurableSet_Ioo (eq_f γ)]
    congr 1; ext θ; rw [show γ + 1 = 1 / (m - 1) - 1 by dsimp [γ]; ring]
  rw [hi1, hi2, show γ + 1 = 1 / (m - 1) - 1 by dsimp [γ]; ring] at hKe
  rw [← hJ_eq, ← hKe]; dsimp [γ]; ring

/-- Symmetrized Fubini double-integral identity for the subquadratic cap-moment determinant on
$\phi \in (0, \pi)$ when $d \ge 1$ and $1 < m < 2$. -/
theorem capMoment_det_two_mul_eq_double_integral {d : ℕ} (hd : 1 ≤ d) {m φ : ℝ}
    (hm1 : 1 < m) (hm2 : m < 2) (hφ : φ ∈ Ioo 0 Real.pi) :
    2 * ((∫ θ in (0 : ℝ)..φ, (cos θ - cos φ) ^ (1 / (m - 1) - 2) * sin θ ^ (d + 1)) *
          (∫ θ in (0 : ℝ)..φ, (cos θ - cos φ) ^ (1 / (m - 1)) * sin θ ^ (d - 1)) -
        (∫ θ in (0 : ℝ)..φ, (cos θ - cos φ) ^ (1 / (m - 1) - 1) * sin θ ^ (d - 1)) *
          (∫ θ in (0 : ℝ)..φ, (cos θ - cos φ) ^ (1 / (m - 1) - 1) * sin θ ^ (d + 1))) =
      ∫ p in Ioo (0 : ℝ) φ ×ˢ Ioo (0 : ℝ) φ,
        (cos p.1 - cos φ) ^ (1 / (m - 1) - 2) * (cos p.2 - cos φ) ^ (1 / (m - 1) - 2) *
          sin p.1 ^ (d - 1) * sin p.2 ^ (d - 1) * (cos p.2 - cos p.1) * sin p.1 ^ 2 *
          sin p.2 ^ 2 * ((cos p.2 - cos φ) / sin p.2 ^ 2 - (cos p.1 - cos φ) / sin p.1 ^ 2) :=
  (subquad_korkine_aux hd hm1 hm2 hφ).1

/-- Strict positivity of $F'(\phi)$ on $\phi \in (0, \pi)$ for $d \ge 1$ and $1 < m < 2$. -/
theorem deriv_transitionF_pos {d : ℕ} (hd : 1 ≤ d) {m φ : ℝ} (hm1 : 1 < m) (hm2 : m < 2)
    (hφ : φ ∈ Ioo 0 Real.pi) : 0 < deriv (transitionF d m) φ := by
  have hφ' : φ ∈ Ioc 0 Real.pi := ⟨hφ.1, hφ.2.le⟩
  set I₀ := csKernel0 d m φ; set I₁ := csKernel1 d m φ
  have h0_pos : 0 < I₀ := csKernel0_pos hd hm1 hφ'
  have h1_pos : 0 < I₁ := csKernel1_pos hd hm1 hφ'
  have hF_pos := transitionF_pos hd hm1 hφ'; have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hm1' : 0 < m - 1 := sub_pos.mpr hm1; have hm2' : 0 < 2 - m := sub_pos.mpr hm2
  obtain ⟨hKe, hJp⟩ := subquad_korkine_aux hd hm1 hm2 hφ
  set K₂ := ∫ θ in (0 : ℝ)..φ, (cos θ - cos φ) ^ (1 / (m - 1) - 2) * sin θ ^ (d + 1)
  set K₁ := ∫ θ in (0 : ℝ)..φ, (cos θ - cos φ) ^ (1 / (m - 1) - 1) * sin θ ^ (d + 1)
  set J₀ := ∫ θ in (0 : ℝ)..φ, (cos θ - cos φ) ^ (1 / (m - 1) - 1) * sin θ ^ (d - 1)
  have hdet : 0 < K₂ * I₀ - J₀ * K₁ := by
    rw [show I₀ = csKernel0 d m φ from rfl, csKernel0_def]; linarith [hKe, hJp]
  rw [(hasDerivAt_transitionF hd hm1 hφ).deriv, capMoment_cos_sub_one_eq_ibp hd hm1 hm2 hφ']
  have hK₁ : K₁ = (d : ℝ) * (m - 1) * I₁ := by
    rw [show I₁ = (1 / ((d : ℝ) * (m - 1))) * K₁ from csKernel1_eq_ibp hd hm1 hφ']
    field_simp [hd0.ne', hm1'.ne']
  rw [show (2 - m) / ((d : ℝ) * (m - 1)) * K₂ / I₁ + (m - 2) * (J₀ / I₀) =
    ((2 - m) / ((d : ℝ) * (m - 1) * I₁ * I₀)) * (K₂ * I₀ - J₀ * K₁) by
    rw [hK₁]; field_simp [hd0.ne', hm1'.ne', h1_pos.ne', h0_pos.ne']; ring]
  exact mul_pos hF_pos (mul_pos (div_pos (sin_pos_of_pos_of_lt_pi hφ.1 hφ.2) hm1')
    (mul_pos (by positivity) hdet))

/-- The cap transition function $F(\phi)$ is strictly increasing on $(0, \pi]$ for $d \ge 1$ and
$1 < m < 2$. -/
theorem strictMonoOn_transitionF {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm1 : 1 < m) (hm2 : m < 2) :
    StrictMonoOn (transitionF d m) (Ioc 0 Real.pi) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 Real.pi) (continuousOn_transitionF hd hm1) ?_
  rw [interior_Ioc]; exact fun φ hφ ↦ deriv_transitionF_pos hd hm1 hm2 hφ

/-! ### Cap energy-comparison differential identity -/

/-- Algebraic decomposition
$\bar{g}_1(\phi) = (m - 2)\bar{I}_1(\phi) + 2\cos\phi\,\bar{I}_0(\phi)$ for $m > 1$ and
$\phi \in (0, \pi]$. -/
theorem csG1_eq {d : ℕ} {m φ : ℝ} (hm : 1 < m) (hφ : φ ∈ Ioc 0 Real.pi) :
    csG1 d m φ = (m - 2) * csKernel1 d m φ + 2 * cos φ * csKernel0 d m φ := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hsplit : (∫ θ in (0 : ℝ)..φ, (cos θ - cos φ) ^ (m / (m - 1)) * sin θ ^ (d - 1)) =
      csKernel1 d m φ - cos φ * csKernel0 d m φ := by
    rw [csKernel1_sub_mul_csKernel0 d hm φ (cos φ)]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le hφ.1.le] at hθ
    have hle := sub_nonneg.mpr (antitoneOn_cos ⟨hθ.1, hθ.2.trans hφ.2⟩ ⟨hφ.1.le, hφ.2⟩ hθ.2)
    rw [show m / (m - 1) = 1 / (m - 1) + 1 by field_simp [hm1.ne']; ring,
      rpow_add_one' hle (by positivity)]; ring
  rw [csG1_def, hsplit]; ring

/-- Differential identity $(\bar{g}_1\bar{g}_2)'(\phi) = \bar{h}(\phi)\left(-(m - 1)
\frac{F'(\phi)}{F(\phi)}\right)$ for $d \ge 1$, $m > 1$, and $\phi \in (0, \pi)$. -/
theorem hasDerivAt_csG1_mul_csG2 {d : ℕ} (hd : 1 ≤ d) {m φ : ℝ} (hm : 1 < m)
    (hφ : φ ∈ Ioo 0 Real.pi) :
    HasDerivAt (fun x ↦ csG1 d m x * csG2 d m x)
      (csAuxH d m φ * (-(m - 1) * (deriv (transitionF d m) φ / transitionF d m φ))) φ := by
  have hφ' : φ ∈ Ioc 0 Real.pi := ⟨hφ.1, hφ.2.le⟩
  have hm1 : 0 < m - 1 := sub_pos.mpr hm; have hm0 : 0 < m := by linarith
  have h0_pos := csKernel0_pos hd hm hφ'; have h1_pos := csKernel1_pos hd hm hφ'
  have hd_a := mul_pos (Nat.cast_pos.mpr hd) (unitBallVolume_pos d)
  set K := 1 / (2 * (m - 1) * ((d : ℝ) * unitBallVolume d) ^ (m - 1))
  set J₀ := ∫ θ in (0 : ℝ)..φ, (cos θ - cos φ) ^ (1 / (m - 1) - 1) * sin θ ^ (d - 1)
  set J₁ := ∫ θ in (0 : ℝ)..φ, (cos θ - cos φ) ^ (1 / (m - 1) - 1) * sin θ ^ (d - 1) * cos θ
  have hd0 : HasDerivAt (csKernel0 d m) (sin φ / (m - 1) * J₀) φ := hasDerivAt_csKernel0 d hm hφ
  have hd1 : HasDerivAt (csKernel1 d m) (sin φ / (m - 1) * J₁) φ := hasDerivAt_csKernel1 d hm hφ
  have hdg1 : HasDerivAt (csG1 d m) _ φ :=
    ((hd1.const_mul (m - 2)).add (((hasDerivAt_cos φ).const_mul 2).mul hd0)).congr_of_eventuallyEq
      <| by filter_upwards [Ioo_mem_nhds hφ.1 hφ.2] with x hx; exact csG1_eq hm ⟨hx.1, hx.2.le⟩
  have hdg2 : HasDerivAt (csG2 d m) _ φ :=
    ((hd0.rpow_const (p := -m) (Or.inl h0_pos.ne')).const_mul K).congr_of_eventuallyEq <| by
      filter_upwards [Ioo_mem_nhds hφ.1 hφ.2] with x hx
      have hx0 := csKernel0_pos hd hm ⟨hx.1, hx.2.le⟩; rw [csG2_def, rpow_neg hx0.le]; dsimp [K]
      field_simp [hm1.ne', (rpow_pos_of_pos hd_a (m - 1)).ne', (rpow_pos_of_pos hx0 m).ne']
  have hβ : -1 < 1 / (m - 1) - 1 := by have := one_div_pos.mpr hm1; linarith
  have hwi : IntervalIntegrable
      (fun θ ↦ (cos θ - cos φ) ^ (1 / (m - 1) - 1) * sin θ ^ (d - 1)) volume 0 φ := by
    simpa only [mul_one] using intervalIntegrable_capMoment (d - 1) hβ hφ' (Or.inl hφ.2)
      continuous_const (w := fun _ ↦ 1)
  have hwci := intervalIntegrable_capMoment (d - 1) hβ hφ' (Or.inl hφ.2) continuous_cos
  have hI₀_rel : csKernel0 d m φ = J₁ - cos φ * J₀ := by
    rw [csKernel0_def, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hwci (hwi.const_mul _), to_Ioo hφ.1, to_Ioo hφ.1]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    rw [show (1 / (m - 1) : ℝ) = (1 / (m - 1) - 1) + 1 by ring,
      rpow_add (cos_sub_pos hθ.1.le hθ.2 hφ.2.le), rpow_one]
    ring_nf
  refine (hdg1.mul hdg2).congr_deriv ?_
  have hdf := deriv_transitionF_div_transitionF hd hm hφ
  change deriv (transitionF d m) φ / transitionF d m φ =
    (sin φ / (m - 1)) * (J₁ / csKernel1 d m φ + (m - 2) * (J₀ / csKernel0 d m φ)) at hdf
  rw [hdf, csG1_eq hm hφ', csG2_def, csAuxH_def,
    show -m - 1 = -(m + 1) by ring, rpow_neg h0_pos.le, rpow_add_one h0_pos.ne']; dsimp [K]
  generalize (J₀ : ℝ) = j₀, (J₁ : ℝ) = j₁ at hI₀_rel ⊢
  field_simp [hm1.ne', hm0.ne', (rpow_pos_of_pos hd_a (m - 1)).ne',
    (rpow_pos_of_pos h0_pos m).ne', h0_pos.ne', h1_pos.ne']
  linear_combination -2 * (m - 1) * sin φ * csKernel0 d m φ * hI₀_rel

/-- Opposite-sign relation $(\bar{g}_1\bar{g}_2)'(\phi) \cdot F'(\phi) < 0$ at any
$\phi \in (0, \pi)$ where $F'(\phi) \ne 0$, for $d \ge 1$ and $m > 1$. -/
theorem deriv_csG1_mul_csG2_mul_deriv_transitionF_neg {d : ℕ} (hd : 1 ≤ d) {m φ : ℝ} (hm : 1 < m)
    (hφ : φ ∈ Ioo 0 Real.pi) (hF' : deriv (transitionF d m) φ ≠ 0) :
    deriv (fun x ↦ csG1 d m x * csG2 d m x) φ * deriv (transitionF d m) φ < 0 := by
  have hφ' : φ ∈ Ioc 0 Real.pi := ⟨hφ.1, hφ.2.le⟩; set dF := deriv (transitionF d m) φ
  have hm1 : 0 < m - 1 := sub_pos.mpr hm; have hh_pos := csAuxH_pos hd hm hφ'
  have hF_pos := transitionF_pos hd hm hφ'; have hsq : 0 < dF ^ 2 := sq_pos_of_ne_zero hF'
  rw [(hasDerivAt_csG1_mul_csG2 hd hm hφ).deriv, show csAuxH d m φ *
    (-(m - 1) * (dF / transitionF d m φ)) * dF =
    -(csAuxH d m φ * (m - 1) / transitionF d m φ * dF ^ 2) by ring]
  exact neg_lt_zero.mpr (by positivity)

/-- In the subquadratic regime $1 < m < 2$ ($d \ge 1$), the cap energy product
$\bar{g}_1(\phi)\bar{g}_2(\phi)$ is strictly decreasing on $(0, \pi]$. -/
theorem strictAntiOn_csG1_mul_csG2 {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm1 : 1 < m) (hm2 : m < 2) :
    StrictAntiOn (fun φ ↦ csG1 d m φ * csG2 d m φ) (Ioc 0 Real.pi) := by
  have hcg1 : ContinuousOn (csG1 d m) (Ioc 0 Real.pi) :=
    ((continuousOn_const.mul (continuousOn_csKernel1 d hm1)).add
      ((continuousOn_const.mul continuous_cos.continuousOn).mul
        (continuousOn_csKernel0 d hm1))).congr fun φ hφ ↦ csG1_eq hm1 hφ
  set D := 2 * (m - 1) * ((d : ℝ) * unitBallVolume d) ^ (m - 1)
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (sub_pos.mpr hm1).ne')
    (rpow_pos_of_pos (mul_pos (Nat.cast_pos.mpr hd) (unitBallVolume_pos d)) _).ne'
  have hcg2 : ContinuousOn (csG2 d m) (Ioc 0 Real.pi) :=
    (continuousOn_const.div ((continuousOn_const (c := D)).mul
      ((continuousOn_csKernel0 d hm1).rpow_const fun _ hφ ↦ Or.inl (csKernel0_pos hd hm1 hφ).ne'))
      fun _ hφ ↦ mul_ne_zero hD (rpow_pos_of_pos (csKernel0_pos hd hm1 hφ) _).ne').congr
      fun φ _ ↦ csG2_def d m φ
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 Real.pi) (hcg1.mul hcg2) ?_
  rw [interior_Ioc]; intro φ hφ; have hFp := deriv_transitionF_pos hd hm1 hm2 hφ
  nlinarith [deriv_csG1_mul_csG2_mul_deriv_transitionF_neg hd hm1 hφ hFp.ne']

end Papers.arxiv_2509_23227

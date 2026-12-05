module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josselin Garnier, Laure Giovangigli,
   Quentin Goepfert, Pierre Millien, "Probing the speckle to estimate the effective speed of
   sound, a first step towards quantitative ultrasound imaging", arXiv:2505.07566,
   https://arxiv.org/abs/2505.07566. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.HelmholtzGreen
public import PaperLib.Probability.Moments.SpatialMixing
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2505_07566.Defs
public import Papers.arxiv_2505_07566.SpeckleImaging

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import Papers.arxiv_2505_07566.FocalSpots
import Papers.arxiv_2505_07566.PoissonMedium
import Papers.arxiv_2505_07566.SpeckleVarianceEstimator
import Papers.arxiv_2505_07566.StationaryMedium

/-!
# Speckle Variance Refutation (`arXiv:2505.07566`)

Formalizes the exact refutation of literal unnormalized speckle variance maximization
(`prop:esgtimatorvariance`, `L965--970`) on the stationary spatially $\alpha$-mixing
Poisson--Boolean medium in the §2.5 asymptotic regime $c^\star / \omega_c < \ell < \mathrm{diam}(D)$
under standard Lean axioms, together with shared analytic helpers reused by
`PracticalRecoveryRefutation` for Section 4.5.2.

## Main declarations

* `not_prop_esgtimatorvariance_exact`: exact refutation of unnormalized `imagingFunctional3D`
  second-moment maximization (`prop:esgtimatorvariance`, `L965--970`) on the stationary
  $\alpha$-mixing Poisson--Boolean medium under all §2.1--2.5 standing hypotheses.
-/

public section
noncomputable section

namespace Papers.arxiv_2505_07566

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set
open scoped ComplexConjugate ENNReal RealInnerProductSpace Topology

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "cexp" => Complex.exp
local notation "cI" => Complex.I
local notation "hg3" => HelmholtzPDE.helmholtzGreen3D
local notation "psf3" => pointSpreadFunction3D

/-! ### Private Geometric, Analytic, and Integral Helpers -/

private lemma integrableOn_Icc_sq (a b : ℝ) : IntegrableOn (fun w : ℝ ↦ w ^ 2) (Icc a b) :=
  (continuous_pow 2).continuousOn.integrableOn_Icc

private lemma setIntegral_Icc_sq_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    0 < ∫ w in Icc a b, w ^ 2 := by
  have hle : a ^ 2 * volume.real (Icc a b) ≤ ∫ w in Icc a b, w ^ 2 := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne))
      (integrableOn_Icc_sq a b) measurableSet_Icc fun w hw ↦ ?_
    exact pow_le_pow_left₀ ha.le hw.1 2
  have hvol : 0 < volume.real (Icc a b) := by
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    linarith
  linarith [mul_pos (sq_pos_of_pos ha) hvol]

private lemma measurableSet_probeCube2 (ℓ : ℝ) : MeasurableSet (probeCube 2 ℓ) :=
  (show probeCube 2 ℓ = ⋂ i : Fin 2, (fun u : E2 ↦ u i) ⁻¹' Icc (-ℓ) ℓ by ext u; simp) ▸
    (isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)).measurableSet

private lemma measure_probeCube2_lt_top (ℓ : ℝ) : volume (probeCube 2 ℓ) < ⊤ :=
  (isBounded_piIcc (d := 2) (a := -ℓ) (b := ℓ)
    fun _ h i ↦ (mem_probeCube_iff.mp h) i).measure_lt_top

private lemma axial_probe_dist_ge {y : E3} {ℓ m : ℝ} (hy : m ≤ axialCoord y)
    {x : E3} (hx : x ∈ probeEmbed '' probeCube 2 ℓ) : m ≤ dist y x := by
  rcases hx with ⟨u, _, rfl⟩
  have h1 : m ≤ axialCoord (y - probeEmbed u) := by
    rw [axialCoord_sub, probeEmbed_apply, axialCoord_fromTransverseAxial, sub_zero]; exact hy
  exact h1.trans
    ((le_abs_self _).trans ((abs_axialCoord_le_norm _).trans_eq (dist_eq_norm _ _).symm))

private lemma helmholtzGreen3D_eq_div' (k : ℝ) (x y : E3) : hg3 k x y =
    cexp (cI * (k : ℂ) * (‖x - y‖ : ℂ)) / (4 * (Real.pi : ℂ) * (‖x - y‖ : ℂ)) := by
  by_cases hxy : x = y <;> [subst hxy; exact HelmholtzPDE.helmholtzGreen3D_eq_of_ne k hxy]; simp

/-! ### 1. Exact Refutation of Unnormalized Speckle Variance (`prop:esgtimatorvariance`) -/

private lemma image_div_Icc_one_two {η : ℝ} (hη : 0 < η) :
    (fun w : ℝ ↦ w / η) '' Icc (1 : ℝ) 2 = Icc (1 / η) (2 / η) := by
  ext t; simp only [mem_image, mem_Icc]
  exact ⟨fun ⟨w, hw, h⟩ ↦ h ▸ ⟨div_le_div_of_nonneg_right hw.1 hη.le,
      div_le_div_of_nonneg_right hw.2 hη.le⟩,
    fun ht ↦ ⟨t * η, ⟨(div_le_iff₀ hη).mp ht.1, (le_div_iff₀ hη).mp ht.2⟩,
      by field_simp [hη.ne']⟩⟩

private lemma speckleKernelBis_onAxis_eq (η ℓ0 : ℝ) (B0set : Set ℝ) (cStar c y0Par : ℝ)
    (w : E3) :
    let y0 : E3 := fromTransverseAxial (0 : E2) y0Par
    speckleKernelBis η ℓ0 B0set cStar c y0 w =
      ((η⁻¹ : ℝ) : ℂ) * speckleKernelBis 1 ℓ0 B0set cStar c y0 w := by
  intro y0; rw [speckleKernelBis_apply, speckleKernelBis_apply]
  simp only [y0, rescaledTransverse_apply, transverseProj_fromTransverseAxial, smul_zero, inv_one]
  rw [← mul_assoc]; congr 1; push_cast; ring

/-- Uniform pointwise norm bound for the on-axis speckle kernel on $[1, 2]$. -/
theorem norm_speckleKernelBis_onAxis_le {c' : ℝ} (hc' : 0 < c') (w : E3) :
    ‖speckleKernelBis 1 1 (Icc (1 : ℝ) 2) 1 c' (fromTransverseAxial (0 : E2) 1) w‖ ≤
      (c' ^ 2 / (16 * Real.pi ^ 2 * c' ^ 2) ^ 2) * 64 := by
  let y0 : E3 := fromTransverseAxial (0 : E2) 1
  have hp : ‖paraxialMap c' 1 y0‖ = c' :=
    (sq_eq_sq₀ (norm_nonneg _) hc'.le).mp (by simp [y0, norm_sq_fromTransverseAxial])
  have hy0 : ‖y0‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simp [y0, norm_sq_fromTransverseAxial])
  have hneg : ∀ a : ℝ, ‖cexp (-cI * (a : ℂ))‖ = 1 := fun a ↦ by
    rw [show -cI * (a : ℂ) = ((-a : ℝ) : ℂ) * cI by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hpos : ∀ a : ℝ, ‖cexp (cI * (a : ℂ))‖ = 1 := fun a ↦ by
    rw [mul_comm cI, Complex.norm_exp_ofReal_mul_I]
  rw [speckleKernelBis_apply, hp, hy0, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul (le_of_eq (by simp only [inv_one, div_one, one_pow, one_mul, mul_one]))
    ((norm_setIntegral_le_of_norm_le_const (C := 64)
      (Real.volume_Icc ▸ ENNReal.ofReal_lt_top) fun ω hω ↦ by
    have hw2 : ‖((ω ^ 2 : ℝ) : ℂ)‖ ≤ 4 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ω)]
      exact (pow_le_pow_left₀ (by linarith [hω.1]) hω.2 2).trans_eq (by norm_num)
    simp only [norm_mul, norm_pow, hneg, hpos, mul_one]
    have hG2 : ‖fresnelAperture ((ω / 1) • transverseProj w)
        (ω * 1 ^ 2 / 1 * ((1 / c') ^ 2 - 1))‖ ^ 2 ≤ 16 :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_fresnelAperture_le (d := 2) _ _) 2).trans_eq
        (by norm_num)
    exact ((mul_le_mul hw2 hG2 (sq_nonneg _) (by positivity)).trans_eq (by norm_num) :
      _ ≤ (64 : ℝ))).trans_eq
      (show (64 : ℝ) * volume.real (Icc (1 : ℝ) 2) = 64 by
        rw [Real.volume_real_Icc_of_le (by norm_num)]; norm_num))
    (norm_nonneg _) (by positivity)

private lemma norm_cexp_I_sub_one_le (θ : ℝ) : ‖cexp (cI * (θ : ℂ)) - 1‖ ≤ |θ| := by
  refine le_of_sq_le_sq ?_ (abs_nonneg θ)
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, mul_comm cI,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im,
    sub_zero, sq_abs]
  nlinarith [Real.one_sub_sq_div_two_le_cos (x := θ), Real.cos_sq_add_sin_sq θ]

private lemma hg3_lip_on_sep {w r0 : ℝ} (hr0 : 0 < r0) {y1 y2 x : E3}
    (hy1 : r0 ≤ dist y1 x) (hy2 : r0 ≤ dist y2 x) :
    ‖hg3 w y1 x - hg3 w y2 x‖ ≤ ((|w| / r0 + 1 / r0 ^ 2) / (4 * Real.pi)) * ‖y1 - y2‖ := by
  let r1 := ‖y1 - x‖; let r2 := ‖y2 - x‖
  have hr1 : r0 ≤ r1 := by dsimp only [r1]; rwa [← dist_eq_norm]
  have hr2 : r0 ≤ r2 := by dsimp only [r2]; rwa [← dist_eq_norm]
  have h1_pos : 0 < r1 := hr0.trans_le hr1; have h2_pos : 0 < r2 := hr0.trans_le hr2
  rw [HelmholtzPDE.helmholtzGreen3D_eq_of_ne w (sub_ne_zero.mp (norm_pos_iff.mp h1_pos)),
    HelmholtzPDE.helmholtzGreen3D_eq_of_ne w (sub_ne_zero.mp (norm_pos_iff.mp h2_pos))]
  have hexp : cexp (cI * (w : ℂ) * (r1 : ℂ)) - cexp (cI * (w : ℂ) * (r2 : ℂ)) =
      cexp (cI * (w : ℂ) * (r2 : ℂ)) * (cexp (cI * ((w * (r1 - r2) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub_one, ← Complex.exp_add]; congr 1; congr 1; push_cast; ring
  have heq : cexp (cI * (w : ℂ) * (r1 : ℂ)) / (4 * (Real.pi : ℂ) * (r1 : ℂ)) -
      cexp (cI * (w : ℂ) * (r2 : ℂ)) / (4 * (Real.pi : ℂ) * (r2 : ℂ)) =
      ((cexp (cI * (w : ℂ) * (r1 : ℂ)) - cexp (cI * (w : ℂ) * (r2 : ℂ))) / (r1 : ℂ) +
        cexp (cI * (w : ℂ) * (r2 : ℂ)) * ((1 / r1 - 1 / r2 : ℝ) : ℂ)) /
        (4 * (Real.pi : ℂ)) := by
    push_cast; field_simp [Real.pi_ne_zero, h1_pos.ne', h2_pos.ne']; ring
  have hdiff : |r1 - r2| ≤ ‖y1 - y2‖ :=
    (abs_norm_sub_norm_le _ _).trans_eq (by rw [sub_sub_sub_cancel_right])
  have hu2 : ‖cexp (cI * (w : ℂ) * (r2 : ℂ))‖ = 1 := by
    rw [show cI * (w : ℂ) * (r2 : ℂ) = ((w * r2 : ℝ) : ℂ) * cI by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have ht1 : ‖(cexp (cI * (w : ℂ) * (r1 : ℂ)) - cexp (cI * (w : ℂ) * (r2 : ℂ))) / (r1 : ℂ)‖ ≤
      |w| / r0 * ‖y1 - y2‖ := by
    rw [hexp, norm_div, norm_mul, hu2, one_mul, Complex.norm_real, Real.norm_of_nonneg h1_pos.le]
    have hnum : ‖cexp (cI * ((w * (r1 - r2) : ℝ) : ℂ)) - 1‖ ≤ |w| * ‖y1 - y2‖ :=
      (norm_cexp_I_sub_one_le _).trans (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg _))
    exact (div_le_div₀ (by positivity) hnum hr0 hr1).trans_eq (by ring)
  have ht2 : ‖cexp (cI * (w : ℂ) * (r2 : ℂ)) * ((1 / r1 - 1 / r2 : ℝ) : ℂ)‖ ≤
      1 / r0 ^ 2 * ‖y1 - y2‖ := by
    rw [norm_mul, hu2, one_mul, Complex.norm_real, Real.norm_eq_abs,
      show 1 / r1 - 1 / r2 = (r2 - r1) / (r1 * r2) by field_simp [h1_pos.ne', h2_pos.ne'],
      abs_div, abs_sub_comm, abs_of_pos (mul_pos h1_pos h2_pos)]
    exact (div_le_div₀ (by positivity) hdiff (sq_pos_of_pos hr0)
      (by nlinarith [mul_le_mul hr1 hr2 hr0.le h1_pos.le]) :
        |r1 - r2| / (r1 * r2) ≤ ‖y1 - y2‖ / r0 ^ 2).trans_eq (by ring)
  rw [heq, norm_div, show ‖4 * (Real.pi : ℂ)‖ = 4 * Real.pi by
    rw [show 4 * (Real.pi : ℂ) = ((4 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
  exact (div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add ht1 ht2))
    (by positivity)).trans_eq (by ring)

/-- Uniform spatial Lipschitz bound for `pointSpreadFunction3D` on probe-separated regions,
with constant independent of the imaging speed `c` and focal point `z`. -/
theorem psf3_lip_on_sep {ℓ cStar r0 wMin wMax : ℝ}
    (hcStar : 0 < cStar) (hwMin : 0 ≤ wMin) (hw : wMin ≤ wMax) (hr0 : 0 < r0) :
    ∃ L_F ≥ 0, ∀ (c : ℝ) (z : E3),
      (∀ x ∈ probeEmbed '' probeCube 2 ℓ, r0 ≤ dist z x) →
      ∀ y1 y2 : E3,
        (∀ x ∈ probeEmbed '' probeCube 2 ℓ, r0 ≤ dist y1 x) →
        (∀ x ∈ probeEmbed '' probeCube 2 ℓ, r0 ≤ dist y2 x) →
        ‖psf3 ℓ (Icc wMin wMax) cStar c z y1 - psf3 ℓ (Icc wMin wMax) cStar c z y2‖ ≤
          L_F * ‖y1 - y2‖ := by
  let Bset : Set ℝ := Icc wMin wMax; have hwMax : 0 ≤ wMax := hwMin.trans hw
  have hB_lt : volume Bset < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  let M_J : ℝ := (4 * Real.pi * r0)⁻¹ ^ 2 * volume.real (probeCube 2 ℓ)
  let L_J : ℝ := (4 * Real.pi * r0)⁻¹ * ((wMax / cStar / r0 + 1 / r0 ^ 2) / (4 * Real.pi)) *
    volume.real (probeCube 2 ℓ)
  let L_F : ℝ := wMax ^ 2 * (2 * M_J * L_J) * volume.real Bset
  refine ⟨L_F, by positivity, fun c z hz y1 y2 hy1 hy2 ↦ ?_⟩
  let J : E3 → ℝ → ℂ := fun y w ↦ ∫ xr in probeCube 2 ℓ,
    hg3 (w / c) z (probeEmbed xr) * starRingEnd ℂ (hg3 (w / cStar) y (probeEmbed xr))
  have hpr_meas : Measurable (probeEmbed : E2 → E3) := (isometry_probeEmbed 2).continuous.measurable
  have hJ_int : ∀ y : E3, (∀ x ∈ probeEmbed '' probeCube 2 ℓ, r0 ≤ dist y x) →
      (∀ w : ℝ, IntegrableOn (fun xr : E2 ↦ hg3 (w / c) z (probeEmbed xr) *
        starRingEnd ℂ (hg3 (w / cStar) y (probeEmbed xr))) (probeCube 2 ℓ) volume) ∧
      (∀ w : ℝ, ‖J y w‖ ≤ M_J) ∧
      IntegrableOn (fun w : ℝ ↦ ((w ^ 2 : ℝ) : ℂ) * J y w ^ 2) Bset volume := fun y hy ↦ by
    have hF_meas : Measurable (fun p : ℝ × E2 ↦ hg3 (p.1 / c) z (probeEmbed p.2) *
        starRingEnd ℂ (hg3 (p.1 / cStar) y (probeEmbed p.2))) := by
      simp_rw [helmholtzGreen3D_eq_div']; fun_prop
    have hpt (w : ℝ) : ∀ xr ∈ probeCube 2 ℓ, ‖hg3 (w / c) z (probeEmbed xr) *
        starRingEnd ℂ (hg3 (w / cStar) y (probeEmbed xr))‖ ≤ (4 * Real.pi * r0)⁻¹ ^ 2 :=
      fun xr hxr ↦ by
        rw [norm_mul, Complex.norm_conj, sq]
        exact mul_le_mul (HelmholtzPDE.norm_helmholtzGreen3D_le_of_dist _ hr0 (hz _ ⟨xr, hxr, rfl⟩))
          (HelmholtzPDE.norm_helmholtzGreen3D_le_of_dist _ hr0 (hy _ ⟨xr, hxr, rfl⟩))
          (norm_nonneg _) (by positivity)
    have hint_xr (w : ℝ) : IntegrableOn (fun xr : E2 ↦ hg3 (w / c) z (probeEmbed xr) *
        starRingEnd ℂ (hg3 (w / cStar) y (probeEmbed xr))) (probeCube 2 ℓ) volume :=
      IntegrableOn.of_bound (measure_probeCube2_lt_top ℓ)
        (hF_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        ((4 * Real.pi * r0)⁻¹ ^ 2) ((ae_restrict_mem (measurableSet_probeCube2 ℓ)).mono (hpt w))
    have hJ_bd (w : ℝ) : ‖J y w‖ ≤ M_J :=
      norm_setIntegral_le_of_norm_le_const (measure_probeCube2_lt_top ℓ) (hpt w)
    refine ⟨hint_xr, hJ_bd, ?_⟩
    let μP : Measure E2 := volume.restrict (probeCube 2 ℓ)
    have _ : IsFiniteMeasure μP := ⟨by simp [μP, measure_probeCube2_lt_top ℓ]⟩
    have hJ_sm : StronglyMeasurable (J y) := hF_meas.stronglyMeasurable.integral_prod_right'
    refine IntegrableOn.of_bound hB_lt (((Complex.continuous_ofReal.comp
        (continuous_pow 2)).measurable.stronglyMeasurable.mul (hJ_sm.pow 2)).aestronglyMeasurable)
      (wMax ^ 2 * M_J ^ 2) ((ae_restrict_mem measurableSet_Icc).mono fun w hw ↦ ?_)
    have hw2 : ‖((w ^ 2 : ℝ) : ℂ)‖ ≤ wMax ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg w)]
      exact pow_le_pow_left₀ (hwMin.trans hw.1) hw.2 2
    rw [norm_mul, norm_pow]
    exact mul_le_mul hw2 (pow_le_pow_left₀ (norm_nonneg _) (hJ_bd w) 2) (by positivity)
      (by positivity)
  have ⟨hint_xr1, hM1, hint_w1⟩ := hJ_int y1 hy1
  have ⟨hint_xr2, hM2, hint_w2⟩ := hJ_int y2 hy2
  rw [pointSpreadFunction3D_apply, pointSpreadFunction3D_apply, ← integral_sub hint_w1 hint_w2]
  refine (norm_setIntegral_le_of_norm_le_const hB_lt (C := wMax ^ 2 * (2 * M_J * L_J) * ‖y1 - y2‖)
      fun w hw ↦ ?_).trans_eq (by dsimp only [L_F]; ring)
  have hJ_lip : ‖J y1 w - J y2 w‖ ≤ L_J * ‖y1 - y2‖ := by
    have hsub : J y1 w - J y2 w = ∫ xr in probeCube 2 ℓ, hg3 (w / c) z (probeEmbed xr) *
        starRingEnd ℂ (hg3 (w / cStar) y1 (probeEmbed xr) -
          hg3 (w / cStar) y2 (probeEmbed xr)) := by
      rw [← integral_sub (hint_xr1 w) (hint_xr2 w)]
      exact setIntegral_congr_fun (measurableSet_probeCube2 ℓ) fun xr _ ↦ by rw [map_sub, mul_sub]
    rw [hsub]
    refine (norm_setIntegral_le_of_norm_le_const (measure_probeCube2_lt_top ℓ)
        (C := (4 * Real.pi * r0)⁻¹ * ((wMax / cStar / r0 + 1 / r0 ^ 2) / (4 * Real.pi)) *
          ‖y1 - y2‖) fun xr hxr ↦ ?_).trans_eq (by dsimp only [L_J]; ring)
    have h1 := HelmholtzPDE.norm_helmholtzGreen3D_le_of_dist (w / c) hr0 (hz _ ⟨xr, hxr, rfl⟩)
    have h2 : ‖starRingEnd ℂ (hg3 (w / cStar) y1 (probeEmbed xr) -
          hg3 (w / cStar) y2 (probeEmbed xr))‖ ≤
        ((wMax / cStar / r0 + 1 / r0 ^ 2) / (4 * Real.pi)) * ‖y1 - y2‖ := by
      rw [Complex.norm_conj]
      refine (hg3_lip_on_sep hr0 (hy1 _ ⟨xr, hxr, rfl⟩) (hy2 _ ⟨xr, hxr, rfl⟩)).trans ?_
      have hwc : |w / cStar| ≤ wMax / cStar := by
        rw [abs_of_nonneg (div_nonneg (hwMin.trans hw.1) hcStar.le)]
        exact div_le_div_of_nonneg_right hw.2 hcStar.le
      gcongr
    rw [norm_mul]
    exact (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hw2 : ‖((w ^ 2 : ℝ) : ℂ)‖ ≤ wMax ^ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg w)]
    exact pow_le_pow_left₀ (hwMin.trans hw.1) hw.2 2
  rw [show ((w ^ 2 : ℝ) : ℂ) * J y1 w ^ 2 - ((w ^ 2 : ℝ) : ℂ) * J y2 w ^ 2 =
      ((w ^ 2 : ℝ) : ℂ) * ((J y1 w - J y2 w) * (J y1 w + J y2 w)) by ring, norm_mul, norm_mul]
  have hsum : ‖J y1 w + J y2 w‖ ≤ 2 * M_J :=
    ((norm_add_le _ _).trans (add_le_add (hM1 w) (hM2 w))).trans_eq (two_mul M_J).symm
  exact (mul_le_mul hw2 (mul_le_mul hJ_lip hsum
    (norm_nonneg _) (by positivity)) (by positivity) (by positivity)).trans_eq (by ring)

/-- Monotone exhaustion of an integrable nonnegative function on $\mathbb{R}^3$ by balls. -/
theorem tendsto_ball_integral_sq {f : E3 → ℝ} (hf_nn : ∀ w, 0 ≤ f w)
    (hf_int : Integrable f volume) :
    Tendsto (fun k : ℕ ↦ ∫ w in Metric.ball (0 : E3) ((k + 1 : ℕ) : ℝ), f w)
      atTop (𝓝 (∫ w : E3, f w)) := by
  simp_rw [← integral_indicator measurableSet_ball]
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun k w ↦ (Metric.ball (0 : E3) ((k + 1 : ℕ) : ℝ)).indicator f w) (f := f) (bound := f)
    (Eventually.of_forall fun _ ↦ hf_int.aestronglyMeasurable.indicator measurableSet_ball)
    (Eventually.of_forall fun _ ↦ ae_of_all _ fun w ↦ by
      rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ hf_nn _) _)]
      exact indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ hf_nn _) w)
    hf_int (ae_of_all _ fun w ↦ ?_)
  obtain ⟨k0, hk0⟩ := exists_nat_gt ‖w‖
  exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k0, fun k hk ↦ (indicator_of_mem
    (mem_ball_zero_iff.mpr (hk0.trans_le
      (by exact_mod_cast hk.trans (Nat.le_succ k) : (k0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)))) f).symm⟩)

/-- Boundary collar measure vanishes as the correlation-length step tends to zero. -/
theorem tendsto_collar_measureReal_zero {D : Set E3} (hD_open : IsOpen D)
    (hD_bdd : Bornology.IsBounded D) :
    Tendsto (fun k : ℕ ↦ volume.real {y ∈ D |
        ∃ x ∈ Metric.ball (0 : E3) 2, y + (((k + 1 : ℕ) : ℝ)⁻¹) • x ∉ D})
      atTop (𝓝 0) := by
  let S : ℕ → Set E3 := fun k ↦
    {y ∈ D | ∃ x ∈ Metric.ball (0 : E3) 2, y + (((k + 1 : ℕ) : ℝ)⁻¹) • x ∉ D}
  have hS_meas : ∀ k : ℕ, MeasurableSet (S k) := fun k ↦ by
    have heq : S k = D ∩ ⋃ s ∈ Dᶜ, Metric.ball s (2 * ((k + 1 : ℕ) : ℝ)⁻¹) := by
      ext y; simp only [S, mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_compl_iff, exists_prop,
        mem_ball, dist_zero_right]
      refine and_congr_right fun _ ↦ ⟨fun ⟨x, hx2, hnot⟩ ↦ ⟨y + (((k + 1 : ℕ) : ℝ)⁻¹) • x, hnot,
        by rw [dist_eq_norm, show y - (y + (((k + 1 : ℕ) : ℝ)⁻¹) • x) = -((((k + 1 : ℕ) : ℝ)⁻¹) • x)
            by abel, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
           exact mul_lt_mul_of_pos_right hx2 (by positivity)⟩,
        fun ⟨s, hsD, hys⟩ ↦ ⟨((k + 1 : ℕ) : ℝ) • (s - y), ?_, ?_⟩⟩
      · rw [norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm, dist_comm]
        calc ((k + 1 : ℕ) : ℝ) * dist y s
            < ((k + 1 : ℕ) : ℝ) * (2 * ((k + 1 : ℕ) : ℝ)⁻¹) :=
              mul_lt_mul_of_pos_left hys (by positivity)
          _ = 2 := by field_simp [(by positivity : (0 : ℝ) < (k + 1 : ℕ)).ne']
      · rwa [smul_smul, inv_mul_cancel₀ (by positivity), one_smul, add_sub_cancel]
    rw [heq]; exact hD_open.measurableSet.inter (isOpen_biUnion fun _ _ ↦ isOpen_ball).measurableSet
  have hS_anti : Antitone S := fun k1 k2 h12 y ⟨hyD, x, hx2, hnot⟩ ↦ by
    let t : ℝ := ((k1 + 1 : ℕ) : ℝ) / ((k2 + 1 : ℕ) : ℝ)
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast Nat.succ_le_succ h12) (by positivity)
    refine ⟨hyD, t • x, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht0]
      exact (mul_le_of_le_one_left (norm_nonneg x) ht1).trans_lt (mem_ball_zero_iff.mp hx2)
    · rwa [smul_smul, show ((k1 + 1 : ℕ) : ℝ)⁻¹ * t = ((k2 + 1 : ℕ) : ℝ)⁻¹ by
        dsimp only [t]; field_simp [(by positivity : (0 : ℝ) < (k1 + 1 : ℕ)).ne',
          (by positivity : (0 : ℝ) < (k2 + 1 : ℕ)).ne']]
  have hS_empty : (⋂ k : ℕ, S k) = ∅ := by
    rw [eq_empty_iff_forall_notMem]; intro y hy
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hD_open y (mem_iInter.mp hy 0).1
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hδ)
    obtain ⟨_, x, hx2, hnot⟩ := mem_iInter.mp hy k
    refine hnot (hball ?_)
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hk' : ((k + 1 : ℕ) : ℝ)⁻¹ < δ / 2 := by simpa [one_div] using hk
    linarith [mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hx2)
      (by positivity : 0 < ((k + 1 : ℕ) : ℝ)⁻¹)]
  have hlim := MeasureTheory.tendsto_measure_iInter_atTop
    (fun k ↦ (hS_meas k).nullMeasurableSet) hS_anti
    ⟨0, ((measure_mono (fun _ h ↦ h.1 : S 0 ⊆ D)).trans_lt
      (hD_bdd.measure_lt_top : volume D < ⊤)).ne⟩
  rw [hS_empty, measure_empty] at hlim
  simpa [Measure.real_def, S, Function.comp_def] using
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim

/-- Lower bound $\sqrt{\eta} < \mathrm{diam}(D)$ for an affine focal-shift ball of radius
$R \ge 1$. -/
theorem sqrt_lt_diam_focalShift_ball {η R : ℝ} (hη : 0 < η) (hR : 1 ≤ R) (y0 : E3)
    {e_aff : E3 ≃ₜ E3}
    (he : ∀ w : E3, e_aff w = y0 + focalShift η (transverseProj w) (axialCoord w))
    (hD_bdd : Bornology.IsBounded (e_aff '' Metric.ball (0 : E3) R)) :
    Real.sqrt η < Metric.diam (e_aff '' Metric.ball (0 : E3) R) := by
  let u1 : E2 := EuclideanSpace.single (0 : Fin 2) (3 / 4 : ℝ)
  let u2 : E2 := EuclideanSpace.single (0 : Fin 2) (-(3 / 4 : ℝ))
  let w1 : E3 := fromTransverseAxial u1 0
  let w2 : E3 := fromTransverseAxial u2 0
  have hu1_sq : ‖u1‖ ^ 2 = (3 / 4 : ℝ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [u1]
  have hu2_sq : ‖u2‖ ^ 2 = (3 / 4 : ℝ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [u2]
  have hw1_mem : w1 ∈ Metric.ball (0 : E3) R := by
    rw [mem_ball_zero_iff]
    have h1 : ‖w1‖ = 3 / 4 := (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
      (by simp [w1, norm_sq_fromTransverseAxial, hu1_sq])
    linarith
  have hw2_mem : w2 ∈ Metric.ball (0 : E3) R := by
    rw [mem_ball_zero_iff]
    have h2 : ‖w2‖ = 3 / 4 := (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
      (by simp [w2, norm_sq_fromTransverseAxial, hu2_sq])
    linarith
  have hdist_eq : dist (e_aff w1) (e_aff w2) = (3 / 2 : ℝ) * Real.sqrt η := by
    rw [dist_eq_norm, he w1, he w2, add_sub_add_left_eq_sub, focalShift_apply, focalShift_apply,
      transverseProj_fromTransverseAxial, axialCoord_fromTransverseAxial,
      transverseProj_fromTransverseAxial, axialCoord_fromTransverseAxial, mul_zero,
      ← fromTransverseAxial_sub, sub_self, ← smul_sub]
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [norm_sq_fromTransverseAxial, zero_pow two_ne_zero, add_zero, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, Real.sq_sqrt hη.le,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [PiLp.sub_apply, u1, u2]
    ring
  have hle := Metric.dist_le_diam_of_mem hD_bdd ⟨w1, hw1_mem, rfl⟩ ⟨w2, hw2_mem, rfl⟩
  rw [hdist_eq] at hle
  linarith [Real.sqrt_pos.mpr hη]

/-- Exact refutation of literal unnormalized `prop:esgtimatorvariance`
(`article_amsart.tex:965--970`) for the true 3D Born imaging functional `imagingFunctional3D` on
the stationary spatially $\alpha$-mixing Poisson--Boolean random medium, retaining all standing
geometric, random-medium, and §2.5 paraxial hypotheses
($c^\star / \omega_c < \ell < \mathrm{diam}(D)$, $\varepsilon \le \eta^{5/2}$). -/
theorem not_prop_esgtimatorvariance_exact :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : AddAction (EuclideanSpace ℝ (Fin 3)) Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P) (n : EuclideanSpace ℝ (Fin 3) → Ω → ℝ)
      (nMin nMax : ℝ) (Φ φ : ℝ → ℝ) (D : Set (EuclideanSpace ℝ (Fin 3)))
      (B0set : Set ℝ) (ω0 B0 ℓ0 t0 cStar η ε c : ℝ),
      0 < nMin ∧ nMin < 1 ∧ 1 < nMax ∧
      (∀ x ϖ, n x ϖ ∈ Icc nMin nMax) ∧
      (∀ x, ∫ ϖ, n x ϖ ∂P = 1) ∧
      Measurable (fun p : EuclideanSpace ℝ (Fin 3) × Ω ↦ p.1 +ᵥ p.2) ∧
      IsStationaryField P n ∧
      (∀ y : EuclideanSpace ℝ (Fin 3), MeasurePreserving (y +ᵥ ·) P P) ∧
      (∀ r, 0 ≤ φ r) ∧ Antitone φ ∧
      IsSpatialAlphaMixing (fun x ϖ ↦ n x ϖ - 1) P φ ∧
      Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.sqrt (φ (‖x‖ / 2))) volume ∧
      (∀ r ≥ 0, 0 ≤ Φ r) ∧ AntitoneOn Φ (Ici 0) ∧
      (∀ x, ‖fieldCovariance P n x‖ ≤ Φ ‖x‖) ∧
      (∀ p : ℝ, 0 ≤ p →
        Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ Φ ‖x‖ * ‖x‖ ^ p) volume) ∧
      0 < ∫ x, fieldCovariance P n x ∧
      D.Nonempty ∧ IsOpen D ∧ MeasurableSet D ∧ Bornology.IsBounded D ∧
      (∀ y ∈ D, (1 / 2 : ℝ) ≤ axialCoord y) ∧
      (∀ y ∈ D, ∀ x ∈ probeEmbed '' probeCube 2 (Real.sqrt η * ℓ0), (1 / 2 : ℝ) ≤ dist y x) ∧
      probingCurve η 0 t0 cStar ∈ D ∧
      0 < B0 ∧ B0 < ω0 ∧ B0set = bandwidthInterval ω0 B0 ∧
      0 < ℓ0 ∧ 0 < t0 ∧ 0 < cStar ∧ cStar = 1 ∧ 0 < η ∧ η < 1 ∧ 0 < ε ∧ ε ≤ η ^ (5 / 2 : ℝ) ∧
      cStar / (ω0 / η) < Real.sqrt η * ℓ0 ∧ Real.sqrt η * ℓ0 < Metric.diam D ∧
      c ∈ Ioo 0 cStar ∧ (0 < ∫ w in B0set, w ^ 2) ∧
      ∫ ϖ, ‖imagingFunctional3D (Real.sqrt η * ℓ0) ((fun w ↦ w / η) '' B0set)
          (bornScatteredField3D D cStar (rescaledField ε n · ϖ) 1) cStar
          (probingCurve η 0 t0 cStar)‖ ^ 2 ∂P <
        ∫ ϖ, ‖imagingFunctional3D (Real.sqrt η * ℓ0) ((fun w ↦ w / η) '' B0set)
          (bornScatteredField3D D cStar (rescaledField ε n · ϖ) 1) c
          (probingCurve η 0 t0 c)‖ ^ 2 ∂P := by
  obtain ⟨Ω, instM, instAct, P, hProb, n, nMin, nMax, Φ, φ, hnMin, hnMin1, hnMax1, hrange,
    hmean, hact_meas, hstat, hmp, hφ_nn, hφ_anti, hmix, hφ_memLp, hΦ_nn, hΦ_anti, hC_le, hΦ_mom,
    _, hC_int, _, _, hC_vanish, hcov⟩ :=
    exists_stationary_mixing_medium 3 (by norm_num) 1 zero_lt_one
  have hφ_int : Integrable (fun x : E3 ↦ Real.sqrt (φ (‖x‖ / 2))) volume :=
    memLp_one_iff_integrable.mp (by simpa using hφ_memLp 1 le_rfl)
  let y0 : E3 := fromTransverseAxial (0 : E2) 1; let B0set : Set ℝ := Icc (1 : ℝ) 2
  have hy0_ne : y0 ≠ 0 := fun h ↦ by have h1 := congrArg axialCoord h; simp [y0] at h1
  obtain ⟨c, hc_mem, _⟩ := exists_lt_integral_norm_sq_speckleKernelBis (wMax := 2) one_pos one_pos
    one_pos hy0_ne one_pos (by norm_num) Subset.rfl measurableSet_Icc
    (setIntegral_Icc_sq_pos (by norm_num) (by norm_num))
  set J1_star := ∫ w : E3, ‖speckleKernelBis 1 1 B0set 1 1 y0 w‖ ^ 2
  set J1_c := ∫ w : E3, ‖speckleKernelBis 1 1 B0set 1 c y0 w‖ ^ 2
  have hint_star := integrable_norm_sq_speckleKernelBis (wMax := 2) one_pos one_pos one_pos one_pos
    one_pos (by norm_num) Subset.rfl measurableSet_Icc hy0_ne
  have hint_c := integrable_norm_sq_speckleKernelBis (wMax := 2) one_pos one_pos one_pos hc_mem.1
    one_pos (by norm_num) Subset.rfl measurableSet_Icc hy0_ne
  obtain ⟨k0, hk0⟩ := ((tendsto_ball_integral_sq (fun _ ↦ sq_nonneg _) hint_c).eventually
    (lt_mem_nhds (by linarith : J1_star + (J1_c - J1_star) / 2 < J1_c))).exists
  let R : ℝ := ((k0 + 1 : ℕ) : ℝ)
  have hR_ge1 : (1 : ℝ) ≤ R := by dsimp only [R]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le k0)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
  let Ilim : ℝ → ℝ := fun c' ↦
    ∫ w in Metric.ball (0 : E3) R, ‖speckleKernelBis 1 1 B0set 1 c' y0 w‖ ^ 2
  have hIlim_lt : Ilim 1 < Ilim c := by
    have h1 : Ilim 1 ≤ J1_star :=
      setIntegral_le_integral hint_star (.of_forall fun _ ↦ sq_nonneg _)
    linarith [hk0]
  obtain ⟨C1, η1, hC1, hη1, hb1⟩ := pointSpreadFunction3D_sub_speckleKernelBis_le (wMax := 2)
    one_pos one_pos one_pos one_pos (by norm_num) Subset.rfl one_pos hR_pos.le (yMax := 1)
  obtain ⟨C2, η2, _, hη2, hb2⟩ := pointSpreadFunction3D_sub_speckleKernelBis_le (wMax := 2)
    hc_mem.1 one_pos one_pos one_pos (by norm_num) Subset.rfl one_pos hR_pos.le (yMax := 1)
  let C_psf : ℝ := max C1 C2; have hC_psf : 0 ≤ C_psf := le_max_of_le_left hC1
  let Kv : ℝ := max ((1 : ℝ) ^ 2 / (16 * Real.pi ^ 2 * (1 : ℝ) ^ 2) ^ 2 * 64)
    (c ^ 2 / (16 * Real.pi ^ 2 * c ^ 2) ^ 2 * 64)
  let V_R : ℝ := volume.real (Metric.ball (0 : E3) R)
  let η0 := min (min η1 η2) (min (1 / (4 * (R + 1))) (min 1
    ((Ilim c - Ilim 1) / (2 * (V_R * C_psf * (C_psf + 2 * Kv) + 1)))))
  have hη0_pos : 0 < η0 := lt_min (lt_min hη1 hη2) (lt_min (by positivity) (lt_min one_pos
    (div_pos (sub_pos.mpr hIlim_lt) (by dsimp only [Kv]; positivity))))
  let η : ℝ := η0 / 2; have hη_pos : 0 < η := half_pos hη0_pos
  have hη_lt1 : η < η1 :=
    (half_lt_self hη0_pos).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hη_lt2 : η < η2 :=
    (half_lt_self hη0_pos).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hη_R : η < 1 / (4 * (R + 1)) :=
    (half_lt_self hη0_pos).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hη_1 : η < 1 := (half_lt_self hη0_pos).trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hη_err : η < (Ilim c - Ilim 1) / (2 * (V_R * C_psf * (C_psf + 2 * Kv) + 1)) :=
    (half_lt_self hη0_pos).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let e_aff : E3 ≃ₜ E3 :=
    (focalShiftEquiv (d := 2) hη_pos).toHomeomorph.trans (Homeomorph.addLeft y0)
  let D : Set E3 := e_aff '' Metric.ball (0 : E3) R
  have he_aff (w : E3) : e_aff w = y0 + focalShift η (transverseProj w) (axialCoord w) := by
    simp [e_aff, focalShiftEquiv_apply]
  have hy0_mem_D : y0 ∈ D :=
    ⟨0, Metric.mem_ball_self hR_pos, by rw [he_aff]; simp [focalShift_apply]⟩
  have hD_ne : D.Nonempty := ⟨y0, hy0_mem_D⟩
  have hD_open : IsOpen D := e_aff.isOpenMap _ isOpen_ball
  have hD_meas : MeasurableSet D := hD_open.measurableSet
  have htr_le (w : E3) : ‖transverseProj w‖ ≤ ‖w‖ := by
    have h := norm_sq_fromTransverseAxial (transverseProj w) (axialCoord w)
    rw [fromTransverseAxial_eta] at h
    exact le_of_sq_le_sq (by linarith [sq_nonneg (axialCoord w)]) (norm_nonneg _)
  have hD_bdd : Bornology.IsBounded D := isBounded_ball (x := y0) (r := 2 * R) |>.subset
    fun _ ⟨w, hw, hw_eq⟩ ↦ by
      have hwR : ‖w‖ < R := mem_ball_zero_iff.mp hw
      have hsq : ‖focalShift η (transverseProj w) (axialCoord w)‖ ^ 2 < (2 * R) ^ 2 := by
        rw [focalShift_apply, norm_sq_fromTransverseAxial, norm_smul,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hη_pos.le]
        have h1 : ‖transverseProj w‖ ^ 2 ≤ R ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((htr_le w).trans hwR.le) 2
        have h2 : (axialCoord w) ^ 2 ≤ R ^ 2 := sq_abs (axialCoord w) ▸
          pow_le_pow_left₀ (abs_nonneg _) ((abs_axialCoord_le_norm w).trans hwR.le) 2
        have hη_sq : η ^ 2 ≤ 1 := by nlinarith [hη_pos, hη_1]
        nlinarith [sq_pos_of_pos hR_pos, hη_pos, hη_1, hη_sq]
      rw [← hw_eq, Metric.mem_ball, dist_eq_norm, he_aff, add_sub_cancel_left]
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hD_ax : ∀ y ∈ D, (1 / 2 : ℝ) ≤ axialCoord y := fun _ ⟨w, hw, hw_eq⟩ ↦ by
    have hlt : η * R < 1 / 4 := by
      have := (lt_div_iff₀ (by positivity : 0 < 4 * (R + 1))).mp hη_R; nlinarith [hη_pos]
    have ha := (abs_axialCoord_le_norm w).trans (mem_ball_zero_iff.mp hw).le
    rw [← hw_eq, he_aff, axialCoord_add, axialCoord_fromTransverseAxial, focalShift_apply,
      axialCoord_fromTransverseAxial]
    nlinarith [(abs_le.mp ha).1]
  have hD_sep : ∀ y ∈ D, ∀ x ∈ probeEmbed '' probeCube 2 (Real.sqrt η * 1),
      (1 / 2 : ℝ) ≤ dist y x := fun y hy _ hx ↦ axial_probe_dist_ge (hD_ax y hy) hx
  let Bset : Set ℝ := (fun w ↦ w / η) '' B0set
  have hBset_eq : Bset = Icc (1 / η) (2 / η) := image_div_Icc_one_two hη_pos
  have hpc_eq (c' : ℝ) : probingCurve η 0 1 c' = paraxialMap c' 1 y0 := by
    simp [probingCurve_apply, y0]
  have hpc_mem : probingCurve η 0 1 1 ∈ D := by
    simpa [probingCurve_apply, y0] using hy0_mem_D
  have hdiam_gt : Real.sqrt η * 1 < Metric.diam D := by
    rw [mul_one]; exact sqrt_lt_diam_focalShift_ball hη_pos hR_ge1 y0 he_aff hD_bdd
  have hlam_lt : (1 : ℝ) / ((3 / 2 : ℝ) / η) < Real.sqrt η * 1 := by
    have hη_lt_sq : η < Real.sqrt η := lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _)
      (by rw [Real.sq_sqrt hη_pos.le]; nlinarith [hη_pos, hη_1])
    rw [one_div_div, mul_one, div_lt_iff₀ (by norm_num : (0 : ℝ) < 3 / 2)]
    linarith [hη_lt_sq, hη_pos]
  let F : ℝ → E3 → ℂ := fun c' y ↦ psf3 (Real.sqrt η * 1) Bset 1 c' (probingCurve η 0 1 c') y
  let r0 : ℝ := min (1 / 2 : ℝ) c; have hr0_pos : 0 < r0 := lt_min (by norm_num) hc_mem.1
  have hz_sep : ∀ c' ∈ ({(1 : ℝ), c} : Set ℝ),
      ∀ x ∈ probeEmbed '' probeCube 2 (Real.sqrt η * 1), r0 ≤ dist (probingCurve η 0 1 c') x :=
    fun c' hc' _ hx ↦ axial_probe_dist_ge (by
      rw [probingCurve_apply, axialCoord_fromTransverseAxial, mul_one]
      rcases hc' with rfl | rfl
      · exact (min_le_left _ _).trans (by norm_num)
      · exact min_le_right _ _)
      hx
  have hD_sep_r0 : ∀ y ∈ D, ∀ x ∈ probeEmbed '' probeCube 2 (Real.sqrt η * 1), r0 ≤ dist y x :=
    fun y hy x hx ↦ (min_le_left _ _).trans (hD_sep y hy x hx)
  let M_F : ℝ := (2 / η) ^ 2 *
    ((4 * Real.pi * r0)⁻¹ ^ 2 * volume.real (probeCube 2 (Real.sqrt η * 1))) ^ 2 * volume.real Bset
  have hMF_nn : 0 ≤ M_F := by positivity
  have hF_bdd : ∀ c' ∈ ({(1 : ℝ), c} : Set ℝ), ∀ y ∈ D, ‖F c' y‖ ≤ M_F := fun c' hc' y hy ↦ by
    dsimp only [F, M_F]
    exact (norm_pointSpreadFunction3D_le_of_dist _ _ _ hBset_eq.subset hr0_pos (hz_sep c' hc')
      (hD_sep_r0 y hy)).trans_eq (by
      rw [abs_of_pos (div_pos one_pos hη_pos), abs_of_pos (div_pos two_pos hη_pos),
        max_eq_right (div_le_div_of_nonneg_right (by norm_num) hη_pos.le)])
  have hID_diff : ∀ c' ∈ ({(1 : ℝ), c} : Set ℝ),
      |(∫ y in D, ‖F c' y‖ ^ 2) - Ilim c'| ≤ V_R * C_psf * (C_psf + 2 * Kv) * η := fun c' hc' ↦ by
    let u : E3 → ℂ := fun w ↦ ((η : ℝ) : ℂ) * F c' (e_aff w)
    let v : E3 → ℂ := fun w ↦ speckleKernelBis 1 1 B0set 1 c' y0 w
    have hres_eq : rescaledDualSpot η y0 D = Metric.ball (0 : E3) R := by
      ext w; simp only [mem_rescaledDualSpot_iff, D, ← he_aff]
      exact ⟨fun ⟨w', hw', h⟩ ↦ e_aff.injective h ▸ hw', fun hw ↦ ⟨w, hw, rfl⟩⟩
    have hID_eq : ∫ y in D, ‖F c' y‖ ^ 2 = ∫ w in Metric.ball (0 : E3) R, ‖u w‖ ^ 2 := by
      rw [volume_preserving_focalShift_jacobian hη_pos y0 D (fun y ↦ ‖F c' y‖ ^ 2), hres_eq,
        smul_eq_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_ball fun w _ ↦ ?_
      dsimp only [u]; rw [he_aff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hη_pos.le,
        mul_pow]
    have hF_cont : ContinuousOn (F c') D :=
      (continuousOn_pointSpreadFunction3D (Real.sqrt η * 1) 1 c' hBset_eq.subset hr0_pos
        (D' := {probingCurve η 0 1 c'})
        (fun z hz ↦ (mem_singleton_iff.mp hz) ▸ hz_sep c' hc') hD_sep_r0).comp
        (continuous_const.prodMk continuous_id).continuousOn fun _ hy ↦ ⟨rfl, hy⟩
    have hu_int : IntegrableOn (fun w ↦ ‖u w‖ ^ 2) (Metric.ball (0 : E3) R) volume :=
      IntegrableOn.of_bound (isBounded_ball.measure_lt_top : volume (Metric.ball (0 : E3) R) < ⊤)
        ((continuousOn_const.mul (hF_cont.comp e_aff.continuous.continuousOn fun w hw ↦
          ⟨w, hw, rfl⟩)).norm.pow 2 |>.aestronglyMeasurable measurableSet_ball)
        ((η * M_F) ^ 2) ((ae_restrict_mem measurableSet_ball).mono fun w hw ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hη_pos.le]
          exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
            (hF_bdd c' hc' (e_aff w) ⟨w, hw, rfl⟩) hη_pos.le) 2)
    have hv_int : IntegrableOn (fun w ↦ ‖v w‖ ^ 2) (Metric.ball (0 : E3) R) volume := by
      rcases hc' with rfl | rfl
      · exact hint_star.integrableOn
      · exact hint_c.integrableOn
    have huv_diff : ∀ w ∈ Metric.ball (0 : E3) R, ‖u w - v w‖ ≤ C_psf * η := fun w hw ↦ by
      have hwR : ‖w‖ ≤ R := (mem_ball_zero_iff.mp hw).le
      have hpsf : ‖F c' (e_aff w) - speckleKernelBis η 1 B0set 1 c' y0 w‖ ≤ C_psf := by
        dsimp only [F]; rw [hpc_eq, he_aff]
        rcases hc' with rfl | rfl
        · exact (hb1 η ⟨hη_pos, hη_lt1⟩ y0 w
            (by rw [rescaledTransverse_apply, transverseProj_fromTransverseAxial, smul_zero,
              norm_zero]; exact hR_pos.le)
            (by rw [axialCoord_fromTransverseAxial]; exact ⟨le_rfl, le_rfl⟩)
            ((htr_le w).trans hwR) ((abs_axialCoord_le_norm w).trans hwR)).trans (le_max_left _ _)
        · exact (hb2 η ⟨hη_pos, hη_lt2⟩ y0 w
            (by rw [rescaledTransverse_apply, transverseProj_fromTransverseAxial, smul_zero,
              norm_zero]; exact hR_pos.le)
            (by rw [axialCoord_fromTransverseAxial]; exact ⟨le_rfl, le_rfl⟩)
            ((htr_le w).trans hwR) ((abs_axialCoord_le_norm w).trans hwR)).trans (le_max_right _ _)
      have hvu : ((η : ℝ) : ℂ) * speckleKernelBis η 1 B0set 1 c' y0 w = v w := by
        dsimp only [v]; rw [speckleKernelBis_onAxis_eq, ← mul_assoc, ← Complex.ofReal_mul,
          mul_inv_cancel₀ hη_pos.ne', Complex.ofReal_one, one_mul]
      rw [← hvu, show u w - ((η : ℝ) : ℂ) * speckleKernelBis η 1 B0set 1 c' y0 w =
          ((η : ℝ) : ℂ) * (F c' (e_aff w) - speckleKernelBis η 1 B0set 1 c' y0 w) by
        dsimp only [u]; ring, norm_mul, Complex.norm_real, Real.norm_of_nonneg hη_pos.le]
      exact (mul_le_mul_of_nonneg_left hpsf hη_pos.le).trans_eq (mul_comm _ _)
    have hv_bd (w : E3) : ‖v w‖ ≤ Kv := by
      rcases hc' with rfl | rfl
      · exact (norm_speckleKernelBis_onAxis_le one_pos w).trans (le_max_left _ _)
      · exact (norm_speckleKernelBis_onAxis_le hc_mem.1 w).trans (le_max_right _ _)
    rw [hID_eq]
    change |(∫ w in Metric.ball (0 : E3) R, ‖u w‖ ^ 2) -
      ∫ w in Metric.ball (0 : E3) R, ‖v w‖ ^ 2| ≤ _
    rw [← integral_sub hu_int hv_int, ← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const isBounded_ball.measure_lt_top
        (C := C_psf * (C_psf + 2 * Kv) * η) fun w hw ↦ ?_).trans_eq (by dsimp only [V_R]; ring)
    have hdiff := (abs_norm_sub_norm_le (u w) (v w)).trans (huv_diff w hw)
    have hsum : ‖u w‖ + ‖v w‖ ≤ C_psf + 2 * Kv := by
      have h1 : ‖u w‖ ≤ ‖u w - v w‖ + ‖v w‖ := by
        simpa [sub_add_cancel] using norm_add_le (u w - v w) (v w)
      have h3 : C_psf * η ≤ C_psf * 1 := mul_le_mul_of_nonneg_left hη_1.le hC_psf
      linarith [huv_diff w hw, hv_bd w]
    rw [Real.norm_eq_abs, show ‖u w‖ ^ 2 - ‖v w‖ ^ 2 = (‖u w‖ - ‖v w‖) * (‖u w‖ + ‖v w‖) by ring,
      abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact (mul_le_mul hdiff hsum (by positivity) (by positivity)).trans_eq (by ring)
  have hID_lt : ∫ y in D, ‖F 1 y‖ ^ 2 < ∫ y in D, ‖F c y‖ ^ 2 := by
    have h1 := hID_diff 1 (Or.inl rfl); have h2 := hID_diff c (Or.inr rfl)
    have hlt : η * (V_R * C_psf * (C_psf + 2 * Kv) + 1) < (Ilim c - Ilim 1) / 2 := by
      have := (lt_div_iff₀ (by dsimp only [Kv]; positivity :
        0 < 2 * (V_R * C_psf * (C_psf + 2 * Kv) + 1))).mp hη_err; linarith
    have hη_bd : V_R * C_psf * (C_psf + 2 * Kv) * η < (Ilim c - Ilim 1) / 2 := by nlinarith [hη_pos]
    linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]
  obtain ⟨L_F, hLF_nn, hlip⟩ := psf3_lip_on_sep (ℓ := Real.sqrt η * 1) (wMax := 2 / η)
    one_pos (div_pos one_pos hη_pos).le (div_le_div_of_nonneg_right (by norm_num) hη_pos.le)
    hr0_pos
  have hF_lip : ∀ c' ∈ ({(1 : ℝ), c} : Set ℝ), ∀ y1 ∈ D, ∀ y2 ∈ D,
      ‖F c' y1 - F c' y2‖ ≤ L_F * ‖y1 - y2‖ := fun c' hc' y1 hy1 y2 hy2 ↦ by
    dsimp only [F]; rw [hBset_eq]
    exact hlip c' (probingCurve η 0 1 c') (hz_sep c' hc') y1 y2
      (hD_sep_r0 y1 hy1) (hD_sep_r0 y2 hy2)
  let err : ℝ → ℝ := fun r ↦ (∫ s, |fieldCovariance P n s|) *
    (L_F * M_F * volume.real D * (r * 2) + 2 * M_F ^ 2 * volume.real
      {y ∈ D | ∃ x ∈ Metric.ball (0 : E3) 2, y + r • x ∉ D})
  have hinv : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have herr_lim : Tendsto (fun k : ℕ ↦ err (((k + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa [err] using tendsto_const_nhds.mul ((tendsto_const_nhds.mul
      (hinv.mul tendsto_const_nhds)).add
      (tendsto_const_nhds.mul (tendsto_collar_measureReal_zero hD_open hD_bdd)))
  obtain ⟨k, hk_η, hk_err⟩ := ((hinv.eventually
      (gt_mem_nhds (Real.rpow_pos_of_pos hη_pos (5 / 2)))).and
    (herr_lim.eventually (gt_mem_nhds (half_pos (mul_pos hcov (sub_pos.mpr hID_lt)))))).exists
  let ε : ℝ := ((k + 1 : ℕ) : ℝ)⁻¹; have hε_pos : 0 < ε := by positivity
  let M_n : ℝ := max (1 - nMin) (nMax - 1)
  have hM_n : ∀ x ϖ, |n x ϖ - 1| ≤ M_n := fun x ϖ ↦ abs_le.mpr
    ⟨by linarith [(hrange x ϖ).1, le_max_left (1 - nMin) (nMax - 1)],
     by linarith [(hrange x ϖ).2, le_max_right (1 - nMin) (nMax - 1)]⟩
  have htail : ∫ s in (Metric.ball (0 : E3) 2)ᶜ, |fieldCovariance P n s| = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
      rw [hC_vanish s (not_lt.mp (by simpa [mem_compl_iff, mem_ball, dist_zero_right] using hs)),
        abs_zero]
  have hbound_c' : ∀ c' ∈ ({(1 : ℝ), c} : Set ℝ),
      |(∫ ϖ, ‖imagingFunctional3D (Real.sqrt η * 1) Bset
          (bornScatteredField3D D 1 (rescaledField ε n · ϖ) 1) c' (probingCurve η 0 1 c')‖ ^ 2 ∂P) -
        ε ^ 3 * (∫ s, fieldCovariance P n s) * ∫ y in D, ‖F c' y‖ ^ 2| ≤ ε ^ 3 * err ε := by
    intro c' hc'
    have hborn : ∀ ϖ : Ω, imagingFunctional3D (Real.sqrt η * 1) Bset
        (bornScatteredField3D D 1 (rescaledField ε n · ϖ) 1) c' (probingCurve η 0 1 c') =
        ∫ y in D, ((rescaledField ε n y ϖ - 1 : ℝ) : ℂ) * F c' y := fun ϖ ↦
      imagingFunctional3D_born_eq_of_bounded (Real.sqrt η * 1) hBset_eq.subset hD_bdd hD_meas 1 c'
        (by
          simp only [rescaledField_def]
          exact (isStationaryField_iff.mp hstat).1.comp
            ((measurable_const_smul ε⁻¹).prodMk measurable_const))
        (M := M_n) (by linarith [hnMin1, le_max_left (1 - nMin) (nMax - 1)])
        (fun y _ ↦ by rw [rescaledField_apply]; exact hM_n _ ϖ) hr0_pos hD_sep_r0
        (hz_sep c' hc')
    simp_rw [hborn]
    have hmom := incoherent_second_moment_bound hstat hmp hmean hM_n hC_int hD_meas hD_bdd
      hMF_nn hLF_nn (hF_bdd c' hc') (hF_lip c' hc') hε_pos (by norm_num : (0 : ℝ) < 2)
    rwa [htail, mul_zero, add_zero] at hmom
  refine ⟨Ω, instM, instAct, P, hProb, n, nMin, nMax, Φ, φ, D, B0set, 3 / 2, 1 / 2, 1, 1, 1, η, ε,
    c, hnMin, hnMin1, hnMax1, hrange, hmean, hact_meas, hstat, hmp, hφ_nn, hφ_anti, hmix, hφ_int,
    hΦ_nn, hΦ_anti, hC_le, hΦ_mom, hcov, hD_ne, hD_open, hD_meas, hD_bdd, hD_ax, hD_sep, hpc_mem,
    by norm_num, by norm_num, by rw [bandwidthInterval_def]; norm_num [B0set],
    one_pos, one_pos, one_pos, rfl, hη_pos, hη_1, hε_pos, hk_η.le, hlam_lt, hdiam_gt, hc_mem,
    setIntegral_Icc_sq_pos (by norm_num) (by norm_num), ?_⟩
  have h1 := hbound_c' 1 (Or.inl rfl); have h2 := hbound_c' c (Or.inr rfl)
  dsimp only [Bset] at h1 h2
  have hε3_pos : 0 < ε ^ 3 := pow_pos hε_pos 3
  have hgap : (ε ^ 3 * ∫ s, fieldCovariance P n s) * (∫ y in D, ‖F 1 y‖ ^ 2) + ε ^ 3 * err ε <
      (ε ^ 3 * ∫ s, fieldCovariance P n s) * (∫ y in D, ‖F c y‖ ^ 2) - ε ^ 3 * err ε := by
    have hk' : err ε < ((∫ s, fieldCovariance P n s) * (∫ y in D, ‖F c y‖ ^ 2) -
        (∫ s, fieldCovariance P n s) * (∫ y in D, ‖F 1 y‖ ^ 2)) / 2 := by
      dsimp only [ε]
      simpa only [mul_sub] using hk_err
    have hgap0 : (∫ s, fieldCovariance P n s) * (∫ y in D, ‖F 1 y‖ ^ 2) + err ε <
        (∫ s, fieldCovariance P n s) * (∫ y in D, ‖F c y‖ ^ 2) - err ε := by linarith
    calc
      (ε ^ 3 * ∫ s, fieldCovariance P n s) * (∫ y in D, ‖F 1 y‖ ^ 2) + ε ^ 3 * err ε
          = ε ^ 3 * ((∫ s, fieldCovariance P n s) * (∫ y in D, ‖F 1 y‖ ^ 2) + err ε) := by ring
      _ < ε ^ 3 * ((∫ s, fieldCovariance P n s) * (∫ y in D, ‖F c y‖ ^ 2) - err ε) :=
          mul_lt_mul_of_pos_left hgap0 hε3_pos
      _ = (ε ^ 3 * ∫ s, fieldCovariance P n s) * (∫ y in D, ‖F c y‖ ^ 2) - ε ^ 3 * err ε := by
          ring
  linarith [(abs_le.mp h1).2, (abs_le.mp h2).1, hgap]

end Papers.arxiv_2505_07566

end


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

public import Papers.arxiv_2505_07566.Defs
public import Papers.arxiv_2505_07566.SpeckleImaging
public import Papers.arxiv_2505_07566.StationaryMedium
public import Papers.arxiv_2505_07566.PoissonMedium
public import Papers.arxiv_2505_07566.FocalSpots
public import Papers.arxiv_2505_07566.LocalStationarity

public import Papers.arxiv_2505_07566.FourierPlancherel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Speckle Variance Estimator (`prop:esgtimatorvariance`)

Formalizes the 2D Fresnel $L^4$ Plancherel identity and strict unimodality at $\xi_2 = 0$, the
1D axial Plancherel identity and 2D rescaling for `speckleKernelBis`, the
$(c / c^\star)^4$-normalized paraxial speckle variance estimator
(`normalizedSpeckleKernelBis`, `prop_esgtimatorvariance_normalized_onAxis`,
`prop_esgtimatorvariance_normalized`), and the negative slope at $c = c^\star$
(`hasDerivAt_integral_norm_sq_speckleKernelBis_at`, `exists_lt_integral_norm_sq_speckleKernelBis`)
for `arXiv:2505.07566` (`L965--984`) under standard Lean axioms.

## Main declarations

* `fresnelAutoconv`, `fresnelAutoconv_def`, `fresnelAutoconv_apply`,
  `fresnelAperture_sq_eq_bochnerFourier`, `integrable_norm_fresnelAperture_pow_four`,
  `integral_norm_fresnelAperture_pow_four`: 2D Bochner--Fourier $L^4$ Plancherel identity for
  `fresnelAperture`.
* `integral_norm_fresnelAutoconv_sq_lt_zero`, `integral_norm_fresnelAperture_pow_four_lt_zero`,
  `integral_norm_fresnelAperture_pow_four_le_zero`, `integral_norm_fresnelAperture_pow_four_pos`,
  `hasDerivAt_integral_norm_fresnelAperture_pow_four_zero`: strict unimodality, positivity, and
  zero derivative at $\xi_2 = 0$.
* `integrable_norm_sq_speckleKernelBis`, `integral_norm_sq_speckleKernelBis_eq`: $L^2(\mathbb{R}^3)$
  integrability and Plancherel + 2D rescaling identity for `speckleKernelBis`.
* `normalizedSpeckleKernelBis`, `normalizedSpeckleKernelBis_def`,
  `normalizedSpeckleKernelBis_apply`, `prop_esgtimatorvariance_normalized_onAxis`,
  `prop_esgtimatorvariance_normalized`: $(c / c^\star)^4$-normalized variance estimator and strict
  global maximality at $c^\star$.
* `hasDerivAt_integral_norm_sq_speckleKernelBis_at`, `exists_lt_integral_norm_sq_speckleKernelBis`:
  strictly negative derivative at $c^\star$ and smaller-$c$ counterexample for the unnormalized
  speckle variance.
-/

public section
noncomputable section

namespace Papers.arxiv_2505_07566

open Filter Function InnerProductSpace MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal RealInnerProductSpace Topology

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
local notation "cexp" => Complex.exp
local notation "cI" => Complex.I
local notation "pMap" => paraxialMap
local notation "rTr" => rescaledTransverse

/-! ### 1. 2D Fresnel $L^4$ Plancherel Identity and Strict Unimodality at $\xi_2 = 0$ -/

/-- Quadratic-phase autocorrelation kernel on $[-1, 1]^2$ whose 2D Bochner--Fourier transform
yields $(2\pi)^{-1} \mathcal{G}(\xi_1, \xi_2)^2$. -/
def fresnelAutoconv (ξ2 : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∫ u in unitCubeTransverse 2,
    (unitCubeTransverse 2).indicator
      (fun v ↦ cexp (cI * (((‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 * ξ2 : ℝ) : ℂ))) (x - u)

/-- Unfolding identity for `fresnelAutoconv`. -/
theorem fresnelAutoconv_def (ξ2 : ℝ) :
    fresnelAutoconv ξ2 = fun x : EuclideanSpace ℝ (Fin 2) ↦
      ∫ u in unitCubeTransverse 2,
        (unitCubeTransverse 2).indicator
          (fun v ↦ cexp (cI * (((‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 * ξ2 : ℝ) : ℂ))) (x - u) := by
  ext x; rw [fresnelAutoconv]

/-- Pointwise unfolding identity for `fresnelAutoconv`. -/
@[simp, grind =] theorem fresnelAutoconv_apply (ξ2 : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fresnelAutoconv ξ2 x =
      ∫ u in unitCubeTransverse 2,
        (unitCubeTransverse 2).indicator
          (fun v ↦ cexp (cI * (((‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 * ξ2 : ℝ) : ℂ))) (x - u) := by
  rw [fresnelAutoconv]

private lemma measurableSet_unitCube2 : MeasurableSet (unitCubeTransverse 2) := by
  rw [show unitCubeTransverse 2 = ⋂ i : Fin 2, (fun u : E2 ↦ u i) ⁻¹' Icc (-1 : ℝ) 1 by
    ext u; simp [mem_unitCubeTransverse_iff]]
  exact (isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)).measurableSet

private lemma measurableSet_probeCube2 (ℓ : ℝ) : MeasurableSet (probeCube 2 ℓ) := by
  rw [show probeCube 2 ℓ = ⋂ i : Fin 2, (fun u : E2 ↦ u i) ⁻¹' Icc (-ℓ) ℓ by
    ext u; simp [mem_probeCube_iff]]
  exact (isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)).measurableSet

private lemma volume_probeCube2_lt_top (ℓ : ℝ) : volume (probeCube 2 ℓ) < ⊤ := by
  rw [show probeCube 2 ℓ = (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
      Icc (fun _ : Fin 2 ↦ -ℓ) (fun _ : Fin 2 ↦ ℓ) by
    ext u; simp only [mem_probeCube_iff, mem_preimage, mem_Icc, Pi.le_def]; exact forall_and,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
      isClosed_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top

private lemma norm_cexp_I_mul_real (a : ℝ) : ‖cexp (cI * (a : ℂ))‖ = 1 := by
  rw [mul_comm cI, Complex.norm_exp_ofReal_mul_I]

private lemma fresnelAutoconv_eq_zero_of_notMem (ξ2 : ℝ) {x : E2} (hx : x ∉ probeCube 2 2) :
    fresnelAutoconv ξ2 x = 0 := by
  rw [fresnelAutoconv_apply]
  refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
  have hnot : x - u ∉ unitCubeTransverse 2 := fun hxu ↦ hx (mem_probeCube_iff.mpr fun i ↦ by
    obtain ⟨hi1, hi2⟩ := (mem_unitCubeTransverse_iff.mp hu) i
    obtain ⟨hi3, hi4⟩ := (mem_unitCubeTransverse_iff.mp hxu) i
    simp only [PiLp.sub_apply] at hi3 hi4; exact ⟨by linarith, by linarith⟩)
  simp [hnot]

private lemma norm_fresnelAutoconv_le (ξ2 : ℝ) (x : E2) : ‖fresnelAutoconv ξ2 x‖ ≤ 4 := by
  rw [fresnelAutoconv_apply]
  have hlt : volume (unitCubeTransverse 2) < ⊤ :=
    (volume_unitCubeTransverse 2).trans_lt (ENNReal.pow_lt_top (by norm_num))
  refine (norm_setIntegral_le_of_norm_le_const hlt (C := 1) fun u _ ↦ ?_).trans_eq ?_
  · rw [norm_indicator_eq_indicator_norm]
    exact indicator_le' (fun _ _ ↦ (norm_cexp_I_mul_real _).le) (fun _ _ ↦ zero_le_one) _
  · rw [volume_real_unitCubeTransverse]; norm_num

private lemma stronglyMeasurable_fresnelAutoconv (ξ2 : ℝ) :
    StronglyMeasurable (fresnelAutoconv ξ2) := by
  let H : E2 × E2 → ℂ := fun p ↦ (unitCubeTransverse 2).indicator
    (fun v ↦ cexp (cI * (((‖p.2‖ ^ 2 + ‖v‖ ^ 2) / 2 * ξ2 : ℝ) : ℂ))) (p.1 - p.2)
  have hH : Measurable H := by
    classical
    simp only [H, indicator]
    exact Measurable.ite ((measurable_fst.sub measurable_snd) measurableSet_unitCube2)
      (by fun_prop) measurable_const
  have hlt : volume (unitCubeTransverse 2) < ⊤ :=
    (volume_unitCubeTransverse 2).trans_lt (ENNReal.pow_lt_top (by norm_num))
  have _ : IsFiniteMeasure (volume.restrict (unitCubeTransverse 2)) := ⟨by simp [hlt]⟩
  simpa [fresnelAutoconv_def, H] using hH.stronglyMeasurable.integral_prod_right'

private lemma integrable_fresnelAutoconv (ξ2 : ℝ) : Integrable (fresnelAutoconv ξ2) volume := by
  have _ : IsFiniteMeasure (volume.restrict (probeCube 2 2)) := ⟨by simp [volume_probeCube2_lt_top]⟩
  have hon : IntegrableOn (fresnelAutoconv ξ2) (probeCube 2 2) volume :=
    Integrable.of_bound ((stronglyMeasurable_fresnelAutoconv ξ2).aestronglyMeasurable.mono_measure
      Measure.restrict_le_self) 4 (.of_forall fun x ↦ norm_fresnelAutoconv_le ξ2 x)
  exact (integrableOn_iff_integrable_of_support_subset fun x hx ↦
    by_contra fun hnot ↦ hx (fresnelAutoconv_eq_zero_of_notMem ξ2 hnot)).mp hon

private lemma memLp_fresnelAutoconv_two (ξ2 : ℝ) : MemLp (fresnelAutoconv ξ2) 2 volume := by
  have hsq : Integrable (fun x : E2 ↦ ‖fresnelAutoconv ξ2 x‖ ^ 2) volume := by
    have _ : IsFiniteMeasure (volume.restrict (probeCube 2 2)) :=
      ⟨by simp [volume_probeCube2_lt_top]⟩
    have hon : IntegrableOn (fun x : E2 ↦ ‖fresnelAutoconv ξ2 x‖ ^ 2) (probeCube 2 2) volume :=
      Integrable.of_bound ((stronglyMeasurable_fresnelAutoconv ξ2).norm.pow 2
        |>.aestronglyMeasurable.mono_measure Measure.restrict_le_self) 16 (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact (pow_le_pow_left₀ (norm_nonneg _) (norm_fresnelAutoconv_le ξ2 x) 2).trans_eq
          (by norm_num))
    exact (integrableOn_iff_integrable_of_support_subset fun x hx ↦ by_contra fun hnot ↦ hx <| by
      rw [fresnelAutoconv_eq_zero_of_notMem ξ2 hnot]; norm_num).mp hon
  exact (memLp_two_iff_integrable_sq_norm
    (integrable_fresnelAutoconv ξ2).aestronglyMeasurable).mpr hsq

/-- Fourier-transform identity relating $\mathcal{G}(\xi_1, \xi_2)^2$ to the 2D
`bochnerFourier` transform of `fresnelAutoconv ξ2`. -/
theorem fresnelAperture_sq_eq_bochnerFourier (ξ1 : EuclideanSpace ℝ (Fin 2)) (ξ2 : ℝ) :
    fresnelAperture ξ1 ξ2 ^ 2 =
      (2 * Real.pi : ℂ) * bochnerFourier (fresnelAutoconv ξ2) ξ1 := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hpre : (2 * Real.pi : ℂ) *
      (((2 * Real.pi) ^ (-(Module.finrank ℝ E2 : ℝ) / 2) : ℝ) : ℂ) = 1 := by
    rw [finrank_euclideanSpace_fin, show -((2 : ℕ) : ℝ) / 2 = (-1 : ℝ) by norm_num,
      Real.rpow_neg_one]
    push_cast; exact mul_inv_cancel₀ (by exact_mod_cast hpi)
  rw [bochnerFourier_apply, Complex.real_smul, ← mul_assoc, hpre, one_mul]
  have hsupp : ∫ x : E2, cexp (-(⟪x, ξ1⟫_ℝ : ℂ) * cI) * fresnelAutoconv ξ2 x =
      ∫ x in probeCube 2 2, cexp (-(⟪x, ξ1⟫_ℝ : ℂ) * cI) * fresnelAutoconv ξ2 x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [fresnelAutoconv_eq_zero_of_notMem ξ2 hx, mul_zero]).symm
  simp_rw [smul_eq_mul]; rw [hsupp]; classical
  let Q := unitCubeTransverse 2; let P := probeCube 2 2
  let μQ : Measure E2 := volume.restrict Q; let μP : Measure E2 := volume.restrict P
  have hQ_lt : volume Q < ⊤ :=
    (volume_unitCubeTransverse 2).trans_lt (ENNReal.pow_lt_top (by norm_num))
  have _ : IsFiniteMeasure μQ := ⟨by simp [μQ, hQ_lt]⟩
  have _ : IsFiniteMeasure μP := ⟨by simpa [μP] using volume_probeCube2_lt_top 2⟩
  let K : E2 × E2 → ℂ := fun p ↦ cexp (-(⟪p.1, ξ1⟫_ℝ : ℂ) * cI) *
    Q.indicator (fun v ↦ cexp (cI * (((‖p.2‖ ^ 2 + ‖v‖ ^ 2) / 2 * ξ2 : ℝ) : ℂ))) (p.1 - p.2)
  have hK_meas : Measurable K := by
    simp only [K, indicator]
    exact Measurable.mul (by fun_prop) (Measurable.ite
      ((measurable_fst.sub measurable_snd) measurableSet_unitCube2) (by fun_prop) measurable_const)
  have hK_int : Integrable K (μP.prod μQ) := by
    refine Integrable.of_bound hK_meas.aestronglyMeasurable 1 (.of_forall fun p ↦ ?_)
    dsimp only [K]
    rw [norm_mul, show -(⟪p.1, ξ1⟫_ℝ : ℂ) * cI = cI * ((-(⟪p.1, ξ1⟫_ℝ) : ℝ) : ℂ) by
      push_cast; ring, norm_cexp_I_mul_real, one_mul, norm_indicator_eq_indicator_norm]
    exact indicator_le' (fun _ _ ↦ (norm_cexp_I_mul_real _).le) (fun _ _ ↦ zero_le_one) _
  have hL : ∫ x in P, cexp (-(⟪x, ξ1⟫_ℝ : ℂ) * cI) * fresnelAutoconv ξ2 x =
      ∫ u in Q, ∫ x in P, K (x, u) := by
    have h1 : ∫ x in P, cexp (-(⟪x, ξ1⟫_ℝ : ℂ) * cI) * fresnelAutoconv ξ2 x =
        ∫ x, (∫ u, K (x, u) ∂μQ) ∂μP := integral_congr_ae (.of_forall fun x ↦ by
      dsimp only; rw [fresnelAutoconv_apply, ← integral_const_mul])
    rw [h1, ← integral_prod _ hK_int, integral_prod_symm _ hK_int]
  let g : E2 → ℂ := fun u ↦ cexp (-cI * ((⟪u, ξ1⟫_ℝ : ℝ) : ℂ) + cI * ((‖u‖ ^ 2 / 2 * ξ2 : ℝ) : ℂ))
  have hin : ∀ u ∈ Q, ∫ x in P, K (x, u) = g u * fresnelAperture ξ1 ξ2 := fun u hu ↦ by
    rw [← integral_indicator (measurableSet_probeCube2 2), ← integral_add_left_eq_self _ u]
    have heq : (fun v : E2 ↦ P.indicator (fun x ↦ K (x, u)) (u + v)) =
        Q.indicator (fun v ↦ g u * g v) := by
      ext v; by_cases hv : v ∈ Q
      · have huv : u + v ∈ P := mem_probeCube_iff.mpr fun i ↦ by
          obtain ⟨hu1, hu2⟩ := (mem_unitCubeTransverse_iff.mp hu) i
          obtain ⟨hv1, hv2⟩ := (mem_unitCubeTransverse_iff.mp hv) i
          simp only [PiLp.add_apply]; exact ⟨by linarith, by linarith⟩
        rw [indicator_of_mem huv, indicator_of_mem hv]
        simp only [K, add_sub_cancel_left, indicator_of_mem hv, g, ← Complex.exp_add]
        congr 1; rw [inner_add_left]; push_cast; ring
      · rw [indicator_of_notMem hv]; by_cases huv : u + v ∈ P <;> simp [K, huv, hv]
    rw [heq, integral_indicator measurableSet_unitCube2, integral_const_mul, fresnelAperture_apply]
  have houter : ∫ u in Q, ∫ x in P, K (x, u) = ∫ u in Q, g u * fresnelAperture ξ1 ξ2 :=
    setIntegral_congr_fun measurableSet_unitCube2 hin
  rw [hL, houter, integral_mul_const, fresnelAperture_apply, sq]

/-- $L^4(\mathbb{R}^2)$ integrability of $\xi_1 \mapsto \mathcal{G}(\xi_1, \xi_2)$. -/
theorem integrable_norm_fresnelAperture_pow_four (ξ2 : ℝ) :
    Integrable (fun ξ1 : EuclideanSpace ℝ (Fin 2) ↦ ‖fresnelAperture ξ1 ξ2‖ ^ 4) volume := by
  have h2 := memLp_bochnerFourier_two (integrable_fresnelAutoconv ξ2) (memLp_fresnelAutoconv_two ξ2)
  have hsq : Integrable (fun ξ1 : E2 ↦ ‖bochnerFourier (fresnelAutoconv ξ2) ξ1‖ ^ 2)
      volume := (memLp_two_iff_integrable_sq_norm h2.aestronglyMeasurable).mp h2
  refine (hsq.const_mul ((2 * Real.pi) ^ 2)).congr (.of_forall fun ξ1 ↦ ?_)
  dsimp only
  rw [show ‖fresnelAperture ξ1 ξ2‖ ^ 4 = ‖fresnelAperture ξ1 ξ2 ^ 2‖ ^ 2 by rw [norm_pow]; ring,
    fresnelAperture_sq_eq_bochnerFourier, norm_mul, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]; ring

/-- Plancherel $L^4(\mathbb{R}^2)$ identity for `fresnelAperture`:
$\int_{\mathbb{R}^2} \lVert \mathcal{G}(\xi_1, \xi_2) \rVert^4\,\mathrm{d}\xi_1 =
(2\pi)^2 \int_{\mathbb{R}^2} \lVert \mathrm{fresnelAutoconv}(\xi_2, x) \rVert^2\,\mathrm{d}x$. -/
theorem integral_norm_fresnelAperture_pow_four (ξ2 : ℝ) :
    ∫ ξ1 : EuclideanSpace ℝ (Fin 2), ‖fresnelAperture ξ1 ξ2‖ ^ 4 =
      (2 * Real.pi) ^ 2 * ∫ x : EuclideanSpace ℝ (Fin 2), ‖fresnelAutoconv ξ2 x‖ ^ 2 := by
  have heq : (fun ξ1 : E2 ↦ ‖fresnelAperture ξ1 ξ2‖ ^ 4) =
      fun ξ1 ↦ (2 * Real.pi) ^ 2 * ‖bochnerFourier (fresnelAutoconv ξ2) ξ1‖ ^ 2 := by
    ext ξ1
    rw [show ‖fresnelAperture ξ1 ξ2‖ ^ 4 = ‖fresnelAperture ξ1 ξ2 ^ 2‖ ^ 2 by rw [norm_pow]; ring,
      fresnelAperture_sq_eq_bochnerFourier, norm_mul, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
  rw [heq, integral_const_mul, integral_norm_sq_bochnerFourier_eq (integrable_fresnelAutoconv ξ2)
    (memLp_fresnelAutoconv_two ξ2)]

private lemma fresnelAutoconv_zero_eq (x : E2) :
    fresnelAutoconv 0 x = ((∫ u in unitCubeTransverse 2,
      (unitCubeTransverse 2).indicator (fun _ : E2 ↦ (1 : ℝ)) (x - u) : ℝ) : ℂ) := by
  rw [fresnelAutoconv_apply, show (fun u : E2 ↦ (unitCubeTransverse 2).indicator
      (fun v ↦ cexp (cI * (((‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 * 0 : ℝ) : ℂ))) (x - u)) =
      fun u ↦ (((unitCubeTransverse 2).indicator (fun _ : E2 ↦ (1 : ℝ)) (x - u) : ℝ) : ℂ) from
    funext fun u ↦ by by_cases h : x - u ∈ unitCubeTransverse 2 <;> simp [h]]
  simpa only [← Complex.coe_algebraMap] using integral_ofReal

private lemma fresnelAutoconv_zero_re_nonneg (x : E2) :
    0 ≤ ∫ u in unitCubeTransverse 2,
      (unitCubeTransverse 2).indicator (fun _ : E2 ↦ (1 : ℝ)) (x - u) :=
  setIntegral_nonneg measurableSet_unitCube2 fun _ _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _

private lemma norm_fresnelAutoconv_le_zero (ξ2 : ℝ) (x : E2) :
    ‖fresnelAutoconv ξ2 x‖ ≤ ‖fresnelAutoconv 0 x‖ := by
  rw [fresnelAutoconv_apply, fresnelAutoconv_zero_eq, Complex.norm_real,
    Real.norm_of_nonneg (fresnelAutoconv_zero_re_nonneg x)]
  have hlt : volume (unitCubeTransverse 2) < ⊤ :=
    (volume_unitCubeTransverse 2).trans_lt (ENNReal.pow_lt_top (by norm_num))
  have _ : IsFiniteMeasure (volume.restrict (unitCubeTransverse 2)) := ⟨by simp [hlt]⟩
  have hInd : IntegrableOn (fun u : E2 ↦
      (unitCubeTransverse 2).indicator (fun _ : E2 ↦ (1 : ℝ)) (x - u))
      (unitCubeTransverse 2) volume := by
    refine Integrable.of_bound ?_ 1 (.of_forall fun u ↦ ?_)
    · exact ((measurable_const.indicator measurableSet_unitCube2).comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
      exact indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) _
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (.of_forall fun _ ↦ norm_nonneg _) hInd (.of_forall fun u ↦ ?_))
  dsimp only; rw [norm_indicator_eq_indicator_norm]
  by_cases h : x - u ∈ unitCubeTransverse 2
  · rw [indicator_of_mem h, indicator_of_mem h]; exact (norm_cexp_I_mul_real _).le
  · simp [h]

private lemma integrable_norm_fresnelAutoconv_sq (ξ2 : ℝ) :
    Integrable (fun x : E2 ↦ ‖fresnelAutoconv ξ2 x‖ ^ 2) volume :=
  (memLp_two_iff_integrable_sq_norm
    (integrable_fresnelAutoconv ξ2).aestronglyMeasurable).mp (memLp_fresnelAutoconv_two ξ2)

private lemma norm_ball_integral_cexp_lt {ξ2 : ℝ} (hξ2 : ξ2 ≠ 0) {x : E2}
    (_hx : x ∈ Metric.ball (0 : E2) (1 / 2)) :
    ‖∫ u in Metric.ball (0 : E2) (1 / 2),
        cexp (cI * (((‖u‖ ^ 2 + ‖x - u‖ ^ 2) / 2 * ξ2 : ℝ) : ℂ))‖ <
      volume.real (Metric.ball (0 : E2) (1 / 2)) := by
  let U : Set E2 := Metric.ball (0 : E2) (1 / 2)
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hU_lt : volume U < ⊤ := Metric.isBounded_ball.measure_lt_top
  let f : E2 → ℂ := fun u ↦ cexp (cI * (((‖u‖ ^ 2 + ‖x - u‖ ^ 2) / 2 * ξ2 : ℝ) : ℂ))
  have hf_cont : Continuous f := by dsimp only [f]; fun_prop
  rcases ae_eq_const_or_norm_setIntegral_lt_of_norm_le_const hU_lt.ne
      (.of_forall fun u ↦ (norm_cexp_I_mul_real _).le) with hae | hlt
  · exfalso
    have heqU : EqOn f (const _ (⨍ u in U, f u)) U :=
      Measure.eqOn_open_of_ae_eq hae hU_open hf_cont.continuousOn continuousOn_const
    have hconst : ∀ u ∈ U, f u = f 0 := fun u hu ↦
      (heqU hu).trans (heqU (Metric.mem_ball_self (by norm_num))).symm
    let e0 : E2 := EuclideanSpace.single (0 : Fin 2) 1
    have he0_norm : ‖e0‖ = 1 := by simp [e0]
    have hmem_ray : ∀ t ∈ Ioo (-1 / 2 : ℝ) (1 / 2), t • e0 ∈ U := fun t ht ↦ by
      rw [mem_ball_zero_iff, norm_smul, he0_norm, mul_one, Real.norm_eq_abs]
      exact abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩
    let ψ : ℝ → ℝ := fun t ↦ (‖t • e0‖ ^ 2 + ‖x - t • e0‖ ^ 2) / 2 * ξ2
    have hψ_eq : ∀ t : ℝ, ψ t = (t ^ 2 - t * x 0 + ‖x‖ ^ 2 / 2) * ξ2 := fun t ↦ by
      have hin : ⟪x, e0⟫_ℝ = x 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e0]
      have hn1 : ‖t • e0‖ ^ 2 = t ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, he0_norm, mul_one, sq_abs]
      have hn2 : ‖x - t • e0‖ ^ 2 = ‖x‖ ^ 2 - 2 * t * x 0 + t ^ 2 := by
        rw [norm_sub_sq_real, real_inner_smul_right, hin, hn1]; ring
      dsimp only [ψ]; rw [hn1, hn2]; ring
    have hderiv_ψ : ∀ t : ℝ, HasDerivAt ψ ((2 * t - x 0) * ξ2) t := fun t ↦ by
      rw [show ψ = fun s ↦ (s ^ 2 - s * x 0 + ‖x‖ ^ 2 / 2) * ξ2 from funext hψ_eq]
      exact (((((hasDerivAt_pow 2 t).sub ((hasDerivAt_id t).mul_const (x 0))).add_const
        (‖x‖ ^ 2 / 2)).mul_const ξ2)).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
    have hderiv_f : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ f (s • e0))
        (f (t • e0) * (cI * (((2 * t - x 0) * ξ2 : ℝ) : ℂ))) t := fun t ↦
      (Complex.hasDerivAt_exp _).comp t ((hderiv_ψ t).ofReal_comp.const_mul cI)
    have h0_eq : ∀ t ∈ Ioo (-1 / 2 : ℝ) (1 / 2), (2 * t - x 0) * ξ2 = 0 := fun t ht ↦ by
      have hd0 := (hasDerivAt_const t (f 0)).congr_of_eventuallyEq (Filter.eventually_of_mem
        (isOpen_Ioo.mem_nhds ht) fun s hs ↦ hconst _ (hmem_ray s hs))
      rcases mul_eq_zero.mp ((hderiv_f t).unique hd0) with hexp | hmul
      · exact absurd hexp (Complex.exp_ne_zero _)
      · exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left Complex.I_ne_zero)
    have hp := h0_eq (1 / 4) ⟨by norm_num, by norm_num⟩
    have hm := h0_eq (-1 / 4) ⟨by norm_num, by norm_num⟩
    exact hξ2 (by linarith)
  · dsimp only [U, f] at hlt; simpa [mul_one] using hlt

private lemma norm_fresnelAutoconv_lt_zero_of_mem_ball {ξ2 : ℝ} (hξ2 : ξ2 ≠ 0) {x : E2}
    (hx : x ∈ Metric.ball (0 : E2) (1 / 2)) :
    ‖fresnelAutoconv ξ2 x‖ < ‖fresnelAutoconv 0 x‖ := by
  let Q := unitCubeTransverse 2; let U : Set E2 := Metric.ball (0 : E2) (1 / 2)
  have hU_sub : U ⊆ Q := fun u hu ↦ mem_unitCubeTransverse_iff.mpr fun i ↦
    abs_le.mp ((Real.norm_eq_abs (u i) ▸ PiLp.norm_apply_le u i).trans
      (by linarith [mem_ball_zero_iff.mp hu]))
  have hxU_sub : ∀ u ∈ U, x - u ∈ Q := fun u hu ↦ mem_unitCubeTransverse_iff.mpr fun i ↦
    abs_le.mp ((Real.norm_eq_abs ((x - u) i) ▸ PiLp.norm_apply_le (x - u) i).trans
      ((norm_sub_le x u).trans (by linarith [mem_ball_zero_iff.mp hx, mem_ball_zero_iff.mp hu])))
  have hQ_lt : volume Q < ⊤ :=
    (volume_unitCubeTransverse 2).trans_lt (ENNReal.pow_lt_top (by norm_num))
  have _ : IsFiniteMeasure (volume.restrict Q) := ⟨by simp [hQ_lt]⟩
  have hU_meas : MeasurableSet U := Metric.isOpen_ball.measurableSet
  let g : E2 → ℂ := fun u ↦ Q.indicator
    (fun v ↦ cexp (cI * (((‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 * ξ2 : ℝ) : ℂ))) (x - u)
  let g0 : E2 → ℝ := fun u ↦ Q.indicator (fun _ : E2 ↦ (1 : ℝ)) (x - u)
  have hg_int : IntegrableOn g Q volume := by
    refine Integrable.of_bound ?_ 1 (.of_forall fun u ↦ ?_)
    · classical
      simp only [g, indicator]
      exact (Measurable.ite ((measurable_const.sub measurable_id) measurableSet_unitCube2)
        (by fun_prop) measurable_const).aestronglyMeasurable
    · rw [norm_indicator_eq_indicator_norm]
      exact indicator_le' (fun _ _ ↦ (norm_cexp_I_mul_real _).le) (fun _ _ ↦ zero_le_one) _
  have hg0_int : IntegrableOn g0 Q volume := by
    refine Integrable.of_bound ?_ 1 (.of_forall fun u ↦ ?_)
    · exact ((measurable_const.indicator measurableSet_unitCube2).comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
      exact indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) _
  have hsplit := integral_inter_add_sdiff hU_meas hg_int
  have hsplit0 := integral_inter_add_sdiff hU_meas hg0_int
  rw [inter_eq_self_of_subset_right hU_sub] at hsplit hsplit0
  have hU_eq : ∫ u in U, g u =
      ∫ u in U, cexp (cI * (((‖u‖ ^ 2 + ‖x - u‖ ^ 2) / 2 * ξ2 : ℝ) : ℂ)) :=
    setIntegral_congr_fun hU_meas fun u hu ↦ indicator_of_mem (hxU_sub u hu) _
  have hU0_eq : ∫ u in U, g0 u = volume.real U := by
    rw [setIntegral_congr_fun hU_meas fun u hu ↦ indicator_of_mem (hxU_sub u hu) _,
      setIntegral_const, smul_eq_mul, mul_one]
  have hdiff_le : ‖∫ u in Q \ U, g u‖ ≤ ∫ u in Q \ U, g0 u := by
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (.of_forall fun _ ↦ norm_nonneg _) (hg0_int.mono_set sdiff_subset) (.of_forall fun u ↦ ?_))
    dsimp only [g, g0]; rw [norm_indicator_eq_indicator_norm]
    by_cases h : x - u ∈ Q
    · rw [indicator_of_mem h, indicator_of_mem h]; exact (norm_cexp_I_mul_real _).le
    · simp [h]
  rw [fresnelAutoconv_apply, fresnelAutoconv_zero_eq, Complex.norm_real,
    Real.norm_of_nonneg (fresnelAutoconv_zero_re_nonneg x)]
  change ‖∫ u in Q, g u‖ < ∫ u in Q, g0 u
  rw [← hsplit, ← hsplit0, hU_eq, hU0_eq]
  calc ‖(∫ u in U, cexp (cI * (((‖u‖ ^ 2 + ‖x - u‖ ^ 2) / 2 * ξ2 : ℝ) : ℂ))) +
        ∫ u in Q \ U, g u‖
      ≤ ‖∫ u in U, cexp (cI * (((‖u‖ ^ 2 + ‖x - u‖ ^ 2) / 2 * ξ2 : ℝ) : ℂ))‖ +
          ‖∫ u in Q \ U, g u‖ := norm_add_le _ _
    _ < volume.real U + ∫ u in Q \ U, g0 u :=
        add_lt_add_of_lt_of_le (norm_ball_integral_cexp_lt hξ2 hx) hdiff_le

/-- Strict unimodality of the $L^2$ norm of `fresnelAutoconv ξ2` at $\xi_2 = 0$. -/
theorem integral_norm_fresnelAutoconv_sq_lt_zero {ξ2 : ℝ} (hξ2 : ξ2 ≠ 0) :
    ∫ x : EuclideanSpace ℝ (Fin 2), ‖fresnelAutoconv ξ2 x‖ ^ 2 <
      ∫ x : EuclideanSpace ℝ (Fin 2), ‖fresnelAutoconv 0 x‖ ^ 2 := by
  have hdiff_pos : 0 < ∫ x : E2, (‖fresnelAutoconv 0 x‖ ^ 2 - ‖fresnelAutoconv ξ2 x‖ ^ 2) := by
    rw [integral_pos_iff_support_of_nonneg_ae (.of_forall fun x ↦ sub_nonneg.mpr
        (pow_le_pow_left₀ (norm_nonneg _) (norm_fresnelAutoconv_le_zero ξ2 x) 2))
      ((integrable_norm_fresnelAutoconv_sq 0).sub (integrable_norm_fresnelAutoconv_sq ξ2))]
    have hsub : Metric.ball (0 : E2) (1 / 2) ⊆
        Function.support (fun x : E2 ↦ ‖fresnelAutoconv 0 x‖ ^ 2 - ‖fresnelAutoconv ξ2 x‖ ^ 2) :=
      fun x hx ↦ ne_of_gt (sub_pos.mpr (pow_lt_pow_left₀
        (norm_fresnelAutoconv_lt_zero_of_mem_ball hξ2 hx) (norm_nonneg _) (by norm_num)))
    exact (Metric.measure_ball_pos volume (0 : E2) (by norm_num)).trans_le (measure_mono hsub)
  have hsub_eq := integral_sub (integrable_norm_fresnelAutoconv_sq 0)
    (integrable_norm_fresnelAutoconv_sq ξ2)
  linarith

/-- Strict unimodality at $\xi_2 = 0$ of $\int_{\mathbb{R}^2} \lVert \mathcal{G}(\xi_1, \xi_2)
\rVert^4\,\mathrm{d}\xi_1$ for all $\xi_2 \ne 0$. -/
theorem integral_norm_fresnelAperture_pow_four_lt_zero {ξ2 : ℝ} (hξ2 : ξ2 ≠ 0) :
    ∫ ξ1 : EuclideanSpace ℝ (Fin 2), ‖fresnelAperture ξ1 ξ2‖ ^ 4 <
      ∫ ξ1 : EuclideanSpace ℝ (Fin 2), ‖fresnelAperture ξ1 0‖ ^ 4 := by
  rw [integral_norm_fresnelAperture_pow_four, integral_norm_fresnelAperture_pow_four]
  exact mul_lt_mul_of_pos_left (integral_norm_fresnelAutoconv_sq_lt_zero hξ2) (by positivity)

/-- Global upper bound at $\xi_2 = 0$ of $\int_{\mathbb{R}^2} \lVert \mathcal{G}(\xi_1, \xi_2)
\rVert^4\,\mathrm{d}\xi_1$. -/
theorem integral_norm_fresnelAperture_pow_four_le_zero (ξ2 : ℝ) :
    ∫ ξ1 : EuclideanSpace ℝ (Fin 2), ‖fresnelAperture ξ1 ξ2‖ ^ 4 ≤
      ∫ ξ1 : EuclideanSpace ℝ (Fin 2), ‖fresnelAperture ξ1 0‖ ^ 4 := by
  by_cases h : ξ2 = 0
  · rw [h]
  · exact (integral_norm_fresnelAperture_pow_four_lt_zero h).le

/-- Strict positivity of $\int_{\mathbb{R}^2} \lVert \mathcal{G}(\xi_1, \xi_2) \rVert^4\,
\mathrm{d}\xi_1$ for every $\xi_2 \in \mathbb{R}$. -/
theorem integral_norm_fresnelAperture_pow_four_pos (ξ2 : ℝ) :
    0 < ∫ ξ1 : EuclideanSpace ℝ (Fin 2), ‖fresnelAperture ξ1 ξ2‖ ^ 4 := by
  have hcont : Continuous (fun ξ1 : E2 ↦ fresnelAperture ξ1 ξ2) :=
    continuous_fresnelAperture_comp continuous_id continuous_const
  have hne : ∃ ξ1 : E2, fresnelAperture ξ1 ξ2 ≠ 0 := by
    by_contra hzero; push Not at hzero
    have hI4_zero : ∫ ξ1 : E2, ‖fresnelAperture ξ1 ξ2‖ ^ 4 = 0 := by simp [hzero]
    rw [integral_norm_fresnelAperture_pow_four] at hI4_zero
    have hL2_zero : ∫ x : E2, ‖fresnelAutoconv ξ2 x‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hI4_zero).resolve_left (by positivity)
    have hae : (fun x : E2 ↦ ‖fresnelAutoconv ξ2 x‖ ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
        (integrable_norm_fresnelAutoconv_sq ξ2)).mp hL2_zero
    let Q := unitCubeTransverse 2
    let r : ℝ := min (1 / 2 : ℝ) (1 / (32 * (|ξ2| + 1)))
    have hr_pos : 0 < r := by positivity
    let x0 : E2 := WithLp.toLp 2 fun _ : Fin 2 ↦ 2 - r
    have hxB : ∃ x ∈ Metric.ball x0 (r / 4), ‖fresnelAutoconv ξ2 x‖ ^ 2 = 0 := by
      by_contra hno; push Not at hno
      have h0 : volume {x : E2 | ‖fresnelAutoconv ξ2 x‖ ^ 2 ≠ 0} = 0 := ae_iff.mp hae
      exact (Metric.measure_ball_pos volume x0 (by positivity)).ne'
        (le_antisymm ((measure_mono (fun x hx ↦ hno x hx)).trans h0.le) zero_le)
    rcases hxB with ⟨x, hxB, hfx0⟩
    have hfx : fresnelAutoconv ξ2 x = 0 := by simpa using sq_eq_zero_iff.mp hfx0
    have hdist : ∀ i : Fin 2, x i ∈ Ioo (2 - 5 * r / 4) (2 - 3 * r / 4) := fun i ↦ by
      have := (Real.norm_eq_abs ((x - x0) i)).symm.trans_le (PiLp.norm_apply_le (x - x0) i)
      obtain ⟨hl, hr⟩ := abs_lt.mp (by simpa [x0] using this.trans_lt (mem_ball_iff_norm.mp hxB))
      exact ⟨by linarith, by linarith⟩
    let S : Set E2 := {u | ∀ i : Fin 2, u i ∈ Icc (1 - 3 * r / 4) 1}
    have hS_meas : MeasurableSet S := by
      rw [show S = ⋂ i : Fin 2, (fun u : E2 ↦ u i) ⁻¹' Icc (1 - 3 * r / 4) 1 by ext u; simp [S]]
      exact (isClosed_iInter fun i ↦
        isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)).measurableSet
    have hS_sub_Q : S ⊆ Q := fun u hu ↦ mem_unitCubeTransverse_iff.mpr fun i ↦
      ⟨by linarith [(hu i).1, (min_le_left _ _ : r ≤ 1 / 2)], (hu i).2⟩
    have hS_sub_xu : ∀ u ∈ S, x - u ∈ Q := fun u hu ↦ mem_unitCubeTransverse_iff.mpr fun i ↦ by
      have hi := hu i; have hxi := hdist i; have hr1 : r ≤ 1 / 2 := min_le_left _ _
      simp only [PiLp.sub_apply]; exact ⟨by linarith [hi.2, hxi.1], by linarith [hi.1, hxi.2]⟩
    have hS_pos : 0 < volume.real S := by
      have heq : S = (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
          Icc (fun _ : Fin 2 ↦ 1 - 3 * r / 4) (fun _ : Fin 2 ↦ (1 : ℝ)) := by
        ext u; simp only [S, mem_ofPred_eq, mem_preimage, mem_Icc, Pi.le_def]; exact forall_and
      rw [Measure.real, heq,
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
          isClosed_Icc.nullMeasurableSet, Real.volume_Icc_pi, Fin.prod_univ_two,
        show (1 : ℝ) - (1 - 3 * r / 4) = 3 * r / 4 by ring,
        ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity)]
      positivity
    let v0 : E2 := WithLp.toLp 2 fun _ : Fin 2 ↦ 1
    let θ0 := (‖v0‖ ^ 2 + ‖x - v0‖ ^ 2) / 2 * ξ2
    let c0 : ℂ := cexp (cI * (θ0 : ℂ))
    have hc0_inv : c0⁻¹ = cexp (cI * ((-θ0 : ℝ) : ℂ)) := by
      dsimp only [c0]; rw [← Complex.exp_neg]; congr 1; push_cast; ring
    have hQ_lt : volume Q < ⊤ :=
      (volume_unitCubeTransverse 2).trans_lt (ENNReal.pow_lt_top (by norm_num))
    let hfun : E2 → ℂ := fun u ↦ c0⁻¹ * Q.indicator
      (fun v ↦ cexp (cI * (((‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 * ξ2 : ℝ) : ℂ))) (x - u)
    have h_phase_le : ∀ u ∈ Q, x - u ∈ Q →
        |((‖u‖ ^ 2 + ‖x - u‖ ^ 2) / 2 * ξ2) - θ0| ≤ 1 / 2 := fun u hu hxu ↦ by
      have hu_rng : ∀ i : Fin 2, 1 - 5 * r / 4 ≤ u i ∧ u i ≤ 1 := fun i ↦ by
        have hxui := (mem_unitCubeTransverse_iff.mp hxu) i; simp only [PiLp.sub_apply] at hxui
        exact ⟨by linarith [(hdist i).1, hxui.2], ((mem_unitCubeTransverse_iff.mp hu) i).2⟩
      have hsq_diff : ∀ a b : E2, (∀ i : Fin 2, |a i - b i| ≤ 5 * r / 4 ∧ |a i + b i| ≤ 2) →
          |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ 5 * r := fun a b hab ↦ by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_two, Fin.sum_univ_two]
        have hd : ∀ i : Fin 2, |a i ^ 2 - b i ^ 2| ≤ 5 * r / 2 := fun i ↦ by
          rw [show a i ^ 2 - b i ^ 2 = (a i - b i) * (a i + b i) by ring, abs_mul]
          exact (mul_le_mul (hab i).1 (hab i).2 (abs_nonneg _) (by positivity)).trans_eq
            (by ring)
        rw [show a 0 ^ 2 + a 1 ^ 2 - (b 0 ^ 2 + b 1 ^ 2) =
            (a 0 ^ 2 - b 0 ^ 2) + (a 1 ^ 2 - b 1 ^ 2) by ring]
        exact (abs_add_le _ _).trans (by linarith [hd 0, hd 1])
      have hu_norm_diff : |‖u‖ ^ 2 - ‖v0‖ ^ 2| ≤ 5 * r := hsq_diff u v0 fun i ↦ by
        have hi := hu_rng i; have hr1 : r ≤ 1 / 2 := min_le_left _ _; have hvi : v0 i = 1 := rfl
        rw [hvi]
        exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      have hxu_norm_diff : |‖x - u‖ ^ 2 - ‖x - v0‖ ^ 2| ≤ 5 * r :=
        hsq_diff (x - u) (x - v0) fun i ↦ by
          have hi := hu_rng i; have hxi := hdist i; have hr1 : r ≤ 1 / 2 := min_le_left _ _
          have hvi : v0 i = 1 := rfl; simp only [PiLp.sub_apply, hvi]
          exact ⟨abs_le.mpr ⟨by linarith [hi.1, hi.2], by linarith [hi.1, hi.2]⟩,
            abs_le.mpr ⟨by linarith [hi.1, hi.2, hxi.1, hxi.2],
              by linarith [hi.1, hi.2, hxi.1, hxi.2]⟩⟩
      have htot : |((‖u‖ ^ 2 + ‖x - u‖ ^ 2) / 2 * ξ2) - θ0| ≤ 5 * r * |ξ2| := by
        dsimp only [θ0]
        rw [show (‖u‖ ^ 2 + ‖x - u‖ ^ 2) / 2 * ξ2 - (‖v0‖ ^ 2 + ‖x - v0‖ ^ 2) / 2 * ξ2 =
            ((‖u‖ ^ 2 - ‖v0‖ ^ 2) + (‖x - u‖ ^ 2 - ‖x - v0‖ ^ 2)) / 2 * ξ2 by ring,
          abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact mul_le_mul_of_nonneg_right
          (by linarith [(abs_add_le _ _).trans (add_le_add hu_norm_diff hxu_norm_diff)])
          (abs_nonneg ξ2)
      have hr2 : r * |ξ2| ≤ 1 / 32 :=
        (mul_le_mul (min_le_right _ _) (by linarith : |ξ2| ≤ |ξ2| + 1) (abs_nonneg ξ2)
          (by positivity)).trans_eq (by field_simp [show (|ξ2| + 1 : ℝ) ≠ 0 by positivity])
      linarith
    have hre_ge_half : ∀ u ∈ Q, x - u ∈ Q → (1 / 2 : ℝ) ≤ (hfun u).re := fun u hu hxu ↦ by
      dsimp only [hfun]
      rw [indicator_of_mem hxu, hc0_inv, ← Complex.exp_add,
        show cI * ((-θ0 : ℝ) : ℂ) + cI * (((‖u‖ ^ 2 + ‖x - u‖ ^ 2) / 2 * ξ2 : ℝ) : ℂ) =
          cI * ((((‖u‖ ^ 2 + ‖x - u‖ ^ 2) / 2 * ξ2 - θ0 : ℝ)) : ℂ) by push_cast; ring]
      have hdiff := (norm_cexp_I_mul_sub_le ((‖u‖ ^ 2 + ‖x - u‖ ^ 2) / 2 * ξ2 - θ0) 0).trans
        (by simpa [sub_zero] using h_phase_le u hu hxu)
      have h1 : |(1 - cexp (cI * ((((‖u‖ ^ 2 + ‖x - u‖ ^ 2) / 2 * ξ2 - θ0 : ℝ)) : ℂ))).re| ≤
          1 / 2 :=
        (Complex.abs_re_le_norm _).trans (by simpa [Complex.exp_zero, norm_sub_rev] using hdiff)
      rw [Complex.sub_re, Complex.one_re] at h1; linarith [(le_abs_self _).trans h1]
    have hint : IntegrableOn hfun Q volume := by
      have _ : IsFiniteMeasure (volume.restrict Q) := ⟨by simp [hQ_lt]⟩
      refine Integrable.of_bound ?_ 1 (.of_forall fun u ↦ ?_)
      · classical
        simp only [hfun, indicator]
        exact (measurable_const.mul (Measurable.ite
          ((measurable_const.sub measurable_id) measurableSet_unitCube2)
          (by fun_prop) measurable_const)).aestronglyMeasurable
      · dsimp only [hfun]
        rw [norm_mul, hc0_inv, norm_cexp_I_mul_real, one_mul, norm_indicator_eq_indicator_norm]
        exact indicator_le' (fun _ _ ↦ (norm_cexp_I_mul_real _).le) (fun _ _ ↦ zero_le_one) _
    have hre_pos : 0 < (c0⁻¹ * fresnelAutoconv ξ2 x).re := by
      rw [fresnelAutoconv_apply, ← integral_const_mul]
      change 0 < RCLike.re (∫ u in Q, hfun u)
      rw [← integral_re hint]
      have h1 : (1 / 2 : ℝ) * volume.real S ≤ ∫ u in S, RCLike.re (hfun u) := by
        rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
        exact setIntegral_mono_on (integrableOn_const
          ((measure_mono hS_sub_Q).trans_lt hQ_lt).ne) (hint.re.mono_set hS_sub_Q) hS_meas
          fun u hu ↦ hre_ge_half u (hS_sub_Q hu) (hS_sub_xu u hu)
      have h2 : ∫ u in S, RCLike.re (hfun u) ≤ ∫ u in Q, RCLike.re (hfun u) :=
        setIntegral_mono_set hint.re ((ae_restrict_mem measurableSet_unitCube2).mono fun u hu ↦ by
          change (0 : ℝ) ≤ (hfun u).re
          by_cases hxu : x - u ∈ Q
          · linarith [hre_ge_half u hu hxu]
          · simp [hfun, hxu]) (Eventually.of_forall hS_sub_Q)
      linarith [mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hS_pos]
    rw [show c0⁻¹ * fresnelAutoconv ξ2 x = 0 by rw [hfx, mul_zero]] at hre_pos
    exact lt_irrefl 0 hre_pos
  rcases hne with ⟨ξ1_0, hξ1_0⟩
  rw [integral_pos_iff_support_of_nonneg_ae (.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) 4)
    (integrable_norm_fresnelAperture_pow_four ξ2)]
  have hopen : IsOpen {ξ1 : E2 | ‖fresnelAperture ξ1 ξ2‖ ^ 4 ≠ 0} :=
    isOpen_ne_fun (hcont.norm.pow 4) continuous_const
  simpa [Function.support] using
    hopen.measure_pos volume ⟨ξ1_0, pow_ne_zero 4 (norm_ne_zero_iff.mpr hξ1_0)⟩

private lemma norm_cexp_I_sub_one_sub_I_le (θ : ℝ) :
    ‖cexp (cI * (θ : ℂ)) - 1 - cI * (θ : ℂ)‖ ≤ θ ^ 2 / 2 := by
  let g : ℝ → ℂ := fun t ↦ cI * (cexp (cI * (t : ℂ)) - 1)
  let F : ℝ → ℂ := fun t ↦ cexp (cI * (t : ℂ)) - 1 - cI * (t : ℂ)
  have hderiv : ∀ t : ℝ, HasDerivAt F (g t) t := fun t ↦ by
    have h1 := ((Complex.hasDerivAt_exp _).comp t
      ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul cI)).sub_const (1 : ℂ)
    refine (h1.sub ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul cI)).congr_deriv ?_
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one, g]; ring
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have hftc := intervalIntegral.integral_deriv_eq_sub (fun t _ ↦ (hderiv t).differentiableAt)
    ((hg_cont.congr fun t ↦ (hderiv t).deriv.symm).intervalIntegrable 0 θ)
  rw [show F 0 = 0 by simp [F], sub_zero,
    show (fun t ↦ deriv F t) = g from funext fun t ↦ (hderiv t).deriv] at hftc
  rw [show cexp (cI * (θ : ℂ)) - 1 - cI * (θ : ℂ) = F θ from rfl, ← hftc]
  have hg_le : ∀ t : ℝ, ‖g t‖ ≤ |t| := fun t ↦ by
    dsimp only [g]; rw [norm_mul, Complex.norm_I, one_mul]
    simpa [sub_zero] using norm_cexp_I_mul_sub_le t 0
  rcases le_total 0 θ with hθ | hθ
  · refine (intervalIntegral.norm_integral_le_of_norm_le hθ (.of_forall fun t _ ↦ hg_le t)
      (continuous_abs.intervalIntegrable 0 θ)).trans ?_
    rw [intervalIntegral.integral_congr fun t ht ↦
      abs_of_nonneg ((Set.uIcc_of_le hθ ▸ ht).1), integral_id]; nlinarith
  · rw [intervalIntegral.integral_symm θ 0, norm_neg]
    refine (intervalIntegral.norm_integral_le_of_norm_le hθ (.of_forall fun t _ ↦ hg_le t)
      (continuous_abs.intervalIntegrable θ 0)).trans ?_
    rw [intervalIntegral.integral_congr fun t ht ↦
      abs_of_nonpos ((Set.uIcc_of_le hθ ▸ ht).2), intervalIntegral.integral_neg, integral_id]
    nlinarith

private lemma integral_norm_fresnelAperture_pow_four_sub_zero_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ2 : ℝ,
      |(∫ ξ1 : E2, ‖fresnelAperture ξ1 ξ2‖ ^ 4) -
        (∫ ξ1 : E2, ‖fresnelAperture ξ1 0‖ ^ 4)| ≤ C * ξ2 ^ 2 := by
  let Q := unitCubeTransverse 2
  have hQ_lt : volume Q < ⊤ :=
    (volume_unitCubeTransverse 2).trans_lt (ENNReal.pow_lt_top (by norm_num))
  have _ : IsFiniteMeasure (volume.restrict Q) := ⟨by simp [hQ_lt]⟩
  have hQ2 : ∀ v ∈ Q, ‖v‖ ^ 2 ≤ 2 := fun v hv ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have h0 := (mem_unitCubeTransverse_iff.mp hv) 0
    have h1 := (mem_unitCubeTransverse_iff.mp hv) 1
    nlinarith [h0.1, h0.2, h1.1, h1.2]
  let C_R : ℝ := 8; let C_I2 : ℝ := 8 * C_R * volume.real (probeCube 2 2)
  let I2 : ℝ → ℝ := fun ξ2 ↦ ∫ x : E2, ‖fresnelAutoconv ξ2 x‖ ^ 2
  have hI2_bound : ∀ ξ2 : ℝ, |I2 ξ2 - I2 0| ≤ C_I2 * ξ2 ^ 2 := fun ξ2 ↦ by
    have hpt : ∀ x : E2, ‖fresnelAutoconv ξ2 x‖ ^ 2 ≤ ‖fresnelAutoconv 0 x‖ ^ 2 ∧
        ‖fresnelAutoconv 0 x‖ ^ 2 - ‖fresnelAutoconv ξ2 x‖ ^ 2 ≤ 8 * C_R * ξ2 ^ 2 := fun x ↦ by
      refine ⟨pow_le_pow_left₀ (norm_nonneg _) (norm_fresnelAutoconv_le_zero ξ2 x) 2, ?_⟩
      let θ0 : E2 → ℝ := fun u ↦ (‖u‖ ^ 2 + ‖x - u‖ ^ 2) / 2
      let fA : E2 → ℝ := fun u ↦ Q.indicator (fun _ : E2 ↦ (1 : ℝ)) (x - u)
      let fB : E2 → ℝ := fun u ↦ Q.indicator (fun _ : E2 ↦ (1 : ℝ)) (x - u) * θ0 u
      let fR : E2 → ℂ := fun u ↦ Q.indicator
        (fun v ↦ cexp (cI * (((‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 * ξ2 : ℝ) : ℂ)) -
          1 - cI * (((‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 * ξ2 : ℝ) : ℂ)) (x - u)
      have hR_pt : ∀ u ∈ Q, ‖fR u‖ ≤ 2 * ξ2 ^ 2 := fun u hu ↦ by
        dsimp only [fR]; rw [norm_indicator_eq_indicator_norm]
        by_cases hxu : x - u ∈ Q
        · rw [indicator_of_mem hxu]
          have hsum2 : (‖u‖ ^ 2 + ‖x - u‖ ^ 2) / 2 ≤ 2 := by linarith [hQ2 u hu, hQ2 (x - u) hxu]
          have hsq : ((‖u‖ ^ 2 + ‖x - u‖ ^ 2) / 2) ^ 2 ≤ 4 := by
            nlinarith [show 0 ≤ (‖u‖ ^ 2 + ‖x - u‖ ^ 2) / 2 by positivity]
          exact (norm_cexp_I_sub_one_sub_I_le _).trans (by nlinarith [sq_nonneg ξ2])
        · rw [indicator_of_notMem hxu]; positivity
      have hR_le : ‖∫ u in Q, fR u‖ ≤ C_R * ξ2 ^ 2 :=
        (norm_setIntegral_le_of_norm_le_const hQ_lt hR_pt).trans (by
          rw [volume_real_unitCubeTransverse]; dsimp only [C_R]; nlinarith [sq_nonneg ξ2])
      have hfA_int : IntegrableOn (fun u : E2 ↦ (fA u : ℂ)) Q volume := by
        refine Integrable.of_bound ?_ 1 (.of_forall fun u ↦ ?_)
        · classical
          exact (Complex.continuous_ofReal.measurable.comp
            ((measurable_const.indicator measurableSet_unitCube2).comp
              (measurable_const.sub measurable_id))).aestronglyMeasurable
        · dsimp only [fA]
          rw [Complex.norm_real, Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
          exact indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) _
      have hfB_int : IntegrableOn (fun u : E2 ↦ cI * ((fB u * ξ2 : ℝ) : ℂ)) Q volume := by
        refine Integrable.of_bound ?_ (2 * |ξ2|) ?_
        · classical
          exact (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
            ((((measurable_const.indicator measurableSet_unitCube2).comp
              (measurable_const.sub measurable_id)).mul (by fun_prop)).mul_const
              ξ2))).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_unitCube2] with u hu
          dsimp only [fB, θ0]
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          by_cases hxu : x - u ∈ Q
          · rw [indicator_of_mem hxu, one_mul, abs_mul]
            exact mul_le_mul_of_nonneg_right (abs_le.mpr
              ⟨by linarith [sq_nonneg ‖u‖, sq_nonneg ‖x - u‖],
                by linarith [hQ2 u hu, hQ2 (x - u) hxu]⟩) (abs_nonneg ξ2)
          · rw [indicator_of_notMem hxu]; simp
      have hfR_int : IntegrableOn fR Q volume := by
        refine Integrable.of_bound ?_ (2 * ξ2 ^ 2) ((ae_restrict_mem measurableSet_unitCube2).mono
          hR_pt)
        classical
        simp only [fR, indicator]
        exact (Measurable.ite ((measurable_const.sub measurable_id) measurableSet_unitCube2)
          (by fun_prop) measurable_const).aestronglyMeasurable
      let A : ℝ := ∫ u in Q, fA u; let B : ℝ := ∫ u in Q, fB u; let R : ℂ := ∫ u in Q, fR u
      have hf_eq : fresnelAutoconv ξ2 x = (A : ℂ) + cI * ((B * ξ2 : ℝ) : ℂ) + R := by
        have hdecomp : (fun u : E2 ↦ Q.indicator
            (fun v ↦ cexp (cI * (((‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 * ξ2 : ℝ) : ℂ))) (x - u)) =
            fun u ↦ ((fA u : ℂ) + cI * ((fB u * ξ2 : ℝ) : ℂ)) + fR u := by
          ext u; by_cases hxu : x - u ∈ Q
          · simp only [fA, fB, fR, θ0, indicator_of_mem hxu]; push_cast; ring
          · simp only [fA, fB, fR, indicator_of_notMem hxu]; simp
        have hfAB_int : IntegrableOn (fun u : E2 ↦ (fA u : ℂ) + cI * ((fB u * ξ2 : ℝ) : ℂ))
            Q volume := hfA_int.add hfB_int
        rw [fresnelAutoconv_apply]; change ∫ u in Q, Q.indicator _ (x - u) = _
        rw [hdecomp, integral_add hfAB_int hfR_int, integral_add hfA_int hfB_int]
        have h_ofR : ∀ g : E2 → ℝ, ∫ u in Q, (g u : ℂ) = ((∫ u in Q, g u : ℝ) : ℂ) := fun g ↦ by
          simpa only [← Complex.coe_algebraMap] using integral_ofReal
        rw [h_ofR fA, integral_const_mul, show (fun u : E2 ↦ ((fB u * ξ2 : ℝ) : ℂ)) =
          fun u ↦ (fB u : ℂ) * (ξ2 : ℂ) from funext fun _ ↦ by push_cast; rfl,
          integral_mul_const, h_ofR fB]; push_cast; rfl
      have hA_eq0 : fresnelAutoconv 0 x = (A : ℂ) := fresnelAutoconv_zero_eq x
      have hA_norm : |A| ≤ 4 := by
        rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hA_eq0]; exact norm_fresnelAutoconv_le 0 x
      have hre : (fresnelAutoconv ξ2 x).re = A + R.re := by rw [hf_eq]; simp [Complex.mul_re]
      have hprod : -(2 * |A| * |R.re|) ≤ 2 * A * R.re := by
        rw [show 2 * |A| * |R.re| = |2 * A * R.re| by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]]; exact neg_abs_le _
      have h8 : 2 * |A| * |R.re| ≤ 8 * C_R * ξ2 ^ 2 :=
        (mul_le_mul (mul_le_mul_of_nonneg_left hA_norm two_pos.le)
          ((Complex.abs_re_le_norm R).trans hR_le) (abs_nonneg _) (by positivity)).trans_eq
          (by ring)
      have hnorm_sq : ‖fresnelAutoconv ξ2 x‖ ^ 2 =
          (fresnelAutoconv ξ2 x).re ^ 2 + (fresnelAutoconv ξ2 x).im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
      rw [show ‖fresnelAutoconv 0 x‖ ^ 2 = A ^ 2 by
        rw [hA_eq0, Complex.norm_real, Real.norm_eq_abs, sq_abs], hnorm_sq, hre]
      nlinarith [sq_nonneg (fresnelAutoconv ξ2 x).im, sq_nonneg R.re]
    have hdiff_eq : I2 0 - I2 ξ2 =
        ∫ x in probeCube 2 2, (‖fresnelAutoconv 0 x‖ ^ 2 - ‖fresnelAutoconv ξ2 x‖ ^ 2) := by
      dsimp only [I2]
      rw [← integral_sub (integrable_norm_fresnelAutoconv_sq 0)
        (integrable_norm_fresnelAutoconv_sq ξ2)]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [fresnelAutoconv_eq_zero_of_notMem 0 hx, fresnelAutoconv_eq_zero_of_notMem ξ2 hx]
        norm_num).symm
    have hdiff_nonneg : 0 ≤ I2 0 - I2 ξ2 :=
      hdiff_eq ▸ setIntegral_nonneg (measurableSet_probeCube2 2) fun x _ ↦ sub_nonneg.mpr (hpt x).1
    rw [abs_sub_comm, abs_of_nonneg hdiff_nonneg, hdiff_eq]
    refine (setIntegral_mono_on ((integrable_norm_fresnelAutoconv_sq 0).sub
      (integrable_norm_fresnelAutoconv_sq ξ2)).integrableOn
      (integrableOn_const (volume_probeCube2_lt_top 2).ne) (measurableSet_probeCube2 2)
      fun x _ ↦ (hpt x).2).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul]; dsimp only [C_I2]; ring
  refine ⟨(2 * Real.pi) ^ 2 * C_I2, by positivity, fun ξ2 ↦ ?_⟩
  rw [integral_norm_fresnelAperture_pow_four, integral_norm_fresnelAperture_pow_four, ← mul_sub,
    abs_mul, abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (hI2_bound ξ2) (by positivity)).trans_eq (by ring)

private lemma hasDerivAt_zero_of_sq_le {f : ℝ → ℝ} {x0 C : ℝ}
    (hbd : ∀ᶠ x in 𝓝 x0, |f x - f x0| ≤ C * (x - x0) ^ 2) : HasDerivAt f 0 x0 := by
  have hcont : Continuous (fun x : ℝ ↦ C * |x - x0|) :=
    continuous_const.mul (continuous_id.sub continuous_const).abs
  rw [hasDerivAt_iff_tendsto]
  refine squeeze_zero' (.of_forall fun _ ↦ by positivity) ?_ (by simpa using hcont.tendsto x0)
  filter_upwards [hbd] with x hx
  have h1 : ‖x - x0‖⁻¹ * ‖f x - f x0 - (x - x0) • (0 : ℝ)‖ ≤
      |x - x0|⁻¹ * (C * (x - x0) ^ 2) := by
    rw [smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]; gcongr
  refine h1.trans (le_of_eq ?_)
  rcases eq_or_ne x x0 with rfl | hne
  · simp
  · rw [← sq_abs (x - x0)]; field_simp [abs_ne_zero.mpr (sub_ne_zero.mpr hne)]

/-- Stationary zero derivative of $\xi_2 \mapsto \int_{\mathbb{R}^2}
\lVert \mathcal{G}(\xi_1, \xi_2) \rVert^4\,\mathrm{d}\xi_1$ at $\xi_2 = 0$. -/
theorem hasDerivAt_integral_norm_fresnelAperture_pow_four_zero :
    HasDerivAt (fun ξ2 : ℝ ↦ ∫ ξ1 : EuclideanSpace ℝ (Fin 2), ‖fresnelAperture ξ1 ξ2‖ ^ 4) 0 0 := by
  obtain ⟨C, _, hbd⟩ := integral_norm_fresnelAperture_pow_four_sub_zero_le
  exact hasDerivAt_zero_of_sq_le (C := C) (.of_forall fun ξ2 ↦ by simpa using hbd ξ2)

/-! ### 2. 1D Axial Plancherel Identity, Normalized Variance Estimator, and Slope at $c^\star$ -/

private lemma continuous_integral_norm_fresnelAperture_pow_four :
    Continuous (fun ξ2 : ℝ ↦ ∫ ξ1 : E2, ‖fresnelAperture ξ1 ξ2‖ ^ 4) := by
  have hQ_lt : volume (unitCubeTransverse 2) < ⊤ :=
    (volume_unitCubeTransverse 2).trans_lt (ENNReal.pow_lt_top (by norm_num))
  have _ : IsFiniteMeasure (volume.restrict (unitCubeTransverse 2)) := ⟨by simp [hQ_lt]⟩
  have _ : IsFiniteMeasure (volume.restrict (probeCube 2 2)) :=
    ⟨by simpa using volume_probeCube2_lt_top 2⟩
  have hauto_cont : ∀ x : E2, Continuous (fun ξ2 : ℝ ↦ fresnelAutoconv ξ2 x) := fun x ↦ by
    let F : ℝ → E2 → ℂ := fun ξ2 u ↦ (unitCubeTransverse 2).indicator
      (fun v ↦ cexp (cI * (((‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 * ξ2 : ℝ) : ℂ))) (x - u)
    rw [show (fun ξ2 : ℝ ↦ fresnelAutoconv ξ2 x) =
      fun ξ2 ↦ ∫ u in unitCubeTransverse 2, F ξ2 u from funext fun ξ2 ↦ fresnelAutoconv_apply ξ2 x]
    refine continuous_of_dominated (fun ξ2 ↦ ?_) (fun ξ2 ↦ .of_forall fun u ↦ ?_)
      (integrable_const (1 : ℝ)) (.of_forall fun u ↦ ?_)
    · classical
      simp only [F, indicator]
      exact (Measurable.ite ((measurable_const.sub measurable_id) measurableSet_unitCube2)
        (by fun_prop) measurable_const).aestronglyMeasurable
    · dsimp only [F]; rw [norm_indicator_eq_indicator_norm]
      exact indicator_le' (fun _ _ ↦ (norm_cexp_I_mul_real _).le) (fun _ _ ↦ zero_le_one) _
    · by_cases h : x - u ∈ unitCubeTransverse 2
      · simp only [F, indicator_of_mem h]; fun_prop
      · simp only [F, indicator_of_notMem h]; exact continuous_const
  rw [show (fun ξ2 : ℝ ↦ ∫ ξ1 : E2, ‖fresnelAperture ξ1 ξ2‖ ^ 4) =
      fun ξ2 ↦ (2 * Real.pi) ^ 2 * ∫ x in probeCube 2 2, ‖fresnelAutoconv ξ2 x‖ ^ 2 from
    funext fun ξ2 ↦ by
      rw [integral_norm_fresnelAperture_pow_four]
      congr 1; exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [fresnelAutoconv_eq_zero_of_notMem ξ2 hx]; norm_num).symm]
  refine continuous_const.mul (continuous_of_dominated
    (fun ξ2 ↦ ((stronglyMeasurable_fresnelAutoconv ξ2).norm.pow 2).aestronglyMeasurable)
    (fun ξ2 ↦ .of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_fresnelAutoconv_le ξ2 x) 2).trans_eq
        (by norm_num))
    (integrable_const (16 : ℝ)) (.of_forall fun x ↦ ((hauto_cont x).norm).pow 2))

private def transverseAxialLinearIsometry : E3 ≃ₗᵢ[ℝ] WithLp 2 (E2 × ℝ) where
  toFun w := WithLp.toLp 2 (transverseProj w, axialCoord w)
  map_add' x y :=
    congrArg (WithLp.toLp 2) (Prod.ext (transverseProj_add x y) (axialCoord_add x y))
  map_smul' a x :=
    congrArg (WithLp.toLp 2) (Prod.ext (transverseProj_smul a x) (axialCoord_smul a x))
  invFun p := fromTransverseAxial p.ofLp.1 p.ofLp.2
  left_inv _ := fromTransverseAxial_eta _
  right_inv _ := congrArg (WithLp.toLp 2)
    (Prod.ext (transverseProj_fromTransverseAxial _ _) (axialCoord_fromTransverseAxial _ _))
  norm_map' w := by
    rw [← sq_eq_sq₀ (by positivity) (by positivity), WithLp.prod_norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
    have h := norm_sq_fromTransverseAxial (transverseProj w) (axialCoord w)
    rw [fromTransverseAxial_eta] at h; exact h.symm

private def transverseAxialMeasEquiv : E3 ≃ᵐ E2 × ℝ :=
  transverseAxialLinearIsometry.toHomeomorph.toMeasurableEquiv.trans
    (MeasurableEquiv.toLp 2 (E2 × ℝ)).symm

private lemma transverseAxialMeasEquiv_symm_apply (wPerp : E2) (wPar : ℝ) :
    transverseAxialMeasEquiv.symm (wPerp, wPar) = fromTransverseAxial wPerp wPar := rfl

private lemma measurePreserving_transverseAxialMeasEquiv :
    MeasurePreserving transverseAxialMeasEquiv volume volume :=
  (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod E2 ℝ).comp
    transverseAxialLinearIsometry.measurePreserving

private lemma stronglyMeasurable_speckleKernelBis {η ℓ0 cStar c : ℝ} {B0set : Set ℝ}
    (y0 : E3) : StronglyMeasurable (fun w ↦ speckleKernelBis η ℓ0 B0set cStar c y0 w) := by
  have htr : Continuous (transverseProj (d := 2)) := by
    rw [show (transverseProj (d := 2)) = _ from funext transverseProj_def]
    exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ i.castSucc)
  have hax : Continuous (axialCoord (d := 2)) := by
    rw [axialCoord_def]; exact PiLp.continuous_apply 2 _ (Fin.last 2)
  have hG : Continuous (fun p : E3 × ℝ ↦
      fresnelAperture ((p.2 * ℓ0 / (cStar * ‖y0‖)) • transverseProj p.1)
        (p.2 * ℓ0 ^ 2 / (cStar * ‖y0‖) * ((cStar / c) ^ 2 - 1))) :=
    continuous_fresnelAperture_comp (by fun_prop) (by fun_prop)
  have hF : Continuous (fun p : E3 × ℝ ↦ ((p.2 ^ 2 : ℝ) : ℂ) *
    cexp (-cI * ((2 * p.2 / (cStar * ‖y0‖) * (c / cStar) ^ 2 *
      ⟪transverseProj p.1, rTr η y0⟫_ℝ : ℝ) : ℂ)) *
    cexp (-cI * ((2 * p.2 / cStar * axialCoord p.1 : ℝ) : ℂ)) *
    cexp (-cI * ((p.2 / (cStar * ‖y0‖) * (c / cStar) ^ 2 *
      ‖transverseProj p.1‖ ^ 2 : ℝ) : ℂ)) *
    cexp (cI * ((p.2 / cStar * ((c / cStar) ^ 2 - 1) *
      (‖rTr η y0 + transverseProj p.1‖ ^ 2 / ‖y0‖) : ℝ) : ℂ)) *
    fresnelAperture ((p.2 * ℓ0 / (cStar * ‖y0‖)) • transverseProj p.1)
      (p.2 * ℓ0 ^ 2 / (cStar * ‖y0‖) * ((cStar / c) ^ 2 - 1)) ^ 2) := by fun_prop
  rw [speckleKernelBis_def]
  exact stronglyMeasurable_const.mul hF.stronglyMeasurable.integral_prod_right'

private lemma speckleKernelBis_axial_plancherel {η ℓ0 cStar c wMin wMax : ℝ}
    {B0set : Set ℝ} {y0 : E3} (hcStar : 0 < cStar) (hB0 : B0set ⊆ Icc wMin wMax)
    (hB0_meas : MeasurableSet B0set) (wPerp : E2) :
    let A0 := η⁻¹ * (c / cStar) ^ 2 * ℓ0 ^ 4 / (16 * Real.pi ^ 2 * ‖paraxialMap c cStar y0‖ ^ 2) ^ 2
    let β := ℓ0 ^ 2 / (cStar * ‖y0‖) * ((cStar / c) ^ 2 - 1)
    Integrable (fun wPar : ℝ ↦
        ‖speckleKernelBis η ℓ0 B0set cStar c y0 (fromTransverseAxial wPerp wPar)‖ ^ 2) volume ∧
      ∫ wPar : ℝ,
          ‖speckleKernelBis η ℓ0 B0set cStar c y0 (fromTransverseAxial wPerp wPar)‖ ^ 2 =
        A0 ^ 2 * (Real.pi * cStar) * ∫ ω in B0set,
          ω ^ 4 * ‖fresnelAperture ((ω * ℓ0 / (cStar * ‖y0‖)) • wPerp) (ω * β)‖ ^ 4 := by
  intro A0 β
  let Φ : ℝ → ℂ := fun ω ↦ ((ω ^ 2 : ℝ) : ℂ) *
    cexp (-cI * ((2 * ω / (cStar * ‖y0‖) * (c / cStar) ^ 2 * ⟪wPerp, rTr η y0⟫_ℝ : ℝ) : ℂ)) *
    cexp (-cI * ((ω / (cStar * ‖y0‖) * (c / cStar) ^ 2 * ‖wPerp‖ ^ 2 : ℝ) : ℂ)) *
    cexp (cI * ((ω / cStar * ((c / cStar) ^ 2 - 1) *
      (‖rTr η y0 + wPerp‖ ^ 2 / ‖y0‖) : ℝ) : ℂ)) *
    fresnelAperture ((ω * ℓ0 / (cStar * ‖y0‖)) • wPerp) (ω * β) ^ 2
  have hΦ_cont : Continuous Φ := by
    have hG : Continuous (fun ω : ℝ ↦
        fresnelAperture ((ω * ℓ0 / (cStar * ‖y0‖)) • wPerp) (ω * β)) :=
      continuous_fresnelAperture_comp (by fun_prop) (by fun_prop)
    dsimp only [Φ]; fun_prop
  have hc2 : cStar / 2 ≠ 0 := by positivity
  let g : ℝ → ℂ := fun u ↦ B0set.indicator Φ ((cStar / 2) • u)
  have hg_int : Integrable g volume :=
    ((integrable_indicator_iff hB0_meas).mpr
      ((hΦ_cont.continuousOn.integrableOn_Icc).mono_set hB0)).comp_smul hc2
  have hg_mem2 : MemLp g 2 volume :=
    (memLp_two_iff_integrable_sq_norm hg_int.aestronglyMeasurable).mpr <| by
      have hsq : Integrable (fun ω : ℝ ↦ ‖B0set.indicator Φ ω‖ ^ 2) volume := by
        rw [show (fun ω : ℝ ↦ ‖B0set.indicator Φ ω‖ ^ 2) = B0set.indicator (fun ω ↦ ‖Φ ω‖ ^ 2) from
          funext fun ω ↦ by by_cases h : ω ∈ B0set <;> simp [h]]
        exact (integrable_indicator_iff hB0_meas).mpr
          (((hΦ_cont.norm.pow 2).continuousOn.integrableOn_Icc).mono_set hB0)
      exact hsq.comp_smul hc2
  let K1 : ℝ := (cStar / 2) * (2 * Real.pi) ^ (1 / 2 : ℝ)
  have hker_eq : ∀ wPar : ℝ,
      speckleKernelBis η ℓ0 B0set cStar c y0 (fromTransverseAxial wPerp wPar) =
        (A0 * K1 : ℝ) • bochnerFourier g wPar := fun wPar ↦ by
    let hfun : ℝ → ℂ := fun ω ↦ cexp (-cI * ((2 * ω / cStar * wPar : ℝ) : ℂ)) * Φ ω
    have hcomp : (fun u : ℝ ↦ cexp (-(⟪u, wPar⟫_ℝ : ℂ) * cI) • g u) =
        fun u ↦ B0set.indicator hfun ((cStar / 2) • u) := funext fun u ↦ by
      dsimp only [g, smul_eq_mul]; by_cases hu : (cStar / 2) * u ∈ B0set
      · rw [indicator_of_mem hu, indicator_of_mem hu, show -(⟪u, wPar⟫_ℝ : ℂ) * cI =
          -cI * ((2 * ((cStar / 2) * u) / cStar * wPar : ℝ) : ℂ) by
          rw [RCLike.inner_apply, conj_trivial]; push_cast; field_simp [hcStar.ne']]
      · simp [hu]
    have hchg := Measure.integral_comp_smul (volume : Measure ℝ) (B0set.indicator hfun) (cStar / 2)
    rw [Module.finrank_self, pow_one, inv_div, abs_of_pos (div_pos two_pos hcStar),
      integral_indicator hB0_meas] at hchg
    rw [bochnerFourier_apply, Module.finrank_self, hcomp, hchg, smul_smul, smul_smul,
      mul_assoc (A0 * K1), show A0 * K1 * ((2 * Real.pi) ^ (-((1 : ℕ) : ℝ) / 2) * (2 / cStar)) =
        A0 by
        have hrp : (2 * Real.pi) ^ (1 / 2 : ℝ) * (2 * Real.pi) ^ (-((1 : ℕ) : ℝ) / 2) = 1 := by
          rw [← Real.rpow_add (by positivity)]; norm_num
        calc A0 * K1 * ((2 * Real.pi) ^ (-((1 : ℕ) : ℝ) / 2) * (2 / cStar))
            = A0 * ((cStar / 2) * (2 / cStar)) *
                ((2 * Real.pi) ^ (1 / 2 : ℝ) * (2 * Real.pi) ^ (-((1 : ℕ) : ℝ) / 2)) := by
              dsimp only [K1]; ring
          _ = A0 := by rw [hrp, mul_one]; field_simp [hcStar.ne'],
      Complex.real_smul, speckleKernelBis_apply, transverseProj_fromTransverseAxial,
      axialCoord_fromTransverseAxial]
    congr 1; refine setIntegral_congr_fun hB0_meas fun ω _ ↦ ?_; dsimp only [hfun, Φ, β]
    rw [show ω * ℓ0 ^ 2 / (cStar * ‖y0‖) * ((cStar / c) ^ 2 - 1) =
      ω * (ℓ0 ^ 2 / (cStar * ‖y0‖) * ((cStar / c) ^ 2 - 1)) by ring]; ring
  have hnorm_sq : ∀ wPar : ℝ,
      ‖speckleKernelBis η ℓ0 B0set cStar c y0 (fromTransverseAxial wPerp wPar)‖ ^ 2 =
        (A0 * K1) ^ 2 * ‖bochnerFourier g wPar‖ ^ 2 := fun wPar ↦ by
    rw [hker_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hbf2 := memLp_bochnerFourier_two hg_int hg_mem2
  refine ⟨((memLp_two_iff_integrable_sq_norm hbf2.aestronglyMeasurable).mp hbf2
      |>.const_mul ((A0 * K1) ^ 2)).congr (.of_forall fun wPar ↦ (hnorm_sq wPar).symm), ?_⟩
  simp_rw [hnorm_sq, integral_const_mul, integral_norm_sq_bochnerFourier_eq hg_int hg_mem2]
  have hchg2 := Measure.integral_comp_smul (volume : Measure ℝ)
    (fun ω : ℝ ↦ ‖B0set.indicator Φ ω‖ ^ 2) (cStar / 2)
  rw [Module.finrank_self, pow_one, inv_div, abs_of_pos (div_pos two_pos hcStar), smul_eq_mul]
    at hchg2
  change (A0 * K1) ^ 2 * ∫ u : ℝ, ‖B0set.indicator Φ ((cStar / 2) • u)‖ ^ 2 = _
  rw [hchg2, show ∫ ω : ℝ, ‖B0set.indicator Φ ω‖ ^ 2 = ∫ ω in B0set, ‖Φ ω‖ ^ 2 by
      rw [show (fun ω : ℝ ↦ ‖B0set.indicator Φ ω‖ ^ 2) = B0set.indicator (fun ω ↦ ‖Φ ω‖ ^ 2) from
        funext fun ω ↦ by by_cases h : ω ∈ B0set <;> simp [h], integral_indicator hB0_meas],
    ← mul_assoc, show (A0 * K1) ^ 2 * (2 / cStar) = A0 ^ 2 * (Real.pi * cStar) by
      have hsq : ((2 * Real.pi) ^ (1 / 2 : ℝ)) ^ 2 = 2 * Real.pi := by
        rw [sq, ← Real.rpow_add (by positivity)]; norm_num
      dsimp only [K1]; rw [mul_pow, mul_pow, hsq]; field_simp [hcStar.ne']]
  congr 1; refine setIntegral_congr_fun hB0_meas fun ω _ ↦ ?_
  have hneg : ∀ a : ℝ, ‖cexp (-cI * (a : ℂ))‖ = 1 := fun a ↦ by
    rw [show -cI * (a : ℂ) = cI * ((-a : ℝ) : ℂ) by push_cast; ring, norm_cexp_I_mul_real]
  dsimp only [Φ]; simp only [norm_mul, norm_pow, norm_cexp_I_mul_real, hneg, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ω)]; ring

private lemma integral_norm_sq_speckleKernelBis_with_integrable {η ℓ0 cStar c wMin wMax : ℝ}
    {B0set : Set ℝ} {y0 : E3} (_hη : 0 < η) (hℓ0 : 0 < ℓ0) (hcStar : 0 < cStar) (_hc : 0 < c)
    (hwMin : 0 < wMin) (hB0 : B0set ⊆ Icc wMin wMax)
    (hB0_meas : MeasurableSet B0set) (hy0 : y0 ≠ 0) :
    Integrable (fun w : E3 ↦ ‖speckleKernelBis η ℓ0 B0set cStar c y0 w‖ ^ 2) volume ∧
      ∫ w : E3, ‖speckleKernelBis η ℓ0 B0set cStar c y0 w‖ ^ 2 =
        (η⁻¹ * (c / cStar) ^ 2 * ℓ0 ^ 4 /
            (16 * Real.pi ^ 2 * ‖paraxialMap c cStar y0‖ ^ 2) ^ 2) ^ 2 *
          (Real.pi * cStar * (cStar * ‖y0‖ / ℓ0) ^ 2) *
          ∫ ω in B0set, ω ^ 2 *
            ∫ ξ1 : E2, ‖fresnelAperture ξ1
              (ω * ℓ0 ^ 2 / (cStar * ‖y0‖) * ((cStar / c) ^ 2 - 1))‖ ^ 4 := by
  have hy0_pos : 0 < ‖y0‖ := norm_pos_iff.mpr hy0
  let A0 :=
    η⁻¹ * (c / cStar) ^ 2 * ℓ0 ^ 4 / (16 * Real.pi ^ 2 * ‖paraxialMap c cStar y0‖ ^ 2) ^ 2
  let β := ℓ0 ^ 2 / (cStar * ‖y0‖) * ((cStar / c) ^ 2 - 1)
  let H : E2 × ℝ → ℝ := fun p ↦
    p.2 ^ 4 * ‖fresnelAperture ((p.2 * ℓ0 / (cStar * ‖y0‖)) • p.1) (p.2 * β)‖ ^ 4
  have hH_cont : Continuous H := (continuous_snd.pow 4).mul
    ((continuous_fresnelAperture_comp (by fun_prop) (by fun_prop)).norm.pow 4)
  let I4 : ℝ → ℝ := fun ξ2 ↦ ∫ ξ1 : E2, ‖fresnelAperture ξ1 ξ2‖ ^ 4
  have hslice_H : ∀ ω ∈ B0set, Integrable (fun wPerp : E2 ↦ H (wPerp, ω)) volume ∧
      ∫ wPerp : E2, ‖H (wPerp, ω)‖ = (cStar * ‖y0‖ / ℓ0) ^ 2 * (ω ^ 2 * I4 (ω * β)) := by
    intro ω hω; have hω_pos : 0 < ω := hwMin.trans_le (hB0 hω).1
    let lam : ℝ := ω * ℓ0 / (cStar * ‖y0‖); have hlam_pos : 0 < lam := by positivity
    have hint1 : Integrable (fun wPerp : E2 ↦ H (wPerp, ω)) volume :=
      ((integrable_norm_fresnelAperture_pow_four (ω * β)).comp_smul hlam_pos.ne').const_mul (ω ^ 4)
    have hchg := Measure.integral_comp_smul (volume : Measure E2)
      (fun ξ1 : E2 ↦ ‖fresnelAperture ξ1 (ω * β)‖ ^ 4) lam
    rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hlam_pos 2)),
      smul_eq_mul] at hchg
    have hnorm : (fun wPerp : E2 ↦ ‖H (wPerp, ω)‖) = fun wPerp ↦ H (wPerp, ω) := funext fun _ ↦
      Real.norm_of_nonneg (mul_nonneg (pow_nonneg hω_pos.le 4) (pow_nonneg (norm_nonneg _) 4))
    refine ⟨hint1, ?_⟩
    rw [hnorm]; change ∫ wPerp : E2, ω ^ 4 * ‖fresnelAperture (lam • wPerp) (ω * β)‖ ^ 4 = _
    rw [integral_const_mul, hchg]; dsimp only [I4, lam]
    field_simp [hω_pos.ne', hℓ0.ne', hcStar.ne', hy0_pos.ne']
  have houter_int : Integrable (fun ω : ℝ ↦ ∫ wPerp : E2, ‖H (wPerp, ω)‖)
      (volume.restrict B0set) := by
    have hcont_rhs : Continuous (fun ω : ℝ ↦ (cStar * ‖y0‖ / ℓ0) ^ 2 * (ω ^ 2 * I4 (ω * β))) :=
      continuous_const.mul ((continuous_pow 2).mul
        (continuous_integral_norm_fresnelAperture_pow_four.comp
          (continuous_id.mul continuous_const)))
    exact ((hcont_rhs.continuousOn.integrableOn_Icc).mono_set hB0).congr_fun
      (fun ω hω ↦ (hslice_H ω hω).2.symm) hB0_meas
  have hH_int : Integrable H (volume.prod (volume.restrict B0set)) :=
    (integrable_prod_iff' hH_cont.aestronglyMeasurable).mpr
      ⟨(ae_restrict_mem hB0_meas).mono fun ω hω ↦ (hslice_H ω hω).1, houter_int⟩
  have hH_swap : ∫ wPerp : E2, ∫ ω in B0set, H (wPerp, ω) =
      (cStar * ‖y0‖ / ℓ0) ^ 2 * ∫ ω in B0set, ω ^ 2 * I4 (ω * β) := by
    rw [← integral_prod H hH_int, integral_prod_symm H hH_int, ← integral_const_mul]
    refine setIntegral_congr_fun hB0_meas fun ω hω ↦ ?_
    have hnorm : (fun wPerp : E2 ↦ ‖H (wPerp, ω)‖) = fun wPerp ↦ H (wPerp, ω) := funext fun _ ↦
      Real.norm_of_nonneg (mul_nonneg (by positivity) (pow_nonneg (norm_nonneg _) 4))
    rw [← (hslice_H ω hω).2, hnorm]
  let F3 : E3 → ℝ := fun w ↦ ‖speckleKernelBis η ℓ0 B0set cStar c y0 w‖ ^ 2
  have hF3_sm : StronglyMeasurable F3 := (stronglyMeasurable_speckleKernelBis y0).norm.pow 2
  let e3 := transverseAxialMeasEquiv
  have hmp_symm : MeasurePreserving e3.symm volume volume :=
    measurePreserving_transverseAxialMeasEquiv.symm
  have hslice_F3 : ∀ wPerp : E2, Integrable (fun wPar : ℝ ↦ F3 (e3.symm (wPerp, wPar))) volume ∧
      ∫ wPar : ℝ, ‖F3 (e3.symm (wPerp, wPar))‖ =
        A0 ^ 2 * (Real.pi * cStar) * ∫ ω in B0set, H (wPerp, ω) := fun wPerp ↦ by
    have hp := speckleKernelBis_axial_plancherel (η := η) (ℓ0 := ℓ0) (c := c) (y0 := y0)
      hcStar hB0 hB0_meas wPerp
    have heq : (fun wPar : ℝ ↦ F3 (e3.symm (wPerp, wPar))) =
        fun wPar ↦ ‖speckleKernelBis η ℓ0 B0set cStar c y0 (fromTransverseAxial wPerp wPar)‖ ^ 2 :=
      funext fun wPar ↦ by rw [transverseAxialMeasEquiv_symm_apply]
    have hnorm : (fun wPar : ℝ ↦ ‖F3 (e3.symm (wPerp, wPar))‖) =
        fun wPar ↦ F3 (e3.symm (wPerp, wPar)) := funext fun _ ↦ Real.norm_of_nonneg (sq_nonneg _)
    exact ⟨heq ▸ hp.1, by rw [hnorm, heq]; exact hp.2⟩
  have hprod_F3 : Integrable (fun p : E2 × ℝ ↦ F3 (e3.symm p)) (volume.prod volume) :=
    (integrable_prod_iff (hF3_sm.measurable.comp e3.symm.measurable).aestronglyMeasurable).mpr
      ⟨.of_forall fun wPerp ↦ (hslice_F3 wPerp).1,
        (hH_int.integral_prod_left.const_mul (A0 ^ 2 * (Real.pi * cStar))).congr
          (.of_forall fun wPerp ↦ (hslice_F3 wPerp).2.symm)⟩
  refine ⟨(hmp_symm.integrable_comp_emb e3.symm.measurableEmbedding).mp
    (Measure.volume_eq_prod (α := E2) (β := ℝ) ▸ hprod_F3), ?_⟩
  rw [← hmp_symm.integral_comp' F3, Measure.volume_eq_prod, integral_prod _ hprod_F3,
    show (fun wPerp : E2 ↦ ∫ wPar : ℝ, F3 (e3.symm (wPerp, wPar))) =
      fun wPerp ↦ A0 ^ 2 * (Real.pi * cStar) * ∫ ω in B0set, H (wPerp, ω) from
      funext fun wPerp ↦ by
        rw [← (hslice_F3 wPerp).2]
        exact integral_congr_ae (.of_forall fun _ ↦ (Real.norm_of_nonneg (sq_nonneg _)).symm),
    integral_const_mul, hH_swap, show (∫ ω in B0set, ω ^ 2 * I4 (ω * β)) =
      ∫ ω in B0set, ω ^ 2 * ∫ ξ1 : E2, ‖fresnelAperture ξ1
        (ω * ℓ0 ^ 2 / (cStar * ‖y0‖) * ((cStar / c) ^ 2 - 1))‖ ^ 4 from
    setIntegral_congr_fun hB0_meas fun ω _ ↦ by dsimp only [I4, β]; ring_nf]
  dsimp only [A0]; ring

/-- $L^2(\mathbb{R}^3)$ integrability of the leading-order speckle kernel `speckleKernelBis`. -/
theorem integrable_norm_sq_speckleKernelBis {η ℓ0 cStar c wMin wMax : ℝ}
    {B0set : Set ℝ} {y0 : EuclideanSpace ℝ (Fin 3)}
    (hη : 0 < η) (hℓ0 : 0 < ℓ0) (hcStar : 0 < cStar) (hc : 0 < c)
    (hwMin : 0 < wMin) (_hw : wMin ≤ wMax) (hB0 : B0set ⊆ Icc wMin wMax)
    (hB0_meas : MeasurableSet B0set) (hy0 : y0 ≠ 0) :
    Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦
      ‖speckleKernelBis η ℓ0 B0set cStar c y0 w‖ ^ 2) volume :=
  (integral_norm_sq_speckleKernelBis_with_integrable hη hℓ0 hcStar hc hwMin hB0 hB0_meas hy0).1

/-- Exact 1D axial Plancherel and 2D transverse rescaling identity for
$\int_{\mathbb{R}^3} \lVert \mathrm{speckleKernelBis}(w) \rVert^2\,\mathrm{d}w$. -/
theorem integral_norm_sq_speckleKernelBis_eq {η ℓ0 cStar c wMin wMax : ℝ}
    {B0set : Set ℝ} {y0 : EuclideanSpace ℝ (Fin 3)}
    (hη : 0 < η) (hℓ0 : 0 < ℓ0) (hcStar : 0 < cStar) (hc : 0 < c)
    (hwMin : 0 < wMin) (_hw : wMin ≤ wMax) (hB0 : B0set ⊆ Icc wMin wMax)
    (hB0_meas : MeasurableSet B0set) (hy0 : y0 ≠ 0) :
    ∫ w : EuclideanSpace ℝ (Fin 3), ‖speckleKernelBis η ℓ0 B0set cStar c y0 w‖ ^ 2 =
      (η⁻¹ * (c / cStar) ^ 2 * ℓ0 ^ 4 /
          (16 * Real.pi ^ 2 * ‖paraxialMap c cStar y0‖ ^ 2) ^ 2) ^ 2 *
        (Real.pi * cStar * (cStar * ‖y0‖ / ℓ0) ^ 2) *
        ∫ ω in B0set, ω ^ 2 *
          ∫ ξ1 : EuclideanSpace ℝ (Fin 2),
            ‖fresnelAperture ξ1
              (ω * ℓ0 ^ 2 / (cStar * ‖y0‖) * ((cStar / c) ^ 2 - 1))‖ ^ 4 :=
  (integral_norm_sq_speckleKernelBis_with_integrable hη hℓ0 hcStar hc hwMin hB0 hB0_meas hy0).2

/-- Speed-normalized leading-order speckle kernel
$(c / c^\star)^2 \cdot \mathrm{speckleKernelBis}$ canceling the geometric amplitude bias. -/
def normalizedSpeckleKernelBis (η ℓ0 : ℝ) (B0set : Set ℝ) (cStar c : ℝ)
    (y0 w : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ((c / cStar) ^ 2 : ℂ) * speckleKernelBis η ℓ0 B0set cStar c y0 w

/-- Unfolding identity for `normalizedSpeckleKernelBis`. -/
theorem normalizedSpeckleKernelBis_def (η ℓ0 : ℝ) (B0set : Set ℝ) (cStar c : ℝ) :
    normalizedSpeckleKernelBis η ℓ0 B0set cStar c = fun y0 w ↦
      ((c / cStar) ^ 2 : ℂ) * speckleKernelBis η ℓ0 B0set cStar c y0 w := by
  ext y0 w; rw [normalizedSpeckleKernelBis]

/-- Pointwise unfolding identity for `normalizedSpeckleKernelBis`. -/
@[simp, grind =] theorem normalizedSpeckleKernelBis_apply (η ℓ0 : ℝ) (B0set : Set ℝ)
    (cStar c : ℝ) (y0 w : EuclideanSpace ℝ (Fin 3)) :
    normalizedSpeckleKernelBis η ℓ0 B0set cStar c y0 w =
      ((c / cStar) ^ 2 : ℂ) * speckleKernelBis η ℓ0 B0set cStar c y0 w := by
  rw [normalizedSpeckleKernelBis]

private lemma integral_norm_sq_normalizedSpeckleKernelBis_eq {η ℓ0 cStar c wMin wMax : ℝ}
    {B0set : Set ℝ} {y0 : E3} (hη : 0 < η) (hℓ0 : 0 < ℓ0) (hcStar : 0 < cStar) (hc : 0 < c)
    (hwMin : 0 < wMin) (hw : wMin ≤ wMax) (hB0 : B0set ⊆ Icc wMin wMax)
    (hB0_meas : MeasurableSet B0set) (hy0 : y0 ≠ 0) :
    ∫ w : E3, ‖normalizedSpeckleKernelBis η ℓ0 B0set cStar c y0 w‖ ^ 2 =
      (c / cStar) ^ 4 *
        ((η⁻¹ * (c / cStar) ^ 2 * ℓ0 ^ 4 /
            (16 * Real.pi ^ 2 * ‖paraxialMap c cStar y0‖ ^ 2) ^ 2) ^ 2 *
          (Real.pi * cStar * (cStar * ‖y0‖ / ℓ0) ^ 2) *
          ∫ ω in B0set, ω ^ 2 *
            ∫ ξ1 : E2, ‖fresnelAperture ξ1
              (ω * ℓ0 ^ 2 / (cStar * ‖y0‖) * ((cStar / c) ^ 2 - 1))‖ ^ 4) := by
  rw [show (fun w : E3 ↦ ‖normalizedSpeckleKernelBis η ℓ0 B0set cStar c y0 w‖ ^ 2) =
      fun w ↦ (c / cStar) ^ 4 * ‖speckleKernelBis η ℓ0 B0set cStar c y0 w‖ ^ 2 from
      funext fun w ↦ by
        rw [normalizedSpeckleKernelBis_apply, ← Complex.ofReal_div, ← Complex.ofReal_pow, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]; ring,
    integral_const_mul,
    integral_norm_sq_speckleKernelBis_eq hη hℓ0 hcStar hc hwMin hw hB0 hB0_meas hy0]

private lemma integral_B0set_w2_fresnelAperture_lt {wMin wMax β : ℝ} {B0set : Set ℝ}
    (hwMin : 0 < wMin) (hB0 : B0set ⊆ Icc wMin wMax)
    (hB0_pos : 0 < ∫ w in B0set, w ^ 2) (hβ : β ≠ 0) :
    (∫ ω in B0set, ω ^ 2 * ∫ ξ1 : E2, ‖fresnelAperture ξ1 (ω * β)‖ ^ 4) <
      (∫ ω in B0set, ω ^ 2 * ∫ ξ1 : E2, ‖fresnelAperture ξ1 0‖ ^ 4) := by
  have hvol_pos : 0 < volume B0set := by
    by_contra hvol
    simp [Measure.restrict_eq_zero.mpr (le_antisymm (not_lt.mp hvol) zero_le)] at hB0_pos
  let I4 : ℝ → ℝ := fun ξ2 ↦ ∫ ξ1 : E2, ‖fresnelAperture ξ1 ξ2‖ ^ 4
  have hint0 : IntegrableOn (fun ω : ℝ ↦ ω ^ 2 * I4 0) B0set :=
    ((continuous_pow 2).mul continuous_const).continuousOn.integrableOn_Icc.mono_set hB0
  have hintβ : IntegrableOn (fun ω : ℝ ↦ ω ^ 2 * I4 (ω * β)) B0set :=
    ((continuous_pow 2).mul (continuous_integral_norm_fresnelAperture_pow_four.comp
      (continuous_id.mul continuous_const))).continuousOn.integrableOn_Icc.mono_set hB0
  have hsupp : Function.support (fun ω : ℝ ↦ ω ^ 2 * I4 0 - ω ^ 2 * I4 (ω * β)) ∩ B0set =
      B0set := inter_eq_right.mpr fun ω hω ↦ ne_of_gt (sub_pos.mpr <| by
    have hω_pos : 0 < ω := hwMin.trans_le (hB0 hω).1
    exact mul_lt_mul_of_pos_left
      (integral_norm_fresnelAperture_pow_four_lt_zero (mul_ne_zero hω_pos.ne' hβ))
      (sq_pos_of_pos hω_pos))
  have hpos : 0 < ∫ ω in B0set, (ω ^ 2 * I4 0 - ω ^ 2 * I4 (ω * β)) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun ω ↦ sub_nonneg.mpr
        (mul_le_mul_of_nonneg_left (integral_norm_fresnelAperture_pow_four_le_zero _)
          (sq_nonneg ω))) (hint0.sub hintβ), hsupp]
    exact hvol_pos
  have hsub := integral_sub hint0 hintβ; linarith

/-- On-axis strict global maximality at $c = c^\star$ for `normalizedSpeckleKernelBis`:
whenever $\mathbf{P}^\perp y_0 = 0$ and $y_0 \ne 0$, any $c > 0$ with $c \ne c^\star$ yields
strictly smaller normalized $L^2(\mathbb{R}^3)$ variance than $c = c^\star$. -/
theorem prop_esgtimatorvariance_normalized_onAxis {η ℓ0 cStar c wMin wMax : ℝ}
    {B0set : Set ℝ} {y0 : EuclideanSpace ℝ (Fin 3)}
    (haxis : transverseProj y0 = 0) (hy0 : y0 ≠ 0)
    (hη : 0 < η) (hℓ0 : 0 < ℓ0) (hcStar : 0 < cStar) (hc : 0 < c) (hne : c ≠ cStar)
    (hwMin : 0 < wMin) (hw : wMin ≤ wMax) (hB0 : B0set ⊆ Icc wMin wMax)
    (hB0_meas : MeasurableSet B0set) (hB0_pos : 0 < ∫ w in B0set, w ^ 2) :
    ∫ w : EuclideanSpace ℝ (Fin 3),
        ‖normalizedSpeckleKernelBis η ℓ0 B0set cStar c y0 w‖ ^ 2 <
      ∫ w : EuclideanSpace ℝ (Fin 3),
        ‖normalizedSpeckleKernelBis η ℓ0 B0set cStar cStar y0 w‖ ^ 2 := by
  have hy0_pos : 0 < ‖y0‖ := norm_pos_iff.mpr hy0
  have hy0_sq : ‖y0‖ ^ 2 = axialCoord y0 ^ 2 := by
    have h := norm_sq_fromTransverseAxial (transverseProj y0) (axialCoord y0)
    rwa [fromTransverseAxial_eta, haxis, norm_zero, zero_pow two_ne_zero, zero_add] at h
  have hp_sq : ‖paraxialMap c cStar y0‖ ^ 2 = (c / cStar) ^ 2 * ‖y0‖ ^ 2 := by
    rw [paraxialMap_def, norm_sq_fromTransverseAxial, haxis, smul_zero, norm_zero,
      zero_pow two_ne_zero, zero_add, mul_pow, hy0_sq]
  rw [integral_norm_sq_normalizedSpeckleKernelBis_eq hη hℓ0 hcStar hc hwMin hw hB0 hB0_meas hy0,
    integral_norm_sq_normalizedSpeckleKernelBis_eq hη hℓ0 hcStar hcStar hwMin hw hB0 hB0_meas hy0,
    hp_sq, show ‖paraxialMap cStar cStar y0‖ ^ 2 = ‖y0‖ ^ 2 by rw [paraxialMap_self hcStar.ne']]
  simp only [div_self hcStar.ne', one_pow, sub_self, mul_zero]
  let P0 : ℝ := (η⁻¹ * ℓ0 ^ 4 / (16 * Real.pi ^ 2 * ‖y0‖ ^ 2) ^ 2) ^ 2 *
    (Real.pi * cStar * (cStar * ‖y0‖ / ℓ0) ^ 2)
  rw [← mul_assoc, show (c / cStar) ^ 4 * ((η⁻¹ * (c / cStar) ^ 2 * ℓ0 ^ 4 /
      (16 * Real.pi ^ 2 * ((c / cStar) ^ 2 * ‖y0‖ ^ 2)) ^ 2) ^ 2 *
      (Real.pi * cStar * (cStar * ‖y0‖ / ℓ0) ^ 2)) = P0 by
      dsimp only [P0]; field_simp [hc.ne', hcStar.ne', Real.pi_ne_zero, hy0_pos.ne', hℓ0.ne'],
    ← mul_assoc, show (1 : ℝ) * ((η⁻¹ * 1 * ℓ0 ^ 4 / (16 * Real.pi ^ 2 * ‖y0‖ ^ 2) ^ 2) ^ 2 *
      (Real.pi * cStar * (cStar * ‖y0‖ / ℓ0) ^ 2)) = P0 by dsimp only [P0]; ring]
  have hsq_ne : (cStar / c) ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rcases sq_eq_one_iff.mp h with h1 | h1
    · exact hne ((div_eq_one_iff_eq hc.ne').mp h1).symm
    · linarith [div_pos hcStar hc]
  refine mul_lt_mul_of_pos_left ?_ (by dsimp only [P0]; positivity)
  rw [show (∫ ω in B0set, ω ^ 2 * ∫ ξ1 : E2, ‖fresnelAperture ξ1
        (ω * ℓ0 ^ 2 / (cStar * ‖y0‖) * ((cStar / c) ^ 2 - 1))‖ ^ 4) =
      ∫ ω in B0set, ω ^ 2 * ∫ ξ1 : E2, ‖fresnelAperture ξ1
        (ω * (ℓ0 ^ 2 / (cStar * ‖y0‖) * ((cStar / c) ^ 2 - 1)))‖ ^ 4 from
    setIntegral_congr_fun hB0_meas fun ω _ ↦ by ring_nf]
  exact integral_B0set_w2_fresnelAperture_lt hwMin hB0 hB0_pos (mul_ne_zero
    (div_ne_zero (pow_ne_zero 2 hℓ0.ne') (mul_ne_zero hcStar.ne' hy0_pos.ne')) hsq_ne)

/-- **Repaired Proposition `prop:esgtimatorvariance` (`L965--984`)**: for any transverse offset
$s_0 \in \mathbb{R}^2$, depth $t_0 > 0$, and candidate speed $c > 0$ with $c \ne c^\star$,
for all sufficiently small $\eta > 0$ the $(c / c^\star)^4$-normalized paraxial speckle variance
along the travel-time probing curve $y_0(\eta) = (\eta^{1/2} (c^\star)^2 s_0, c^\star t_0)$ is
strictly smaller at $c$ than at $c^\star$. -/
theorem prop_esgtimatorvariance_normalized {s0 : EuclideanSpace ℝ (Fin 2)}
    {t0 ℓ0 cStar c wMin wMax : ℝ} {B0set : Set ℝ}
    (ht0 : 0 < t0) (hℓ0 : 0 < ℓ0) (hcStar : 0 < cStar) (hc : 0 < c) (hne : c ≠ cStar)
    (hwMin : 0 < wMin) (hw : wMin ≤ wMax) (hB0 : B0set ⊆ Icc wMin wMax)
    (hB0_meas : MeasurableSet B0set) (hB0_pos : 0 < ∫ w in B0set, w ^ 2) :
    ∃ η0 > 0, ∀ η ∈ Ioo 0 η0,
      ∫ w : EuclideanSpace ℝ (Fin 3),
          ‖normalizedSpeckleKernelBis η ℓ0 B0set cStar c (probingCurve η s0 t0 cStar) w‖ ^ 2 <
        ∫ w : EuclideanSpace ℝ (Fin 3),
          ‖normalizedSpeckleKernelBis η ℓ0 B0set cStar cStar
            (probingCurve η s0 t0 cStar) w‖ ^ 2 := by
  let J : ℝ → ℝ := fun b ↦ ∫ ω in B0set, ω ^ 2 * ∫ ξ1 : E2, ‖fresnelAperture ξ1 (ω * b)‖ ^ 4
  have _ : IsFiniteMeasure (volume.restrict B0set) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hB0).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)⟩
  have hJ_cont : Continuous J := by
    let I4 : ℝ → ℝ := fun ξ2 ↦ ∫ ξ1 : E2, ‖fresnelAperture ξ1 ξ2‖ ^ 4
    refine continuous_of_dominated (fun b ↦ ((continuous_pow 2).mul
      (continuous_integral_norm_fresnelAperture_pow_four.comp
        (continuous_id.mul continuous_const))).aestronglyMeasurable)
      (fun b ↦ (ae_restrict_of_ae_restrict_of_subset hB0 (ae_restrict_mem measurableSet_Icc)).mono
        fun ω hω ↦ by
        have hI_nn : 0 ≤ I4 (ω * b) := integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 4
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg ω) hI_nn)]
        exact mul_le_mul (pow_le_pow_left₀ (hwMin.le.trans hω.1) hω.2 2)
          (integral_norm_fresnelAperture_pow_four_le_zero _) hI_nn (by positivity))
      (integrable_const (wMax ^ 2 * I4 0)) (.of_forall fun ω ↦ continuous_const.mul
        (continuous_integral_norm_fresnelAperture_pow_four.comp
          (continuous_const.mul continuous_id)))
  let rMin : ℝ := cStar * t0; let rMax : ℝ := cStar * (t0 + 1)
  have hrMin_pos : 0 < rMin := mul_pos hcStar ht0
  have hrMax_pos : 0 < rMax := by dsimp only [rMax]; positivity
  let α : ℝ := ℓ0 ^ 2 / cStar * ((cStar / c) ^ 2 - 1)
  have hα_ne : α ≠ 0 := mul_ne_zero (div_ne_zero (pow_ne_zero 2 hℓ0.ne') hcStar.ne')
    (sub_ne_zero.mpr fun h ↦ by
      rcases sq_eq_one_iff.mp h with h1 | h1
      · exact hne ((div_eq_one_iff_eq hc.ne').mp h1).symm
      · linarith [div_pos hcStar hc])
  let K : Set ℝ := Icc (min (α / rMin) (α / rMax)) (max (α / rMin) (α / rMax))
  obtain ⟨b0, hb0_mem, hb0_max⟩ := (isCompact_Icc : IsCompact K).exists_isMaxOn
    ⟨α / rMin, min_le_left _ _, le_max_left _ _⟩ hJ_cont.continuousOn
  have hb0_ne : b0 ≠ 0 := fun hb0 ↦ by
    rw [hb0] at hb0_mem; rcases lt_or_gt_of_ne hα_ne with hneg | hpos
    · linarith [hb0_mem.2, max_lt (div_neg_of_neg_of_pos hneg hrMin_pos)
        (div_neg_of_neg_of_pos hneg hrMax_pos)]
    · linarith [hb0_mem.1, lt_min (div_pos hpos hrMin_pos) (div_pos hpos hrMax_pos)]
  have hJb0_lt : J b0 < J 0 := by
    simpa only [J, mul_zero] using integral_B0set_w2_fresnelAperture_lt hwMin hB0 hB0_pos hb0_ne
  let ratio : ℝ → ℝ := fun η ↦
    ((t0 ^ 2 + η * cStar ^ 2 * ‖s0‖ ^ 2) / (t0 ^ 2 + η * c ^ 2 * ‖s0‖ ^ 2)) ^ 4
  have hnum_cont : Continuous (fun η : ℝ ↦ t0 ^ 2 + η * cStar ^ 2 * ‖s0‖ ^ 2) := by fun_prop
  have hden_cont : Continuous (fun η : ℝ ↦ t0 ^ 2 + η * c ^ 2 * ‖s0‖ ^ 2) := by fun_prop
  have hratio_cont : ContinuousAt (fun η ↦ ratio η * J b0) 0 :=
    ((hnum_cont.continuousAt.div hden_cont.continuousAt (by simp [ht0.ne'])).pow 4).mul
      continuousAt_const
  obtain ⟨η2, hη2_pos, hη2_lt⟩ := Metric.eventually_nhds_iff.mp (hratio_cont.eventually
    (gt_mem_nhds (by simpa [ratio, div_self (pow_ne_zero 2 ht0.ne')] using hJb0_lt)))
  let η1 : ℝ := 1 / (cStar ^ 2 * ‖s0‖ ^ 2 + 1)
  refine ⟨min η1 η2, lt_min (by dsimp only [η1]; positivity) hη2_pos, fun η hη ↦ ?_⟩
  have hη_pos := hη.1; have hη_lt1 : η < η1 := hη.2.trans_le (min_le_left _ _)
  have hη_lt2 : η < η2 := hη.2.trans_le (min_le_right _ _)
  have hnorm_pc : ∀ c' : ℝ, 0 ≤ c' →
      ‖probingCurve η s0 t0 c'‖ ^ 2 = c' ^ 2 * (t0 ^ 2 + η * c' ^ 2 * ‖s0‖ ^ 2) := fun c' _ ↦ by
    rw [probingCurve_apply, norm_sq_fromTransverseAxial, norm_smul, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg η), Real.norm_of_nonneg (sq_nonneg c'),
      mul_pow, mul_pow, Real.sq_sqrt hη_pos.le]; ring
  let y0 := probingCurve η s0 t0 cStar
  have hy0_sq : ‖y0‖ ^ 2 = cStar ^ 2 * (t0 ^ 2 + η * cStar ^ 2 * ‖s0‖ ^ 2) :=
    hnorm_pc cStar hcStar.le
  have hp_sq : ‖paraxialMap c cStar y0‖ ^ 2 = c ^ 2 * (t0 ^ 2 + η * c ^ 2 * ‖s0‖ ^ 2) := by
    dsimp only [y0]; rw [paraxialMap_probingCurve η s0 t0 c hcStar.ne', hnorm_pc c hc.le]
  have hp_self : ‖paraxialMap cStar cStar y0‖ ^ 2 =
      cStar ^ 2 * (t0 ^ 2 + η * cStar ^ 2 * ‖s0‖ ^ 2) := by rw [paraxialMap_self hcStar.ne', hy0_sq]
  have hy0_ne : y0 ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero, zero_pow two_ne_zero] at hy0_sq
    nlinarith [mul_pos (sq_pos_of_pos hcStar) (sq_pos_of_pos ht0),
      mul_nonneg (mul_nonneg hη_pos.le (sq_nonneg cStar)) (sq_nonneg ‖s0‖)]
  have hy0_pos : 0 < ‖y0‖ := norm_pos_iff.mpr hy0_ne
  have hy0_lo : rMin ≤ ‖y0‖ := le_of_sq_le_sq (by
    rw [hy0_sq]; dsimp only [rMin]; nlinarith [sq_nonneg cStar,
      mul_nonneg (mul_nonneg hη_pos.le (sq_nonneg cStar)) (sq_nonneg ‖s0‖)]) (norm_nonneg _)
  have hy0_hi : ‖y0‖ ≤ rMax := le_of_sq_le_sq (by
    have h1 : η * (cStar ^ 2 * ‖s0‖ ^ 2 + 1) ≤ 1 :=
      (le_div_iff₀ (by positivity : 0 < cStar ^ 2 * ‖s0‖ ^ 2 + 1)).mp hη_lt1.le
    have hbd1 : η * cStar ^ 2 * ‖s0‖ ^ 2 ≤ 1 := by nlinarith [hη_pos.le]
    rw [hy0_sq]; dsimp only [rMax]; nlinarith [sq_nonneg cStar, ht0.le]) hrMax_pos.le
  let β := ℓ0 ^ 2 / (cStar * ‖y0‖) * ((cStar / c) ^ 2 - 1)
  have hβ_mem : β ∈ K := by
    rw [show β = α / ‖y0‖ by dsimp only [β, α]; ring]
    rcases le_or_gt α 0 with hneg | hpos
    · refine ⟨(min_le_left _ _).trans ?_, le_trans ?_ (le_max_right _ _)⟩
      · rw [← neg_le_neg_iff, ← neg_div, ← neg_div]
        exact div_le_div_of_nonneg_left (neg_nonneg.mpr hneg) hrMin_pos hy0_lo
      · rw [← neg_le_neg_iff, ← neg_div, ← neg_div]
        exact div_le_div_of_nonneg_left (neg_nonneg.mpr hneg) hy0_pos hy0_hi
    · exact ⟨(min_le_right _ _).trans (div_le_div_of_nonneg_left hpos.le hy0_pos hy0_hi),
        (div_le_div_of_nonneg_left hpos.le hrMin_pos hy0_lo).trans (le_max_left _ _)⟩
  have hratio_lt : ratio η * J β < J 0 :=
    (mul_le_mul_of_nonneg_left (hb0_max hβ_mem) (pow_nonneg (div_nonneg (by positivity)
      (by positivity)) 4)).trans_lt (hη2_lt (y := η) (by
        simpa [Real.dist_eq, abs_of_pos hη_pos] using hη_lt2))
  let P_eta : ℝ := (η⁻¹ * ℓ0 ^ 4 / (16 * Real.pi ^ 2 * (cStar ^ 2 * (t0 ^ 2 +
    η * cStar ^ 2 * ‖s0‖ ^ 2))) ^ 2) ^ 2 * (Real.pi * cStar * (cStar * ‖y0‖ / ℓ0) ^ 2)
  rw [integral_norm_sq_normalizedSpeckleKernelBis_eq hη_pos hℓ0 hcStar hc hwMin hw hB0 hB0_meas
      hy0_ne,
    integral_norm_sq_normalizedSpeckleKernelBis_eq hη_pos hℓ0 hcStar hcStar hwMin hw hB0 hB0_meas
      hy0_ne, hp_sq, hp_self]
  simp only [div_self hcStar.ne', one_pow, sub_self, mul_zero]
  have hden1 : t0 ^ 2 + η * c ^ 2 * ‖s0‖ ^ 2 ≠ 0 := by positivity
  have hden2 : t0 ^ 2 + η * cStar ^ 2 * ‖s0‖ ^ 2 ≠ 0 := by positivity
  rw [show (∫ ω in B0set, ω ^ 2 * ∫ ξ1 : E2, ‖fresnelAperture ξ1
        (ω * ℓ0 ^ 2 / (cStar * ‖y0‖) * ((cStar / c) ^ 2 - 1))‖ ^ 4) = J β from
      setIntegral_congr_fun hB0_meas fun ω _ ↦ by dsimp only [β]; ring_nf,
    show (∫ ω in B0set, ω ^ 2 * ∫ ξ1 : E2, ‖fresnelAperture ξ1 0‖ ^ 4) = J 0 from
      setIntegral_congr_fun hB0_meas fun ω _ ↦ by simp,
    show (c / cStar) ^ 4 * ((η⁻¹ * (c / cStar) ^ 2 * ℓ0 ^ 4 /
        (16 * Real.pi ^ 2 * (c ^ 2 * (t0 ^ 2 + η * c ^ 2 * ‖s0‖ ^ 2))) ^ 2) ^ 2 *
      (Real.pi * cStar * (cStar * ‖y0‖ / ℓ0) ^ 2) * J β) = P_eta * (ratio η * J β) by
      dsimp only [P_eta, ratio]
      field_simp [hη_pos.ne', hℓ0.ne', hcStar.ne', hc.ne', Real.pi_ne_zero, hden1, hden2],
    show (1 : ℝ) * ((η⁻¹ * 1 * ℓ0 ^ 4 / (16 * Real.pi ^ 2 *
        (cStar ^ 2 * (t0 ^ 2 + η * cStar ^ 2 * ‖s0‖ ^ 2))) ^ 2) ^ 2 *
      (Real.pi * cStar * (cStar * ‖y0‖ / ℓ0) ^ 2) * J 0) = P_eta * J 0 by
      dsimp only [P_eta]; ring]
  exact mul_lt_mul_of_pos_left hratio_lt (by dsimp only [P_eta]; positivity)

/-- At $c = c^\star$, the unnormalized $L^2(\mathbb{R}^3)$ norm squared of `speckleKernelBis`
has strictly negative derivative
$-(4 / c^\star) (1 + 2 \lVert \mathbf{P}^\perp y_0 \rVert^2 / \lVert y_0 \rVert^2)
\int_{\mathbb{R}^3} \lVert \mathrm{speckleKernelBis}(c^\star, w) \rVert^2\,\mathrm{d}w$. -/
theorem hasDerivAt_integral_norm_sq_speckleKernelBis_at {η ℓ0 cStar wMin wMax : ℝ}
    {B0set : Set ℝ} {y0 : EuclideanSpace ℝ (Fin 3)}
    (hη : 0 < η) (hℓ0 : 0 < ℓ0) (hcStar : 0 < cStar) (hy0 : y0 ≠ 0)
    (hwMin : 0 < wMin) (hw : wMin ≤ wMax) (hB0 : B0set ⊆ Icc wMin wMax)
    (hB0_meas : MeasurableSet B0set) :
    HasDerivAt
      (fun c ↦ ∫ w : EuclideanSpace ℝ (Fin 3), ‖speckleKernelBis η ℓ0 B0set cStar c y0 w‖ ^ 2)
      (-(4 / cStar) * (1 + 2 * ‖transverseProj y0‖ ^ 2 / ‖y0‖ ^ 2) *
        ∫ w : EuclideanSpace ℝ (Fin 3), ‖speckleKernelBis η ℓ0 B0set cStar cStar y0 w‖ ^ 2)
      cStar := by
  have hy0_pos : 0 < ‖y0‖ := norm_pos_iff.mpr hy0
  let a : ℝ := ‖transverseProj y0‖ ^ 2; let b : ℝ := axialCoord y0 ^ 2
  have hab : a + b = ‖y0‖ ^ 2 := by
    have h := norm_sq_fromTransverseAxial (transverseProj y0) (axialCoord y0)
    rw [fromTransverseAxial_eta] at h; exact h.symm
  let D : ℝ → ℝ := fun c ↦ (c / cStar) ^ 3 * a + (c / cStar) * b
  have hDcStar : D cStar = ‖y0‖ ^ 2 := by
    dsimp only [D]; rw [div_self hcStar.ne', one_pow, one_mul, one_mul, hab]
  have hD_der : HasDerivAt D ((3 * a + b) / cStar) cStar := by
    have h1 : HasDerivAt (fun c ↦ (c / cStar) ^ 3 * a) (3 * (1 / cStar) * a) cStar := by
      simpa [div_self hcStar.ne', Nat.cast_ofNat] using
        (((hasDerivAt_id cStar).div_const cStar).pow 3).mul_const a
    exact (h1.add (((hasDerivAt_id cStar).div_const cStar).mul_const b)).congr_deriv (by ring)
  have hg_der : HasDerivAt (fun c ↦ (D c ^ 4)⁻¹)
      (-(4 / cStar) * (1 + 2 * a / ‖y0‖ ^ 2) * (D cStar ^ 4)⁻¹) cStar := by
    refine ((hD_der.pow 4).inv ?_).congr_deriv ?_
    · simp only [Pi.pow_apply]; rw [hDcStar]; positivity
    · simp only [Pi.pow_apply, hDcStar]; rw [show 3 * a + b = ‖y0‖ ^ 2 + 2 * a by linarith [hab]]
      field_simp [hcStar.ne', hy0_pos.ne']; ring
  let I4 : ℝ → ℝ := fun ξ2 ↦ ∫ ξ1 : E2, ‖fresnelAperture ξ1 ξ2‖ ^ 4
  let β : ℝ → ℝ := fun c ↦ ℓ0 ^ 2 / (cStar * ‖y0‖) * ((cStar / c) ^ 2 - 1)
  let J : ℝ → ℝ := fun c ↦ ∫ ω in B0set, ω ^ 2 * I4 (ω * β c)
  let s : Set ℝ := Ioo (cStar / 2) (3 * cStar / 2)
  have hs_nhds : s ∈ 𝓝 cStar := Ioo_mem_nhds (by linarith) (by linarith)
  have hJ_der : HasDerivAt J 0 cStar := by
    obtain ⟨C_I4, hC_I4, hI4_bd⟩ := integral_norm_fresnelAperture_pow_four_sub_zero_le
    let M_β : ℝ := 10 * ℓ0 ^ 2 / (cStar ^ 2 * ‖y0‖)
    let C_J : ℝ := volume.real B0set * wMax ^ 4 * C_I4 * M_β ^ 2
    have hB0_vol : volume B0set < ⊤ :=
      (measure_mono hB0).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
    refine hasDerivAt_zero_of_sq_le (C := C_J) (Filter.eventually_of_mem hs_nhds fun c hc ↦ ?_)
    have hc_gt : cStar / 2 < c := hc.1; have hc_lt : c < 3 * cStar / 2 := hc.2
    have hc_pos : 0 < c := by linarith
    have hβ_bd : |β c| ≤ M_β * |c - cStar| := by
      have hfac : (cStar / c) ^ 2 - 1 = (cStar - c) * (cStar + c) / c ^ 2 := by
        field_simp [hc_pos.ne']; ring
      have hden : (cStar / 2) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (by positivity) hc_gt.le 2
      have hnum : (cStar + c) / c ^ 2 ≤ 10 / cStar := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hc_pos) hcStar]
        have hden4 : cStar ^ 2 / 4 = (cStar / 2) ^ 2 := by ring
        nlinarith [sq_nonneg cStar]
      simp only [β, M_β, hfac, abs_mul, abs_div, abs_sub_comm cStar c,
        abs_of_pos (pow_pos hℓ0 2), abs_of_pos hcStar, abs_of_pos hy0_pos,
        abs_of_pos (add_pos hcStar hc_pos), abs_of_pos (sq_pos_of_pos hc_pos)]
      calc ℓ0 ^ 2 / (cStar * ‖y0‖) * (|c - cStar| * (cStar + c) / c ^ 2)
          = ℓ0 ^ 2 / (cStar * ‖y0‖) * ((cStar + c) / c ^ 2) * |c - cStar| := by ring
        _ ≤ ℓ0 ^ 2 / (cStar * ‖y0‖) * (10 / cStar) * |c - cStar| := by gcongr
        _ = 10 * ℓ0 ^ 2 / (cStar ^ 2 * ‖y0‖) * |c - cStar| := by ring
    have hsub_eq : J c - J cStar = ∫ ω in B0set, (ω ^ 2 * I4 (ω * β c) - ω ^ 2 * I4 0) := by
      have hintc : IntegrableOn (fun ω : ℝ ↦ ω ^ 2 * I4 (ω * β c)) B0set :=
        ((continuous_pow 2).mul (continuous_integral_norm_fresnelAperture_pow_four.comp
          (continuous_id.mul continuous_const))).continuousOn.integrableOn_Icc.mono_set hB0
      have hint0 : IntegrableOn (fun ω : ℝ ↦ ω ^ 2 * I4 0) B0set :=
        ((continuous_pow 2).mul continuous_const).continuousOn.integrableOn_Icc.mono_set hB0
      dsimp only [J]; simp_rw [show β cStar = 0 by dsimp only [β]; simp [hcStar.ne'], mul_zero]
      exact (integral_sub hintc hint0).symm
    rw [hsub_eq, ← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const hB0_vol
      (C := wMax ^ 4 * C_I4 * M_β ^ 2 * (c - cStar) ^ 2) fun ω hω ↦ ?_).trans_eq (by
      dsimp only [C_J]; ring)
    have hω4 : ω ^ 4 ≤ wMax ^ 4 := pow_le_pow_left₀ (hwMin.le.trans (hB0 hω).1) (hB0 hω).2 4
    have hβ_sq : β c ^ 2 ≤ M_β ^ 2 * (c - cStar) ^ 2 := by
      simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg (β c)) hβ_bd 2
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg ω)]
    calc ω ^ 2 * |I4 (ω * β c) - I4 0|
        ≤ ω ^ 2 * (C_I4 * (ω * β c) ^ 2) := mul_le_mul_of_nonneg_left (hI4_bd _) (sq_nonneg _)
      _ = ω ^ 4 * C_I4 * β c ^ 2 := by ring
      _ ≤ wMax ^ 4 * C_I4 * (M_β ^ 2 * (c - cStar) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hω4 hC_I4) hβ_sq (sq_nonneg _) (by positivity)
      _ = wMax ^ 4 * C_I4 * M_β ^ 2 * (c - cStar) ^ 2 := by ring
  let K_const : ℝ :=
    (η⁻¹ * ℓ0 ^ 4 / (16 * Real.pi ^ 2) ^ 2) ^ 2 * (Real.pi * cStar * (cStar * ‖y0‖ / ℓ0) ^ 2)
  have heq_ev : (fun c : ℝ ↦ K_const * (D c ^ 4)⁻¹ * J c) =ᶠ[𝓝 cStar]
      fun c ↦ ∫ w : E3, ‖speckleKernelBis η ℓ0 B0set cStar c y0 w‖ ^ 2 := by
    filter_upwards [hs_nhds] with c hc
    have hc_pos : 0 < c := by dsimp only [s] at hc; linarith [hc.1]
    rw [integral_norm_sq_speckleKernelBis_eq hη hℓ0 hcStar hc_pos hwMin hw hB0 hB0_meas hy0,
      show ‖paraxialMap c cStar y0‖ ^ 2 = (c / cStar) * D c by
        rw [paraxialMap_def, norm_sq_fromTransverseAxial, norm_smul,
          Real.norm_of_nonneg (sq_nonneg (c / cStar)), mul_pow]; dsimp only [D, a, b]; ring,
      show (∫ ω in B0set, ω ^ 2 * ∫ ξ1 : E2, ‖fresnelAperture ξ1
          (ω * ℓ0 ^ 2 / (cStar * ‖y0‖) * ((cStar / c) ^ 2 - 1))‖ ^ 4) = J c from
        setIntegral_congr_fun hB0_meas fun ω _ ↦ by dsimp only [I4, β]; ring_nf]
    have hD_pos : 0 < D c := by
      dsimp only [D]; by_cases ha : a = 0
      · have hb_pos : 0 < b := by nlinarith [sq_pos_of_pos hy0_pos]
        rw [ha, mul_zero, zero_add]; exact mul_pos (div_pos hc_pos hcStar) hb_pos
      · have ha_pos : 0 < a := lt_of_le_of_ne (sq_nonneg _) (Ne.symm ha)
        nlinarith [pow_pos (div_pos hc_pos hcStar) 3, div_pos hc_pos hcStar,
          sq_nonneg (axialCoord y0)]
    dsimp only [K_const]; field_simp [hc_pos.ne', hcStar.ne', hD_pos.ne', Real.pi_ne_zero, hℓ0.ne']
  refine (((hg_der.const_mul K_const).mul hJ_der).congr_of_eventuallyEq
    heq_ev.symm).congr_deriv ?_
  rw [← heq_ev.eq_of_nhds]; dsimp only [a]; ring

/-- Counterexample refuting the literal unnormalized `prop:esgtimatorvariance` (`L965--970`):
whenever $\int_{B_0} \omega^2\,\mathrm{d}\omega > 0$ and $y_0 \ne 0$, there exists
$c \in (0, c^\star)$ with strictly larger unnormalized $L^2(\mathbb{R}^3)$ speckle variance than at
$c = c^\star$. -/
theorem exists_lt_integral_norm_sq_speckleKernelBis {η ℓ0 cStar wMin wMax : ℝ}
    {B0set : Set ℝ} {y0 : EuclideanSpace ℝ (Fin 3)}
    (hη : 0 < η) (hℓ0 : 0 < ℓ0) (hcStar : 0 < cStar) (hy0 : y0 ≠ 0)
    (hwMin : 0 < wMin) (hw : wMin ≤ wMax) (hB0 : B0set ⊆ Icc wMin wMax)
    (hB0_meas : MeasurableSet B0set) (hB0_pos : 0 < ∫ w in B0set, w ^ 2) :
    ∃ c ∈ Ioo 0 cStar,
      ∫ w : EuclideanSpace ℝ (Fin 3), ‖speckleKernelBis η ℓ0 B0set cStar cStar y0 w‖ ^ 2 <
        ∫ w : EuclideanSpace ℝ (Fin 3), ‖speckleKernelBis η ℓ0 B0set cStar c y0 w‖ ^ 2 := by
  let f : ℝ → ℝ := fun c ↦ ∫ w : E3, ‖speckleKernelBis η ℓ0 B0set cStar c y0 w‖ ^ 2
  have hf_pos : 0 < f cStar := by
    dsimp only [f]
    rw [integral_norm_sq_speckleKernelBis_eq hη hℓ0 hcStar hcStar hwMin hw hB0 hB0_meas hy0]
    simp only [div_self hcStar.ne', one_pow, sub_self, mul_zero]
    have hJ_pos : 0 < ∫ ω in B0set, ω ^ 2 * ∫ ξ1 : E2, ‖fresnelAperture ξ1 0‖ ^ 4 := by
      simp_rw [mul_comm _ (∫ ξ1 : E2, ‖fresnelAperture ξ1 0‖ ^ 4), integral_const_mul]
      exact mul_pos (integral_norm_fresnelAperture_pow_four_pos 0) hB0_pos
    have hp_ne : ‖paraxialMap cStar cStar y0‖ ≠ 0 := by
      rw [paraxialMap_self hcStar.ne']; exact norm_ne_zero_iff.mpr hy0
    positivity
  have hslope_neg : -(4 / cStar) * (1 + 2 * ‖transverseProj y0‖ ^ 2 / ‖y0‖ ^ 2) * f cStar < 0 := by
    have h1 : 0 < (4 / cStar) * (1 + 2 * ‖transverseProj y0‖ ^ 2 / ‖y0‖ ^ 2) := by positivity
    nlinarith
  obtain ⟨t, ht1, ht2, ht3⟩ :=
    (((hasDerivAt_integral_norm_sq_speckleKernelBis_at
      hη hℓ0 hcStar hy0 hwMin hw hB0 hB0_meas).tendsto_slope_zero_left.eventually
      (gt_mem_nhds hslope_neg)).and
    ((((tendsto_const_nhds.add tendsto_id).mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds (by linarith : (0 : ℝ) < cStar + 0))).and eventually_mem_nhdsWithin)).exists
  have ht_lt : t < 0 := ht3; have hc_pos : 0 < cStar + t := ht2
  have hlt : f cStar < f (cStar + t) := by
    have h1 : 0 < t * (t⁻¹ * (f (cStar + t) - f cStar)) := mul_pos_of_neg_of_neg ht_lt ht1
    rw [show t * (t⁻¹ * (f (cStar + t) - f cStar)) = f (cStar + t) - f cStar by
      field_simp [ht_lt.ne]] at h1; linarith
  exact ⟨cStar + t, ⟨hc_pos, by linarith⟩, hlt⟩

end Papers.arxiv_2505_07566

end

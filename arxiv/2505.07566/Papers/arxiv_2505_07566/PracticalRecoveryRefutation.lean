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
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2505_07566.Defs
public import Papers.arxiv_2505_07566.PracticalEstimator

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Papers.arxiv_2505_07566.FocalSpots
import Papers.arxiv_2505_07566.ParaxialPSFExpansions
import Papers.arxiv_2505_07566.PoissonMedium
import Papers.arxiv_2505_07566.SpeckleAndPracticalRefutations
import Papers.arxiv_2505_07566.SpeckleImaging
import Papers.arxiv_2505_07566.SpeckleVarianceEstimator
import Papers.arxiv_2505_07566.StationaryMedium

/-!
# Practical Recovery Refutation in the §2.5 Regime (`arXiv:2505.07566`)

Formalizes the exact refutation of unnormalized row-variance deterministic recovery
(Section 4.5.2, `article_amsart.tex:1149--1152`) on the stationary spatially $\alpha$-mixing
Poisson--Boolean random medium in the genuine §2.5 asymptotic regime
$c^\star / \omega_c < \ell < \mathrm{diam}(D)$, $\varepsilon \le \eta^{5/2}$, under standard Lean
axioms.

## Main declarations

* `not_practical_deterministic_recovery_exact`: for a §2.5-regime Poisson--Boolean setup and a
  uniform speed grid ($N_c = 4$, $c_{\min} < c^\star < c_{\max}$), for every $N_\Delta \ge 1$ and
  every admissible spatial shift family $\lVert \Delta z_i \rVert < \eta c^\star / \omega_0$,
  there is a measurable positive-probability event on which every maximizer $j^\star$ of
  `practicalEstimatorRowVar` satisfies $|c^\star - c_{j^\star}| > \Delta c$.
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

/-! ### 1. Local Utility and Perturbation Lemmas -/

private lemma setIntegral_Icc_sq_pos' {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    0 < ∫ w in Icc a b, w ^ 2 := by
  have hle : a ^ 2 * volume.real (Icc a b) ≤ ∫ w in Icc a b, w ^ 2 := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne))
      ((continuous_pow 2).continuousOn.integrableOn_Icc) measurableSet_Icc fun w hw ↦ ?_
    exact pow_le_pow_left₀ ha.le hw.1 2
  have hvol : 0 < volume.real (Icc a b) := by
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    linarith
  linarith [mul_pos (sq_pos_of_pos ha) hvol]

private lemma measure_probeCube2_lt_top' (ℓ : ℝ) : volume (probeCube 2 ℓ) < ⊤ :=
  (isBounded_piIcc (d := 2) (a := -ℓ) (b := ℓ)
    fun _ h i ↦ (mem_probeCube_iff.mp h) i).measure_lt_top

private lemma axial_probe_dist_ge' {y : E3} {ℓ m : ℝ} (hy : m ≤ axialCoord y)
    {x : E3} (hx : x ∈ probeEmbed '' probeCube 2 ℓ) : m ≤ dist y x := by
  rcases hx with ⟨u, _, rfl⟩
  have h1 : m ≤ axialCoord (y - probeEmbed u) := by
    rw [axialCoord_sub, probeEmbed_apply, axialCoord_fromTransverseAxial, sub_zero]; exact hy
  exact h1.trans
    ((le_abs_self _).trans ((abs_axialCoord_le_norm _).trans_eq (dist_eq_norm _ _).symm))

private lemma helmholtzGreen3D_eq_div'' (k : ℝ) (x y : E3) : hg3 k x y =
    cexp (cI * (k : ℂ) * (‖x - y‖ : ℂ)) / (4 * (Real.pi : ℂ) * (‖x - y‖ : ℂ)) := by
  by_cases hxy : x = y <;> [subst hxy; exact HelmholtzPDE.helmholtzGreen3D_eq_of_ne k hxy]; simp

private lemma image_div_Icc_one_two' {η : ℝ} (hη : 0 < η) :
    (fun w : ℝ ↦ w / η) '' Icc (1 : ℝ) 2 = Icc (1 / η) (2 / η) := by
  ext t; simp only [mem_image, mem_Icc]
  exact ⟨fun ⟨w, hw, h⟩ ↦ h ▸ ⟨div_le_div_of_nonneg_right hw.1 hη.le,
      div_le_div_of_nonneg_right hw.2 hη.le⟩,
    fun ht ↦ ⟨t * η, ⟨(div_le_iff₀ hη).mp ht.1, (le_div_iff₀ hη).mp ht.2⟩,
      by field_simp [hη.ne']⟩⟩

private lemma norm_transverseProj_le' (v : E3) : ‖transverseProj v‖ ≤ ‖v‖ := by
  have h := norm_sq_fromTransverseAxial (transverseProj v) (axialCoord v)
  rw [fromTransverseAxial_eta] at h
  exact le_of_sq_le_sq (by linarith [sq_nonneg (axialCoord v)]) (norm_nonneg _)

private lemma exists_pair_speckleKernelBis_lt :
    let y0 : E3 := fromTransverseAxial (0 : E2) 1
    let B0set : Set ℝ := Icc (1 : ℝ) 2
    ∃ δ ∈ Ioo (0 : ℝ) (1 / 4),
      (∫ w : E3, ‖speckleKernelBis 1 1 B0set 1 (1 - δ / 7) y0 w‖ ^ 2) <
        ∫ w : E3, ‖speckleKernelBis 1 1 B0set 1 (1 - δ) y0 w‖ ^ 2 := by
  intro y0 B0set
  let g : ℝ → ℝ := fun c ↦ ∫ w : E3, ‖speckleKernelBis 1 1 B0set 1 c y0 w‖ ^ 2
  have hy0_ne : y0 ≠ 0 := fun h ↦ by have h1 := congrArg axialCoord h; simp [y0] at h1
  have hg_pos : 0 < g 1 := by
    dsimp only [g]
    rw [integral_norm_sq_speckleKernelBis_eq (wMax := 2) one_pos one_pos one_pos one_pos one_pos
      (by norm_num) Subset.rfl measurableSet_Icc hy0_ne]
    simp only [div_self one_ne_zero, one_pow, sub_self, mul_zero]
    have hJ_pos : 0 < ∫ ω in B0set, ω ^ 2 * ∫ ξ1 : E2, ‖fresnelAperture ξ1 0‖ ^ 4 := by
      simp_rw [mul_comm _ (∫ ξ1 : E2, ‖fresnelAperture ξ1 0‖ ^ 4), integral_const_mul]
      exact mul_pos (integral_norm_fresnelAperture_pow_four_pos 0)
        (setIntegral_Icc_sq_pos' (by norm_num) (by norm_num))
    have hp_ne : ‖paraxialMap 1 1 y0‖ ≠ 0 := by
      rw [paraxialMap_self one_ne_zero]; exact norm_ne_zero_iff.mpr hy0_ne
    positivity
  have hder : HasDerivAt g (-(4 : ℝ) * g 1) 1 := by
    have h := hasDerivAt_integral_norm_sq_speckleKernelBis_at (wMax := 2) one_pos one_pos one_pos
      hy0_ne one_pos (by norm_num) Subset.rfl measurableSet_Icc
    exact h.congr_deriv (by
      dsimp only [g]
      rw [show transverseProj y0 = 0 from transverseProj_fromTransverseAxial 0 1, norm_zero]
      ring)
  let s : ℝ → ℝ := fun t ↦ t⁻¹ * (g (1 + t) - g 1)
  have hlim : Tendsto s (𝓝[<] 0) (𝓝 (-(4 : ℝ) * g 1)) := by
    simpa [s, smul_eq_mul] using hder.tendsto_slope_zero_left
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhdsWithin_iff.mp
    (hlim.eventually (Ioo_mem_nhds (by linarith : -(5 : ℝ) * g 1 < -(4 : ℝ) * g 1)
      (by linarith : -(4 : ℝ) * g 1 < -(3 : ℝ) * g 1)))
  let δ : ℝ := min (r / 2) (1 / 8)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (by norm_num)
  have hδ_lt14 : δ < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
  have hδ_ltr : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  have hs1 : s (-δ) < -(3 : ℝ) * g 1 :=
    (hr_sub ⟨by rw [mem_ball_zero_iff, norm_neg, Real.norm_of_nonneg hδ_pos.le]; exact hδ_ltr,
      by change -δ < 0; linarith⟩).2
  have hs2 : -(5 : ℝ) * g 1 < s (-(δ / 7)) :=
    (hr_sub ⟨by
      rw [mem_ball_zero_iff, norm_neg, Real.norm_of_nonneg (by positivity)]; linarith,
      by change -(δ / 7) < 0; linarith⟩).1
  have h1 : 3 * δ * g 1 < g (1 - δ) - g 1 := by
    have hmul := mul_lt_mul_of_neg_left hs1 (by linarith : -δ < 0)
    have hlhs : (-δ) * s (-δ) = g (1 - δ) - g 1 := by
      dsimp only [s]; rw [show (1 : ℝ) + -δ = 1 - δ by ring]; field_simp [hδ_pos.ne']
    linarith
  have h2 : g (1 - δ / 7) - g 1 < (5 / 7 : ℝ) * δ * g 1 := by
    have hmul := mul_lt_mul_of_neg_left hs2 (by linarith : -(δ / 7) < 0)
    have hlhs : (-(δ / 7)) * s (-(δ / 7)) = g (1 - δ / 7) - g 1 := by
      dsimp only [s]; rw [show (1 : ℝ) + -(δ / 7) = 1 - δ / 7 by ring]; field_simp [hδ_pos.ne']
    linarith
  exact ⟨δ, ⟨hδ_pos, hδ_lt14⟩, by dsimp only [g] at h1 h2; nlinarith [mul_pos hδ_pos hg_pos]⟩

private lemma norm_prod5_sub_one_le {a1 e2 a3 b3 a4 b4 G1 G2 : ℂ}
    (he2 : ‖e2‖ ≤ 1) (ha3 : ‖a3‖ ≤ 1) (hb3 : ‖b3‖ ≤ 1) (ha4 : ‖a4‖ ≤ 1) (hb4 : ‖b4‖ ≤ 1)
    (hG1 : ‖G1‖ ≤ 4) (hG2 : ‖G2‖ ≤ 4) :
    ‖a1 * e2 * a3 * a4 * G1 ^ 2 - 1 * e2 * b3 * b4 * G2 ^ 2‖ ≤
      16 * ‖a1 - 1‖ + 16 * ‖a3 - b3‖ + 16 * ‖a4 - b4‖ + 8 * ‖G1 - G2‖ := by
  have heq : a1 * e2 * a3 * a4 * G1 ^ 2 - 1 * e2 * b3 * b4 * G2 ^ 2 =
      ((a1 - 1) * e2 * a3 * a4 * G1 ^ 2 + e2 * (a3 - b3) * a4 * G1 ^ 2) +
      (e2 * b3 * (a4 - b4) * G1 ^ 2 + e2 * b3 * b4 * ((G1 - G2) * (G1 + G2))) := by ring
  rw [heq]
  have hG1sq : ‖G1 ^ 2‖ ≤ 16 := by
    rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) hG1 2).trans_eq (by norm_num)
  have hGsum : ‖G1 + G2‖ ≤ 8 :=
    ((norm_add_le _ _).trans (add_le_add hG1 hG2)).trans_eq (by norm_num)
  have ht1 : ‖(a1 - 1) * e2 * a3 * a4 * G1 ^ 2‖ ≤ 16 * ‖a1 - 1‖ := by
    simp only [norm_mul]
    have h1 : ‖e2‖ * ‖a3‖ * ‖a4‖ * ‖G1 ^ 2‖ ≤ 1 * 1 * 1 * 16 := by gcongr
    nlinarith [norm_nonneg (a1 - 1)]
  have ht2 : ‖e2 * (a3 - b3) * a4 * G1 ^ 2‖ ≤ 16 * ‖a3 - b3‖ := by
    simp only [norm_mul]
    have h1 : ‖e2‖ * ‖a4‖ * ‖G1 ^ 2‖ ≤ 1 * 1 * 16 := by gcongr
    nlinarith [norm_nonneg (a3 - b3)]
  have ht3 : ‖e2 * b3 * (a4 - b4) * G1 ^ 2‖ ≤ 16 * ‖a4 - b4‖ := by
    simp only [norm_mul]
    have h1 : ‖e2‖ * ‖b3‖ * ‖G1 ^ 2‖ ≤ 1 * 1 * 16 := by gcongr
    nlinarith [norm_nonneg (a4 - b4)]
  have ht4 : ‖e2 * b3 * b4 * ((G1 - G2) * (G1 + G2))‖ ≤ 8 * ‖G1 - G2‖ := by
    simp only [norm_mul]
    have h1 : ‖e2‖ * ‖b3‖ * ‖b4‖ * ‖G1 + G2‖ ≤ 1 * 1 * 1 * 8 := by gcongr
    nlinarith [norm_nonneg (G1 - G2)]
  exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ht1 ht2))
    ((norm_add_le _ _).trans (add_le_add ht3 ht4)))).trans_eq (by ring)

private lemma speckleKernelBis_integrand_sub_le {Rmax c' η ω : ℝ} {y0' w : E3}
    (hRmax : 1 ≤ Rmax) (hc' : c' ∈ Icc (1 / 2 : ℝ) 1) (hη : η ∈ Ioo (0 : ℝ) (1 / 64))
    (hω : ω ∈ Icc (1 : ℝ) 2) (hw : ‖w‖ ≤ Rmax) (hy0'_lo : (3 / 4 : ℝ) ≤ ‖y0'‖)
    (hy0'_inv : |‖y0'‖⁻¹ - 1| ≤ 8 * Real.sqrt η)
    (hrTr_bd : ‖rescaledTransverse η y0'‖ ≤ 3 * Real.sqrt η) :
    let y0 : E3 := fromTransverseAxial (0 : E2) 1
    ‖((ω ^ 2 : ℝ) : ℂ) *
      cexp (-cI * ((2 * ω / (1 * ‖y0'‖) * (c' / 1) ^ 2 *
        ⟪transverseProj w, rescaledTransverse η y0'⟫_ℝ : ℝ) : ℂ)) *
      cexp (-cI * ((2 * ω / 1 * axialCoord w : ℝ) : ℂ)) *
      cexp (-cI * ((ω / (1 * ‖y0'‖) * (c' / 1) ^ 2 * ‖transverseProj w‖ ^ 2 : ℝ) : ℂ)) *
      cexp (cI * ((ω / 1 * ((c' / 1) ^ 2 - 1) *
        (‖rescaledTransverse η y0' + transverseProj w‖ ^ 2 / ‖y0'‖) : ℝ) : ℂ)) *
      fresnelAperture ((ω * 1 / (1 * ‖y0'‖)) • transverseProj w)
        (ω * 1 ^ 2 / (1 * ‖y0'‖) * ((1 / c') ^ 2 - 1)) ^ 2 -
     ((ω ^ 2 : ℝ) : ℂ) *
      cexp (-cI * ((2 * ω / (1 * ‖y0‖) * (c' / 1) ^ 2 *
        ⟪transverseProj w, rescaledTransverse 1 y0⟫_ℝ : ℝ) : ℂ)) *
      cexp (-cI * ((2 * ω / 1 * axialCoord w : ℝ) : ℂ)) *
      cexp (-cI * ((ω / (1 * ‖y0‖) * (c' / 1) ^ 2 * ‖transverseProj w‖ ^ 2 : ℝ) : ℂ)) *
      cexp (cI * ((ω / 1 * ((c' / 1) ^ 2 - 1) *
        (‖rescaledTransverse 1 y0 + transverseProj w‖ ^ 2 / ‖y0‖) : ℝ) : ℂ)) *
      fresnelAperture ((ω * 1 / (1 * ‖y0‖)) • transverseProj w)
        (ω * 1 ^ 2 / (1 * ‖y0‖) * ((1 / c') ^ 2 - 1)) ^ 2‖ ≤
      20000 * Rmax ^ 2 * Real.sqrt η := by
  intro y0
  have hc'_pos : 0 < c' := by linarith [hc'.1]
  have hsq_pos : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη.1
  have hsq_lt : Real.sqrt η < 1 / 8 := lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    (by rw [Real.sq_sqrt hη.1.le]; linarith [hη.2])
  have hω0 : 0 ≤ ω := by linarith [hω.1]
  have hω2 : ω ≤ 2 := hω.2
  have hwP : ‖transverseProj w‖ ≤ Rmax := (norm_transverseProj_le' w).trans hw
  have hy0_norm : ‖y0‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simp [y0, norm_sq_fromTransverseAxial])
  have hrTr0 : rescaledTransverse 1 y0 = 0 := by simp [rescaledTransverse_apply, y0]
  have hneg_norm : ∀ a : ℝ, ‖cexp (-cI * (a : ℂ))‖ ≤ 1 := fun a ↦ by
    rw [show -cI * (a : ℂ) = ((-a : ℝ) : ℂ) * cI by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hpos_norm : ∀ a : ℝ, ‖cexp (cI * (a : ℂ))‖ ≤ 1 := fun a ↦ by
    rw [mul_comm cI, Complex.norm_exp_ofReal_mul_I]
  have hneg_sub : ∀ a b : ℝ, ‖cexp (-cI * (a : ℂ)) - cexp (-cI * (b : ℂ))‖ ≤ |a - b| :=
    fun a b ↦ by
      rw [show -cI * (a : ℂ) = cI * ((-a : ℝ) : ℂ) by push_cast; ring,
        show -cI * (b : ℂ) = cI * ((-b : ℝ) : ℂ) by push_cast; ring]
      exact (norm_cexp_I_mul_sub_le (-a) (-b)).trans_eq (by rw [neg_sub_neg, abs_sub_comm])
  rw [hrTr0]; simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, Complex.exp_zero]
  rw [show ∀ (p a1 e2 a3 a4 g1 b3 b4 g2 : ℂ),
      p * a1 * e2 * a3 * a4 * g1 - p * 1 * e2 * b3 * b4 * g2 =
        p * (a1 * e2 * a3 * a4 * g1 - 1 * e2 * b3 * b4 * g2) by intros; ring,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ω)]
  have hd1 : ‖cexp (-cI * ((2 * ω / (1 * ‖y0'‖) * (c' / 1) ^ 2 *
      ⟪transverseProj w, rescaledTransverse η y0'⟫_ℝ : ℝ) : ℂ)) - 1‖ ≤
      16 * Rmax * Real.sqrt η := by
    rw [show (1 : ℂ) = cexp (-cI * ((0 : ℝ) : ℂ)) by simp]
    refine (hneg_sub _ 0).trans ?_
    rw [sub_zero, one_mul, div_one, abs_mul, abs_mul, abs_div,
      abs_of_nonneg (by positivity : 0 ≤ 2 * ω), abs_of_pos (by linarith [hy0'_lo] : 0 < ‖y0'‖),
      abs_of_nonneg (sq_nonneg c')]
    have hcs : |⟪transverseProj w, rescaledTransverse η y0'⟫_ℝ| ≤ Rmax * (3 * Real.sqrt η) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul hwP hrTr_bd (norm_nonneg _) (by positivity))
    have hfac : 2 * ω / ‖y0'‖ * c' ^ 2 ≤ 16 / 3 := by
      have hdiv : 2 * ω / ‖y0'‖ ≤ 4 / (3 / 4 : ℝ) :=
        div_le_div₀ (by norm_num) (by linarith) (by norm_num) hy0'_lo
      have hc2 : c' ^ 2 ≤ 1 := (pow_le_pow_left₀ hc'_pos.le hc'.2 2).trans_eq (one_pow 2)
      exact (mul_le_mul hdiv hc2 (sq_nonneg _) (by norm_num)).trans_eq (by norm_num)
    exact (mul_le_mul hfac hcs (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hd3 : ‖cexp (-cI * ((ω / (1 * ‖y0'‖) * (c' / 1) ^ 2 * ‖transverseProj w‖ ^ 2 : ℝ) : ℂ)) -
      cexp (-cI * ((ω / (1 * ‖y0‖) * (c' / 1) ^ 2 * ‖transverseProj w‖ ^ 2 : ℝ) : ℂ))‖ ≤
      16 * Rmax ^ 2 * Real.sqrt η := by
    refine (hneg_sub _ _).trans ?_
    rw [hy0_norm, one_mul, one_mul, div_one, div_one,
      show ω / ‖y0'‖ * c' ^ 2 * ‖transverseProj w‖ ^ 2 - ω * c' ^ 2 * ‖transverseProj w‖ ^ 2 =
        ω * c' ^ 2 * ‖transverseProj w‖ ^ 2 * (‖y0'‖⁻¹ - 1) by ring,
      abs_mul, abs_of_nonneg (by positivity)]
    have h1 : ω * c' ^ 2 * ‖transverseProj w‖ ^ 2 ≤ 2 * Rmax ^ 2 := by
      have hc2 : c' ^ 2 ≤ 1 := (pow_le_pow_left₀ hc'_pos.le hc'.2 2).trans_eq (one_pow 2)
      have hw2 : ‖transverseProj w‖ ^ 2 ≤ Rmax ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hwP 2
      exact (mul_le_mul (mul_le_mul hω2 hc2 (sq_nonneg _) (by norm_num)) hw2
        (sq_nonneg _) (by positivity)).trans_eq (by ring)
    exact (mul_le_mul h1 hy0'_inv (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hd4 : ‖cexp (cI * ((ω / 1 * ((c' / 1) ^ 2 - 1) *
        (‖rescaledTransverse η y0' + transverseProj w‖ ^ 2 / ‖y0'‖) : ℝ) : ℂ)) -
      cexp (cI * ((ω / 1 * ((c' / 1) ^ 2 - 1) *
        (‖0 + transverseProj w‖ ^ 2 / ‖y0‖) : ℝ) : ℂ))‖ ≤
      40 * Rmax ^ 2 * Real.sqrt η := by
    refine (norm_cexp_I_mul_sub_le _ _).trans ?_
    rw [hy0_norm, div_one, div_one, div_one, zero_add, ← mul_sub, abs_mul, abs_mul,
      abs_of_nonneg hω0]
    have hc2_le : c' ^ 2 ≤ 1 := (pow_le_pow_left₀ hc'_pos.le hc'.2 2).trans_eq (one_pow 2)
    have hc_bd : |c' ^ 2 - 1| ≤ 1 := abs_le.mpr ⟨by linarith [sq_nonneg c'], by linarith⟩
    have hnorm_diff : |‖rescaledTransverse η y0' + transverseProj w‖ ^ 2 - ‖transverseProj w‖ ^ 2| ≤
        8 * Rmax * Real.sqrt η := by
      rw [norm_add_sq_real, show ‖rescaledTransverse η y0'‖ ^ 2 +
          2 * ⟪rescaledTransverse η y0', transverseProj w⟫_ℝ + ‖transverseProj w‖ ^ 2 -
          ‖transverseProj w‖ ^ 2 =
        ‖rescaledTransverse η y0'‖ ^ 2 + 2 * ⟪rescaledTransverse η y0', transverseProj w⟫_ℝ by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hsq1 : ‖rescaledTransverse η y0'‖ ^ 2 ≤ (3 * Real.sqrt η) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hrTr_bd 2
      have hsq1' : (3 * Real.sqrt η) ^ 2 ≤ 2 * Rmax * Real.sqrt η := by
        have h9 : 9 * Real.sqrt η ≤ 2 * Rmax := by linarith [hsq_lt, hRmax]
        have := mul_le_mul_of_nonneg_right h9 hsq_pos.le
        linarith [show (3 * Real.sqrt η) ^ 2 = 9 * Real.sqrt η * Real.sqrt η by ring]
      have hcs : |⟪rescaledTransverse η y0', transverseProj w⟫_ℝ| ≤ (3 * Real.sqrt η) * Rmax :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul hrTr_bd hwP (norm_nonneg _) (by positivity))
      linarith
    have hdiv_diff : |‖rescaledTransverse η y0' + transverseProj w‖ ^ 2 / ‖y0'‖ -
        ‖transverseProj w‖ ^ 2| ≤ 20 * Rmax ^ 2 * Real.sqrt η := by
      rw [show ‖rescaledTransverse η y0' + transverseProj w‖ ^ 2 / ‖y0'‖ - ‖transverseProj w‖ ^ 2 =
          (‖rescaledTransverse η y0' + transverseProj w‖ ^ 2 - ‖transverseProj w‖ ^ 2) / ‖y0'‖ +
          ‖transverseProj w‖ ^ 2 * (‖y0'‖⁻¹ - 1) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_of_pos (by linarith [hy0'_lo] : 0 < ‖y0'‖), abs_mul,
        abs_of_nonneg (sq_nonneg ‖transverseProj w‖)]
      have h1 : |‖rescaledTransverse η y0' + transverseProj w‖ ^ 2 - ‖transverseProj w‖ ^ 2| /
          ‖y0'‖ ≤ 8 * Rmax * Real.sqrt η / (3 / 4 : ℝ) :=
        div_le_div₀ (by positivity) hnorm_diff (by norm_num) hy0'_lo
      have hR1 : Rmax ≤ Rmax ^ 2 := by
        simpa [sq] using mul_le_mul_of_nonneg_left hRmax (by linarith : 0 ≤ Rmax)
      have hRsq : Rmax * Real.sqrt η ≤ Rmax ^ 2 * Real.sqrt η :=
        mul_le_mul_of_nonneg_right hR1 hsq_pos.le
      have h1' : 8 * Rmax * Real.sqrt η / (3 / 4 : ℝ) ≤ 12 * Rmax ^ 2 * Real.sqrt η := by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3 / 4)]
        have hpos : 0 ≤ Rmax ^ 2 * Real.sqrt η := by positivity
        linarith [show 8 * Rmax * Real.sqrt η = 8 * (Rmax * Real.sqrt η) by ring,
          show 12 * Rmax ^ 2 * Real.sqrt η * (3 / 4) = 9 * (Rmax ^ 2 * Real.sqrt η) by ring]
      have h2 : ‖transverseProj w‖ ^ 2 * |‖y0'‖⁻¹ - 1| ≤ Rmax ^ 2 * (8 * Real.sqrt η) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hwP 2) hy0'_inv (abs_nonneg _) (by positivity)
      linarith
    have h12 : ω * |c' ^ 2 - 1| ≤ 2 :=
      (mul_le_mul hω2 hc_bd (abs_nonneg _) (by norm_num)).trans_eq (mul_one 2)
    exact (mul_le_mul h12 hdiv_diff (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hdG : ‖fresnelAperture ((ω * 1 / (1 * ‖y0'‖)) • transverseProj w)
        (ω * 1 ^ 2 / (1 * ‖y0'‖) * ((1 / c') ^ 2 - 1)) -
      fresnelAperture ((ω * 1 / (1 * ‖y0‖)) • transverseProj w)
        (ω * 1 ^ 2 / (1 * ‖y0‖) * ((1 / c') ^ 2 - 1))‖ ≤ 400 * Rmax * Real.sqrt η := by
    refine (norm_fresnelAperture_sub_le _ _ _ _).trans ?_
    rw [hy0_norm, mul_one, one_mul, one_mul, div_one, one_pow, mul_one, ← sub_smul, norm_smul,
      Real.norm_eq_abs, show ω / ‖y0'‖ - ω = ω * (‖y0'‖⁻¹ - 1) by ring, abs_mul,
      abs_of_nonneg hω0, ← sub_mul, div_one, show ω / ‖y0'‖ - ω = ω * (‖y0'‖⁻¹ - 1) by ring,
      abs_mul, abs_mul, abs_of_nonneg hω0]
    have hc_inv : |(1 / c') ^ 2 - 1| ≤ 3 := by
      have h1 : 1 ≤ 1 / c' := (one_le_div hc'_pos).mpr hc'.2
      have h2 : 1 / c' ≤ 2 := (div_le_iff₀ hc'_pos).mpr (by linarith [hc'.1])
      have hsq_lo : 1 ≤ (1 / c') ^ 2 := by
        simpa using pow_le_pow_left₀ zero_le_one h1 2
      have hsq_hi : (1 / c') ^ 2 ≤ 4 :=
        (pow_le_pow_left₀ (by linarith) h2 2).trans_eq (by norm_num)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hωinv : ω * |‖y0'‖⁻¹ - 1| ≤ 16 * Real.sqrt η :=
      (mul_le_mul hω2 hy0'_inv (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    have ha : ω * |‖y0'‖⁻¹ - 1| * ‖transverseProj w‖ ≤ 16 * Rmax * Real.sqrt η :=
      (mul_le_mul hωinv hwP (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hb : ω * |‖y0'‖⁻¹ - 1| * |(1 / c') ^ 2 - 1| ≤ 48 * Real.sqrt η :=
      (mul_le_mul hωinv hc_inv (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hsq_R : Real.sqrt η ≤ Rmax * Real.sqrt η := le_mul_of_one_le_left hsq_pos.le hRmax
    linarith [ha, hb, hsq_R]
  have hωsq : ω ^ 2 ≤ 4 := (pow_le_pow_left₀ hω0 hω2 2).trans_eq (by norm_num)
  have hR1 : Rmax ≤ Rmax ^ 2 := by
    simpa [sq] using mul_le_mul_of_nonneg_left hRmax (by linarith : 0 ≤ Rmax)
  have hRsq : Rmax * Real.sqrt η ≤ Rmax ^ 2 * Real.sqrt η :=
    mul_le_mul_of_nonneg_right hR1 hsq_pos.le
  have hposR : 0 ≤ Rmax ^ 2 * Real.sqrt η := by positivity
  have hsum_bd : 16 * (16 * Rmax * Real.sqrt η) + 16 * (16 * Rmax ^ 2 * Real.sqrt η) +
      16 * (40 * Rmax ^ 2 * Real.sqrt η) + 8 * (400 * Rmax * Real.sqrt η) ≤
      5000 * Rmax ^ 2 * Real.sqrt η := by
    linarith [show 16 * (16 * Rmax * Real.sqrt η) + 8 * (400 * Rmax * Real.sqrt η) =
        3456 * (Rmax * Real.sqrt η) by ring,
      show 16 * (16 * Rmax ^ 2 * Real.sqrt η) + 16 * (40 * Rmax ^ 2 * Real.sqrt η) =
        896 * (Rmax ^ 2 * Real.sqrt η) by ring,
      show 5000 * Rmax ^ 2 * Real.sqrt η = 5000 * (Rmax ^ 2 * Real.sqrt η) by ring]
  have h_inner : ‖cexp (-cI * ((2 * ω / (1 * ‖y0'‖) * (c' / 1) ^ 2 *
          ⟪transverseProj w, rescaledTransverse η y0'⟫_ℝ : ℝ) : ℂ)) *
        cexp (-cI * ((2 * ω / 1 * axialCoord w : ℝ) : ℂ)) *
        cexp (-cI * ((ω / (1 * ‖y0'‖) * (c' / 1) ^ 2 * ‖transverseProj w‖ ^ 2 : ℝ) : ℂ)) *
        cexp (cI * ((ω / 1 * ((c' / 1) ^ 2 - 1) *
          (‖rescaledTransverse η y0' + transverseProj w‖ ^ 2 / ‖y0'‖) : ℝ) : ℂ)) *
        fresnelAperture ((ω * 1 / (1 * ‖y0'‖)) • transverseProj w)
          (ω * 1 ^ 2 / (1 * ‖y0'‖) * ((1 / c') ^ 2 - 1)) ^ 2 -
       1 * cexp (-cI * ((2 * ω / 1 * axialCoord w : ℝ) : ℂ)) *
        cexp (-cI * ((ω / (1 * ‖y0‖) * (c' / 1) ^ 2 * ‖transverseProj w‖ ^ 2 : ℝ) : ℂ)) *
        cexp (cI * ((ω / 1 * ((c' / 1) ^ 2 - 1) *
          (‖0 + transverseProj w‖ ^ 2 / ‖y0‖) : ℝ) : ℂ)) *
        fresnelAperture ((ω * 1 / (1 * ‖y0‖)) • transverseProj w)
          (ω * 1 ^ 2 / (1 * ‖y0‖) * ((1 / c') ^ 2 - 1)) ^ 2‖ ≤
      5000 * Rmax ^ 2 * Real.sqrt η := by
    refine (norm_prod5_sub_one_le (hneg_norm _) (hneg_norm _) (hneg_norm _)
      (hpos_norm _) (hpos_norm _)
      ((norm_fresnelAperture_le (d := 2) _ _).trans_eq (by norm_num))
      ((norm_fresnelAperture_le (d := 2) _ _).trans_eq (by norm_num))).trans ?_
    linarith [hd1, hd3, hd4, hdG, hsum_bd]
  exact (mul_le_mul hωsq h_inner (norm_nonneg _) (by norm_num)).trans_eq (by ring)

private lemma speckleKernelBis_perturb_le {Rmax : ℝ} (hRmax : 1 ≤ Rmax) :
    let y0 : E3 := fromTransverseAxial (0 : E2) 1
    let B0set : Set ℝ := Icc (1 : ℝ) 2
    ∃ C_pert ≥ 0, ∀ c' ∈ Icc (1 / 2 : ℝ) 1, ∀ η ∈ Ioo (0 : ℝ) (1 / 64),
      ∀ Δz : E3, ‖Δz‖ < (2 / 3 : ℝ) * η →
      ∀ w : E3, ‖w‖ ≤ Rmax →
        ‖((η : ℝ) : ℂ) * speckleKernelBis η 1 B0set 1 c' (y0 + paraxialMapInv c' 1 Δz) w -
          speckleKernelBis 1 1 B0set 1 c' y0 w‖ ≤ C_pert * Real.sqrt η := by
  intro y0 B0set
  let Kpi : ℝ := (16 * Real.pi ^ 2)⁻¹ ^ 2
  refine ⟨Kpi * (2 ^ 30 * Rmax ^ 2), by positivity, fun c' hc' η hη Δz hΔz w hw ↦ ?_⟩
  have hc'_pos : 0 < c' := by linarith [hc'.1]
  have hη_pos : 0 < η := hη.1
  have hsq_pos : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη_pos
  have hsq_lt : Real.sqrt η < 1 / 8 := lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    (by rw [Real.sq_sqrt hη_pos.le]; linarith [hη.2])
  have hη_sq : η = Real.sqrt η * Real.sqrt η := (Real.mul_self_sqrt hη_pos.le).symm
  have hη_le_sq : η ≤ Real.sqrt η := by nlinarith [hsq_pos, hsq_lt]
  let δy : E3 := paraxialMapInv c' 1 Δz
  let y0' : E3 := y0 + δy
  have htr_δy : ‖transverseProj δy‖ ≤ 3 * η := by
    rw [show transverseProj δy = (1 / c') ^ 2 • transverseProj Δz by
      simp [δy, paraxialMapInv_apply], norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 : (1 / c') ^ 2 ≤ 4 := by
      have : 1 / c' ≤ 2 := (div_le_iff₀ hc'_pos).mpr (by linarith [hc'.1])
      nlinarith [div_nonneg zero_le_one hc'_pos.le]
    have h2 : ‖transverseProj Δz‖ ≤ (2 / 3 : ℝ) * η := (norm_transverseProj_le' Δz).trans hΔz.le
    nlinarith [norm_nonneg (transverseProj Δz)]
  have hax_δy : |axialCoord δy| ≤ 2 * η := by
    rw [show axialCoord δy = (1 / c') * axialCoord Δz by simp [δy, paraxialMapInv_apply],
      abs_mul, abs_of_pos (div_pos one_pos hc'_pos)]
    have h1 : 1 / c' ≤ 2 := (div_le_iff₀ hc'_pos).mpr (by linarith [hc'.1])
    have h2 : |axialCoord Δz| ≤ (2 / 3 : ℝ) * η := (abs_axialCoord_le_norm Δz).trans hΔz.le
    nlinarith [abs_nonneg (axialCoord Δz)]
  have hδy_norm : ‖δy‖ ≤ 4 * η := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h := norm_sq_fromTransverseAxial (transverseProj δy) (axialCoord δy)
    rw [fromTransverseAxial_eta] at h
    have h1 : ‖transverseProj δy‖ ^ 2 ≤ (3 * η) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htr_δy 2
    have h2 : axialCoord δy ^ 2 ≤ (2 * η) ^ 2 :=
      sq_abs (axialCoord δy) ▸ pow_le_pow_left₀ (abs_nonneg _) hax_δy 2
    nlinarith [hη_pos]
  have hy0_norm : ‖y0‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simp [y0, norm_sq_fromTransverseAxial])
  have hy0'_diff : |‖y0'‖ - 1| ≤ 4 * η := by
    rw [← hy0_norm]
    exact (abs_norm_sub_norm_le y0' y0).trans
      (by simp only [y0', add_sub_cancel_left]; exact hδy_norm)
  have hy0'_lo : (3 / 4 : ℝ) ≤ ‖y0'‖ := by linarith [(abs_le.mp hy0'_diff).1, hη.2]
  have hy0'_inv : |‖y0'‖⁻¹ - 1| ≤ 8 * Real.sqrt η := by
    have h1 := abs_inv_sub_inv_le (m := 3 / 4) (by norm_num) hy0'_lo (by norm_num : (3 / 4 : ℝ) ≤ 1)
    rw [inv_one] at h1
    have h2 : |‖y0'‖ - 1| / (3 / 4 : ℝ) ^ 2 ≤ 4 * η / (3 / 4 : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hy0'_diff (by positivity)
    have h3 : 4 * η / (3 / 4 : ℝ) ^ 2 ≤ 8 * Real.sqrt η := by norm_num; linarith [hη_le_sq]
    linarith
  have hrTr_bd : ‖rescaledTransverse η y0'‖ ≤ 3 * Real.sqrt η := by
    rw [rescaledTransverse_apply, show transverseProj y0' = transverseProj δy by
      simp [y0', y0], norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (Real.sqrt η)⁻¹ * ‖transverseProj δy‖
        ≤ (Real.sqrt η)⁻¹ * (3 * η) := mul_le_mul_of_nonneg_left htr_δy (by positivity)
      _ = (Real.sqrt η)⁻¹ * (3 * (Real.sqrt η * Real.sqrt η)) := by rw [← hη_sq]
      _ = 3 * Real.sqrt η := by field_simp [hsq_pos.ne']
  have hpMap_eq : paraxialMap c' 1 y0' = paraxialMap c' 1 y0 + Δz := by
    rw [← paraxialEquiv_apply hc'_pos.ne' one_ne_zero,
      ← paraxialEquiv_apply hc'_pos.ne' one_ne_zero, map_add]
    congr 1
    dsimp only [δy]; rw [← paraxialEquiv_symm_apply hc'_pos.ne' one_ne_zero]
    exact (paraxialEquiv hc'_pos.ne' one_ne_zero).apply_symm_apply Δz
  have hp0_norm : ‖paraxialMap c' 1 y0‖ = c' :=
    (sq_eq_sq₀ (norm_nonneg _) hc'_pos.le).mp (by simp [y0, norm_sq_fromTransverseAxial])
  let p' : ℝ := ‖paraxialMap c' 1 y0'‖
  have hp'_diff : |p' - c'| ≤ η := by
    rw [show p' - c' = ‖paraxialMap c' 1 y0 + Δz‖ - ‖paraxialMap c' 1 y0‖ by
      dsimp only [p']; rw [hpMap_eq, hp0_norm]]
    exact (abs_norm_sub_norm_le _ _).trans (by rw [add_sub_cancel_left]; linarith [hΔz])
  have hp'_lo : (1 / 4 : ℝ) ≤ p' := by linarith [(abs_le.mp hp'_diff).1, hc'.1, hη.2]
  have hp'_hi : p' ≤ 2 := by linarith [(abs_le.mp hp'_diff).2, hc'.2, hη.2]
  let pref' : ℝ := c' ^ 2 / (16 * Real.pi ^ 2 * p' ^ 2) ^ 2
  let pref0 : ℝ := c' ^ 2 / (16 * Real.pi ^ 2 * c' ^ 2) ^ 2
  have hpref'_bd : |pref'| ≤ Kpi * 256 := by
    rw [abs_of_nonneg (by dsimp only [pref']; positivity),
      show pref' = Kpi * (c' ^ 2 / p' ^ 4) by dsimp only [pref', Kpi]; ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hnum : c' ^ 2 ≤ 1 := by nlinarith [hc'.1, hc'.2]
    have hden : (1 / 4 : ℝ) ^ 4 ≤ p' ^ 4 := pow_le_pow_left₀ (by norm_num) hp'_lo 4
    exact (div_le_div₀ zero_le_one hnum (by positivity) hden).trans_eq (by norm_num)
  have hpref_diff : |pref' - pref0| ≤ Kpi * (2 ^ 21 * Real.sqrt η) := by
    rw [show pref' - pref0 = Kpi * c' ^ 2 * ((p' ^ 4)⁻¹ - (c' ^ 4)⁻¹) by
        dsimp only [pref', pref0, Kpi]; ring,
      abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Kpi), abs_of_nonneg (sq_nonneg c')]
    have h4 : |p' ^ 4 - c' ^ 4| ≤ 32 * η := by
      rw [show p' ^ 4 - c' ^ 4 = (p' - c') * ((p' + c') * (p' ^ 2 + c' ^ 2)) by ring,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ (p' + c') * (p' ^ 2 + c' ^ 2))]
      have hb : (p' + c') * (p' ^ 2 + c' ^ 2) ≤ 32 := by nlinarith [hp'_lo, hp'_hi, hc'.1, hc'.2]
      exact (mul_le_mul hp'_diff hb (by positivity) hη_pos.le).trans_eq (by ring)
    have hinv4 := abs_inv_sub_inv_le (m := (1 / 4 : ℝ) ^ 4) (by positivity)
      (pow_le_pow_left₀ (by norm_num) hp'_lo 4)
      (pow_le_pow_left₀ (by norm_num) (by linarith [hc'.1] : (1 / 4 : ℝ) ≤ c') 4)
    have hinv4' : |(p' ^ 4)⁻¹ - (c' ^ 4)⁻¹| ≤ 2 ^ 21 * Real.sqrt η := by
      calc |(p' ^ 4)⁻¹ - (c' ^ 4)⁻¹| ≤ |p' ^ 4 - c' ^ 4| / ((1 / 4 : ℝ) ^ 4) ^ 2 := hinv4
        _ ≤ 32 * η / ((1 / 4 : ℝ) ^ 4) ^ 2 := div_le_div_of_nonneg_right h4 (by positivity)
        _ = 2 ^ 21 * η := by ring
        _ ≤ 2 ^ 21 * Real.sqrt η := by nlinarith [hη_le_sq]
    have hc2 : c' ^ 2 ≤ 1 := by nlinarith [hc'.1, hc'.2]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hc2 (by positivity)) hinv4'
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  let f' : ℝ → ℂ := fun ω ↦ ((ω ^ 2 : ℝ) : ℂ) *
    cexp (-cI * ((2 * ω / (1 * ‖y0'‖) * (c' / 1) ^ 2 *
      ⟪transverseProj w, rescaledTransverse η y0'⟫_ℝ : ℝ) : ℂ)) *
    cexp (-cI * ((2 * ω / 1 * axialCoord w : ℝ) : ℂ)) *
    cexp (-cI * ((ω / (1 * ‖y0'‖) * (c' / 1) ^ 2 * ‖transverseProj w‖ ^ 2 : ℝ) : ℂ)) *
    cexp (cI * ((ω / 1 * ((c' / 1) ^ 2 - 1) *
      (‖rescaledTransverse η y0' + transverseProj w‖ ^ 2 / ‖y0'‖) : ℝ) : ℂ)) *
    fresnelAperture ((ω * 1 / (1 * ‖y0'‖)) • transverseProj w)
      (ω * 1 ^ 2 / (1 * ‖y0'‖) * ((1 / c') ^ 2 - 1)) ^ 2
  let f0 : ℝ → ℂ := fun ω ↦ ((ω ^ 2 : ℝ) : ℂ) *
    cexp (-cI * ((2 * ω / (1 * ‖y0‖) * (c' / 1) ^ 2 *
      ⟪transverseProj w, rescaledTransverse 1 y0⟫_ℝ : ℝ) : ℂ)) *
    cexp (-cI * ((2 * ω / 1 * axialCoord w : ℝ) : ℂ)) *
    cexp (-cI * ((ω / (1 * ‖y0‖) * (c' / 1) ^ 2 * ‖transverseProj w‖ ^ 2 : ℝ) : ℂ)) *
    cexp (cI * ((ω / 1 * ((c' / 1) ^ 2 - 1) *
      (‖rescaledTransverse 1 y0 + transverseProj w‖ ^ 2 / ‖y0‖) : ℝ) : ℂ)) *
    fresnelAperture ((ω * 1 / (1 * ‖y0‖)) • transverseProj w)
      (ω * 1 ^ 2 / (1 * ‖y0‖) * ((1 / c') ^ 2 - 1)) ^ 2
  have hlhs_eq : ((η : ℝ) : ℂ) * speckleKernelBis η 1 B0set 1 c' y0' w =
      (pref' : ℂ) * ∫ ω in B0set, f' ω := by
    rw [speckleKernelBis_apply, ← mul_assoc, ← Complex.ofReal_mul]
    congr 1; congr 1; dsimp only [pref', p']; field_simp [hη_pos.ne']
  have hrhs_eq : speckleKernelBis 1 1 B0set 1 c' y0 w = (pref0 : ℂ) * ∫ ω in B0set, f0 ω := by
    rw [speckleKernelBis_apply]; congr 1; congr 1; rw [hp0_norm]; dsimp only [pref0]; ring
  have hcont_exp_lin : ∀ (a : ℂ) (b : ℝ), Continuous (fun ω : ℝ ↦ cexp (a * ((ω * b : ℝ) : ℂ))) :=
    fun a b ↦ Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))
  have hf'_cont : Continuous f' := by
    have h1 : Continuous (fun ω : ℝ ↦ ((ω ^ 2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_pow 2)
    have h2 : Continuous (fun ω : ℝ ↦
        cexp (-cI * ((2 * ω / (1 * ‖y0'‖) * (c' / 1) ^ 2 *
          ⟪transverseProj w, rescaledTransverse η y0'⟫_ℝ : ℝ) : ℂ))) := by
      convert hcont_exp_lin (-cI) (2 / (1 * ‖y0'‖) * (c' / 1) ^ 2 *
        ⟪transverseProj w, rescaledTransverse η y0'⟫_ℝ) using 1; ext ω; congr 2; congr 1; ring
    have h3 : Continuous (fun ω : ℝ ↦ cexp (-cI * ((2 * ω / 1 * axialCoord w : ℝ) : ℂ))) := by
      convert hcont_exp_lin (-cI) (2 * axialCoord w) using 1; ext ω; congr 2; congr 1; ring
    have h4 : Continuous (fun ω : ℝ ↦
        cexp (-cI * ((ω / (1 * ‖y0'‖) * (c' / 1) ^ 2 * ‖transverseProj w‖ ^ 2 : ℝ) : ℂ))) := by
      convert hcont_exp_lin (-cI) ((1 * ‖y0'‖)⁻¹ * (c' / 1) ^ 2 * ‖transverseProj w‖ ^ 2) using 1
      ext ω; congr 2; congr 1; ring
    have h5 : Continuous (fun ω : ℝ ↦
        cexp (cI * ((ω / 1 * ((c' / 1) ^ 2 - 1) *
          (‖rescaledTransverse η y0' + transverseProj w‖ ^ 2 / ‖y0'‖) : ℝ) : ℂ))) := by
      convert hcont_exp_lin cI (((c' / 1) ^ 2 - 1) *
        (‖rescaledTransverse η y0' + transverseProj w‖ ^ 2 / ‖y0'‖)) using 1
      ext ω; congr 2; congr 1; ring
    have h6 : Continuous (fun ω : ℝ ↦
        fresnelAperture ((ω * 1 / (1 * ‖y0'‖)) • transverseProj w)
          (ω * 1 ^ 2 / (1 * ‖y0'‖) * ((1 / c') ^ 2 - 1)) ^ 2) :=
      (continuous_fresnelAperture_comp
        (((continuous_id.mul continuous_const).div_const _).smul continuous_const)
        (((continuous_id.mul continuous_const).div_const _).mul continuous_const)).pow 2
    exact ((((h1.mul h2).mul h3).mul h4).mul h5).mul h6
  have hf0_cont : Continuous f0 := by
    have h1 : Continuous (fun ω : ℝ ↦ ((ω ^ 2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_pow 2)
    have h2 : Continuous (fun ω : ℝ ↦
        cexp (-cI * ((2 * ω / (1 * ‖y0‖) * (c' / 1) ^ 2 *
          ⟪transverseProj w, rescaledTransverse 1 y0⟫_ℝ : ℝ) : ℂ))) := by
      convert hcont_exp_lin (-cI) (2 / (1 * ‖y0‖) * (c' / 1) ^ 2 *
        ⟪transverseProj w, rescaledTransverse 1 y0⟫_ℝ) using 1; ext ω; congr 2; congr 1; ring
    have h3 : Continuous (fun ω : ℝ ↦ cexp (-cI * ((2 * ω / 1 * axialCoord w : ℝ) : ℂ))) := by
      convert hcont_exp_lin (-cI) (2 * axialCoord w) using 1; ext ω; congr 2; congr 1; ring
    have h4 : Continuous (fun ω : ℝ ↦
        cexp (-cI * ((ω / (1 * ‖y0‖) * (c' / 1) ^ 2 * ‖transverseProj w‖ ^ 2 : ℝ) : ℂ))) := by
      convert hcont_exp_lin (-cI) ((1 * ‖y0‖)⁻¹ * (c' / 1) ^ 2 * ‖transverseProj w‖ ^ 2) using 1
      ext ω; congr 2; congr 1; ring
    have h5 : Continuous (fun ω : ℝ ↦
        cexp (cI * ((ω / 1 * ((c' / 1) ^ 2 - 1) *
          (‖rescaledTransverse 1 y0 + transverseProj w‖ ^ 2 / ‖y0‖) : ℝ) : ℂ))) := by
      convert hcont_exp_lin cI (((c' / 1) ^ 2 - 1) *
        (‖rescaledTransverse 1 y0 + transverseProj w‖ ^ 2 / ‖y0‖)) using 1
      ext ω; congr 2; congr 1; ring
    have h6 : Continuous (fun ω : ℝ ↦
        fresnelAperture ((ω * 1 / (1 * ‖y0‖)) • transverseProj w)
          (ω * 1 ^ 2 / (1 * ‖y0‖) * ((1 / c') ^ 2 - 1)) ^ 2) :=
      (continuous_fresnelAperture_comp
        (((continuous_id.mul continuous_const).div_const _).smul continuous_const)
        (((continuous_id.mul continuous_const).div_const _).mul continuous_const)).pow 2
    exact ((((h1.mul h2).mul h3).mul h4).mul h5).mul h6
  have hI0_bd : ‖∫ ω in B0set, f0 ω‖ ≤ 64 := by
    refine (norm_setIntegral_le_of_norm_le_const (C := 64)
      (Real.volume_Icc ▸ ENNReal.ofReal_lt_top) fun ω hω ↦ ?_).trans_eq (by
        rw [Real.volume_real_Icc_of_le (by norm_num)]; norm_num)
    have hneg : ∀ a : ℝ, ‖cexp (-cI * (a : ℂ))‖ = 1 := fun a ↦ by
      rw [show -cI * (a : ℂ) =
        ((-a : ℝ) : ℂ) * cI by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have hpos : ∀ a : ℝ, ‖cexp (cI * (a : ℂ))‖ = 1 := fun a ↦ by
      rw [mul_comm cI, Complex.norm_exp_ofReal_mul_I]
    dsimp only [f0]; simp only [norm_mul, norm_pow, hneg, hpos, mul_one]
    have hw2 : ‖((ω ^ 2 : ℝ) : ℂ)‖ ≤ 4 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ω)]
      exact (pow_le_pow_left₀ (by linarith [hω.1]) hω.2 2).trans_eq (by norm_num)
    have hG2 : ‖fresnelAperture ((ω / (1 * ‖y0‖)) • transverseProj w)
        (ω * 1 ^ 2 / (1 * ‖y0‖) * ((1 / c') ^ 2 - 1))‖ ^ 2 ≤ 16 :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_fresnelAperture_le (d := 2) _ _) 2).trans_eq
        (by norm_num)
    exact (mul_le_mul hw2 hG2 (sq_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hI_diff : ‖(∫ ω in B0set, f' ω) - ∫ ω in B0set, f0 ω‖ ≤ 20000 * Rmax ^ 2 * Real.sqrt η := by
    have hsubB0 : B0set ⊆ Icc (0 : ℝ) 2 := fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
    rw [← integral_sub (integrableOn_B0set_of_continuous hsubB0 hf'_cont)
      (integrableOn_B0set_of_continuous hsubB0 hf0_cont)]
    refine (norm_setIntegral_le_of_norm_le_const (C := 20000 * Rmax ^ 2 * Real.sqrt η)
      (Real.volume_Icc ▸ ENNReal.ofReal_lt_top) fun ω hω ↦
        speckleKernelBis_integrand_sub_le hRmax hc' hη hω hw hy0'_lo hy0'_inv hrTr_bd).trans_eq (by
          rw [Real.volume_real_Icc_of_le (by norm_num)]; norm_num)
  rw [hlhs_eq, hrhs_eq,
    show (pref' : ℂ) * (∫ ω in B0set, f' ω) - (pref0 : ℂ) * (∫ ω in B0set, f0 ω) =
      ((pref' - pref0 : ℝ) : ℂ) * (∫ ω in B0set, f0 ω) +
      (pref' : ℂ) * ((∫ ω in B0set, f' ω) - ∫ ω in B0set, f0 ω) by push_cast; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have ht1 : |pref' - pref0| * ‖∫ ω in B0set, f0 ω‖ ≤ Kpi * (2 ^ 21 * Real.sqrt η) * 64 :=
    mul_le_mul hpref_diff hI0_bd (norm_nonneg _) (by positivity)
  have ht2 : |pref'| * ‖(∫ ω in B0set, f' ω) - ∫ ω in B0set, f0 ω‖ ≤
      Kpi * 256 * (20000 * Rmax ^ 2 * Real.sqrt η) :=
    mul_le_mul hpref'_bd hI_diff (norm_nonneg _) (by positivity)
  have hR1 : 1 ≤ Rmax ^ 2 := by nlinarith [hRmax]
  have hKpi_nn : 0 ≤ Kpi := by positivity
  nlinarith [mul_nonneg hKpi_nn hsq_pos.le]

private lemma stronglyMeasurable_psf3 {ℓ cStar c wMin wMax : ℝ} (z : E3) :
    StronglyMeasurable (fun y : E3 ↦ psf3 ℓ (Icc wMin wMax) cStar c z y) := by
  have hpr_meas : Measurable (probeEmbed : E2 → E3) := (isometry_probeEmbed 2).continuous.measurable
  have hF_meas : Measurable (fun p : (E3 × ℝ) × E2 ↦
      hg3 (p.1.2 / c) z (probeEmbed p.2) *
        starRingEnd ℂ (hg3 (p.1.2 / cStar) p.1.1 (probeEmbed p.2))) := by
    simp_rw [helmholtzGreen3D_eq_div'']; fun_prop
  let μP : Measure E2 := volume.restrict (probeCube 2 ℓ)
  have _ : IsFiniteMeasure μP := ⟨by simp [μP, measure_probeCube2_lt_top' ℓ]⟩
  have hJ_sm : StronglyMeasurable (fun p : E3 × ℝ ↦ ∫ xr : E2,
      hg3 (p.2 / c) z (probeEmbed xr) *
        starRingEnd ℂ (hg3 (p.2 / cStar) p.1 (probeEmbed xr)) ∂μP) :=
    hF_meas.stronglyMeasurable.integral_prod_right'
  let μB : Measure ℝ := volume.restrict (Icc wMin wMax)
  have _ : IsFiniteMeasure μB := ⟨by simp [μB, Real.volume_Icc]⟩
  have hW_sm : StronglyMeasurable (fun p : E3 × ℝ ↦ ((p.2 ^ 2 : ℝ) : ℂ) *
      (∫ xr : E2, hg3 (p.2 / c) z (probeEmbed xr) *
        starRingEnd ℂ (hg3 (p.2 / cStar) p.1 (probeEmbed xr)) ∂μP) ^ 2) :=
    ((Complex.continuous_ofReal.comp (continuous_pow 2)).measurable.comp
      measurable_snd).stronglyMeasurable.mul (hJ_sm.pow 2)
  simpa only [pointSpreadFunction3D_apply, μB, μP] using hW_sm.integral_prod_right'

private lemma shift_dual_spot_bounds {R η c' C_psf C_pert Kv M_F : ℝ} {Δz : E3}
    (hR : 1 ≤ R) (hη_pos : 0 < η) (hη_64 : η < 1 / 64)
    (hη_R : η < 1 / (4 * (R + 7))) (hc' : c' ∈ Icc (1 / 2 : ℝ) 1) (hΔz : ‖Δz‖ < (2 / 3 : ℝ) * η)
    (hCpsf : 0 ≤ C_psf) (hCpert : 0 ≤ C_pert)
    (hKv : ∀ w : E3,
      ‖speckleKernelBis 1 1 (Icc (1 : ℝ) 2) 1 c' (fromTransverseAxial (0 : E2) 1) w‖ ≤ Kv)
    (hpsf_err : ∀ (y0' w : E3), ‖rescaledTransverse η y0'‖ ≤ R + 6 →
      axialCoord y0' ∈ Icc (1 / 2 : ℝ) (3 / 2) → ‖transverseProj w‖ ≤ R + 6 →
        |axialCoord w| ≤ R + 6 →
      ‖psf3 (Real.sqrt η * 1) ((fun w ↦ w / η) '' Icc (1 : ℝ) 2) 1 c' (paraxialMap c' 1 y0')
          (y0' + focalShift η (transverseProj w) (axialCoord w)) -
        speckleKernelBis η 1 (Icc (1 : ℝ) 2) 1 c' y0' w‖ ≤ C_psf)
    (hpert_err : ∀ w : E3, ‖w‖ ≤ R + 6 →
      ‖((η : ℝ) : ℂ) * speckleKernelBis η 1 (Icc (1 : ℝ) 2) 1 c'
          (fromTransverseAxial (0 : E2) 1 + paraxialMapInv c' 1 Δz) w -
        speckleKernelBis 1 1 (Icc (1 : ℝ) 2) 1 c' (fromTransverseAxial (0 : E2) 1) w‖ ≤
        C_pert * Real.sqrt η)
    (hMF : M_F = (2 / η) ^ 2 *
      ((4 * Real.pi * (1 / 4 : ℝ))⁻¹ ^ 2 * volume.real (probeCube 2 (Real.sqrt η * 1))) ^ 2 *
        volume.real ((fun w ↦ w / η) '' Icc (1 : ℝ) 2)) :
    let y0 : E3 := fromTransverseAxial (0 : E2) 1
    let e_aff : E3 ≃ₜ E3 := (focalShiftEquiv (d :=
      2) hη_pos).toHomeomorph.trans (Homeomorph.addLeft y0)
    let D : Set E3 := e_aff '' Metric.ball (0 : E3) (R + 4)
    let Bset : Set ℝ := (fun w ↦ w / η) '' Icc (1 : ℝ) 2
    let y0' : E3 := y0 + paraxialMapInv c' 1 Δz
    let S : Set E3 := rescaledDualSpot η y0' D
    let u : E3 → ℂ := fun w ↦ ((η : ℝ) : ℂ) *
      psf3 (Real.sqrt η * 1) Bset 1 c' (probingCurve η 0 1 c' + Δz)
        (y0' + focalShift η (transverseProj w) (axialCoord w))
    let v : E3 → ℂ := fun w ↦ speckleKernelBis 1 1 (Icc (1 : ℝ) 2) 1 c' y0 w
    Metric.ball (0 : E3) R ⊆ S ∧ S ⊆ Metric.ball (0 : E3) (R + 6) ∧
    (∫ y in D, ‖psf3 (Real.sqrt η * 1) Bset 1 c' (probingCurve η 0 1 c' + Δz) y‖ ^ 2 =
      ∫ w in S, ‖u w‖ ^ 2) ∧
    IntegrableOn (fun w ↦ ‖u w‖ ^ 2) (Metric.ball (0 : E3) (R + 6)) volume ∧
    ∀ w ∈ Metric.ball (0 : E3) (R + 6),
      |‖u w‖ ^ 2 - ‖v w‖ ^ 2| ≤ (C_psf + C_pert) * (C_psf + C_pert + 2 * Kv) * Real.sqrt η := by
  intro y0 e_aff D Bset y0' S u v
  have hc'_pos : 0 < c' := by linarith [hc'.1]
  have hη_1 : η < 1 := hη_64.trans (by norm_num)
  have hsq_pos : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη_pos
  have hsq_lt : Real.sqrt η < 1 / 8 := lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    (by rw [Real.sq_sqrt hη_pos.le]; linarith [hη_64])
  have hη_le_sq : η ≤ Real.sqrt η := by
    have : η = Real.sqrt η * Real.sqrt η := (Real.mul_self_sqrt hη_pos.le).symm
    nlinarith [hsq_pos, hsq_lt]
  have hBset_eq : Bset = Icc (1 / η) (2 / η) := image_div_Icc_one_two' hη_pos
  have he_aff (w : E3) : e_aff w = y0 + focalShift η (transverseProj w) (axialCoord w) := by
    simp [e_aff, focalShiftEquiv_apply]
  let δy : E3 := paraxialMapInv c' 1 Δz
  let s : E3 := (focalShiftEquiv (d := 2) hη_pos).symm δy
  have htr_δy : ‖transverseProj δy‖ ≤ 3 * η := by
    rw [show transverseProj δy = (1 / c') ^ 2 • transverseProj Δz by
      simp [δy, paraxialMapInv_apply], norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 : (1 / c') ^ 2 ≤ 4 := by
      have : 1 / c' ≤ 2 := (div_le_iff₀ hc'_pos).mpr (by linarith [hc'.1])
      nlinarith [div_nonneg zero_le_one hc'_pos.le]
    have h2 : ‖transverseProj Δz‖ ≤ (2 / 3 : ℝ) * η := (norm_transverseProj_le' Δz).trans hΔz.le
    nlinarith [norm_nonneg (transverseProj Δz)]
  have hax_δy : |axialCoord δy| ≤ (4 / 3 : ℝ) * η := by
    rw [show axialCoord δy = (1 / c') * axialCoord Δz by simp [δy, paraxialMapInv_apply],
      abs_mul, abs_of_pos (div_pos one_pos hc'_pos)]
    have h1 : 1 / c' ≤ 2 := (div_le_iff₀ hc'_pos).mpr (by linarith [hc'.1])
    have h2 : |axialCoord Δz| ≤ (2 / 3 : ℝ) * η := (abs_axialCoord_le_norm Δz).trans hΔz.le
    nlinarith [abs_nonneg (axialCoord Δz)]
  have hs_eq : focalShift η (transverseProj s) (axialCoord s) = δy := by
    rw [← focalShiftEquiv_apply (hη := hη_pos)]
    exact (focalShiftEquiv (d := 2) hη_pos).apply_symm_apply δy
  have hs_tr : ‖transverseProj s‖ ≤ 3 * Real.sqrt η := by
    have h1 : Real.sqrt η • transverseProj s = transverseProj δy := by
      have := congrArg transverseProj hs_eq; simpa [focalShift_apply] using this
    have h2 : Real.sqrt η * ‖transverseProj s‖ ≤ Real.sqrt η * (3 * Real.sqrt η) := by
      have hnorm : Real.sqrt η * ‖transverseProj s‖ = ‖transverseProj δy‖ := by
        have := congrArg norm h1
        rwa [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at this
      calc Real.sqrt η * ‖transverseProj s‖ = ‖transverseProj δy‖ := hnorm
        _ ≤ 3 * η := htr_δy
        _ = Real.sqrt η * (3 * Real.sqrt η) := by
            rw [show 3 * η = 3 * (Real.sqrt η * Real.sqrt η) by rw [Real.mul_self_sqrt hη_pos.le]]
            ring
    exact le_of_mul_le_mul_left h2 hsq_pos
  have hs_ax : |axialCoord s| ≤ 4 / 3 := by
    have h1 : η * axialCoord s = axialCoord δy := by
      have := congrArg axialCoord hs_eq; simpa [focalShift_apply] using this
    have h2 : η * |axialCoord s| ≤ (4 / 3 : ℝ) * η := by
      have := congrArg abs h1; rw [abs_mul, abs_of_pos hη_pos] at this; linarith [hax_δy]
    nlinarith [hη_pos]
  have hs_norm : ‖s‖ < 2 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    have h := norm_sq_fromTransverseAxial (transverseProj s) (axialCoord s)
    rw [fromTransverseAxial_eta] at h
    have h1 : ‖transverseProj s‖ ^ 2 ≤ (3 / 8 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (by linarith [hs_tr, hsq_lt]) 2
    have h2 : axialCoord s ^ 2 ≤ (4 / 3 : ℝ) ^ 2 :=
      sq_abs (axialCoord s) ▸ pow_le_pow_left₀ (abs_nonneg _) hs_ax 2
    nlinarith
  have hS_iff : ∀ w : E3, w ∈ S ↔ ‖w + s‖ < R + 4 := fun w ↦ by
    simp only [S, mem_rescaledDualSpot_iff, D, mem_image, mem_ball_zero_iff]
    constructor
    · rintro ⟨w', hw', h⟩
      have hfe : focalShiftEquiv (d := 2) hη_pos w' = focalShiftEquiv (d := 2) hη_pos (w + s) := by
        rw [map_add, focalShiftEquiv_apply, focalShiftEquiv_apply, focalShiftEquiv_apply, hs_eq]
        have h' : y0 + focalShift η (transverseProj w') (axialCoord w') =
            y0 + (δy + focalShift η (transverseProj w) (axialCoord w)) := by
          simpa [he_aff, y0', add_assoc] using h
        rw [add_left_cancel h']; exact add_comm _ _
      rw [(focalShiftEquiv (d := 2) hη_pos).injective hfe] at hw'; exact hw'
    · intro hw
      refine ⟨w + s, hw, ?_⟩
      rw [he_aff, ← focalShiftEquiv_apply (hη := hη_pos), map_add, focalShiftEquiv_apply,
        focalShiftEquiv_apply, hs_eq]
      dsimp only [y0']; abel
  have hsub1 : Metric.ball (0 : E3) R ⊆ S := fun w hw ↦ (hS_iff w).mpr <|
    (norm_add_le w s).trans_lt (by linarith [mem_ball_zero_iff.mp hw, hs_norm])
  have hsub2 : S ⊆ Metric.ball (0 : E3) (R + 6) := fun w hw ↦ mem_ball_zero_iff.mpr <| by
    have h1 : ‖w‖ ≤ ‖w + s‖ + ‖s‖ := by
      simpa [add_sub_cancel_right] using norm_sub_le (w + s) s
    linarith [(hS_iff w).mp hw, hs_norm]
  have hID_eq : ∫ y in D, ‖psf3 (Real.sqrt η * 1) Bset 1 c' (probingCurve η 0 1 c' + Δz) y‖ ^ 2 =
      ∫ w in S, ‖u w‖ ^ 2 := by
    rw [volume_preserving_focalShift_jacobian hη_pos y0' D
        (fun y ↦ ‖psf3 (Real.sqrt η * 1) Bset 1 c' (probingCurve η 0 1 c' + Δz) y‖ ^ 2),
      smul_eq_mul, ← integral_const_mul]
    refine setIntegral_congr_fun (by
      have hS_eq : rescaledDualSpot η y0' D =
          (fun w : E3 ↦ w + s) ⁻¹' Metric.ball (0 : E3) (R + 4) := by
        ext w; rw [mem_preimage, mem_ball_zero_iff]; exact hS_iff w
      rw [hS_eq]; exact isOpen_ball.measurableSet.preimage (measurable_id.add_const s))
      fun w _ ↦ ?_
    dsimp only [u]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hη_pos.le, mul_pow]
  have hz_sep : ∀ x ∈ probeEmbed '' probeCube 2 (Real.sqrt η * 1),
      (1 / 4 : ℝ) ≤ dist (probingCurve η 0 1 c' + Δz) x := fun _ hx ↦ by
    refine axial_probe_dist_ge' ?_ hx
    rw [axialCoord_add, probingCurve_apply, axialCoord_fromTransverseAxial, mul_one]
    linarith [hc'.1, (abs_le.mp ((abs_axialCoord_le_norm Δz).trans hΔz.le)).1, hη_64]
  have hu_int : IntegrableOn (fun w ↦ ‖u w‖ ^ 2) (Metric.ball (0 : E3) (R + 6)) volume := by
    have hsm_F : StronglyMeasurable (fun y ↦
        psf3 (Real.sqrt η * 1) Bset 1 c' (probingCurve η 0 1 c' + Δz) y) := by
      rw [hBset_eq]; exact stronglyMeasurable_psf3 _
    have hcont_aff : Continuous (fun w : E3 ↦ y0' +
      focalShift η (transverseProj w) (axialCoord w)) := by
      have : (fun w : E3 ↦ y0' + focalShift η (transverseProj w) (axialCoord w)) =
          fun w ↦ y0' + focalShiftEquiv (d := 2) hη_pos w := by ext w; simp [focalShiftEquiv_apply]
      rw [this]; exact continuous_const.add (focalShiftEquiv (d := 2) hη_pos).continuous
    have hu_sm : StronglyMeasurable (fun w : E3 ↦ ‖u w‖ ^ 2) :=
      ((stronglyMeasurable_const.mul (hsm_F.comp_measurable hcont_aff.measurable)).norm).pow 2
    have hsep_ball : ∀ w ∈ Metric.ball (0 : E3) (R + 6),
        ∀ x ∈ probeEmbed '' probeCube 2 (Real.sqrt η * 1),
          (1 / 4 : ℝ) ≤ dist (y0' + focalShift η (transverseProj w) (axialCoord w)) x :=
      fun w hw _ hx ↦ by
        refine axial_probe_dist_ge' ?_ hx
        rw [axialCoord_add, axialCoord_add, axialCoord_fromTransverseAxial, focalShift_apply,
          axialCoord_fromTransverseAxial]
        have ha1 := (abs_le.mp hax_δy).1
        have ha2 := (abs_le.mp ((abs_axialCoord_le_norm w).trans (mem_ball_zero_iff.mp hw).le)).1
        have hlt : η * (R + 6) < 1 / 4 := by
          have := (lt_div_iff₀ (by positivity : 0 < 4 * (R + 7))).mp hη_R; nlinarith [hη_pos]
        nlinarith [hη_64]
    refine IntegrableOn.of_bound isBounded_ball.measure_lt_top hu_sm.aestronglyMeasurable
      ((η * M_F) ^ 2) ((ae_restrict_mem measurableSet_ball).mono fun w hw ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hη_pos.le]
    have hpt : ‖psf3 (Real.sqrt η * 1) Bset 1 c' (probingCurve η 0 1 c' + Δz)
        (y0' + focalShift η (transverseProj w) (axialCoord w))‖ ≤ M_F := by
      rw [hMF]
      exact (norm_pointSpreadFunction3D_le_of_dist _ _ _ hBset_eq.subset (by norm_num) hz_sep
        (hsep_ball w hw)).trans_eq (by
        rw [abs_of_pos (div_pos one_pos hη_pos), abs_of_pos (div_pos two_pos hη_pos),
          max_eq_right (div_le_div_of_nonneg_right (by norm_num) hη_pos.le)])
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hpt hη_pos.le) 2
  have hpMap_eq : paraxialMap c' 1 y0' = probingCurve η 0 1 c' + Δz := by
    rw [← paraxialEquiv_apply hc'_pos.ne' one_ne_zero, map_add]
    have h1 : paraxialEquiv hc'_pos.ne' one_ne_zero y0 = probingCurve η 0 1 c' := by
      rw [paraxialEquiv_apply]; simp [probingCurve_apply, y0]
    have h2 : paraxialEquiv hc'_pos.ne' one_ne_zero δy = Δz := by
      dsimp only [δy]; rw [← paraxialEquiv_symm_apply hc'_pos.ne' one_ne_zero]
      exact (paraxialEquiv hc'_pos.ne' one_ne_zero).apply_symm_apply Δz
    rw [h1, h2]
  have hrTr_y0' : ‖rescaledTransverse η y0'‖ ≤ R + 6 := by
    have h1 : ‖rescaledTransverse η y0'‖ = ‖transverseProj s‖ := by
      rw [rescaledTransverse_apply, show transverseProj y0' = transverseProj δy by
        dsimp only [y0', δy]; simp [y0]]
      have h2 : Real.sqrt η • transverseProj s = transverseProj δy := by
        have := congrArg transverseProj hs_eq; simpa [focalShift_apply] using this
      rw [← h2, inv_smul_smul₀ (Real.sqrt_ne_zero'.mpr hη_pos)]
    linarith [h1, hs_tr, hsq_lt, hR]
  have hax_y0' : axialCoord y0' ∈ Icc (1 / 2 : ℝ) (3 / 2) := by
    rw [show axialCoord y0' = 1 + axialCoord δy by dsimp only [y0', δy]; simp [y0]]
    exact ⟨by linarith [(abs_le.mp hax_δy).1, hη_64], by linarith [(abs_le.mp hax_δy).2, hη_64]⟩
  refine ⟨hsub1, hsub2, hID_eq, hu_int, fun w hw ↦ ?_⟩
  have hwR : ‖w‖ ≤ R + 6 := (mem_ball_zero_iff.mp hw).le
  have hpsf : ‖psf3 (Real.sqrt η * 1) Bset 1 c' (probingCurve η 0 1 c' + Δz)
      (y0' + focalShift η (transverseProj w) (axialCoord w)) -
      speckleKernelBis η 1 (Icc (1 : ℝ) 2) 1 c' y0' w‖ ≤ C_psf := by
    rw [← hpMap_eq]
    exact hpsf_err y0' w hrTr_y0' hax_y0' ((norm_transverseProj_le' w).trans hwR)
      ((abs_axialCoord_le_norm w).trans hwR)
  have huv_diff : ‖u w - v w‖ ≤ (C_psf + C_pert) * Real.sqrt η := by
    have hsplit : u w - v w = ((η : ℝ) : ℂ) *
        (psf3 (Real.sqrt η * 1) Bset 1 c' (probingCurve η 0 1 c' + Δz)
          (y0' + focalShift η (transverseProj w) (axialCoord w)) -
          speckleKernelBis η 1 (Icc (1 : ℝ) 2) 1 c' y0' w) +
        (((η : ℝ) : ℂ) * speckleKernelBis η 1 (Icc (1 : ℝ) 2) 1 c' y0' w - v w) := by
      dsimp only [u]; ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hη_pos.le]
    have h1 : η * ‖psf3 (Real.sqrt η * 1) Bset 1 c' (probingCurve η 0 1 c' + Δz)
        (y0' + focalShift η (transverseProj w) (axialCoord w)) -
        speckleKernelBis η 1 (Icc (1 : ℝ) 2) 1 c' y0' w‖ ≤ C_psf * Real.sqrt η := by
      have := mul_le_mul_of_nonneg_left hpsf hη_pos.le; nlinarith [hCpsf, hη_le_sq]
    linarith [hpert_err w hwR]
  have hdiff := (abs_norm_sub_norm_le (u w) (v w)).trans huv_diff
  have hsum : ‖u w‖ + ‖v w‖ ≤ C_psf + C_pert + 2 * Kv := by
    have h1 : ‖u w‖ ≤ ‖u w - v w‖ + ‖v w‖ := by
      simpa [sub_add_cancel] using norm_add_le (u w - v w) (v w)
    have hsq_le1 : Real.sqrt η ≤ 1 := Real.sqrt_le_one.mpr hη_1.le
    have h3 : (C_psf + C_pert) * Real.sqrt η ≤ (C_psf + C_pert) * 1 :=
      mul_le_mul_of_nonneg_left hsq_le1 (add_nonneg hCpsf hCpert)
    linarith [huv_diff, hKv w]
  rw [show ‖u w‖ ^ 2 - ‖v w‖ ^ 2 = (‖u w‖ - ‖v w‖) * (‖u w‖ + ‖v w‖) by ring,
    abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact (mul_le_mul hdiff hsum (by positivity) (by positivity)).trans_eq (by ring)

/-! ### 2. Exact §2.5-Regime Refutation of Section 4.5.2 Deterministic Recovery -/

private lemma practical_rowVar_bad_event {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {Mfn : Ω → E3 → E3 → ℝ → ℂ} {ℓ η δ : ℝ} {Bset : Set ℝ} {NΔ : ℕ}
    {shifts : Fin NΔ → E3} (hδ : 0 < δ) (hNΔ : 1 ≤ NΔ)
    (hmeas0 : ∀ i : Fin NΔ, Measurable (fun ϖ : Ω ↦
      ‖imagingFunctional3D ℓ Bset (Mfn ϖ) (1 - δ) (probingCurve η 0 1 (1 - δ) + shifts i)‖ ^ 2))
    (hint0 : ∀ i : Fin NΔ, Integrable (fun ϖ : Ω ↦
      ‖imagingFunctional3D ℓ Bset (Mfn ϖ) (1 - δ) (probingCurve η 0 1 (1 - δ) + shifts i)‖ ^ 2) P)
    (hmeas3 : ∀ i : Fin NΔ, Measurable (fun ϖ : Ω ↦
      ‖imagingFunctional3D ℓ Bset (Mfn ϖ) (1 - δ / 7)
        (probingCurve η 0 1 (1 - δ / 7) + shifts i)‖ ^ 2))
    (hint3 : ∀ i : Fin NΔ, Integrable (fun ϖ : Ω ↦
      ‖imagingFunctional3D ℓ Bset (Mfn ϖ) (1 - δ / 7)
        (probingCurve η 0 1 (1 - δ / 7) + shifts i)‖ ^ 2) P)
    (hexp : ∀ i : Fin NΔ,
      (∫ ϖ, ‖imagingFunctional3D ℓ Bset (Mfn ϖ) (1 - δ / 7)
        (probingCurve η 0 1 (1 - δ / 7) + shifts i)‖ ^ 2 ∂P) <
      ∫ ϖ, ‖imagingFunctional3D ℓ Bset (Mfn ϖ) (1 - δ)
        (probingCurve η 0 1 (1 - δ) + shifts i)‖ ^ 2 ∂P) :
    let cMin : ℝ := 1 - δ; let cMax : ℝ := 1 + δ / 7
    ∃ A : Set Ω, MeasurableSet A ∧ 0 < P A ∧
      ∀ ϖ ∈ A,
        let cGrid := uniformSpeedGrid cMin cMax 4
        let K := practicalEstimatorMatrix ℓ Bset (Mfn ϖ) η 0 1 cGrid shifts
        ∀ jStar : Fin 4, IsPracticalSpeedArgmax (practicalEstimatorRowVar K) jStar →
          (cMax - cMin) / 4 < |1 - cGrid jStar| := by
  intro cMin cMax
  let cGrid : Fin 4 → ℝ := uniformSpeedGrid cMin cMax 4
  have hcGrid0 : cGrid 0 = 1 - δ := by simp [cGrid, uniformSpeedGrid_apply, cMin]
  have hcGrid3 : cGrid 3 = 1 - δ / 7 := by
    dsimp only [cGrid, cMin, cMax]
    rw [uniformSpeedGrid_apply]
    have h3 : (((3 : Fin 4) : ℕ) : ℝ) = 3 := by norm_num
    rw [h3]; ring
  let rowV : Fin 4 → Ω → ℝ := fun j ϖ ↦
    practicalEstimatorRowVar (practicalEstimatorMatrix ℓ Bset (Mfn ϖ) η 0 1 cGrid shifts) j
  have hrowV_eq : ∀ (j : Fin 4) (ϖ : Ω), rowV j ϖ = (NΔ : ℝ)⁻¹ * ∑ i : Fin NΔ,
      ‖imagingFunctional3D ℓ Bset (Mfn ϖ) (cGrid j)
        (probingCurve η 0 1 (cGrid j) + shifts i)‖ ^ 2 := fun j ϖ ↦ by
    simp only [rowV, practicalEstimatorRowVar_apply, practicalEstimatorMatrix_apply, norm_pow]
  have hrow0_eq : rowV 0 = fun ϖ ↦ (NΔ : ℝ)⁻¹ * ∑ i : Fin NΔ,
      ‖imagingFunctional3D ℓ Bset (Mfn ϖ) (1 - δ)
        (probingCurve η 0 1 (1 - δ) + shifts i)‖ ^ 2 :=
    funext fun ϖ ↦ by rw [hrowV_eq, hcGrid0]
  have hrow3_eq : rowV 3 = fun ϖ ↦ (NΔ : ℝ)⁻¹ * ∑ i : Fin NΔ,
      ‖imagingFunctional3D ℓ Bset (Mfn ϖ) (1 - δ / 7)
        (probingCurve η 0 1 (1 - δ / 7) + shifts i)‖ ^ 2 :=
    funext fun ϖ ↦ by rw [hrowV_eq, hcGrid3]
  have hrow0_meas : Measurable (rowV 0) :=
    hrow0_eq ▸ measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ hmeas0 i)
  have hrow3_meas : Measurable (rowV 3) :=
    hrow3_eq ▸ measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ hmeas3 i)
  have hsum_int : ∀ (s : Finset (Fin NΔ)) (g : Fin NΔ → Ω → ℝ),
      (∀ i ∈ s, Integrable (g i) P) →
      Integrable (fun ϖ ↦ ∑ i ∈ s, g i ϖ) P ∧
        (∫ ϖ, (∑ i ∈ s, g i ϖ) ∂P = ∑ i ∈ s, ∫ ϖ, g i ϖ ∂P) := by
    intro s g
    induction s using Finset.cons_induction with
    | empty =>
      intro _
      simp only [Finset.sum_empty, integral_zero]
      exact ⟨integrable_zero _ _ _, trivial⟩
    | cons a s ha ih =>
      intro hg
      obtain ⟨hs_int, hs_eq⟩ := ih (fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))
      have ha_int : Integrable (g a) P := hg a (Finset.mem_cons_self _ _)
      simp_rw [Finset.sum_cons]
      exact ⟨ha_int.add hs_int, by rw [integral_add ha_int hs_int, hs_eq]⟩
  have hrow0_int : Integrable (rowV 0) P :=
    hrow0_eq ▸ (hsum_int Finset.univ _ fun i _ ↦ hint0 i).1.const_mul _
  have hrow3_int : Integrable (rowV 3) P :=
    hrow3_eq ▸ (hsum_int Finset.univ _ fun i _ ↦ hint3 i).1.const_mul _
  have hE_lt : ∫ ϖ, rowV 3 ϖ ∂P < ∫ ϖ, rowV 0 ϖ ∂P := by
    have hE0 : ∫ ϖ, rowV 0 ϖ ∂P = (NΔ : ℝ)⁻¹ * ∑ i : Fin NΔ,
        ∫ ϖ, ‖imagingFunctional3D ℓ Bset (Mfn ϖ) (1 - δ)
          (probingCurve η 0 1 (1 - δ) + shifts i)‖ ^ 2 ∂P := by
      rw [hrow0_eq]; simp_rw [integral_const_mul]
      rw [(hsum_int Finset.univ _ fun i _ ↦ hint0 i).2]
    have hE3 : ∫ ϖ, rowV 3 ϖ ∂P = (NΔ : ℝ)⁻¹ * ∑ i : Fin NΔ,
        ∫ ϖ, ‖imagingFunctional3D ℓ Bset (Mfn ϖ) (1 - δ / 7)
          (probingCurve η 0 1 (1 - δ / 7) + shifts i)‖ ^ 2 ∂P := by
      rw [hrow3_eq]; simp_rw [integral_const_mul]
      rw [(hsum_int Finset.univ _ fun i _ ↦ hint3 i).2]
    rw [hE0, hE3]
    have hNΔ_pos : (0 : ℝ) < (NΔ : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hNΔ)
    exact mul_lt_mul_of_pos_left
      (Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hNΔ⟩⟩) fun i _ ↦ hexp i)
      hNΔ_pos
  let A : Set Ω := {ϖ : Ω | rowV 3 ϖ < rowV 0 ϖ}
  have hA_meas : MeasurableSet A := measurableSet_lt hrow3_meas hrow0_meas
  have hA_pos : 0 < P A := by
    by_contra h0
    have hPA0 : P A = 0 := le_antisymm (not_lt.mp h0) zero_le
    have hae : ∀ᵐ ϖ ∂P, rowV 0 ϖ ≤ rowV 3 ϖ := by
      rw [ae_iff]; convert hPA0 using 2; ext ϖ; simp [A]
    linarith [integral_mono_ae hrow0_int hrow3_int hae]
  refine ⟨A, hA_meas, hA_pos, fun ϖ hϖ jStar hjStar ↦ ?_⟩
  have hne3 : jStar ≠ 3 := by
    intro h3; subst h3
    have h1 := (isPracticalSpeedArgmax_iff.mp hjStar) 0
    have hnn0 := practicalEstimatorRowVar_nonneg
      (practicalEstimatorMatrix ℓ Bset (Mfn ϖ) η 0 1 cGrid shifts) 0
    have hnn3 := practicalEstimatorRowVar_nonneg
      (practicalEstimatorMatrix ℓ Bset (Mfn ϖ) η 0 1 cGrid shifts) 3
    change |rowV 0 ϖ| ≤ |rowV 3 ϖ| at h1
    rw [abs_of_nonneg hnn0, abs_of_nonneg hnn3] at h1
    exact not_lt.mpr h1 hϖ
  fin_cases jStar
  · simp only [uniformSpeedGrid_apply, Fin.zero_eta, Fin.val_zero, Nat.cast_zero, zero_mul,
      add_zero]
    rw [abs_of_pos (by dsimp only [cMin]; linarith)]; dsimp only [cMin, cMax]; linarith
  · simp only [uniformSpeedGrid_apply, Fin.mk_one, Fin.val_one, Nat.cast_one, one_mul]
    rw [abs_of_pos (by dsimp only [cMin, cMax]; linarith)]; dsimp only [cMin, cMax]; linarith
  · simp only [uniformSpeedGrid_apply, Fin.reduceFinMk, Fin.val_two, Nat.cast_ofNat]
    rw [abs_of_pos (by dsimp only [cMin, cMax]; linarith)]; dsimp only [cMin, cMax]; linarith
  · exact absurd rfl hne3

private lemma exists_practical_regime_domain :
    let B0set : Set ℝ := Icc (1 : ℝ) 2
    ∃ (D : Set E3) (δ η M_F L_F gap : ℝ),
      δ ∈ Ioo (0 : ℝ) (1 / 4) ∧
      0 < η ∧ η < 1 ∧ 0 ≤ M_F ∧ 0 ≤ L_F ∧ 0 < gap ∧
      D.Nonempty ∧ IsOpen D ∧ MeasurableSet D ∧ Bornology.IsBounded D ∧
      (∀ y ∈ D, (1 / 2 : ℝ) ≤ axialCoord y) ∧
      (∀ y ∈ D, ∀ x ∈ probeEmbed '' probeCube 2 (Real.sqrt η * 1), (1 / 2 : ℝ) ≤ dist y x) ∧
      probingCurve η 0 1 1 ∈ D ∧
      (1 : ℝ) / ((3 / 2 : ℝ) / η) < Real.sqrt η * 1 ∧ Real.sqrt η * 1 < Metric.diam D ∧
      (∀ c' ∈ ({1 - δ, 1 - δ / 7} : Set ℝ), ∀ Δz : E3, ‖Δz‖ < (2 / 3 : ℝ) * η →
        ∀ x ∈ probeEmbed '' probeCube 2 (Real.sqrt η * 1),
          (1 / 4 : ℝ) ≤ dist (probingCurve η 0 1 c' + Δz) x) ∧
      (∀ y ∈ D, ∀ x ∈ probeEmbed '' probeCube 2 (Real.sqrt η * 1), (1 / 4 : ℝ) ≤ dist y x) ∧
      (∀ c' ∈ ({1 - δ, 1 - δ / 7} : Set ℝ), ∀ Δz : E3, ‖Δz‖ < (2 / 3 : ℝ) * η →
        ∀ y ∈ D,
          ‖psf3 (Real.sqrt η * 1) ((fun w ↦ w / η) '' B0set) 1 c'
            (probingCurve η 0 1 c' + Δz) y‖ ≤ M_F) ∧
      (∀ c' ∈ ({1 - δ, 1 - δ / 7} : Set ℝ), ∀ Δz : E3, ‖Δz‖ < (2 / 3 : ℝ) * η →
        ∀ y1 ∈ D, ∀ y2 ∈ D,
          ‖psf3 (Real.sqrt η * 1) ((fun w ↦ w / η) '' B0set) 1 c'
              (probingCurve η 0 1 c' + Δz) y1 -
            psf3 (Real.sqrt η * 1) ((fun w ↦ w / η) '' B0set) 1 c'
              (probingCurve η 0 1 c' + Δz) y2‖ ≤ L_F * ‖y1 - y2‖) ∧
      (∀ Δz : E3, ‖Δz‖ < (2 / 3 : ℝ) * η →
        (∫ y in D, ‖psf3 (Real.sqrt η * 1) ((fun w ↦ w / η) '' B0set) 1 (1 - δ / 7)
            (probingCurve η 0 1 (1 - δ / 7) + Δz) y‖ ^ 2) + gap <
          ∫ y in D, ‖psf3 (Real.sqrt η * 1) ((fun w ↦ w / η) '' B0set) 1 (1 - δ)
            (probingCurve η 0 1 (1 - δ) + Δz) y‖ ^ 2) := by
  intro B0set
  let y0 : E3 := fromTransverseAxial (0 : E2) 1
  have hy0_ne : y0 ≠ 0 := fun h ↦ by have h1 := congrArg axialCoord h; simp [y0] at h1
  obtain ⟨δ, hδ_mem, hg_lt⟩ := exists_pair_speckleKernelBis_lt
  let c0 : ℝ := 1 - δ; let c3 : ℝ := 1 - δ / 7
  have hc0_mem : c0 ∈ Icc (1 / 2 : ℝ) 1 := ⟨by dsimp only [c0]; linarith [hδ_mem.2],
    by dsimp only [c0]; linarith [hδ_mem.1]⟩
  have hc3_mem : c3 ∈ Icc (1 / 2 : ℝ) 1 := ⟨by dsimp only [c3]; linarith [hδ_mem.2],
    by dsimp only [c3]; linarith [hδ_mem.1]⟩
  have hc0_pos : 0 < c0 := by linarith [hc0_mem.1]
  have hc3_pos : 0 < c3 := by linarith [hc3_mem.1]
  set J3 := ∫ w : E3, ‖speckleKernelBis 1 1 B0set 1 c3 y0 w‖ ^ 2
  set J0 := ∫ w : E3, ‖speckleKernelBis 1 1 B0set 1 c0 y0 w‖ ^ 2
  have hint0 := integrable_norm_sq_speckleKernelBis (wMax := 2) one_pos one_pos one_pos hc0_pos
    one_pos (by norm_num) Subset.rfl measurableSet_Icc hy0_ne
  have hint3 := integrable_norm_sq_speckleKernelBis (wMax := 2) one_pos one_pos one_pos hc3_pos
    one_pos (by norm_num) Subset.rfl measurableSet_Icc hy0_ne
  obtain ⟨k0, hk0⟩ := ((tendsto_ball_integral_sq (fun _ ↦ sq_nonneg _) hint0).eventually
    (lt_mem_nhds (by linarith : J3 + (J0 - J3) / 2 < J0))).exists
  let R : ℝ := ((k0 + 1 : ℕ) : ℝ)
  have hR_ge1 : (1 : ℝ) ≤ R := by dsimp only [R]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le k0)
  let Ilim0 : ℝ := ∫ w in Metric.ball (0 : E3) R, ‖speckleKernelBis 1 1 B0set 1 c0 y0 w‖ ^ 2
  have hgap_lim : J3 < Ilim0 := by dsimp only [Ilim0]; linarith [hk0]
  obtain ⟨C1, η1, hC1, hη1, hb1⟩ := pointSpreadFunction3D_sub_speckleKernelBis_le (wMax := 2)
    hc0_pos one_pos one_pos one_pos (by norm_num) Subset.rfl (by norm_num : (0 : ℝ) < 1 / 2)
    (by linarith : 0 ≤ R + 6) (yMax := 3 / 2)
  obtain ⟨C2, η2, _, hη2, hb2⟩ := pointSpreadFunction3D_sub_speckleKernelBis_le (wMax := 2)
    hc3_pos one_pos one_pos one_pos (by norm_num) Subset.rfl (by norm_num : (0 : ℝ) < 1 / 2)
    (by linarith : 0 ≤ R + 6) (yMax := 3 / 2)
  obtain ⟨C_pert, hCpert_nn, hpert⟩ := speckleKernelBis_perturb_le (by linarith : (1 : ℝ) ≤ R + 6)
  let C_psf : ℝ := max C1 C2; have hCpsf_nn : 0 ≤ C_psf := le_max_of_le_left hC1
  let C_tot : ℝ := C_psf + C_pert
  let Kv : ℝ := max (c0 ^ 2 / (16 * Real.pi ^ 2 * c0 ^ 2) ^ 2 * 64)
    (c3 ^ 2 / (16 * Real.pi ^ 2 * c3 ^ 2) ^ 2 * 64)
  let V_R : ℝ := volume.real (Metric.ball (0 : E3) (R + 6))
  let E_fac : ℝ := V_R * C_tot * (C_tot + 2 * Kv) + 1
  have hEfac_pos : 0 < E_fac := by dsimp only [E_fac, C_tot, Kv]; positivity
  let η0 := min (min η1 η2) (min (1 / 64) (min (1 / (4 * (R + 7)))
    (((Ilim0 - J3) / (4 * E_fac)) ^ 2)))
  have hη0_pos : 0 < η0 := lt_min (lt_min hη1 hη2) (lt_min (by norm_num)
    (lt_min (by positivity) (sq_pos_of_pos (div_pos (sub_pos.mpr hgap_lim) (by positivity)))))
  let η : ℝ := η0 / 2; have hη_pos : 0 < η := half_pos hη0_pos
  have hη_lt1 : η < η1 :=
    (half_lt_self hη0_pos).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hη_lt2 : η < η2 :=
    (half_lt_self hη0_pos).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hη_64 : η < 1 / 64 :=
    (half_lt_self hη0_pos).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hη_1 : η < 1 := hη_64.trans (by norm_num)
  have hη_R : η < 1 / (4 * (R + 7)) :=
    (half_lt_self hη0_pos).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hsq_err : Real.sqrt η < (Ilim0 - J3) / (4 * E_fac) := by
    refine lt_of_pow_lt_pow_left₀ 2 (div_nonneg (sub_nonneg.mpr hgap_lim.le) (by positivity)) ?_
    rw [Real.sq_sqrt hη_pos.le]
    exact (half_lt_self hη0_pos).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let e_aff : E3 ≃ₜ E3 :=
    (focalShiftEquiv (d := 2) hη_pos).toHomeomorph.trans (Homeomorph.addLeft y0)
  let D : Set E3 := e_aff '' Metric.ball (0 : E3) (R + 4)
  have he_aff (w : E3) : e_aff w = y0 + focalShift η (transverseProj w) (axialCoord w) := by
    simp [e_aff, focalShiftEquiv_apply]
  have hy0_mem_D : y0 ∈ D := ⟨0, Metric.mem_ball_self (by positivity),
    by rw [he_aff]; simp [focalShift_apply]⟩
  have hD_open : IsOpen D := e_aff.isOpenMap _ isOpen_ball
  have hD_meas : MeasurableSet D := hD_open.measurableSet
  have hD_bdd : Bornology.IsBounded D := isBounded_ball (x := y0) (r := 2 * (R + 4)) |>.subset
    fun _ ⟨w, hw, hw_eq⟩ ↦ by
      have hwR : ‖w‖ < R + 4 := mem_ball_zero_iff.mp hw
      have hsq : ‖focalShift η (transverseProj w) (axialCoord w)‖ ^ 2 < (2 * (R + 4)) ^ 2 := by
        rw [focalShift_apply, norm_sq_fromTransverseAxial, norm_smul,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hη_pos.le]
        have h1 : ‖transverseProj w‖ ^ 2 ≤ (R + 4) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((norm_transverseProj_le' w).trans hwR.le) 2
        have h2 : (axialCoord w) ^ 2 ≤ (R + 4) ^ 2 := sq_abs (axialCoord w) ▸
          pow_le_pow_left₀ (abs_nonneg _) ((abs_axialCoord_le_norm w).trans hwR.le) 2
        have hη_sq : η ^ 2 ≤ 1 := (pow_le_pow_left₀ hη_pos.le hη_1.le 2).trans_eq (one_pow 2)
        have h1' : η * ‖transverseProj w‖ ^ 2 ≤ 1 * (R + 4) ^ 2 :=
          mul_le_mul hη_1.le h1 (sq_nonneg _) zero_le_one
        have h2' : η ^ 2 * axialCoord w ^ 2 ≤ 1 * (R + 4) ^ 2 :=
          mul_le_mul hη_sq h2 (sq_nonneg _) zero_le_one
        have hR4_sq : 0 < (R + 4) ^ 2 := by positivity
        linarith [show (2 * (R + 4)) ^ 2 = 4 * (R + 4) ^ 2 by ring]
      rw [← hw_eq, Metric.mem_ball, dist_eq_norm, he_aff, add_sub_cancel_left]
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hD_ax : ∀ y ∈ D, (1 / 2 : ℝ) ≤ axialCoord y := fun _ ⟨w, hw, hw_eq⟩ ↦ by
    have hlt1 : η * (4 * (R + 7)) < 1 :=
      (lt_div_iff₀ (by positivity : 0 < 4 * (R + 7))).mp hη_R
    have hlt : η * (R + 4) < 1 / 4 := by linarith [mul_pos hη_pos (by norm_num : (0 : ℝ) < 12)]
    have ha := (abs_axialCoord_le_norm w).trans (mem_ball_zero_iff.mp hw).le
    have hmul : -(η * (R + 4)) ≤ η * axialCoord w := by
      have := mul_le_mul_of_nonneg_left (abs_le.mp ha).1 hη_pos.le
      linarith
    rw [← hw_eq, he_aff, axialCoord_add, axialCoord_fromTransverseAxial, focalShift_apply,
      axialCoord_fromTransverseAxial]
    linarith
  have hD_sep : ∀ y ∈ D, ∀ x ∈ probeEmbed '' probeCube 2 (Real.sqrt η * 1),
      (1 / 2 : ℝ) ≤ dist y x := fun y hy _ hx ↦ axial_probe_dist_ge' (hD_ax y hy) hx
  let Bset : Set ℝ := (fun w ↦ w / η) '' B0set
  have hBset_eq : Bset = Icc (1 / η) (2 / η) := image_div_Icc_one_two' hη_pos
  have hpc_mem : probingCurve η 0 1 1 ∈ D := by simpa [probingCurve_apply, y0] using hy0_mem_D
  have hdiam_gt : Real.sqrt η * 1 < Metric.diam D := by
    rw [mul_one]
    exact sqrt_lt_diam_focalShift_ball hη_pos (by linarith : (1 : ℝ) ≤ R + 4) y0 he_aff hD_bdd
  have hlam_lt : (1 : ℝ) / ((3 / 2 : ℝ) / η) < Real.sqrt η * 1 := by
    have hη_lt_sq : η < Real.sqrt η := lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _)
      (by rw [Real.sq_sqrt hη_pos.le, sq]; exact mul_lt_of_lt_one_right hη_pos hη_1)
    rw [one_div_div, mul_one, div_lt_iff₀ (by norm_num : (0 : ℝ) < 3 / 2)]
    linarith [hη_lt_sq, hη_pos]
  let F : ℝ → E3 → E3 → ℂ := fun c' Δz y ↦
    psf3 (Real.sqrt η * 1) Bset 1 c' (probingCurve η 0 1 c' + Δz) y
  let r0 : ℝ := 1 / 4; have hr0_pos : 0 < r0 := by norm_num
  have hz_sep : ∀ c' ∈ ({c0, c3} : Set ℝ), ∀ Δz : E3, ‖Δz‖ < (2 / 3 : ℝ) * η →
      ∀ x ∈ probeEmbed '' probeCube 2 (Real.sqrt η * 1),
        r0 ≤ dist (probingCurve η 0 1 c' + Δz) x := fun c' hc' Δz hΔz _ hx ↦ by
    refine axial_probe_dist_ge' ?_ hx
    rw [axialCoord_add, probingCurve_apply, axialCoord_fromTransverseAxial, mul_one]
    have ha := (abs_le.mp ((abs_axialCoord_le_norm Δz).trans hΔz.le)).1
    have hc'_ge : (1 / 2 : ℝ) ≤ c' := by rcases hc' with rfl | rfl; exacts [hc0_mem.1, hc3_mem.1]
    dsimp only [r0]; linarith [hη_64]
  have hD_sep_r0 : ∀ y ∈ D, ∀ x ∈ probeEmbed '' probeCube 2 (Real.sqrt η * 1), r0 ≤ dist y x :=
    fun y hy x hx ↦ (by norm_num : r0 ≤ 1 / 2).trans (hD_sep y hy x hx)
  let M_F : ℝ := (2 / η) ^ 2 *
    ((4 * Real.pi * r0)⁻¹ ^ 2 * volume.real (probeCube 2 (Real.sqrt η * 1))) ^ 2 * volume.real Bset
  have hMF_nn : 0 ≤ M_F := by positivity
  have hF_bdd : ∀ c' ∈ ({c0, c3} : Set ℝ), ∀ Δz : E3, ‖Δz‖ < (2 / 3 : ℝ) * η →
      ∀ y ∈ D, ‖F c' Δz y‖ ≤ M_F := fun c' hc' Δz hΔz y hy ↦ by
    dsimp only [F, M_F]
    exact (norm_pointSpreadFunction3D_le_of_dist _ _ _ hBset_eq.subset hr0_pos
      (hz_sep c' hc' Δz hΔz) (hD_sep_r0 y hy)).trans_eq (by
      rw [abs_of_pos (div_pos one_pos hη_pos), abs_of_pos (div_pos two_pos hη_pos),
        max_eq_right (div_le_div_of_nonneg_right (by norm_num) hη_pos.le)])
  have hID_gap : ∀ Δz : E3, ‖Δz‖ < (2 / 3 : ℝ) * η →
      (∫ y in D, ‖F c3 Δz y‖ ^ 2) + (Ilim0 - J3) / 2 < ∫ y in D, ‖F c0 Δz y‖ ^ 2 := by
    intro Δz hΔz
    obtain ⟨hsub1_0, hsub2_0, hID0_eq, hu0_int, hpt0⟩ := shift_dual_spot_bounds hR_ge1 hη_pos hη_64
      hη_R hc0_mem hΔz hCpsf_nn hCpert_nn
      (fun w ↦ (norm_speckleKernelBis_onAxis_le hc0_pos w).trans (le_max_left _ _))
      (fun y0' w h1 h2 h3 h4 ↦ (hb1 η ⟨hη_pos, hη_lt1⟩ y0' w h1 h2 h3 h4).trans (le_max_left _ _))
      (fun w hw ↦ hpert c0 hc0_mem η ⟨hη_pos, hη_64⟩ Δz hΔz w hw) rfl
    obtain ⟨_, hsub2_3, hID3_eq, hu3_int, hpt3⟩ := shift_dual_spot_bounds hR_ge1 hη_pos hη_64
      hη_R hc3_mem hΔz hCpsf_nn hCpert_nn
      (fun w ↦ (norm_speckleKernelBis_onAxis_le hc3_pos w).trans (le_max_right _ _))
      (fun y0' w h1 h2 h3 h4 ↦ (hb2 η ⟨hη_pos, hη_lt2⟩ y0' w h1 h2 h3 h4).trans (le_max_right _ _))
      (fun w hw ↦ hpert c3 hc3_mem η ⟨hη_pos, hη_64⟩ Δz hΔz w hw) rfl
    have hE_bd : V_R * C_tot * (C_tot + 2 * Kv) * Real.sqrt η < (Ilim0 - J3) / 4 := by
      have h1 : Real.sqrt η * (4 * E_fac) < Ilim0 - J3 :=
        (lt_div_iff₀ (by positivity : 0 < 4 * E_fac)).mp hsq_err
      have h2 : 4 * (V_R * C_tot * (C_tot + 2 * Kv) * Real.sqrt η) <
          Real.sqrt η * (4 * E_fac) := by
        have hsq : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη_pos
        rw [show Real.sqrt η * (4 * E_fac) =
            4 * (V_R * C_tot * (C_tot + 2 * Kv) * Real.sqrt η) + 4 * Real.sqrt η by
          dsimp only [E_fac]; ring]
        linarith
      linarith
    have hball_sub : Metric.ball (0 : E3) R ⊆ Metric.ball (0 : E3) (R + 6) :=
      Metric.ball_subset_ball (by linarith)
    have hlo0 : Ilim0 - V_R * C_tot * (C_tot + 2 * Kv) * Real.sqrt η ≤
        ∫ y in D, ‖F c0 Δz y‖ ^ 2 := by
      dsimp only [F]; rw [hID0_eq]
      have hmono := setIntegral_mono_set (hu0_int.mono_set hsub2_0)
        (.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall hsub1_0)
      have hdiff0 : |(∫ w in Metric.ball (0 : E3) R,
            ‖((η : ℝ) : ℂ) * psf3 (Real.sqrt η * 1) Bset 1 c0 (probingCurve η 0 1 c0 + Δz)
              ((y0 + paraxialMapInv c0 1 Δz) +
                focalShift η (transverseProj w) (axialCoord w))‖ ^ 2) -
          Ilim0| ≤ V_R * C_tot * (C_tot + 2 * Kv) * Real.sqrt η := by
        dsimp only [Ilim0]
        rw [← integral_sub (hu0_int.mono_set hball_sub) (hint0.integrableOn.mono_set hball_sub),
          ← Real.norm_eq_abs]
        have hV_le : volume.real (Metric.ball (0 : E3) R) ≤ V_R :=
          ENNReal.toReal_mono isBounded_ball.measure_lt_top.ne (measure_mono hball_sub)
        refine (norm_setIntegral_le_of_norm_le_const isBounded_ball.measure_lt_top
            (C := C_tot * (C_tot + 2 * Kv) * Real.sqrt η) fun w hw ↦
              by rw [Real.norm_eq_abs]; exact hpt0 w (hball_sub hw)).trans ?_
        have hpos : 0 ≤ C_tot * (C_tot + 2 * Kv) * Real.sqrt η := by
          dsimp only [C_tot, Kv]; positivity
        exact (mul_le_mul_of_nonneg_left hV_le hpos).trans_eq (by ring)
      linarith [(abs_le.mp hdiff0).1]
    have hhi3 : ∫ y in D, ‖F c3 Δz y‖ ^ 2 ≤ J3 + V_R * C_tot * (C_tot + 2 * Kv) * Real.sqrt η := by
      dsimp only [F]; rw [hID3_eq]
      have hmono := setIntegral_mono_set hu3_int (.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall hsub2_3)
      have hdiff3 : |(∫ w in Metric.ball (0 : E3) (R + 6),
            ‖((η : ℝ) : ℂ) * psf3 (Real.sqrt η * 1) Bset 1 c3 (probingCurve η 0 1 c3 + Δz)
              ((y0 + paraxialMapInv c3 1 Δz) +
                focalShift η (transverseProj w) (axialCoord w))‖ ^ 2) -
          ∫ w in Metric.ball (0 : E3) (R + 6), ‖speckleKernelBis 1 1 B0set 1 c3 y0 w‖ ^ 2| ≤
          V_R * C_tot * (C_tot + 2 * Kv) * Real.sqrt η := by
        rw [← integral_sub hu3_int hint3.integrableOn, ← Real.norm_eq_abs]
        exact (norm_setIntegral_le_of_norm_le_const isBounded_ball.measure_lt_top
            (C := C_tot * (C_tot + 2 * Kv) * Real.sqrt η) fun w hw ↦
              by rw [Real.norm_eq_abs]; exact hpt3 w hw).trans_eq (by dsimp only [V_R]; ring)
      have hleJ3 : ∫ w in Metric.ball (0 : E3) (R + 6),
          ‖speckleKernelBis 1 1 B0set 1 c3 y0 w‖ ^ 2 ≤ J3 :=
        setIntegral_le_integral hint3 (.of_forall fun _ ↦ sq_nonneg _)
      linarith [(abs_le.mp hdiff3).2]
    linarith
  obtain ⟨L_F, hLF_nn, hlip⟩ := psf3_lip_on_sep (ℓ := Real.sqrt η * 1) (wMax := 2 / η)
    one_pos (div_pos one_pos hη_pos).le (div_le_div_of_nonneg_right (by norm_num) hη_pos.le) hr0_pos
  have hF_lip : ∀ c' ∈ ({c0, c3} : Set ℝ), ∀ Δz : E3, ‖Δz‖ < (2 / 3 : ℝ) * η →
      ∀ y1 ∈ D, ∀ y2 ∈ D, ‖F c' Δz y1 - F c' Δz y2‖ ≤ L_F * ‖y1 - y2‖ :=
    fun c' hc' Δz hΔz y1 hy1 y2 hy2 ↦ by
      dsimp only [F]; rw [hBset_eq]
      exact hlip c' (probingCurve η 0 1 c' + Δz) (hz_sep c' hc' Δz hΔz) y1 y2
        (hD_sep_r0 y1 hy1) (hD_sep_r0 y2 hy2)
  exact ⟨D, δ, η, M_F, L_F, (Ilim0 - J3) / 2, hδ_mem, hη_pos, hη_1, hMF_nn, hLF_nn,
    half_pos (sub_pos.mpr hgap_lim), ⟨y0, hy0_mem_D⟩, hD_open, hD_meas, hD_bdd, hD_ax, hD_sep,
    hpc_mem, hlam_lt, hdiam_gt, hz_sep, hD_sep_r0, hF_bdd, hF_lip, hID_gap⟩

/-- Exact refutation of deterministic finite-sample recovery in Section 4.5.2
(`article_amsart.tex:1149--1152`) in the genuine §2.5 asymptotic regime
($c^\star / \omega_c < \ell < \mathrm{diam}(D)$, $\varepsilon \le \eta^{5/2}$): on the stationary
spatially $\alpha$-mixing Poisson--Boolean random medium (`exists_stationary_mixing_medium`),
there exists a speed grid ($N_c = 4$, $c_{\min} < c^\star < c_{\max}$) such that for every
$N_\Delta \ge 1$ and every admissible family of spatial shifts
$\lVert \Delta z_i \rVert < \eta c^\star / \omega_0$, there is a measurable positive-probability
event $A$ on which every maximizer $j^\star$ of the unnormalized row variance
`practicalEstimatorRowVar` satisfies $|c^\star - c_{j^\star}| > \Delta c$. -/
theorem not_practical_deterministic_recovery_exact :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : AddAction (EuclideanSpace ℝ (Fin 3)) Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P) (n : EuclideanSpace ℝ (Fin 3) → Ω → ℝ)
      (nMin nMax : ℝ) (Φ φ : ℝ → ℝ) (D : Set (EuclideanSpace ℝ (Fin 3)))
      (B0set : Set ℝ) (ω0 B0 ℓ0 t0 cMin cMax cStar η ε : ℝ) (Nc : ℕ),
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
      0 < ℓ0 ∧ 0 < t0 ∧ 0 < cMin ∧ cMin < cStar ∧ cStar < cMax ∧ cStar = 1 ∧
      0 < η ∧ η < 1 ∧ 0 < ε ∧ ε ≤ η ^ (5 / 2 : ℝ) ∧
      cStar / (ω0 / η) < Real.sqrt η * ℓ0 ∧ Real.sqrt η * ℓ0 < Metric.diam D ∧
      (0 < ∫ w in B0set, w ^ 2) ∧
      4 ≤ Nc ∧
      ∀ (NΔ : ℕ), 1 ≤ NΔ →
        ∀ (shifts : Fin NΔ → EuclideanSpace ℝ (Fin 3)),
          (∀ i, ‖shifts i‖ < η * cStar / ω0) →
          ∃ A : Set Ω, MeasurableSet A ∧ 0 < P A ∧
            ∀ ϖ ∈ A,
              let cGrid := uniformSpeedGrid cMin cMax Nc
              let M := bornScatteredField3D D cStar (rescaledField ε n · ϖ) 1
              let K := practicalEstimatorMatrix (Real.sqrt η * ℓ0)
                ((fun w ↦ w / η) '' B0set) M η 0 t0 cGrid shifts
              ∀ jStar : Fin Nc, IsPracticalSpeedArgmax (practicalEstimatorRowVar K) jStar →
                (cMax - cMin) / Nc < |cStar - cGrid jStar| := by
  obtain ⟨Ω, instM, instAct, P, hProb, n, nMin, nMax, Φ, φ, hnMin, hnMin1, hnMax1, hrange,
    hmean, hact_meas, hstat, hmp, hφ_nn, hφ_anti, hmix, hφ_memLp, hΦ_nn, hΦ_anti, hC_le, hΦ_mom,
    _, hC_int, _, _, hC_vanish, hcov⟩ :=
      exists_stationary_mixing_medium 3 (by norm_num) 1 zero_lt_one
  have hφ_int : Integrable (fun x : E3 ↦ Real.sqrt (φ (‖x‖ / 2))) volume :=
    memLp_one_iff_integrable.mp (by simpa using hφ_memLp 1 le_rfl)
  obtain ⟨D, δ, η, M_F, L_F, gap, hδ_mem, hη_pos, hη_1, hMF_nn, hLF_nn, hgap_pos, hD_ne, hD_open,
    hD_meas, hD_bdd, hD_ax, hD_sep, hpc_mem, hlam_lt, hdiam_gt, hz_sep, hD_sep_r0, hF_bdd, hF_lip,
    hID_gap⟩ := exists_practical_regime_domain
  let B0set : Set ℝ := Icc (1 : ℝ) 2
  let Bset : Set ℝ := (fun w ↦ w / η) '' B0set
  have hBset_eq : Bset = Icc (1 / η) (2 / η) := image_div_Icc_one_two' hη_pos
  let c0 : ℝ := 1 - δ; let c3 : ℝ := 1 - δ / 7; let cMax : ℝ := 1 + δ / 7
  let F : ℝ → E3 → E3 → ℂ := fun c' Δz y ↦
    psf3 (Real.sqrt η * 1) Bset 1 c' (probingCurve η 0 1 c' + Δz) y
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
    (herr_lim.eventually (gt_mem_nhds (mul_pos hcov (half_pos hgap_pos))))).exists
  let ε : ℝ := ((k + 1 : ℕ) : ℝ)⁻¹; have hε_pos : 0 < ε := by positivity
  let M_n : ℝ := max (1 - nMin) (nMax - 1)
  have hM_n : ∀ x ϖ, |n x ϖ - 1| ≤ M_n := fun x ϖ ↦ abs_le.mpr
    ⟨by linarith [(hrange x ϖ).1, le_max_left (1 - nMin) (nMax - 1)],
     by linarith [(hrange x ϖ).2, le_max_right (1 - nMin) (nMax - 1)]⟩
  have htail : ∫ s in (Metric.ball (0 : E3) 2)ᶜ, |fieldCovariance P n s| = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
      rw [hC_vanish s (not_lt.mp (by simpa [mem_compl_iff, mem_ball, dist_zero_right] using hs)),
        abs_zero]
  have hborn_eq : ∀ c' ∈ ({c0, c3} : Set ℝ), ∀ Δz : E3, ‖Δz‖ < (2 / 3 : ℝ) * η → ∀ ϖ : Ω,
      imagingFunctional3D (Real.sqrt η * 1) Bset
        (bornScatteredField3D D 1 (rescaledField ε n · ϖ) 1) c' (probingCurve η 0 1 c' + Δz) =
      ∫ y in D, ((rescaledField ε n y ϖ - 1 : ℝ) : ℂ) * F c' Δz y := fun c' hc' Δz hΔz ϖ ↦
    imagingFunctional3D_born_eq_of_bounded (Real.sqrt η * 1) hBset_eq.subset hD_bdd hD_meas 1 c'
      (by
        simp only [rescaledField_def]
        exact (isStationaryField_iff.mp hstat).1.comp
          ((measurable_const_smul ε⁻¹).prodMk measurable_const))
      (M := M_n) (by linarith [hnMin1, le_max_left (1 - nMin) (nMax - 1)])
      (fun y _ ↦ by rw [rescaledField_apply]; exact hM_n _ ϖ) (by norm_num : (0 : ℝ) < 1 / 4)
      hD_sep_r0 (hz_sep c' hc' Δz hΔz)
  have hexp_lt : ∀ Δz : E3, ‖Δz‖ < (2 / 3 : ℝ) * η →
      (∫ ϖ, ‖imagingFunctional3D (Real.sqrt η * 1) Bset
          (bornScatteredField3D D 1 (rescaledField ε n · ϖ) 1) c3
          (probingCurve η 0 1 c3 + Δz)‖ ^ 2 ∂P) <
      ∫ ϖ, ‖imagingFunctional3D (Real.sqrt η * 1) Bset
          (bornScatteredField3D D 1 (rescaledField ε n · ϖ) 1) c0
          (probingCurve η 0 1 c0 + Δz)‖ ^ 2 ∂P := by
    intro Δz hΔz
    have hbd : ∀ c' ∈ ({c0, c3} : Set ℝ),
        |(∫ ϖ, ‖imagingFunctional3D (Real.sqrt η * 1) Bset
            (bornScatteredField3D D 1 (rescaledField ε n · ϖ) 1) c'
            (probingCurve η 0 1 c' + Δz)‖ ^ 2 ∂P) -
          ε ^ 3 * (∫ s, fieldCovariance P n s) * ∫ y in D, ‖F c' Δz y‖ ^ 2| ≤ ε ^ 3 * err ε := by
      intro c' hc'
      simp_rw [hborn_eq c' hc' Δz hΔz]
      have hmom := incoherent_second_moment_bound hstat hmp hmean hM_n hC_int hD_meas hD_bdd
        hMF_nn hLF_nn (hF_bdd c' hc' Δz hΔz)
          (hF_lip c' hc' Δz hΔz) hε_pos (by norm_num : (0 : ℝ) < 2)
      rwa [htail, mul_zero, add_zero] at hmom
    have h0 := hbd c0 (Or.inl rfl); have h3 := hbd c3 (Or.inr rfl)
    have hgap := hID_gap Δz hΔz
    have hε3_pos : 0 < ε ^ 3 := pow_pos hε_pos 3
    have hstep : (∫ s, fieldCovariance P n s) * (∫ y in D, ‖F c3 Δz y‖ ^ 2) + err ε <
        (∫ s, fieldCovariance P n s) * (∫ y in D, ‖F c0 Δz y‖ ^ 2) - err ε := by
      have hmul_cov : (∫ s, fieldCovariance P n s) * ((∫ y in D, ‖F c3 Δz y‖ ^ 2) + gap) <
          (∫ s, fieldCovariance P n s) * (∫ y in D, ‖F c0 Δz y‖ ^ 2) :=
        mul_lt_mul_of_pos_left hgap hcov
      have hk' : err ε < (∫ s, fieldCovariance P n s) * (gap / 2) := hk_err
      rw [mul_add] at hmul_cov
      linarith
    have hmul := mul_lt_mul_of_pos_left hstep hε3_pos
    have hmul' : ε ^ 3 * (∫ s, fieldCovariance P n s) * (∫ y in D, ‖F c3 Δz y‖ ^ 2) +
        ε ^ 3 * err ε <
        ε ^ 3 * (∫ s, fieldCovariance P n s) * (∫ y in D, ‖F c0 Δz y‖ ^ 2) - ε ^ 3 * err ε := by
      linarith [show ε ^ 3 * ((∫ s, fieldCovariance P n s) * (∫ y in D, ‖F c3 Δz y‖ ^ 2) + err ε) =
          ε ^ 3 * (∫ s, fieldCovariance P n s) * (∫ y in D, ‖F c3 Δz y‖ ^ 2) + ε ^ 3 * err ε by
        ring,
        show ε ^ 3 * ((∫ s, fieldCovariance P n s) * (∫ y in D, ‖F c0 Δz y‖ ^ 2) - err ε) =
          ε ^ 3 * (∫ s, fieldCovariance P n s) * (∫ y in D, ‖F c0 Δz y‖ ^ 2) - ε ^ 3 * err ε by
        ring]
    linarith [(abs_le.mp h0).1, (abs_le.mp h3).2]
  have hterm_meas_int : ∀ c' ∈ ({c0, c3} : Set ℝ), ∀ Δz : E3, ‖Δz‖ < (2 / 3 : ℝ) * η →
      Measurable (fun ϖ : Ω ↦ ‖imagingFunctional3D (Real.sqrt η * 1) Bset
        (bornScatteredField3D D 1 (rescaledField ε n · ϖ) 1) c' (probingCurve η 0 1 c' + Δz)‖ ^ 2) ∧
      Integrable (fun ϖ : Ω ↦ ‖imagingFunctional3D (Real.sqrt η * 1) Bset
        (bornScatteredField3D D 1 (rescaledField ε n · ϖ) 1) c' (probingCurve η 0 1 c' +
          Δz)‖ ^ 2) P := by
    intro c' hc' Δz hΔz
    have hfn_eq : (fun ϖ : Ω ↦ ‖imagingFunctional3D (Real.sqrt η * 1) Bset
        (bornScatteredField3D D 1 (rescaledField ε n · ϖ) 1) c' (probingCurve η 0 1 c' + Δz)‖ ^ 2) =
        fun ϖ ↦ ‖∫ y in D, ((rescaledField ε n y ϖ - 1 : ℝ) : ℂ) * F c' Δz y‖ ^ 2 :=
      funext (fun ϖ ↦ by rw [hborn_eq c' hc' Δz hΔz ϖ])
    rw [hfn_eq]
    have hF_sm : StronglyMeasurable (F c' Δz) := by
      dsimp only [F]; rw [hBset_eq]; exact stronglyMeasurable_psf3 _
    have hn_meas : Measurable (fun p : E3 × Ω ↦ rescaledField ε n p.1 p.2) := by
      simp only [rescaledField_def]
      exact (isStationaryField_iff.mp hstat).1.comp
        ((measurable_const_smul ε⁻¹).comp measurable_fst |>.prodMk measurable_snd)
    have hprod_sm : StronglyMeasurable (fun p : E3 × Ω ↦
        ((rescaledField ε n p.1 p.2 - 1 : ℝ) : ℂ) * F c' Δz p.1) :=
      ((Complex.continuous_ofReal.measurable.comp
        (hn_meas.sub measurable_const)).stronglyMeasurable).mul
          (hF_sm.comp_measurable measurable_fst)
    let μD : Measure E3 := volume.restrict D
    have _ : IsFiniteMeasure μD := ⟨by simp [μD, hD_bdd.measure_lt_top]⟩
    have hint_sm : StronglyMeasurable (fun ϖ : Ω ↦
        ∫ y in D, ((rescaledField ε n y ϖ - 1 : ℝ) : ℂ) * F c' Δz y) :=
      hprod_sm.integral_prod_left'
    have hsq_meas : Measurable (fun ϖ : Ω ↦
        ‖∫ y in D, ((rescaledField ε n y ϖ - 1 : ℝ) : ℂ) * F c' Δz y‖ ^ 2) :=
      (hint_sm.measurable.norm).pow_const 2
    refine ⟨hsq_meas, Integrable.of_bound hsq_meas.aestronglyMeasurable
      ((M_n * M_F * volume.real D) ^ 2) (.of_forall fun ϖ ↦ ?_)⟩
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hM_nn : 0 ≤ M_n := by linarith [hnMin1, le_max_left (1 - nMin) (nMax - 1)]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    refine (norm_setIntegral_le_of_norm_le_const hD_bdd.measure_lt_top (C :=
      M_n * M_F) fun y hy ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, rescaledField_apply]
    exact mul_le_mul (hM_n _ ϖ) (hF_bdd c' hc' Δz hΔz y hy) (norm_nonneg _) hM_nn
  refine ⟨Ω, instM, instAct, P, hProb, n, nMin, nMax, Φ, φ, D, B0set, 3 / 2, 1 / 2, 1, 1,
    c0, cMax, 1, η, ε, 4, hnMin, hnMin1, hnMax1, hrange, hmean, hact_meas, hstat, hmp, hφ_nn,
    hφ_anti, hmix, hφ_int, hΦ_nn, hΦ_anti, hC_le, hΦ_mom, hcov, hD_ne, hD_open,
    hD_meas, hD_bdd, hD_ax, hD_sep, hpc_mem, by norm_num, by norm_num,
    by rw [bandwidthInterval_def]; norm_num [B0set], one_pos, one_pos,
    by dsimp only [c0]; linarith [hδ_mem.2],
    by dsimp only [c0]; linarith [hδ_mem.1], by dsimp only [cMax]; linarith [hδ_mem.1], rfl,
    hη_pos, hη_1, hε_pos, hk_η.le, hlam_lt, hdiam_gt,
    setIntegral_Icc_sq_pos' (by norm_num) (by norm_num), le_rfl, ?_⟩
  intro NΔ hNΔ shifts hshifts
  have hshifts' : ∀ i : Fin NΔ, ‖shifts i‖ < (2 / 3 : ℝ) * η := fun i ↦ by
    have := hshifts i; linarith
  exact practical_rowVar_bad_event (P := P)
    (Mfn := fun ϖ ↦ bornScatteredField3D D 1 (rescaledField ε n · ϖ) 1) hδ_mem.1 hNΔ
    (fun i ↦ (hterm_meas_int c0 (Or.inl rfl) (shifts i) (hshifts' i)).1)
    (fun i ↦ (hterm_meas_int c0 (Or.inl rfl) (shifts i) (hshifts' i)).2)
    (fun i ↦ (hterm_meas_int c3 (Or.inr rfl) (shifts i) (hshifts' i)).1)
    (fun i ↦ (hterm_meas_int c3 (Or.inr rfl) (shifts i) (hshifts' i)).2)
    (fun i ↦ hexp_lt (shifts i) (hshifts' i))

end Papers.arxiv_2505_07566

end

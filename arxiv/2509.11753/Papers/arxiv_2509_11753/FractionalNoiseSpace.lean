module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Bernardi, Alberto Lanconelli, "A
   note on Tricomi-type partial differential equations with white noise initial condition",
   arXiv:2509.11753v1, https://arxiv.org/abs/2509.11753v1, DOI:
   https://doi.org/10.1016/j.jde.2026.114176. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Malliavin.IsonormalChaos.Basic
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Papers.arxiv_2509_11753.DeterministicComparison
public import TauCeti.Analysis.SpecialFunctions.Beta.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Papers.arxiv_2509_11753.MollifierNoise
import TauCeti.MeasureTheory.Integral.RieszPotential

/-!
# Fractional Gaussian White Noise Space, HLS Embedding, and Selberg-Type Finiteness

This module formalizes the Hilbert space `ℋ` for fractional Gaussian white noise with Hurst
parameter `H ∈ (1 / 2, 1)` from Section 3 and Corollary 1.6 of Bernardi–Lanconelli
(`arXiv:2509.11753`, `tricomiARXIV.tex` lines 508–532 and 607–611):

1. **Fractional kernel and inner product space `FracSpace H`**:
   `fracKernel H x y = H (2H - 1) |x - y|^(2H - 2)`, `MemFracSpace`, `fracInner`, the
   pre-Hilbert space `FracPreSpace H` (positivity proved via the Gaussian heat-kernel
   representation without Fourier transforms), and its separation quotient `FracSpace H`.
2. **Hardy–Littlewood–Sobolev embedding `L^{1/H}(ℝ) ↪ ℋ`**:
   `exists_hls_bound_fracSpace`, `memFracSpace_of_memLp`, and `norm_toFracSpace_le_of_memLp`,
   proved via `TauCeti.exists_eLpNorm_rieszPotential_le` and Hölder's inequality.
3. **Indicators and fBM covariance**:
   `memFracSpace_indicator_Icc`, `memFracSpace_indicator_Ioc`, `fracIndicator`,
   `norm_sq_fracIndicator`, and `inner_fracIndicator`.
4. **Fractional Gaussian white noise `IsFractionalWhiteNoise`**:
   isonormal Gaussian process over `FracSpace H` and existence `exists_isFractionalWhiteNoise`.
5. **Selberg-type finiteness for the perturbed Tricomi kernel**:
   `tricomiPerturbedKernel_memFracSpace`, `tricomiPerturbedKernel_doubleIntegral_integrable`,
   `tricomiPerturbedKernel_doubleIntegral_lt_top`, and the exact Beta evaluation
   `tricomiPerturbedKernel_selberg_integral_eq`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2509_11753

/-! ### 1. Fractional Kernel, Heat-Kernel Positivity, and `FracSpace H` -/

section KernelAndSpace

/-- Covariance kernel `H (2H - 1) |x - y| ^ (2H - 2)` of fractional Gaussian white noise for
Hurst parameter `H ∈ (1 / 2, 1)`. -/
def fracKernel (H x y : ℝ) : ℝ :=
  H * (2 * H - 1) * |x - y| ^ (2 * H - 2)

/-- Definitional expansion of `fracKernel`. -/
theorem fracKernel_def :
    fracKernel = fun (H x y : ℝ) ↦ H * (2 * H - 1) * |x - y| ^ (2 * H - 2) := by rfl

/-- Pointwise evaluation of `fracKernel`. -/
@[simp]
theorem fracKernel_apply (H x y : ℝ) :
    fracKernel H x y = H * (2 * H - 1) * |x - y| ^ (2 * H - 2) := by rfl

theorem fracKernel_nonneg {H : ℝ} (hH : 1 / 2 < H) (x y : ℝ) : 0 ≤ fracKernel H x y := by
  rw [fracKernel_apply]
  exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.rpow_nonneg (abs_nonneg _) _)

theorem fracKernel_symm (H x y : ℝ) : fracKernel H x y = fracKernel H y x := by
  simp only [fracKernel_apply, abs_sub_comm]

theorem fracKernel_self {H : ℝ} (hH : H < 1) (x : ℝ) : fracKernel H x x = 0 := by
  simp only [fracKernel_apply, sub_self, abs_zero]
  rw [Real.zero_rpow (by linarith), mul_zero]

theorem fracKernel_measurable (H : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ fracKernel H p.1 p.2) := by
  simp only [fracKernel_def]
  exact measurable_const.mul
    ((continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)).pow_const _)

/-- Predicate stating that `φ : ℝ → ℝ` belongs to the fractional white noise pre-Hilbert space
`\mathcal{H}` for parameter `H`. -/
def MemFracSpace (H : ℝ) (φ : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable φ volume ∧
    Integrable (fun p : ℝ × ℝ ↦ |φ p.1| * |φ p.2| * fracKernel H p.1 p.2)
      (volume.prod volume)

/-- Definitional expansion of `MemFracSpace`. -/
theorem memFracSpace_def (H : ℝ) (φ : ℝ → ℝ) :
    MemFracSpace H φ =
      (AEStronglyMeasurable φ volume ∧
        Integrable (fun p : ℝ × ℝ ↦ |φ p.1| * |φ p.2| * fracKernel H p.1 p.2)
          (volume.prod volume)) := by rfl

/-- Equivalence characterization of `MemFracSpace`. -/
@[simp]
theorem memFracSpace_iff {H : ℝ} {φ : ℝ → ℝ} :
    MemFracSpace H φ ↔
      (AEStronglyMeasurable φ volume ∧
        Integrable (fun p : ℝ × ℝ ↦ |φ p.1| * |φ p.2| * fracKernel H p.1 p.2)
          (volume.prod volume)) := by rfl

namespace MemFracSpace

theorem aestronglyMeasurable {H : ℝ} {φ : ℝ → ℝ} (hφ : MemFracSpace H φ) :
    AEStronglyMeasurable φ volume := hφ.1

theorem integrable_abs_mul {H : ℝ} {φ : ℝ → ℝ} (hφ : MemFracSpace H φ) :
    Integrable (fun p : ℝ × ℝ ↦ |φ p.1| * |φ p.2| * fracKernel H p.1 p.2)
      (volume.prod volume) := hφ.2

theorem zero (H : ℝ) : MemFracSpace H (0 : ℝ → ℝ) :=
  ⟨aestronglyMeasurable_zero, by simp⟩

theorem abs {H : ℝ} {φ : ℝ → ℝ} (hφ : MemFracSpace H φ) : MemFracSpace H (fun x ↦ |φ x|) :=
  ⟨continuous_abs.comp_aestronglyMeasurable hφ.aestronglyMeasurable,
    by simpa only [abs_abs] using hφ.integrable_abs_mul⟩

theorem neg {H : ℝ} {φ : ℝ → ℝ} (hφ : MemFracSpace H φ) : MemFracSpace H (-φ) :=
  ⟨hφ.aestronglyMeasurable.neg,
    by simpa only [Pi.neg_apply, abs_neg] using hφ.integrable_abs_mul⟩

theorem smul {H : ℝ} {φ : ℝ → ℝ} (hφ : MemFracSpace H φ) (c : ℝ) : MemFracSpace H (c • φ) := by
  refine ⟨hφ.aestronglyMeasurable.const_smul c, ?_⟩
  have heq : (fun p : ℝ × ℝ ↦ |(c • φ) p.1| * |(c • φ) p.2| * fracKernel H p.1 p.2) =
      fun p : ℝ × ℝ ↦ (|c| * |c|) * (|φ p.1| * |φ p.2| * fracKernel H p.1 p.2) := by
    ext p; simp only [Pi.smul_apply, smul_eq_mul, abs_mul]; ring
  rw [heq]
  exact hφ.integrable_abs_mul.const_mul (|c| * |c|)

theorem const_mul {H : ℝ} {φ : ℝ → ℝ} (hφ : MemFracSpace H φ) (c : ℝ) :
    MemFracSpace H (fun x ↦ c * φ x) :=
  hφ.smul c

theorem congr_ae {H : ℝ} {φ ψ : ℝ → ℝ} (hφ : MemFracSpace H φ) (h : φ =ᵐ[volume] ψ) :
    MemFracSpace H ψ := by
  refine ⟨hφ.aestronglyMeasurable.congr h, hφ.integrable_abs_mul.congr ?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
    Measure.quasiMeasurePreserving_snd.ae h] with p hp1 hp2
  rw [hp1, hp2]

end MemFracSpace

/-! #### Gaussian heat-kernel representation of `fracKernel` -/

private lemma enorm_abs_mul_fracKernel {H : ℝ} (hH : 1 / 2 < H) (f g : ℝ → ℝ) (p : ℝ × ℝ) :
    ‖|f p.1| * |g p.2| * fracKernel H p.1 p.2‖ₑ =
      ‖f p.1‖ₑ * ‖g p.2‖ₑ * ENNReal.ofReal (fracKernel H p.1 p.2) := by
  have hk := fracKernel_nonneg hH p.1 p.2
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _)
    (abs_nonneg _)) hk), ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
    ENNReal.ofReal_mul (abs_nonneg _), ← Real.eNorm_eq_ofReal_abs, ← Real.eNorm_eq_ofReal_abs]

private def heatWeight (H s : ℝ) : ℝ :=
  H * (2 * H - 1) / Real.Gamma (1 - H) * s ^ (-H) * Real.sqrt (4 * s / Real.pi)

private def heatAtom (s x z : ℝ) : ℝ :=
  Real.exp (-2 * s * (x - z) ^ 2)

private lemma heatWeight_nonneg {H : ℝ} (hH1 : 1 / 2 < H) (hH2 : H < 1) {s : ℝ} (hs : 0 < s) :
    0 ≤ heatWeight H s :=
  mul_nonneg (mul_nonneg (div_pos (mul_pos (by linarith) (by linarith))
    (Real.Gamma_pos_of_pos (by linarith))).le (Real.rpow_nonneg hs.le _)) (Real.sqrt_nonneg _)

private lemma heatWeight_measurable (H : ℝ) : Measurable (heatWeight H) :=
  ((measurable_const.mul (measurable_id.pow_const (-H))).mul
    (((measurable_const.mul measurable_id).div_const Real.pi).sqrt))

private lemma heatAtom_nonneg (s x z : ℝ) : 0 ≤ heatAtom s x z := (Real.exp_pos _).le

private lemma heatAtom_measurable :
    Measurable (fun q : (ℝ × ℝ) × ℝ ↦ heatAtom q.1.1 q.1.2 q.2) :=
  (Real.continuous_exp.comp ((continuous_const.mul continuous_fst.fst).mul
    ((continuous_fst.snd.sub continuous_snd).pow 2))).measurable

private lemma measurable_heatAtom_ofReal {α : Type*} [MeasurableSpace α] {s x z : α → ℝ}
    (hs : Measurable s) (hx : Measurable x) (hz : Measurable z) :
    Measurable (fun a ↦ ENNReal.ofReal (heatAtom (s a) (x a) (z a))) :=
  ENNReal.continuous_ofReal.measurable.comp (heatAtom_measurable.comp ((hs.prodMk hx).prodMk hz))

private lemma heatAtom_mul_eq (s x y : ℝ) :
    (fun z : ℝ ↦ heatAtom s x z * heatAtom s y z) =
      fun z ↦ Real.exp (-(s * (x - y) ^ 2)) *
        Real.exp (-(4 * s) * (z - (x + y) / 2) ^ 2) := by
  ext z; simp only [heatAtom, ← Real.exp_add]; congr 1; ring

private lemma integral_heatAtom_mul_heatAtom (s x y : ℝ) :
    (∫ z : ℝ, heatAtom s x z * heatAtom s y z) =
      Real.exp (-(s * (x - y) ^ 2)) * Real.sqrt (Real.pi / (4 * s)) := by
  rw [heatAtom_mul_eq, integral_const_mul,
    MeasureTheory.integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-(4 * s) * u ^ 2))
      ((x + y) / 2),
    integral_gaussian (4 * s)]

private lemma integrable_heatAtom_mul_heatAtom {s : ℝ} (hs : 0 < s) (x y : ℝ) :
    Integrable (fun z : ℝ ↦ heatAtom s x z * heatAtom s y z) volume := by
  rw [heatAtom_mul_eq]
  exact ((integrable_exp_neg_mul_sq (by positivity : 0 < 4 * s)).comp_sub_right
    ((x + y) / 2)).const_mul _

private lemma integrableOn_rpow_neg_mul_exp_Ioi {H r : ℝ} (hH : H < 1) (hr : 0 < r) :
    IntegrableOn (fun s : ℝ ↦ s ^ (-H) * Real.exp (-(r * s))) (Set.Ioi 0) volume := by
  have hgam : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ (1 - H - 1)) (Set.Ioi 0) volume :=
    Real.GammaIntegral_convergent (by linarith)
  have hcomp : IntegrableOn (fun s : ℝ ↦ Real.exp (-(r * s)) * (r * s) ^ (1 - H - 1))
      (Set.Ioi 0) volume := by
    have hiff := MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ ↦ Real.exp (-u) * u ^ (1 - H - 1)) 0 hr
    rw [mul_zero] at hiff; exact hiff.mpr hgam
  refine IntegrableOn.congr_fun (hcomp.const_mul (r ^ H)) (fun s hs ↦ ?_) measurableSet_Ioi
  have hs0 : 0 < s := hs
  rw [show (1 - H - 1 : ℝ) = -H by ring, Real.mul_rpow hr.le hs0.le,
    show r ^ H * (Real.exp (-(r * s)) * (r ^ (-H) * s ^ (-H))) =
      r ^ H * r ^ (-H) * (s ^ (-H) * Real.exp (-(r * s))) by ring,
    ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, one_mul]

private lemma lintegral_heatKernel_eq {H : ℝ} (hH1 : 1 / 2 < H) (hH2 : H < 1)
    {x y : ℝ} (hxy : x ≠ y) :
    ENNReal.ofReal (fracKernel H x y) =
      ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (heatWeight H s) *
        ∫⁻ z : ℝ, ENNReal.ofReal (heatAtom s x z) * ENNReal.ofReal (heatAtom s y z) := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let r : ℝ := (x - y) ^ 2
  have hr : 0 < r := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
  have h_inner (s : ℝ) (hs : s ∈ Set.Ioi (0 : ℝ)) :
      ENNReal.ofReal (heatWeight H s) *
          ∫⁻ z : ℝ, ENNReal.ofReal (heatAtom s x z) * ENNReal.ofReal (heatAtom s y z) =
        ENNReal.ofReal (H * (2 * H - 1) / Real.Gamma (1 - H) *
          (s ^ (-H) * Real.exp (-(r * s)))) := by
    have hs0 : 0 < s := hs
    have hz_eq : (fun z : ℝ ↦ ENNReal.ofReal (heatAtom s x z) * ENNReal.ofReal (heatAtom s y z)) =
        fun z ↦ ENNReal.ofReal (heatAtom s x z * heatAtom s y z) := by
      ext z; rw [ENNReal.ofReal_mul (heatAtom_nonneg s x z)]
    have hz_int : ∫⁻ z : ℝ, ENNReal.ofReal (heatAtom s x z * heatAtom s y z) =
        ENNReal.ofReal (∫ z : ℝ, heatAtom s x z * heatAtom s y z) :=
      (ofReal_integral_eq_lintegral_ofReal (integrable_heatAtom_mul_heatAtom hs0 x y)
        (Filter.Eventually.of_forall fun z ↦
          mul_nonneg (heatAtom_nonneg s x z) (heatAtom_nonneg s y z))).symm
    rw [hz_eq, hz_int, integral_heatAtom_mul_heatAtom s x y,
      ← ENNReal.ofReal_mul (heatWeight_nonneg hH1 hH2 hs0)]
    congr 1
    have hsqrt : Real.sqrt (4 * s / Real.pi) * Real.sqrt (Real.pi / (4 * s)) = 1 := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ 4 * s / Real.pi)]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; have hsne : s ≠ 0 := hs0.ne'
      rw [show (4 * s / Real.pi) * (Real.pi / (4 * s)) = 1 by field_simp, Real.sqrt_one]
    calc heatWeight H s * (Real.exp (-(s * (x - y) ^ 2)) * Real.sqrt (Real.pi / (4 * s)))
        = (H * (2 * H - 1) / Real.Gamma (1 - H)) * (s ^ (-H) * Real.exp (-(r * s))) *
            (Real.sqrt (4 * s / Real.pi) * Real.sqrt (Real.pi / (4 * s))) := by
          rw [show s * (x - y) ^ 2 = r * s from mul_comm s r]; simp only [heatWeight]; ring
      _ = _ := by rw [hsqrt, mul_one]
  have hae : (fun s ↦ ENNReal.ofReal (heatWeight H s) *
      ∫⁻ z : ℝ, ENNReal.ofReal (heatAtom s x z) * ENNReal.ofReal (heatAtom s y z)) =ᵐ[μ₀]
      fun s ↦ ENNReal.ofReal (H * (2 * H - 1) / Real.Gamma (1 - H) *
        (s ^ (-H) * Real.exp (-(r * s)))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs; exact h_inner s hs
  rw [lintegral_congr_ae hae]
  have hint : IntegrableOn (fun s : ℝ ↦ H * (2 * H - 1) / Real.Gamma (1 - H) *
      (s ^ (-H) * Real.exp (-(r * s)))) (Set.Ioi 0) volume :=
    (integrableOn_rpow_neg_mul_exp_Ioi hH2 hr).const_mul _
  have hnonneg : ∀ᵐ s ∂μ₀, 0 ≤ H * (2 * H - 1) / Real.Gamma (1 - H) *
      (s ^ (-H) * Real.exp (-(r * s))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hG : 0 < Real.Gamma (1 - H) := Real.Gamma_pos_of_pos (by linarith)
    exact mul_nonneg (div_pos (mul_pos (by linarith) (by linarith)) hG).le
      (mul_nonneg (Real.rpow_nonneg (le_of_lt hs) _) (Real.exp_pos _).le)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg, integral_const_mul]
  have hgam : ∫ s : ℝ in Set.Ioi 0, s ^ (-H) * Real.exp (-(r * s)) =
      (1 / r) ^ (1 - H) * Real.Gamma (1 - H) := by
    simpa [show (1 - H - 1 : ℝ) = -H by ring] using
      Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 - H) (r := r) (by linarith) hr
  rw [hgam]; congr 1
  have hGne : Real.Gamma (1 - H) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hrpow : (1 / r) ^ (1 - H) = |x - y| ^ (2 * H - 2) := by
    rw [one_div, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le,
      show r = |x - y| ^ (2 : ℝ) by simp only [r, Real.rpow_two, sq_abs],
      ← Real.rpow_mul (abs_nonneg _)]
    congr 1; ring
  rw [fracKernel_apply, hrpow]; field_simp [hGne]

private lemma ae_ne_prod_volume : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.1 ≠ p.2 := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hnull : (volume.prod volume) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    rw [Measure.measure_prod_null hm]
    refine Filter.Eventually.of_forall fun x ↦ ?_
    have hset : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = ({x} : Set ℝ) := by ext y; simp [eq_comm]
    change volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0
    rw [hset, Real.volume_singleton]
  exact ae_iff.mpr (by simpa [ne_eq] using hnull)

private lemma lintegral_mul_fracKernel_eq {H : ℝ} (hH1 : 1 / 2 < H) (hH2 : H < 1)
    {f g : ℝ → ℝ} (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) :
    ∫⁻ p : ℝ × ℝ, ‖f p.1‖ₑ * ‖g p.2‖ₑ * ENNReal.ofReal (fracKernel H p.1 p.2)
        ∂(volume.prod volume) =
      ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (heatWeight H s) *
        ∫⁻ z : ℝ, (∫⁻ x : ℝ, ‖f x‖ₑ * ENNReal.ofReal (heatAtom s x z)) *
          (∫⁻ y : ℝ, ‖g y‖ₑ * ENNReal.ofReal (heatAtom s y z)) := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let Φ (p : ℝ × ℝ) (s : ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (heatWeight H s) *
      ∫⁻ z : ℝ, (‖f p.1‖ₑ * ENNReal.ofReal (heatAtom s p.1 z)) *
        (‖g p.2‖ₑ * ENNReal.ofReal (heatAtom s p.2 z))
  have hf1 : AEMeasurable (fun p : ℝ × ℝ ↦ ‖f p.1‖ₑ) (volume.prod volume) :=
    hf.eNorm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hg2 : AEMeasurable (fun p : ℝ × ℝ ↦ ‖g p.2‖ₑ) (volume.prod volume) :=
    hg.eNorm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have h_ae : (fun p : ℝ × ℝ ↦ ‖f p.1‖ₑ * ‖g p.2‖ₑ * ENNReal.ofReal (fracKernel H p.1 p.2)) =ᵐ[
      volume.prod volume] fun p ↦ ∫⁻ s, Φ p s ∂μ₀ := by
    filter_upwards [ae_ne_prod_volume] with p hp
    dsimp only [Φ]
    rw [lintegral_heatKernel_eq hH1 hH2 hp,
      ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top)]
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [← mul_assoc, mul_comm (‖f p.1‖ₑ * ‖g p.2‖ₑ), mul_assoc]
    congr 1
    rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top)]
    exact lintegral_congr_ae (Filter.Eventually.of_forall fun z ↦ by ring)
  have h_uncurry : AEMeasurable (Function.uncurry Φ) ((volume.prod volume).prod μ₀) := by
    let g_in : ((ℝ × ℝ) × ℝ) × ℝ → ℝ≥0∞ := fun q ↦
      ENNReal.ofReal (heatWeight H q.1.2) *
        ((‖f q.1.1.1‖ₑ * ENNReal.ofReal (heatAtom q.1.2 q.1.1.1 q.2)) *
          (‖g q.1.1.2‖ₑ * ENNReal.ofReal (heatAtom q.1.2 q.1.1.2 q.2)))
    have hg_in_m : AEMeasurable g_in (((volume.prod volume).prod μ₀).prod volume) := by
      have h1 : AEMeasurable (fun q : ((ℝ × ℝ) × ℝ) × ℝ ↦ ‖f q.1.1.1‖ₑ)
          (((volume.prod volume).prod μ₀).prod volume) :=
        hf1.comp_quasiMeasurePreserving
          ((Measure.quasiMeasurePreserving_fst (ν := μ₀)).comp Measure.quasiMeasurePreserving_fst)
      have h2 : AEMeasurable (fun q : ((ℝ × ℝ) × ℝ) × ℝ ↦ ‖g q.1.1.2‖ₑ)
          (((volume.prod volume).prod μ₀).prod volume) :=
        hg2.comp_quasiMeasurePreserving
          ((Measure.quasiMeasurePreserving_fst (ν := μ₀)).comp Measure.quasiMeasurePreserving_fst)
      have hw : Measurable (fun q : ((ℝ × ℝ) × ℝ) × ℝ ↦ ENNReal.ofReal (heatWeight H q.1.2)) :=
        ENNReal.continuous_ofReal.measurable.comp
          ((heatWeight_measurable H).comp (measurable_snd.comp measurable_fst))
      have ha1 : Measurable (fun q : ((ℝ × ℝ) × ℝ) × ℝ ↦
          ENNReal.ofReal (heatAtom q.1.2 q.1.1.1 q.2)) :=
        measurable_heatAtom_ofReal (measurable_snd.comp measurable_fst)
          (measurable_fst.comp (measurable_fst.comp measurable_fst)) measurable_snd
      have ha2 : Measurable (fun q : ((ℝ × ℝ) × ℝ) × ℝ ↦
          ENNReal.ofReal (heatAtom q.1.2 q.1.1.2 q.2)) :=
        measurable_heatAtom_ofReal (measurable_snd.comp measurable_fst)
          (measurable_snd.comp (measurable_fst.comp measurable_fst)) measurable_snd
      exact hw.aemeasurable.mul ((h1.mul ha1.aemeasurable).mul (h2.mul ha2.aemeasurable))
    have heq : Function.uncurry Φ = fun r : (ℝ × ℝ) × ℝ ↦ ∫⁻ z : ℝ, g_in (r, z) ∂volume := by
      ext ⟨p, s⟩; simp only [Function.uncurry_apply_pair, Φ, g_in,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [heq]; exact hg_in_m.lintegral_prod_right'
  rw [lintegral_congr_ae h_ae, lintegral_lintegral_swap h_uncurry]
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only [Φ]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; congr 1
  have h_in_m : AEMeasurable (Function.uncurry fun p : ℝ × ℝ ↦ fun z : ℝ ↦
      (‖f p.1‖ₑ * ENNReal.ofReal (heatAtom s p.1 z)) *
        (‖g p.2‖ₑ * ENNReal.ofReal (heatAtom s p.2 z))) ((volume.prod volume).prod volume) := by
    have h1 : AEMeasurable (fun q : (ℝ × ℝ) × ℝ ↦ ‖f q.1.1‖ₑ)
        ((volume.prod volume).prod volume) :=
      hf1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have h2 : AEMeasurable (fun q : (ℝ × ℝ) × ℝ ↦ ‖g q.1.2‖ₑ)
        ((volume.prod volume).prod volume) :=
      hg2.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have ha1 : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ ENNReal.ofReal (heatAtom s q.1.1 q.2)) :=
      measurable_heatAtom_ofReal measurable_const
        (measurable_fst.comp measurable_fst) measurable_snd
    have ha2 : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ ENNReal.ofReal (heatAtom s q.1.2 q.2)) :=
      measurable_heatAtom_ofReal measurable_const
        (measurable_snd.comp measurable_fst) measurable_snd
    exact (h1.mul ha1.aemeasurable).mul (h2.mul ha2.aemeasurable)
  rw [lintegral_lintegral_swap h_in_m]
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun z ↦ lintegral_prod_mul
    (hf.eNorm.mul (measurable_heatAtom_ofReal measurable_const measurable_id
      measurable_const).aemeasurable)
    (hg.eNorm.mul (measurable_heatAtom_ofReal measurable_const measurable_id
      measurable_const).aemeasurable))

private lemma lintegral_self_fracKernel_eq {H : ℝ} (hH1 : 1 / 2 < H) (hH2 : H < 1)
    {φ : ℝ → ℝ} (hφ : AEStronglyMeasurable φ volume) :
    ∫⁻ p : ℝ × ℝ, ‖φ p.1‖ₑ * ‖φ p.2‖ₑ * ENNReal.ofReal (fracKernel H p.1 p.2)
        ∂(volume.prod volume) =
      ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (heatWeight H s) *
        ∫⁻ z : ℝ, (∫⁻ x : ℝ, ‖φ x‖ₑ * ENNReal.ofReal (heatAtom s x z)) ^ 2 := by
  rw [lintegral_mul_fracKernel_eq hH1 hH2 hφ hφ]; simp_rw [← sq]

private lemma aemeasurable_heatSq_prod {φ : ℝ → ℝ} (hφ : AEStronglyMeasurable φ volume)
    (μ₀ : Measure ℝ) :
    AEMeasurable (fun sz : ℝ × ℝ ↦
      (∫⁻ x : ℝ, ‖φ x‖ₑ * ENNReal.ofReal (heatAtom sz.1 x sz.2)) ^ 2) (μ₀.prod volume) := by
  have h1 : AEMeasurable (fun q : (ℝ × ℝ) × ℝ ↦ ‖φ q.2‖ₑ) ((μ₀.prod volume).prod volume) :=
    hφ.eNorm.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (ν := (volume : Measure ℝ)))
  have h2 : AEMeasurable (fun q : (ℝ × ℝ) × ℝ ↦ ENNReal.ofReal (heatAtom q.1.1 q.2 q.1.2))
      ((μ₀.prod volume).prod volume) :=
    (measurable_heatAtom_ofReal (measurable_fst.comp measurable_fst) measurable_snd
      (measurable_snd.comp measurable_fst)).aemeasurable
  exact (AEMeasurable.lintegral_prod_right' (h1.mul h2)).pow_const 2

private lemma aemeasurable_heatSq {H : ℝ} {φ : ℝ → ℝ} (hφ : AEStronglyMeasurable φ volume) :
    AEMeasurable (fun s : ℝ ↦ ENNReal.ofReal (heatWeight H s) *
      ∫⁻ z : ℝ, (∫⁻ x : ℝ, ‖φ x‖ₑ * ENNReal.ofReal (heatAtom s x z)) ^ 2)
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
  (ENNReal.continuous_ofReal.measurable.comp (heatWeight_measurable H)).aemeasurable.mul
    (AEMeasurable.lintegral_prod_right' (aemeasurable_heatSq_prod hφ _))

private lemma integrable_abs_mul_kernel_of_mem {H : ℝ} (hH : H ∈ Set.Ioo (1 / 2 : ℝ) 1)
    {φ₁ φ₂ : ℝ → ℝ} (h₁ : MemFracSpace H φ₁) (h₂ : MemFracSpace H φ₂) :
    Integrable (fun p : ℝ × ℝ ↦ |φ₁ p.1| * |φ₂ p.2| * fracKernel H p.1 p.2)
      (volume.prod volume) := by
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ |φ₁ p.1| * |φ₂ p.2| * fracKernel H p.1 p.2)
      (volume.prod volume) := by
    have ha : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ |φ₁ p.1|) (volume.prod volume) :=
      (continuous_abs.comp_aestronglyMeasurable
        h₁.aestronglyMeasurable).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hb : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ |φ₂ p.2|) (volume.prod volume) :=
      (continuous_abs.comp_aestronglyMeasurable
        h₂.aestronglyMeasurable).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    exact (ha.mul hb).mul (fracKernel_measurable H).aestronglyMeasurable
  refine ⟨hm, ?_⟩; rw [HasFiniteIntegral]; simp_rw [enorm_abs_mul_fracKernel hH.1]
  rw [lintegral_mul_fracKernel_eq hH.1 hH.2 h₁.aestronglyMeasurable h₂.aestronglyMeasurable]
  have hpt (s z : ℝ) :
      (∫⁻ x : ℝ, ‖φ₁ x‖ₑ * ENNReal.ofReal (heatAtom s x z)) *
          (∫⁻ y : ℝ, ‖φ₂ y‖ₑ * ENNReal.ofReal (heatAtom s y z)) ≤
        (∫⁻ x : ℝ, ‖φ₁ x‖ₑ * ENNReal.ofReal (heatAtom s x z)) ^ 2 +
          (∫⁻ y : ℝ, ‖φ₂ y‖ₑ * ENNReal.ofReal (heatAtom s y z)) ^ 2 := by
    rcases le_total (∫⁻ x : ℝ, ‖φ₁ x‖ₑ * ENNReal.ofReal (heatAtom s x z))
        (∫⁻ y : ℝ, ‖φ₂ y‖ₑ * ENNReal.ofReal (heatAtom s y z)) with hle | hle
    · calc _ ≤ (∫⁻ y : ℝ, ‖φ₂ y‖ₑ * ENNReal.ofReal (heatAtom s y z)) ^ 2 := by rw [sq]; gcongr
        _ ≤ _ := le_add_self
    · calc _ ≤ (∫⁻ x : ℝ, ‖φ₁ x‖ₑ * ENNReal.ofReal (heatAtom s x z)) ^ 2 := by rw [sq]; gcongr
        _ ≤ _ := le_self_add
  have h_sum_le :
      ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (heatWeight H s) *
          ∫⁻ z : ℝ, (∫⁻ x : ℝ, ‖φ₁ x‖ₑ * ENNReal.ofReal (heatAtom s x z)) *
            (∫⁻ y : ℝ, ‖φ₂ y‖ₑ * ENNReal.ofReal (heatAtom s y z)) ≤
        (∫⁻ p : ℝ × ℝ, ‖φ₁ p.1‖ₑ * ‖φ₁ p.2‖ₑ * ENNReal.ofReal (fracKernel H p.1 p.2)
            ∂(volume.prod volume)) +
          (∫⁻ p : ℝ × ℝ, ‖φ₂ p.1‖ₑ * ‖φ₂ p.2‖ₑ * ENNReal.ofReal (fracKernel H p.1 p.2)
            ∂(volume.prod volume)) := by
    rw [lintegral_self_fracKernel_eq hH.1 hH.2 h₁.aestronglyMeasurable,
      lintegral_self_fracKernel_eq hH.1 hH.2 h₂.aestronglyMeasurable,
      ← lintegral_add_left' (aemeasurable_heatSq h₁.aestronglyMeasurable)]
    refine lintegral_mono fun s ↦ ?_; rw [← mul_add]; gcongr
    have hm_in : AEMeasurable (fun q : ℝ × ℝ ↦
        ‖φ₁ q.2‖ₑ * ENNReal.ofReal (heatAtom s q.2 q.1)) (volume.prod volume) :=
      (h₁.aestronglyMeasurable.eNorm.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd).mul
        (measurable_heatAtom_ofReal measurable_const measurable_snd measurable_fst).aemeasurable
    rw [← lintegral_add_left' ((AEMeasurable.lintegral_prod_right' hm_in).pow_const 2)]
    exact lintegral_mono fun z ↦ hpt s z
  have h_lt {ψ : ℝ → ℝ} (hψ : MemFracSpace H ψ) :
      ∫⁻ p : ℝ × ℝ, ‖ψ p.1‖ₑ * ‖ψ p.2‖ₑ * ENNReal.ofReal (fracKernel H p.1 p.2)
        ∂(volume.prod volume) < ⊤ := by
    have h := hψ.integrable_abs_mul.2; rw [HasFiniteIntegral] at h
    simpa only [enorm_abs_mul_fracKernel hH.1] using h
  exact h_sum_le.trans_lt (ENNReal.add_lt_top.mpr ⟨h_lt h₁, h_lt h₂⟩)

namespace MemFracSpace

theorem integrable_mul_kernel {H : ℝ} (hH : H ∈ Set.Ioo (1 / 2 : ℝ) 1)
    {φ₁ φ₂ : ℝ → ℝ} (h₁ : MemFracSpace H φ₁) (h₂ : MemFracSpace H φ₂) :
    Integrable (fun p : ℝ × ℝ ↦ φ₁ p.1 * φ₂ p.2 * fracKernel H p.1 p.2)
      (volume.prod volume) := by
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ φ₁ p.1 * φ₂ p.2 * fracKernel H p.1 p.2)
      (volume.prod volume) :=
    ((h₁.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (h₂.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)).mul (fracKernel_measurable H).aestronglyMeasurable
  refine (integrable_abs_mul_kernel_of_mem hH h₁ h₂).mono' hm (.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (fracKernel_nonneg hH.1 p.1 p.2)]

theorem add {H : ℝ} (hH : H ∈ Set.Ioo (1 / 2 : ℝ) 1)
    {φ₁ φ₂ : ℝ → ℝ} (h₁ : MemFracSpace H φ₁) (h₂ : MemFracSpace H φ₂) :
    MemFracSpace H (φ₁ + φ₂) := by
  have hsum := h₁.aestronglyMeasurable.add h₂.aestronglyMeasurable
  refine ⟨hsum, ?_⟩
  have hm : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ |(φ₁ + φ₂) p.1| * |(φ₁ + φ₂) p.2| * fracKernel H p.1 p.2)
      (volume.prod volume) :=
    (((continuous_abs.comp_aestronglyMeasurable hsum).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).mul
      ((continuous_abs.comp_aestronglyMeasurable hsum).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)).mul (fracKernel_measurable H).aestronglyMeasurable
  refine (((((integrable_abs_mul_kernel_of_mem hH h₁ h₁).add
      (integrable_abs_mul_kernel_of_mem hH h₁ h₂)).add
      (integrable_abs_mul_kernel_of_mem hH h₂ h₁)).add
      (integrable_abs_mul_kernel_of_mem hH h₂ h₂))).mono' hm (.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (fracKernel_nonneg hH.1 p.1 p.2))]
  have ha1 : |(φ₁ + φ₂) p.1| ≤ |φ₁ p.1| + |φ₂ p.1| := abs_add_le _ _
  have ha2 : |(φ₁ + φ₂) p.2| ≤ |φ₁ p.2| + |φ₂ p.2| := abs_add_le _ _
  calc |(φ₁ + φ₂) p.1| * |(φ₁ + φ₂) p.2| * fracKernel H p.1 p.2
      ≤ (|φ₁ p.1| + |φ₂ p.1|) * (|φ₁ p.2| + |φ₂ p.2|) * fracKernel H p.1 p.2 := by
        have hk := fracKernel_nonneg hH.1 p.1 p.2; gcongr
    _ = _ := by simp only [Pi.add_apply]; ring

theorem sub {H : ℝ} (hH : H ∈ Set.Ioo (1 / 2 : ℝ) 1)
    {φ₁ φ₂ : ℝ → ℝ} (h₁ : MemFracSpace H φ₁) (h₂ : MemFracSpace H φ₂) :
    MemFracSpace H (φ₁ - φ₂) := by
  rw [sub_eq_add_neg]; exact h₁.add hH h₂.neg

end MemFracSpace

/-- Inner product on the fractional white noise pre-Hilbert space:
`∫ p : ℝ × ℝ, φ₁ p.1 * φ₂ p.2 * fracKernel H p.1 p.2`. -/
def fracInner (H : ℝ) (φ₁ φ₂ : ℝ → ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, φ₁ p.1 * φ₂ p.2 * fracKernel H p.1 p.2

/-- Definitional expansion of `fracInner`. -/
theorem fracInner_def (H : ℝ) (φ₁ φ₂ : ℝ → ℝ) :
    fracInner H φ₁ φ₂ = ∫ p : ℝ × ℝ, φ₁ p.1 * φ₂ p.2 * fracKernel H p.1 p.2 := by rfl

/-- Evaluation of `fracInner`. -/
@[simp]
theorem fracInner_apply (H : ℝ) (φ₁ φ₂ : ℝ → ℝ) :
    fracInner H φ₁ φ₂ = ∫ p : ℝ × ℝ, φ₁ p.1 * φ₂ p.2 * fracKernel H p.1 p.2 := by rfl

theorem fracInner_symm (H : ℝ) (φ₁ φ₂ : ℝ → ℝ) : fracInner H φ₁ φ₂ = fracInner H φ₂ φ₁ := by
  simp only [fracInner_apply, Measure.volume_eq_prod]
  have heq : (fun p : ℝ × ℝ ↦ φ₁ p.1 * φ₂ p.2 * fracKernel H p.1 p.2) =
      fun p ↦ (fun q : ℝ × ℝ ↦ φ₂ q.1 * φ₁ q.2 * fracKernel H q.1 q.2) p.swap := by
    ext p; simp only [Prod.fst_swap, Prod.snd_swap, fracKernel_symm H p.2 p.1]; ring
  rw [heq]
  exact MeasureTheory.integral_prod_swap (fun q : ℝ × ℝ ↦ φ₂ q.1 * φ₁ q.2 * fracKernel H q.1 q.2)

theorem fracInner_add_left {H : ℝ} (hH : H ∈ Set.Ioo (1 / 2 : ℝ) 1)
    {φ₁ φ₂ ψ : ℝ → ℝ} (h₁ : MemFracSpace H φ₁) (h₂ : MemFracSpace H φ₂)
    (hψ : MemFracSpace H ψ) :
    fracInner H (φ₁ + φ₂) ψ = fracInner H φ₁ ψ + fracInner H φ₂ ψ := by
  simp only [fracInner_apply, Measure.volume_eq_prod]
  have heq : (fun p : ℝ × ℝ ↦ (φ₁ + φ₂) p.1 * ψ p.2 * fracKernel H p.1 p.2) =
      fun p ↦ φ₁ p.1 * ψ p.2 * fracKernel H p.1 p.2 +
        φ₂ p.1 * ψ p.2 * fracKernel H p.1 p.2 := by ext p; simp only [Pi.add_apply]; ring
  rw [heq]
  exact integral_add (h₁.integrable_mul_kernel hH hψ) (h₂.integrable_mul_kernel hH hψ)

theorem fracInner_smul_left (H c : ℝ) (φ₁ φ₂ : ℝ → ℝ) :
    fracInner H (c • φ₁) φ₂ = c * fracInner H φ₁ φ₂ := by
  simp only [fracInner_apply]
  have heq : (fun p : ℝ × ℝ ↦ (c • φ₁) p.1 * φ₂ p.2 * fracKernel H p.1 p.2) =
      fun p ↦ c * (φ₁ p.1 * φ₂ p.2 * fracKernel H p.1 p.2) := by
    ext p; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [heq, integral_const_mul]

private lemma integral_heatKernel_eq {H : ℝ} (hH1 : 1 / 2 < H) (hH2 : H < 1)
    {x y : ℝ} (hxy : x ≠ y) :
    ∫ sz : ℝ × ℝ, heatWeight H sz.1 * (heatAtom sz.1 x sz.2 * heatAtom sz.1 y sz.2)
        ∂((volume.restrict (Set.Ioi 0)).prod volume) =
      fracKernel H x y := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hae_s : ∀ᵐ sz : ℝ × ℝ ∂(μ₀.prod volume), 0 < sz.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  have hm_sz : AEStronglyMeasurable (fun sz : ℝ × ℝ ↦
      heatWeight H sz.1 * (heatAtom sz.1 x sz.2 * heatAtom sz.1 y sz.2)) (μ₀.prod volume) :=
    ((heatWeight_measurable H).comp measurable_fst).aestronglyMeasurable.mul
      (((heatAtom_measurable.comp ((measurable_fst.prodMk measurable_const).prodMk
          measurable_snd)).mul
        (heatAtom_measurable.comp ((measurable_fst.prodMk measurable_const).prodMk
          measurable_snd))).aestronglyMeasurable)
  have hfin : HasFiniteIntegral (fun sz : ℝ × ℝ ↦
      heatWeight H sz.1 * (heatAtom sz.1 x sz.2 * heatAtom sz.1 y sz.2)) (μ₀.prod volume) := by
    rw [HasFiniteIntegral]
    have hae_en : (fun sz : ℝ × ℝ ↦
        ‖heatWeight H sz.1 * (heatAtom sz.1 x sz.2 * heatAtom sz.1 y sz.2)‖ₑ) =ᵐ[
        μ₀.prod volume] fun sz ↦ ENNReal.ofReal (heatWeight H sz.1) *
          (ENNReal.ofReal (heatAtom sz.1 x sz.2) * ENNReal.ofReal (heatAtom sz.1 y sz.2)) := by
      filter_upwards [hae_s] with sz hsz
      rw [eNorm_mul, eNorm_mul, Real.eNorm_eq_ofReal_abs (heatWeight H sz.1),
        abs_of_nonneg (heatWeight_nonneg hH1 hH2 hsz),
        Real.eNorm_eq_ofReal_abs (heatAtom sz.1 x sz.2), abs_of_nonneg (heatAtom_nonneg _ _ _),
        Real.eNorm_eq_ofReal_abs (heatAtom sz.1 y sz.2), abs_of_nonneg (heatAtom_nonneg _ _ _)]
    rw [lintegral_congr_ae hae_en, lintegral_prod _ (hm_sz.eNorm.congr hae_en)]
    have h_pull : (fun s : ℝ ↦ ∫⁻ z : ℝ, ENNReal.ofReal (heatWeight H s) *
        (ENNReal.ofReal (heatAtom s x z) * ENNReal.ofReal (heatAtom s y z))) =
        fun s ↦ ENNReal.ofReal (heatWeight H s) *
          ∫⁻ z : ℝ, ENNReal.ofReal (heatAtom s x z) * ENNReal.ofReal (heatAtom s y z) := by
      ext s; exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    rw [h_pull, ← lintegral_heatKernel_eq hH1 hH2 hxy]; exact ENNReal.ofReal_lt_top
  have hint_sz : Integrable (fun sz : ℝ × ℝ ↦
      heatWeight H sz.1 * (heatAtom sz.1 x sz.2 * heatAtom sz.1 y sz.2)) (μ₀.prod volume) :=
    ⟨hm_sz, hfin⟩
  rw [MeasureTheory.integral_prod _ hint_sz]
  have hnn_s : ∀ᵐ s ∂μ₀, 0 ≤ ∫ z : ℝ, heatWeight H s * (heatAtom s x z * heatAtom s y z) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact integral_nonneg fun z ↦ mul_nonneg (heatWeight_nonneg hH1 hH2 hs)
      (mul_nonneg (heatAtom_nonneg s x z) (heatAtom_nonneg s y z))
  refine (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn_s)
    (fracKernel_nonneg hH1 x y)).mp ?_
  rw [ofReal_integral_eq_lintegral_ofReal hint_sz.integral_prod_left hnn_s,
    lintegral_heatKernel_eq hH1 hH2 hxy]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hint_z := (integrable_heatAtom_mul_heatAtom hs x y).const_mul (heatWeight H s)
  have hnn_z : ∀ᵐ z ∂volume, 0 ≤ heatWeight H s * (heatAtom s x z * heatAtom s y z) :=
    Filter.Eventually.of_forall fun z ↦ mul_nonneg (heatWeight_nonneg hH1 hH2 hs)
      (mul_nonneg (heatAtom_nonneg s x z) (heatAtom_nonneg s y z))
  rw [ofReal_integral_eq_lintegral_ofReal hint_z hnn_z]
  have heq_z : (fun z : ℝ ↦ ENNReal.ofReal (heatWeight H s * (heatAtom s x z * heatAtom s y z))) =
      fun z ↦ ENNReal.ofReal (heatWeight H s) *
        (ENNReal.ofReal (heatAtom s x z) * ENNReal.ofReal (heatAtom s y z)) := by
    ext z; rw [ENNReal.ofReal_mul (heatWeight_nonneg hH1 hH2 hs),
      ENNReal.ofReal_mul (heatAtom_nonneg s x z)]
  rw [heq_z, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Positive semidefiniteness of `fracInner` via the Gaussian heat-kernel representation. -/
theorem fracInner_self_nonneg {H : ℝ} (hH : H ∈ Set.Ioo (1 / 2 : ℝ) 1)
    {φ : ℝ → ℝ} (hφ : MemFracSpace H φ) :
    0 ≤ fracInner H φ φ := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let ν : Measure ((ℝ × ℝ) × (ℝ × ℝ)) := (μ₀.prod volume).prod (volume.prod volume)
  let F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun q ↦
    heatWeight H q.1.1 * ((φ q.2.1 * heatAtom q.1.1 q.2.1 q.1.2) *
      (φ q.2.2 * heatAtom q.1.1 q.2.2 q.1.2))
  have hF_meas : AEStronglyMeasurable F ν := by
    have h1 : AEStronglyMeasurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ φ q.2.1) ν :=
      hφ.aestronglyMeasurable.comp_quasiMeasurePreserving
        ((Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).comp
          (Measure.quasiMeasurePreserving_snd (μ := μ₀.prod volume)))
    have h2 : AEStronglyMeasurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ φ q.2.2) ν :=
      hφ.aestronglyMeasurable.comp_quasiMeasurePreserving
        ((Measure.quasiMeasurePreserving_snd (μ := volume) (ν := volume)).comp
          (Measure.quasiMeasurePreserving_snd (μ := μ₀.prod volume)))
    have hw : AEStronglyMeasurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ heatWeight H q.1.1) ν :=
      ((heatWeight_measurable H).comp (measurable_fst.comp measurable_fst)).aestronglyMeasurable
    have ha1 : AEStronglyMeasurable
        (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ heatAtom q.1.1 q.2.1 q.1.2) ν :=
      (heatAtom_measurable.comp (((measurable_fst.comp measurable_fst).prodMk
        (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_fst))).aestronglyMeasurable
    have ha2 : AEStronglyMeasurable
        (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ heatAtom q.1.1 q.2.2 q.1.2) ν :=
      (heatAtom_measurable.comp (((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_fst))).aestronglyMeasurable
    exact hw.mul ((h1.mul ha1).mul (h2.mul ha2))
  have hae_s : ∀ᵐ sz : ℝ × ℝ ∂(μ₀.prod volume), 0 < sz.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  have hae_q : ∀ᵐ q : (ℝ × ℝ) × (ℝ × ℝ) ∂ν, 0 < q.1.1 :=
    Measure.quasiMeasurePreserving_fst.ae hae_s
  have h_fin : HasFiniteIntegral F ν := by
    rw [HasFiniteIntegral]
    have h_enorm_ae : (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ ‖F q‖ₑ) =ᵐ[ν]
        fun q ↦ ENNReal.ofReal (heatWeight H q.1.1) *
          ((‖φ q.2.1‖ₑ * ENNReal.ofReal (heatAtom q.1.1 q.2.1 q.1.2)) *
            (‖φ q.2.2‖ₑ * ENNReal.ofReal (heatAtom q.1.1 q.2.2 q.1.2))) := by
      filter_upwards [hae_q] with q hq
      dsimp only [F]
      rw [eNorm_mul, eNorm_mul, eNorm_mul, eNorm_mul,
        Real.eNorm_eq_ofReal_abs (heatWeight H q.1.1),
        abs_of_nonneg (heatWeight_nonneg hH.1 hH.2 hq),
        Real.eNorm_eq_ofReal_abs (heatAtom q.1.1 q.2.1 q.1.2),
        abs_of_nonneg (heatAtom_nonneg _ _ _),
        Real.eNorm_eq_ofReal_abs (heatAtom q.1.1 q.2.2 q.1.2),
        abs_of_nonneg (heatAtom_nonneg _ _ _)]
    rw [lintegral_congr_ae h_enorm_ae, lintegral_prod _ (hF_meas.eNorm.congr h_enorm_ae)]
    have h_inner_sz : (fun sz : ℝ × ℝ ↦ ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (heatWeight H sz.1) *
        ((‖φ p.1‖ₑ * ENNReal.ofReal (heatAtom sz.1 p.1 sz.2)) *
          (‖φ p.2‖ₑ * ENNReal.ofReal (heatAtom sz.1 p.2 sz.2))) ∂(volume.prod volume)) =
        fun sz ↦ ENNReal.ofReal (heatWeight H sz.1) *
          (∫⁻ x : ℝ, ‖φ x‖ₑ * ENNReal.ofReal (heatAtom sz.1 x sz.2)) ^ 2 := by
      ext sz; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; congr 1
      have hm1 : AEMeasurable (fun x : ℝ ↦ ‖φ x‖ₑ * ENNReal.ofReal (heatAtom sz.1 x sz.2))
          volume :=
        hφ.aestronglyMeasurable.eNorm.mul
          (measurable_heatAtom_ofReal measurable_const measurable_id
            measurable_const).aemeasurable
      rw [lintegral_prod_mul hm1 hm1, sq]
    have h_in_z : AEMeasurable (fun sz : ℝ × ℝ ↦ ENNReal.ofReal (heatWeight H sz.1) *
        (∫⁻ x : ℝ, ‖φ x‖ₑ * ENNReal.ofReal (heatAtom sz.1 x sz.2)) ^ 2) (μ₀.prod volume) :=
      (ENNReal.continuous_ofReal.measurable.comp
        ((heatWeight_measurable H).comp measurable_fst)).aemeasurable.mul
        (aemeasurable_heatSq_prod hφ.aestronglyMeasurable μ₀)
    rw [h_inner_sz, lintegral_prod _ h_in_z]
    have h_pull : (fun s : ℝ ↦ ∫⁻ z : ℝ, ENNReal.ofReal (heatWeight H s) *
        (∫⁻ x : ℝ, ‖φ x‖ₑ * ENNReal.ofReal (heatAtom s x z)) ^ 2) =
        fun s ↦ ENNReal.ofReal (heatWeight H s) *
          ∫⁻ z : ℝ, (∫⁻ x : ℝ, ‖φ x‖ₑ * ENNReal.ofReal (heatAtom s x z)) ^ 2 := by
      ext s; exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    rw [h_pull, ← lintegral_self_fracKernel_eq hH.1 hH.2 hφ.aestronglyMeasurable]
    have h := hφ.integrable_abs_mul.2; rw [HasFiniteIntegral] at h
    simpa only [enorm_abs_mul_fracKernel hH.1] using h
  have hF_int : Integrable F ν := ⟨hF_meas, h_fin⟩
  have h_lhs : ∫ q, F q ∂ν = fracInner H φ φ := by
    rw [MeasureTheory.integral_prod_symm _ hF_int, fracInner_apply, Measure.volume_eq_prod]
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_prod_volume] with p hp
    have hF_fac : (fun sz : ℝ × ℝ ↦ F (sz, p)) = fun sz ↦
        (φ p.1 * φ p.2) * (heatWeight H sz.1 * (heatAtom sz.1 p.1 sz.2 *
          heatAtom sz.1 p.2 sz.2)) := by ext sz; dsimp only [F]; ring
    rw [hF_fac, integral_const_mul, integral_heatKernel_eq hH.1 hH.2 hp, mul_assoc]
  have h_rhs : 0 ≤ ∫ q, F q ∂ν := by
    rw [MeasureTheory.integral_prod _ hF_int]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hae_s] with sz hsz
    have h_fac : (fun p : ℝ × ℝ ↦ F (sz, p)) = fun p ↦
        heatWeight H sz.1 * ((φ p.1 * heatAtom sz.1 p.1 sz.2) *
          (φ p.2 * heatAtom sz.1 p.2 sz.2)) := rfl
    rw [h_fac, integral_const_mul,
      MeasureTheory.integral_prod_mul (fun x ↦ φ x * heatAtom sz.1 x sz.2)
        (fun y ↦ φ y * heatAtom sz.1 y sz.2), ← sq]
    exact mul_nonneg (heatWeight_nonneg hH.1 hH.2 hsz) (sq_nonneg _)
  linarith

/-! #### Pre-Hilbert space `FracPreSpace` and Hilbert space `FracSpace` -/

/-- Elements of the fractional white noise pre-Hilbert space `\mathcal{H}` for Hurst parameter
`H ∈ (1 / 2, 1)`. -/
@[ext]
structure FracPreSpace (H : Set.Ioo (1 / 2 : ℝ) 1) : Type where
  /-- Underlying measurable function `ℝ → ℝ` representing an element of `FracPreSpace H`. -/
  toFun : ℝ → ℝ
  /-- Proof that `toFun` satisfies the fractional energy integrability condition. -/
  mem : MemFracSpace H.1 toFun

instance instAddCommGroupFracPreSpace (H : Set.Ioo (1 / 2 : ℝ) 1) :
    AddCommGroup (FracPreSpace H) where
  add x y := ⟨x.toFun + y.toFun, x.mem.add H.2 y.mem⟩
  add_assoc _ _ _ := FracPreSpace.ext (add_assoc _ _ _)
  zero := ⟨0, MemFracSpace.zero H.1⟩
  zero_add _ := FracPreSpace.ext (zero_add _)
  add_zero _ := FracPreSpace.ext (add_zero _)
  nsmul n x := ⟨n • x.toFun,
    by rw [← Nat.cast_smul_eq_nsmul ℝ]; exact x.mem.smul (n : ℝ)⟩
  nsmul_zero _ := FracPreSpace.ext (zero_nsmul _)
  nsmul_succ _ _ := FracPreSpace.ext (succ_nsmul _ _)
  neg x := ⟨-x.toFun, x.mem.neg⟩
  sub x y := ⟨x.toFun - y.toFun, x.mem.sub H.2 y.mem⟩
  sub_eq_add_neg _ _ := FracPreSpace.ext (sub_eq_add_neg _ _)
  zsmul n x := ⟨n • x.toFun,
    by rw [← Int.cast_smul_eq_zsmul ℝ]; exact x.mem.smul (n : ℝ)⟩
  zsmul_zero' _ := FracPreSpace.ext (zero_zsmul _)
  zsmul_succ' n x := FracPreSpace.ext (SubNegMonoid.zsmul_succ' n x.toFun)
  zsmul_neg' n x := FracPreSpace.ext (SubNegMonoid.zsmul_neg' n x.toFun)
  neg_add_cancel _ := FracPreSpace.ext (neg_add_cancel _)
  add_comm _ _ := FracPreSpace.ext (add_comm _ _)

instance instModuleFracPreSpace (H : Set.Ioo (1 / 2 : ℝ) 1) :
    Module ℝ (FracPreSpace H) where
  smul c x := ⟨c • x.toFun, x.mem.smul c⟩
  one_smul _ := FracPreSpace.ext (one_smul _ _)
  mul_smul _ _ _ := FracPreSpace.ext (mul_smul _ _ _)
  smul_zero _ := FracPreSpace.ext (smul_zero _)
  smul_add _ _ _ := FracPreSpace.ext (smul_add _ _ _)
  add_smul _ _ _ := FracPreSpace.ext (add_smul _ _ _)
  zero_smul _ := FracPreSpace.ext (zero_smul _ _)

instance instPreInnerProductCoreFracPreSpace (H : Set.Ioo (1 / 2 : ℝ) 1) :
    PreInnerProductSpace.Core ℝ (FracPreSpace H) where
  inner φ₁ φ₂ := fracInner H.1 φ₁.toFun φ₂.toFun
  conj_inner_symm φ₁ φ₂ := by
    simp only [conj_trivial]; exact fracInner_symm H.1 φ₂.toFun φ₁.toFun
  re_inner_nonneg φ := by
    simpa only [RCLike.re_to_real] using fracInner_self_nonneg H.2 φ.mem
  add_left φ₁ φ₂ φ₃ := by
    change fracInner H.1 (φ₁.toFun + φ₂.toFun) φ₃.toFun = _
    exact fracInner_add_left H.2 φ₁.mem φ₂.mem φ₃.mem
  smul_left φ₁ φ₂ r := by
    simp only [conj_trivial]
    change fracInner H.1 (r • φ₁.toFun) φ₂.toFun = _
    exact fracInner_smul_left H.1 r φ₁.toFun φ₂.toFun

instance instSeminormedAddCommGroupFracPreSpace (H : Set.Ioo (1 / 2 : ℝ) 1) :
    SeminormedAddCommGroup (FracPreSpace H) :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℝ (FracPreSpace H) _ _ _
    (instPreInnerProductCoreFracPreSpace H)

instance instInnerProductSpaceFracPreSpace (H : Set.Ioo (1 / 2 : ℝ) 1) :
    InnerProductSpace ℝ (FracPreSpace H) :=
  InnerProductSpace.ofCore (instPreInnerProductCoreFracPreSpace H)

/-- The fractional Gaussian white noise inner product space `\mathcal{H}` for Hurst parameter
`H ∈ (1 / 2, 1)`, constructed as the separation quotient of `FracPreSpace H`. -/
abbrev FracSpace (H : Set.Ioo (1 / 2 : ℝ) 1) : Type :=
  SeparationQuotient (FracPreSpace H)

/-- Canonical quotient map sending `φ : ℝ → ℝ` with `MemFracSpace H.1 φ` to `FracSpace H`. -/
def toFracSpace (H : Set.Ioo (1 / 2 : ℝ) 1) (φ : ℝ → ℝ) (hφ : MemFracSpace H.1 φ) :
    FracSpace H :=
  SeparationQuotient.mk ⟨φ, hφ⟩

/-- Definitional expansion of `toFracSpace`. -/
theorem toFracSpace_def (H : Set.Ioo (1 / 2 : ℝ) 1) (φ : ℝ → ℝ) (hφ : MemFracSpace H.1 φ) :
    toFracSpace H φ hφ = SeparationQuotient.mk ⟨φ, hφ⟩ := by rfl

@[simp]
theorem toFracSpace_zero (H : Set.Ioo (1 / 2 : ℝ) 1) {h0 : MemFracSpace H.1 (0 : ℝ → ℝ)} :
    toFracSpace H 0 h0 = 0 := by
  rw [toFracSpace_def]; exact SeparationQuotient.mk_zero

theorem toFracSpace_add (H : Set.Ioo (1 / 2 : ℝ) 1) {φ₁ φ₂ : ℝ → ℝ}
    (h₁ : MemFracSpace H.1 φ₁) (h₂ : MemFracSpace H.1 φ₂)
    (h₁₂ : MemFracSpace H.1 (φ₁ + φ₂) := h₁.add H.2 h₂) :
    toFracSpace H (φ₁ + φ₂) h₁₂ = toFracSpace H φ₁ h₁ + toFracSpace H φ₂ h₂ := by
  simp only [toFracSpace_def, ← SeparationQuotient.mk_add]; rfl

theorem toFracSpace_neg (H : Set.Ioo (1 / 2 : ℝ) 1) {φ : ℝ → ℝ}
    (hφ : MemFracSpace H.1 φ) (hn : MemFracSpace H.1 (-φ) := hφ.neg) :
    toFracSpace H (-φ) hn = -toFracSpace H φ hφ := by
  simp only [toFracSpace_def, ← SeparationQuotient.mk_neg]; rfl

theorem toFracSpace_sub (H : Set.Ioo (1 / 2 : ℝ) 1) {φ₁ φ₂ : ℝ → ℝ}
    (h₁ : MemFracSpace H.1 φ₁) (h₂ : MemFracSpace H.1 φ₂)
    (h₁₂ : MemFracSpace H.1 (φ₁ - φ₂) := h₁.sub H.2 h₂) :
    toFracSpace H (φ₁ - φ₂) h₁₂ = toFracSpace H φ₁ h₁ - toFracSpace H φ₂ h₂ := by
  simp only [toFracSpace_def, ← SeparationQuotient.mk_sub]; rfl

theorem toFracSpace_smul (H : Set.Ioo (1 / 2 : ℝ) 1) (c : ℝ) {φ : ℝ → ℝ}
    (hφ : MemFracSpace H.1 φ) (hc : MemFracSpace H.1 (c • φ) := hφ.smul c) :
    toFracSpace H (c • φ) hc = c • toFracSpace H φ hφ := by
  simp only [toFracSpace_def, ← SeparationQuotient.mk_smul]; rfl

theorem inner_toFracSpace (H : Set.Ioo (1 / 2 : ℝ) 1) {φ₁ φ₂ : ℝ → ℝ}
    (h₁ : MemFracSpace H.1 φ₁) (h₂ : MemFracSpace H.1 φ₂) :
    ⟪toFracSpace H φ₁ h₁, toFracSpace H φ₂ h₂⟫ =
      ∫ p : ℝ × ℝ, φ₁ p.1 * φ₂ p.2 * fracKernel H.1 p.1 p.2 := by
  rw [toFracSpace_def, toFracSpace_def, SeparationQuotient.inner_mk_mk]
  exact fracInner_apply H.1 φ₁ φ₂

theorem norm_sq_toFracSpace (H : Set.Ioo (1 / 2 : ℝ) 1) {φ : ℝ → ℝ} (hφ : MemFracSpace H.1 φ) :
    ‖toFracSpace H φ hφ‖ ^ 2 = ∫ p : ℝ × ℝ, φ p.1 * φ p.2 * fracKernel H.1 p.1 p.2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toFracSpace]

theorem toFracSpace_congr_ae (H : Set.Ioo (1 / 2 : ℝ) 1) {φ₁ φ₂ : ℝ → ℝ}
    (h₁ : MemFracSpace H.1 φ₁) (h₂ : MemFracSpace H.1 φ₂) (h : φ₁ =ᵐ[volume] φ₂) :
    toFracSpace H φ₁ h₁ = toFracSpace H φ₂ h₂ := by
  rw [← sub_eq_zero, ← toFracSpace_sub H h₁ h₂, ← norm_eq_zero, ← sq_eq_zero_iff,
    norm_sq_toFracSpace, Measure.volume_eq_prod]
  have hzero : (fun p : ℝ × ℝ ↦ (φ₁ - φ₂) p.1 * (φ₁ - φ₂) p.2 * fracKernel H.1 p.1 p.2) =ᵐ[
      volume.prod volume] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
      Measure.quasiMeasurePreserving_snd.ae h] with p hp1 hp2
    simp [hp1, hp2]
  rw [integral_congr_ae hzero, integral_zero]

theorem exists_rep_fracSpace (H : Set.Ioo (1 / 2 : ℝ) 1) (v : FracSpace H) :
    ∃ (φ : ℝ → ℝ) (hφ : MemFracSpace H.1 φ), toFracSpace H φ hφ = v := by
  obtain ⟨⟨φ, hφ⟩, rfl⟩ := SeparationQuotient.surjective_mk v; exact ⟨φ, hφ, rfl⟩

end KernelAndSpace

/-! ### 2. Hardy–Littlewood–Sobolev Embedding `L^{1/H}(ℝ) ↪ ℋ` -/

section HLSEmbedding

/-- **Hardy–Littlewood–Sobolev embedding** (`tricomiARXIV.tex:611`): for `H ∈ (1 / 2, 1)`, there
exists a constant `C > 0` depending only on `H` such that `L^{1/H}(ℝ)` embeds continuously into
`FracSpace H`. -/
theorem exists_hls_bound_fracSpace (H : Set.Ioo (1 / 2 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ φ : ℝ → ℝ, MemLp φ (ENNReal.ofReal (1 / H.1)) volume →
      ∃ hφ : MemFracSpace H.1 φ,
        ‖toFracSpace H φ hφ‖ ≤ C * (eLpNorm φ (ENNReal.ofReal (1 / H.1)) volume).toReal := by
  have hH1 : 1 / 2 < H.1 := H.2.1; have hH2 : H.1 < 1 := H.2.2
  have hH_pos : 0 < H.1 := by linarith
  have h1H_pos : 0 < 1 - H.1 := by linarith
  let α : ℝ := 2 * H.1 - 1
  have hα : 0 < α := by dsimp [α]; linarith
  let p : ℝ≥0 := (1 / H.1).toNNReal
  let q : ℝ≥0 := (1 / (1 - H.1)).toNNReal
  have hp_val : (p : ℝ) = 1 / H.1 := Real.coe_toNNReal (1 / H.1) (by positivity)
  have hq_val : (q : ℝ) = 1 / (1 - H.1) := Real.coe_toNNReal (1 / (1 - H.1)) (by positivity)
  have hp_gt : 1 < p := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one, hp_val, one_lt_div hH_pos]; exact hH2
  have hq_gt : 1 < q := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one, hq_val, one_lt_div h1H_pos]; linarith
  have hp_ne : p ≠ 0 := (zero_lt_one.trans hp_gt).ne'
  have hq_ne : q ≠ 0 := (zero_lt_one.trans hq_gt).ne'
  have hp_coe : (p : ℝ≥0∞) = ENNReal.ofReal (1 / H.1) := by
    rw [← ENNReal.ofReal_coe_nnreal, hp_val]
  have hpq_hls : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - α / Module.finrank ℝ ℝ := by
    rw [hp_val, hq_val, Module.finrank_self]; dsimp [α]; field_simp; ring
  have hconj : (p : ℝ).HolderConjugate (q : ℝ) := by
    refine Real.holderConjugate_iff.mpr ⟨by exact_mod_cast hp_gt, ?_⟩
    rw [hp_val, hq_val]; field_simp; ring
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_eLpNorm_rieszPotential_le (F := ℝ) (volume : Measure ℝ)
    hα hp_gt hpq_hls
  let c : ℝ := H.1 * (2 * H.1 - 1)
  have hc_pos : 0 < c := mul_pos hH_pos (by linarith)
  let C : ℝ := Real.sqrt (c * (C₀ : ℝ) + 1)
  have hC_pos : 0 < C := Real.sqrt_pos.mpr (by positivity)
  refine ⟨C, hC_pos, fun φ hLp ↦ ?_⟩
  have hf : AEStronglyMeasurable φ volume := hLp.aestronglyMeasurable
  have hpt (x y : ℝ) :
      ‖|φ x| * |φ y| * fracKernel H.1 x y‖ₑ ≤
        ENNReal.ofReal c * (‖φ x‖ₑ * (‖x - y‖ₑ ^ (α - Module.finrank ℝ ℝ) * ‖φ y‖ₑ)) := by
    rw [enorm_abs_mul_fracKernel hH1 φ φ (x, y), fracKernel_apply, ENNReal.ofReal_mul hc_pos.le,
      show α - Module.finrank ℝ ℝ = 2 * H.1 - 2 by rw [Module.finrank_self]; dsimp [α]; ring]
    have hker : ENNReal.ofReal (|x - y| ^ (2 * H.1 - 2)) ≤ ‖x - y‖ₑ ^ (2 * H.1 - 2) := by
      rcases eq_or_ne x y with rfl | hxy
      · simp [Real.zero_rpow (by linarith : (2 * H.1 - 2 : ℝ) ≠ 0)]
      · rw [Real.eNorm_eq_ofReal_abs,
          ENNReal.ofReal_rpow_of_pos (abs_pos.mpr (sub_ne_zero.mpr hxy))]
    calc (‖φ x‖ₑ * ‖φ y‖ₑ) * (ENNReal.ofReal c * ENNReal.ofReal (|x - y| ^ (2 * H.1 - 2)))
        ≤ (‖φ x‖ₑ * ‖φ y‖ₑ) * (ENNReal.ofReal c * ‖x - y‖ₑ ^ (2 * H.1 - 2)) := by gcongr
      _ = ENNReal.ofReal c * (‖φ x‖ₑ * (‖x - y‖ₑ ^ (2 * H.1 - 2) * ‖φ y‖ₑ)) := by ring
  have hm_prod : AEStronglyMeasurable (fun r : ℝ × ℝ ↦ |φ r.1| * |φ r.2| * fracKernel H.1 r.1 r.2)
      (volume.prod volume) :=
    (((continuous_abs.comp_aestronglyMeasurable hf).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).mul
      ((continuous_abs.comp_aestronglyMeasurable hf).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)).mul (fracKernel_measurable H.1).aestronglyMeasurable
  have hl_bound :
      ∫⁻ r : ℝ × ℝ, ‖|φ r.1| * |φ r.2| * fracKernel H.1 r.1 r.2‖ₑ ∂(volume.prod volume) ≤
        ENNReal.ofReal c * (C₀ : ℝ≥0∞) * (eLpNorm φ p volume) ^ 2 := by
    have h1 : ∫⁻ r : ℝ × ℝ, ‖|φ r.1| * |φ r.2| * fracKernel H.1 r.1 r.2‖ₑ
        ∂(volume.prod volume) ≤
        ∫⁻ x : ℝ, ENNReal.ofReal c * (‖φ x‖ₑ * TauCeti.rieszPotential volume α φ x) := by
      rw [lintegral_prod _ hm_prod.eNorm]
      refine lintegral_mono fun x ↦ ?_; dsimp only
      rw [TauCeti.rieszPotential_def, ← lintegral_const_mul' _ _ eNorm_ne_top,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono fun y ↦ (hpt x y).trans_eq (by ring)
    have h_riesz_ae : AEMeasurable (TauCeti.rieszPotential volume α φ) volume :=
      TauCeti.aemeasurable_rieszPotential hf.eNorm
    have h3 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hf.eNorm h_riesz_ae
    have h4 : (∫⁻ x : ℝ, ‖φ x‖ₑ ^ (p : ℝ)) ^ (1 / (p : ℝ)) = eLpNorm φ p volume :=
      (eLpNorm_nnreal_eq_lintegral hp_ne hf).symm
    have h5 : (∫⁻ x : ℝ, (TauCeti.rieszPotential volume α φ x) ^ (q : ℝ)) ^ (1 / (q : ℝ)) =
        eLpNorm (TauCeti.rieszPotential volume α φ) q volume := by
      rw [eLpNorm_nnreal_eq_lintegral hq_ne h_riesz_ae.aestronglyMeasurable]
      simp only [eNorm_eq_self]
    dsimp only [Pi.mul_apply] at h3; rw [h4, h5] at h3
    calc ∫⁻ r : ℝ × ℝ, ‖|φ r.1| * |φ r.2| * fracKernel H.1 r.1 r.2‖ₑ ∂(volume.prod volume)
        ≤ ENNReal.ofReal c * ∫⁻ x : ℝ, (‖φ x‖ₑ * TauCeti.rieszPotential volume α φ x) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; exact h1
      _ ≤ ENNReal.ofReal c * (eLpNorm φ p volume *
            eLpNorm (TauCeti.rieszPotential volume α φ) q volume) := by gcongr
      _ ≤ ENNReal.ofReal c * (eLpNorm φ p volume * ((C₀ : ℝ≥0∞) * eLpNorm φ p volume)) := by
          have := hC₀ φ; gcongr
      _ = ENNReal.ofReal c * (C₀ : ℝ≥0∞) * (eLpNorm φ p volume) ^ 2 := by rw [sq]; ring
  have hfin : HasFiniteIntegral (fun r : ℝ × ℝ ↦ |φ r.1| * |φ r.2| * fracKernel H.1 r.1 r.2)
      (volume.prod volume) := by
    rw [HasFiniteIntegral]
    exact hl_bound.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ENNReal.coe_lt_top) (ENNReal.pow_lt_top (by rw [hp_coe]; exact hLp.eLpNorm_lt_top)))
  have hmem : MemFracSpace H.1 φ := ⟨hf, ⟨hm_prod, hfin⟩⟩
  refine ⟨hmem, ?_⟩
  have h_nn : ∀ᵐ r : ℝ × ℝ ∂(volume.prod volume),
      0 ≤ |φ r.1| * |φ r.2| * fracKernel H.1 r.1 r.2 :=
    Filter.Eventually.of_forall fun r ↦ mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (fracKernel_nonneg hH1 r.1 r.2)
  have h_c0_le : ∫ r : ℝ × ℝ, |φ r.1| * |φ r.2| * fracKernel H.1 r.1 r.2 ≤
      c * (C₀ : ℝ) * (eLpNorm φ (ENNReal.ofReal (1 / H.1)) volume).toReal ^ 2 := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), Measure.volume_eq_prod,
      ofReal_integral_eq_lintegral_ofReal hmem.integrable_abs_mul h_nn]
    have h_en_eq : (∫⁻ r : ℝ × ℝ, ENNReal.ofReal (|φ r.1| * |φ r.2| * fracKernel H.1 r.1 r.2)
        ∂(volume.prod volume)) =
        ∫⁻ r : ℝ × ℝ, ‖|φ r.1| * |φ r.2| * fracKernel H.1 r.1 r.2‖ₑ ∂(volume.prod volume) := by
      refine lintegral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_); dsimp only
      have hnr := mul_nonneg (mul_nonneg (abs_nonneg (φ r.1)) (abs_nonneg (φ r.2)))
        (fracKernel_nonneg hH1 r.1 r.2)
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnr]
    have h_rhs_eq : ENNReal.ofReal (c * (C₀ : ℝ) *
        (eLpNorm φ (ENNReal.ofReal (1 / H.1)) volume).toReal ^ 2) =
        ENNReal.ofReal c * (C₀ : ℝ≥0∞) * (eLpNorm φ p volume) ^ 2 := by
      rw [ENNReal.ofReal_mul (mul_nonneg hc_pos.le C₀.coe_nonneg),
        ENNReal.ofReal_mul hc_pos.le, ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_pow ENNReal.toReal_nonneg, hp_coe,
        ENNReal.ofReal_toReal hLp.eLpNorm_ne_top]
    rw [h_en_eq, h_rhs_eq]; exact hl_bound
  have hnorm_sq : ‖toFracSpace H φ hmem‖ ^ 2 ≤
      (C * (eLpNorm φ (ENNReal.ofReal (1 / H.1)) volume).toReal) ^ 2 := by
    rw [norm_sq_toFracSpace]
    have h_mono : ∫ r : ℝ × ℝ, φ r.1 * φ r.2 * fracKernel H.1 r.1 r.2 ≤
        ∫ r : ℝ × ℝ, |φ r.1| * |φ r.2| * fracKernel H.1 r.1 r.2 := by
      rw [Measure.volume_eq_prod]
      refine integral_mono (hmem.integrable_mul_kernel H.2 hmem) hmem.integrable_abs_mul
        fun r ↦ ?_
      calc φ r.1 * φ r.2 * fracKernel H.1 r.1 r.2
          ≤ |φ r.1 * φ r.2| * fracKernel H.1 r.1 r.2 :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (fracKernel_nonneg hH1 r.1 r.2)
        _ = |φ r.1| * |φ r.2| * fracKernel H.1 r.1 r.2 := by rw [abs_mul]
    have hC_sq : c * (C₀ : ℝ) ≤ C ^ 2 := by
      dsimp only [C]; rw [Real.sq_sqrt (by positivity)]; linarith
    exact h_mono.trans ((h_c0_le.trans (mul_le_mul_of_nonneg_right hC_sq (sq_nonneg _))).trans_eq
      (by ring))
  exact nonneg_le_nonneg_of_sq_le_sq
    (mul_nonneg hC_pos.le ENNReal.toReal_nonneg) (by simpa only [sq] using hnorm_sq)

/-- Chosen positive constant in the Hardy–Littlewood–Sobolev embedding
`L^{1/H}(ℝ) ↪ FracSpace H`. -/
def hlsConst (H : Set.Ioo (1 / 2 : ℝ) 1) : ℝ :=
  (exists_hls_bound_fracSpace H).choose

/-- Definitional expansion of `hlsConst`. -/
theorem hlsConst_def (H : Set.Ioo (1 / 2 : ℝ) 1) :
    hlsConst H = (exists_hls_bound_fracSpace H).choose := by rfl

theorem hlsConst_pos (H : Set.Ioo (1 / 2 : ℝ) 1) : 0 < hlsConst H :=
  (exists_hls_bound_fracSpace H).choose_spec.1

/-- Membership in `MemFracSpace H.1` for every function in `L^{1/H}(ℝ)`. -/
theorem memFracSpace_of_memLp (H : Set.Ioo (1 / 2 : ℝ) 1) {φ : ℝ → ℝ}
    (hLp : MemLp φ (ENNReal.ofReal (1 / H.1)) volume) :
    MemFracSpace H.1 φ :=
  ((exists_hls_bound_fracSpace H).choose_spec.2 φ hLp).choose

/-- Norm bound for the Hardy–Littlewood–Sobolev embedding `L^{1/H}(ℝ) ↪ FracSpace H`. -/
theorem norm_toFracSpace_le_of_memLp (H : Set.Ioo (1 / 2 : ℝ) 1) {φ : ℝ → ℝ}
    (hLp : MemLp φ (ENNReal.ofReal (1 / H.1)) volume)
    (hφ : MemFracSpace H.1 φ := memFracSpace_of_memLp H hLp) :
    ‖toFracSpace H φ hφ‖ ≤
      hlsConst H * (eLpNorm φ (ENNReal.ofReal (1 / H.1)) volume).toReal :=
  ((exists_hls_bound_fracSpace H).choose_spec.2 φ hLp).choose_spec

end HLSEmbedding

/-! ### 3. Indicators and Fractional Brownian Motion Covariance -/

section IndicatorsAndFBM

/-- Every closed interval indicator `1_{[a, b]}` belongs to `MemFracSpace H.1`. -/
theorem memFracSpace_indicator_Icc (H : Set.Ioo (1 / 2 : ℝ) 1) (a b : ℝ) :
    MemFracSpace H.1 (Set.indicator (Set.Icc a b) (fun _ ↦ (1 : ℝ))) :=
  memFracSpace_of_memLp H (memLp_indicator_const _ measurableSet_Icc.nullMeasurableSet 1
    (Or.inr measure_Icc_lt_top.ne))

/-- Every half-open interval indicator `1_{(a, b]}` belongs to `MemFracSpace H.1`. -/
theorem memFracSpace_indicator_Ioc (H : Set.Ioo (1 / 2 : ℝ) 1) (a b : ℝ) :
    MemFracSpace H.1 (Set.indicator (Set.Ioc a b) (fun _ ↦ (1 : ℝ))) :=
  memFracSpace_of_memLp H (memLp_indicator_const _ measurableSet_Ioc.nullMeasurableSet 1
    (Or.inr measure_Ioc_lt_top.ne))

/-- Signed indicator `1_{[0, x]}` in `FracSpace H`: `1_{(0, x]}` for `0 ≤ x` and `-1_{(x, 0]}`
for `x < 0` (`tricomiARXIV.tex:522`). -/
def fracIndicator (H : Set.Ioo (1 / 2 : ℝ) 1) (x : ℝ) : FracSpace H :=
  if 0 ≤ x then
    toFracSpace H (Set.indicator (Set.Ioc 0 x) (fun _ ↦ (1 : ℝ)))
      (memFracSpace_indicator_Ioc H 0 x)
  else
    -toFracSpace H (Set.indicator (Set.Ioc x 0) (fun _ ↦ (1 : ℝ)))
      (memFracSpace_indicator_Ioc H x 0)

/-- Definitional expansion of `fracIndicator`. -/
theorem fracIndicator_def (H : Set.Ioo (1 / 2 : ℝ) 1) (x : ℝ) :
    fracIndicator H x =
      if 0 ≤ x then
        toFracSpace H (Set.indicator (Set.Ioc 0 x) (fun _ ↦ (1 : ℝ)))
          (memFracSpace_indicator_Ioc H 0 x)
      else
        -toFracSpace H (Set.indicator (Set.Ioc x 0) (fun _ ↦ (1 : ℝ)))
          (memFracSpace_indicator_Ioc H x 0) := by rfl

@[simp]
theorem fracIndicator_zero (H : Set.Ioo (1 / 2 : ℝ) 1) : fracIndicator H 0 = 0 := by
  simp only [fracIndicator_def, le_refl, ↓reduceIte, Set.Ioc_self, Set.indicator_empty]
  exact (toFracSpace_congr_ae H _ (MemFracSpace.zero H.1) (.of_forall fun _ ↦ rfl)).trans
    (toFracSpace_zero H)

theorem fracIndicator_of_nonneg (H : Set.Ioo (1 / 2 : ℝ) 1) {x : ℝ} (hx : 0 ≤ x) :
    fracIndicator H x =
      toFracSpace H (Set.indicator (Set.Ioc 0 x) (fun _ ↦ (1 : ℝ)))
        (memFracSpace_indicator_Ioc H 0 x) := by simp [fracIndicator_def, hx]

theorem fracIndicator_of_neg (H : Set.Ioo (1 / 2 : ℝ) 1) {x : ℝ} (hx : x < 0) :
    fracIndicator H x =
      -toFracSpace H (Set.indicator (Set.Ioc x 0) (fun _ ↦ (1 : ℝ)))
        (memFracSpace_indicator_Ioc H x 0) := by simp [fracIndicator_def, not_le.mpr hx]

private lemma setIntegral_prod_symm_Ioo {a b : ℝ} {A : Set ℝ} (hA : MeasurableSet A)
    (hsub1 : Set.Ioo a b ⊆ A) (hsub2 : A ⊆ Set.Ioc a b) {g : ℝ × ℝ → ℝ}
    (hg : IntegrableOn g (A ×ˢ A) (volume.prod volume))
    (hsym : ∀ x y, g (x, y) = g (y, x)) :
    ∫ p in A ×ˢ A, g p ∂(volume.prod volume) =
      2 * ∫ x in A, ∫ y in Set.Ioo a x, g (x, y) := by
  let S : Set (ℝ × ℝ) := A ×ˢ A
  let SL : Set (ℝ × ℝ) := S ∩ {p : ℝ × ℝ | p.2 < p.1}
  let SU : Set (ℝ × ℝ) := S ∩ {p : ℝ × ℝ | p.1 < p.2}
  have hSL_m : MeasurableSet SL :=
    (hA.prod hA).inter (measurableSet_lt measurable_snd measurable_fst)
  have hSU_m : MeasurableSet SU :=
    (hA.prod hA).inter (measurableSet_lt measurable_fst measurable_snd)
  have h_ae_diag : (S : Set (ℝ × ℝ)) =ᵐ[volume.prod volume] (SL ∪ SU : Set (ℝ × ℝ)) := by
    filter_upwards [ae_ne_prod_volume] with p hp
    rcases lt_or_gt_of_ne hp with hlt | hlt
    · exact ⟨fun h ↦ Or.inr ⟨h, hlt⟩, fun h ↦ h.elim And.left And.left⟩
    · exact ⟨fun h ↦ Or.inl ⟨h, hlt⟩, fun h ↦ h.elim And.left And.left⟩
  have h_disj : Disjoint SL SU :=
    Set.disjoint_left.mpr fun ⟨x, y⟩ ⟨_, h1⟩ ⟨_, h2⟩ ↦
      lt_asymm (show y < x from h1) (show x < y from h2)
  have h_swap : ∫ p in SU, g p ∂(volume.prod volume) =
      ∫ p in SL, g p ∂(volume.prod volume) := by
    rw [← MeasureTheory.integral_indicator hSU_m, ← MeasureTheory.integral_prod_swap]
    have heq : (fun p : ℝ × ℝ ↦ SU.indicator g (Prod.swap p)) = SL.indicator g := by
      ext ⟨x, y⟩
      by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> by_cases hxy : y < x <;>
        simp [SL, SU, S, hx, hy, hxy, hsym x y]
    rw [heq, MeasureTheory.integral_indicator hSL_m]
  have h_ind_eq : SL.indicator g = fun p : ℝ × ℝ ↦
      A.indicator (fun x ↦ (Set.Ioo a x).indicator (fun y ↦ g (x, y)) p.2) p.1 := by
    ext ⟨x, y⟩
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ Set.Ioo a x
    · have hyA : y ∈ A := hsub1 ⟨hy.1, hy.2.trans_le (hsub2 hx).2⟩
      simp [SL, S, hx, hy, hyA, hy.2]
    · by_cases hyA : y ∈ A <;> by_cases hyx : y < x
      · exact False.elim (hy ⟨(hsub2 hyA).1, hyx⟩)
      all_goals simp [SL, S, hx, hy, hyA, hyx]
    · by_cases hyA : y ∈ A <;> simp [SL, S, hx]
    · simp [SL, S, hx]
  have h_int : Integrable (fun p : ℝ × ℝ ↦
      A.indicator (fun x ↦ (Set.Ioo a x).indicator (fun y ↦ g (x, y)) p.2) p.1)
      (volume.prod volume) := by
    rw [← h_ind_eq]; exact (hg.mono_set Set.inter_subset_left).integrable_indicator hSL_m
  rw [MeasureTheory.setIntegral_congr_set h_ae_diag,
    setIntegral_union h_disj hSU_m (hg.mono_set Set.inter_subset_left)
      (hg.mono_set Set.inter_subset_left), h_swap, ← two_mul,
    ← MeasureTheory.integral_indicator hSL_m, h_ind_eq, MeasureTheory.integral_prod _ h_int]
  congr 1; rw [← MeasureTheory.integral_indicator hA]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ A
  · simp [Set.indicator_of_mem hx, MeasureTheory.integral_indicator measurableSet_Ioo]
  · simp [Set.indicator_of_notMem hx]

private lemma norm_sq_indicator_Ioc (H : Set.Ioo (1 / 2 : ℝ) 1) {a b : ℝ} (hab : a ≤ b) :
    ‖toFracSpace H (Set.indicator (Set.Ioc a b) (fun _ ↦ (1 : ℝ)))
        (memFracSpace_indicator_Ioc H a b)‖ ^ 2 = (b - a) ^ (2 * H.1) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [norm_sq_toFracSpace]
    simp [Real.zero_rpow (by linarith [H.2.1] : 2 * H.1 ≠ 0)]
  rw [norm_sq_toFracSpace, Measure.volume_eq_prod]
  let S : Set (ℝ × ℝ) := Set.Ioc a b ×ˢ Set.Ioc a b
  have hS_m : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Ioc
  have hmem := memFracSpace_indicator_Ioc H a b
  have hf_eq : (fun p : ℝ × ℝ ↦ (Set.Ioc a b).indicator (fun _ ↦ (1 : ℝ)) p.1 *
      (Set.Ioc a b).indicator (fun _ ↦ (1 : ℝ)) p.2 * fracKernel H.1 p.1 p.2) =
      S.indicator (fun p ↦ fracKernel H.1 p.1 p.2) := by
    ext ⟨x, y⟩; by_cases hx : x ∈ Set.Ioc a b <;> by_cases hy : y ∈ Set.Ioc a b <;>
      simp [S, hx, hy]
  have hS_int : IntegrableOn (fun p : ℝ × ℝ ↦ fracKernel H.1 p.1 p.2) S (volume.prod volume) := by
    rw [← integrable_indicator_iff hS_m, ← hf_eq]; exact hmem.integrable_mul_kernel H.2 hmem
  rw [hf_eq, MeasureTheory.integral_indicator hS_m,
    setIntegral_prod_symm_Ioo measurableSet_Ioc Set.Ioo_subset_Ioc_self Subset.rfl hS_int
      (fracKernel_symm H.1)]
  have h_in (x : ℝ) (hx : x ∈ Set.Ioc a b) :
      ∫ y in Set.Ioo a x, fracKernel H.1 x y = H.1 * (x - a) ^ (2 * H.1 - 1) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.1.le]
    have h_in_y : ∫ y in a..x, fracKernel H.1 x y =
        H.1 * (2 * H.1 - 1) * ∫ y in a..x, (x - y) ^ (2 * H.1 - 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le hx.1.le] at hy
      rw [fracKernel_apply, abs_of_nonneg (sub_nonneg.mpr hy.2)]
    have h_rpow_y : ∫ y in a..x, (x - y) ^ (2 * H.1 - 2) =
        (x - a) ^ (2 * H.1 - 1) / (2 * H.1 - 1) := by
      have hsub := intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (2 * H.1 - 2)) x
        (a := a) (b := x)
      rw [sub_self] at hsub
      rw [hsub, integral_rpow (Or.inl (by linarith [H.2.1])),
        Real.zero_rpow (by linarith [H.2.1] : (2 * H.1 - 2 + 1 : ℝ) ≠ 0), sub_zero,
        show 2 * H.1 - 2 + 1 = 2 * H.1 - 1 by ring]
    have hne : 2 * H.1 - 1 ≠ 0 := by linarith [H.2.1]
    have heq : H.1 * (2 * H.1 - 1) * ((x - a) ^ (2 * H.1 - 1) / (2 * H.1 - 1)) =
        (H.1 * (x - a) ^ (2 * H.1 - 1)) * ((2 * H.1 - 1) / (2 * H.1 - 1)) := by ring
    rw [h_in_y, h_rpow_y, heq, div_self hne, mul_one]
  rw [setIntegral_congr_fun measurableSet_Ioc h_in, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_const_mul]
  have hs := intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ (2 * H.1 - 1)) a
    (a := a) (b := b)
  rw [sub_self, integral_rpow (Or.inl (by linarith [H.2.1])),
    Real.zero_rpow (by linarith [H.2.1] : (2 * H.1 - 1 + 1 : ℝ) ≠ 0), sub_zero,
    show 2 * H.1 - 1 + 1 = 2 * H.1 by ring] at hs
  have hH0 : H.1 ≠ 0 := by linarith [H.2.1]
  rw [hs]; field_simp [hH0]

private lemma fracIndicator_sub_eq_of_le (H : Set.Ioo (1 / 2 : ℝ) 1) {x y : ℝ} (hyx : y ≤ x) :
    fracIndicator H x - fracIndicator H y =
      toFracSpace H (Set.indicator (Set.Ioc y x) (fun _ ↦ (1 : ℝ)))
        (memFracSpace_indicator_Ioc H y x) := by
  rcases le_or_gt 0 y with hy0 | hy0
  · rw [fracIndicator_of_nonneg H (hy0.trans hyx), fracIndicator_of_nonneg H hy0,
      ← toFracSpace_sub H (memFracSpace_indicator_Ioc H 0 x) (memFracSpace_indicator_Ioc H 0 y)]
    refine toFracSpace_congr_ae H _ _ (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [Pi.sub_apply]
    by_cases hzx : z ≤ x <;> by_cases hzy : z ≤ y <;> by_cases hz0 : 0 < z <;>
      simp [Set.indicator, Set.mem_Ioc, hz0, hzx, hzy]
    all_goals linarith
  · rcases le_or_gt 0 x with hx0 | hx0
    · rw [fracIndicator_of_nonneg H hx0, fracIndicator_of_neg H hy0, sub_neg_eq_add,
        ← toFracSpace_add H (memFracSpace_indicator_Ioc H 0 x)
          (memFracSpace_indicator_Ioc H y 0)]
      refine toFracSpace_congr_ae H _ _ ?_
      have hne0 : ∀ᵐ z : ℝ ∂volume, z ≠ 0 := ae_iff.mpr (by simp)
      filter_upwards [hne0] with z hz0
      dsimp only [Pi.add_apply]
      rcases lt_or_gt_of_ne hz0 with hz_neg | hz_pos
      · simp [Set.indicator, Set.mem_Ioc, hz_neg.not_gt, hz_neg.le, hz_neg.le.trans hx0]
      · simp [Set.indicator, Set.mem_Ioc, hz_pos, hz_pos.not_ge, hy0.trans hz_pos]
    · rw [fracIndicator_of_neg H hx0, fracIndicator_of_neg H hy0, neg_sub_neg,
        ← toFracSpace_sub H (memFracSpace_indicator_Ioc H y 0) (memFracSpace_indicator_Ioc H x 0)]
      refine toFracSpace_congr_ae H _ _ (Filter.Eventually.of_forall fun z ↦ ?_)
      dsimp only [Pi.sub_apply]
      by_cases hzx : x < z <;> by_cases hzy : y < z <;> by_cases hz0 : z ≤ 0 <;>
        simp [Set.indicator, Set.mem_Ioc, hz0, hzx, hzy]
      all_goals linarith

theorem norm_sq_fracIndicator_sub (H : Set.Ioo (1 / 2 : ℝ) 1) (x y : ℝ) :
    ‖fracIndicator H x - fracIndicator H y‖ ^ 2 = |x - y| ^ (2 * H.1) := by
  rcases le_total y x with hyx | hxy
  · rw [fracIndicator_sub_eq_of_le H hyx, norm_sq_indicator_Ioc H hyx,
      abs_of_nonneg (sub_nonneg.mpr hyx)]
  · rw [norm_sub_rev, fracIndicator_sub_eq_of_le H hxy, norm_sq_indicator_Ioc H hxy,
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]

theorem norm_sq_fracIndicator (H : Set.Ioo (1 / 2 : ℝ) 1) (x : ℝ) :
    ‖fracIndicator H x‖ ^ 2 = |x| ^ (2 * H.1) := by
  have h := norm_sq_fracIndicator_sub H x 0; simpa only [fracIndicator_zero, sub_zero] using h

/-- Covariance of fractional Brownian motion (`tricomiARXIV.tex:522–524`):
`⟪fracIndicator H x, fracIndicator H y⟫ = (|x|^(2H) + |y|^(2H) - |x - y|^(2H)) / 2`. -/
theorem inner_fracIndicator (H : Set.Ioo (1 / 2 : ℝ) 1) (x y : ℝ) :
    ⟪fracIndicator H x, fracIndicator H y⟫ =
      (|x| ^ (2 * H.1) + |y| ^ (2 * H.1) - |x - y| ^ (2 * H.1)) / 2 := by
  have hpol : ‖fracIndicator H x - fracIndicator H y‖ ^ 2 =
      ‖fracIndicator H x‖ ^ 2 - 2 * ⟪fracIndicator H x, fracIndicator H y⟫ +
        ‖fracIndicator H y‖ ^ 2 := norm_sub_sq_real _ _
  rw [norm_sq_fracIndicator_sub, norm_sq_fracIndicator, norm_sq_fracIndicator] at hpol; linarith

end IndicatorsAndFBM

/-! ### 4. Fractional Gaussian White Noise -/

section FractionalWhiteNoise

/-- A fractional Gaussian white noise with Hurst parameter `H ∈ (1 / 2, 1)` on `(Ω, P)` is an
isonormal Gaussian process indexed by `FracSpace H` (`tricomiARXIV.tex:508–519`). -/
def IsFractionalWhiteNoise {Ω : Type*} [MeasurableSpace Ω] (H : Set.Ioo (1 / 2 : ℝ) 1)
    (W_H : FracSpace H →ₗ[ℝ] (Ω → ℝ)) (P : Measure Ω) : Prop :=
  ProbabilityTheory.IsIsonormalProcess W_H P

/-- Definitional expansion of `IsFractionalWhiteNoise`. -/
theorem isFractionalWhiteNoise_def {Ω : Type*} [MeasurableSpace Ω] (H : Set.Ioo (1 / 2 : ℝ) 1)
    (W_H : FracSpace H →ₗ[ℝ] (Ω → ℝ)) (P : Measure Ω) :
    IsFractionalWhiteNoise H W_H P = ProbabilityTheory.IsIsonormalProcess W_H P := by rfl

/-- Equivalence characterization of `IsFractionalWhiteNoise`. -/
@[simp]
theorem isFractionalWhiteNoise_iff {Ω : Type*} [MeasurableSpace Ω]
    {H : Set.Ioo (1 / 2 : ℝ) 1} {W_H : FracSpace H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} :
    IsFractionalWhiteNoise H W_H P ↔ ProbabilityTheory.IsIsonormalProcess W_H P := by rfl

namespace IsFractionalWhiteNoise

variable {Ω : Type*} [MeasurableSpace Ω] {H : Set.Ioo (1 / 2 : ℝ) 1}
  {W_H : FracSpace H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}

theorem isIsonormalProcess (hW : IsFractionalWhiteNoise H W_H P) :
    ProbabilityTheory.IsIsonormalProcess W_H P := hW

theorem isProbabilityMeasure (hW : IsFractionalWhiteNoise H W_H P) :
    IsProbabilityMeasure P := hW.isIsonormalProcess.isProbabilityMeasure

theorem measurable (hW : IsFractionalWhiteNoise H W_H P) (h : FracSpace H) :
    Measurable (W_H h) := hW.isIsonormalProcess.measurable h

theorem memLp (hW : IsFractionalWhiteNoise H W_H P) (h : FracSpace H) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (W_H h) p P := hW.isIsonormalProcess.memLp h hp

theorem integrable (hW : IsFractionalWhiteNoise H W_H P) (h : FracSpace H) :
    Integrable (W_H h) P := hW.isIsonormalProcess.integrable h

theorem integral_eq_zero (hW : IsFractionalWhiteNoise H W_H P) (h : FracSpace H) :
    ∫ ω, W_H h ω ∂P = 0 := hW.isIsonormalProcess.integral_eq_zero h

theorem integral_sq (hW : IsFractionalWhiteNoise H W_H P) (h : FracSpace H) :
    ∫ ω, W_H h ω ^ 2 ∂P = ‖h‖ ^ 2 := hW.isIsonormalProcess.integral_sq h

theorem integral_mul (hW : IsFractionalWhiteNoise H W_H P) (h₁ h₂ : FracSpace H) :
    ∫ ω, W_H h₁ ω * W_H h₂ ω ∂P = ⟪h₁, h₂⟫ :=
  hW.isIsonormalProcess.integral_mul h₁ h₂

theorem isGaussianProcess {T : Type*} (hW : IsFractionalWhiteNoise H W_H P)
    (φ : T → FracSpace H) :
    ProbabilityTheory.IsGaussianProcess (fun t ω ↦ W_H (φ t) ω) P :=
  isGaussianProcess_of_isIsonormalProcess hW.isIsonormalProcess φ

end IsFractionalWhiteNoise

/-- Existence of a fractional Gaussian white noise for every Hurst parameter `H ∈ (1 / 2, 1)`. -/
theorem exists_isFractionalWhiteNoise (H : Set.Ioo (1 / 2 : ℝ) 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (W_H : FracSpace H →ₗ[ℝ] (Ω → ℝ)), IsFractionalWhiteNoise H W_H P :=
  exists_isIsonormalProcess (FracSpace H)

end FractionalWhiteNoise

/-! ### 5. Selberg-Type Finiteness for the Perturbed Tricomi Kernel -/

section SelbergFiniteness

/-- For every `H ∈ (1 / 2, 1)` and `(t, x) ∈ ℝ × ℝ`, the perturbed Tricomi kernel
`tricomiPerturbedKernel t x` belongs to `MemFracSpace H.1` (`tricomiARXIV.tex:607–611`). -/
theorem tricomiPerturbedKernel_memFracSpace (H : Set.Ioo (1 / 2 : ℝ) 1) (t x : ℝ) :
    MemFracSpace H.1 (tricomiPerturbedKernel t x) := by
  have hp1 : 1 ≤ 1 / H.1 := (one_le_div (by linarith [H.2.1])).mpr H.2.2.le
  have hp2 : 1 / H.1 < 2 := by rw [div_lt_iff₀ (by linarith [H.2.1])]; linarith [H.2.1]
  exact memFracSpace_of_memLp H (tricomiPerturbedKernel_memLp t x hp1 hp2)

/-- Integrability of the Selberg-type double integral for `tricomiPerturbedKernel`
(`tricomiARXIV.tex:608–611`). -/
theorem tricomiPerturbedKernel_doubleIntegral_integrable (H : Set.Ioo (1 / 2 : ℝ) 1)
    (t x : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦
        tricomiPerturbedKernel t x p.1 * tricomiPerturbedKernel t x p.2 *
          |p.1 - p.2| ^ (2 * H.1 - 2))
      (volume.prod volume) := by
  have hmem := tricomiPerturbedKernel_memFracSpace H t x
  have hne : H.1 * (2 * H.1 - 1) ≠ 0 :=
    (mul_pos (by linarith [H.2.1]) (by linarith [H.2.1])).ne'
  refine ((hmem.integrable_mul_kernel H.2 hmem).const_mul (H.1 * (2 * H.1 - 1))⁻¹).congr
    (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only; rw [fracKernel_apply]
  calc (H.1 * (2 * H.1 - 1))⁻¹ * (tricomiPerturbedKernel t x p.1 *
        tricomiPerturbedKernel t x p.2 * (H.1 * (2 * H.1 - 1) * |p.1 - p.2| ^ (2 * H.1 - 2)))
      = ((H.1 * (2 * H.1 - 1))⁻¹ * (H.1 * (2 * H.1 - 1))) *
          (tricomiPerturbedKernel t x p.1 * tricomiPerturbedKernel t x p.2 *
            |p.1 - p.2| ^ (2 * H.1 - 2)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hne, one_mul]

/-- Finiteness in `ℝ≥0∞` of the Selberg-type double integral for `tricomiPerturbedKernel`
(`tricomiARXIV.tex:608–611`). -/
theorem tricomiPerturbedKernel_doubleIntegral_lt_top (H : Set.Ioo (1 / 2 : ℝ) 1) (t x : ℝ) :
    ∫⁻ p : ℝ × ℝ, ‖tricomiPerturbedKernel t x p.1 * tricomiPerturbedKernel t x p.2 *
        |p.1 - p.2| ^ (2 * H.1 - 2)‖ₑ ∂(volume.prod volume) < ⊤ :=
  (tricomiPerturbedKernel_doubleIntegral_integrable H t x).2

private lemma ae_prod_ne_const (c : ℝ) :
    (∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.1 ≠ c) ∧
      (∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.2 ≠ c) := by
  have hc : ∀ᵐ z : ℝ ∂volume, z ≠ c := ae_iff.mpr (by simp [ne_eq])
  exact ⟨Measure.quasiMeasurePreserving_fst.ae hc, Measure.quasiMeasurePreserving_snd.ae hc⟩

/-- Exact Euler Beta / Selberg-type evaluation of the double integral for
`tricomiPerturbedKernel` (`t ≥ 0`, `H ∈ (1 / 2, 1)`). -/
theorem tricomiPerturbedKernel_selberg_integral_eq (H : Set.Ioo (1 / 2 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    ∫ p : ℝ × ℝ, tricomiPerturbedKernel t x p.1 * tricomiPerturbedKernel t x p.2 *
        |p.1 - p.2| ^ (2 * H.1 - 2) =
      ((t ^ 2) ^ (2 * H.1 - 1) / (2 * (2 * H.1 - 1))) *
        ProbabilityTheory.beta (1 / 2) (2 * H.1 - 1) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hzero : tricomiPerturbedKernel 0 x = 0 := by ext y; simp [tricomiPerturbedKernel_apply]
    simp only [hzero, Pi.zero_apply, zero_mul, integral_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    rw [Real.zero_rpow (by linarith [H.2.1] : (2 * H.1 - 1 : ℝ) ≠ 0), zero_div, zero_mul]
  let a : ℝ := x - t ^ 2 / 2
  let b : ℝ := x + t ^ 2 / 2
  let L : ℝ := t ^ 2
  have hL : 0 < L := sq_pos_of_pos ht_pos
  let S : Set (ℝ × ℝ) := Set.Ioo a b ×ˢ Set.Ioo a b
  have hS_m : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  let g : ℝ × ℝ → ℝ := fun p ↦
    tricomiPerturbedKernel t x p.1 * tricomiPerturbedKernel t x p.2 * |p.1 - p.2| ^ (2 * H.1 - 2)
  have hg_int : Integrable g (volume.prod volume) :=
    tricomiPerturbedKernel_doubleIntegral_integrable H t x
  have hker_zero {w : ℝ} (hw : w ≤ a ∨ b ≤ w) (hwa : w ≠ a) (hwb : w ≠ b) :
      tricomiPerturbedKernel t x w = 0 := by
    rw [tricomiPerturbedKernel_apply, ite_eq_right_iff.mpr (fun hk ↦ absurd hk ht_pos.not_ge)]
    apply Set.indicator_of_notMem; rintro ⟨hm1, hm2⟩
    rcases hw with h | h
    · exact hwa (le_antisymm h hm1)
    · exact hwb (le_antisymm hm2 h)
  have h_ae_S : g =ᵐ[volume.prod volume] S.indicator g := by
    filter_upwards [(ae_prod_ne_const a).1, (ae_prod_ne_const b).1,
      (ae_prod_ne_const a).2, (ae_prod_ne_const b).2] with ⟨y, z⟩ hya hyb hza hzb
    by_cases hS : (y, z) ∈ S
    · rw [Set.indicator_of_mem hS]
    · rw [Set.indicator_of_notMem hS]
      simp only [S, Set.mem_prod, Set.mem_Ioo, not_and_or, not_lt] at hS
      rcases hS with h | h
      · have h0 := hker_zero h hya hyb; dsimp only [g]; rw [h0, zero_mul, zero_mul]
      · have h0 := hker_zero h hza hzb; dsimp only [g]; rw [h0, mul_zero, zero_mul]
  have h_symm (y z : ℝ) : g (y, z) = g (z, y) := by simp only [g, abs_sub_comm]; ring
  change ∫ p : ℝ × ℝ, g p = _
  rw [Measure.volume_eq_prod, integral_congr_ae h_ae_S, MeasureTheory.integral_indicator hS_m,
    setIntegral_prod_symm_Ioo measurableSet_Ioo Subset.rfl Set.Ioo_subset_Ioc_self
      hg_int.integrableOn h_symm]
  have h_in (y : ℝ) (hy : y ∈ Set.Ioo a b) :
      ∫ z in Set.Ioo a y, g (y, z) =
        (1 / 4 : ℝ) * ProbabilityTheory.beta (1 / 2) (2 * H.1 - 1) * (y - a) ^ (2 * H.1 - 2) := by
    have hya : 0 < y - a := sub_pos.mpr hy.1; have hne : y - a ≠ 0 := hya.ne'
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy.1.le]
    have heq_f : ∫ z in a..y, g (y, z) =
        (1 / 4 : ℝ) * (y - a) ^ (-1 / 2 : ℝ) *
          ∫ z in a..y, (z - a) ^ (-1 / 2 : ℝ) * (y - z) ^ (2 * H.1 - 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun z hz ↦ ?_
      rw [Set.uIcc_of_le hy.1.le] at hz
      have hy_cc : y ∈ Set.Icc (x - t ^ 2 / 2) (x + t ^ 2 / 2) := ⟨hy.1.le, hy.2.le⟩
      have hz_cc : z ∈ Set.Icc (x - t ^ 2 / 2) (x + t ^ 2 / 2) := ⟨hz.1, hz.2.trans hy.2.le⟩
      dsimp only [g]
      rw [tricomiPerturbedKernel_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h ht_pos.not_ge),
        tricomiPerturbedKernel_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h ht_pos.not_ge),
        Set.indicator_of_mem hy_cc, Set.indicator_of_mem hz_cc,
        show y - x + t ^ 2 / 2 = y - a by dsimp [a]; ring,
        show z - x + t ^ 2 / 2 = z - a by dsimp [a]; ring,
        abs_of_nonneg (sub_nonneg.mpr hz.2), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        mul_inv, mul_inv, ← Real.rpow_neg (sub_nonneg.mpr hy.1.le),
        ← Real.rpow_neg (sub_nonneg.mpr hz.1), show -(1 / 2 : ℝ) = -1 / 2 by norm_num]
      ring
    have h_aff :
        (∫ z in a..y, ((z - a) / (y - a)) ^ (-1 / 2 : ℝ) *
            (1 - (z - a) / (y - a)) ^ (2 * H.1 - 2)) =
          (y - a) * ∫ s in (0 : ℝ)..1, s ^ ((1 / 2 : ℝ) - 1) * (1 - s) ^ ((2 * H.1 - 1) - 1) := by
      have h1 := intervalIntegral.smul_integral_comp_mul_add
        (fun s : ℝ ↦ s ^ ((1 / 2 : ℝ) - 1) * (1 - s) ^ ((2 * H.1 - 1) - 1))
        (y - a)⁻¹ (-a * (y - a)⁻¹) (a := a) (b := y)
      rw [show (y - a)⁻¹ * a + -a * (y - a)⁻¹ = 0 by ring,
        show (y - a)⁻¹ * y + -a * (y - a)⁻¹ = 1 by field_simp [hne]; ring, smul_eq_mul] at h1
      have h2 := congrArg ((y - a) * ·) h1
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul] at h2
      refine .trans (intervalIntegral.integral_congr fun z _ ↦ ?_) h2
      rw [show (y - a)⁻¹ * z + -a * (y - a)⁻¹ = (z - a) / (y - a) by field_simp [hne]; ring,
        show (1 / 2 : ℝ) - 1 = -1 / 2 by ring, show (2 * H.1 - 1 : ℝ) - 1 = 2 * H.1 - 2 by ring]
    have h_pull_z :
        ∫ z in a..y, (z - a) ^ (-1 / 2 : ℝ) * (y - z) ^ (2 * H.1 - 2) =
          (y - a) ^ (-1 / 2 : ℝ) * (y - a) ^ (2 * H.1 - 2) *
            ∫ z in a..y, ((z - a) / (y - a)) ^ (-1 / 2 : ℝ) *
              (1 - (z - a) / (y - a)) ^ (2 * H.1 - 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun z hz ↦ ?_
      rw [Set.uIcc_of_le hy.1.le] at hz
      rw [show 1 - (z - a) / (y - a) = (y - z) / (y - a) by field_simp [hne]; ring,
        Real.div_rpow (sub_nonneg.mpr hz.1) hya.le, Real.div_rpow (sub_nonneg.mpr hz.2) hya.le]
      have hp1 : (y - a) ^ (-1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hya _).ne'
      have hp2 : (y - a) ^ (2 * H.1 - 2) ≠ 0 := (Real.rpow_pos_of_pos hya _).ne'
      field_simp [hp1, hp2]
    have h_pow : (y - a) ^ (-1 / 2 : ℝ) *
        ((y - a) ^ (-1 / 2 : ℝ) * (y - a) ^ (2 * H.1 - 2) * (y - a)) =
        (y - a) ^ (2 * H.1 - 2) := by
      have h1 : (y - a) ^ (-1 / 2 : ℝ) * (y - a) ^ (-1 / 2 : ℝ) = (y - a) ^ (-1 : ℝ) := by
        rw [← Real.rpow_add hya]; norm_num
      calc _ = ((y - a) ^ (-1 / 2 : ℝ) * (y - a) ^ (-1 / 2 : ℝ)) * (y - a) *
              (y - a) ^ (2 * H.1 - 2) := by ring
        _ = (y - a) ^ (2 * H.1 - 2) := by
            rw [h1, Real.rpow_neg_one, inv_mul_cancel₀ hne, one_mul]
    rw [heq_f, h_pull_z, h_aff,
      TauCeti.integral_rpow_mul_one_sub_rpow (by norm_num) (by linarith [H.2.1])]
    calc _ = (1 / 4 : ℝ) * ((y - a) ^ (-1 / 2 : ℝ) *
            ((y - a) ^ (-1 / 2 : ℝ) * (y - a) ^ (2 * H.1 - 2) * (y - a))) *
            ProbabilityTheory.beta (1 / 2) (2 * H.1 - 1) := by ring
      _ = _ := by rw [h_pow]; ring
  have hab : a ≤ b := by dsimp [a, b]; linarith [hL]
  rw [setIntegral_congr_fun measurableSet_Ioo h_in, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const_mul]
  have hs := intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ (2 * H.1 - 2)) a
    (a := a) (b := b)
  rw [sub_self, show b - a = L by dsimp [a, b, L]; ring,
    integral_rpow (Or.inl (by linarith [H.2.1])),
    Real.zero_rpow (by linarith [H.2.1] : (2 * H.1 - 2 + 1 : ℝ) ≠ 0), sub_zero,
    show 2 * H.1 - 2 + 1 = 2 * H.1 - 1 by ring] at hs
  rw [hs]
  have hne : 2 * H.1 - 1 ≠ 0 := by linarith [H.2.1]
  have h2ne : 2 * (2 * H.1 - 1) ≠ 0 := by linarith [H.2.1]
  dsimp only [L]; field_simp [hne, h2ne]; ring

end SelbergFiniteness

end Papers.arxiv_2509_11753

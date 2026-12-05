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
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Brownian
import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Data.Finset.Pi
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Convolution.Young

/-!
# Mollifier Sequences, Gaussian White Noise, and Stochastic Fubini

This module formalizes the mollifier approximation machinery, existence of isonormal Gaussian
processes, two-sided Brownian motion, mollified white noise, and the stochastic Fubini identity
used in Section 3 of Bernardi–Lanconelli (`arXiv:2509.11753`).

## Main declarations

* `Papers.«arxiv-2509.11753».IsMollifierSeq`, `Papers.«arxiv-2509.11753».exists_isMollifierSeq`,
  `Papers.«arxiv-2509.11753».mollifyKernel`, `Papers.«arxiv-2509.11753».mollifyKernel_contDiff`,
  `Papers.«arxiv-2509.11753».mollifyKernel_memLp`,
  `Papers.«arxiv-2509.11753».mollifyKernel_eLpNorm_le`,
  `Papers.«arxiv-2509.11753».mollifyKernel_memLp_of_memLp`,
  `Papers.«arxiv-2509.11753».mollifyKernel_tendsto_eLpNorm`.
* `Papers.«arxiv-2509.11753».exists_isIsonormalProcess`,
  `Papers.«arxiv-2509.11753».IsGaussianWhiteNoise`,
  `Papers.«arxiv-2509.11753».exists_isGaussianWhiteNoise`,
  `Papers.«arxiv-2509.11753».isGaussianProcess_of_isIsonormalProcess`.
* `Papers.«arxiv-2509.11753».signedIndicatorLp`,
  `Papers.«arxiv-2509.11753».inner_signedIndicatorLp_nonneg`,
  `Papers.«arxiv-2509.11753».inner_signedIndicatorLp_nonpos`,
  `Papers.«arxiv-2509.11753».inner_signedIndicatorLp_opp`,
  `Papers.«arxiv-2509.11753».norm_sq_signedIndicatorLp`,
  `Papers.«arxiv-2509.11753».inner_signedIndicatorLp_eq_intervalIntegral`,
  `Papers.«arxiv-2509.11753».IsContinuousTwoSidedBM`,
  `Papers.«arxiv-2509.11753».exists_isContinuousTwoSidedBM`,
  `Papers.«arxiv-2509.11753».mollifiedWhiteNoise`,
  `Papers.«arxiv-2509.11753».mollifiedWhiteNoise_contDiff`,
  `Papers.«arxiv-2509.11753».mollifiedWhiteNoise_contDiff_two`,
  `Papers.«arxiv-2509.11753».memLp_mollifier_sub`,
  `Papers.«arxiv-2509.11753».integral_neg_deriv_mul_B_ae_eq`,
  `Papers.«arxiv-2509.11753».mollifiedWhiteNoise_ae_eq`,
  `Papers.«arxiv-2509.11753».integral_mul_mollifiedWhiteNoise_ae_eq`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Convolution ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2509_11753

/-! ### 1. Mollifier sequences and `L^p` approximate identity -/

section Mollifiers

/-- A sequence of smooth compactly supported mollifiers `ρ : ℕ → ℝ → ℝ` with nonnegative values,
unit integral, and supports shrinking inside `Metric.closedBall 0 (r n)` for a monotone sequence
`r n → 0`. -/
def IsMollifierSeq (ρ : ℕ → ℝ → ℝ) : Prop :=
  (∀ n, ContDiff ℝ (⊤ : ℕ∞) (ρ n)) ∧
    (∀ n, HasCompactSupport (ρ n)) ∧
    (∀ n y, 0 ≤ ρ n y) ∧
    (∀ n, ∫ y, ρ n y = 1) ∧
    ∃ r : ℕ → ℝ,
      (∀ n, 0 ≤ r n) ∧
        Antitone r ∧
        Tendsto r atTop (𝓝 0) ∧
        ∀ n, tsupport (ρ n) ⊆ Metric.closedBall 0 (r n)

/-- Definitional expansion of `IsMollifierSeq`. -/
theorem isMollifierSeq_def (ρ : ℕ → ℝ → ℝ) :
    IsMollifierSeq ρ =
      ((∀ n, ContDiff ℝ (⊤ : ℕ∞) (ρ n)) ∧
        (∀ n, HasCompactSupport (ρ n)) ∧
        (∀ n y, 0 ≤ ρ n y) ∧
        (∀ n, ∫ y, ρ n y = 1) ∧
        ∃ r : ℕ → ℝ,
          (∀ n, 0 ≤ r n) ∧
            Antitone r ∧
            Tendsto r atTop (𝓝 0) ∧
            ∀ n, tsupport (ρ n) ⊆ Metric.closedBall 0 (r n)) := by rfl

/-- Equivalence characterization of `IsMollifierSeq`. -/
@[simp]
theorem isMollifierSeq_iff {ρ : ℕ → ℝ → ℝ} :
    IsMollifierSeq ρ ↔
      ((∀ n, ContDiff ℝ (⊤ : ℕ∞) (ρ n)) ∧
        (∀ n, HasCompactSupport (ρ n)) ∧
        (∀ n y, 0 ≤ ρ n y) ∧
        (∀ n, ∫ y, ρ n y = 1) ∧
        ∃ r : ℕ → ℝ,
          (∀ n, 0 ≤ r n) ∧
            Antitone r ∧
            Tendsto r atTop (𝓝 0) ∧
            ∀ n, tsupport (ρ n) ⊆ Metric.closedBall 0 (r n)) := by rfl

namespace IsMollifierSeq

variable {ρ : ℕ → ℝ → ℝ}

theorem contDiff (hρ : IsMollifierSeq ρ) (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (ρ n) := hρ.1 n

theorem continuous (hρ : IsMollifierSeq ρ) (n : ℕ) : Continuous (ρ n) :=
  (hρ.contDiff n).continuous

theorem hasCompactSupport (hρ : IsMollifierSeq ρ) (n : ℕ) : HasCompactSupport (ρ n) := hρ.2.1 n

theorem nonneg (hρ : IsMollifierSeq ρ) (n : ℕ) (y : ℝ) : 0 ≤ ρ n y := hρ.2.2.1 n y

theorem integral_eq_one (hρ : IsMollifierSeq ρ) (n : ℕ) : ∫ y, ρ n y = 1 := hρ.2.2.2.1 n

theorem integrable (hρ : IsMollifierSeq ρ) (n : ℕ) : Integrable (ρ n) volume :=
  (hρ.continuous n).integrable_of_hasCompactSupport (hρ.hasCompactSupport n)

theorem exists_radius (hρ : IsMollifierSeq ρ) :
    ∃ r : ℕ → ℝ,
      (∀ n, 0 ≤ r n) ∧
        Antitone r ∧
        Tendsto r atTop (𝓝 0) ∧
        ∀ n, tsupport (ρ n) ⊆ Metric.closedBall 0 (r n) := hρ.2.2.2.2

end IsMollifierSeq

/-- Existence of a standard smooth compactly supported mollifier sequence on `ℝ`. -/
theorem exists_isMollifierSeq : ∃ ρ, IsMollifierSeq ρ := by
  refine ⟨fun n ↦ (ContDiffBump.shrinking (c := (0 : ℝ)) zero_lt_one n).normed volume,
    fun n ↦ (ContDiffBump.shrinking (c := (0 : ℝ)) zero_lt_one n).contDiff_normed,
    fun n ↦ (ContDiffBump.shrinking (c := (0 : ℝ)) zero_lt_one n).hasCompactSupport_normed,
    fun n y ↦ ContDiffBump.nonneg_normed _ y,
    fun n ↦ ContDiffBump.integral_normed _, ?_⟩
  refine ⟨fun n ↦ (ContDiffBump.shrinking (c := (0 : ℝ)) zero_lt_one n).rOut, ?_, ?_, ?_, ?_⟩
  · intro n
    dsimp only
    rw [ContDiffBump.rOut_shrinking]
    positivity
  · intro m n hmn
    simp only [ContDiffBump.rOut_shrinking]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by gcongr)
  · exact ContDiffBump.tendsto_rOut_shrinking zero_lt_one
  · intro n
    dsimp only
    rw [ContDiffBump.tsupport_normed_eq]

/-- Adjoint mollification of a kernel `k` against a mollifier `ρn`:
`z ↦ ∫ y, k y * ρn (y - z)`. -/
def mollifyKernel (k : ℝ → ℝ) (ρn : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ y, k y * ρn (y - z)

/-- Definitional expansion of `mollifyKernel`. -/
theorem mollifyKernel_def (k : ℝ → ℝ) (ρn : ℝ → ℝ) :
    mollifyKernel k ρn = fun z ↦ ∫ y, k y * ρn (y - z) := by rfl

/-- Pointwise evaluation of `mollifyKernel`. -/
@[simp]
theorem mollifyKernel_apply (k : ℝ → ℝ) (ρn : ℝ → ℝ) (z : ℝ) :
    mollifyKernel k ρn z = ∫ y, k y * ρn (y - z) := by rfl

private lemma mollifyKernel_eq_convolution_right (k ρn : ℝ → ℝ) :
    mollifyKernel k ρn = k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun u ↦ ρn (-u)) := by
  ext z
  simp [mollifyKernel_apply, convolution, ContinuousLinearMap.lsmul_apply]

private lemma mollifyKernel_eq_convolution_left (k ρn : ℝ → ℝ) :
    mollifyKernel k ρn = (fun u ↦ ρn (-u)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] k := by
  ext z
  simp only [mollifyKernel_apply, convolution, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [← MeasureTheory.integral_sub_left_eq_self (fun y ↦ k y * ρn (y - z)) volume z]
  congr 1; ext u; ring_nf

/-- Adjoint mollification of an integrable compactly supported kernel by a smooth compactly
supported mollifier is smooth and compactly supported. -/
theorem mollifyKernel_contDiff {k ρn : ℝ → ℝ}
    (hk : Integrable k volume) (hkc : HasCompactSupport k)
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρn) (hρc : HasCompactSupport ρn) :
    ContDiff ℝ (⊤ : ℕ∞) (mollifyKernel k ρn) ∧ HasCompactSupport (mollifyKernel k ρn) := by
  have hρ_neg : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ ρn (-u)) := hρ.comp contDiff_neg
  have hρc_neg : HasCompactSupport (fun u : ℝ ↦ ρn (-u)) :=
    hρc.comp_homeomorph (Homeomorph.neg ℝ)
  rw [mollifyKernel_eq_convolution_right]
  exact ⟨hρc_neg.contDiff_convolution_right (L := ContinuousLinearMap.lsmul ℝ ℝ)
    hk.locallyIntegrable hρ_neg,
    hkc.convolution (L := ContinuousLinearMap.lsmul ℝ ℝ) hρc_neg⟩

/-- Any smooth compactly supported mollification belongs to `L^p(ℝ)` for every `p : ℝ≥0∞`. -/
theorem mollifyKernel_memLp {k ρn : ℝ → ℝ} (p : ℝ≥0∞)
    (hk : Integrable k volume) (hkc : HasCompactSupport k)
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρn) (hρc : HasCompactSupport ρn) :
    MemLp (mollifyKernel k ρn) p volume := by
  obtain ⟨hdiff, hsupp⟩ := mollifyKernel_contDiff hk hkc hρ hρc
  exact hdiff.continuous.memLp_of_hasCompactSupport hsupp

private lemma eLpNorm_mollifier_neg_one {ρn : ℝ → ℝ} (hρ_cont : Continuous ρn)
    (hρc : HasCompactSupport ρn) (hρ0 : ∀ y, 0 ≤ ρn y) (hρ1 : ∫ y, ρn y = 1) :
    eLpNorm (fun u : ℝ ↦ ρn (-u)) 1 volume = 1 := by
  have hint : Integrable (fun u : ℝ ↦ ρn (-u)) volume :=
    (hρ_cont.comp continuous_neg).integrable_of_hasCompactSupport
      (hρc.comp_homeomorph (Homeomorph.neg ℝ))
  rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable]
  have hnn : ∫⁻ u, ‖ρn (-u)‖ₑ ∂volume = ENNReal.ofReal (∫ u, ‖ρn (-u)‖ ∂volume) := by
    have h_eq : (fun u ↦ ‖ρn (-u)‖ₑ) = fun u ↦ ENNReal.ofReal ‖ρn (-u)‖ := by
      ext u; rw [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]
    rw [h_eq]
    exact (ofReal_integral_eq_lintegral_ofReal hint.norm (.of_forall fun _ ↦ norm_nonneg _)).symm
  rw [hnn]
  have heq : ∫ u, ‖ρn (-u)‖ ∂volume = ∫ y, ρn y := by
    have h1 : ∀ u, ‖ρn (-u)‖ = ρn (-u) := fun u ↦ Real.norm_of_nonneg (hρ0 (-u))
    simp_rw [h1]
    exact MeasureTheory.integral_neg_eq_self ρn volume
  rw [heq, hρ1, ENNReal.ofReal_one]

/-- Young's inequality bound for `mollifyKernel` when `ρ` is a mollifier sequence. -/
theorem mollifyKernel_eLpNorm_le {ρn k : ℝ → ℝ} (hρ_cont : Continuous ρn)
    (hρc : HasCompactSupport ρn) (hρ0 : ∀ y, 0 ≤ ρn y) (hρ1 : ∫ y, ρn y = 1)
    {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hk : MemLp k p volume) :
    eLpNorm (mollifyKernel k ρn) p volume ≤ eLpNorm k p volume := by
  rw [mollifyKernel_eq_convolution_left]
  have hf_meas : AEStronglyMeasurable (fun u : ℝ ↦ ρn (-u)) volume :=
    (hρ_cont.comp continuous_neg).aestronglyMeasurable
  have hle := MeasureTheory.eLpNorm_convolution_le
    (L := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) hf_meas hk.aestronglyMeasurable hp₁
  have hL : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ₑ ≤ 1 := by
    rw [← eNorm_one (G := ℝ), eNorm_le_iff_norm_le, norm_one]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun y ↦ by
        simp [ContinuousLinearMap.lsmul_apply, norm_mul]
  rw [eLpNorm_mollifier_neg_one hρ_cont hρc hρ0 hρ1, mul_one] at hle
  calc eLpNorm ((fun u ↦ ρn (-u)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] k) p volume
      ≤ ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ₑ * eLpNorm k p volume := hle
    _ ≤ 1 * eLpNorm k p volume := mul_le_mul_of_nonneg_right hL zero_le
    _ = eLpNorm k p volume := one_mul _

/-- `mollifyKernel k (ρ n)` belongs to `L^p(ℝ)` whenever `k ∈ L^p(ℝ)` (`1 ≤ p`). -/
theorem mollifyKernel_memLp_of_memLp {ρn k : ℝ → ℝ} (hρ_cont : Continuous ρn)
    (hρc : HasCompactSupport ρn) (hρ0 : ∀ y, 0 ≤ ρn y) (hρ1 : ∫ y, ρn y = 1)
    {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hk : MemLp k p volume) :
    MemLp (mollifyKernel k ρn) p volume :=
  (mollifyKernel_eLpNorm_le hρ_cont hρc hρ0 hρ1 hp₁ hk).trans_lt hk.eLpNorm_lt_top

/-- **`L^p` approximate identity**: for any mollifier sequence `ρ`, any `1 ≤ p < ∞`, and any
`k ∈ L^p(ℝ)`, `mollifyKernel k (ρ n) → k` in `L^p(ℝ)`. -/
theorem mollifyKernel_tendsto_eLpNorm {ρ : ℕ → ℝ → ℝ} (hρ : IsMollifierSeq ρ)
    {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp_top : p ≠ ⊤) {k : ℝ → ℝ} (hk : MemLp k p volume) :
    Tendsto (fun n ↦ eLpNorm (fun z ↦ mollifyKernel k (ρ n) z - k z) p volume)
      atTop (𝓝 0) := by
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hε_top
  · exact ⟨0, fun _ _ ↦ le_top⟩
  have hδ_pos : 0 < ε.toReal / 3 := by
    have := ENNReal.toReal_pos hε.ne' hε_top
    linarith
  obtain ⟨g, hgc, hgs, hkg⟩ := hk.exist_eLpNorm_sub_le hp_top hp₁ hδ_pos
  have hg_cont : Continuous g := hgs.continuous
  have hg_mem : MemLp g p volume := hg_cont.memLp_of_hasCompactSupport hgc
  have hg_unif : UniformContinuous g := hgc.uniformContinuous_of_continuous hg_cont
  obtain ⟨r, hr0, hr_anti, hr_tend, hr_supp⟩ := hρ.exists_radius
  obtain ⟨R, hR_pos, hR⟩ : ∃ R : ℝ, 0 < R ∧ tsupport g ⊆ Metric.closedBall 0 R := by
    obtain ⟨R₀, hR₀⟩ := hgc.isCompact.isBounded.subset_closedBall (0 : ℝ)
    refine ⟨max R₀ 1, by positivity,
      hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩
  let K : Set ℝ := Metric.closedBall 0 (R + r 0)
  have hK_meas : MeasurableSet K := measurableSet_closedBall
  have hK_lt_top : volume K < ⊤ := measure_closedBall_lt_top
  have hp_pos : 0 < p.toReal :=
    ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hp₁).ne' hp_top
  let volK : ℝ := (volume K).toReal ^ (1 / p.toReal)
  have hvolK_nonneg : 0 ≤ volK := by positivity
  let η : ℝ := (ε.toReal / 3) / (volK + 1)
  have hη_pos : 0 < η := by positivity
  obtain ⟨δ, hδ_uc_pos, hδ_uc⟩ := Metric.uniformContinuous_iff.mp hg_unif η hη_pos
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hr_tend).2 δ hδ_uc_pos)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hρc_neg : HasCompactSupport (fun u : ℝ ↦ ρ n (-u)) :=
    (hρ.hasCompactSupport n).comp_homeomorph (Homeomorph.neg ℝ)
  have hρ_cont_neg : Continuous (fun u : ℝ ↦ ρ n (-u)) :=
    (hρ.continuous n).comp continuous_neg
  have hint_conv (f : ℝ → ℝ) (hf : LocallyIntegrable f volume) (z : ℝ) :
      Integrable (fun y ↦ f y * ρ n (y - z)) volume := by
    have hc := hρc_neg.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hρ_cont_neg hf z
    rw [ConvolutionExistsAt] at hc
    refine ((integrable_comp_sub_left (fun t ↦ ρ n (-t) * f (z - t)) z).mpr ?_).congr
      (.of_forall fun y ↦ by simp; ring)
    simpa [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hc
  have hsub_eq : (fun z ↦ mollifyKernel k (ρ n) z - k z) =
      (fun z ↦ mollifyKernel (fun y ↦ k y - g y) (ρ n) z +
        (mollifyKernel g (ρ n) z - g z) + (g z - k z)) := by
    ext z
    have hlin : mollifyKernel (fun y ↦ k y - g y) (ρ n) z =
        mollifyKernel k (ρ n) z - mollifyKernel g (ρ n) z := by
      simp only [mollifyKernel_apply, sub_mul]
      exact integral_sub (hint_conv k (hk.locallyIntegrable hp₁) z)
        (hint_conv g (hg_mem.locallyIntegrable hp₁) z)
    rw [hlin]; ring
  have hm_gg : AEStronglyMeasurable (fun z ↦ mollifyKernel g (ρ n) z - g z) volume :=
    ((mollifyKernel_memLp_of_memLp (hρ.continuous n) (hρ.hasCompactSupport n) (hρ.nonneg n)
      (hρ.integral_eq_one n) hp₁ hg_mem).aestronglyMeasurable).sub
      hg_mem.aestronglyMeasurable
  have htri1 := eLpNorm_add_le (μ := volume)
    (f := fun z ↦ mollifyKernel (fun y ↦ k y - g y) (ρ n) z + (mollifyKernel g (ρ n) z - g z))
    (g := fun z ↦ g z - k z) hp₁
  have htri2 := eLpNorm_add_le (μ := volume)
    (f := mollifyKernel (fun y ↦ k y - g y) (ρ n))
    (g := fun z ↦ mollifyKernel g (ρ n) z - g z) hp₁
  have hterm1 : eLpNorm (mollifyKernel (fun y ↦ k y - g y) (ρ n)) p volume ≤
      ENNReal.ofReal (ε.toReal / 3) :=
    (mollifyKernel_eLpNorm_le (hρ.continuous n) (hρ.hasCompactSupport n) (hρ.nonneg n)
      (hρ.integral_eq_one n) hp₁ (hk.sub hg_mem)).trans hkg
  have hterm3 : eLpNorm (fun z ↦ g z - k z) p volume ≤ ENNReal.ofReal (ε.toReal / 3) := by
    rw [show (fun z ↦ g z - k z) = -(fun z ↦ k z - g z) by ext z; simp, eLpNorm_neg]
    exact hkg
  have hterm2 : eLpNorm (fun z ↦ mollifyKernel g (ρ n) z - g z) p volume ≤
      ENNReal.ofReal (ε.toReal / 3) := by
    have hpt : ∀ z, ‖mollifyKernel g (ρ n) z - g z‖ ≤ η * K.indicator (fun _ ↦ 1) z := by
      intro z
      by_cases hz : z ∈ K
      · rw [K.indicator_of_mem hz, mul_one]
        have hρ_int : ∫ y, ρ n (y - z) = 1 := by
          rw [MeasureTheory.integral_sub_right_eq_self (ρ n) z, hρ.integral_eq_one n]
        have hint1 : Integrable (fun y ↦ g y * ρ n (y - z)) volume :=
          (hg_cont.mul ((hρ.continuous n).comp (continuous_id.sub continuous_const)))
            |>.integrable_of_hasCompactSupport hgc.mul_right
        have hint2 : Integrable (fun y ↦ g z * ρ n (y - z)) volume :=
          ((hρ.integrable n).comp_sub_right z).const_mul (g z)
        have hdiff : mollifyKernel g (ρ n) z - g z =
            ∫ y, (g y - g z) * ρ n (y - z) := by
          calc mollifyKernel g (ρ n) z - g z
              = (∫ y, g y * ρ n (y - z)) - ∫ y, g z * ρ n (y - z) := by
                rw [mollifyKernel_apply, integral_const_mul, hρ_int, mul_one]
            _ = ∫ y, (g y - g z) * ρ n (y - z) := by
                rw [← integral_sub hint1 hint2]
                congr 1; ext y; ring
        rw [hdiff]
        have hint_abs : Integrable (fun y ↦ η * ρ n (y - z)) volume :=
          ((hρ.integrable n).comp_sub_right z).const_mul η
        have hle_pt : ∀ y, ‖(g y - g z) * ρ n (y - z)‖ ≤ η * ρ n (y - z) := by
          intro y
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ.nonneg n (y - z))]
          by_cases hsupp : y - z ∈ tsupport (ρ n)
          · have hdist : dist y z < δ := by
              rw [Real.dist_eq]
              simpa [Real.dist_eq] using
                (Metric.mem_closedBall.mp (hr_supp n hsupp)).trans_lt (hN n hn)
            exact mul_le_mul_of_nonneg_right (hδ_uc hdist).le (hρ.nonneg n (y - z))
          · have hzero : ρ n (y - z) = 0 := image_eq_zero_of_notMem_tsupport hsupp
            simp [hzero]
        calc ‖∫ y, (g y - g z) * ρ n (y - z)‖
            ≤ ∫ y, ‖(g y - g z) * ρ n (y - z)‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ y, η * ρ n (y - z) := by
              refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hint_abs
                (.of_forall hle_pt)
          _ = η := by rw [integral_const_mul, hρ_int, mul_one]
      · rw [K.indicator_of_notMem hz, mul_zero]
        have hgz : g z = 0 := by
          refine image_eq_zero_of_notMem_tsupport fun h ↦ hz ?_
          have h1 : dist z 0 ≤ R := Metric.mem_closedBall.mp (hR h)
          exact Metric.mem_closedBall.mpr (by linarith [hr0 0])
        have hmz : mollifyKernel g (ρ n) z = 0 := by
          rw [mollifyKernel_apply]
          have hzero : ∀ y, g y * ρ n (y - z) = 0 := fun y ↦ by
            by_cases hy : y ∈ tsupport g
            · by_cases hyz : y - z ∈ tsupport (ρ n)
              · exfalso; apply hz
                have h1 : |y| ≤ R := by
                  simpa [Real.dist_eq] using Metric.mem_closedBall.mp (hR hy)
                have h2 : |y - z| ≤ r n := by
                  simpa [Real.dist_eq] using Metric.mem_closedBall.mp (hr_supp n hyz)
                have h3 : r n ≤ r 0 := hr_anti (Nat.zero_le n)
                rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
                calc |z| = |y - (y - z)| := by ring_nf
                  _ ≤ |y| + |y - z| := abs_sub _ _
                  _ ≤ R + r 0 := by linarith
              · simp [image_eq_zero_of_notMem_tsupport hyz]
            · simp [image_eq_zero_of_notMem_tsupport hy]
          simp_rw [hzero]
          simp
        rw [hgz, hmz]
        simp
    have hmono : eLpNorm (fun z ↦ mollifyKernel g (ρ n) z - g z) p volume ≤
        eLpNorm (fun z ↦ η * K.indicator (fun _ ↦ (1 : ℝ)) z) p volume := by
      refine eLpNorm_mono_ae hm_gg (.of_forall fun z ↦ ?_)
      have hnn_ind : 0 ≤ η * K.indicator (fun _ ↦ (1 : ℝ)) z :=
        mul_nonneg hη_pos.le (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z)
      simpa only [Real.norm_of_nonneg hnn_ind] using hpt z
    have hind : eLpNorm (fun z ↦ η * K.indicator (fun _ ↦ (1 : ℝ)) z) p volume =
        ENNReal.ofReal (η * volK) := by
      have hfn : (fun z ↦ η * K.indicator (fun _ ↦ (1 : ℝ)) z) =
          K.indicator (fun _ ↦ η) := by
        ext z; by_cases hz : z ∈ K <;> simp [hz]
      rw [hfn, eLpNorm_indicator_const hK_meas.nullMeasurableSet
        (lt_of_lt_of_le zero_lt_one hp₁).ne' hp_top]
      rw [Real.eNorm_of_nonneg hη_pos.le]
      rw [← ENNReal.ofReal_toReal hK_lt_top.ne,
        ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
        ← ENNReal.ofReal_mul hη_pos.le]
    have hη_le : η * volK ≤ ε.toReal / 3 := by
      rw [show η * volK = (ε.toReal / 3) * (volK / (volK + 1)) by simp only [η]; ring]
      exact mul_le_of_le_one_right hδ_pos.le ((div_le_one (by positivity)).mpr (by linarith))
    exact hmono.trans (hind.le.trans (ENNReal.ofReal_le_ofReal hη_le))
  rw [hsub_eq]
  calc eLpNorm (fun z ↦ mollifyKernel (fun y ↦ k y - g y) (ρ n) z +
        (mollifyKernel g (ρ n) z - g z) + (g z - k z)) p volume
      ≤ eLpNorm (fun z ↦ mollifyKernel (fun y ↦ k y - g y) (ρ n) z +
          (mollifyKernel g (ρ n) z - g z)) p volume + eLpNorm (fun z ↦ g z - k z) p volume :=
        htri1
    _ ≤ (eLpNorm (mollifyKernel (fun y ↦ k y - g y) (ρ n)) p volume +
          eLpNorm (fun z ↦ mollifyKernel g (ρ n) z - g z) p volume) +
          eLpNorm (fun z ↦ g z - k z) p volume := add_le_add htri2 le_rfl
    _ ≤ (ENNReal.ofReal (ε.toReal / 3) + ENNReal.ofReal (ε.toReal / 3)) +
          ENNReal.ofReal (ε.toReal / 3) := add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = ENNReal.ofReal ε.toReal := by
        rw [← ENNReal.ofReal_add hδ_pos.le hδ_pos.le,
          ← ENNReal.ofReal_add (by positivity) hδ_pos.le,
          show ε.toReal / 3 + ε.toReal / 3 + ε.toReal / 3 = ε.toReal by ring]
    _ = ε := ENNReal.ofReal_toReal hε_top

end Mollifiers

/-! ### 2. Isonormal Gaussian process existence on arbitrary real inner product spaces -/

section IsonormalExistence

/-- Existence of an isonormal Gaussian process over any real inner product space `H`. -/
theorem exists_isIsonormalProcess.{u} (H : Type u)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : H →ₗ[ℝ] (Ω → ℝ)),
      ProbabilityTheory.IsIsonormalProcess W P := by
  classical
  let ι := Module.Basis.ofVectorSpaceIndex ℝ H
  let b : Module.Basis ι ℝ H := Module.Basis.ofVectorSpace ℝ H
  let K : ι → ι → ℝ := fun i j ↦ inner ℝ (b i) (b j)
  have hK : ProbabilityTheory.IsCovarianceKernel K :=
    ProbabilityTheory.isCovarianceKernel_inner (fun i : ι ↦ b i)
  let P : Measure (ι → ℝ) := ProbabilityTheory.gaussianProcessLaw 0 K hK
  let W : H →ₗ[ℝ] ((ι → ℝ) → ℝ) :=
    { toFun := fun h om ↦ (b.repr h).sum fun i c ↦ c * om i
      map_add' := fun h₁ h₂ ↦ by
        ext om
        simp only [map_add, Pi.add_apply]
        exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)
      map_smul' := fun r h ↦ by
        ext om
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finsupp.sum_smul_index' (fun _ ↦ zero_mul _)]
        simp_rw [smul_eq_mul, mul_assoc, ← Finsupp.mul_sum] }
  refine ⟨ι → ℝ, inferInstance, P, W, inferInstance, fun h ↦ ?_⟩
  let c : ι →₀ ℝ := b.repr h
  let I : Finset ι := c.support
  have hW_eq (om : ι → ℝ) : W h om = ∑ i ∈ I, c i * om i := rfl
  have hmeas : Measurable (W h) := by
    have hfun : W h = fun om ↦ ∑ i ∈ I, c i * om i := funext hW_eq
    rw [hfun]
    exact Finset.measurable_sum I fun i _ ↦ measurable_const.mul (measurable_pi_apply i)
  have hGP_coord : ProbabilityTheory.IsGaussianProcess (fun i (om : ι → ℝ) ↦ om i) P :=
    ProbabilityTheory.isGaussianProcess_eval_gaussianProcessLaw 0 K hK
  have hGP_W : ProbabilityTheory.IsGaussianProcess (fun h' om ↦ W h' om) P := by
    refine hGP_coord.of_isGaussianProcess fun h' ↦ ?_
    let c' := b.repr h'
    let I' := c'.support
    let L : (I' → ℝ) →L[ℝ] ℝ := ∑ i : I', c' i.1 • ContinuousLinearMap.proj (R := ℝ) i
    refine ⟨I', L, fun om ↦ ?_⟩
    simp only [L, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.proj_apply, Finset.restrict_def, smul_eq_mul]
    exact (Finset.sum_coe_sort I' (fun i ↦ c' i * om i)).symm
  have hgauss : ProbabilityTheory.HasGaussianLaw (W h) P := hGP_W.hasGaussianLaw_eval h
  have hint_eval (i : ι) : Integrable (fun om : ι → ℝ ↦ om i) P :=
    (hGP_coord.hasGaussianLaw_eval i).integrable
  have hmem_eval (i : ι) : MemLp (fun om : ι → ℝ ↦ om i) 2 P :=
    (hGP_coord.hasGaussianLaw_eval i).memLp_two
  have hmean : ∫ om, W h om ∂P = 0 := by
    have hsum : ∀ s : Finset ι,
        Integrable (fun om : ι → ℝ ↦ ∑ i ∈ s, c i * om i) P ∧
          ∫ om : ι → ℝ, ∑ i ∈ s, c i * om i ∂P = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have ha_int : Integrable (fun om : ι → ℝ ↦ c a * om a) P := (hint_eval a).const_mul _
        simp_rw [Finset.sum_insert ha]
        refine ⟨ha_int.add ih.1, ?_⟩
        rw [integral_add ha_int ih.1, ih.2, add_zero, integral_const_mul,
          ProbabilityTheory.integral_eval_gaussianProcessLaw, Pi.zero_apply, mul_zero]
    simpa [hW_eq] using (hsum I).2
  have hvar : ProbabilityTheory.variance (W h) P = ‖h‖ ^ 2 := by
    have hfun : W h = ∑ i ∈ I, fun om : ι → ℝ ↦ c i * om i := by ext om; simp [hW_eq]
    rw [hfun, ProbabilityTheory.variance_sum' (fun i _ ↦ (hmem_eval i).const_mul (c i))]
    have hcov (i j : ι) :
        ProbabilityTheory.covariance (fun om : ι → ℝ ↦ c i * om i)
          (fun om : ι → ℝ ↦ c j * om j) P = c i * c j * inner ℝ (b i) (b j) := by
      rw [ProbabilityTheory.covariance_const_mul_left,
        ProbabilityTheory.covariance_const_mul_right,
        ProbabilityTheory.covariance_eval_gaussianProcessLaw]
      ring
    simp_rw [hcov]
    have hinner : ∑ i ∈ I, ∑ j ∈ I, c i * c j * inner ℝ (b i) (b j) =
        inner ℝ (∑ i ∈ I, c i • b i) (∑ j ∈ I, c j • b j) := by
      simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hsum_repr : ∑ i ∈ I, c i • b i = h := by
      simpa [c, I, Finsupp.linearCombination_apply, Finsupp.sum] using b.linearCombination_repr h
    rw [hinner, hsum_repr, real_inner_self_eq_norm_sq]
  refine ⟨hmeas, ⟨hmeas.aemeasurable, ?_⟩⟩
  rw [hgauss.map_eq_gaussianReal, hmean, hvar]
  have hnn : (‖h‖ ^ 2).toNNReal = ‖h‖₊ ^ 2 := by apply NNReal.coe_injective; simp
  rw [hnn]

end IsonormalExistence

/-! ### 3. Gaussian white noise, continuous two-sided Brownian motion, and Stochastic Fubini -/

section WhiteNoiseAndBM

/-- A Gaussian white noise on `(Ω, P)` is an isonormal Gaussian process indexed by `L²(ℝ)`. -/
def IsGaussianWhiteNoise {Ω : Type*} [MeasurableSpace Ω]
    (W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)) (P : Measure Ω) : Prop :=
  ProbabilityTheory.IsIsonormalProcess W P

/-- Definitional expansion of `IsGaussianWhiteNoise`. -/
theorem isGaussianWhiteNoise_def {Ω : Type*} [MeasurableSpace Ω]
    (W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)) (P : Measure Ω) :
    IsGaussianWhiteNoise W P = ProbabilityTheory.IsIsonormalProcess W P := by rfl

/-- Equivalence characterization of `IsGaussianWhiteNoise`. -/
@[simp]
theorem isGaussianWhiteNoise_iff {Ω : Type*} [MeasurableSpace Ω]
    {W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} :
    IsGaussianWhiteNoise W P ↔ ProbabilityTheory.IsIsonormalProcess W P := by rfl

theorem IsGaussianWhiteNoise.isIsonormalProcess {Ω : Type*} [MeasurableSpace Ω]
    {W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsGaussianWhiteNoise W P) :
    ProbabilityTheory.IsIsonormalProcess W P := hW

/-- Existence of a Gaussian white noise over `L²(ℝ)`. -/
theorem exists_isGaussianWhiteNoise :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)),
      IsGaussianWhiteNoise W P :=
  exists_isIsonormalProcess (Lp ℝ 2 (volume : Measure ℝ))

/-- Any isonormal process composed with an arbitrary index map `φ : T → H` defines a Gaussian
stochastic process on `(Ω, P)`. -/
theorem isGaussianProcess_of_isIsonormalProcess {H T Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : ProbabilityTheory.IsIsonormalProcess W P)
    (φ : T → H) : ProbabilityTheory.IsGaussianProcess (fun t om ↦ W (φ t) om) P where
  hasGaussianLaw I := by
    classical
    refine ⟨(measurable_pi_iff.mpr fun (i : I) ↦ hW.measurable (φ i.1)).aemeasurable, ?_⟩
    refine ProbabilityTheory.isGaussian_of_map_eq_gaussianReal fun L ↦ ?_
    let hL : H := ∑ i : I, L (Pi.single i 1) • φ i.1
    refine ⟨0, ‖hL‖₊ ^ 2, ?_⟩
    have hm_res : Measurable (fun om ↦ I.restrict (fun t ↦ W (φ t) om)) :=
      measurable_pi_iff.mpr fun i ↦ hW.measurable (φ i.1)
    rw [Measure.map_map L.continuous.measurable hm_res]
    have hcomp : (⇑L ∘ fun om ↦ I.restrict (fun t ↦ W (φ t) om)) = W hL := by
      ext om
      simp only [Function.comp_apply, Finset.restrict_def]
      have hvec : (fun i : I ↦ W (φ i.1) om) =
          ∑ i : I, W (φ i.1) om • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hvec]
      dsimp only [hL]
      rw [map_sum, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
    rw [hcomp]
    exact (hW.hasLaw hL).map_eq

/-- Signed indicator `1_{[0,x]}` in `L^2(ℝ)`: `1_{(0,x]}` for `x ≥ 0` and `-1_{(x,0]}` for
`x < 0`. -/
def signedIndicatorLp (x : ℝ) : Lp ℝ 2 (volume : Measure ℝ) :=
  if 0 ≤ x then
    indicatorConstLp 2 (s := Set.Ioc 0 x) measurableSet_Ioc measure_Ioc_lt_top.ne (1 : ℝ)
  else
    -indicatorConstLp 2 (s := Set.Ioc x 0) measurableSet_Ioc measure_Ioc_lt_top.ne (1 : ℝ)

/-- Definitional expansion of `signedIndicatorLp`. -/
theorem signedIndicatorLp_def (x : ℝ) :
    signedIndicatorLp x =
      if 0 ≤ x then
        indicatorConstLp 2 (s := Set.Ioc 0 x) measurableSet_Ioc measure_Ioc_lt_top.ne (1 : ℝ)
      else
        -indicatorConstLp 2 (s := Set.Ioc x 0) measurableSet_Ioc measure_Ioc_lt_top.ne (1 : ℝ) :=
  by rfl

@[simp]
theorem signedIndicatorLp_zero : signedIndicatorLp 0 = 0 := by
  simp [signedIndicatorLp_def, indicatorConstLp_empty]

theorem signedIndicatorLp_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    signedIndicatorLp x =
      indicatorConstLp 2 (s := Set.Ioc 0 x) measurableSet_Ioc measure_Ioc_lt_top.ne (1 : ℝ) := by
  simp [signedIndicatorLp_def, hx]

theorem signedIndicatorLp_of_neg {x : ℝ} (hx : x < 0) :
    signedIndicatorLp x =
      -indicatorConstLp 2 (s := Set.Ioc x 0) measurableSet_Ioc measure_Ioc_lt_top.ne (1 : ℝ) := by
  simp [signedIndicatorLp_def, not_le.mpr hx]

/-- `L^2(ℝ)` inner product of `signedIndicatorLp x` and `signedIndicatorLp y` for `0 ≤ x, y`. -/
theorem inner_signedIndicatorLp_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    inner ℝ (signedIndicatorLp x) (signedIndicatorLp y) = min x y := by
  rw [signedIndicatorLp_of_nonneg hx, signedIndicatorLp_of_nonneg hy,
    MeasureTheory.L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
      measurableSet_Ioc measurableSet_Ioc measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne]
  rw [Set.Ioc_inter_Ioc, max_self, Real.volume_real_Ioc_of_le (le_min hx hy), sub_zero]

/-- `L^2(ℝ)` inner product of `signedIndicatorLp x` and `signedIndicatorLp y` for `x, y ≤ 0`. -/
theorem inner_signedIndicatorLp_nonpos {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
    inner ℝ (signedIndicatorLp x) (signedIndicatorLp y) = min (-x) (-y) := by
  rcases eq_or_lt_of_le hx with rfl | hx_lt
  · simp [min_eq_left (neg_nonneg.mpr hy)]
  rcases eq_or_lt_of_le hy with rfl | hy_lt
  · simp [min_eq_right (neg_nonneg.mpr hx)]
  rw [signedIndicatorLp_of_neg hx_lt, signedIndicatorLp_of_neg hy_lt, inner_neg_left,
    inner_neg_right, neg_neg,
    MeasureTheory.L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
      measurableSet_Ioc measurableSet_Ioc measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne]
  rw [Set.Ioc_inter_Ioc, min_self, Real.volume_real_Ioc_of_le (max_le hx hy), zero_sub]
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- `L^2(ℝ)` inner product of `signedIndicatorLp x` and `signedIndicatorLp y` vanishes for
opposite signs. -/
theorem inner_signedIndicatorLp_opp {x y : ℝ} (hxy : x * y ≤ 0) :
    inner ℝ (signedIndicatorLp x) (signedIndicatorLp y) = 0 := by
  rcases le_or_gt 0 x with hx | hx
  · rcases eq_or_lt_of_le hx with rfl | hx_pos
    · simp
    · have hy : y ≤ 0 := nonpos_of_mul_nonpos_right hxy hx_pos
      rcases eq_or_lt_of_le hy with rfl | hy_neg
      · simp
      · rw [signedIndicatorLp_of_nonneg hx, signedIndicatorLp_of_neg hy_neg, inner_neg_right,
          MeasureTheory.L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
            measurableSet_Ioc measurableSet_Ioc measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne]
        have hinter : Set.Ioc 0 x ∩ Set.Ioc y 0 = ∅ := by
          ext z; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false,
            not_and]; intro hz1 hz2; linarith
        simp [hinter]
  · have hy : 0 ≤ y := by
      by_contra hlt
      exact absurd hxy (not_le.mpr (mul_pos_of_neg_of_neg hx (not_le.mp hlt)))
    rw [signedIndicatorLp_of_neg hx, signedIndicatorLp_of_nonneg hy, inner_neg_left,
      MeasureTheory.L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
        measurableSet_Ioc measurableSet_Ioc measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne]
    have hinter : Set.Ioc x 0 ∩ Set.Ioc 0 y = ∅ := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false,
        not_and]; intro hz1 hz2; linarith
    simp [hinter]

/-- `L^2(ℝ)` norm squared of `signedIndicatorLp z` equals `|z|`. -/
theorem norm_sq_signedIndicatorLp (z : ℝ) : ‖signedIndicatorLp z‖ ^ 2 = |z| := by
  rw [← real_inner_self_eq_norm_sq]
  by_cases hz : 0 ≤ z
  · rw [inner_signedIndicatorLp_nonneg hz hz, min_self, abs_of_nonneg hz]
  · have hz' : z ≤ 0 := (not_le.mp hz).le
    rw [inner_signedIndicatorLp_nonpos hz' hz', min_self, abs_of_nonpos hz']

/-- `L^2(ℝ)` pairing against `signedIndicatorLp z` equals the interval integral
`∫ u in 0..z, h u`. -/
theorem inner_signedIndicatorLp_eq_intervalIntegral (z : ℝ) (h : Lp ℝ 2 (volume : Measure ℝ)) :
    inner ℝ (signedIndicatorLp z) h = ∫ u in (0 : ℝ)..z, h u := by
  by_cases hz : 0 ≤ z
  · rw [signedIndicatorLp_of_nonneg hz,
      MeasureTheory.L2.inner_indicatorConstLp_one measurableSet_Ioc measure_Ioc_lt_top.ne h,
      intervalIntegral.integral_of_le hz]
  · have hz' : z < 0 := not_le.mp hz
    rw [signedIndicatorLp_of_neg hz', inner_neg_left,
      MeasureTheory.L2.inner_indicatorConstLp_one measurableSet_Ioc measure_Ioc_lt_top.ne h,
      intervalIntegral.integral_of_ge hz'.le]

/-- A continuous two-sided Brownian motion associated with a Gaussian white noise `W` on `(Ω, P)`
is a continuous process `B : ℝ → Ω → ℝ` starting at `0` whose slices `B x` are measurable and
agree `P`-almost surely with `W (signedIndicatorLp x)`. -/
def IsContinuousTwoSidedBM {Ω : Type*} [MeasurableSpace Ω]
    (W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)) (P : Measure Ω) (B : ℝ → Ω → ℝ) : Prop :=
  (∀ om, Continuous (fun x ↦ B x om)) ∧
    (∀ om, B 0 om = 0) ∧
    (∀ x, Measurable (B x)) ∧
    (∀ x, B x =ᵐ[P] W (signedIndicatorLp x))

/-- Definitional expansion of `IsContinuousTwoSidedBM`. -/
theorem isContinuousTwoSidedBM_def {Ω : Type*} [MeasurableSpace Ω]
    (W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)) (P : Measure Ω) (B : ℝ → Ω → ℝ) :
    IsContinuousTwoSidedBM W P B =
      ((∀ om, Continuous (fun x ↦ B x om)) ∧
        (∀ om, B 0 om = 0) ∧
        (∀ x, Measurable (B x)) ∧
        (∀ x, B x =ᵐ[P] W (signedIndicatorLp x))) := by rfl

/-- Equivalence characterization of `IsContinuousTwoSidedBM`. -/
@[simp]
theorem isContinuousTwoSidedBM_iff {Ω : Type*} [MeasurableSpace Ω]
    {W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} {B : ℝ → Ω → ℝ} :
    IsContinuousTwoSidedBM W P B ↔
      ((∀ om, Continuous (fun x ↦ B x om)) ∧
        (∀ om, B 0 om = 0) ∧
        (∀ x, Measurable (B x)) ∧
        (∀ x, B x =ᵐ[P] W (signedIndicatorLp x))) := by rfl

namespace IsContinuousTwoSidedBM

variable {Ω : Type*} [MeasurableSpace Ω]
  {W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} {B : ℝ → Ω → ℝ}

theorem continuous (hB : IsContinuousTwoSidedBM W P B) (om : Ω) : Continuous (fun x ↦ B x om) :=
  hB.1 om

theorem eval_zero (hB : IsContinuousTwoSidedBM W P B) (om : Ω) : B 0 om = 0 := hB.2.1 om

theorem measurable (hB : IsContinuousTwoSidedBM W P B) (x : ℝ) : Measurable (B x) := hB.2.2.1 x

theorem ae_eq (hB : IsContinuousTwoSidedBM W P B) (x : ℝ) : B x =ᵐ[P] W (signedIndicatorLp x) :=
  hB.2.2.2 x

theorem measurable_uncurry (hB : IsContinuousTwoSidedBM W P B) :
    Measurable (Function.uncurry B) :=
  measurable_uncurry_of_continuous_of_measurable hB.continuous hB.measurable

end IsContinuousTwoSidedBM

private def ratApprox (x : ℝ) (k : ℕ) : ℚ :=
  (⌊x * ((k : ℝ) + 1)⌋ : ℚ) / ((k : ℚ) + 1)

private lemma tendsto_ratApprox (x : ℝ) :
    Tendsto (fun k ↦ (ratApprox x k : ℝ)) atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hcast : (ratApprox x k : ℝ) = (⌊x * ((k : ℝ) + 1)⌋ : ℝ) / ((k : ℝ) + 1) := by
    simp [ratApprox]
  rw [Real.dist_eq, hcast]
  have h1 : (⌊x * ((k : ℝ) + 1)⌋ : ℝ) ≤ x * ((k : ℝ) + 1) := Int.floor_le _
  have h2 : x * ((k : ℝ) + 1) - 1 < (⌊x * ((k : ℝ) + 1)⌋ : ℝ) := Int.sub_one_lt_floor _
  have hdiff : |(⌊x * ((k : ℝ) + 1)⌋ : ℝ) / ((k : ℝ) + 1) - x| < 1 / ((k : ℝ) + 1) := by
    rw [abs_sub_lt_iff]
    constructor <;> [nlinarith [div_mul_cancel₀ (⌊x * ((k : ℝ) + 1)⌋ : ℝ) hk_pos.ne',
      div_mul_cancel₀ (1 : ℝ) hk_pos.ne'];
      nlinarith [div_mul_cancel₀ (⌊x * ((k : ℝ) + 1)⌋ : ℝ) hk_pos.ne',
      div_mul_cancel₀ (1 : ℝ) hk_pos.ne']]
  have hk1 : 1 / ((k : ℝ) + 1) ≤ ε := by
    rw [div_le_iff₀ hk_pos]
    have hN' : 1 / ε < (k : ℝ) + 1 := hN.trans_le (by exact_mod_cast (by omega : N ≤ k + 1))
    nlinarith [(div_lt_iff₀ hε).mp hN']
  linarith

/-- Existence of a continuous two-sided Brownian motion associated with any Gaussian white noise
`W` on `(Ω, P)`. -/
theorem exists_isContinuousTwoSidedBM {Ω : Type*} [MeasurableSpace Ω]
    {W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsGaussianWhiteNoise W P) :
    ∃ B, IsContinuousTwoSidedBM W P B := by
  classical
  have hW_iso := hW.isIsonormalProcess
  have : IsProbabilityMeasure P := hW_iso.isProbabilityMeasure
  let X_plus : ℝ≥0 → Ω → ℝ := fun t om ↦ W (signedIndicatorLp (t : ℝ)) om
  let X_minus : ℝ≥0 → Ω → ℝ := fun t om ↦ W (signedIndicatorLp (-(t : ℝ))) om
  have hPre_plus : ProbabilityTheory.IsPreBrownianReal X_plus P := by
    refine ProbabilityTheory.IsGaussianProcess.isPreBrownianReal_of_covariance
      (isGaussianProcess_of_isIsonormalProcess hW_iso (fun t : ℝ≥0 ↦ signedIndicatorLp (t : ℝ)))
      (fun t ↦ hW_iso.integral_eq_zero _) fun s t hst ↦ ?_
    have hcov : ProbabilityTheory.covariance (X_plus s) (X_plus t) P =
        ∫ om, X_plus s om * X_plus t om ∂P := by
      rw [ProbabilityTheory.covariance_eq_sub
        (hW_iso.memLp _ (p := 2) (by norm_num)) (hW_iso.memLp _ (p := 2) (by norm_num))]
      simp [X_plus, hW_iso.integral_eq_zero]
    rw [hcov, hW_iso.integral_mul,
      inner_signedIndicatorLp_nonneg s.coe_nonneg t.coe_nonneg,
      min_eq_left (by exact_mod_cast hst)]
  have hPre_minus : ProbabilityTheory.IsPreBrownianReal X_minus P := by
    refine ProbabilityTheory.IsGaussianProcess.isPreBrownianReal_of_covariance
      (isGaussianProcess_of_isIsonormalProcess hW_iso
        (fun t : ℝ≥0 ↦ signedIndicatorLp (-(t : ℝ))))
      (fun t ↦ hW_iso.integral_eq_zero _) fun s t hst ↦ ?_
    have hcov : ProbabilityTheory.covariance (X_minus s) (X_minus t) P =
        ∫ om, X_minus s om * X_minus t om ∂P := by
      rw [ProbabilityTheory.covariance_eq_sub
        (hW_iso.memLp _ (p := 2) (by norm_num)) (hW_iso.memLp _ (p := 2) (by norm_num))]
      simp [X_minus, hW_iso.integral_eq_zero]
    rw [hcov, hW_iso.integral_mul,
      inner_signedIndicatorLp_nonpos (neg_nonpos.mpr s.coe_nonneg) (neg_nonpos.mpr t.coe_nonneg)]
    simp only [neg_neg, min_eq_left (by exact_mod_cast hst : (s : ℝ) ≤ (t : ℝ))]
  let B_plus := hPre_plus.mk X_plus
  let B_minus := hPre_minus.mk X_minus
  let B₀ : ℝ → Ω → ℝ := fun x om ↦
    (B_plus (Real.toNNReal x) om - B_plus 0 om) + (B_minus (Real.toNNReal (-x)) om - B_minus 0 om)
  have hB₀_cont (om : Ω) : Continuous (fun x ↦ B₀ x om) := by
    refine (((hPre_plus.continuous_mk om).comp continuous_real_toNNReal).sub
      continuous_const).add
      (((hPre_minus.continuous_mk om).comp (continuous_real_toNNReal.comp continuous_neg)).sub
        continuous_const)
  have hB₀_ae (x : ℝ) : B₀ x =ᵐ[P] W (signedIndicatorLp x) := by
    have h0_plus : B_plus 0 =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(hPre_plus.ae_eq_mk 0).symm] with om hom
      simpa [X_plus] using hom
    have h0_minus : B_minus 0 =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(hPre_minus.ae_eq_mk 0).symm] with om hom
      simpa [X_minus] using hom
    by_cases hx : 0 ≤ x
    · have hnn : Real.toNNReal (-x) = 0 := Real.toNNReal_of_nonpos (neg_nonpos.mpr hx)
      filter_upwards [(hPre_plus.ae_eq_mk (Real.toNNReal x)).symm, h0_plus, h0_minus] with
        om h1 h2 h3
      have hx_coe : ((Real.toNNReal x : ℝ≥0) : ℝ) = x := Real.coe_toNNReal x hx
      dsimp only [B₀]
      rw [hnn, h2, h3, sub_zero, sub_zero, add_zero]
      dsimp only [B_plus]
      rw [h1]
      dsimp only [X_plus]
      rw [hx_coe]
    · have hx_lt : x < 0 := not_le.mp hx
      have hnn : Real.toNNReal x = 0 := Real.toNNReal_of_nonpos hx_lt.le
      filter_upwards [(hPre_minus.ae_eq_mk (Real.toNNReal (-x))).symm, h0_plus, h0_minus] with
        om h1 h2 h3
      have hx_coe : -((Real.toNNReal (-x) : ℝ≥0) : ℝ) = x := by
        rw [Real.coe_toNNReal (-x) (neg_nonneg.mpr hx_lt.le), neg_neg]
      dsimp only [B₀]
      rw [hnn, h2, h3, sub_zero, sub_zero, zero_add]
      dsimp only [B_minus]
      rw [h1]
      dsimp only [X_minus]
      rw [hx_coe]
  let N : Set Ω := ⋃ q : ℚ, {om | B₀ (q : ℝ) om ≠ W (signedIndicatorLp (q : ℝ)) om}
  have hN_null : P N = 0 := measure_iUnion_null fun q ↦ ae_iff.mp (hB₀_ae (q : ℝ))
  obtain ⟨E, hNE, hE_meas, hE_null⟩ := exists_measurable_superset_of_null hN_null
  let g (x : ℝ) (k : ℕ) (om : Ω) : EReal :=
    if om ∈ E then 0 else (W (signedIndicatorLp (ratApprox x k : ℝ)) om : EReal)
  let B (x : ℝ) (om : Ω) : ℝ := (Filter.liminf (fun k ↦ g x k om) atTop).toReal
  have hB_eq_of_notMem {om : Ω} (hom : om ∉ E) (x : ℝ) : B x om = B₀ x om := by
    have hg_eq : (fun k ↦ g x k om) = fun k ↦ (B₀ (ratApprox x k : ℝ) om : EReal) := by
      ext k
      dsimp only [g]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hom]
      have hq : B₀ (ratApprox x k : ℝ) om = W (signedIndicatorLp (ratApprox x k : ℝ)) om := by
        by_contra hne
        exact hom (hNE (Set.mem_iUnion.mpr ⟨ratApprox x k, hne⟩))
      rw [hq]
    have htend : Tendsto (fun k ↦ (B₀ (ratApprox x k : ℝ) om : EReal)) atTop
        (𝓝 (B₀ x om : EReal)) :=
      continuous_coe_real_ereal.continuousAt.tendsto.comp
        ((hB₀_cont om).tendsto x |>.comp (tendsto_ratApprox x))
    dsimp only [B]
    rw [hg_eq, htend.liminf_eq, EReal.toReal_coe]
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro om
    by_cases hom : om ∈ E
    · have hconst : (fun x ↦ B x om) = fun _ ↦ 0 := funext fun x ↦ by
        have hg0 : (fun k ↦ g x k om) = fun _ ↦ (0 : EReal) :=
          funext fun k ↦ ite_eq_left_iff.mpr fun h ↦ absurd hom h
        dsimp only [B]
        rw [hg0, Filter.liminf_const, EReal.toReal_zero]
      rw [hconst]; exact continuous_const
    · have heq : (fun x ↦ B x om) = fun x ↦ B₀ x om := funext (hB_eq_of_notMem hom)
      rw [heq]; exact hB₀_cont om
  · intro om
    by_cases hom : om ∈ E
    · have hg0 : (fun k ↦ g 0 k om) = fun _ ↦ (0 : EReal) :=
        funext fun k ↦ ite_eq_left_iff.mpr fun h ↦ absurd hom h
      dsimp only [B]
      rw [hg0, Filter.liminf_const, EReal.toReal_zero]
    · have hr0 : ∀ k, ratApprox 0 k = 0 := fun k ↦ by simp [ratApprox]
      have hg0 : (fun k ↦ g 0 k om) = fun _ ↦ (0 : EReal) := funext fun k ↦ by
        dsimp only [g]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hom, hr0, Rat.cast_zero,
          signedIndicatorLp_zero, map_zero, Pi.zero_apply, EReal.coe_zero]
      dsimp only [B]
      rw [hg0, Filter.liminf_const, EReal.toReal_zero]
  · intro x
    refine measurable_ereal_toReal.comp (Measurable.liminf fun k ↦ ?_)
    refine Measurable.ite hE_meas measurable_const ?_
    exact continuous_coe_real_ereal.measurable.comp (hW_iso.measurable _)
  · intro x
    filter_upwards [compl_mem_ae_iff.mpr hE_null, hB₀_ae x] with om hom hom_eq
    rw [hB_eq_of_notMem hom x, hom_eq]

/-- Mollified Gaussian white noise `W^{(n)}(x) := ∫ ρ_n'(x - y) B(y) dy`. -/
def mollifiedWhiteNoise {Ω : Type*} (ρ : ℕ → ℝ → ℝ) (B : ℝ → Ω → ℝ)
    (n : ℕ) (x : ℝ) (om : Ω) : ℝ :=
  ∫ y, deriv (ρ n) (x - y) * B y om

/-- Definitional expansion of `mollifiedWhiteNoise`. -/
theorem mollifiedWhiteNoise_def {Ω : Type*} (ρ : ℕ → ℝ → ℝ) (B : ℝ → Ω → ℝ)
    (n : ℕ) (x : ℝ) :
    mollifiedWhiteNoise ρ B n x = fun om ↦ ∫ y, deriv (ρ n) (x - y) * B y om := by rfl

/-- Pointwise evaluation of `mollifiedWhiteNoise`. -/
@[simp]
theorem mollifiedWhiteNoise_apply {Ω : Type*} (ρ : ℕ → ℝ → ℝ) (B : ℝ → Ω → ℝ)
    (n : ℕ) (x : ℝ) (om : Ω) :
    mollifiedWhiteNoise ρ B n x om = ∫ y, deriv (ρ n) (x - y) * B y om := by rfl

private lemma mollifiedWhiteNoise_eq_convolution {Ω : Type*} (ρ : ℕ → ℝ → ℝ) (B : ℝ → Ω → ℝ)
    (n : ℕ) (om : Ω) :
    (fun x ↦ mollifiedWhiteNoise ρ B n x om) =
      (fun y ↦ B y om) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] deriv (ρ n) := by
  ext x
  simp [mollifiedWhiteNoise_apply, convolution, ContinuousLinearMap.lsmul_apply, mul_comm]

/-- For every sample path `om`, `x ↦ mollifiedWhiteNoise ρ B n x om` is `C^∞`. -/
theorem mollifiedWhiteNoise_contDiff {Ω : Type*} [MeasurableSpace Ω]
    {ρ : ℕ → ℝ → ℝ} (hρ : IsMollifierSeq ρ)
    {W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} {B : ℝ → Ω → ℝ}
    (hB : IsContinuousTwoSidedBM W P B) (n : ℕ) (om : Ω) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ mollifiedWhiteNoise ρ B n x om) := by
  rw [mollifiedWhiteNoise_eq_convolution]
  have hderiv_diff : ContDiff ℝ (⊤ : ℕ∞) (deriv (ρ n)) :=
    (contDiff_infty_iff_deriv.mp (hρ.contDiff n)).2
  have hderiv_supp : HasCompactSupport (deriv (ρ n)) := (hρ.hasCompactSupport n).deriv
  exact hderiv_supp.contDiff_convolution_right (L := ContinuousLinearMap.lsmul ℝ ℝ)
    (hB.continuous om).locallyIntegrable hderiv_diff

/-- For every sample path `om`, `x ↦ mollifiedWhiteNoise ρ B n x om` is `C^2`. -/
theorem mollifiedWhiteNoise_contDiff_two {Ω : Type*} [MeasurableSpace Ω]
    {ρ : ℕ → ℝ → ℝ} (hρ : IsMollifierSeq ρ)
    {W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} {B : ℝ → Ω → ℝ}
    (hB : IsContinuousTwoSidedBM W P B) (n : ℕ) (om : Ω) :
    ContDiff ℝ 2 (fun x ↦ mollifiedWhiteNoise ρ B n x om) :=
  (mollifiedWhiteNoise_contDiff hρ hB n om).of_le (by simp)

/-- Every shifted mollifier `y ↦ ρ n (x - y)` belongs to `L^2(ℝ)`. -/
theorem memLp_mollifier_sub {ρ : ℕ → ℝ → ℝ} (hρ : IsMollifierSeq ρ) (n : ℕ) (x : ℝ) :
    MemLp (fun y ↦ ρ n (x - y)) 2 (volume : Measure ℝ) :=
  ((hρ.continuous n).comp (continuous_const.sub continuous_id)).memLp_of_hasCompactSupport
    ((hρ.hasCompactSupport n).comp_homeomorph (Homeomorph.subLeft x))

/-! #### Integration by parts and Stochastic Fubini -/

private lemma integral_neg_deriv_mul_inner_signedIndicatorLp {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (h : Lp ℝ 2 (volume : Measure ℝ)) :
    ∫ z, (-deriv g z) * inner ℝ (signedIndicatorLp z) h =
      inner ℝ (((hg.continuous).memLp_of_hasCompactSupport hgc).toLp g) h := by
  obtain ⟨R₀, hR₀⟩ := hgc.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let R : ℝ := max R₀ 1 + 1
  have hR_pos : 0 < R := by positivity
  have hR_gt : R₀ < R := by simp only [R]; linarith [le_max_left R₀ 1]
  have hsupp_g : tsupport g ⊆ Set.Ioo (-R) R := fun z hz ↦ by
    have hdist : |z| ≤ R₀ := by simpa [Real.dist_eq] using Metric.mem_closedBall.mp (hR₀ hz)
    exact abs_lt.mp (hdist.trans_lt hR_gt)
  have hsupp_dg : tsupport (deriv g) ⊆ Set.Ioo (-R) R :=
    (tsupport_deriv_subset).trans hsupp_g
  have hg_zero_pos : g R = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
    (hsupp_g hmem).2.ne rfl
  have hg_zero_neg : g (-R) = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
    (hsupp_g hmem).1.ne rfl
  have hdg_zero_out :
      ∀ z ∉ Set.Ioc (-R) R, (-deriv g z) * inner ℝ (signedIndicatorLp z) h = 0 := by
    intro z hz
    have hz_tsupp : z ∉ tsupport (deriv g) := fun hmem ↦
      hz ⟨(hsupp_dg hmem).1, (hsupp_dg hmem).2.le⟩
    simp [image_eq_zero_of_notMem_tsupport hz_tsupp]
  have hg_zero_out : ∀ z ∉ Set.Ioc (-R) R, g z * h z = 0 := by
    intro z hz
    have hz_tsupp : z ∉ tsupport g := fun hmem ↦
      hz ⟨(hsupp_g hmem).1, (hsupp_g hmem).2.le⟩
    simp [image_eq_zero_of_notMem_tsupport hz_tsupp]
  have hdg_cont : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (-R) 0)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hh_int_pos : IntegrableOn (fun u : ℝ ↦ h u) (Set.Ioc 0 R) volume :=
    ((Lp.memLp h).restrict (Set.Ioc 0 R)).integrable one_le_two
  have hh_int_neg : IntegrableOn (fun u : ℝ ↦ h u) (Set.Ioc (-R) 0) volume :=
    ((Lp.memLp h).restrict (Set.Ioc (-R) 0)).integrable one_le_two
  have hdg_int_pos : IntegrableOn (fun z : ℝ ↦ -deriv g z) (Set.Ioc 0 R) volume :=
    (hdg_cont.neg.continuousOn).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hdg_int_neg : IntegrableOn (fun z : ℝ ↦ -deriv g z) (Set.Ioc (-R) 0) volume :=
    (hdg_cont.neg.continuousOn).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hR_pos_piece :
      ∫ z in Set.Ioc 0 R, (-deriv g z) * inner ℝ (signedIndicatorLp z) h =
        ∫ u in Set.Ioc 0 R, g u * h u := by
    have heq_in (z : ℝ) (hz : z ∈ Set.Ioc 0 R) :
        inner ℝ (signedIndicatorLp z) h =
          ∫ u in Set.Ioc 0 R, (Set.Iic z).indicator (fun u ↦ h u) u := by
      rw [inner_signedIndicatorLp_eq_intervalIntegral, intervalIntegral.integral_of_le hz.1.le,
        MeasureTheory.setIntegral_indicator measurableSet_Iic]
      congr 2; ext u
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
      exact ⟨fun ⟨h0, huz⟩ ↦ ⟨⟨h0, huz.trans hz.2⟩, huz⟩, fun ⟨⟨h0, _⟩, huz⟩ ↦ ⟨h0, huz⟩⟩
    have hprod_int :
        Integrable (fun p : ℝ × ℝ ↦
          Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (fun p ↦ (-deriv g p.1) * h p.2) p)
          ((volume.restrict (Set.Ioc 0 R)).prod (volume.restrict (Set.Ioc 0 R))) :=
      (hdg_int_pos.mul_prod hh_int_pos).indicator (measurableSet_le measurable_snd measurable_fst)
    calc ∫ z in Set.Ioc 0 R, (-deriv g z) * inner ℝ (signedIndicatorLp z) h
        = ∫ z in Set.Ioc 0 R, ∫ u in Set.Ioc 0 R,
            Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (fun p ↦ (-deriv g p.1) * h p.2) (z, u) := by
          refine setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ?_
          rw [heq_in z hz, ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
          by_cases huz : u ≤ z <;> simp [Set.indicator, huz]
      _ = ∫ u in Set.Ioc 0 R, ∫ z in Set.Ioc 0 R,
            Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (fun p ↦ (-deriv g p.1) * h p.2) (z, u) := by
          rw [← MeasureTheory.integral_prod _ hprod_int,
            MeasureTheory.integral_prod_symm _ hprod_int]
      _ = ∫ u in Set.Ioc 0 R, g u * h u := by
          refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
          have hin : (∫ z in Set.Ioc 0 R,
              Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (fun p ↦ (-deriv g p.1) * h p.2) (z, u)) =
              (∫ z in Set.Ioc u R, -deriv g z) * h u := by
            have h_ind : (fun z ↦ Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1}
                (fun p ↦ (-deriv g p.1) * h p.2) (z, u)) =
                (Set.Ici u).indicator (fun z ↦ (-deriv g z) * h u) := by
              ext z; by_cases huz : u ≤ z <;> simp [Set.indicator, huz]
            have h1 : Set.Ioc 0 R ∩ Set.Ici u = Set.Icc u R := by
              ext z; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
              exact ⟨fun ⟨⟨_, hzR⟩, huz⟩ ↦ ⟨huz, hzR⟩,
                fun ⟨huz, hzR⟩ ↦ ⟨⟨hu.1.trans_le huz, hzR⟩, huz⟩⟩
            rw [h_ind, MeasureTheory.setIntegral_indicator measurableSet_Ici, h1,
              integral_Icc_eq_integral_Ioc, integral_mul_const]
          rw [hin, ← intervalIntegral.integral_of_le hu.2, intervalIntegral.integral_neg,
            intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hg.differentiable one_ne_zero x)
              (hdg_cont.continuousOn.intervalIntegrable),
            hg_zero_pos, zero_sub, neg_neg]
  have hR_neg_piece :
      ∫ z in Set.Ioc (-R) 0, (-deriv g z) * inner ℝ (signedIndicatorLp z) h =
        ∫ u in Set.Ioc (-R) 0, g u * h u := by
    have heq_in (z : ℝ) (hz : z ∈ Set.Ioc (-R) 0) :
        inner ℝ (signedIndicatorLp z) h =
          ∫ u in Set.Ioc (-R) 0, (Set.Ioi z).indicator (fun u ↦ -h u) u := by
      rw [inner_signedIndicatorLp_eq_intervalIntegral, intervalIntegral.integral_of_ge hz.2,
        ← integral_neg, MeasureTheory.setIntegral_indicator measurableSet_Ioi]
      congr 2; ext u
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
      exact ⟨fun ⟨hzu, hu0⟩ ↦ ⟨⟨hz.1.trans hzu, hu0⟩, hzu⟩, fun ⟨⟨_, hu0⟩, hzu⟩ ↦ ⟨hzu, hu0⟩⟩
    have hprod_int :
        Integrable (fun p : ℝ × ℝ ↦
          Set.indicator {p : ℝ × ℝ | p.1 < p.2} (fun p ↦ (-deriv g p.1) * (-h p.2)) p)
          ((volume.restrict (Set.Ioc (-R) 0)).prod (volume.restrict (Set.Ioc (-R) 0))) :=
      (hdg_int_neg.mul_prod hh_int_neg.neg).indicator
        (measurableSet_lt measurable_fst measurable_snd)
    calc ∫ z in Set.Ioc (-R) 0, (-deriv g z) * inner ℝ (signedIndicatorLp z) h
        = ∫ z in Set.Ioc (-R) 0, ∫ u in Set.Ioc (-R) 0,
            Set.indicator {p : ℝ × ℝ | p.1 < p.2}
              (fun p ↦ (-deriv g p.1) * (-h p.2)) (z, u) := by
          refine setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ?_
          rw [heq_in z hz, ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
          by_cases hzu : z < u <;> simp [Set.indicator, hzu]
      _ = ∫ u in Set.Ioc (-R) 0, ∫ z in Set.Ioc (-R) 0,
            Set.indicator {p : ℝ × ℝ | p.1 < p.2}
              (fun p ↦ (-deriv g p.1) * (-h p.2)) (z, u) := by
          rw [← MeasureTheory.integral_prod _ hprod_int,
            MeasureTheory.integral_prod_symm _ hprod_int]
      _ = ∫ u in Set.Ioc (-R) 0, g u * h u := by
          refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
          have hin : (∫ z in Set.Ioc (-R) 0,
              Set.indicator {p : ℝ × ℝ | p.1 < p.2}
                (fun p ↦ (-deriv g p.1) * (-h p.2)) (z, u)) =
              (∫ z in Set.Ioc (-R) u, -deriv g z) * (-h u) := by
            have h_ind : (fun z ↦ Set.indicator {p : ℝ × ℝ | p.1 < p.2}
                (fun p ↦ (-deriv g p.1) * (-h p.2)) (z, u)) =
                (Set.Iio u).indicator (fun z ↦ (-deriv g z) * (-h u)) := by
              ext z; by_cases hzu : z < u <;> simp [Set.indicator, hzu]
            have h1 : Set.Ioc (-R) 0 ∩ Set.Iio u = Set.Ioo (-R) u := by
              ext z; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iio, Set.mem_Ioo]
              exact ⟨fun ⟨⟨hzR, _⟩, hzu⟩ ↦ ⟨hzR, hzu⟩,
                fun ⟨hzR, hzu⟩ ↦ ⟨⟨hzR, hzu.le.trans hu.2⟩, hzu⟩⟩
            rw [h_ind, MeasureTheory.setIntegral_indicator measurableSet_Iio, h1,
              ← MeasureTheory.integral_Ioc_eq_integral_Ioo, integral_mul_const]
          rw [hin, ← intervalIntegral.integral_of_le hu.1.le, intervalIntegral.integral_neg,
            intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hg.differentiable one_ne_zero x)
              (hdg_cont.continuousOn.intervalIntegrable),
            hg_zero_neg, sub_zero]
          ring
  have hinner_cont : Continuous (fun z : ℝ ↦ inner ℝ (signedIndicatorLp z) h) := by
    have heq : (fun z : ℝ ↦ inner ℝ (signedIndicatorLp z) h) = fun z ↦ ∫ u in (0 : ℝ)..z, h u :=
      funext fun z ↦ inner_signedIndicatorLp_eq_intervalIntegral z h
    have hloc := (Lp.memLp h).locallyIntegrable one_le_two
    rw [heq]
    exact intervalIntegral.continuous_primitive (fun a b ↦
      ⟨(hloc.integrableOn_isCompact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self,
        (hloc.integrableOn_isCompact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self⟩) 0
  have hLHS_int_neg :
      IntegrableOn (fun z ↦ (-deriv g z) * inner ℝ (signedIndicatorLp z) h)
        (Set.Ioc (-R) 0) volume :=
    (hdg_cont.neg.mul hinner_cont).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hLHS_int_pos :
      IntegrableOn (fun z ↦ (-deriv g z) * inner ℝ (signedIndicatorLp z) h)
        (Set.Ioc 0 R) volume :=
    (hdg_cont.neg.mul hinner_cont).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hgLp_mem : MemLp g 2 (volume : Measure ℝ) :=
    hg.continuous.memLp_of_hasCompactSupport hgc
  have hgh_int : Integrable (fun u ↦ g u * h u) volume := hgLp_mem.integrable_mul (Lp.memLp h)
  have h_union : Set.Ioc (-R) 0 ∪ Set.Ioc 0 R = Set.Ioc (-R) R :=
    Set.Ioc_union_Ioc_eq_Ioc (neg_nonpos.mpr hR_pos.le) hR_pos.le
  have h_disj : Disjoint (Set.Ioc (-R) 0) (Set.Ioc 0 R) := Set.Ioc_disjoint_Ioc_of_le le_rfl
  have h_eq_int : ∫ z, (-deriv g z) * inner ℝ (signedIndicatorLp z) h = ∫ u, g u * h u := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hdg_zero_out, ← h_union,
      setIntegral_union h_disj measurableSet_Ioc hLHS_int_neg hLHS_int_pos,
      hR_neg_piece, hR_pos_piece,
      ← setIntegral_union h_disj measurableSet_Ioc hgh_int.integrableOn hgh_int.integrableOn,
      h_union, setIntegral_eq_integral_of_forall_compl_eq_zero hg_zero_out]
  rw [h_eq_int, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hgLp_mem.coeFn_toLp] with u hu
  rw [RCLike.inner_apply, conj_trivial, hu, mul_comm]

private lemma lintegral_enorm_mul_le_of_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f u v : Ω → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf_bd : ∀ om, ‖f om‖ ≤ c * (|u om| * |v om|))
    (hu : Integrable (fun om ↦ u om ^ 2) P) (hv : Integrable (fun om ↦ v om ^ 2) P) :
    ∫⁻ om, ‖f om‖ₑ ∂P ≤ ENNReal.ofReal (c * (∫ om, u om ^ 2 ∂P + ∫ om, v om ^ 2 ∂P)) := by
  have hdom_int : Integrable (fun om ↦ c * (u om ^ 2 + v om ^ 2)) P := (hu.add hv).const_mul c
  have hdom_le : ∀ om, ‖f om‖ₑ ≤ ENNReal.ofReal (c * (u om ^ 2 + v om ^ 2)) := fun om ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs]
    refine ENNReal.ofReal_le_ofReal ((hf_bd om).trans (mul_le_mul_of_nonneg_left ?_ hc))
    nlinarith [sq_nonneg (|u om| - |v om|), sq_abs (u om), sq_abs (v om),
      abs_nonneg (u om), abs_nonneg (v om)]
  have hdom_eq : ∫⁻ om, ENNReal.ofReal (c * (u om ^ 2 + v om ^ 2)) ∂P =
      ENNReal.ofReal (c * (∫ om, u om ^ 2 ∂P + ∫ om, v om ^ 2 ∂P)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hdom_int
        (.of_forall fun _ ↦ mul_nonneg hc (by positivity)),
      integral_const_mul, integral_add hu hv]
  exact (lintegral_mono hdom_le).trans hdom_eq.le

/-- Wiener integration by parts: for any compactly supported `C^1` function `g : ℝ → ℝ` and
continuous two-sided Brownian motion `B` associated with `W`,
`∫ (-g'(z)) B(z) dz =ᵐ[P] W(g)`. -/
theorem integral_neg_deriv_mul_B_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    {W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsGaussianWhiteNoise W P) {B : ℝ → Ω → ℝ} (hB : IsContinuousTwoSidedBM W P B)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    (fun om ↦ ∫ z, (-deriv g z) * B z om) =ᵐ[P]
      W ((hg.continuous.memLp_of_hasCompactSupport hgc).toLp g) := by
  have hW_iso := hW.isIsonormalProcess
  have : IsProbabilityMeasure P := hW_iso.isProbabilityMeasure
  obtain ⟨R₀, hR₀⟩ := hgc.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let R : ℝ := max R₀ 1 + 1
  have hR_pos : 0 < R := by positivity
  let I : Set ℝ := Set.Icc (-R) R
  have hsupp_dg : tsupport (deriv g) ⊆ I := fun z hz ↦ by
    have hz1 : z ∈ tsupport g := tsupport_deriv_subset hz
    have hdist : |z| ≤ R₀ := by simpa [Real.dist_eq] using Metric.mem_closedBall.mp (hR₀ hz1)
    exact abs_le.mp (hdist.trans (by simp only [R]; linarith [le_max_left R₀ 1]))
  let gLp : Lp ℝ 2 (volume : Measure ℝ) :=
    (hg.continuous.memLp_of_hasCompactSupport hgc).toLp g
  let X (om : Ω) : ℝ := ∫ z, (-deriv g z) * B z om
  let Y (om : Ω) : ℝ := W gLp om
  have hsetInt (F : ℝ → ℝ) : ∫ z in I, (-deriv g z) * F z = ∫ z, (-deriv g z) * F z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      simp [image_eq_zero_of_notMem_tsupport (fun hmem ↦ hz (hsupp_dg hmem))]
  let μI : Measure ℝ := volume.restrict I
  have : IsFiniteMeasure μI := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have hX_eq (om : Ω) : X om = ∫ z, (-deriv g z) * B z om ∂μI := (hsetInt (fun z ↦ B z om)).symm
  have hdg_cont : Continuous (fun z ↦ -deriv g z) := (hg.continuous_deriv le_rfl).neg
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hdg_cont.continuousOn
  let C : ℝ := max C₀ 0
  have hC_nonneg : 0 ≤ C := le_max_right C₀ 0
  have hC_bd : ∀ z ∈ I, ‖-deriv g z‖ ≤ C := fun z hz ↦ (hC₀ z hz).trans (le_max_left C₀ 0)
  have hB_mul_ae (z₁ z₂ : ℝ) : (fun om ↦ B z₁ om * B z₂ om) =ᵐ[P]
      fun om ↦ W (signedIndicatorLp z₁) om * W (signedIndicatorLp z₂) om :=
    (hB.ae_eq z₁).mul (hB.ae_eq z₂)
  have hB_int_mul (z₁ z₂ : ℝ) : Integrable (fun om ↦ B z₁ om * B z₂ om) P :=
    (hW_iso.integrable_mul _ _).congr (hB_mul_ae z₁ z₂).symm
  have hB_sq_int_ble (z : ℝ) : Integrable (fun om ↦ B z om ^ 2) P :=
    (hB_int_mul z z).congr (.of_forall fun om ↦ by simp [sq])
  have hY_sq_int : Integrable (fun om ↦ Y om ^ 2) P :=
    (hW_iso.integrable_mul gLp gLp).congr (.of_forall fun om ↦ by simp [Y, sq])
  have hY_sq_eq : ∫ om, Y om ^ 2 ∂P = ‖gLp‖ ^ 2 := by
    dsimp only [Y]; exact hW_iso.integral_sq gLp
  have hB_sq_int (z : ℝ) : ∫ om, B z om ^ 2 ∂P = |z| := by
    have hsq_ae : (fun om ↦ B z om ^ 2) =ᵐ[P] fun om ↦ W (signedIndicatorLp z) om ^ 2 :=
      (hB.ae_eq z).mono fun _ h ↦ by dsimp only; rw [h]
    rw [integral_congr_ae hsq_ae, hW_iso.integral_sq, norm_sq_signedIndicatorLp]
  have hB_mul_eq (z₁ z₂ : ℝ) :
      ∫ om, B z₁ om * B z₂ om ∂P = inner ℝ (signedIndicatorLp z₁) (signedIndicatorLp z₂) := by
    rw [integral_congr_ae (hB_mul_ae z₁ z₂), hW_iso.integral_mul]
  have hBY_mul_eq (z : ℝ) :
      ∫ om, B z om * Y om ∂P = inner ℝ (signedIndicatorLp z) gLp := by
    have hmul_ae : (fun om ↦ B z om * Y om) =ᵐ[P]
        fun om ↦ W (signedIndicatorLp z) om * W gLp om :=
      (hB.ae_eq z).mono fun _ h ↦ by dsimp only [Y]; rw [h]
    rw [integral_congr_ae hmul_ae, hW_iso.integral_mul]
  let fXY (p : ℝ × Ω) : ℝ := (-deriv g p.1) * B p.1 p.2 * Y p.2
  have hfXY_meas : Measurable fXY :=
    ((hdg_cont.measurable.comp measurable_fst).mul
      (hB.measurable_uncurry)).mul ((hW_iso.measurable gLp).comp measurable_snd)
  have hfXY_fin : ∫⁻ p, ‖fXY p‖ₑ ∂(μI.prod P) < ⊤ := by
    rw [MeasureTheory.lintegral_prod _ hfXY_meas.eNorm.aemeasurable]
    have hle : ∀ᵐ z ∂μI, ∫⁻ om, ‖fXY (z, om)‖ₑ ∂P ≤ ENNReal.ofReal (C * (R + ‖gLp‖ ^ 2)) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
      refine (lintegral_enorm_mul_le_of_bound hC_nonneg (fun om ↦ ?_) (hB_sq_int_ble z)
        hY_sq_int).trans (ENNReal.ofReal_le_ofReal ?_)
      · simpa [fXY, norm_mul, Real.norm_eq_abs, mul_assoc] using
          mul_le_mul_of_nonneg_right (hC_bd z hz) (by positivity : 0 ≤ |B z om| * |Y om|)
      · rw [hB_sq_int z, hY_sq_eq]
        exact mul_le_mul_of_nonneg_left (add_le_add (abs_le.mpr hz) le_rfl) hC_nonneg
    calc ∫⁻ z, ∫⁻ om, ‖fXY (z, om)‖ₑ ∂P ∂μI
        ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (C * (R + ‖gLp‖ ^ 2)) ∂μI := lintegral_mono_ae hle
      _ = ENNReal.ofReal (C * (R + ‖gLp‖ ^ 2)) * μI Set.univ := lintegral_const _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μI _)
  have hfXY_int : Integrable fXY (μI.prod P) := ⟨hfXY_meas.aestronglyMeasurable, hfXY_fin⟩
  let fXX (p : (ℝ × ℝ) × Ω) : ℝ :=
    ((-deriv g p.1.1) * B p.1.1 p.2) * ((-deriv g p.1.2) * B p.1.2 p.2)
  have hfXX_meas : Measurable fXX :=
    ((hdg_cont.measurable.comp (measurable_fst.comp measurable_fst)).mul
      (hB.measurable_uncurry.comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).mul
      ((hdg_cont.measurable.comp (measurable_snd.comp measurable_fst)).mul
        (hB.measurable_uncurry.comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have hfXX_fin : ∫⁻ p, ‖fXX p‖ₑ ∂((μI.prod μI).prod P) < ⊤ := by
    rw [MeasureTheory.lintegral_prod _ hfXX_meas.eNorm.aemeasurable]
    have hae : ∀ᵐ p ∂(μI.prod μI), p ∈ I ×ˢ I := by
      simp only [μI, MeasureTheory.Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
    have hle : ∀ᵐ p ∂(μI.prod μI),
        ∫⁻ om, ‖fXX (p, om)‖ₑ ∂P ≤ ENNReal.ofReal (C * C * (R + R)) := by
      filter_upwards [hae] with p hp
      refine (lintegral_enorm_mul_le_of_bound (mul_nonneg hC_nonneg hC_nonneg) (fun om ↦ ?_)
        (hB_sq_int_ble p.1) (hB_sq_int_ble p.2)).trans (ENNReal.ofReal_le_ofReal ?_)
      · rw [show ‖fXX (p, om)‖ = (‖-deriv g p.1‖ * ‖-deriv g p.2‖) * (|B p.1 om| * |B p.2 om|)
            by simp only [fXX, norm_mul, Real.norm_eq_abs]; ring]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hC_bd p.1 hp.1) (hC_bd p.2 hp.2) (norm_nonneg _) hC_nonneg)
          (by positivity)
      · rw [hB_sq_int p.1, hB_sq_int p.2]
        exact mul_le_mul_of_nonneg_left (add_le_add (abs_le.mpr hp.1) (abs_le.mpr hp.2))
          (mul_nonneg hC_nonneg hC_nonneg)
    calc ∫⁻ p, ∫⁻ om, ‖fXX (p, om)‖ₑ ∂P ∂(μI.prod μI)
        ≤ ∫⁻ _ : ℝ × ℝ, ENNReal.ofReal (C * C * (R + R)) ∂(μI.prod μI) := lintegral_mono_ae hle
      _ = ENNReal.ofReal (C * C * (R + R)) * (μI.prod μI) Set.univ := lintegral_const _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (μI.prod μI) _)
  have hfXX_int : Integrable fXX ((μI.prod μI).prod P) :=
    ⟨hfXX_meas.aestronglyMeasurable, hfXX_fin⟩
  have hXY_int : Integrable (fun om ↦ X om * Y om) P := by
    have hint := hfXY_int.integral_prod_right
    have heq : (fun om ↦ ∫ z, fXY (z, om) ∂μI) = fun om ↦ X om * Y om := by
      ext om; simp only [fXY, integral_mul_const, hX_eq om]
    rwa [heq] at hint
  have hXX_int : Integrable (fun om ↦ X om * X om) P := by
    have hint := hfXX_int.integral_prod_right
    have heq : (fun om ↦ ∫ p, fXX (p, om) ∂(μI.prod μI)) = fun om ↦ X om * X om := by
      ext om; simp only [fXX]
      rw [MeasureTheory.integral_prod_mul (fun z ↦ -deriv g z * B z om)
        (fun z ↦ -deriv g z * B z om), hX_eq om]
    rwa [heq] at hint
  have hYY_int : Integrable (fun om ↦ Y om * Y om) P := hW_iso.integrable_mul gLp gLp
  have hXY_eq : ∫ om, X om * Y om ∂P = ‖gLp‖ ^ 2 := by
    have heq1 : ∫ om, X om * Y om ∂P = ∫ om, ∫ z, fXY (z, om) ∂μI ∂P := by
      congr 1; ext om; simp only [fXY, integral_mul_const, hX_eq om]
    rw [heq1, ← MeasureTheory.integral_prod_symm _ hfXY_int,
      MeasureTheory.integral_prod _ hfXY_int]
    have heq2 : (fun z ↦ ∫ om, fXY (z, om) ∂P) =
        fun z ↦ (-deriv g z) * inner ℝ (signedIndicatorLp z) gLp := by
      ext z; simp only [fXY, mul_assoc, integral_const_mul, hBY_mul_eq z]
    rw [heq2, hsetInt, integral_neg_deriv_mul_inner_signedIndicatorLp hg hgc gLp,
      real_inner_self_eq_norm_sq]
  have hXX_eq : ∫ om, X om * X om ∂P = ‖gLp‖ ^ 2 := by
    have heq1 : ∫ om, X om * X om ∂P = ∫ om, ∫ p, fXX (p, om) ∂(μI.prod μI) ∂P := by
      congr 1; ext om; simp only [fXX]
      rw [MeasureTheory.integral_prod_mul (fun z ↦ -deriv g z * B z om)
        (fun z ↦ -deriv g z * B z om), hX_eq om]
    rw [heq1, ← MeasureTheory.integral_prod_symm _ hfXX_int,
      MeasureTheory.integral_prod _ hfXX_int,
      MeasureTheory.integral_prod _ hfXX_int.integral_prod_left]
    have hinner1 : (fun z₁ ↦ ∫ z₂, ∫ om, fXX ((z₁, z₂), om) ∂P ∂μI) =
        fun z₁ ↦ (-deriv g z₁) * inner ℝ (signedIndicatorLp z₁) gLp := by
      ext z₁
      have heq_z2 : (fun z₂ ↦ ∫ om, fXX ((z₁, z₂), om) ∂P) =
          fun z₂ ↦ (-deriv g z₁) * ((-deriv g z₂) *
            inner ℝ (signedIndicatorLp z₂) (signedIndicatorLp z₁)) := by
        ext z₂
        have hfac : (fun om ↦ fXX ((z₁, z₂), om)) =
            fun om ↦ (-deriv g z₁ * -deriv g z₂) * (B z₁ om * B z₂ om) := by
          ext om; simp only [fXX]; ring
        rw [hfac, integral_const_mul, hB_mul_eq z₁ z₂, real_inner_comm]
        ring
      rw [heq_z2, integral_const_mul, hsetInt,
        integral_neg_deriv_mul_inner_signedIndicatorLp hg hgc (signedIndicatorLp z₁),
        real_inner_comm]
    rw [hinner1, hsetInt, integral_neg_deriv_mul_inner_signedIndicatorLp hg hgc gLp,
      real_inner_self_eq_norm_sq]
  have hdiff_eq : (fun om ↦ (X om - Y om) ^ 2) =
      fun om ↦ X om * X om - 2 * (X om * Y om) + Y om * Y om := by ext om; ring
  have hXY2_int : Integrable (fun om ↦ X om * X om - 2 * (X om * Y om)) P :=
    hXX_int.sub (hXY_int.const_mul 2)
  have hdiff_int : Integrable (fun om ↦ (X om - Y om) ^ 2) P := by
    rw [hdiff_eq]; exact hXY2_int.add hYY_int
  have hdiff_zero : ∫ om, (X om - Y om) ^ 2 ∂P = 0 := by
    rw [hdiff_eq, integral_add hXY2_int hYY_int, integral_sub hXX_int (hXY_int.const_mul 2),
      integral_const_mul, hXX_eq, hXY_eq,
      show ∫ om, Y om * Y om ∂P = ‖gLp‖ ^ 2 by simpa [sq] using hY_sq_eq]
    ring
  have hae_sq : (fun om ↦ (X om - Y om) ^ 2) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun om ↦ sq_nonneg _) hdiff_int).mp hdiff_zero
  filter_upwards [hae_sq] with om hom
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hom)

/-- Mollified white noise agrees almost surely with evaluating `W` on the shifted mollifier. -/
theorem mollifiedWhiteNoise_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    {ρ : ℕ → ℝ → ℝ} (hρ : IsMollifierSeq ρ)
    {W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsGaussianWhiteNoise W P) {B : ℝ → Ω → ℝ} (hB : IsContinuousTwoSidedBM W P B)
    (n : ℕ) (x : ℝ) :
    (fun om ↦ mollifiedWhiteNoise ρ B n x om) =ᵐ[P]
      W ((memLp_mollifier_sub hρ n x).toLp (fun y ↦ ρ n (x - y))) := by
  let g : ℝ → ℝ := fun y ↦ ρ n (x - y)
  have hg : ContDiff ℝ 1 g :=
    ((hρ.contDiff n).of_le (by simp)).comp (contDiff_const.sub contDiff_id)
  have hgc : HasCompactSupport g :=
    (hρ.hasCompactSupport n).comp_homeomorph (Homeomorph.subLeft x)
  have hderiv : ∀ y, -deriv g y = deriv (ρ n) (x - y) := fun y ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ x - t) (-1) y := (hasDerivAt_id y).const_sub x
    have hd2 : HasDerivAt (ρ n) (deriv (ρ n) (x - y)) (x - y) :=
      ((hρ.contDiff n).differentiable (by simp) (x - y)).hasDerivAt
    have hd : HasDerivAt g (deriv (ρ n) (x - y) * (-1)) y := hd2.comp y hd1
    rw [hd.deriv]
    ring
  have h_eq :
      (fun om ↦ mollifiedWhiteNoise ρ B n x om) = fun om ↦ ∫ y, (-deriv g y) * B y om := by
    ext om
    simp only [mollifiedWhiteNoise_apply, hderiv]
  rw [h_eq]
  exact integral_neg_deriv_mul_B_ae_eq hW hB hg hgc

/-- **Stochastic Fubini**: integrating a compactly supported `L^1` kernel `k` against mollified
white noise agrees `P`-almost surely with `W (mollifyKernel k (ρ n))`. -/
theorem integral_mul_mollifiedWhiteNoise_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    {ρ : ℕ → ℝ → ℝ} (hρ : IsMollifierSeq ρ)
    {W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsGaussianWhiteNoise W P) {B : ℝ → Ω → ℝ} (hB : IsContinuousTwoSidedBM W P B)
    (n : ℕ) {k : ℝ → ℝ} (hk : Integrable k volume) (hkc : HasCompactSupport k) :
    (fun om ↦ ∫ y, k y * mollifiedWhiteNoise ρ B n y om) =ᵐ[P]
      W ((mollifyKernel_memLp 2 hk hkc (hρ.contDiff n) (hρ.hasCompactSupport n)).toLp
        (mollifyKernel k (ρ n))) := by
  have hmoll_diff : ContDiff ℝ (⊤ : ℕ∞) (mollifyKernel k (ρ n)) :=
    (mollifyKernel_contDiff hk hkc (hρ.contDiff n) (hρ.hasCompactSupport n)).1
  have hmoll_supp : HasCompactSupport (mollifyKernel k (ρ n)) :=
    (mollifyKernel_contDiff hk hkc (hρ.contDiff n) (hρ.hasCompactSupport n)).2
  have hderiv_moll (z : ℝ) :
      -deriv (mollifyKernel k (ρ n)) z = ∫ y, k y * deriv (ρ n) (y - z) := by
    let ρneg : ℝ → ℝ := fun u ↦ ρ n (-u)
    have hρneg_c1 : ContDiff ℝ 1 ρneg :=
      ((hρ.contDiff n).of_le (by simp)).comp contDiff_neg
    have hρneg_supp : HasCompactSupport ρneg :=
      (hρ.hasCompactSupport n).comp_homeomorph (Homeomorph.neg ℝ)
    have hconv_deriv := HasCompactSupport.hasDerivAt_convolution_right
      (L := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ))
      hk.locallyIntegrable hρneg_supp hρneg_c1 z
    rw [← mollifyKernel_eq_convolution_right] at hconv_deriv
    have hρneg_deriv (w : ℝ) : deriv ρneg w = -deriv (ρ n) (-w) := by
      have hd : HasDerivAt (ρ n) (deriv (ρ n) (-w)) (-w) :=
        ((hρ.contDiff n).differentiable (by simp) (-w)).hasDerivAt
      have hd' : HasDerivAt ρneg (deriv (ρ n) (-w) * (-1)) w := hd.comp w (hasDerivAt_neg w)
      rw [hd'.deriv]
      ring
    rw [hconv_deriv.deriv]
    simp only [convolution, ContinuousLinearMap.lsmul_apply, smul_eq_mul, hρneg_deriv, mul_neg,
      neg_sub, integral_neg, neg_neg]
  obtain ⟨R₁, hR₁⟩ := hkc.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have hR₁_pos : 0 < max R₁ 1 := by positivity
  have hk_ball : tsupport k ⊆ Metric.closedBall 0 (max R₁ 1) :=
    hR₁.trans (Metric.closedBall_subset_closedBall (le_max_left R₁ 1))
  have hderiv_supp : HasCompactSupport (deriv (ρ n)) := (hρ.hasCompactSupport n).deriv
  obtain ⟨R₂, hR₂⟩ := hderiv_supp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have hR₂_pos : 0 < max R₂ 1 := by positivity
  have hd_ball : tsupport (deriv (ρ n)) ⊆ Metric.closedBall 0 (max R₂ 1) :=
    hR₂.trans (Metric.closedBall_subset_closedBall (le_max_left R₂ 1))
  have hd_cont : Continuous (deriv (ρ n)) := (hρ.contDiff n).continuous_deriv (by simp)
  obtain ⟨C₁₀, hC₁₀⟩ :=
    (isCompact_closedBall (0 : ℝ) (max R₂ 1)).exists_bound_of_continuousOn hd_cont.continuousOn
  let C₁ : ℝ := max C₁₀ 0
  have hC₁_nonneg : 0 ≤ C₁ := le_max_right C₁₀ 0
  have hC₁_bd : ∀ w, ‖deriv (ρ n) w‖ ≤ C₁ := fun w ↦ by
    by_cases hw : w ∈ Metric.closedBall (0 : ℝ) (max R₂ 1)
    · exact (hC₁₀ w hw).trans (le_max_left C₁₀ 0)
    · have hw_tsupp : w ∉ tsupport (deriv (ρ n)) := fun hmem ↦ hw (hd_ball hmem)
      simp [image_eq_zero_of_notMem_tsupport hw_tsupp, hC₁_nonneg]
  let M : ℝ := max R₁ 1 + max R₂ 1
  have hpath (om : Ω) :
      ∫ y, k y * mollifiedWhiteNoise ρ B n y om =
        ∫ z, (-deriv (mollifyKernel k (ρ n)) z) * B z om := by
    obtain ⟨C₂₀, hC₂₀⟩ :=
      (isCompact_closedBall (0 : ℝ) M).exists_bound_of_continuousOn
        (hB.continuous om).continuousOn
    let C₂ : ℝ := max C₂₀ 0
    have hC₂_nonneg : 0 ≤ C₂ := le_max_right C₂₀ 0
    let F (p : ℝ × ℝ) : ℝ := k p.1 * (deriv (ρ n) (p.1 - p.2) * B p.2 om)
    have hF_meas : AEStronglyMeasurable F (volume.prod volume) := by
      have hm1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ k p.1) (volume.prod volume) :=
        hk.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
      have hm2 : Continuous (fun p : ℝ × ℝ ↦ deriv (ρ n) (p.1 - p.2) * B p.2 om) :=
        (hd_cont.comp (continuous_fst.sub continuous_snd)).mul
          ((hB.continuous om).comp continuous_snd)
      exact hm1.mul hm2.aestronglyMeasurable
    have hdom_int :
        Integrable (fun p : ℝ × ℝ ↦
          (‖k p.1‖ * (C₁ * C₂)) *
            (Metric.closedBall (0 : ℝ) M).indicator (fun _ ↦ (1 : ℝ)) p.2)
          (volume.prod volume) := by
      refine (hk.norm.mul_const (C₁ * C₂)).mul_prod ?_
      rw [integrable_indicator_iff measurableSet_closedBall]
      exact continuousOn_const.integrableOn_compact (isCompact_closedBall (0 : ℝ) M)
    have hF_bd : ∀ p : ℝ × ℝ, ‖F p‖ ≤
        (‖k p.1‖ * (C₁ * C₂)) *
          (Metric.closedBall (0 : ℝ) M).indicator (fun _ ↦ (1 : ℝ)) p.2 := by
      intro ⟨y, z⟩
      by_cases hy : y ∈ tsupport k
      · by_cases hyz : y - z ∈ tsupport (deriv (ρ n))
        · have hz_mem : z ∈ Metric.closedBall (0 : ℝ) M := by
            have h1 : |y| ≤ max R₁ 1 := by
              simpa [Real.dist_eq] using Metric.mem_closedBall.mp (hk_ball hy)
            have h2 : |y - z| ≤ max R₂ 1 := by
              simpa [Real.dist_eq] using Metric.mem_closedBall.mp (hd_ball hyz)
            rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
            calc |z| = |y - (y - z)| := by ring_nf
              _ ≤ |y| + |y - z| := abs_sub _ _
              _ ≤ M := add_le_add h1 h2
          rw [Set.indicator_of_mem hz_mem, mul_one]
          have hB_le : ‖B z om‖ ≤ C₂ := (hC₂₀ z hz_mem).trans (le_max_left C₂₀ 0)
          calc ‖F (y, z)‖ = ‖k y‖ * (‖deriv (ρ n) (y - z)‖ * ‖B z om‖) := by
                simp only [F, norm_mul]
            _ ≤ ‖k y‖ * (C₁ * C₂) := by
                gcongr
                exact hC₁_bd (y - z)
        · have hzero : deriv (ρ n) (y - z) = 0 := image_eq_zero_of_notMem_tsupport hyz
          simp only [F, hzero, zero_mul, mul_zero, norm_zero]
          exact mul_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg hC₁_nonneg hC₂_nonneg))
            (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z)
      · have hzero : k y = 0 := image_eq_zero_of_notMem_tsupport hy
        simp [F, hzero]
    have hF_int : Integrable F (volume.prod volume) :=
      hdom_int.mono' hF_meas (.of_forall hF_bd)
    calc ∫ y, k y * mollifiedWhiteNoise ρ B n y om
        = ∫ y, ∫ z, F (y, z) := by
          congr 1; ext y
          simp only [mollifiedWhiteNoise_apply, F, integral_const_mul]
      _ = ∫ z, ∫ y, F (y, z) := by
          rw [← MeasureTheory.integral_prod _ hF_int, MeasureTheory.integral_prod_symm _ hF_int]
      _ = ∫ z, (-deriv (mollifyKernel k (ρ n)) z) * B z om := by
          congr 1; ext z
          simp only [F, ← mul_assoc, integral_mul_const, hderiv_moll z]
  have heq_fn : (fun om ↦ ∫ y, k y * mollifiedWhiteNoise ρ B n y om) =
      fun om ↦ ∫ z, (-deriv (mollifyKernel k (ρ n)) z) * B z om :=
    funext hpath
  rw [heq_fn]
  exact integral_neg_deriv_mul_B_ae_eq hW hB (hmoll_diff.of_le (by simp)) hmoll_supp

end WhiteNoiseAndBM

end Papers.arxiv_2509_11753

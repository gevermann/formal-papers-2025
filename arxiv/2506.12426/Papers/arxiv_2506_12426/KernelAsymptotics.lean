module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Ghergu, Nikos I. Kavallaris,
   Yasuhito Miyamoto, "The Gierer-Meinhardt system in the entire space with non-local
   proliferation rates", arXiv:2506.12426, https://arxiv.org/abs/2506.12426, DOI:
   https://doi.org/10.1016/j.jde.2025.113559. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12426.Defs

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.DistRpow
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Asymptotic Estimates for Non-Local Convolution Kernels

This module establishes global $L^1$ integrability and two-sided asymptotic comparability estimates
for the convolution operator $(J * f)(x) = \int_{\mathbb{R}^N} J(x - z) f(z)\, dz$ under
exponential kernel decay, polynomial kernel decay, and singular Riesz potential kernels for the
stationary non-local Gierer-Meinhardt system (`arXiv:2506.12426v1`), proved under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2506.12426».integrable_of_hasExpKernelDecay`,
  `Papers.«arxiv-2506.12426».integrable_of_hasPowerKernelDecay`: automatic global
  $L^1(\mathbb{R}^N)$ integrability of nonnegative measurable kernels satisfying
  `HasExpKernelDecay` or `HasPowerKernelDecay`.
* `Papers.«arxiv-2506.12426».hasExpKernelDecay_expPowerKernel`,
  `Papers.«arxiv-2506.12426».exists_bounds_kernelConv_of_hasExpKernelDecay`,
  `Papers.«arxiv-2506.12426».asympEquiv_kernelConv_of_hasExpKernelDecay`,
  `Papers.«arxiv-2506.12426».asympEquiv_kernelConv_psiProfile_of_hasExpKernelDecay`: verification
  of exponential kernel decay for $J(y) = (1 + \|y\|)^{-\alpha} e^{-\beta \|y\|}$ with threshold
  $M_J = \beta$, and two-sided convolution bounds preserving exponential-power decay when
  $a + b < M_J$.
* `Papers.«arxiv-2506.12426».hasPowerKernelDecay_powerKernel`,
  `Papers.«arxiv-2506.12426».not_hasExpKernelDecay_powerKernel`,
  `Papers.«arxiv-2506.12426».exists_bounds_kernelConv_of_hasPowerKernelDecay`,
  `Papers.«arxiv-2506.12426».asympEquiv_kernelConv_of_hasPowerKernelDecay`,
  `Papers.«arxiv-2506.12426».asympEquiv_kernelConv_phiProfile_of_hasPowerKernelDecay`: verification
  that $J(y) = (1 + \|y\|)^{-\alpha}$ ($\alpha > N$) satisfies `HasPowerKernelDecay` and fails
  `HasExpKernelDecay`, and two-sided convolution bounds preserving $(1 + \|x\|)^{-a}$ decay for
  $0 < a < N$.
* `Papers.«arxiv-2506.12426».exists_bounds_rieszKernel_powerWeight`,
  `Papers.«arxiv-2506.12426».asympEquiv_kernelConv_rieszKernel_powerWeight_of_asympEquiv`,
  `Papers.«arxiv-2506.12426».asympEquiv_kernelConv_rieszKernel_of_asympEquiv`: two-sided Riesz
  potential estimates $\|x - \cdot\|^{\theta - N} * (1 + \|\cdot\|)^{-\kappa} \simeq
  (1 + \|x\|)^{\theta - \kappa}$ for $0 < \theta < \kappa < N$.

## Source correspondence

* Section 2, `\label{E}`, `\label{P}` (lines 255–286): `integrable_of_hasExpKernelDecay`,
  `integrable_of_hasPowerKernelDecay`.
* Section 3.1, `\label{l1}`, `\eqref{kernimp}`, `\eqref{kernj}` (lines 389–462):
  `hasExpKernelDecay_expPowerKernel`, `exists_bounds_kernelConv_of_hasExpKernelDecay`,
  `asympEquiv_kernelConv_of_hasExpKernelDecay`,
  `asympEquiv_kernelConv_psiProfile_of_hasExpKernelDecay`.
* Section 3.1, `\label{l12}`, `\eqref{kernimp2}`, `\eqref{kernj2a}` (lines 464–565):
  `hasPowerKernelDecay_powerKernel`, `not_hasExpKernelDecay_powerKernel`,
  `exists_bounds_kernelConv_of_hasPowerKernelDecay`,
  `asympEquiv_kernelConv_of_hasPowerKernelDecay`,
  `asympEquiv_kernelConv_phiProfile_of_hasPowerKernelDecay`.
* Section 3.1, `\label{lgl}`, `\eqref{st1}` (lines 568–574):
  `exists_bounds_rieszKernel_powerWeight`,
  `asympEquiv_kernelConv_rieszKernel_powerWeight_of_asympEquiv`,
  `asympEquiv_kernelConv_rieszKernel_of_asympEquiv`.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_12426

open Filter InnerProductSpace MeasureTheory Metric Real Set
open scoped NNReal ENNReal Topology

/-! ### 1. Private geometric and measure-theoretic helpers -/

private theorem nontrivial_of_one_le {N : ℕ} (hN : 1 ≤ N) :
    Nontrivial (EuclideanSpace ℝ (Fin N)) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)

private def stdUnitVec {N : ℕ} (hN : 1 ≤ N) : EuclideanSpace ℝ (Fin N) :=
  EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)

private theorem norm_stdUnitVec {N : ℕ} (hN : 1 ≤ N) : ‖stdUnitVec hN‖ = 1 := by
  simp [stdUnitVec]

private theorem ae_ne_point {N : ℕ} (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), z ≠ x := by
  have := nontrivial_of_one_le hN
  exact compl_mem_ae_iff.mpr (measure_singleton x)

private theorem volume_real_ball_pos {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) {r : ℝ}
    (hr : 0 < r) : 0 < volume.real (Metric.ball x r) :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne

private theorem aestronglyMeasurable_comp_sub_left {N : ℕ}
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg : AEStronglyMeasurable g volume)
    (x : EuclideanSpace ℝ (Fin N)) :
    AEStronglyMeasurable (fun y ↦ g (x - y)) volume :=
  hg.comp_quasiMeasurePreserving
    (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving

/-- Along rays $x_k = k u$ with $\|u\| = 1$, $\|k u\| - \|k u - z\| \to \langle u, z \rangle$. -/
private theorem tendsto_norm_smul_sub_norm_sub {N : ℕ} {u : EuclideanSpace ℝ (Fin N)}
    (hu : ‖u‖ = 1) (z : EuclideanSpace ℝ (Fin N)) :
    Tendsto (fun k : ℕ ↦ ‖(k : ℝ) • u‖ - ‖(k : ℝ) • u - z‖) atTop (nhds (inner ℝ u z)) := by
  have hinv : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hnum : Tendsto (fun k : ℕ ↦ 2 * inner ℝ u z - (k : ℝ)⁻¹ * ‖z‖ ^ 2) atTop
      (nhds (2 * inner ℝ u z - 0 * ‖z‖ ^ 2)) :=
    tendsto_const_nhds.sub (hinv.mul tendsto_const_nhds)
  have hden : Tendsto (fun k : ℕ ↦ 1 + ‖u - (k : ℝ)⁻¹ • z‖) atTop
      (nhds (1 + ‖u - (0 : ℝ) • z‖)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.sub (hinv.smul tendsto_const_nhds)).norm
  have hden_lim : 1 + ‖u - (0 : ℝ) • z‖ = 2 := by rw [zero_smul, sub_zero, hu]; norm_num
  have hnum_lim : (2 * inner ℝ u z - 0 * ‖z‖ ^ 2) / 2 = inner ℝ u z := by ring
  rw [hden_lim] at hden
  have hdiv := hnum.div hden (by norm_num)
  rw [hnum_lim] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hsmul_sub : (k : ℝ) • u - z = (k : ℝ) • (u - (k : ℝ)⁻¹ • z) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hk_ne, one_smul]
  have hnorm_ku : ‖(k : ℝ) • u‖ = (k : ℝ) := by
    rw [norm_smul, Real.norm_of_nonneg hk_pos.le, hu, mul_one]
  have hnorm_sub : ‖(k : ℝ) • u - z‖ = (k : ℝ) * ‖u - (k : ℝ)⁻¹ • z‖ := by
    rw [hsmul_sub, norm_smul, Real.norm_of_nonneg hk_pos.le]
  have hsq : ‖(k : ℝ) • u‖ ^ 2 - ‖(k : ℝ) • u - z‖ ^ 2 =
      2 * (k : ℝ) * inner ℝ u z - ‖z‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_left]; ring
  have hsum_pos : 0 < ‖(k : ℝ) • u‖ + ‖(k : ℝ) • u - z‖ := by
    linarith [hnorm_ku, norm_nonneg ((k : ℝ) • u - z)]
  have hdiff : ‖(k : ℝ) • u‖ - ‖(k : ℝ) • u - z‖ =
      (2 * (k : ℝ) * inner ℝ u z - ‖z‖ ^ 2) / (‖(k : ℝ) • u‖ + ‖(k : ℝ) • u - z‖) := by
    rw [eq_div_iff hsum_pos.ne']; nlinarith [hsq]
  dsimp only [Pi.div_apply]
  rw [hdiff, hnorm_ku, hnorm_sub]
  field_simp [hk_ne]

/-- Along rays $x_k = k u$ with $\|u\| = 1$, $(1 + \|k u\|) / \|k u - z\| \to 1$. -/
private theorem tendsto_one_add_norm_div_norm_sub {N : ℕ} {u : EuclideanSpace ℝ (Fin N)}
    (hu : ‖u‖ = 1) (z : EuclideanSpace ℝ (Fin N)) :
    Tendsto (fun k : ℕ ↦ (1 + ‖(k : ℝ) • u‖) / ‖(k : ℝ) • u - z‖) atTop (nhds 1) := by
  have hinv : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hnum : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹ + 1) atTop (nhds (0 + 1)) :=
    hinv.add tendsto_const_nhds
  have hden : Tendsto (fun k : ℕ ↦ ‖u - (k : ℝ)⁻¹ • z‖) atTop (nhds ‖u - (0 : ℝ) • z‖) :=
    (tendsto_const_nhds.sub (hinv.smul tendsto_const_nhds)).norm
  have hden_lim : ‖u - (0 : ℝ) • z‖ = 1 := by rw [zero_smul, sub_zero, hu]
  rw [hden_lim] at hden
  have hdiv := hnum.div hden one_ne_zero
  rw [zero_add, div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hsmul_sub : (k : ℝ) • u - z = (k : ℝ) • (u - (k : ℝ)⁻¹ • z) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hk_ne, one_smul]
  dsimp only [Pi.div_apply]
  rw [hsmul_sub, norm_smul, norm_smul, Real.norm_of_nonneg hk_pos.le, hu, mul_one]
  field_simp [hk_ne]

/-! ### 2. Automatic $L^1(\mathbb{R}^N)$ integrability from kernel decay conditions -/

private theorem lintegral_mul_exp_inner_le {N : ℕ} (hN : 1 ≤ N)
    {J : EuclideanSpace ℝ (Fin N) → ℝ} {b C : ℝ}
    (hJ_meas : AEStronglyMeasurable J volume) (hJ_nonneg : ∀ z ≠ 0, 0 ≤ J z)
    (hC : ∀ x : EuclideanSpace ℝ (Fin N),
      Integrable (fun y ↦ J (x - y) * Real.exp (-b * ‖y‖)) volume ∧
      ∫ y, J (x - y) * Real.exp (-b * ‖y‖) ≤ C * Real.exp (-b * ‖x‖))
    {u : EuclideanSpace ℝ (Fin N)} (hu : ‖u‖ = 1) :
    ∫⁻ z, ENNReal.ofReal (J z * Real.exp (b * inner ℝ u z)) ≤ ENNReal.ofReal C := by
  let F : ℕ → EuclideanSpace ℝ (Fin N) → ℝ≥0∞ := fun k z ↦
    ENNReal.ofReal (J z * Real.exp (b * (‖(k : ℝ) • u‖ - ‖(k : ℝ) • u - z‖)))
  have hF_meas : ∀ k, AEMeasurable (F k) volume := fun k ↦
    ENNReal.measurable_ofReal.comp_aemeasurable
      (hJ_meas.aemeasurable.mul (by fun_prop : Measurable _).aemeasurable)
  have hF_int_le : ∀ k : ℕ, ∫⁻ z, F k z ≤ ENNReal.ofReal C := fun k ↦ by
    set x : EuclideanSpace ℝ (Fin N) := (k : ℝ) • u
    have hint_sub : Integrable (fun z ↦ J z * Real.exp (-b * ‖x - z‖)) volume := by
      simpa only [sub_sub_cancel] using (hC x).1.comp_sub_left x
    have hfun : (fun z ↦ J z * Real.exp (b * (‖x‖ - ‖x - z‖))) =
        fun z ↦ Real.exp (b * ‖x‖) * (J z * Real.exp (-b * ‖x - z‖)) := by
      ext z; rw [mul_sub, sub_eq_add_neg, Real.exp_add, ← neg_mul]; ring
    have hint_scaled : Integrable (fun z ↦ J z * Real.exp (b * (‖x‖ - ‖x - z‖))) volume := by
      rw [hfun]; exact hint_sub.const_mul _
    have hnonneg : 0 ≤ᵐ[volume] fun z ↦ J z * Real.exp (b * (‖x‖ - ‖x - z‖)) := by
      filter_upwards [ae_ne_point hN 0] with z hz
      exact mul_nonneg (hJ_nonneg z hz) (Real.exp_nonneg _)
    have hsub_eq : ∫ z, J z * Real.exp (-b * ‖x - z‖) = ∫ y, J (x - y) * Real.exp (-b * ‖y‖) := by
      simpa only [sub_sub_cancel] using
        integral_sub_left_eq_self (fun y ↦ J (x - y) * Real.exp (-b * ‖y‖)) volume x
    rw [← ofReal_integral_eq_lintegral_ofReal hint_scaled hnonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hfun, integral_const_mul, hsub_eq]
    exact (mul_le_mul_of_nonneg_left (hC x).2 (Real.exp_nonneg _)).trans_eq <| by
      rw [neg_mul, show Real.exp (b * ‖x‖) * (C * Real.exp (-(b * ‖x‖))) =
        C * (Real.exp (b * ‖x‖) * Real.exp (-(b * ‖x‖))) by ring, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, mul_one]
  have hae_lim : ∀ᵐ z ∂volume,
      ENNReal.ofReal (J z * Real.exp (b * inner ℝ u z)) ≤ liminf (fun k ↦ F k z) atTop := by
    filter_upwards with z
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul (tendsto_norm_smul_sub_norm_sub hu z))))).liminf_eq.ge
  exact (lintegral_mono_ae hae_lim).trans <| (lintegral_liminf_le' hF_meas).trans <|
    liminf_le_of_frequently_le' (Eventually.of_forall hF_int_le).frequently

/-- For $N \ge 1$, every almost everywhere strongly measurable kernel $J$ on $\mathbb{R}^N$ that is
nonnegative away from the origin and satisfies the exponential decay condition with threshold
$M_J$ is globally integrable in $L^1(\mathbb{R}^N)$. -/
theorem integrable_of_hasExpKernelDecay {N : ℕ} (hN : 1 ≤ N)
    {J : EuclideanSpace ℝ (Fin N) → ℝ} {M_J : ℝ}
    (hJ_meas : MeasureTheory.AEStronglyMeasurable J MeasureTheory.volume)
    (hJ_nonneg : ∀ z ≠ 0, 0 ≤ J z) (hE : HasExpKernelDecay J M_J) :
    MeasureTheory.Integrable J MeasureTheory.volume := by
  rw [hasExpKernelDecay_iff] at hE
  obtain ⟨hM, hEb⟩ := hE
  set b : ℝ := M_J / 2 with hb_def
  obtain ⟨C, _, hC⟩ := hEb b (by positivity) (by linarith)
  set e₀ : EuclideanSpace ℝ (Fin N) := stdUnitVec hN
  have he₀ : ‖e₀‖ = 1 := norm_stdUnitVec hN
  have h1 := lintegral_mul_exp_inner_le hN hJ_meas hJ_nonneg hC he₀
  have h2 := lintegral_mul_exp_inner_le hN hJ_meas hJ_nonneg hC (by rw [norm_neg, he₀] : ‖-e₀‖ = 1)
  refine ⟨hJ_meas, ?_⟩
  change ∫⁻ z, ‖J z‖ₑ < ⊤
  have hdom : ∀ᵐ z ∂volume, ‖J z‖ₑ ≤
      ENNReal.ofReal (J z * Real.exp (b * inner ℝ e₀ z)) +
        ENNReal.ofReal (J z * Real.exp (b * inner ℝ (-e₀) z)) := by
    filter_upwards [ae_ne_point hN 0] with z hz
    have hJz : 0 ≤ J z := hJ_nonneg z hz
    rw [Real.eNorm_eq_ofReal hJz, inner_neg_left, mul_neg,
      ← ENNReal.ofReal_add (mul_nonneg hJz (Real.exp_nonneg _))
        (mul_nonneg hJz (Real.exp_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp_ge : 1 ≤ Real.exp (b * inner ℝ e₀ z) + Real.exp (-(b * inner ℝ e₀ z)) := by
      rcases le_total 0 (b * inner ℝ e₀ z) with hpos | hneg
      · linarith [Real.one_le_exp hpos, Real.exp_pos (-(b * inner ℝ e₀ z))]
      · linarith [Real.one_le_exp (neg_nonneg.mpr hneg), Real.exp_pos (b * inner ℝ e₀ z)]
    nlinarith
  have hm1 : AEMeasurable (fun z ↦ ENNReal.ofReal (J z * Real.exp (b * inner ℝ e₀ z))) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (hJ_meas.aemeasurable.mul (by fun_prop : Measurable _).aemeasurable)
  exact ((lintegral_mono_ae hdom).trans_eq (lintegral_add_left' hm1 _) |>.trans
    (add_le_add h1 h2)).trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
      ENNReal.ofReal_lt_top⟩)

/-- For $N \ge 1$, every almost everywhere strongly measurable kernel $J$ on $\mathbb{R}^N$ that is
nonnegative away from the origin and satisfies the power decay condition is globally integrable in
$L^1(\mathbb{R}^N)$. -/
theorem integrable_of_hasPowerKernelDecay {N : ℕ} (hN : 1 ≤ N)
    {J : EuclideanSpace ℝ (Fin N) → ℝ}
    (hJ_meas : MeasureTheory.AEStronglyMeasurable J MeasureTheory.volume)
    (hJ_nonneg : ∀ z ≠ 0, 0 ≤ J z) (hP : HasPowerKernelDecay J) :
    MeasureTheory.Integrable J MeasureTheory.volume := by
  rw [hasPowerKernelDecay_iff] at hP
  set b : ℝ := (1 : ℝ) / 2
  obtain ⟨C, _, hC⟩ := hP b (by positivity)
    (lt_of_lt_of_le (by norm_num [b] : b < 1) (by exact_mod_cast hN))
  set e₀ : EuclideanSpace ℝ (Fin N) := stdUnitVec hN
  have he₀ : ‖e₀‖ = 1 := norm_stdUnitVec hN
  let F : ℕ → EuclideanSpace ℝ (Fin N) → ℝ≥0∞ := fun k z ↦
    ENNReal.ofReal (J z * ((1 + ‖(k : ℝ) • e₀‖) / ‖(k : ℝ) • e₀ - z‖) ^ b)
  have hF_meas : ∀ k, AEMeasurable (F k) volume := fun k ↦
    ENNReal.measurable_ofReal.comp_aemeasurable
      (hJ_meas.aemeasurable.mul (by fun_prop : Measurable _).aemeasurable)
  have hF_int_le : ∀ k : ℕ, ∫⁻ z, F k z ≤ ENNReal.ofReal C := fun k ↦ by
    set x : EuclideanSpace ℝ (Fin N) := (k : ℝ) • e₀
    have hint_sub : Integrable (fun z ↦ J z * ‖x - z‖ ^ (-b)) volume := by
      simpa only [sub_sub_cancel] using (hC x).1.comp_sub_left x
    have hae_eq : (fun z ↦ ENNReal.ofReal ((1 + ‖x‖) ^ b * (J z * ‖x - z‖ ^ (-b)))) =ᵐ[volume]
        F k := by
      filter_upwards [ae_ne_point hN x] with z hz
      have hxz : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hz))
      dsimp only [F]; congr 1
      rw [div_rpow (by positivity) hxz.le, Real.rpow_neg hxz.le, div_eq_mul_inv]; ring
    have hnonneg : 0 ≤ᵐ[volume] fun z ↦ (1 + ‖x‖) ^ b * (J z * ‖x - z‖ ^ (-b)) := by
      filter_upwards [ae_ne_point hN 0] with z hz
      exact mul_nonneg (by positivity) (mul_nonneg (hJ_nonneg z hz) (by positivity))
    have hsub_eq : ∫ z, J z * ‖x - z‖ ^ (-b) = ∫ y, J (x - y) * ‖y‖ ^ (-b) := by
      simpa only [sub_sub_cancel] using
        integral_sub_left_eq_self (fun y ↦ J (x - y) * ‖y‖ ^ (-b)) volume x
    rw [← lintegral_congr_ae hae_eq,
      ← ofReal_integral_eq_lintegral_ofReal (hint_sub.const_mul _) hnonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_const_mul, hsub_eq]
    exact (mul_le_mul_of_nonneg_left (hC x).2 (by positivity)).trans_eq <| by
      rw [show (1 + ‖x‖) ^ b * (C * (1 + ‖x‖) ^ (-b)) =
        C * ((1 + ‖x‖) ^ b * (1 + ‖x‖) ^ (-b)) by ring,
        ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, mul_one]
  have hae_lim : ∀ᵐ z ∂volume, ‖J z‖ₑ ≤ liminf (fun k ↦ F k z) atTop := by
    filter_upwards [ae_ne_point hN 0] with z hz
    rw [Real.eNorm_eq_ofReal (hJ_nonneg z hz)]
    have h1 : Tendsto (fun k : ℕ ↦
        J z * ((1 + ‖(k : ℝ) • e₀‖) / ‖(k : ℝ) • e₀ - z‖) ^ b) atTop (nhds (J z * 1 ^ b)) :=
      tendsto_const_nhds.mul
        ((tendsto_one_add_norm_div_norm_sub he₀ z).rpow_const (Or.inl one_ne_zero))
    rw [Real.one_rpow, mul_one] at h1
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1).liminf_eq.ge
  refine ⟨hJ_meas, ?_⟩
  change ∫⁻ z, ‖J z‖ₑ < ⊤
  exact ((lintegral_mono_ae hae_lim).trans (lintegral_liminf_le' hF_meas) |>.trans
    (liminf_le_of_frequently_le' (Eventually.of_forall hF_int_le).frequently)).trans_lt
    ENNReal.ofReal_lt_top

/-! ### 3. Shared unit-ball positivity and domination template -/

/-- A $C^1$ kernel strictly positive away from the origin has strictly positive integral over the
unit ball $B_1(0)$ in $\mathbb{R}^N$ ($N \ge 1$). -/
private theorem setIntegral_ball_zero_one_pos {N : ℕ} (hN : 1 ≤ N)
    {J : EuclideanSpace ℝ (Fin N) → ℝ}
    (hJ_cd : ContDiffOn ℝ 1 J ({0} : Set (EuclideanSpace ℝ (Fin N)))ᶜ)
    (hJ_pos : ∀ z ≠ 0, 0 < J z)
    (hJ_int : IntegrableOn J (Metric.ball 0 1) volume) :
    0 < ∫ y in Metric.ball 0 1, J y := by
  set y₀ : EuclideanSpace ℝ (Fin N) := ((1 : ℝ) / 2) • stdUnitVec hN
  have hy₀_norm : ‖y₀‖ = (1 : ℝ) / 2 := by rw [norm_smul, norm_stdUnitVec hN]; norm_num
  set K : Set (EuclideanSpace ℝ (Fin N)) := Metric.closedBall y₀ ((1 : ℝ) / 4)
  have hK_sub_ball : K ⊆ Metric.ball 0 1 := fun y hy ↦ by
    rw [mem_ball_zero_iff]
    have hy' : ‖y - y₀‖ ≤ (1 : ℝ) / 4 := by simpa [K, dist_eq_norm] using mem_closedBall.mp hy
    calc
      ‖y‖ = ‖(y - y₀) + y₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - y₀‖ + ‖y₀‖ := norm_add_le _ _
      _ < 1 := by linarith
  have hK_sub_compl : K ⊆ ({0} : Set (EuclideanSpace ℝ (Fin N)))ᶜ := fun y hy hy0 ↦ by
    rw [mem_singleton_iff] at hy0
    have hy' : ‖y - y₀‖ ≤ (1 : ℝ) / 4 := by simpa [K, dist_eq_norm] using mem_closedBall.mp hy
    rw [hy0, zero_sub, norm_neg, hy₀_norm] at hy'
    linarith
  obtain ⟨ymin, hyminK, hmin⟩ := (isCompact_closedBall y₀ ((1 : ℝ) / 4)).exists_isMinOn
    ⟨y₀, mem_closedBall_self (by norm_num)⟩ (hJ_cd.continuousOn.mono hK_sub_compl)
  set m : ℝ := J ymin
  have hm_pos : 0 < m := hJ_pos ymin (hK_sub_compl hyminK)
  set B₀ : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball y₀ ((1 : ℝ) / 4)
  have hB₀_sub_K : B₀ ⊆ K := ball_subset_closedBall
  have hB₀_sub_ball : B₀ ⊆ Metric.ball 0 1 := hB₀_sub_K.trans hK_sub_ball
  have hnonneg_ball : 0 ≤ᵐ[volume.restrict (Metric.ball 0 1)] J := by
    filter_upwards [ae_restrict_of_ae (ae_ne_point hN 0)] with y hy
    exact (hJ_pos y hy).le
  calc
    0 < volume.real B₀ * m := mul_pos (volume_real_ball_pos y₀ (by norm_num)) hm_pos
    _ = ∫ _ in B₀, m := (setIntegral_const m).symm
    _ ≤ ∫ y in B₀, J y := setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
        (hJ_int.mono_set hB₀_sub_ball) measurableSet_ball (fun y hy ↦ hmin (hB₀_sub_K hy))
    _ ≤ ∫ y in Metric.ball 0 1, J y :=
        setIntegral_mono_set hJ_int hnonneg_ball (Eventually.of_forall hB₀_sub_ball)

/-- Shared two-sided convolution estimate for $J \in L^1(\mathbb{R}^N)$ against $f \simeq w$ given a
unit-ball translation lower bound on $w$ and an integrable near-pole domination family $g$. -/
private theorem exists_bounds_kernelConv_of_dom {N : ℕ} (hN : 1 ≤ N)
    {J f w : EuclideanSpace ℝ (Fin N) → ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℝ}
    {κ_low Cg : ℝ}
    (hJ_cd : ContDiffOn ℝ 1 J ({0} : Set (EuclideanSpace ℝ (Fin N)))ᶜ)
    (hJ_pos : ∀ z ≠ 0, 0 < J z) (hJ_int : Integrable J volume)
    (hf_meas : AEStronglyMeasurable f volume) (hw_pos : ∀ x, 0 < w x) (hf : AsympEquiv f w)
    (hκ_pos : 0 < κ_low)
    (hw_ball : ∀ x y, y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 → κ_low * w x ≤ w (x - y))
    (hg_int : ∀ x, Integrable (g x) volume)
    (hg_le : ∀ x, ∫ z, g x z ≤ Cg * w x)
    (hdom : ∀ x z, z ≠ 0 → z ≠ x → w z * J (x - z) ≤ w x * J (x - z) + g x z) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ < C₀ ∧
      ∀ x : EuclideanSpace ℝ (Fin N),
        Integrable (fun z ↦ J (x - z) * f z) volume ∧
        IntegrableOn (fun y ↦ J y * f (x - y)) (Metric.ball 0 1) volume ∧
        c₀ * w x ≤ (∫ y in Metric.ball 0 1, J y * f (x - y)) ∧
        (∫ y in Metric.ball 0 1, J y * f (x - y)) ≤ kernelConv J f x ∧
        kernelConv J f x ≤ C₀ * w x := by
  have hJ_meas : AEStronglyMeasurable J volume :=
    aestronglyMeasurable_of_contDiffOn_compl_zero hN hJ_cd
  have hJ_nonneg : ∀ z ≠ 0, 0 ≤ J z := fun z hz ↦ (hJ_pos z hz).le
  obtain ⟨cf, Cf, hcf, hcfCf, hfb⟩ := (asympEquiv_iff_mul_bounds hw_pos).mp hf
  have hCf_pos : 0 < Cf := lt_of_lt_of_le hcf hcfCf
  have hball_pos : 0 < ∫ y in Metric.ball 0 1, J y :=
    setIntegral_ball_zero_one_pos hN hJ_cd hJ_pos hJ_int.integrableOn
  set c₀ : ℝ := cf * κ_low * ∫ y in Metric.ball 0 1, J y with hc₀_def
  have hc₀_pos : 0 < c₀ := by positivity
  set C₁ : ℝ := Cf * (∫ z, J z) + Cf * Cg with hC₁_def
  set C₀ : ℝ := max C₁ c₀ + 1
  refine ⟨c₀, C₀, hc₀_pos, lt_of_le_of_lt (le_max_right C₁ c₀) (by linarith), fun x ↦ ?_⟩
  have hprod_meas : AEStronglyMeasurable (fun z ↦ J (x - z) * f z) volume :=
    (aestronglyMeasurable_comp_sub_left hJ_meas x).mul hf_meas
  have hint1 : Integrable (fun z ↦ (Cf * w x) * J (x - z)) volume :=
    (hJ_int.comp_sub_left x).const_mul _
  have hint2 : Integrable (fun z ↦ Cf * g x z) volume := (hg_int x).const_mul Cf
  have hae_dom : ∀ᵐ z ∂volume,
      0 ≤ J (x - z) * f z ∧ J (x - z) * f z ≤ (Cf * w x) * J (x - z) + Cf * g x z := by
    filter_upwards [ae_ne_point hN x, ae_ne_point hN 0] with z hzx hz0
    have hJz : 0 < J (x - z) := hJ_pos (x - z) (sub_ne_zero.mpr (Ne.symm hzx))
    refine ⟨mul_nonneg hJz.le (hf.pos_left z).le, ?_⟩
    calc
      J (x - z) * f z ≤ J (x - z) * (Cf * w z) := mul_le_mul_of_nonneg_left (hfb z).2 hJz.le
      _ = Cf * (w z * J (x - z)) := by ring
      _ ≤ Cf * (w x * J (x - z) + g x z) :=
          mul_le_mul_of_nonneg_left (hdom x z hz0 hzx) hCf_pos.le
      _ = (Cf * w x) * J (x - z) + Cf * g x z := by ring
  have hint_conv : Integrable (fun z ↦ J (x - z) * f z) volume :=
    (hint1.add hint2).mono' hprod_meas (hae_dom.mono fun z hz ↦ by
      rw [Real.norm_of_nonneg hz.1]; exact hz.2)
  have hint_sub : Integrable (fun y ↦ J y * f (x - y)) volume := by
    simpa only [sub_sub_cancel] using hint_conv.comp_sub_left x
  have hint_ball : IntegrableOn (fun y ↦ J y * f (x - y)) (Metric.ball 0 1) volume :=
    hint_sub.integrableOn
  have hlower : c₀ * w x ≤ ∫ y in Metric.ball 0 1, J y * f (x - y) := by
    have hae_ball : ∀ᵐ y ∂volume.restrict (Metric.ball 0 1),
        cf * κ_low * w x * J y ≤ J y * f (x - y) := by
      filter_upwards [ae_restrict_of_ae (ae_ne_point hN 0), ae_restrict_mem measurableSet_ball]
        with y hy0 hy_ball
      have hJy : 0 < J y := hJ_pos y hy0
      calc
        cf * κ_low * w x * J y = J y * (cf * (κ_low * w x)) := by ring
        _ ≤ J y * (cf * w (x - y)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hw_ball x y hy_ball) hcf.le) hJy.le
        _ ≤ J y * f (x - y) := mul_le_mul_of_nonneg_left (hfb (x - y)).1 hJy.le
    calc
      c₀ * w x = ∫ y in Metric.ball 0 1, (cf * κ_low * w x * J y) := by
          rw [integral_const_mul, hc₀_def]; ring
      _ ≤ ∫ y in Metric.ball 0 1, J y * f (x - y) :=
          integral_mono_ae (hJ_int.integrableOn.const_mul _) hint_ball hae_ball
  have hmid : (∫ y in Metric.ball 0 1, J y * f (x - y)) ≤ kernelConv J f x := by
    rw [kernelConv_eq_integral_sub_right]
    refine setIntegral_le_integral hint_sub ?_
    filter_upwards [ae_ne_point hN 0] with y hy
    exact mul_nonneg (hJ_nonneg y hy) (hf.pos_left (x - y)).le
  have hupper : kernelConv J f x ≤ C₀ * w x := by
    rw [kernelConv_apply]
    calc
      ∫ z, J (x - z) * f z
        ≤ ∫ z, ((Cf * w x) * J (x - z) + Cf * g x z) :=
          integral_mono_ae hint_conv (hint1.add hint2) (hae_dom.mono fun _ h ↦ h.2)
      _ = (Cf * w x) * (∫ z, J (x - z)) + Cf * ∫ z, g x z := by
          rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul]
      _ ≤ (Cf * w x) * (∫ z, J z) + Cf * (Cg * w x) := by
          rw [integral_sub_left_eq_self J volume x]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hg_le x) hCf_pos.le)
      _ = C₁ * w x := by rw [hC₁_def]; ring
      _ ≤ C₀ * w x :=
          mul_le_mul_of_nonneg_right ((le_max_left C₁ c₀).trans (by linarith)) (hw_pos x).le
  exact ⟨hint_conv, hint_ball, hlower, hmid, hupper⟩

/-! ### 4. Exponential kernel decay asymptotics -/

/-- Monotonicity of $t \mapsto (1 + t)^{-a} e^{(\delta - b) t}$ on $[0, \infty)$ when $a \ge 0$ and
$a + b \le \delta$. -/
private theorem rpow_neg_mul_exp_mono {a b δ s t : ℝ} (ha : 0 ≤ a) (hab : a + b ≤ δ)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    (1 + s) ^ (-a) * Real.exp ((δ - b) * s) ≤ (1 + t) ^ (-a) * Real.exp ((δ - b) * t) := by
  have hs1 : 0 < 1 + s := by linarith
  have ht1 : 0 < 1 + t := by linarith
  have hquot_le : (1 + t) / (1 + s) ≤ Real.exp (t - s) := by
    have hsplit : (1 + t) / (1 + s) = 1 + (t - s) / (1 + s) := by field_simp [hs1.ne']; ring
    linarith [div_le_self (by linarith : 0 ≤ t - s) (by linarith : 1 ≤ 1 + s),
      Real.add_one_le_exp (t - s)]
  have hrpow : ((1 + t) / (1 + s)) ^ a ≤ Real.exp ((δ - b) * (t - s)) :=
    ((Real.rpow_le_rpow (by positivity) hquot_le ha).trans_eq
      (Real.exp_mul (t - s) a).symm).trans (Real.exp_le_exp.mpr (by nlinarith))
  rw [Real.div_rpow ht1.le hs1.le, mul_sub, Real.exp_sub,
    div_le_div_iff₀ (Real.rpow_pos_of_pos hs1 a) (Real.exp_pos _)] at hrpow
  rw [Real.rpow_neg hs1.le a, Real.rpow_neg ht1.le a, ← div_eq_inv_mul, ← div_eq_inv_mul,
    div_le_div_iff₀ (Real.rpow_pos_of_pos hs1 a) (Real.rpow_pos_of_pos ht1 a)]
  linarith

/-- For $\alpha \ge 0$ and $\beta > 0$, the benchmark exponential-power kernel
$J(y) = (1 + \|y\|)^{-\alpha} e^{-\beta \|y\|}$ satisfies the exponential kernel decay condition
with threshold $M_J = \beta$. -/
theorem hasExpKernelDecay_expPowerKernel {N : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) :
    HasExpKernelDecay (expPowerKernel (N := N) α β) β := by
  rw [hasExpKernelDecay_iff]
  refine ⟨hβ, fun b hb0 hbβ ↦ ?_⟩
  set δ : ℝ := β - b with hδ_def
  have hδ : 0 < δ := sub_pos.mpr hbβ
  have hint_psi : Integrable (psiProfile (N := N) 0 δ) volume :=
    integrable_psiProfile_of_pos_exp le_rfl hδ
  have hpsi_int_nonneg : 0 ≤ ∫ z, psiProfile (N := N) 0 δ z :=
    integral_nonneg fun z ↦ (psiProfile_pos 0 δ z).le
  set C : ℝ := Real.exp δ * (∫ z, psiProfile (N := N) 0 δ z) + 1 with hC_def
  refine ⟨C, by positivity, fun x ↦ ?_⟩
  have hdom_int : Integrable
      (fun y ↦ Real.exp (-b * ‖x‖) * Real.exp δ * psiProfile 0 δ (x - y)) volume :=
    (hint_psi.comp_sub_left x).const_mul _
  have hmeas : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin N) ↦ expPowerKernel α β (x - y) * Real.exp (-b * ‖y‖))
      volume := by
    have hm : Measurable (fun y : EuclideanSpace ℝ (Fin N) ↦
        (1 + ‖x - y‖) ^ (-α) * Real.exp (-β * ‖x - y‖) * Real.exp (-b * ‖y‖)) := by fun_prop
    exact Measurable.aestronglyMeasurable (by simpa only [expPowerKernel_def] using hm)
  have hbound : ∀ y : EuclideanSpace ℝ (Fin N),
      0 ≤ expPowerKernel α β (x - y) * Real.exp (-b * ‖y‖) ∧
        expPowerKernel α β (x - y) * Real.exp (-b * ‖y‖) ≤
          Real.exp (-b * ‖x‖) * Real.exp δ * psiProfile 0 δ (x - y) := fun y ↦ by
    rw [expPowerKernel_apply, psiProfile_apply, neg_zero, Real.rpow_zero, one_mul]
    refine ⟨by positivity, ?_⟩
    have hrpow_le : (1 + ‖x - y‖) ^ (-α) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (x - y)]) (by linarith)
    have hexp_le : Real.exp (-β * ‖x - y‖) * Real.exp (-b * ‖y‖) ≤
        Real.exp (-b * ‖x‖) * Real.exp δ * Real.exp (-δ * phiBracket (x - y)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr
        (by nlinarith [norm_le_insert' x y, phiBracket_le_one_add_norm (x - y)])
    simpa only [mul_assoc, one_mul] using mul_le_mul hrpow_le hexp_le (by positivity) zero_le_one
  have hint : Integrable (fun y ↦ expPowerKernel α β (x - y) * Real.exp (-b * ‖y‖)) volume :=
    hdom_int.mono' hmeas (Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (hbound y).1]; exact (hbound y).2)
  refine ⟨hint, ?_⟩
  exact ((integral_mono hint hdom_int fun y ↦ (hbound y).2).trans_eq <| by
    rw [integral_const_mul, integral_sub_left_eq_self (psiProfile 0 δ) volume x]).trans
    (by nlinarith [Real.exp_pos (-b * ‖x‖)])

/-- Two-sided global and unit-ball convolution bounds for a positive $C^1(\mathbb{R}^N \setminus
\{0\})$ kernel $J$ satisfying the exponential decay condition with threshold $M_J$, applied to an
almost everywhere strongly measurable function $f \simeq (1 + \|x\|)^{-a} e^{-b \|x\|}$ with
$a, b \ge 0$ and $a + b < M_J$. -/
theorem exists_bounds_kernelConv_of_hasExpKernelDecay {N : ℕ} (hN : 1 ≤ N)
    {J f : EuclideanSpace ℝ (Fin N) → ℝ} {M_J a b : ℝ}
    (hJ_cd : ContDiffOn ℝ 1 J ({0} : Set (EuclideanSpace ℝ (Fin N)))ᶜ)
    (hJ_pos : ∀ z ≠ 0, 0 < J z) (hE : HasExpKernelDecay J M_J)
    (hf_meas : MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume)
    (hf : AsympEquiv f (expPowerWeight a b))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b < M_J) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ < C₀ ∧
      ∀ x : EuclideanSpace ℝ (Fin N),
        MeasureTheory.Integrable (fun z ↦ J (x - z) * f z) MeasureTheory.volume ∧
        MeasureTheory.IntegrableOn (fun y ↦ J y * f (x - y)) (Metric.ball 0 1)
          MeasureTheory.volume ∧
        c₀ * expPowerWeight a b x ≤ (∫ y in Metric.ball 0 1, J y * f (x - y)) ∧
        (∫ y in Metric.ball 0 1, J y * f (x - y)) ≤ kernelConv J f x ∧
        kernelConv J f x ≤ C₀ * expPowerWeight a b x := by
  have hJ_int : Integrable J volume := integrable_of_hasExpKernelDecay hN
    (aestronglyMeasurable_of_contDiffOn_compl_zero hN hJ_cd) (fun z hz ↦ (hJ_pos z hz).le) hE
  set δ : ℝ := (a + b + M_J) / 2 with hδ_def
  rw [hasExpKernelDecay_iff] at hE
  obtain ⟨CE, _, hCE⟩ := hE.2 δ (by linarith) (by linarith)
  refine exists_bounds_kernelConv_of_dom hN
    (g := fun x z ↦
      (1 + ‖x‖) ^ (-a) * Real.exp ((δ - b) * ‖x‖) * (J (x - z) * Real.exp (-δ * ‖z‖)))
    (κ_low := 2 ^ (-a) * Real.exp (-b)) (Cg := CE)
    hJ_cd hJ_pos hJ_int hf_meas (expPowerWeight_pos a b) hf (by positivity)
    (fun x y hy ↦ ?_) (fun x ↦ ((hCE x).1).const_mul _) (fun x ↦ ?_) (fun x z _ hzx ↦ ?_)
  · have hy_norm : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
    have h1_le : 1 + ‖x - y‖ ≤ 2 * (1 + ‖x‖) := by linarith [norm_sub_le x y, norm_nonneg x]
    have hrpow_ge : 2 ^ (-a) * (1 + ‖x‖) ^ (-a) ≤ (1 + ‖x - y‖) ^ (-a) := by
      rw [← Real.mul_rpow zero_le_two (by positivity)]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) h1_le (by linarith)
    have hexp_ge : Real.exp (-b) * Real.exp (-b * ‖x‖) ≤ Real.exp (-b * ‖x - y‖) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [norm_sub_le x y])
    rw [expPowerWeight_apply, expPowerWeight_apply]
    calc
      2 ^ (-a) * Real.exp (-b) * ((1 + ‖x‖) ^ (-a) * Real.exp (-b * ‖x‖))
        = (2 ^ (-a) * (1 + ‖x‖) ^ (-a)) * (Real.exp (-b) * Real.exp (-b * ‖x‖)) := by ring
      _ ≤ (1 + ‖x - y‖) ^ (-a) * Real.exp (-b * ‖x - y‖) :=
        mul_le_mul hrpow_ge hexp_ge (by positivity) (by positivity)
  · rw [integral_const_mul]
    have hexp_cancel : (1 + ‖x‖) ^ (-a) * Real.exp ((δ - b) * ‖x‖) * Real.exp (-δ * ‖x‖) =
        expPowerWeight a b x := by
      rw [expPowerWeight_apply, mul_assoc, ← Real.exp_add]; congr 2; ring
    calc
      (1 + ‖x‖) ^ (-a) * Real.exp ((δ - b) * ‖x‖) * ∫ z, J (x - z) * Real.exp (-δ * ‖z‖)
        ≤ (1 + ‖x‖) ^ (-a) * Real.exp ((δ - b) * ‖x‖) * (CE * Real.exp (-δ * ‖x‖)) :=
          mul_le_mul_of_nonneg_left (hCE x).2 (by positivity)
      _ = CE * expPowerWeight a b x := by linear_combination CE * hexp_cancel
  · have hJz : 0 < J (x - z) := hJ_pos (x - z) (sub_ne_zero.mpr (Ne.symm hzx))
    rcases lt_or_ge ‖x‖ ‖z‖ with hxz | hzx_le
    · have hle1 : expPowerWeight a b z ≤ expPowerWeight a b x := by
        rw [expPowerWeight_apply, expPowerWeight_apply]
        exact mul_le_mul
          (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith))
          (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_nonneg _) (by positivity)
      exact (mul_le_mul_of_nonneg_right hle1 hJz.le).trans (le_add_of_nonneg_right (by positivity))
    · have hmono := rpow_neg_mul_exp_mono (b := b) (δ := δ) ha (by linarith) (norm_nonneg z) hzx_le
      have hle2 : expPowerWeight a b z ≤
          (1 + ‖x‖) ^ (-a) * Real.exp ((δ - b) * ‖x‖) * Real.exp (-δ * ‖z‖) := by
        rw [expPowerWeight_apply, show -b * ‖z‖ = (δ - b) * ‖z‖ + -δ * ‖z‖ by ring,
          Real.exp_add, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hmono (Real.exp_nonneg _)
      exact ((mul_le_mul_of_nonneg_right hle2 hJz.le).trans_eq (by ring)).trans
        (le_add_of_nonneg_left (mul_nonneg (expPowerWeight_pos a b x).le hJz.le))

/-- Global asymptotic equivalence $(J * f)(x) \simeq (1 + \|x\|)^{-a} e^{-b \|x\|}$ and pointwise
integrability of the convolution integrand under `HasExpKernelDecay J M_J` when $a, b \ge 0$ and
$a + b < M_J$. -/
theorem asympEquiv_kernelConv_of_hasExpKernelDecay {N : ℕ} (hN : 1 ≤ N)
    {J f : EuclideanSpace ℝ (Fin N) → ℝ} {M_J a b : ℝ}
    (hJ_cd : ContDiffOn ℝ 1 J ({0} : Set (EuclideanSpace ℝ (Fin N)))ᶜ)
    (hJ_pos : ∀ z ≠ 0, 0 < J z) (hE : HasExpKernelDecay J M_J)
    (hf_meas : MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume)
    (hf : AsympEquiv f (expPowerWeight a b))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b < M_J) :
    (∀ x, MeasureTheory.Integrable (fun z ↦ J (x - z) * f z) MeasureTheory.volume) ∧
      AsympEquiv (kernelConv J f) (expPowerWeight a b) := by
  obtain ⟨c₀, C₀, hc₀, hc₀C₀, hbds⟩ :=
    exists_bounds_kernelConv_of_hasExpKernelDecay hN hJ_cd hJ_pos hE hf_meas hf ha hb hab
  refine ⟨fun x ↦ (hbds x).1, ?_⟩
  rw [asympEquiv_iff_mul_bounds (expPowerWeight_pos a b)]
  exact ⟨c₀, C₀, hc₀, hc₀C₀.le, fun x ↦ ⟨(hbds x).2.2.1.trans (hbds x).2.2.2.1, (hbds x).2.2.2.2⟩⟩

/-- Global asymptotic equivalence $(J * f)(x) \simeq \Psi_{a,b}(x)$ and pointwise integrability of
the convolution integrand under `HasExpKernelDecay J M_J` when $f \simeq \Psi_{a,b}$, $a, b \ge 0$,
and $a + b < M_J$. -/
theorem asympEquiv_kernelConv_psiProfile_of_hasExpKernelDecay {N : ℕ} (hN : 1 ≤ N)
    {J f : EuclideanSpace ℝ (Fin N) → ℝ} {M_J a b : ℝ}
    (hJ_cd : ContDiffOn ℝ 1 J ({0} : Set (EuclideanSpace ℝ (Fin N)))ᶜ)
    (hJ_pos : ∀ z ≠ 0, 0 < J z) (hE : HasExpKernelDecay J M_J)
    (hf_meas : MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume)
    (hf : AsympEquiv f (psiProfile a b))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b < M_J) :
    (∀ x, MeasureTheory.Integrable (fun z ↦ J (x - z) * f z) MeasureTheory.volume) ∧
      AsympEquiv (kernelConv J f) (psiProfile a b) := by
  have hpsi := asympEquiv_psiProfile_expPowerWeight (N := N) ha hb
  obtain ⟨hint, hconv⟩ :=
    asympEquiv_kernelConv_of_hasExpKernelDecay hN hJ_cd hJ_pos hE hf_meas (hf.trans hpsi) ha hb hab
  exact ⟨hint, hconv.trans hpsi.symm⟩

/-! ### 5. Polynomial kernel decay asymptotics -/

private theorem integrable_powerKernel {N : ℕ} {α : ℝ} (hα : (N : ℝ) < α) :
    Integrable (powerKernel (N := N) α) volume := by
  have hα0 : 0 ≤ α := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hmem := memLp_phiProfile_ofReal (N := N) (a := α) zero_lt_one (by linarith)
  rw [ENNReal.ofReal_one, memLp_one_iff_integrable] at hmem
  have hm : Measurable (powerKernel (N := N) α) := by rw [powerKernel_def]; fun_prop
  refine hmem.mono' hm.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
  rw [powerKernel_apply, phiProfile_apply, Real.norm_of_nonneg (by positivity)]
  have hle : (1 + ‖z‖) ^ (-α) ≤ (phiBracket z) ^ (-α) :=
    Real.rpow_le_rpow_of_nonpos (phiBracket_pos z) (phiBracket_le_one_add_norm z) (by linarith)
  refine hle.trans_eq ?_
  rw [phiBracket_apply, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  ring_nf

/-- For $N \ge 1$ and $\alpha > N$, the benchmark polynomial-decay kernel
$J(y) = (1 + \|y\|)^{-\alpha}$ satisfies the power kernel decay condition on $\mathbb{R}^N$. -/
theorem hasPowerKernelDecay_powerKernel {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : (N : ℝ) < α) :
    HasPowerKernelDecay (powerKernel (N := N) α) := by
  rw [hasPowerKernelDecay_iff]
  intro b hb0 hbN
  have hα0 : 0 < α := lt_of_le_of_lt (Nat.cast_nonneg N) hα
  have hint_pk : Integrable (powerKernel (N := N) α) volume := integrable_powerKernel hα
  have hpk_int_nonneg : 0 ≤ ∫ z, powerKernel (N := N) α z :=
    integral_nonneg fun z ↦ by rw [powerKernel_apply]; positivity
  set V₁ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)
  have hV₁_nonneg : 0 ≤ V₁ := measureReal_nonneg
  set C₁ : ℝ := (N : ℝ) * V₁ / ((N : ℝ) - b) * 2 ^ (α + b - (N : ℝ)) with hC₁_def
  set C₂ : ℝ := 2 ^ b * ∫ z, powerKernel (N := N) α z with hC₂_def
  set C : ℝ := C₁ + C₂ + 1 with hC_def
  have hC₁_nonneg : 0 ≤ C₁ := by have := sub_pos.mpr hbN; positivity
  refine ⟨C, by positivity, fun x ↦ ?_⟩
  set R : ℝ := 1 + ‖x‖ with hR_def
  have hR1 : 1 ≤ R := by linarith [norm_nonneg x]
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hR2_pos : 0 < R / 2 := half_pos hR_pos
  set B : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball 0 (R / 2)
  have hint1 : Integrable (B.indicator fun y ↦ (R / 2) ^ (-α) * ‖y‖ ^ (-b)) volume :=
    (integrable_indicator_iff measurableSet_ball).mpr <|
      (TauCeti.integrableOn_norm_rpow_ball
        (by rw [finrank_euclideanSpace_fin]; linarith)).const_mul _
  have hint2 : Integrable (fun y ↦ (2 ^ b * R ^ (-b)) * powerKernel α (x - y)) volume :=
    (hint_pk.comp_sub_left x).const_mul _
  have hmeas : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin N) ↦ powerKernel α (x - y) * ‖y‖ ^ (-b)) volume := by
    have hm : Measurable
        (fun y : EuclideanSpace ℝ (Fin N) ↦ (1 + ‖x - y‖) ^ (-α) * ‖y‖ ^ (-b)) := by fun_prop
    exact Measurable.aestronglyMeasurable (by simpa only [powerKernel_def] using hm)
  have hpt : ∀ y : EuclideanSpace ℝ (Fin N),
      0 ≤ powerKernel α (x - y) * ‖y‖ ^ (-b) ∧
        powerKernel α (x - y) * ‖y‖ ^ (-b) ≤
          B.indicator (fun y ↦ (R / 2) ^ (-α) * ‖y‖ ^ (-b)) y +
            (2 ^ b * R ^ (-b)) * powerKernel α (x - y) := fun y ↦ by
    refine ⟨by rw [powerKernel_apply]; positivity, ?_⟩
    by_cases hyB : y ∈ B
    · have hy_norm : ‖y‖ < R / 2 := mem_ball_zero_iff.mp hyB
      have htri : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := norm_le_insert' x y
      have hrpow_le : powerKernel α (x - y) ≤ (R / 2) ^ (-α) := by
        rw [powerKernel_apply]
        exact Real.rpow_le_rpow_of_nonpos hR2_pos (by linarith) (by linarith)
      rw [indicator_of_mem hyB]
      exact (mul_le_mul_of_nonneg_right hrpow_le (Real.rpow_nonneg (norm_nonneg y) _)).trans
        (le_add_of_nonneg_right (by rw [powerKernel_apply]; positivity))
    · have hy_norm : R / 2 ≤ ‖y‖ := not_lt.mp (mt mem_ball_zero_iff.mpr hyB)
      have hrpow_le : ‖y‖ ^ (-b) ≤ 2 ^ b * R ^ (-b) :=
        (Real.rpow_le_rpow_of_nonpos hR2_pos hy_norm (by linarith)).trans_eq <| by
          rw [Real.div_rpow hR_pos.le zero_le_two (-b), Real.rpow_neg zero_le_two,
            div_inv_eq_mul, mul_comm]
      rw [indicator_of_notMem hyB, zero_add, mul_comm _ (powerKernel α (x - y))]
      exact mul_le_mul_of_nonneg_left hrpow_le (by rw [powerKernel_apply]; positivity)
  have hint : Integrable (fun y ↦ powerKernel α (x - y) * ‖y‖ ^ (-b)) volume :=
    (hint1.add hint2).mono' hmeas (Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (hpt y).1]; exact (hpt y).2)
  refine ⟨hint, ?_⟩
  have hI1 : ∫ y, B.indicator (fun y ↦ (R / 2) ^ (-α) * ‖y‖ ^ (-b)) y ≤ C₁ * R ^ (-b) := by
    rw [integral_indicator measurableSet_ball, integral_const_mul,
      TauCeti.integral_norm_rpow_ball (by rw [finrank_euclideanSpace_fin]; linarith) hR2_pos.le,
      finrank_euclideanSpace_fin]
    have hR2_alg : (R / 2) ^ (-α) * (R / 2) ^ ((N : ℝ) + -b) =
        2 ^ (α + b - (N : ℝ)) * R ^ ((N : ℝ) - α) * R ^ (-b) := by
      rw [← Real.rpow_add hR2_pos, Real.div_rpow hR_pos.le zero_le_two,
        show -α + ((N : ℝ) + -b) = -(α + b - (N : ℝ)) by ring, Real.rpow_neg zero_le_two,
        div_inv_eq_mul, show -(α + b - (N : ℝ)) = ((N : ℝ) - α) + -b by ring, Real.rpow_add hR_pos]
      ring
    have heq : (R / 2) ^ (-α) * ((N : ℝ) * V₁ * ((R / 2) ^ ((N : ℝ) + -b) / ((N : ℝ) + -b))) =
        C₁ * R ^ ((N : ℝ) - α) * R ^ (-b) := by
      rw [hC₁_def, show (N : ℝ) + -b = (N : ℝ) - b by ring]
      linear_combination ((N : ℝ) * V₁ / ((N : ℝ) - b)) * hR2_alg
    change (R / 2) ^ (-α) * ((N : ℝ) * V₁ * ((R / 2) ^ ((N : ℝ) + -b) / ((N : ℝ) + -b))) ≤
      C₁ * R ^ (-b)
    rw [heq]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_one_of_one_le_of_nonpos hR1 (by linarith)) hC₁_nonneg)
      (by positivity)).trans_eq (by ring)
  have hI2 : ∫ y, (2 ^ b * R ^ (-b)) * powerKernel α (x - y) = C₂ * R ^ (-b) := by
    rw [integral_const_mul, integral_sub_left_eq_self (powerKernel α) volume x, hC₂_def]; ring
  calc
    ∫ y, powerKernel α (x - y) * ‖y‖ ^ (-b)
      ≤ (∫ y, B.indicator (fun y ↦ (R / 2) ^ (-α) * ‖y‖ ^ (-b)) y) +
          ∫ y, (2 ^ b * R ^ (-b)) * powerKernel α (x - y) := by
        rw [← integral_add hint1 hint2]
        exact integral_mono hint (hint1.add hint2) (fun y ↦ (hpt y).2)
    _ ≤ C₁ * R ^ (-b) + C₂ * R ^ (-b) := add_le_add hI1 hI2.le
    _ ≤ C * R ^ (-b) := by nlinarith [Real.rpow_pos_of_pos hR_pos (-b)]

/-- For $N \ge 1$ and $\alpha > N$, the polynomial-decay kernel $J(y) = (1 + \|y\|)^{-\alpha}$
does not satisfy the exponential kernel decay condition for any threshold $M_J \in \mathbb{R}$. -/
theorem not_hasExpKernelDecay_powerKernel {N : ℕ} (hN : 1 ≤ N) {α M_J : ℝ} (hα : (N : ℝ) < α) :
    ¬ HasExpKernelDecay (powerKernel (N := N) α) M_J := by
  intro hE
  rw [hasExpKernelDecay_iff] at hE
  obtain ⟨hM, hEb⟩ := hE
  have hα0 : 0 < α := lt_of_le_of_lt (Nat.cast_nonneg N) hα
  set b : ℝ := M_J / 2 with hb_def
  have hb0 : 0 < b := by positivity
  obtain ⟨C, hC_pos, hC⟩ := hEb b hb0 (by linarith)
  obtain ⟨k, hk⟩ := exists_nat_gt α
  set V₁ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)
  have hV₁_pos : 0 < V₁ := volume_real_ball_pos 0 zero_lt_one
  set A : ℝ := V₁ * 3 ^ (-α) * Real.exp (-b) * b ^ (k + 1) / ((k + 1).factorial : ℝ) with hA_def
  have hA_pos : 0 < A := by positivity
  set t : ℝ := max 1 (C / A + 1)
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  set x : EuclideanSpace ℝ (Fin N) := t • stdUnitVec hN
  have hx_norm : ‖x‖ = t := by
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le, norm_stdUnitVec hN, mul_one]
  obtain ⟨hint, hupper⟩ := hC x
  have hball_le : ∫ y in Metric.ball 0 1, powerKernel α (x - y) * Real.exp (-b * ‖y‖) ≤
      C * Real.exp (-b * t) := by
    rw [← hx_norm]
    exact (setIntegral_le_integral hint (Eventually.of_forall fun y ↦ by
      change 0 ≤ powerKernel α (x - y) * Real.exp (-b * ‖y‖)
      rw [powerKernel_apply]; positivity)).trans hupper
  have hball_ge : V₁ * ((3 * t) ^ (-α) * Real.exp (-b)) ≤
      ∫ y in Metric.ball 0 1, powerKernel α (x - y) * Real.exp (-b * ‖y‖) := by
    rw [← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hint.integrableOn
      measurableSet_ball fun y hy ↦ ?_
    rw [powerKernel_apply]
    have hy_norm : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
    have h1_le : 1 + ‖x - y‖ ≤ 3 * t := by linarith [norm_sub_le x y, hx_norm]
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos (by positivity) h1_le (by linarith))
      (Real.exp_le_exp.mpr (by nlinarith)) (by positivity) (by positivity)
  have hcomb : V₁ * 3 ^ (-α) * Real.exp (-b) * t ^ (-α) ≤ C * Real.exp (-b * t) := by
    have hmul : V₁ * ((3 * t) ^ (-α) * Real.exp (-b)) =
        V₁ * 3 ^ (-α) * Real.exp (-b) * t ^ (-α) := by
      rw [Real.mul_rpow (by norm_num) ht_pos.le]; ring
    linarith
  have hexp_inv : (b * t) ^ (k + 1) / ((k + 1).factorial : ℝ) * Real.exp (-b * t) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right
      (Real.pow_div_factorial_le_exp (b * t) (by positivity) (k + 1)) (Real.exp_nonneg (-b * t))
    rwa [← Real.exp_add, show b * t + -b * t = 0 by ring, Real.exp_zero] at hmul
  have ht_pow_le : t ^ α ≤ t ^ k := by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le ht1 hk.le
  have hAt_le_C : A * t ≤ C := by
    have hstep1 : V₁ * 3 ^ (-α) * Real.exp (-b) * ((b * t) ^ (k + 1) / ((k + 1).factorial : ℝ)) ≤
        C * t ^ α := by
      have hm := mul_le_mul_of_nonneg_left hcomb
        (by positivity : 0 ≤ ((b * t) ^ (k + 1) / ((k + 1).factorial : ℝ)) * t ^ α)
      have ht0 : t ^ α * t ^ (-α) = 1 := by
        rw [← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero]
      have hlhs : ((b * t) ^ (k + 1) / ((k + 1).factorial : ℝ) * t ^ α) *
          (V₁ * 3 ^ (-α) * Real.exp (-b) * t ^ (-α)) =
          V₁ * 3 ^ (-α) * Real.exp (-b) * ((b * t) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
        linear_combination
          V₁ * 3 ^ (-α) * Real.exp (-b) * ((b * t) ^ (k + 1) / ((k + 1).factorial : ℝ)) * ht0
      have hrhs : ((b * t) ^ (k + 1) / ((k + 1).factorial : ℝ) * t ^ α) *
          (C * Real.exp (-b * t)) ≤ C * t ^ α := by
        simpa only [mul_one, show ((b * t) ^ (k + 1) / ((k + 1).factorial : ℝ) * t ^ α) *
          (C * Real.exp (-b * t)) = (C * t ^ α) *
            ((b * t) ^ (k + 1) / ((k + 1).factorial : ℝ) * Real.exp (-b * t)) by ring] using
          mul_le_mul_of_nonneg_left hexp_inv (by positivity : 0 ≤ C * t ^ α)
      linarith
    have halg : V₁ * 3 ^ (-α) * Real.exp (-b) * ((b * t) ^ (k + 1) / ((k + 1).factorial : ℝ)) =
        A * t * t ^ k := by rw [hA_def, mul_pow, pow_succ]; ring
    exact le_of_mul_le_mul_right
      (by linarith [mul_le_mul_of_nonneg_left ht_pow_le hC_pos.le] : A * t * t ^ k ≤ C * t ^ k)
      (pow_pos ht_pos k)
  have hm := mul_le_mul_of_nonneg_left (le_max_right 1 (C / A + 1) : C / A + 1 ≤ t) hA_pos.le
  rw [mul_add, mul_div_cancel₀ C hA_pos.ne', mul_one] at hm
  linarith

/-- Two-sided global and unit-ball convolution bounds for a positive $C^1(\mathbb{R}^N \setminus
\{0\})$ kernel $J$ satisfying the power kernel decay condition, applied to an almost everywhere
strongly measurable function $f \simeq (1 + \|x\|)^{-a}$ with $0 < a < N$. -/
theorem exists_bounds_kernelConv_of_hasPowerKernelDecay {N : ℕ} (hN : 1 ≤ N)
    {J f : EuclideanSpace ℝ (Fin N) → ℝ} {a : ℝ}
    (hJ_cd : ContDiffOn ℝ 1 J ({0} : Set (EuclideanSpace ℝ (Fin N)))ᶜ)
    (hJ_pos : ∀ z ≠ 0, 0 < J z) (hP : HasPowerKernelDecay J)
    (hf_meas : MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume)
    (hf : AsympEquiv f (powerWeight a))
    (ha0 : 0 < a) (haN : a < (N : ℝ)) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ < C₀ ∧
      ∀ x : EuclideanSpace ℝ (Fin N),
        MeasureTheory.Integrable (fun z ↦ J (x - z) * f z) MeasureTheory.volume ∧
        MeasureTheory.IntegrableOn (fun y ↦ J y * f (x - y)) (Metric.ball 0 1)
          MeasureTheory.volume ∧
        c₀ * powerWeight a x ≤ (∫ y in Metric.ball 0 1, J y * f (x - y)) ∧
        (∫ y in Metric.ball 0 1, J y * f (x - y)) ≤ kernelConv J f x ∧
        kernelConv J f x ≤ C₀ * powerWeight a x := by
  have hJ_int : Integrable J volume := integrable_of_hasPowerKernelDecay hN
    (aestronglyMeasurable_of_contDiffOn_compl_zero hN hJ_cd) (fun z hz ↦ (hJ_pos z hz).le) hP
  set b : ℝ := (a + (N : ℝ)) / 2 with hb_def
  rw [hasPowerKernelDecay_iff] at hP
  obtain ⟨CP, _, hCP⟩ := hP b (by linarith) (by linarith)
  refine exists_bounds_kernelConv_of_dom hN
    (g := fun x z ↦ (1 + ‖x‖) ^ (b - a) * (J (x - z) * ‖z‖ ^ (-b)))
    (κ_low := 2 ^ (-a)) (Cg := CP)
    hJ_cd hJ_pos hJ_int hf_meas (powerWeight_pos a) hf (by positivity)
    (fun x y hy ↦ ?_) (fun x ↦ ((hCP x).1).const_mul _) (fun x ↦ ?_) (fun x z hz0 hzx ↦ ?_)
  · have hy_norm : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
    have h1_le : 1 + ‖x - y‖ ≤ 2 * (1 + ‖x‖) := by linarith [norm_sub_le x y, norm_nonneg x]
    rw [powerWeight_apply, powerWeight_apply, ← Real.mul_rpow zero_le_two (by positivity)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) h1_le (by linarith)
  · rw [integral_const_mul]
    have hrpow_cancel : (1 + ‖x‖) ^ (b - a) * (1 + ‖x‖) ^ (-b) = powerWeight a x := by
      rw [powerWeight_apply, ← Real.rpow_add (by positivity)]; congr 1; ring
    calc
      (1 + ‖x‖) ^ (b - a) * ∫ z, J (x - z) * ‖z‖ ^ (-b)
        ≤ (1 + ‖x‖) ^ (b - a) * (CP * (1 + ‖x‖) ^ (-b)) :=
          mul_le_mul_of_nonneg_left (hCP x).2 (by positivity)
      _ = CP * powerWeight a x := by linear_combination CP * hrpow_cancel
  · have hJz : 0 < J (x - z) := hJ_pos (x - z) (sub_ne_zero.mpr (Ne.symm hzx))
    rcases le_or_gt ‖x‖ ‖z‖ with hxz | hzx_lt
    · have hle1 : powerWeight a z ≤ powerWeight a x := by
        rw [powerWeight_apply, powerWeight_apply]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      exact (mul_le_mul_of_nonneg_right hle1 hJz.le).trans (le_add_of_nonneg_right (by positivity))
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hle2 : powerWeight a z ≤ (1 + ‖x‖) ^ (b - a) * ‖z‖ ^ (-b) := by
        rw [powerWeight_apply, show -a = (b - a) + -b by ring, Real.rpow_add (by positivity)]
        exact mul_le_mul (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith))
          (Real.rpow_le_rpow_of_nonpos hz_pos (by linarith) (by linarith))
          (by positivity) (by positivity)
      exact ((mul_le_mul_of_nonneg_right hle2 hJz.le).trans_eq (by ring)).trans
        (le_add_of_nonneg_left (mul_nonneg (powerWeight_pos a x).le hJz.le))

/-- Global asymptotic equivalence $(J * f)(x) \simeq (1 + \|x\|)^{-a}$ and pointwise integrability
of the convolution integrand under `HasPowerKernelDecay J` when $f \simeq (1 + \|x\|)^{-a}$ with
$0 < a < N$. -/
theorem asympEquiv_kernelConv_of_hasPowerKernelDecay {N : ℕ} (hN : 1 ≤ N)
    {J f : EuclideanSpace ℝ (Fin N) → ℝ} {a : ℝ}
    (hJ_cd : ContDiffOn ℝ 1 J ({0} : Set (EuclideanSpace ℝ (Fin N)))ᶜ)
    (hJ_pos : ∀ z ≠ 0, 0 < J z) (hP : HasPowerKernelDecay J)
    (hf_meas : MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume)
    (hf : AsympEquiv f (powerWeight a))
    (ha0 : 0 < a) (haN : a < (N : ℝ)) :
    (∀ x, MeasureTheory.Integrable (fun z ↦ J (x - z) * f z) MeasureTheory.volume) ∧
      AsympEquiv (kernelConv J f) (powerWeight a) := by
  obtain ⟨c₀, C₀, hc₀, hc₀C₀, hbds⟩ :=
    exists_bounds_kernelConv_of_hasPowerKernelDecay hN hJ_cd hJ_pos hP hf_meas hf ha0 haN
  refine ⟨fun x ↦ (hbds x).1, ?_⟩
  rw [asympEquiv_iff_mul_bounds (powerWeight_pos a)]
  exact ⟨c₀, C₀, hc₀, hc₀C₀.le, fun x ↦ ⟨(hbds x).2.2.1.trans (hbds x).2.2.2.1, (hbds x).2.2.2.2⟩⟩

/-- Global asymptotic equivalence $(J * f)(x) \simeq \Phi_a(x)$ and pointwise integrability of the
convolution integrand under `HasPowerKernelDecay J` when $f \simeq \Phi_a$ with $0 < a < N$. -/
theorem asympEquiv_kernelConv_phiProfile_of_hasPowerKernelDecay {N : ℕ} (hN : 1 ≤ N)
    {J f : EuclideanSpace ℝ (Fin N) → ℝ} {a : ℝ}
    (hJ_cd : ContDiffOn ℝ 1 J ({0} : Set (EuclideanSpace ℝ (Fin N)))ᶜ)
    (hJ_pos : ∀ z ≠ 0, 0 < J z) (hP : HasPowerKernelDecay J)
    (hf_meas : MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume)
    (hf : AsympEquiv f (phiProfile a))
    (ha0 : 0 < a) (haN : a < (N : ℝ)) :
    (∀ x, MeasureTheory.Integrable (fun z ↦ J (x - z) * f z) MeasureTheory.volume) ∧
      AsympEquiv (kernelConv J f) (phiProfile a) := by
  have hphi := asympEquiv_phiProfile_powerWeight (N := N) ha0.le
  obtain ⟨hint, hconv⟩ :=
    asympEquiv_kernelConv_of_hasPowerKernelDecay hN hJ_cd hJ_pos hP hf_meas (hf.trans hphi) ha0 haN
  exact ⟨hint, hconv.trans hphi.symm⟩

/-! ### 6. Riesz potential asymptotics on polynomial decay weights -/

/-- For $0 < \theta < \kappa < N$, the Riesz potential of the polynomial weight
$(1 + \|y\|)^{-\kappa}$ is globally integrable at every $x \in \mathbb{R}^N$ and satisfies uniform
two-sided bounds $c (1 + \|x\|)^{\theta - \kappa} \le (\|\cdot\|^{\theta - N} *
(1 + \|\cdot\|)^{-\kappa})(x) \le C (1 + \|x\|)^{\theta - \kappa}$. -/
theorem exists_bounds_rieszKernel_powerWeight {N : ℕ} {θ κ : ℝ}
    (hθ0 : 0 < θ) (hθκ : θ < κ) (hκN : κ < (N : ℝ)) :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧
      ∀ x : EuclideanSpace ℝ (Fin N),
        MeasureTheory.Integrable
          (fun y ↦ rieszKernel N θ (x - y) * powerWeight κ y) MeasureTheory.volume ∧
        c * powerWeight (κ - θ) x ≤ kernelConv (rieszKernel N θ) (powerWeight κ) x ∧
        kernelConv (rieszKernel N θ) (powerWeight κ) x ≤ C * powerWeight (κ - θ) x := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := hθ0.trans (hθκ.trans hκN)
  have hN : 1 ≤ N := by exact_mod_cast hN_pos
  have hκ0 : 0 < κ := hθ0.trans hθκ
  set V₁ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)
  have hV₁_pos : 0 < V₁ := volume_real_ball_pos 0 zero_lt_one
  set c : ℝ := V₁ * 2 ^ (θ - (N : ℝ) - κ) with hc_def
  have hc_pos : 0 < c := by positivity
  set C₁ : ℝ := (N : ℝ) * V₁ / θ * 2 ^ (κ - θ) with hC₁_def
  set C₂ : ℝ := (N : ℝ) * V₁ / ((N : ℝ) - κ) * 2 ^ (2 * (N : ℝ) - θ - κ) with hC₂_def
  set C₃ : ℝ := 2 ^ ((N : ℝ) - θ) * V₁ * (2 ^ (N : ℝ) / (1 - 2 ^ (θ - κ))) with hC₃_def
  set C : ℝ := max (C₁ + C₂ + C₃) c + 1 with hC_def
  refine ⟨c, C, hc_pos, lt_of_le_of_lt (le_max_right _ c) (by linarith), fun x ↦ ?_⟩
  set R : ℝ := 1 + ‖x‖ with hR_def
  have hR1 : 1 ≤ R := by linarith [norm_nonneg x]
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hR2_pos : 0 < R / 2 := half_pos hR_pos
  have h2R_pos : 0 < 2 * R := by positivity
  set E₁ : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball x (R / 2)
  set E₂ : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball 0 (2 * R)
  set E₃ : Set (EuclideanSpace ℝ (Fin N)) := {y | R < ‖y‖}
  have hE₃_meas : MeasurableSet E₃ := measurableSet_lt measurable_const measurable_norm
  set s : ℝ := (N : ℝ) + κ - θ with hs_def
  have hsN : (N : ℝ) < s := by linarith
  let d₁ : EuclideanSpace ℝ (Fin N) → ℝ := E₁.indicator fun y ↦ (R / 2) ^ (-κ) * ‖x - y‖ ^ (θ - N)
  let d₂ : EuclideanSpace ℝ (Fin N) → ℝ := E₂.indicator fun y ↦ (R / 2) ^ (θ - N) * ‖y‖ ^ (-κ)
  let d₃ : EuclideanSpace ℝ (Fin N) → ℝ := E₃.indicator fun y ↦ 2 ^ ((N : ℝ) - θ) * ‖y‖ ^ (-s)
  have hint_E₁ : Integrable d₁ volume := by
    rw [integrable_indicator_iff measurableSet_ball]
    exact (TauCeti.integrableOn_norm_sub_rpow_ball
      (by rw [finrank_euclideanSpace_fin]; linarith) x).const_mul _
  have hint_E₂ : Integrable d₂ volume := by
    rw [integrable_indicator_iff measurableSet_ball]
    exact (TauCeti.integrableOn_norm_rpow_ball
      (by rw [finrank_euclideanSpace_fin]; linarith)).const_mul _
  have htail_lintegral := MeasureTheory.Measure.setLIntegral_ofReal_norm_rpow_neg_le
    (E := EuclideanSpace ℝ (Fin N)) volume
    (s := s) (by rw [finrank_euclideanSpace_fin]; exact hsN) hR_pos
  rw [finrank_euclideanSpace_fin] at htail_lintegral
  have hint_on_E₃ : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ (-s)) E₃ volume := by
    refine ⟨(by fun_prop : Measurable _).aestronglyMeasurable, ?_⟩
    change ∫⁻ y in E₃, ‖‖y‖ ^ (-s)‖ₑ < ⊤
    have heq : (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖‖y‖ ^ (-s)‖ₑ) =
        fun y ↦ ENNReal.ofReal (‖y‖ ^ (-s)) := funext fun y ↦
      Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg y) _)
    rw [heq]
    exact htail_lintegral.trans_lt
      (ENNReal.mul_lt_top measure_ball_lt_top ENNReal.ofReal_lt_top)
  have hint_E₃ : Integrable d₃ volume :=
    (integrable_indicator_iff hE₃_meas).mpr (hint_on_E₃.const_mul _)
  have hmeas_g : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin N) ↦ rieszKernel N θ (x - y) * powerWeight κ y) volume := by
    have hm : Measurable (fun y : EuclideanSpace ℝ (Fin N) ↦
        ‖x - y‖ ^ (θ - (N : ℝ)) * (1 + ‖y‖) ^ (-κ)) := by fun_prop
    exact Measurable.aestronglyMeasurable
      (by simpa only [rieszKernel_def, powerWeight_def] using hm)
  have hint_dom : Integrable (fun y ↦ (d₁ y + d₂ y) + d₃ y) volume :=
    (hint_E₁.add hint_E₂).add hint_E₃
  have hae_dom : ∀ᵐ y ∂volume,
      0 ≤ rieszKernel N θ (x - y) * powerWeight κ y ∧
        rieszKernel N θ (x - y) * powerWeight κ y ≤ (d₁ y + d₂ y) + d₃ y := by
    filter_upwards [ae_ne_point hN x, ae_ne_point hN 0] with y hyx hy0
    rw [rieszKernel_apply, powerWeight_apply]
    refine ⟨by positivity, ?_⟩
    have hn1 : 0 ≤ d₁ y := indicator_nonneg (fun _ _ ↦ by positivity) y
    have hn2 : 0 ≤ d₂ y := indicator_nonneg (fun _ _ ↦ by positivity) y
    have hn3 : 0 ≤ d₃ y := indicator_nonneg (fun _ _ ↦ by positivity) y
    by_cases hyE₁ : y ∈ E₁
    · have hy_dist : ‖x - y‖ < R / 2 := by
        simpa [E₁, dist_eq_norm, norm_sub_rev] using mem_ball.mp hyE₁
      have htri : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := norm_le_insert' x y
      have hrpow_y : (1 + ‖y‖) ^ (-κ) ≤ (R / 2) ^ (-κ) :=
        Real.rpow_le_rpow_of_nonpos hR2_pos (by linarith) (by linarith)
      have hle1 : ‖x - y‖ ^ (θ - (N : ℝ)) * (1 + ‖y‖) ^ (-κ) ≤ d₁ y := by
        dsimp only [d₁]; rw [indicator_of_mem hyE₁, mul_comm]
        exact mul_le_mul_of_nonneg_right hrpow_y (by positivity)
      linarith
    · by_cases hyE₂ : y ∈ E₂
      · have hy_dist : R / 2 ≤ ‖x - y‖ := by
          simpa [dist_eq_norm, norm_sub_rev] using not_lt.mp (mt mem_ball.mpr hyE₁)
        have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        have hle2 : ‖x - y‖ ^ (θ - (N : ℝ)) * (1 + ‖y‖) ^ (-κ) ≤ d₂ y := by
          dsimp only [d₂]; rw [indicator_of_mem hyE₂]
          exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hR2_pos hy_dist (by linarith))
            (Real.rpow_le_rpow_of_nonpos hy_pos (by linarith) (by linarith))
            (by positivity) (by positivity)
        linarith
      · have hy_norm_2R : 2 * R ≤ ‖y‖ := not_lt.mp (mt mem_ball_zero_iff.mpr hyE₂)
        have hyE₃ : y ∈ E₃ := by change R < ‖y‖; linarith
        have hy_pos : 0 < ‖y‖ := by linarith
        have htri : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
          simpa only [sub_sub_cancel] using norm_sub_le x (x - y)
        have hxy_ge : ‖y‖ / 2 ≤ ‖x - y‖ := by linarith
        have hrpow1 : ‖x - y‖ ^ (θ - (N : ℝ)) ≤ 2 ^ ((N : ℝ) - θ) * ‖y‖ ^ (θ - (N : ℝ)) :=
          (Real.rpow_le_rpow_of_nonpos (half_pos hy_pos) hxy_ge (by linarith)).trans_eq <| by
            rw [Real.div_rpow hy_pos.le zero_le_two,
              show θ - (N : ℝ) = -((N : ℝ) - θ) by ring, Real.rpow_neg zero_le_two,
              div_inv_eq_mul, mul_comm]
        have hrpow2 : (1 + ‖y‖) ^ (-κ) ≤ ‖y‖ ^ (-κ) :=
          Real.rpow_le_rpow_of_nonpos hy_pos (by linarith) (by linarith)
        have hle3 : ‖x - y‖ ^ (θ - (N : ℝ)) * (1 + ‖y‖) ^ (-κ) ≤ d₃ y := by
          dsimp only [d₃]; rw [indicator_of_mem hyE₃]
          refine (mul_le_mul hrpow1 hrpow2 (by positivity) (by positivity)).trans_eq ?_
          rw [mul_assoc, ← Real.rpow_add hy_pos]; congr 2; linarith
        linarith
  have hint : Integrable (fun y ↦ rieszKernel N θ (x - y) * powerWeight κ y) volume :=
    hint_dom.mono' hmeas_g (hae_dom.mono fun y hy ↦ by
      rw [Real.norm_of_nonneg hy.1]; exact hy.2)
  have hpw_eq : R ^ (θ - κ) = powerWeight (κ - θ) x := by rw [powerWeight_apply, neg_sub]
  have hlower : c * powerWeight (κ - θ) x ≤
      kernelConv (rieszKernel N θ) (powerWeight κ) x := by
    rw [kernelConv_apply, ← hpw_eq]
    have hae_ball : ∀ᵐ y ∂volume.restrict (Metric.ball 0 R),
        (2 * R) ^ (θ - (N : ℝ) - κ) ≤ rieszKernel N θ (x - y) * powerWeight κ y := by
      filter_upwards [ae_restrict_of_ae (ae_ne_point hN x), ae_restrict_mem measurableSet_ball]
        with y hyx hy_ball
      rw [rieszKernel_apply, powerWeight_apply, sub_eq_add_neg (θ - (N : ℝ)) κ,
        Real.rpow_add h2R_pos]
      have hyR : ‖y‖ < R := mem_ball_zero_iff.mp hy_ball
      have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hyx))
      exact mul_le_mul
        (Real.rpow_le_rpow_of_nonpos hxy_pos (by linarith [norm_sub_le x y]) (by linarith))
        (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith))
        (by positivity) (by positivity)
    calc
      c * R ^ (θ - κ)
        = ∫ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R, (2 * R) ^ (θ - (N : ℝ) - κ) := by
          rw [setIntegral_const, volume.addHaar_real_ball_of_pos 0 hR_pos,
            finrank_euclideanSpace_fin, ← Real.rpow_natCast, smul_eq_mul, hc_def,
            Real.mul_rpow zero_le_two hR_pos.le,
            show R ^ (N : ℝ) * V₁ * (2 ^ (θ - (N : ℝ) - κ) * R ^ (θ - (N : ℝ) - κ)) =
              V₁ * 2 ^ (θ - (N : ℝ) - κ) * (R ^ (N : ℝ) * R ^ (θ - (N : ℝ) - κ)) by ring,
            ← Real.rpow_add hR_pos]
          congr 2; ring
      _ ≤ ∫ y in Metric.ball 0 R, rieszKernel N θ (x - y) * powerWeight κ y :=
          integral_mono_ae (integrableOn_const measure_ball_lt_top.ne) hint.integrableOn hae_ball
      _ ≤ ∫ y, rieszKernel N θ (x - y) * powerWeight κ y :=
          setIntegral_le_integral hint (Eventually.of_forall fun y ↦ by
            change 0 ≤ rieszKernel N θ (x - y) * powerWeight κ y
            rw [rieszKernel_apply, powerWeight_apply]; positivity)
  have hupper : kernelConv (rieszKernel N θ) (powerWeight κ) x ≤
      C * powerWeight (κ - θ) x := by
    rw [kernelConv_apply, ← hpw_eq]
    have hI₁ : ∫ y, d₁ y = C₁ * R ^ (θ - κ) := by
      dsimp only [d₁]
      rw [integral_indicator measurableSet_ball, integral_const_mul,
        TauCeti.integral_norm_sub_rpow_ball (by rw [finrank_euclideanSpace_fin]; linarith)
          hR2_pos.le x,
        finrank_euclideanSpace_fin, show (N : ℝ) + (θ - (N : ℝ)) = θ by ring]
      have halg : (R / 2) ^ (-κ) * (R / 2) ^ θ = 2 ^ (κ - θ) * R ^ (θ - κ) := by
        rw [← Real.rpow_add hR2_pos, Real.div_rpow hR_pos.le zero_le_two,
          show -κ + θ = -(κ - θ) by ring, Real.rpow_neg zero_le_two, div_inv_eq_mul,
          show -(κ - θ) = θ - κ by ring]; ring
      rw [hC₁_def]; linear_combination ((N : ℝ) * V₁ / θ) * halg
    have hI₂ : ∫ y, d₂ y = C₂ * R ^ (θ - κ) := by
      dsimp only [d₂]
      rw [integral_indicator measurableSet_ball, integral_const_mul,
        TauCeti.integral_norm_rpow_ball (by rw [finrank_euclideanSpace_fin]; linarith) h2R_pos.le,
        finrank_euclideanSpace_fin, show (N : ℝ) + -κ = (N : ℝ) - κ by ring]
      have halg : (R / 2) ^ (θ - (N : ℝ)) * (2 * R) ^ ((N : ℝ) - κ) =
          2 ^ (2 * (N : ℝ) - θ - κ) * R ^ (θ - κ) := by
        have h2 : (2 : ℝ) ^ ((N : ℝ) - θ) * 2 ^ ((N : ℝ) - κ) = 2 ^ (2 * (N : ℝ) - θ - κ) := by
          rw [← Real.rpow_add zero_lt_two]; congr 1; ring
        have hR_p : R ^ (θ - (N : ℝ)) * R ^ ((N : ℝ) - κ) = R ^ (θ - κ) := by
          rw [← Real.rpow_add hR_pos]; congr 1; ring
        rw [Real.div_rpow hR_pos.le zero_le_two, Real.mul_rpow zero_le_two hR_pos.le,
          show (2 : ℝ) ^ (θ - (N : ℝ)) = (2 ^ ((N : ℝ) - θ))⁻¹ by
            rw [← Real.rpow_neg zero_le_two]; congr 1; ring, div_inv_eq_mul]
        linear_combination (2 ^ ((N : ℝ) - θ) * 2 ^ ((N : ℝ) - κ)) * hR_p + R ^ (θ - κ) * h2
      rw [hC₂_def]; linear_combination ((N : ℝ) * V₁ / ((N : ℝ) - κ)) * halg
    have hI₃ : ∫ y, d₃ y ≤ C₃ * R ^ (θ - κ) := by
      dsimp only [d₃]
      rw [integral_indicator hE₃_meas, integral_const_mul]
      have hq_lt : (2 : ℝ) ^ (θ - κ) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
      have hrhs_nonneg : 0 ≤ V₁ * (2 ^ (N : ℝ) / (1 - 2 ^ (θ - κ)) * R ^ (θ - κ)) := by
        have := sub_pos.mpr hq_lt; positivity
      have hv : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) = ENNReal.ofReal V₁ :=
        (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
      rw [show (N : ℝ) - s = θ - κ by linarith, hv, ← ENNReal.ofReal_mul hV₁_pos.le,
        ← ofReal_integral_eq_lintegral_ofReal hint_on_E₃
          (Eventually.of_forall fun y ↦ Real.rpow_nonneg (norm_nonneg y) _),
        ENNReal.ofReal_le_ofReal_iff hrhs_nonneg] at htail_lintegral
      exact (mul_le_mul_of_nonneg_left htail_lintegral (by positivity)).trans_eq
        (by rw [hC₃_def]; ring)
    have hint_12 : Integrable (fun y ↦ d₁ y + d₂ y) volume := hint_E₁.add hint_E₂
    calc
      ∫ y, rieszKernel N θ (x - y) * powerWeight κ y
        ≤ (∫ y, d₁ y) + (∫ y, d₂ y) + ∫ y, d₃ y := by
          rw [← integral_add hint_E₁ hint_E₂, ← integral_add hint_12 hint_E₃]
          exact integral_mono_ae hint hint_dom (hae_dom.mono fun _ h ↦ h.2)
      _ ≤ C₁ * R ^ (θ - κ) + C₂ * R ^ (θ - κ) + C₃ * R ^ (θ - κ) := by rw [hI₁, hI₂]; gcongr
      _ = (C₁ + C₂ + C₃) * R ^ (θ - κ) := by ring
      _ ≤ C * R ^ (θ - κ) :=
          mul_le_mul_of_nonneg_right ((le_max_left _ c).trans (by linarith)) (by positivity)
  exact ⟨hint, hlower, hupper⟩

/-- Global asymptotic equivalence $(\|\cdot\|^{\theta - N} * f)(x) \simeq (1 + \|x\|)^{\theta -
\kappa}$ and pointwise integrability of the Riesz potential integrand for $0 < \theta < \kappa < N$
when $f \simeq (1 + \|x\|)^{-\kappa}$. -/
theorem asympEquiv_kernelConv_rieszKernel_powerWeight_of_asympEquiv {N : ℕ} {θ κ : ℝ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hθ0 : 0 < θ) (hθκ : θ < κ) (hκN : κ < (N : ℝ))
    (hf_meas : MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume)
    (hf : AsympEquiv f (powerWeight κ)) :
    (∀ x, MeasureTheory.Integrable (fun z ↦ rieszKernel N θ (x - z) * f z) MeasureTheory.volume) ∧
      AsympEquiv (kernelConv (rieszKernel N θ) f) (powerWeight (κ - θ)) := by
  have hN : 1 ≤ N := by exact_mod_cast hθ0.trans (hθκ.trans hκN)
  obtain ⟨cK, CK, hcK, hcKCK, hK⟩ := exists_bounds_rieszKernel_powerWeight hθ0 hθκ hκN
  obtain ⟨cf, Cf, hcf, hcfCf, hfb⟩ :=
    (asympEquiv_iff_mul_bounds (powerWeight_pos κ)).mp hf
  have hCf_pos : 0 < Cf := lt_of_lt_of_le hcf hcfCf
  have hriesz_nonneg : ∀ z : EuclideanSpace ℝ (Fin N), z ≠ 0 → 0 ≤ rieszKernel N θ z :=
    fun z _ ↦ by rw [rieszKernel_apply]; positivity
  have hint_all : ∀ x, Integrable (fun z ↦ rieszKernel N θ (x - z) * f z) volume := fun x ↦ by
    have hm : Measurable (fun z : EuclideanSpace ℝ (Fin N) ↦ ‖x - z‖ ^ (θ - (N : ℝ))) := by fun_prop
    have hm_rk : Measurable (fun z : EuclideanSpace ℝ (Fin N) ↦ rieszKernel N θ (x - z)) := by
      simpa only [rieszKernel_def] using hm
    refine ((hK x).1.const_mul Cf).mono' (hm_rk.aestronglyMeasurable.mul hf_meas) ?_
    filter_upwards [ae_ne_point hN x] with z hzx
    have hrk : 0 ≤ rieszKernel N θ (x - z) := hriesz_nonneg _ (sub_ne_zero.mpr (Ne.symm hzx))
    rw [Real.norm_of_nonneg (mul_nonneg hrk (hf.pos_left z).le), mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hfb z).2 hrk
  refine ⟨hint_all, ?_⟩
  rw [asympEquiv_iff_mul_bounds (powerWeight_pos (κ - θ))]
  refine ⟨cf * cK, Cf * CK, mul_pos hcf hcK,
    mul_le_mul hcfCf hcKCK.le hcK.le hCf_pos.le, fun x ↦ ⟨?_, ?_⟩⟩
  · calc
      cf * cK * powerWeight (κ - θ) x ≤ cf * kernelConv (rieszKernel N θ) (powerWeight κ) x := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hK x).2.1 hcf.le
      _ = kernelConv (rieszKernel N θ) (fun z ↦ cf * powerWeight κ z) x :=
        (kernelConv_const_mul _ _ _ _).symm
      _ ≤ kernelConv (rieszKernel N θ) f x :=
        kernelConv_mono hN hriesz_nonneg ((hK x).1.const_mul cf |>.congr
          (Eventually.of_forall fun z ↦ by ring)) (hint_all x) (fun z ↦ (hfb z).1)
  · calc
      kernelConv (rieszKernel N θ) f x
        ≤ kernelConv (rieszKernel N θ) (fun z ↦ Cf * powerWeight κ z) x :=
          kernelConv_mono hN hriesz_nonneg (hint_all x) ((hK x).1.const_mul Cf |>.congr
            (Eventually.of_forall fun z ↦ by ring)) (fun z ↦ (hfb z).2)
      _ = Cf * kernelConv (rieszKernel N θ) (powerWeight κ) x := kernelConv_const_mul _ _ _ _
      _ ≤ Cf * CK * powerWeight (κ - θ) x := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hK x).2.2 hCf_pos.le

/-- Global asymptotic equivalence $(\|\cdot\|^{\theta - N} * f)(x) \simeq \Phi_{\kappa - \theta}(x)$
and pointwise integrability of the Riesz potential integrand for $0 < \theta < \kappa < N$ when
$f \simeq \Phi_\kappa$. -/
theorem asympEquiv_kernelConv_rieszKernel_of_asympEquiv {N : ℕ} {θ κ : ℝ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hθ0 : 0 < θ) (hθκ : θ < κ) (hκN : κ < (N : ℝ))
    (hf_meas : MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume)
    (hf : AsympEquiv f (phiProfile κ)) :
    (∀ x, MeasureTheory.Integrable (fun z ↦ rieszKernel N θ (x - z) * f z) MeasureTheory.volume) ∧
      AsympEquiv (kernelConv (rieszKernel N θ) f) (phiProfile (κ - θ)) := by
  have hphi_κ := asympEquiv_phiProfile_powerWeight (N := N) (hθ0.trans hθκ).le
  have hphi_sub := asympEquiv_phiProfile_powerWeight (N := N) (sub_pos.mpr hθκ).le
  obtain ⟨hint, hconv⟩ := asympEquiv_kernelConv_rieszKernel_powerWeight_of_asympEquiv
    hθ0 hθκ hκN hf_meas (hf.trans hphi_κ)
  exact ⟨hint, hconv.trans hphi_sub.symm⟩

end Papers.arxiv_2506_12426
